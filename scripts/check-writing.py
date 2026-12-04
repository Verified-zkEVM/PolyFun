#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Report optional wording suggestions for prose in PolyFun and the projects that use it.

Suggestions cover listed vocabulary, phrasal verbs, Latin abbreviations, contractions,
reference-document history words and approximate sentence lengths. Read them in context;
leave clear, correct text alone. The checker does not judge grammar, accuracy or STE conformance.

Each project keeps its settings in `scripts/check-writing.toml`: its vocabulary page, the paths
to skip, where history words count, and which prose counts as procedural. VCVio and ArkLib run
this file from their copy of PolyFun in `.lake/packages`, at the revision that their
`lake-manifest.json` pins, through a small `scripts/check-writing.py` of their own.

Usage: check-writing.py --base REF, check-writing.py FILE..., or
check-writing.py --stdin LABEL. The base mode reads tracked worktree paragraphs,
list items and table cells containing added lines. Regions between `<!-- BEGIN AUTO:name -->`
and `<!-- END AUTO:name -->`, which `extract-doc-fragments.py` generates, are skipped.
Extraction and word counts are estimates. Code, license text and text in double quotation
marks are excluded. Block quotes are checked.
Sentence lengths use the descriptive estimate, 25 words unless the settings give another, or the
procedural estimate, 20 words by default, in the prose that the settings mark as procedural.
With `--github`, at most 10 suggestions become annotations, spread across files, and the job
summary lists the findings up to 512 KiB. Findings exit successfully by default; usage, Git and
configuration errors exit with 2.

Lean comments are found by `lean_lexer.py`.
"""

from __future__ import annotations

import argparse
import bisect
from dataclasses import dataclass
import fnmatch
import html
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from lean_lexer import comments

SETTINGS = Path("scripts") / "check-writing.toml"

# `configure` sets these from the project's settings.
ROOT = Path(__file__).resolve().parent.parent
VOCABULARY = ROOT / "docs" / "development" / "writing-vocabulary.md"
EXCLUDED_PREFIXES: tuple[str, ...] = (".lake/",)
EXCLUDED_FILES: frozenset[str] = frozenset()
HISTORY_SCOPE = re.compile(r"\.lean$")
PROCEDURAL_PATHS: tuple[str, ...] = ()
PROCEDURAL_CHECKBOX_ITEMS = False
PROCEDURAL_ORDERED_ITEMS = False

PROCEDURAL_LIMIT = 20
DESCRIPTIVE_LIMIT = 25
ANNOTATION_LIMIT = 10  # GitHub shows at most 10 warning annotations from one step.
SUMMARY_LIMIT = 512 * 1024  # GitHub rejects a step summary larger than 1 MiB.

ABBREVIATIONS = {"e.g.", "i.e.", "etc.", "cf.", "vs.", "al.", "fig.", "no.", "resp.", "viz.",
                 "thm.", "lem.", "sec.", "eq.", "approx.", "def.", "prop.", "cor."}
PHRASAL_PAIRS = {
    "set up": "set|sets", "carry out": "carry|carries|carried",
    "figure out": "figure|figures|figured", "point out": "point|points|pointed",
    "rule out": "rule|rules|ruled", "fill in": "fill|fills|filled",
    "fill out": "fill|fills|filled", "look up": "look|looks|looked", "end up": "end|ends|ended",
    "find out": "find|finds|found", "pick up": "pick|picks|picked",
    "check out": "check|checks|checked", "come up with": "come|comes|came",
}
PHRASAL = re.compile(
    "|".join(rf"\b(?:{forms})\s+" + r"\s+".join(
        re.escape(word) for word in pair.split()[1:]) + r"\b"
        for pair, forms in PHRASAL_PAIRS.items()), re.IGNORECASE)
LATIN = re.compile(r"(?<![\w.])(?:e\.g\.|i\.e\.|etc\.|cf\.|resp\.|viz\.)", re.IGNORECASE)
CONTRACTION = re.compile(
    r"\b\w+n['’]t\b|\b\w+['’](?:re|ll|ve|d)\b"
    r"|\b(?:it|that|there|here|what|let|who|where)['’]s\b", re.IGNORECASE)


def configure(root: Path) -> None:
    """Read the settings of the project at `root` from its `scripts/check-writing.toml`.

    The keys are `vocabulary` (a path from `root`), `excluded_prefixes` and `excluded_files`
    (paths that are not prose), `history_scope` (a regular expression for the paths where
    history words count), `procedural_paths` (shell patterns for the files whose prose is all
    procedural), `procedural_checkbox_items` and `procedural_ordered_items` (whether a list
    item that starts with a checkbox, or an ordered list item, is a step of a procedure), and
    `descriptive_limit` and `procedural_limit` (the number of words above which a descriptive or
    a procedural sentence is reported, 25 and 20 by default). Only `vocabulary` is required.
    An unknown key is an error.
    """
    global ROOT, VOCABULARY, EXCLUDED_PREFIXES, EXCLUDED_FILES, HISTORY_SCOPE
    global PROCEDURAL_PATHS, PROCEDURAL_CHECKBOX_ITEMS, PROCEDURAL_ORDERED_ITEMS
    global DESCRIPTIVE_LIMIT, PROCEDURAL_LIMIT
    path = root / SETTINGS
    try:
        with open(path, "rb") as file:
            settings = tomllib.load(file)
    except tomllib.TOMLDecodeError as error:
        raise ValueError(f"{path}: {error}") from error
    known = {"vocabulary", "excluded_prefixes", "excluded_files", "history_scope",
             "procedural_paths", "procedural_checkbox_items", "procedural_ordered_items",
             "descriptive_limit", "procedural_limit"}
    unknown = sorted(set(settings) - known)
    if unknown:
        raise ValueError(f"{path}: unknown settings: {', '.join(unknown)}")
    if not isinstance(settings.get("vocabulary"), str):
        raise ValueError(f"{path}: `vocabulary` must name the vocabulary page")

    def strings(key: str) -> tuple[str, ...]:
        value = settings.get(key, [])
        if not (isinstance(value, list) and all(isinstance(item, str) for item in value)):
            raise ValueError(f"{path}: `{key}` must be a list of strings")
        return tuple(value)

    def flag(key: str) -> bool:
        value = settings.get(key, False)
        if not isinstance(value, bool):
            raise ValueError(f"{path}: `{key}` must be true or false")
        return value

    def words(key: str, default: int) -> int:
        value = settings.get(key, default)
        if isinstance(value, bool) or not isinstance(value, int) or value < 1:
            raise ValueError(f"{path}: `{key}` must be a positive whole number of words")
        return value

    try:
        history_scope = re.compile(settings.get("history_scope", r"\.lean$"))
    except (re.error, TypeError) as error:
        raise ValueError(f"{path}: `history_scope` is not a regular expression: {error}") from error
    ROOT = root
    VOCABULARY = root / settings["vocabulary"]
    EXCLUDED_PREFIXES = strings("excluded_prefixes")
    EXCLUDED_FILES = frozenset(strings("excluded_files"))
    HISTORY_SCOPE = history_scope
    PROCEDURAL_PATHS = strings("procedural_paths")
    PROCEDURAL_CHECKBOX_ITEMS = flag("procedural_checkbox_items")
    PROCEDURAL_ORDERED_ITEMS = flag("procedural_ordered_items")
    DESCRIPTIVE_LIMIT = words("descriptive_limit", 25)
    PROCEDURAL_LIMIT = words("procedural_limit", 20)


@dataclass
class Block:
    path: str
    line: int
    text: str
    procedural: bool
    last_line: int
    raw: bool = False  # text of raw HTML, where backticks make no code spans


@dataclass
class Finding:
    path: str
    line: int
    rule: str
    message: str
    excerpt: str


# ---------------------------------------------------------------------------------------------
# Vocabulary


def avoid_words(vocabulary: Path | None = None) -> tuple[list[str], list[str]]:
    """Return the general words to avoid and the history words (rule C3) from the vocabulary.

    The words are the quoted terms in the first column of the "Words to avoid" table. A row whose
    second column names rule C3 gives history words, which apply only to library text.
    """
    vocabulary = vocabulary or VOCABULARY
    lines = vocabulary.read_text(encoding="utf-8").splitlines()
    section: list[str] | None = None
    level = 0
    for line in lines:
        heading = re.fullmatch(r"(#{1,6})\s+(.+?)\s*#*\s*", line)
        if section is None:
            if heading and heading.group(2).strip().casefold() == "words to avoid":
                section, level = [], len(heading.group(1))
        elif heading and len(heading.group(1)) <= level:
            break
        else:
            section.append(line)
    if section is None:
        raise ValueError(f"no 'Words to avoid' section found in {vocabulary}")
    general: list[str] = []
    history: list[str] = []
    for row in section:
        cells = table_cells(row)
        if len(cells) < 2 or not cells[0].startswith('"'):
            continue
        words = re.findall(r'"([^"]+)"', cells[0])
        (history if "rule C3" in cells[1] else general).extend(words)
    history = [word for word in history if word.lower() not in {"now", "new"}]
    if not general:
        raise ValueError(f"no words to avoid found in {vocabulary}")
    return general, history


def word_pattern(words: list[str]) -> re.Pattern[str] | None:
    if not words:
        return None
    def alternative(word: str) -> str:
        # A single word also matches its inflected forms: "utilize" matches "utilizes".
        suffix = r"(?:s|es|d|ed|ing)?" if re.fullmatch(r"[a-z]+", word) else ""
        pattern = re.escape(word).replace(r"\ ", r"\s+") + suffix
        if word.endswith("e") and not word.endswith("ee") and suffix:
            pattern = rf"(?:{pattern}|{re.escape(word[:-1])}ing)"
        return pattern

    alternatives = sorted((alternative(word) for word in words), key=len, reverse=True)
    return re.compile(r"(?<![\w.])(?:" + "|".join(alternatives) + r")(?![\w])", re.IGNORECASE)


# ---------------------------------------------------------------------------------------------
# Extraction of prose blocks

ASCII_PUNCTUATION = frozenset("!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~")

# A list marker is a bullet, or one to nine ASCII digits and `.` or `)`, followed by a space, a tab
# or the end of the line.
LIST_MARKER = re.compile(r"([-*+]|([0-9]{1,9})[.)])(?=[ \t]|$)")
THEMATIC_BREAK = re.compile(r"([-*_])(?:[ \t]*\1){2,}[ \t]*")
# A heading may be empty, as in a line that holds only `#`.
ATX_HEADING = re.compile(r"(#{1,6})(?:[ \t]+(.*?))?(?:[ \t]+#+)?")
# `extract-doc-fragments.py` writes each marker on a line of its own, outside any block quote
# or list item.
AUTO_BEGIN = re.compile(r"<!--\s*BEGIN AUTO:(\w+)\s*-->")
AUTO_END = re.compile(r"<!--\s*END AUTO:(\w+)\s*-->")
# A backtick fence's info string cannot contain a backtick, so "```x```" is a code span.
FENCE_OPENING = re.compile(r"(`{3,})[^`]*$|(~{3,})")
# An HTML block of CommonMark's first type holds no prose. It ends at the first line with a
# closing tag of any of the four, which need not match the opening tag.
# The HTML patterns fold case in ASCII only, as GFM does.
RAW_HTML_OPENING = re.compile(r"<(?:pre|script|style|textarea)(?=[ \t>]|$)", re.I | re.A)
RAW_HTML_CLOSING = re.compile(r"</(?:pre|script|style|textarea)>", re.I | re.A)
# The second to fifth types open with a comment, a processing instruction, a declaration or
# CDATA, and end at the first line with their closing text, wherever GitHub's HTML parser ends
# the comment. That parser reads the last three openers as a comment that ends at the first
# `>`, and shows the text after it.
HTML_CLOSED_BLOCKS = (
    (re.compile("<!--"), re.compile("-->")),
    (re.compile(r"<\?"), re.compile(r"\?>")),
    (re.compile(r"<![A-Za-z]"), re.compile(">")),
    (re.compile(r"<!\[CDATA\["), re.compile(r"\]\]>")),
)
# CommonMark's sixth type of HTML block opens with one of these tags and ends at a blank line.
HTML_BLOCK_TAGS = (
    "address|article|aside|base|basefont|blockquote|body|caption|center|col|colgroup|dd|"
    "details|dialog|dir|div|dl|dt|fieldset|figcaption|figure|footer|form|frame|frameset|"
    "h[1-6]|head|header|hr|html|iframe|legend|li|link|main|menu|menuitem|nav|noframes|ol|"
    "optgroup|option|p|param|section|source|summary|table|tbody|td|tfoot|th|thead|title|tr|"
    "track|ul")
HTML_BLOCK_OPENING = re.compile(rf"</?(?:{HTML_BLOCK_TAGS})(?=[ \t>]|/>|$)", re.I | re.A)
# The seventh type is a line with only a complete opening or closing tag. It also ends at a
# blank line, but cannot interrupt a paragraph.
# The attribute grammar is GFM's, with its ASCII names and whitespace.
HTML_SPACE = r"[ \t\x0b\x0c\r]"
HTML_ATTRIBUTE = (rf"{HTML_SPACE}+[A-Za-z_:][A-Za-z0-9_.:-]*"
                  rf"""(?:{HTML_SPACE}*={HTML_SPACE}*(?:[^ \t\x0b\x0c\r\n"'=<>`]+|'[^']*'|"[^"]*"))?""")
HTML_TAG_LINE = re.compile(
    rf"(?:<(?!(?:pre|script|style|textarea)(?![A-Za-z0-9-]))[A-Za-z][A-Za-z0-9-]*"
    rf"(?:{HTML_ATTRIBUTE})*{HTML_SPACE}*/?>|</[A-Za-z][A-Za-z0-9-]*{HTML_SPACE}*>){HTML_SPACE}*",
    re.I | re.A)
# A line that opens an HTML block which can interrupt a paragraph: the first six types.
HTML_INTERRUPTION = re.compile(
    rf"{RAW_HTML_OPENING.pattern}|<!--|<\?|<![A-Za-z]|<!\[CDATA\[|{HTML_BLOCK_OPENING.pattern}",
    re.I | re.A)
BACKTICKS = re.compile(r"`+")
TABLE_DELIMITER = re.compile(r"\|?\s*:?-+:?\s*(?:\|\s*:?-+:?\s*)*\|?")


@dataclass
class Container:
    """An open block quote, or an open list item with the column where its content starts."""
    column: int | None = None  # None for a block quote
    empty: bool = False  # whether the list item has no content yet


def indentation(text: str) -> int:
    """The number of leading spaces. Tabs are expanded before the blocks are parsed."""
    return len(text) - len(text.lstrip(" "))


def continued(line: str, containers: list[Container]) -> tuple[int, int]:
    """Return how many of the open containers `line` continues, outermost first, and the
    column where the rest of the line starts.

    A block quote continues on a line with `>` after at most three spaces. A list item
    continues on a blank line, unless it has no content yet, and on a line indented at least
    to its content column.
    """
    column = 0
    for count, container in enumerate(containers):
        rest = line[column:]
        spaces = indentation(rest)
        if container.column is None:
            if spaces > 3 or rest[spaces:spaces + 1] != ">":
                return count, column
            column += spaces + 1
            if line[column:column + 1] == " ":
                column += 1
        elif not rest.strip():
            if container.empty:
                return count, column
            column = len(line)
        elif column + spaces >= container.column:
            column = container.column
        else:
            return count, column
    return len(containers), column


def lean_dedent(body: str) -> str:
    """Return the text that Lean stores for the body of a `/--` doc comment.

    Lean trims the start of the text, then counts the leading spaces and tabs of each line
    after the first that is not blank, and removes the smallest count of characters from
    those lines. A tab counts as one character. Blank lines before the first text line stay,
    so that the lines keep their numbers.
    """
    def lead(line: str) -> int:
        return len(line) - len(line.lstrip(" \t"))

    lines = body.split("\n")
    first = next((index for index, line in enumerate(lines) if line.strip(" \t")), None)
    if first is None:
        return body
    rest = lines[first + 1:]
    common = min((lead(line) for line in rest if line.strip(" \t")), default=0)
    lines[first + 1:] = [line[min(common, lead(line)):] for line in rest]
    lines[first] = lines[first].lstrip(" \t")
    return "\n".join(lines)


def table_header(row: str, delimiter: str) -> bool:
    """Whether `row` followed by `delimiter` starts a table: the delimiter row must have one
    cell per header cell. Neither row needs a pipe, but a delimiter row of hyphens alone makes
    a setext heading instead."""
    delimiter = delimiter.strip()
    return (TABLE_DELIMITER.fullmatch(delimiter) is not None
            and not re.fullmatch(r"-+", delimiter)
            and len(table_cells(row)) == len(table_cells(delimiter)))

def table_cells(row: str) -> list[str]:
    """Split a table row into its cells, as GitHub-flavoured Markdown does.

    Only an unescaped `|` separates cells, also inside a code span, and `\\|` stands for a
    literal `|`. So the row ``| `a \\| b` | c |`` has the cells `` `a | b` `` and `c`.
    """
    row = row.strip()
    if row.startswith("|"):
        row = row[1:]
    cells: list[str] = []
    current: list[str] = []
    index = 0
    while index < len(row):
        if row.startswith("\\|", index):
            current.append("|")
            index += 2
            continue
        if row[index] == "|":
            cells.append("".join(current).strip())
            current = []
        else:
            current.append(row[index])
        index += 1
    if current and "".join(current).strip():
        cells.append("".join(current).strip())
    return cells


# Inline raw HTML and links, as cmark-gfm finds them

# Inline raw HTML is a complete tag, comment, processing instruction, declaration or CDATA
# section. GFM's tag grammar allows a line ending wherever it allows a space.
INLINE_SPACE = r"[ \t\x0b\x0c\r\n]"
INLINE_RAW = re.compile(
    r"<!-->|<!--->|<!--.*?-->|<\?.*?\?>|<![A-Za-z][^>]*>|<!\[CDATA\[.*?\]\]>"
    rf"|<[A-Za-z][A-Za-z0-9-]*(?:{INLINE_SPACE}+[A-Za-z_:][A-Za-z0-9_.:-]*"
    rf"""(?:{INLINE_SPACE}*={INLINE_SPACE}*(?:[^ \t\x0b\x0c\r\n"'=<>`]+|'[^']*'|"[^"]*"))?)*"""
    rf"{INLINE_SPACE}*/?>|</[A-Za-z][A-Za-z0-9-]*{INLINE_SPACE}*>", re.S | re.A)
# cmark-gfm emits an autolink's text escaped, so it holds no raw HTML.
AUTOLINK = re.compile(
    r"<[A-Za-z][A-Za-z0-9+.-]{1,31}:[^\x00-\x20<>]*>"
    r"|<[A-Za-z0-9.!#$%&'*+/=?^_`{|}~-]+@[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?"
    r"(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?)*>", re.A)
LINK_SPACE = re.compile(r"[ \t]*(?:\n[ \t]*)?")
LINK_POINTED_DESTINATION = re.compile(r"<(?:[^<>\n\\]|\\.)*>")
LINK_TITLE = re.compile(r'"(?:[^"\\]|\\.)*"|\'(?:[^\'\\]|\\.)*\'|\((?:[^()\\]|\\.)*\)', re.S)


def link_tail(text: str, index: int) -> int | None:
    """Where an inline link's destination and title, which start at `index` after the link
    text's `]`, end. None if no destination and title start there."""
    if text[index:index + 1] != "(":
        return None
    index = LINK_SPACE.match(text, index + 1).end()
    if text[index:index + 1] == "<":
        pointed = LINK_POINTED_DESTINATION.match(text, index)
        if pointed is None:
            return None
        index = pointed.end()
    else:
        depth = 0
        while index < len(text):
            character = text[index]
            if character == "\\" and text[index + 1:index + 2] in ASCII_PUNCTUATION:
                index += 2
                continue
            if character == "(":
                # cmark gives up past 32 open parentheses, which also keeps the scan linear.
                depth += 1
                if depth > 32:
                    return None
            elif character == ")":
                if depth == 0:
                    break
                depth -= 1
            elif character <= " ":
                break
            index += 1
        if depth:
            return None
    spaced = LINK_SPACE.match(text, index).end()
    title = LINK_TITLE.match(text, spaced) if spaced > index else None
    index = LINK_SPACE.match(text, title.end()).end() if title else spaced
    return index + 1 if text[index:index + 1] == ")" else None


def inline_spans(text: str) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    """Return the spans of the raw HTML in one paragraph, heading or table cell, and the spans
    of its links' destinations and titles, as CommonMark's inline parser finds them.

    The scan goes left to right, and the first opener wins: a backtick inside raw HTML or a
    link title opens no code span, and a `<!--` inside a code span or a link title is text.
    Outside them, a backslash escapes the punctuation character after it. An unclosed
    backtick run or raw tag is text. The parser calls this only once the paragraph has ended,
    since none of these can run past its paragraph.
    """
    raw: list[tuple[int, int]] = []
    metadata: list[tuple[int, int]] = []
    brackets = 0  # the number of open `[` that a `]` may close
    index = 0
    while index < len(text):
        character = text[index]
        if character == "\\" and text[index + 1:index + 2] in ASCII_PUNCTUATION:
            index += 2
        elif character == "`":
            width = BACKTICKS.match(text, index).end() - index
            search = index + width
            index = search  # A run without a closing run is text.
            while (found := text.find("`", search)) >= 0:
                run = BACKTICKS.match(text, found).end() - found
                if run == width:
                    index = found + run
                    break
                search = found + run
        elif character == "<":
            autolink = AUTOLINK.match(text, index)
            tag = None if autolink else INLINE_RAW.match(text, index)
            if tag:
                raw.append(tag.span())
            index = (autolink or tag).end() if autolink or tag else index + 1
        elif character == "[":
            brackets += 1
            index += 1
        elif character == "]" and brackets:
            brackets -= 1
            end = link_tail(text, index + 1)
            if end is None:
                index += 1
            else:
                metadata.append((index + 1, end))
                brackets = 0  # A link cannot contain another link.
                index = end
        else:
            index += 1
    return raw, metadata


# GitHub's HTML parser, as far as the checker follows it

# GitHub's tag filter escapes the `<` of these tags in raw HTML, so they are text.
FILTERED_TAG = re.compile(
    r"</?(?:title|textarea|style|xmp|iframe|noembed|noframes|script|plaintext)"
    r"(?=[ \t\n\x0b\x0c\r/>]|$)", re.I | re.A)


@dataclass
class Html:
    """Where GitHub's HTML parser is in the HTML that cmark-gfm emits.

    `mode` is "" in text, "comment" in a comment, "declaration" in a processing instruction
    or declaration, which HTML5 reads as a comment that ends at the first `>`, or "tag" inside
    a tag.
    """
    mode: str = ""
    quote: str = ""  # the quote of an open attribute value
    value: bool = False  # after an attribute's `=`, before its value


def browse(text: str, html: Html, markup: list[bool]) -> tuple[list[bool], int]:
    """Run GitHub's HTML parser over `text`, part of what cmark-gfm emits, from state `html`.

    `markup[i]` says whether character `i` can be markup. Outside raw HTML, cmark-gfm escapes
    `<`, `>`, `"` and `&`, so those characters are text. Return which characters the parser
    shows as text, and the index where it entered the state it ends in, or -1 if the state
    started before `text`. `html` is updated in place.
    """
    shown = [False] * len(text)
    entered = -1

    def at(index: int, word: str) -> bool:
        return (text.startswith(word, index)
                and all(markup[index:index + len(word)]))

    index = 0
    while index < len(text):
        character = text[index]
        if html.mode == "":
            following = text[index + 1:index + 2]
            opener = (markup[index] and character == "<"
                      and (following == "" or markup[index + 1])
                      and not FILTERED_TAG.match(text, index))
            if not opener:
                shown[index] = True
                index += 1
            elif at(index, "<!--"):
                entered = index
                index += 4
                # HTML5 ends `<!-->` and `<!--->` at once.
                if at(index, ">"):
                    index += 1
                elif at(index, "->"):
                    index += 2
                else:
                    html.mode = "comment"
            elif following in ("!", "?"):
                entered = index
                html.mode = "declaration"
                index += 2
            elif following == "/" and at(index + 2, ">"):
                index += 3  # HTML5 drops `</>`.
            elif following == "/" and index + 2 < len(text):
                # A closing tag, or else a comment that ends at the first `>`.
                after = text[index + 2]
                entered = index
                html.mode = "tag" if after.isascii() and after.isalpha() else "declaration"
                index += 2
            elif following.isascii() and following.isalpha():
                entered = index
                html.mode = "tag"
                index += 1
            else:
                shown[index] = True
                index += 1
        elif html.mode == "comment":
            if at(index, "-->"):
                html.mode = ""
                index += 3
            elif at(index, "--!>"):
                html.mode = ""
                index += 4
            else:
                index += 1
        elif html.mode == "declaration":
            if at(index, ">"):
                html.mode = ""
            index += 1
        elif html.quote:
            if markup[index] and character == html.quote:
                html.quote = ""
            index += 1
        elif markup[index] and character == ">":
            html.mode, html.value = "", False
            index += 1
        elif html.value and character in " \t\n\x0c\r":
            index += 1
        elif html.value:
            html.value = False
            if markup[index] and character in "'\"":
                html.quote = character
            index += 1
        else:
            html.value = character == "="
            index += 1
    return shown, entered


def inline_markup(text: str) -> tuple[list[bool], list[tuple[int, int]]]:
    """Which characters of a paragraph, heading or table cell can be markup, and the spans of
    its links' destinations and titles. cmark-gfm emits raw HTML as it is and escapes `<`,
    `>`, `"` and `&` elsewhere."""
    raw, metadata = inline_spans(text)
    markup = [character not in "<>\"&" for character in text]
    for begin, end in raw:
        markup[begin:end] = [True] * (end - begin)
    return markup, metadata


def shown_text(text: str, shown: list[bool]) -> str:
    """Blank the characters that the HTML parser hides. Keep newlines."""
    return "".join(character if visible or character == "\n" else " "
                   for character, visible in zip(text, shown))


def emitted_inline(text: str, html: Html) -> tuple[str, int]:
    """Run the HTML parser over one paragraph, heading or table cell from state `html`.

    Return the text with what the parser hides blanked, and where the parser entered the state
    it ends in, as `browse` does. Code spans stay, for `mask` to hide. Link destinations and
    titles also stay, for `mask`, but lose their backticks, which open no code span.
    """
    markup, metadata = inline_markup(text)
    shown, entered = browse(text, html, markup)
    result = list(shown_text(text, shown))
    for begin, end in metadata:
        for index in range(begin, end):
            if result[index] == "`":
                result[index] = " "
    return "".join(result), entered


def visible_title(text: str) -> str:
    """The text that GitHub shows for a heading's title: its raw HTML removed."""
    shown, _ = browse(text, Html(), inline_markup(text)[0])
    return "".join(character for character, visible in zip(text, shown) if visible)


def mask_code_spans(text: str) -> str:
    """Hide code spans, as CommonMark finds them. Keep character positions.

    Outside a code span, a backslash escapes the punctuation character after it, so an escaped
    backtick is literal and the rest of its run may still open a span. A span closes at the
    next run of exactly as many backticks; inside it, backslashes are literal.
    """
    result = list(text)
    index = 0
    while index < len(text):
        if text[index] == "\\" and text[index + 1:index + 2] in ASCII_PUNCTUATION:
            index += 2
            continue
        if text[index] != "`":
            index += 1
            continue
        width = BACKTICKS.match(text, index).end() - index
        search = index + width
        closing = None
        while (found := text.find("`", search)) >= 0:
            run = BACKTICKS.match(text, found).end() - found
            if run == width:
                closing = found
                break
            search = found + run
        if closing is None:
            index += width  # The run is literal.
            continue
        end = closing + width
        result[index:end] = blank(text[index:end], True)
        index = end
    return "".join(result)


def block_start(rest: str) -> bool:
    """Whether `rest` starts a block quote, list item, fence, heading, thematic break or an HTML
    block that can interrupt a paragraph."""
    spaces = indentation(rest)
    body = rest[spaces:]
    return spaces <= 3 and (body.startswith(">") or LIST_MARKER.match(body) is not None
                            or FENCE_OPENING.match(body) is not None
                            or HTML_INTERRUPTION.match(body) is not None
                            or ATX_HEADING.fullmatch(body.strip()) is not None
                            or THEMATIC_BREAK.fullmatch(body) is not None)


def markdown_blocks(path: str, text: str, first_line: int = 1,
                    *, indented_code: bool = True,
                    markers: list[tuple[str, str, int]] | None = None) -> list[Block]:
    """Split Markdown into paragraphs, list items, and table cells, with their line numbers.

    The parser follows the block structure of CommonMark with GitHub's tables. Each line first
    continues the open block quotes and list items, then may open new ones, and the rest of
    the line holds a leaf block. With `indented_code=False`, as in Lean comments, indentation
    of four or more spaces does not make code: such a line continues an open paragraph and
    otherwise counts as if it were not indented.

    Block structure comes first, as in CommonMark. A line that starts with `<!--` opens an HTML
    comment block, whatever backticks came before it. Raw HTML, code spans and link
    destinations are found within each paragraph once it has ended. The parser then follows
    GitHub's HTML parser through the HTML that cmark-gfm emits, so a comment or tag that is
    still open where its block ends hides the text after it up to its own end.

    If `markers` is a list, the parser appends `("begin" | "end", name, offset)` for each
    generated-region marker that it recognizes, in source order, where `offset` is the 0-based
    line index. `extract-doc-fragments.py` uses this to find and validate the regions that it
    rewrites. The checker skips each region from a begin marker to the next end marker with its
    name. A begin marker without one hides nothing. The list also gets `("open", what, offset)`
    for an HTML comment, tag or similar construct, opened on that line, that is still open
    where its block ends, since the extractor cannot tell where GitHub ends it. `what` names
    the construct, such as `comment`.
    """
    blocks: list[Block] = []
    # The lines of the open paragraph or HTML block, which follow each other in the source.
    current: list[str] = []
    start = 0
    procedural = False
    # Every block of a procedural file is procedural, such as an agent's instructions.
    procedural_context = any(fnmatch.fnmatchcase(path, pattern) for pattern in PROCEDURAL_PATHS)
    inline = True  # whether `current` still needs its raw HTML and code spans found
    heading_tag = True  # whether GitHub's HTML parser reads the open paragraph's opening tag
    containers: list[Container] = []  # the open block quotes and list items, outermost first
    # An open fence: its character, its width, and the indentation of the opening fence.
    fence: tuple[str, int, int] | None = None
    raw_html = False  # inside a `<pre>` or similar HTML block
    raw_code = False  # whether the HTML parser reads that block's opening tag
    html_block = False  # inside an HTML block of another type
    # The closing text of an open HTML block of the second to fifth types. Such a block, unlike
    # the sixth and seventh types, does not end at a blank line.
    html_end: re.Pattern[str] | None = None
    code = False  # inside an indented code block
    table: str | None = None  # "delimiter", then "body"
    columns = 0  # the number of cells in the table's header row
    # The begin and end markers outside code and containers: (kind, name, offset).
    found: list[tuple[str, str, int]] = []
    legal_section: int | None = None
    # Where GitHub's HTML parser is in the HTML that cmark-gfm emits. The Markdown blocks end
    # where cmark-gfm ends them, but a comment or tag that is still open at a block's end
    # hides the text after it up to its own end, which only raw HTML can hold: cmark-gfm
    # escapes `<`, `>` and `"` in paragraphs and code.
    html = Html()
    html_line = 0  # the 0-based line where the parser entered its state
    reported = False  # whether `found` notes that the state is still open
    lines = text.expandtabs(4).split("\n")

    def skipped() -> bool:
        return legal_section is not None

    def region_marker(rest: str) -> tuple[str, str] | None:
        """The kind and name of a generated-region marker that `rest` holds, if it counts."""
        if containers or indentation(rest) > 3:
            return None
        begin = AUTO_BEGIN.fullmatch(rest.strip())
        if begin:
            return "begin", begin.group(1)
        end = AUTO_END.fullmatch(rest.strip())
        return ("end", end.group(1)) if end else None

    def track(entered: int, offset: int, text: str) -> None:
        """Note the line where the HTML parser entered its state, from `browse`'s result for
        `text`, which starts on line `offset`."""
        nonlocal html_line, reported
        if not html.mode:
            reported = False
        elif entered >= 0:
            html_line = offset + text.count("\n", 0, entered)
            reported = False

    def inline_text(text: str, offset: int) -> str:
        """Run the HTML parser over a paragraph, heading or table cell."""
        result, entered = emitted_inline(text, html)
        track(entered, offset, text)
        return result

    def structure() -> bool:
        """Run the HTML parser over the tag that cmark-gfm emits around a block, and return
        whether the parser reads it as a tag. Inside a comment, it does not."""
        emitted = not html.mode
        browse("<p>", html, [True] * 3)
        track(-1, 0, "")
        return emitted

    def flush() -> None:
        nonlocal current
        if current:
            texts = current
            if inline:
                joined = inline_text("\n".join(current), start - first_line)
                texts = [line.strip() for line in joined.split("\n")]
            filled = [index for index, line in enumerate(texts) if line]
            if filled and not skipped():
                blocks.append(Block(path, start + filled[0],
                                    "\n".join(texts[filled[0]:filled[-1] + 1]), procedural,
                                    start + filled[-1], raw=not inline))
        current = []

    def raw_line(rest: str, offset: int) -> str:
        """Run the HTML parser over a line of raw HTML."""
        shown, entered = browse(rest + "\n", html, [True] * (len(rest) + 1))
        track(entered, offset, rest)
        return shown_text(rest, shown)

    def html_text(rest: str, number: int) -> None:
        """Add a line of an HTML block, with what the HTML parser hides blanked."""
        nonlocal start, procedural, inline
        if not rest.strip():
            flush()  # Keep each later line's number.
            return
        if not current:
            start = number
            procedural = procedural_context
            inline = False
        current.append(rest.strip())

    def strand() -> None:
        """Note that a comment or tag is still open where its block ends. GitHub's HTML parser
        hides the text after it up to its end, wherever that falls."""
        nonlocal reported
        if html.mode and not reported:
            reported = True
            found.append(("open", html.mode, html_line))

    def end_html(container: bool) -> None:
        """End an HTML block, at its closing text or a blank line, or with its container, whose
        closing tag ends an open declaration or tag."""
        nonlocal raw_html, html_block, html_end
        raw_html = html_block = False
        html_end = None
        flush()
        if container:
            structure()
        strand()

    def raw_html_line(rest: str, number: int) -> None:
        """Add a line of a `<pre>` or similar block, which ends at a closing tag. The text after
        that tag is shown. If a comment hid the opening tag, all of the text is shown."""
        shown = raw_line(rest, number - first_line)
        closing = RAW_HTML_CLOSING.search(rest)
        if raw_code:
            shown = blank(shown) if closing is None else (
                blank(shown[:closing.end()]) + shown[closing.end():])
        html_text(shown, number)
        if closing is not None:
            end_html(False)

    def enter_heading(level: int, title: str) -> None:
        """Track the licence section, whose legal text the checker skips."""
        nonlocal legal_section
        if legal_section is not None and level <= legal_section:
            legal_section = None
        if legal_section is None and title.strip().casefold() in {
                "license", "licence", "licensing"}:
            legal_section = level

    def shown_inline(text: str, number: int) -> None:
        """Check the text of a heading or table cell whose opening tag a comment hid, as GitHub
        shows it as ordinary text."""
        text = inline_text(text, number - first_line).strip()
        if text and not skipped():
            blocks.append(Block(path, number, text, False, number))

    index = 0
    if lines and lines[0].rstrip() == "---":
        for index in range(1, len(lines)):
            if lines[index].rstrip() == "---":
                if any(re.match(r"[A-Za-z_][\w-]*:", line) for line in lines[1:index]):
                    index += 1
                else:
                    index = 0  # Two thematic breaks do not imply YAML front matter.
                break
        else:
            index = 0
    for offset in range(index, len(lines)):
        number = first_line + offset
        line = lines[offset]
        matched, column = continued(line, containers)
        whole = matched == len(containers)
        rest = line[column:]
        if fence is not None:
            if whole:
                character, width, opener = fence
                # A closing fence has at most three spaces of indentation. A Lean comment may
                # also indent it as far as the opening fence.
                limit = 3 if indented_code else max(3, opener)
                # Only spaces and tabs may follow it.
                if indentation(rest) <= limit and re.fullmatch(
                        re.escape(character) + "{" + str(width) + ",}", rest.strip(" \t")):
                    fence = None
                continue
            fence = None  # A block quote or list item around the fence has ended.
        if raw_html:
            if whole:
                raw_html_line(rest, number)
                continue
            end_html(True)
        if code:
            if whole and (not rest.strip() or indentation(rest) >= 4):
                continue
            code = False
        if table == "delimiter":
            table = "body"
            continue
        if table == "body":
            # A blank line, the end of a container, indented code or another block ends the
            # table.
            if (whole and rest.strip() and not block_start(rest)
                    and not (indentation(rest) <= 3
                             and HTML_TAG_LINE.fullmatch(rest[indentation(rest):]))
                    and not (indented_code and indentation(rest) >= 4)):
                # GitHub drops the cells beyond the header's.
                for cell in table_cells(rest)[:columns]:
                    structure()
                    shown_inline(cell, number)
                continue
            table = None
        if html_block:
            # An HTML block takes every line up to its end, and no other block starts inside
            # it. GitHub shows its text, so the text is checked as paragraphs. A
            # generated-region marker at the top level still counts in a block of the sixth or
            # seventh type, unless a comment hides it. Those types end at a line of only
            # spaces and tabs, so a no-break space continues the block.
            if whole and (html_end is not None or (rest.strip(" \t") and (
                    html.mode or region_marker(rest) is None))):
                html_text(raw_line(rest, offset), number)
                # cmark-gfm ends the block at its closing text, wherever a comment ends.
                if html_end is not None and html_end.search(rest):
                    end_html(False)
                continue
            end_html(not whole)

        # Open new block quotes and list items.
        kept = matched
        interrupting = whole and bool(current)  # the line would otherwise continue a paragraph
        item_line = False
        item_ordered = False  # whether the line's innermost new list item is ordered
        while True:
            spaces = indentation(rest)
            if spaces >= 4 and (indented_code or current):
                break
            body = rest[spaces:]
            if body.startswith(">"):
                del containers[kept:]
                flush()
                structure()
                containers.append(Container())
                kept = len(containers)
                column += spaces + 1
                if line[column:column + 1] == " ":
                    column += 1
            else:
                marker = LIST_MARKER.match(body)
                if marker is None or THEMATIC_BREAK.fullmatch(body):
                    break
                after = body[marker.end():]
                empty = not after.strip()
                # Only a bullet or a list that starts at 1 can interrupt a paragraph, and not
                # when the item is empty.
                if interrupting and (empty or (marker.group(2) is not None
                                               and int(marker.group(2)) != 1)):
                    break
                end = column + spaces + marker.end()
                gap = indentation(after)
                # Five spaces after the marker start an indented code block in the item.
                content = end + 1 if empty or gap >= 5 else end + gap
                del containers[kept:]
                flush()
                structure()
                containers.append(Container(content, empty))
                kept = len(containers)
                column = min(content, len(line))
                item_line = True
                item_ordered = marker.group(2) is not None
            rest = line[column:]
            interrupting = False

        spaces = indentation(rest)
        deep = spaces >= 4 and (indented_code or bool(current))
        body = rest[spaces:]
        lazy = (kept == matched < len(containers) and bool(current) and bool(rest.strip())
                # cmark-gfm also lets a tag line open an HTML block here, since the line is
                # not inside the paragraph's container.
                and not (not deep and (FENCE_OPENING.match(body) or HTML_INTERRUPTION.match(body)
                                       or HTML_TAG_LINE.fullmatch(body)
                                       or ATX_HEADING.fullmatch(body.strip())
                                       or THEMATIC_BREAK.fullmatch(body))))
        if lazy:
            # A lazy continuation line continues the paragraph without its containers' markers.
            current.append(rest.strip())
            continue
        if kept < len(containers):
            del containers[kept:]
            flush()
            structure()
        if rest.strip():
            for container in containers:
                container.empty = False
        else:
            flush()
            continue

        # Inside a comment, a marker's `<!--` is part of that comment.
        found_marker = None if html.mode else region_marker(rest)
        if found_marker:
            flush()
            found.append((*found_marker, offset))
            continue
        if indented_code and spaces >= 4 and not current:
            structure()
            code = True
            continue
        if not deep and RAW_HTML_OPENING.match(body):
            flush()
            raw_code = not html.mode
            raw_html = True
            raw_html_line(rest, number)
            continue
        closing_text = None if deep else next(
            (closing for opening, closing in HTML_CLOSED_BLOCKS if opening.match(body)), None)
        if closing_text is not None:
            # A comment, processing instruction, declaration or CDATA section opens an HTML
            # block, which ends the paragraph above it. The checker reads the text after the
            # HTML parser's comment ends, which GitHub shows.
            flush()
            html_block = True
            html_end = closing_text
            html_text(raw_line(rest, offset), number)
            if closing_text.search(body):
                end_html(False)
            continue
        if not deep and (HTML_BLOCK_OPENING.match(body)
                         or (not current and HTML_TAG_LINE.fullmatch(body))):
            # The line opens an HTML block, which ends the paragraph above it.
            flush()
            html_block = True
            html_text(raw_line(rest, offset), number)
            continue
        opening = None if deep else FENCE_OPENING.match(body)
        if opening:
            flush()
            structure()
            marker_text = opening.group(1) or opening.group(2)
            fence = (marker_text[0], len(marker_text), spaces)
            continue
        stripped = rest.strip()
        heading = None if deep else ATX_HEADING.fullmatch(stripped)
        if heading:
            flush()
            title = heading.group(2) or ""
            if structure():
                enter_heading(len(heading.group(1)), visible_title(title))
            else:
                # A comment hid the heading's tag, so its visible text is ordinary text.
                shown_inline(title, number)
            continue
        if current and not deep and re.fullmatch(r"=+|-+", stripped):
            # A setext underline turns the paragraph above it into a heading.
            if heading_tag:
                title = visible_title("\n".join(current)).replace("\n", " ")
                current = []
                enter_heading(1 if stripped[0] == "=" else 2, title)
            else:
                flush()  # A comment hid the heading's tag.
            continue
        if not deep and (THEMATIC_BREAK.fullmatch(body) or re.fullmatch(r"={3,}", stripped)):
            flush()
            structure()
            continue
        if offset + 1 < len(lines):
            following_matched, following_column = continued(lines[offset + 1], containers)
            following = lines[offset + 1][following_column:]
            if (not html_block and following_matched == len(containers)
                    and indentation(following) <= 3
                    and table_header(stripped, following)):
                # The header row holds labels, which the guide allows as fragments, unless a
                # comment hid the table's tags.
                flush()
                table = "delimiter"
                columns = len(table_cells(stripped))
                labels = structure()
                for position, cell in enumerate(table_cells(stripped)):
                    if position:
                        structure()
                    if labels:
                        inline_text(cell, offset)
                    else:
                        shown_inline(cell, number)
                continue
        if not current:
            start = number
            procedural = procedural_context or (item_line and (
                # A list item that starts with a checkbox is a step of a procedure.
                (PROCEDURAL_CHECKBOX_ITEMS and re.match(r"\[[ xX]\]\s", stripped) is not None)
                or (PROCEDURAL_ORDERED_ITEMS and item_ordered)))
            inline = True
            heading_tag = structure()
        current.append(stripped)
    flush()
    strand()
    if markers is not None:
        markers.extend(found)
    ends: dict[str, list[int]] = {}
    for kind, name, offset in found:
        if kind == "end":
            ends.setdefault(name, []).append(offset)
    # Each begin marker pairs with the next end marker of its name. An unclosed region hides
    # nothing. Regions may overlap, which the extractor rejects.
    regions: list[tuple[int, int]] = []
    for kind, name, offset in found:
        later = ends.get(name, [])
        position = bisect.bisect_right(later, offset)
        if kind == "begin" and position < len(later):
            regions.append((first_line + offset, first_line + later[position]))
    if not regions:
        return blocks
    # Merge the regions, then drop the blocks inside them.
    regions.sort()
    merged = [regions[0]]
    for begin, end in regions[1:]:
        if begin <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], end))
        else:
            merged.append((begin, end))
    starts = [begin for begin, _ in merged]

    def hidden(line: int) -> bool:
        position = bisect.bisect_left(starts, line) - 1
        return position >= 0 and merged[position][0] < line < merged[position][1]

    return [block for block in blocks if not hidden(block.line)]




def lean_blocks(path: str, text: str) -> list[Block]:
    """Return the prose blocks of the doc comments, block comments, and line comments.

    `lean_lexer.comments` finds the comments, so strings, character literals, interpolated
    strings and `«…»` identifiers cannot hide or forge one. Consecutive line comments that
    each fill their own line form one block; a line comment after code is a block of its own.
    """
    blocks: list[Block] = []
    comment_lines: list[tuple[int, str]] = []

    def flush_line_comments() -> None:
        if comment_lines:
            first = comment_lines[0][0]
            body = "\n".join(content for _, content in comment_lines)
            blocks.extend(markdown_blocks(path, body, first, indented_code=False))
            comment_lines.clear()

    for comment in comments(text):
        if comment.kind == "block":
            flush_line_comments()
            body_start = comment.start + (3 if text.startswith(("/--", "/-!"), comment.start)
                                          else 2)
            body_end = comment.end - 2 if comment.closed else comment.end
            body = text[body_start:max(body_start, body_end)]
            if text.startswith("/--", comment.start):
                # Lean dedents a declaration's doc comment before storing it, but not a
                # module doc (`/-!`), so only the first can be read in its stored form.
                body = lean_dedent(body)
            blocks.extend(markdown_blocks(path, body, comment.open_line, indented_code=False))
            continue
        content = text[comment.start + 2:comment.end].strip()
        before = text[text.rfind("\n", 0, comment.start) + 1:comment.start]
        if before.strip():
            flush_line_comments()
            blocks.extend(markdown_blocks(path, content, comment.open_line, indented_code=False))
            continue
        if comment_lines and comment_lines[-1][0] != comment.open_line - 1:
            flush_line_comments()
        comment_lines.append((comment.open_line, content))
    flush_line_comments()
    return blocks


def file_blocks(path: str, text: str) -> list[Block]:
    if Path(path).name.casefold() in {"license.md", "licence.md", "copying.md"}:
        return []
    return lean_blocks(path, text) if path.endswith(".lean") else markdown_blocks(path, text)


# ---------------------------------------------------------------------------------------------
# Masking and sentences


def blank(text: str, token: bool = False) -> str:
    """Hide content. Keep its length and newline positions."""
    result = re.sub(r"[^\r\n]", " ", text)
    if token:
        positions = [i for i, char in enumerate(result) if char == " "]
        if positions:
            index = positions[min(1, len(positions) - 1)]
            result = result[:index] + "X" + result[index + 1:]
    return result


def mask(text: str, collapse_parentheses: bool,
         parentheticals: list[str] | None = None,
         parenthetical_offsets: list[int] | None = None, code_spans: bool = True) -> str:
    """Mask exempt elements with one word. Keep source offsets and newlines.

    Raw HTML has no code spans, so `code_spans=False` leaves its backticks as text.
    """
    if code_spans:
        text = mask_code_spans(text)
    for pattern, token in (
            (r"\$\$.*?\$\$|\$[^$]+\$", True),
            (r"&[A-Za-z]+;|&#\d+;", False)):
        text = re.sub(pattern, lambda m: blank(m.group(), token), text, flags=re.DOTALL)
    def link(match: re.Match[str]) -> str:
        start, end = match.span(1)
        return (blank(match.group()[:start - match.start()]) + match.group(1)
                + blank(match.group()[end - match.start():]))
    text = re.sub(r"!?\[([^\]]*)\]\((?:[^()]|\([^()]*\))*\)", link, text)
    text = re.sub(r"\[([^\]]+)\]\[[^\]]*\]", link, text)
    for pattern, token in (
            (r"\[[A-Z][A-Za-z+-]*\d{2}[a-z]?(?:,[^\]]*)?\]", True),
            (r"<https?://[^>]+>|https?://\S+", True),
            (r"</?[A-Za-z][^>]*>", False),
            (r'"[^"]*"|“[^”]*”', True),
            (r"\*\*|__|(?<!\w)[*_]|[*_](?!\w)", False)):
        text = re.sub(pattern, lambda m: blank(m.group(), token), text)
    if collapse_parentheses:
        while re.search(r"\([^()]*\)", text):
            def parenthesis(match: re.Match[str]) -> str:
                if parentheticals is not None:
                    parentheticals.append(match.group()[1:-1])
                if parenthetical_offsets is not None:
                    parenthetical_offsets.append(match.start() + 1)
                return blank(match.group(), True)
            text = re.sub(r"\([^()]*\)", parenthesis, text)
    return text


def sentence_spans(text: str) -> list[tuple[int, int]]:
    """Return sentence spans in the supplied text with their source offsets."""
    spans: list[tuple[int, int]] = []
    start = 0
    boundaries = list(re.finditer(
        r"(?<=[.!?])\s+(?=[A-Z0-9(\[]|[a-z][\w-]*\.[\w-]+(?:\s|$))", text))
    for boundary in boundaries:
        part = text[start:boundary.start()]
        if part.split() and part.split()[-1].lower() in ABBREVIATIONS:
            continue
        spans.append((start, boundary.start()))
        start = boundary.end()
    spans.append((start, len(text)))
    return [(a + len(text[a:b]) - len(text[a:b].lstrip()),
             b - len(text[a:b]) + len(text[a:b].rstrip()))
            for a, b in spans if text[a:b].strip()]


def sentences(text: str) -> list[str]:
    return [text[a:b] for a, b in sentence_spans(text)]


def word_count(sentence: str) -> int:
    return sum(1 for token in sentence.split() if re.search(r"[^\W_]", token))


# ---------------------------------------------------------------------------------------------
# Rules


def check_block(block: Block, general: re.Pattern[str] | None,
                history: re.Pattern[str] | None) -> list[Finding]:
    found: list[Finding] = []

    def add(rule: str, message: str, offset: int, end: int) -> None:
        excerpt = re.sub(r"\s+", " ", block.text[offset:end]).strip()[:80]
        line = block.line + block.text.count("\n", 0, offset)
        found.append(Finding(block.path, line, rule, message, excerpt))

    parentheticals: list[str] = []
    parenthetical_offsets: list[int] = []
    counted = mask(block.text, True, parentheticals, parenthetical_offsets,
                   code_spans=not block.raw)
    plain = mask(block.text, False, code_spans=not block.raw)
    suggested_length = PROCEDURAL_LIMIT if block.procedural else DESCRIPTIVE_LIMIT
    sentence_parts = [(counted, 0)] + list(zip(parentheticals, parenthetical_offsets))
    for text, offset in sentence_parts:
        for start, end in sentence_spans(text):
            words = word_count(text[start:end])
            if words > suggested_length:
                add("S1", f"This sentence has about {words} words. Consider a split if it "
                    "improves clarity.", offset + start, offset + end)
    for pattern, rule, message in (
            (LATIN, "W7", "Consider spelling out this Latin abbreviation."),
            (PHRASAL, "W6", "Consider a direct verb if it preserves this meaning."),
            (CONTRACTION, "S5", "Consider the full form of this contraction."),
            (general, "W1", "Review this wording using writing-vocabulary.md. Preserve its meaning.")):
        if pattern is None:
            continue
        for match in pattern.finditer(plain):
            if rule == "W1" and LATIN.fullmatch(match.group()):
                continue
            add(rule, message, match.start(), match.end())
    if history is not None and HISTORY_SCOPE.search(block.path):
        for match in history.finditer(plain):
            add("C3", "Review whether this history belongs in reference documentation.",
                match.start(), match.end())
    return found


def check_blocks(blocks: list[Block], vocabulary: Path | None = None) -> list[Finding]:
    general_words, history_words = avoid_words(vocabulary)
    general = word_pattern(general_words)
    history = word_pattern(history_words)
    return [item for block in blocks for item in check_block(block, general, history)]


# ---------------------------------------------------------------------------------------------
# Changed lines


def git(*args: str) -> str:
    return subprocess.run(["git", *args], check=True, capture_output=True, text=True,
                          cwd=ROOT, encoding="utf-8", errors="surrogateescape").stdout


def checked_path(path: str) -> bool:
    return (path.endswith((".md", ".lean")) and path not in EXCLUDED_FILES
            and not path.startswith(EXCLUDED_PREFIXES))


def added_lines(base: str) -> dict[str, set[int]]:
    """Map each changed tracked file to the line numbers that it adds since the merge base."""
    merge_base = git("merge-base", base, "HEAD").strip()
    # NUL-delimited names do not depend on path quotes or patch-header prefixes.
    # Keep both sides of a rename so unchanged prose is not treated as an addition.
    options = ("--no-ext-diff", "--no-textconv", "--find-renames")
    names = iter(git("diff", *options, "--name-status", "-z", "--diff-filter=ACMRT",
                     merge_base, "--").split("\0"))
    result: dict[str, set[int]] = {}
    for status in names:
        if not status:
            continue
        source = next(names)
        path = next(names) if status[0] in "RC" else source
        if not checked_path(path):
            continue
        paths = (source, path) if status[0] in "RC" else (path,)
        diff = git("--literal-pathspecs", "diff", *options, "--text", "--unified=0",
                   "--inter-hunk-context=0", "--no-color",
                   merge_base, "--", *paths)
        lines = result.setdefault(path, set())
        for hunk in re.finditer(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", diff, re.MULTILINE):
            first = int(hunk.group(1))
            count = int(hunk.group(2)) if hunk.group(2) is not None else 1
            lines.update(range(first, first + count))
    return result


def read_source(path: Path, label: str, diagnostics: list[Finding]) -> str | None:
    """Report unsupported source input as advisory data. Continue the other file checks."""
    if path.is_symlink():
        diagnostics.append(Finding(label, 1, "Input",
                                   "This source is a symlink. Check its target as a regular source path.", ""))
        return None
    try:
        return path.read_text(encoding="utf-8")
    except UnicodeDecodeError as error:
        line = error.object.count(b"\n", 0, error.start) + 1
        diagnostics.append(Finding(label, line, "Input", "This file is not UTF-8. Prose was not checked.", ""))
    return None


def changed_blocks(base: str, diagnostics: list[Finding] | None = None) -> list[Block]:
    blocks: list[Block] = []
    diagnostics = [] if diagnostics is None else diagnostics
    for path, lines in sorted(added_lines(base).items()):
        text = read_source(ROOT / path, path, diagnostics)
        if text is None:
            continue
        for block in file_blocks(path, text):
            if any(block.line <= number <= block.last_line for number in lines):
                blocks.append(block)
    return blocks


# ---------------------------------------------------------------------------------------------
# Output


def escape(message: str) -> str:
    return message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def plain_line(item: Finding) -> str:
    return f"{item.path}:{item.line}: [{item.rule}] {item.message} {item.excerpt!r}"


def annotated(found: list[Finding], limit: int = ANNOTATION_LIMIT) -> list[Finding]:
    """Choose at most `limit` findings to annotate, taking one per file in turn.

    GitHub shows only the first few warning annotations of a step, so without this choice a
    large pull request would show warnings from the alphabetically first file only.
    """
    queues: dict[str, list[Finding]] = {}
    for item in found:
        queues.setdefault(item.path, []).append(item)
    chosen: list[Finding] = []
    while len(chosen) < limit and any(queues.values()):
        for queue in queues.values():
            if queue and len(chosen) < limit:
                chosen.append(queue.pop(0))
    return chosen


def report(found: list[Finding], github: bool, label_is_file: bool) -> None:
    rules = sorted({item.rule for item in found})
    summary = (f"{len(found)} writing suggestion(s) for {', '.join(rules)}. Review in context; "
               "leave clear, correct text alone." if found else "No writing suggestions.")
    if not github:
        for item in found:
            print(plain_line(item))
        print(summary)
        return
    shown = annotated(found)
    for item in shown:
        location = (f"file={escape(item.path).replace(':', '%3A').replace(',', '%2C')},"
                    f"line={item.line}," if label_is_file else "")
        print(f"::warning {location}title=Writing {item.rule}::"
              f"{escape(item.message + ' ' + repr(item.excerpt))}")
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    text, listed = job_summary(found, summary)
    if len(shown) < len(found):
        where = (f"The job summary lists {listed} of the {len(found)} suggestions."
                 if summary_path else "Run without --github to see them all.")
        print(f"{len(found) - len(shown)} suggestion(s) are not annotated. {where}")
    print(summary)
    if summary_path:
        with open(summary_path, "a", encoding="utf-8", errors="backslashreplace") as output:
            output.write(text)


def job_summary(found: list[Finding], summary: str,
                limit: int = SUMMARY_LIMIT) -> tuple[str, int]:
    """The Markdown for the job summary and the number of findings that it lists. The listed
    findings take at most `limit` bytes."""
    lines: list[str] = []
    size = 0
    for item in found:
        line = html.escape(plain_line(item))
        size += len(line.encode("utf-8", "backslashreplace")) + 1
        if size > limit:
            break
        lines.append(line)
    text = "\n### Writing suggestions\n\n" + html.escape(summary) + "\n"
    if lines:
        text += "\n<pre>" + "\n".join(lines) + "</pre>\n"
    if len(lines) < len(found):
        text += (f"\n{len(found) - len(lines)} more suggestion(s) are not listed. Run "
                 "`scripts/check-writing.py` locally on the same input to see them all.\n")
    return text, len(lines)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--base", help="check the prose that changed since the merge base")
    mode.add_argument("--stdin", metavar="LABEL", help="check Markdown from standard input")
    mode.add_argument("files", nargs="*", default=[], help="check all prose in these files")
    parser.add_argument("--github", action="store_true", help="print GitHub annotations")
    parser.add_argument("--vocabulary", type=Path, default=VOCABULARY,
                        help="the vocabulary page (default: the one the settings name)")
    args = parser.parse_args(argv[1:])
    label_is_file = True
    diagnostics: list[Finding] = []
    try:
        if args.base:
            blocks = changed_blocks(args.base, diagnostics)
        elif args.stdin is not None:
            try:
                text = sys.stdin.read()
            except UnicodeDecodeError:
                diagnostics.append(Finding(args.stdin, 1, "Input", "Input is not UTF-8. Prose was not checked.", ""))
                text = ""
            if any(0xDC80 <= ord(char) <= 0xDCFF for char in text):
                diagnostics.append(Finding(args.stdin, 1, "Input", "Input is not UTF-8. Prose was not checked.", ""))
                text = ""
            blocks = markdown_blocks(args.stdin, text)
            label_is_file = False
        elif args.files:
            blocks = []
            for name in args.files:
                text = read_source(Path(name), name, diagnostics)
                if text is not None:
                    blocks.extend(file_blocks(name, text))
        else:
            parser.error("give --base, --stdin, or at least one file")
        found = diagnostics + check_blocks(blocks, args.vocabulary)
    except subprocess.CalledProcessError as error:
        parser.error(f"git failed: {error.stderr.strip()}")
    except (OSError, ValueError) as error:
        parser.error(str(error))
    report(found, args.github, label_is_file)
    return 0


if __name__ == "__main__":
    try:
        configure(ROOT)
    except (OSError, ValueError) as error:
        print(f"check-writing.py: {error}", file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv))
