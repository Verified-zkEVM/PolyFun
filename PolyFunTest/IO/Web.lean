/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.IO.Web
public import PolyFun.PFunctor.Handler.Free
meta import Examples.IO.Web
meta import PolyFun.PFunctor.Handler.Free

/-!
# A website answered without a socket

A website over a counter interface is composed with a counter held in `StateM` and called as a
function from requests to replies. The checks also cover the conversion from an HTTP request
line and header fields, HTML escaping, cookie parsing, and the rejection of an invalid header
field.
-/

@[expose] public section

namespace PolyFunTest.IO

open Examples.IO PFunctor

/-- A counter: add one and answer with the new count, or read the count. -/
inductive CounterOp where
  | bump
  | read

/-- The counter interface. Both requests answer with a count. -/
def Counter : PFunctor where
  A := CounterOp
  B _ := Nat

/-- A counter held in `StateM`. -/
def counterHandler : Handler (StateM Nat) Counter where
  toFun
    | .bump => modifyGet fun count ↦ (count + 1, count + 1)
    | .read => get

/-- A website over the counter: a page that shows the count, a request that bumps it and
redirects, and a fixed page for every other request. -/
def counterPage (request : Web.Request) : FreeM Counter Web.Reply :=
  match request.method, request.path with
  | .get, [] => do
    let count : Nat ← FreeM.lift (P := Counter) .read
    return .page s!"<p>{count}</p>"
  | .post, ["bump"] => do
    let _ ← FreeM.lift (P := Counter) .bump
    return .redirect "/"
  | _, _ => pure (.page "<p>not found</p>" .notFound)

/-- The website composed with the counter in memory. -/
def counterSite (request : Web.Request) : StateM Nat Web.Reply :=
  (counterHandler.comp ⟨counterPage⟩ : Handler (StateM Nat) Web) request

/-- Check the website and the pure helpers. -/
def webChecks : IO Unit := do
  let check (name : String) (ok : Bool) : IO Unit :=
    unless ok do throw (IO.userError s!"failed: {name}")
  let (replies, count) := Id.run <| StateT.run (s := 0) <| List.mapM counterSite [
    { method := .post, path := ["bump"] }, { method := .post, path := ["bump"] },
    { method := .get }, { method := .get, path := ["missing"] }]
  match replies with
  | [bump, _, home, missing] =>
    check "a bump redirects" <|
      bump.status == .seeOther && bump.headers == [("Location", "/")]
    check "the page shows the count" (home.body == "<p>2</p>" && home.status == .ok)
    check "an unknown path is a fixed page" (missing.status == .notFound)
  | _ => throw (IO.userError "the site did not answer every request")
  check "only bumps change the count" (count == 2)
  check "text is escaped" <|
    Web.escape "<a href=\"x\">Tom & 'Jerry'</a>" ==
      "&lt;a href=&quot;x&quot;&gt;Tom &amp; &#39;Jerry&#39;&lt;/a&gt;"
  check "cookies are read" <|
    Web.parseCookies "beer=abc; theme=a=b;flag" == [("beer", "abc"), ("theme", "a=b")]
  let request := Web.Request.ofHttp <|
    (Std.Http.Request.new.method .post |>.uri! "/people/al%20ice?q=a+b&flag"
      |>.header! "Cookie" "beer=abc" |>.header! "Cookie" "theme=a=b").line
  check "a request line is read" <|
    request.method == .post && request.path == ["people", "al ice"] &&
      request.query == [("q", "a b"), ("flag", "")] &&
      request.cookies == [("beer", "abc"), ("theme", "a=b")]
  check "a valid header field is accepted" <|
    (Web.Reply.redirect "/" [("Set-Cookie", "beer=abc; Path=/")]).toHttp.isSome
  check "a header value with a line break is rejected" <|
    (Web.Reply.redirect "/\r\nSet-Cookie: beer=stolen").toHttp.isNone
  IO.println "web interface: ok"

/-- info: web interface: ok -/
#guard_msgs in
#eval webChecks

end PolyFunTest.IO
