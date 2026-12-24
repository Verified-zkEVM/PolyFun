/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler
public import Std.Http

/-!
# A web server as a polynomial interface

`Examples.IO.Web` is the interface of a web server: a position is a request and its direction
is the reply. A website over an application interface `p` is a handler
`PFunctor.Handler (PFunctor.FreeM p) Web`, which answers each request with a program over `p`
that returns the reply. A program with no calls is a fixed page, such as an error page.
`PFunctor.Handler.comp`, defined in `PolyFun/PFunctor/Handler/Free.lean`, composes the website
with a handler of `p` in a monad `m` to give a `PFunctor.Handler m Web`. With `m := IO`,
`Examples.IO.Web.serve` runs that handler on a socket. With `m := StateM σ`, a test calls the
same handler with no socket.

Requests and replies hold strings and no connection state. A request does not include its
body. The server speaks HTTP/1.1 without TLS, so a deployment puts it behind a proxy that
terminates TLS.

## Main definitions

* `Examples.IO.Web.Request`, `Examples.IO.Web.Reply`: the parts of an HTTP exchange that a
  page reads and writes.
* `Examples.IO.Web`: the interface from requests to replies.
* `Examples.IO.Web.Reply.page`, `Examples.IO.Web.Reply.redirect`: an HTML reply and a redirect.
* `Examples.IO.Web.escape`: escape text for an HTML page.
* `Examples.IO.Web.parseCookies`: read the value of a `Cookie` header field.
* `Examples.IO.Web.serve`: answer HTTP requests on a socket with a handler in `IO`.
-/

@[expose] public section

namespace Examples.IO

namespace Web

/-- The parts of an HTTP request that a page reads. -/
structure Request where
  /-- The request method. -/
  method : Std.Http.Method := .get
  /-- The decoded segments of the path. The path `/people/ada` is `["people", "ada"]` and the
  path `/` is `[]`. -/
  path : List String := []
  /-- The decoded query parameters, in order. A parameter with no value has the value `""`. -/
  query : List (String × String) := []
  /-- The names and values of the cookies that the client sent, in order. -/
  cookies : List (String × String) := []

/-- The reply to a request. -/
structure Reply where
  /-- The status code. -/
  status : Std.Http.Status := .ok
  /-- Header fields to send in addition to the content type, as names and values. -/
  headers : List (String × String) := []
  /-- The HTML body. -/
  body : String := ""

/-- A reply with an HTML body. -/
def Reply.page (body : String) (status : Std.Http.Status := .ok) : Reply :=
  { status, body }

/-- A redirect to `location` with status 303, after which a browser requests `location` with
the method GET. `headers` holds further header fields, for example `Set-Cookie`. -/
def Reply.redirect (location : String) (headers : List (String × String) := []) : Reply :=
  { status := .seeOther, headers := ("Location", location) :: headers }

/-- Escape text for use in HTML element content and in a quoted attribute value. -/
def escape (text : String) : String :=
  text.foldl (init := "") fun escaped char ↦
    escaped ++ match char with
      | '&' => "&amp;"
      | '<' => "&lt;"
      | '>' => "&gt;"
      | '"' => "&quot;"
      | '\'' => "&#39;"
      | other => other.toString

/-- Read the value of a `Cookie` header field as names and values. A part with no `=` is
dropped. -/
def parseCookies (header : String) : List (String × String) :=
  (header.splitOn ";").filterMap fun part ↦
    match part.splitOn "=" with
    | name :: value :: rest =>
      some (name.trimAscii.toString, ("=".intercalate (value :: rest)).trimAscii.toString)
    | _ => none

end Web

/-- The interface of a web server. A position is a request and its direction is the reply. -/
def Web : PFunctor where
  A := Web.Request
  B _ := Web.Reply

namespace Web

/-- Read the method, path, query and cookies of a request line and its header fields. A query
parameter that does not decode is dropped. -/
def Request.ofHttp (head : Std.Http.Request.Head) : Request where
  method := head.method
  path := head.uri.path.toDecodedSegments.toList
  query := head.uri.query.toArray.toList.filterMap fun (name, value) ↦ do
    let value ← match value with
      | none => some ""
      | some value => value.decode
    return (← name.decode, value)
  cookies := match head.headers.get? Std.Http.Header.Name.cookie with
    | some value => parseCookies (toString value)
    | none => []

/-- Build the HTTP response of a reply. The result is `none` when a header name or value is not
valid in HTTP, for example a value that holds a line break. -/
def Reply.toHttp (reply : Reply) : Option Std.Http.Response.Builder :=
  reply.headers.foldlM (init := Std.Http.Response.withStatus reply.status)
    fun builder (name, value) ↦ builder.header? name value

/-- Answer HTTP/1.1 requests on `address` with `handler` until the process stops. Each request
is answered by one call of `handler`, and requests on different connections can run at the same
time. A reply with an invalid header field is answered with status 500. -/
def serve (address : Std.Net.SocketAddress) (handler : PFunctor.Handler IO Web) : IO Unit :=
  Std.Async.Async.block do
    let server ← Std.Http.Server.serve address <| Std.Http.Server.Handler.ofFn fun request ↦ do
      let reply ← (handler (Request.ofHttp request.line) : IO Reply)
      match reply.toHttp with
      | some builder => builder.html reply.body
      | none => Std.Http.Response.internalServerError.html ""
    server.waitShutdown

end Web

end Examples.IO
