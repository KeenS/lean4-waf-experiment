/-
An HTML handler returns `Html`. `htmlResponse` puts a status and a header list
around that tree. The body is the UTF-8 of `render page`.
`Content-Type` is `text/html; charset=utf-8`.
`Content-Length` is `(render page).utf8ByteSize`.
`serializeResponse` appends those body bytes after the head, so `render_wellFormed`
and `escapeText_no_markup` apply to what goes on the wire.
-/

import Web.Render
import Web.Http.Message
import Web.Http.Framing

namespace Web

open Http

/-- A handler answers with an HTML tree. -/
abbrev HtmlHandler := Request → Html

/-- `Content-Type: text/html; charset=utf-8`. -/
def htmlContentType : Field where
  name := HeaderName.contentType
  value := ⟨"text/html; charset=utf-8", by native_decide⟩

/-- Headers other than `Content-Type`. The HTML response supplies that field itself. -/
def dropContentType : List Field → List Field
  | [] => []
  | f :: fs =>
    if f.name == HeaderName.contentType then dropContentType fs
    else f :: dropContentType fs

/-- Headers other than `Content-Length`. The HTML response supplies that field itself. -/
def dropContentLength : List Field → List Field
  | [] => []
  | f :: fs =>
    if f.name == HeaderName.contentLength then dropContentLength fs
    else f :: dropContentLength fs

/-- Status and headers wrap the rendered page.
`Content-Type` is the HTML media type, and `Content-Length` is the UTF-8 size of `render page`. -/
def htmlResponse (status : Status) (headers : List Field) (page : Html) : Response where
  status := status
  headers :=
    htmlContentType ::
      contentLengthField (render page).utf8ByteSize ::
        dropContentLength (dropContentType headers)
  body := (render page).toByteArray

private theorem contentType_match :
    HeaderName.contentType.eqIgnoreCase HeaderName.contentType = true := by
  simp [HeaderName.eqIgnoreCase]

/-- The response keeps the given status, keeps every header except `Content-Type` and `Content-Length`, and its body is `render page`. -/
theorem htmlResponse_wraps (status : Status) (headers : List Field) (page : Html) :
    (htmlResponse status headers page).status = status ∧
      (htmlResponse status headers page).headers =
        htmlContentType ::
          contentLengthField (render page).utf8ByteSize ::
            dropContentLength (dropContentType headers) ∧
      (htmlResponse status headers page).body = (render page).toByteArray := by
  simp [htmlResponse]

/-- `Content-Type` is `text/html; charset=utf-8`. -/
theorem htmlResponse_contentType (status : Status) (headers : List Field) (page : Html) :
    lookup (htmlResponse status headers page).headers HeaderName.contentType =
      some htmlContentType.value := by
  simp [htmlResponse, lookup, htmlContentType, contentType_match]

private theorem length_match :
    HeaderName.contentLength.eqIgnoreCase HeaderName.contentLength = true := by
  simp [HeaderName.eqIgnoreCase]

private theorem type_ne_length :
    HeaderName.contentType.eqIgnoreCase HeaderName.contentLength = false := by
  native_decide

/-- `Content-Length` equals `(render page).utf8ByteSize`. -/
theorem htmlResponse_contentLength (status : Status) (headers : List Field) (page : Html) :
    lookup (htmlResponse status headers page).headers HeaderName.contentLength =
      some (contentLengthField (render page).utf8ByteSize).value ∧
      (contentLengthField (render page).utf8ByteSize).value.value.toNat? =
        some (render page).utf8ByteSize := by
  have hlen := contentLengthField_toNat (render page).utf8ByteSize
  simp [htmlResponse, lookup, htmlContentType, type_ne_length, length_match, hlen]

/-- Run a handler and wrap the `Html` it returns. -/
def serveHtml (status : Status) (headers : List Field) (handler : HtmlHandler)
    (req : Request) : Response :=
  htmlResponse status headers (handler req)

/-- `serveHtml` uses the handler's tree as the body, under the given status and the HTML `Content-Type`. -/
theorem serveHtml_wraps (status : Status) (headers : List Field) (handler : HtmlHandler)
    (req : Request) :
    (serveHtml status headers handler req).status = status ∧
      (serveHtml status headers handler req).headers =
        htmlContentType ::
          contentLengthField (render (handler req)).utf8ByteSize ::
            dropContentLength (dropContentType headers) ∧
      (serveHtml status headers handler req).body = (render (handler req)).toByteArray := by
  simp [serveHtml, htmlResponse]

theorem serveHtml_contentType (status : Status) (headers : List Field) (handler : HtmlHandler)
    (req : Request) :
    lookup (serveHtml status headers handler req).headers HeaderName.contentType =
      some htmlContentType.value := by
  simp [serveHtml, htmlResponse_contentType]

theorem serveHtml_contentLength (status : Status) (headers : List Field) (handler : HtmlHandler)
    (req : Request) :
    lookup (serveHtml status headers handler req).headers HeaderName.contentLength =
      some (contentLengthField (render (handler req)).utf8ByteSize).value ∧
      (contentLengthField (render (handler req)).utf8ByteSize).value.value.toNat? =
        some (render (handler req)).utf8ByteSize := by
  simpa [serveHtml] using htmlResponse_contentLength status headers (handler req)

/-- The bytes after the head are the UTF-8 of `render page`, and those characters are well-formed. -/
theorem htmlResponse_wire (status : Status) (headers : List Field) (page : Html) :
    serializeResponse (htmlResponse status headers page) =
      (responseHead (htmlResponse status headers page)).toByteArray ++
        (render page).toByteArray ∧
      WellFormed (render page) := by
  refine ⟨?_, render_wellFormed page⟩
  simp [serializeResponse, htmlResponse]

/-- A text node is sent as `escapeText`, which contains no raw markup. -/
theorem htmlResponse_text_wire (status : Status) (headers : List Field) (s : String) :
    serializeResponse (htmlResponse status headers (.text s)) =
      (responseHead (htmlResponse status headers (.text s))).toByteArray ++
        (escapeText s).toByteArray ∧
      SafeText (escapeText s).toList := by
  refine ⟨?_, escapeText_no_markup s⟩
  simp [serializeResponse, htmlResponse, render_text]

theorem serveHtml_wire (status : Status) (headers : List Field) (handler : HtmlHandler)
    (req : Request) :
    serializeResponse (serveHtml status headers handler req) =
      (responseHead (serveHtml status headers handler req)).toByteArray ++
        (render (handler req)).toByteArray ∧
      WellFormed (render (handler req)) := by
  simpa [serveHtml] using htmlResponse_wire status headers (handler req)

theorem serveHtml_text_wire (status : Status) (headers : List Field) (s : String)
    (req : Request) :
    serializeResponse (serveHtml status headers (fun _ => .text s) req) =
      (responseHead (serveHtml status headers (fun _ => .text s) req)).toByteArray ++
        (escapeText s).toByteArray ∧
      SafeText (escapeText s).toList := by
  simpa [serveHtml] using htmlResponse_text_wire status headers s

private def hostField : Field :=
  { name := HeaderName.host, value := ⟨"ex", by native_decide⟩ }

private def hi : Html := .el .p [] [.text "hi<"]

private def plainType : Field :=
  { name := HeaderName.contentType, value := ⟨"text/plain", by native_decide⟩ }

private def oldLength : Field :=
  { name := HeaderName.contentLength, value := ⟨"9", by native_decide⟩ }

#guard (htmlResponse Status.notFound [hostField] hi).status == Status.notFound
#guard (htmlResponse Status.notFound [hostField] hi).headers ==
  [htmlContentType, contentLengthField (render hi).utf8ByteSize, hostField]
#guard (htmlResponse Status.ok [plainType, oldLength, hostField] hi).headers ==
  [htmlContentType, contentLengthField (render hi).utf8ByteSize, hostField]
#guard lookup (htmlResponse Status.ok [] hi).headers HeaderName.contentType ==
  some htmlContentType.value
#guard (lookup (htmlResponse Status.ok [] hi).headers HeaderName.contentLength).map
    (·.value.toNat?) ==
  some (some (render hi).utf8ByteSize)
#guard (htmlResponse Status.ok [] hi).body == (render hi).toByteArray
#guard (serveHtml Status.ok [] (fun _ => .text "<b>") (Request.get Target.root)).body ==
  "&lt;b&gt;".toByteArray
#guard serializeResponse (htmlResponse Status.ok [] hi) ==
  (responseHead (htmlResponse Status.ok [] hi)).toByteArray ++ (render hi).toByteArray
#guard serializeResponse (serveHtml Status.ok [] (fun _ => .text "<b>") (Request.get Target.root)) ==
  (responseHead (serveHtml Status.ok [] (fun _ => .text "<b>") (Request.get Target.root))).toByteArray ++
    "&lt;b&gt;".toByteArray

end Web
