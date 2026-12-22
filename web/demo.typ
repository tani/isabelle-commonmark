#import "layout.typ": *
#let button(id, title, ..attrs) = el("button", attrs: (id: id, ..attrs.named()), title)
#page("Parser", demo: true, {
  panel("intro", {
    el("div", {el("h1", "CommonMark"); el("p", "Markdown to HTML with the converter verified in Isabelle/HOL.")})
    el("label", [Example #el("select", attrs: (id: "example"), {
      for s in ("Reference links", "Nested blocks", "Code and escapes", "Unicode") {el("option", s)}
    })])
  })
  panel("editors", {
    el("section", {
      panel("bar", {el("label", attrs: ("for": "source"), "Markdown"); button("clear", "Clear")})
      el("textarea", attrs: (id: "source", spellcheck: "false", autocapitalize: "off", placeholder: "Write Markdown here…"), [])
      panel("bottom", {el("span", attrs: (id: "count"), []); el("span", "Local input")})
    })
    el("section", {
      panel("bar", {
        el("div", {button("previewTab", "Preview", aria-pressed: "true"); button("htmlTab", "HTML", aria-pressed: "false")})
        button("copy", "Copy HTML", disabled: "")
      })
      el("article", attrs: (id: "preview", aria-label: "Safe preview"), [])
      el("pre", attrs: (id: "html", hidden: ""), [])
      panel("bottom", el("span", attrs: (role: "status", id: "status"), "Loading Scala.js…"))
    })
  })
  el("p", attrs: (class: "note"), "Preview shows safe formatting only. Open HTML for the exact output, including raw tags and URLs.")
  el("aside", {
    el("h2", "What runs here?")
    el("p", [The CLI and this browser worker run the same Scala interpreter exported from Isabelle. Your input stays on this device.
      Isabelle proves that interpreting the CommonMark grammar and compiling it to a tape machine give the same HTML. The linear space bound applies to the machine, not to JavaScript.])
  })
})
