#import "layout.typ": *
#let button(id, title, ..attrs) = el("button", attrs: (id: id, ..attrs.named()), title)
#page("Parser", demo: true, {
  panel("intro", {
    el("div", {el("h1", "CommonMark"); el("p", "From Markdown to HTML with a grammar written in Isabelle/HOL.")})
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
    el("p", [Isabelle exports the grammar to Scala. Scala.js runs it in a browser worker, keeping your input on this device.
      The #link("CommonMark_Classical.html")[linear workspace theorem] establishes the existence of a tape machine computing the same function. It gives no memory bound for this JavaScript implementation.])
  })
})
