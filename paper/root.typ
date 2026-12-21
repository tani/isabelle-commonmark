#import "isabelle.typ": article
#set document(author: "Masaya Taniguchi")
#show: article.with(title: "CommonMark to HTML in Linear Workspace",
  subtitle: "A Mechanized Transducer Construction in Isabelle/HOL")
Masaya Taniguchi
#context if target() == "html" {
  html.elem("nav", [#link("index.html")[Home] · #link("paper.pdf")[PDF] · #link("theories.html")[Theory browser]])
}
#include "main.typ"

#let chapter(id, title) = context {
  if target() == "html" {html.elem("h1", attrs: (id: "appendix-" + id), [#id. #title])}
  else {pagebreak(); heading(level: 1, numbering: none, [#id. #title])}
}
#set heading(numbering: none)
#chapter("A", "Reading the specification")
#include "notation.typ"
== Checked rules
#import "isabelle.typ": isa, data
#for (i, x) in data.enumerate() { if x.kind == "thm" {block(isa(i))} }
#include "guide.typ"
#for chapter-data in json("appendix.json") {
  chapter(chapter-data.letter, chapter-data.title)
  for (i, section) in chapter-data.sections.enumerate() {
    heading(level: 2, [#(chapter-data.letter).#(i+1) #section.title])
    context if target() == "html" {
      link(section.name + ".html", section.path)
    } else {raw(section.path)}
    set text(size: 8pt)
    set par(leading: 0.38em, justify: false)
    for row in section.rows {
      let code = str(row.line) + "  " + row.body
      raw(code, block: true, lang: "isabelle")
    }
  }
}
