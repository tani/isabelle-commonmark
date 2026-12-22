#import "layout.typ": *
#let row(url, name, kind: "") = el("a", attrs: (href: url), {text(name); el("span", kind)})
#let group(title, body) = el("section", {el("h2", title); body})
#page("Documentation", {
  el("section", attrs: (class: "hero"), {
    el("div", {
      el("small", "Formal languages  /  Isabelle/HOL")
      el("h1", [CommonMark to HTML#linebreak()#emph[ in Linear Workspace]])
      el("p", "How much memory does rendering Markdown need? Three independent Isabelle/HOL descriptions of CommonMark 0.31.2 are proved to agree: a relational specification, an executable converter and a deterministic tape machine whose work tape is linear in the input length.")
      panel("actions", {link("paper.html", "Read the paper →"); link("demo.html", "Try the converter →")})
    })
    el("figure", {
      html.frame({
        set text(fill: rgb("#175e52"), size: 16pt)
        align(center, stack(dir: ttb, spacing: 8pt,
          grid(columns: 8, inset: 8pt, stroke: .8pt + rgb("#175e52"),
            fill: (x,y) => if x == 3 {rgb("#f7b89e")}, .."⊢*mark*⊣".clusters()),
          [↑], box(radius: 24pt, inset: 10pt, fill: rgb("#175e52"), text(fill: white)[$delta(q,a)$]),
          [↓], raw("<em>mark</em>")))
      })
      el("figcaption", "Fig. 1   Work tape and output stream")
    })
  })
  el("section", attrs: (id: "library"), {
    el("small", "Documentation")
    panel("columns", {
      group("Paper & appendices", {
        row("paper.pdf", "Full paper", kind: "PDF")
        row("paper.html#appendix-A", "A. Notation and reading guide")
        for c in json("appendix.json") {row("paper.html#appendix-" + c.letter, c.letter + ". " + c.title)}
        row("notation.pdf", "Notation guide", kind: "PDF")
      })
      group("Formalization", {
        row("guide.html", "Proof guide")
        row("Agreement.html", "Main theorem ↗")
        row("Specification.html", "Relational specification")
        row("Converter.html", "Executable converter")
        row("Markdown.html", "CommonMark source grammar")
        row("Certification.html", "Grammar certification")
        row("Productions.html", "Grammar productions")
        row("Resources.html", "Compilation and resource bounds")
        row("Machine.html", "Tape machine")
        row("Core.html", "Generic tape model")
        row("Examples.html", "Work-bound examples")
        row("Scala_Export.html", "Scala export")
        row("theories.html", "All theories →")
      })
      group("Reproduction", {
        row("overview.html", "Build instructions")
        row("results.txt", "Verification results", kind: "TXT")
        row("spec.json", "652 specification examples", kind: "JSON")
        row("paper.zip", "Editable Typst project", kind: "ZIP")
        row("inventory.tsv", "Declaration index", kind: "TSV")
        row("SHA256SUMS", "Source checksums")
        row(repo + "/tree/main/generated/code", "Generated Scala ↗")
      })
    })
  })
})
