#import "layout.typ": *
#let row(url, name, kind: "") = el("a", attrs: (href: url), {text(name); el("span", kind)})
#let group(title, body) = el("section", {el("h2", title); body})
#page("Documentation", {
  el("section", attrs: (class: "hero"), {
    el("div", {
      el("small", "Formal languages  /  Isabelle/HOL")
      el("h1", [Ranked Transduction Grammars#linebreak()#emph[ for Linear-Bounded Transducers]])
      el("p", "Certified grammars compile to deterministic one-tape machines with linear workspace and polynomial running time. Explore the Isabelle/HOL proofs through word repetition and CommonMark 0.31.2 rendering.")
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
        row("Productions.html", "Ranked grammars")
        row("Equations.html", "Rule equations")
        row("Resources.html", "Compiler theorem and bounds")
        row("Core.html", "Generic tape model")
        row("Squaring.html", "Word repetition and optimal depth")
        row("Markdown.html", "CommonMark rulebook")
        row("Certification.html", "CommonMark certificate")
        row("Machine.html", "Compiled CommonMark machine")
        row("Agreement.html", "CommonMark agreement")
        row("Lower_Bounds.html", "Lower bounds")
        row("Specification.html", "Relational specification")
        row("Converter.html", "Executable converter")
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
