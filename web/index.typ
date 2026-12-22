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
        for c in json("appendix.json").chapters {row("paper.html#appendix-" + c.letter, c.letter + ". " + c.title)}
        row("notation.pdf", "Notation guide", kind: "PDF")
      })
      group("Formalization", {
        row("guide.html", "Proof guide")
        row("Machine.html", "I. Local bounded transducers")
        row("Transduction.html", "I. Endmarked transducers")
        row("Resources.html", "I. Space, time and output")
        row("Crossing.html", "I. Crossing sequences")
        row("Productions.html", "II. Ranked grammars")
        row("Equations.html", "II. Rule equations")
        row("Grammar_Resources.html", "II. Compiler theorem and bounds")
        row("Squaring.html", "II. Word repetition and optimal depth")
        row("Markdown.html", "III. CommonMark rulebook")
        row("Specification.html", "III. Relational specification")
        row("Converter.html", "III. Executable converter")
        row("Certification.html", "III. CommonMark certificate")
        row("CM_Machine.html", "III. Compiled CommonMark machine")
        row("Agreement.html", "III. CommonMark agreement")
        row("Upper_Bounds.html", "III. Upper bounds")
        row("Lower_Bounds.html", "III. Lower bounds")
        row("Classification.html", "III. Classification")
        row("Scala_Export.html", "III. Scala export")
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
