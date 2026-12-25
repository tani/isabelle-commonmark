#import "layout.typ": *
#let row(url, name, kind: "") = el("a", attrs: (href: url), {text(name); el("span", kind)})
#let group(title, body) = el("section", {el("h2", title); body})
#page("Documentation", {
  el("section", attrs: (class: "hero"), {
    el("div", {
      el("small", "Formal languages  /  Isabelle/HOL")
      el("h1", [Ranked Transduction Grammars#linebreak()#emph[ for Linear-Bounded Transducers]])
      el("p", "One CommonMark grammar defines the translation, runs in the browser and compiles to a deterministic one-tape machine. Explore the Isabelle/HOL proofs of agreement and the machine’s resource bounds.")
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
        row("LBT_Machine.html", "I. Local bounded transducers")
        row("Transduction.html", "I. Endmarked transducers")
        row("LBT_Resources.html", "I. Space, time and output")
        row("Crossing_Sequences.html", "I. Crossing sequences")
        row("Productions.html", "II. Ranked grammars")
        row("Rulebook_Equations.html", "II. Rule equations")
        row("Phrase_Evaluation.html", "II. Rank-checked interpreter")
        row("Evaluator_Correctness.html", "II. Execution correctness")
        row("Optimized_Evaluation.html", "II. Optimized execution")
        row("Grammar_Trace.html", "II. Derivation traces")
        row("Grammar_Contracts.html", "II. Verification rules")
        row("Grammar_Resources.html", "II. Compiler theorem and bounds")
        row("Squaring.html", "II. Word repetition and optimal depth")
        row("Markdown.html", "III. CommonMark rulebook")
        row("Denotation.html", "III. CommonMark relation")
        row("Markdown_Certification.html", "III. CommonMark certification")
        row("CM_Machine.html", "III. Compiled CommonMark machine")
        row("Agreement.html", "III. CommonMark agreement")
        row("Observation.html", "III. Document trees from traces")
        row("Derivation_Checker.html", "III. Derivation checker")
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
