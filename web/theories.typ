#import "layout.typ": *
#let name = sys.inputs.at("name", default: "")
#let modules = json("theories.json")
#set raw(syntaxes: ("isabelle.sublime-syntax",))
#let entry(m) = link(m.name + ".html", m.name)
#page(if name == "theories" {"Theory browser"} else {name}, {
  if name == "theories" {
    el("h1", "Isabelle theories")
    for c in json("appendix.json") {
      el("h2", c.title)
      for s in c.sections {el("p", [#entry(s) · #s.title])}
    }
  } else {
    let m = modules.find(m => m.name == name)
    el("h2", m.title)
    link("theories.html", "All theories") + [ · ] + link(repo + "/blob/main/" + m.path, m.path)
    el("p", {for dep in m.deps {link(dep + ".html", dep); [ ]}})
    raw(m.source, block: true, lang: "isabelle")
  }
})
