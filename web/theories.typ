#import "layout.typ": *
#let name = sys.inputs.at("name", default: "")
#set raw(syntaxes: ("isabelle.sublime-syntax",))
#page(if name == "theories" {"Theory browser"} else {name}, {
  if name == "theories" {
    el("h1", "Isabelle theories")
    for c in json("t/index.json") {
      el("h2", c.title + " (session " + c.session + ")")
      for t in c.theories {el("p", [#link(t.name + ".html", t.name) · #t.title])}
    }
  } else {
    let m = json("t/" + name + ".json")
    el("h2", m.title)
    el("p", "Session " + m.session)
    link("theories.html", "All theories") + [ · ] + link(repo + "/blob/main/" + m.path, m.path)
    el("p", {for dep in m.deps {link(dep + ".html", dep); [ ]}})
    raw(m.source, block: true, lang: "isabelle")
  }
})
