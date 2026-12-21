#let el = html.elem
#let panel(cls, body) = el("div", attrs: (class: cls), body)
#let repo = "https://github.com/tani/isabelle-commonmark"
#let page(title, demo: false, body) = el("html", attrs: (lang: "en"), {
  el("head", {
    el("meta", attrs: (charset: "utf-8"))
    el("meta", attrs: (name: "viewport", content: "width=device-width, initial-scale=1"))
    el("title", title + " · Isabelle CommonMark")
    if demo {
      el("meta", attrs: ("http-equiv": "Content-Security-Policy", content: "default-src 'none'; script-src 'self'; worker-src 'self'; connect-src 'self'; style-src 'self'; base-uri 'none'; form-action 'none'"))
      el("script", attrs: (type: "module", src: "app.js"), [])
    }
    el("link", attrs: (rel: "stylesheet", href: if demo {"style.css"} else {"site.css"}))
  })
  el("body", {
    el("header", {
      el("a", attrs: (class: "brand", href: "index.html"), [#el("b", "⊢") Isabelle CommonMark])
      el("nav", {
        link("index.html#library", "Documents")
        if not demo {link("demo.html", "Demo")}
        link(repo, "GitHub ↗")
      })
    })
    el("main", body)
    el("footer", {
      el("span", "Masaya Taniguchi · CommonMark 0.31.2")
      el("nav", {link("LICENSE", "GPL-3.0-or-later"); link("NOTICE", "Credits"); link("Isabelle-Typst-LICENSE.txt", "Isabelle/Typst"); link("THIRD_PARTY_NOTICES.txt", "Notices")})
    })
  })
})
