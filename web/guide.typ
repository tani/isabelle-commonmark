#show heading: it => html.elem("h" + str(it.level), attrs: (id: str(it.label)), it.body)
#import "layout.typ": *
#show math.equation: it => if it.block {html.frame(it)} else {el("span", html.frame(it))}
#page("Guide", el("article", if sys.inputs.name == "overview" {
  include "overview-body.typ"
} else {
  include "guide-body.typ"
}))
