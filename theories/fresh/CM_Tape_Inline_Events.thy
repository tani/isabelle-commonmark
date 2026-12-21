theory CM_Tape_Inline_Events
  imports CM_Tape_Events
begin

definition title_events :: "source option \<Rightarrow> event list" where
  "title_events t = (case t of None \<Rightarrow> [] | Some w \<Rightarrow>
    if w = [] then [] else [Mark TitleOpen] @ map Glyph w @ [Mark AttrClose])"

primrec inline_events :: "bool \<Rightarrow> inline \<Rightarrow> event list" and
  inline_stream :: "bool \<Rightarrow> inline list \<Rightarrow> event list" where
  "inline_events plain (Text s) = map Glyph s"
| "inline_events plain SoftBreak = [Verbatim (scalar_of (if plain then 32 else 10))]"
| "inline_events plain HardBreak = (if plain then [Verbatim (scalar_of 32)]
    else [Mark BreakTag, Verbatim (scalar_of 10)])"
| "inline_events plain (CodeSpan s) = (if plain then map Glyph s
    else [Mark CodeOpen] @ map Glyph s @ [Mark CodeClose])"
| "inline_events plain (RawInline s) = (if plain then map Glyph s else map Verbatim s)"
| "inline_events plain (Emphasis xs) = (if plain then inline_stream plain xs
    else [Mark EmOpen] @ inline_stream plain xs @ [Mark EmClose])"
| "inline_events plain (Strong xs) = (if plain then inline_stream plain xs
    else [Mark StrongOpen] @ inline_stream plain xs @ [Mark StrongClose])"
| "inline_events plain (Link t xs) = (if plain then inline_stream plain xs
    else [Mark LinkOpen] @ map UrlChar (destination t) @ [Mark AttrClose] @
      title_events (link_title t) @ [Mark TagEnd] @ inline_stream plain xs @ [Mark AnchorClose])"
| "inline_events plain (Image t xs) = (if plain then inline_stream plain xs
    else [Mark ImageOpen] @ map UrlChar (destination t) @ [Mark AltOpen] @
      inline_stream True xs @ [Mark AttrClose] @ title_events (link_title t) @ [Mark ImageClose])"
| "inline_stream plain [] = []"
| "inline_stream plain (x # xs) = inline_events plain x @ inline_stream plain xs"

end
