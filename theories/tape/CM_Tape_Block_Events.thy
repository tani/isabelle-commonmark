theory CM_Tape_Block_Events
  imports CM_Tape_Events
begin

fun event_digits :: "nat \<Rightarrow> source" where
  "event_digits n = (if n < 10 then [scalar_of (48+n)]
    else event_digits (n div 10) @ [scalar_of (48+n mod 10)])"

definition event_blank :: "scalar \<Rightarrow> bool" where
  "event_blank c = (let n = point c in n = 32 \<or> (9 \<le> n \<and> n \<le> 13))"

definition class_events :: "source \<Rightarrow> event list" where
  "class_events info = (case takeWhile (\<lambda>c. \<not> event_blank c) info of
    [] \<Rightarrow> [] | w \<Rightarrow> [Mark ClassOpen] @ map Glyph w @ [Mark AttrClose])"

definition list_open_events :: "nat option \<Rightarrow> event list" where
  "list_open_events st = (case st of None \<Rightarrow> [Mark UlOpen, Verbatim (scalar_of 10)]
    | Some n \<Rightarrow> (if n = 1 then [Mark OlOpen, Verbatim (scalar_of 10)]
      else [Mark OlStart] @ map Verbatim (event_digits n) @
        [Mark AttrClose, Mark TagEnd, Verbatim (scalar_of 10)]))"

definition list_close_events :: "nat option \<Rightarrow> event list" where
  "list_close_events st = [Mark (case st of None \<Rightarrow> UlClose | Some _ \<Rightarrow> OlClose), Verbatim (scalar_of 10)]"

primrec block_events :: "('a \<Rightarrow> event list) \<Rightarrow> bool \<Rightarrow> 'a block \<Rightarrow> event list"
  and block_stream :: "('a \<Rightarrow> event list) \<Rightarrow> bool \<Rightarrow> 'a block list \<Rightarrow> event list"
  and item_stream :: "('a \<Rightarrow> event list) \<Rightarrow> bool \<Rightarrow> 'a block list list \<Rightarrow> event list"
where
  "block_events f tight (Paragraph xs) = (if tight then f xs else [FreshLine, Mark POpen] @ f xs @ [Mark PClose, Verbatim (scalar_of 10)])"
| "block_events f tight (Heading n xs) = [FreshLine, Mark HeadingOpen] @ map Verbatim (event_digits n) @ [Mark TagEnd] @ f xs @ [Mark HeadingClose] @ map Verbatim (event_digits n) @ [Mark TagEnd, Verbatim (scalar_of 10)]"
| "block_events f tight ThematicBreak = [FreshLine, Mark Hr, Verbatim (scalar_of 10)]"
| "block_events f tight (CodeBlock info body) = [FreshLine, Mark CodeBlockOpen] @ class_events info @ [Mark TagEnd] @ map Glyph body @ [Mark CodeBlockClose, Verbatim (scalar_of 10)]"
| "block_events f tight (RawBlock s) = [FreshLine] @ map Verbatim s @ [FreshLine]"
| "block_events f tight (BlockQuote bs) = [FreshLine, Mark QuoteOpen, Verbatim (scalar_of 10)] @ block_stream f False bs @ [FreshLine, Mark QuoteClose, Verbatim (scalar_of 10)]"
| "block_events f tight (ListBlock st tg its) = [FreshLine] @ list_open_events st @ item_stream f tg its @ [FreshLine] @ list_close_events st"
| "block_stream f tight [] = []"
| "block_stream f tight (b # bs) = block_events f tight b @ block_stream f tight bs"
| "item_stream f tight [] = []"
| "item_stream f tight (bs # its) = [Mark ItemOpen] @ block_stream f tight bs @ [Mark ItemClose, Verbatim (scalar_of 10)] @ item_stream f tight its"

end
