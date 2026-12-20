theory Syntax_Decode
imports Syntax_Word Event_Decode
begin

section \<open>Reconstructing a document from the emitted word\<close>

type_synonym decoded_fields = "nat option list \<times> span_cell list event list"

fun collect_syntax :: "syntax_cell \<Rightarrow> decoded_fields \<Rightarrow> decoded_fields" where
 "collect_syntax (Inl c) (ds,es) = (c#ds,es)"
| "collect_syntax (Inr None) z = z"
| "collect_syntax (Inr (Some (Inl d))) (ds,es) = (ds,Inl d#es)"
| "collect_syntax (Inr (Some (Inr None))) (ds,es) = (ds,Inr []#es)"
| "collect_syntax (Inr (Some (Inr (Some c)))) (ds,Inr cs#es) = (ds,Inr (c#cs)#es)"
| "collect_syntax _ z = z"

definition read_nodes :: "span_cell list \<Rightarrow> inline list" where
 "read_nodes w = (case fold act_span w [] of [NodesValue xs] \<Rightarrow> xs | _ \<Rightarrow> [])"

definition decodeDoc :: "syntax_cell list \<Rightarrow> documentCM" where
 "decodeDoc w = (case foldr collect_syntax w ([],[]) of (ds,es) \<Rightarrow>
      (unpack_refs ds, unstream (map (onText read_nodes) es)))"

lemma read_nodes_inverse [simp]: "read_nodes (enc_nodes xs) = xs"
 by (simp add: read_nodes_def enc_nodes_inverse)

lemma refs_read:
 "foldr collect_syntax (writeRefs ds) ([],es) = (encode_refs ds,es)"
proof -
 have "foldr collect_syntax (map Inl w) ([],es) = (w,es)" for w
   by (induction w) simp_all
 then show ?thesis by (simp add: writeRefs_def)
qed

lemma spans_read:
 "foldr collect_syntax (writeSpans xs) ([],es) = ([],Inr (enc_nodes xs)#es)"
proof -
 have "foldr collect_syntax (map (\<lambda>c. outSpan (Some c)) w) ([],Inr []#es) = ([],Inr w#es)" for w
   by (induction w) simp_all
 then show ?thesis by (simp add: writeSpans_def)
qed

lemma tree_read:
 "foldr collect_syntax (writeTree es) ([],[]) = ([],map (onText enc_nodes) es)"
 by (induction es rule: writeTree.induct) (simp_all add: spans_read)

lemma nodes_events_read:
 "map (onText read_nodes) (map (onText enc_nodes) (es :: inline list event list)) = es"
 by (induction es rule: writeTree.induct) simp_all

theorem decode_encode_doc [simp]: "decodeDoc (encodeDoc d) = d"
 unfolding decodeDoc_def encodeDoc_def
 by (simp only: foldr_append tree_read refs_read prod.case nodes_events_read
        unpack_encode_refs unstream_streamB prod.collapse)

end
