theory Scanner_Word
imports Compact_Scan
begin

section \<open>Reading a scanner tape without expanding its bracket stack\<close>

definition scan_word :: "compact_scanner \<Rightarrow> scanner_cell list" where
 "scan_word z = Inl (fst z) #
   map Inr (map Inl (snd (snd z)) @ map Inr (enc_stack (fst (snd z))))"

lemma squash_word [simp]: "scan_word (squash xs s) = enc_scanner xs s"
 by (simp add: squash_def scan_word_def enc_scanner_def)

fun unpack_scan_fields ::
 "scanner_cell \<Rightarrow> bracket_cell list \<times> span_cell list \<Rightarrow> bracket_cell list \<times> span_cell list" where
 "unpack_scan_fields (Inr (Inl c)) (w,y) = (c#w,y)"
| "unpack_scan_fields (Inr (Inr c)) (w,y) = (w,c#y)"
| "unpack_scan_fields (Inl _) z = z"

definition read_stack :: "span_cell list \<Rightarrow> stack" where
 "read_stack w = (case fold act_span w [] of [StackValue ps] \<Rightarrow> ps | _ \<Rightarrow> [])"

fun unpack_scan :: "scanner_cell list \<Rightarrow> compact_scanner" where
 "unpack_scan (Inl c#w) = (case foldr unpack_scan_fields w ([],[]) of
      (bs,vs) \<Rightarrow> (c,read_stack vs,bs))"
| "unpack_scan _ = (lf,[],[])"

lemma unpack_pieces:
 "foldr unpack_scan_fields (map Inr (map Inr ys)) ([],[]) = ([],ys)"
 by (induction ys) simp_all

lemma unpack_brackets:
 "foldr unpack_scan_fields (map Inr (map Inl xs)) ([],ys) = (xs,ys)"
 by (induction xs) simp_all

lemma unpack_scan_inverse:
 assumes "\<forall>p\<in>set (pieces s). run_canonical p"
 shows "unpack_scan (enc_scanner xs s) = squash xs s"
 unfolding enc_scanner_def squash_def
 by (simp only: unpack_scan.simps map_append foldr_append unpack_pieces unpack_brackets
       prod.case read_stack_def enc_stack_inverse[OF assms] list.case span_value.case)

end
