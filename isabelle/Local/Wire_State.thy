theory Wire_State
imports CommonMark_LBT.Classical_CommonMark
begin

section \<open>A scanner with explicit source suffixes\<close>

type_synonym bracketStateW = "glyphs \<times> nat \<times> bool \<times> nat"
type_synonym frontStateW = "glyphs \<times> nat \<times> span_cell list \<times> nat \<times> bracketStateW list \<times> nat"
type_synonym frontInputW = "nat option list \<times> glyphs \<times> scanner"

fun bracketState :: "bracket \<Rightarrow> bracketStateW" where
 "bracketState (Bracket ys h img e) = (ys,h,img,e)"

definition frontState :: "scanner \<Rightarrow> frontStateW" where
 "frontState s = (suffixI s, prior s, enc_stack (pieces s), heightI s,
                  map bracketState (brackets s), epoch s)"

lemma front_originW:
 assumes h: "frontDomainL t (d,x,s)"
 obtains i where "i < length x" "s = truncateL (scanned t (map fst (unpack_refs d)) x i)"
   "set d \<subseteq> ref_alphabet t" "valid_ref_word t x"
proof -
 obtain i e js where i: "i < length x" "s = truncateL (scanned t (map fst (unpack_refs d)) x i)"
    and r: "reachableL t (ScannerStore d e x (()#js)
      (enc_scanner x (scanned t (map fst (unpack_refs d)) x i)))"
   using h unfolding frontDomainL_def nextDomainL_def case_prod_conv Let_def by blast
 show thesis by (rule that[OF i]) (use reachableL_valid[OF r] in simp_all)
qed

lemma advance_bracketsW:
 "length (brackets (advanceI t ks s)) \<le> Suc (length (brackets s))"
proof -
 have push: "brackets (pushPiece s p a rs) = brackets s" for p a rs
   by (simp add: pushPiece_def)
 have plain: "brackets (plainStep s c cs) = brackets s" for c cs
   by (simp add: plainStep_def Let_def push)
 have marker: "brackets (markerStep t s c cs) = brackets s" for c cs
   by (simp add: markerStep_def Let_def push)
 have space: "brackets (spaceStep s cs) = brackets s" for cs
   by (simp add: spaceStep_def Let_def push split: if_splits)
 have code_arm: "brackets (codeStep s cs) = brackets s" for cs
   by (simp add: codeStep_def Let_def push split: option.splits prod.splits)
 have angle: "brackets (angleStep s cs) = brackets s" for cs
   by (simp add: angleStep_def Let_def push plain split: option.splits prod.splits)
 have close_arm: "length (brackets (closeBracket t ks s cs)) \<le> Suc (length (brackets s))" for cs
   by (auto simp: closeBracket_def push Let_def split: list.splits bracket.splits option.splits prod.splits)
 have nxt: "length (brackets (nextInline t ks s c cs)) \<le> Suc (length (brackets s))" for c cs
   by (simp add: nextInline_def push plain marker space code_arm angle openBracket_def
       Let_def close_arm split: if_splits option.splits prod.splits)
 show ?thesis by (cases "suffixI s") (simp_all add: advanceI_def nxt)
qed

lemma front_bracketsW:
 assumes h: "frontDomainL t (d,x,s)"
 shows "length (brackets (advanceI t (map fst (unpack_refs d)) s)) \<le> 3"
proof -
 obtain i where eq: "s = truncateL (scanned t (map fst (unpack_refs d)) x i)"
   using h by (elim front_originW)
 show ?thesis by (rule order_trans[OF advance_bracketsW]) (simp add: truncateL_def eq)
qed

lemma scanner_fieldsW:
 assumes h: "set (enc_scanner x u) \<subseteq> scanner_cells t"
     and pr: "prior s = prior u" and pc: "pieces s = pieces u"
 shows "set (enc_scanner x s) \<subseteq> scanner_cells t"
 using h by (auto simp: enc_scanner_def scanner_cells_def pr pc)

lemma front_scannerW:
 assumes h: "frontDomainL t (d,x,s)"
 shows "set (enc_scanner x (advanceI t (map fst (unpack_refs d)) s)) \<subseteq> scanner_cells t"
proof -
 let ?ks = "map fst (unpack_refs d)"
 obtain i where i: "i < length x" and s: "s = truncateL (scanned t ?ks x i)"
   and x: "valid_ref_word t x" using h by (elim front_originW)
 let ?u = "scanned t ?ks x i"
 have good: "read_brackets x (bracket_code x ?u) = bracket_view ?u"
   by (rule scanner_bracket_bound(1)[OF nextInline_suffix less_imp_le[OF i]]) simp
 have act: "front_scan x (squash x ?u) = s"
   unfolding s truncateL_def by (rule read_front_scan[OF good])
 have same: "prior (advanceI t ?ks s) = prior (scanned t ?ks x (Suc i)) \<and>
             pieces (advanceI t ?ks s) = pieces (scanned t ?ks x (Suc i))"
   using compact_next_projection[OF good, where t=t and ks="?ks"]
   by (simp only: compact_next_def Let_def act scan_last, simp add: squash_def)
 show ?thesis by (rule scanner_fieldsW[OF enc_scanner_alphabet[OF x]
                     conjunct1[OF same] conjunct2[OF same]])
qed
end
