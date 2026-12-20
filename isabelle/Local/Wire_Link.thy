theory Wire_Link
imports Wire_Keys Wire_Reference Wire_Angle Wire_Entity
begin

section \<open>Link destinations and reference lookup\<close>

fun addressW :: "address \<Rightarrow> bool \<times> glyphs \<times> glyphs" where
 "addressW (Direct (u,v)) = (True,u,v)"
| "addressW (Indirect k) = (False,k,[])"

instantiation address :: coded
begin
definition wire_address_def: "wire (d::address) = wire (addressW d)"
instance ..
end

lemma C_Direct [wired]: "C A d \<Longrightarrow> C A (\<lambda>s. Direct (d s))"
proof -
 assume h: "C A d"
 have p: "C A (\<lambda>s. (True,d s))" using h by wire
 show ?thesis by (rule builds_change[OF p]) (metis addressW.simps(1) prod.exhaust wire_address_def)
qed

lemma C_Indirect [wired]: "C A k \<Longrightarrow> C A (\<lambda>s. Indirect (k s))"
 unfolding wire_address_def addressW.simps by wire

lemma C_reference [wired]:
 "C A ks \<Longrightarrow> C A raw \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. reference t (ks s) (raw s) (xs s))"
 unfolding reference_def by wire

lemma C_linkEnd [wired]:
 "C A ks \<Longrightarrow> C A raw \<Longrightarrow> C A xs \<Longrightarrow> C A (\<lambda>s. linkEnd t (ks s) (raw s) (xs s))"
 unfolding linkEnd_def by wire

lemma C_address_cells [wired]:
 assumes "C A b" "C A d"
 shows "C A (\<lambda>s. address_cells (b s) (d s))"
proof -
 have code: "C A (\<lambda>s. addressW (d s))" using assms(2) unfolding wire_address_def .
 let ?addr = "\<lambda>s. case addressW (d s) of (dir,u,v) \<Rightarrow>
    text_cells u @ (if dir then text_cells v @ [if b s then EndDirect True else EndDirect False]
        else [if b s then EndIndirect True else EndIndirect False])"
 have p: "C A ?addr" using assms(1) code by wire
 show ?thesis
 proof (rule builds_change[OF p])
  fix s
  show "True \<Longrightarrow> wire (?addr s) = wire (address_cells (b s) (d s))"
   by (cases "b s"; cases "d s") (auto simp: split_beta split: prod.splits)
 qed
qed
end
