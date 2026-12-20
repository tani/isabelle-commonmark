theory Event_Work
imports Event_Decode
begin

section \<open>Live decoder stacks\<close>

text \<open>Charges include the scalar payloads, block constructors, item
boundaries, and the terminator of every unfinished field. The estimates
apply to arbitrary suffixes, including ones with unclosed containers.\<close>

fun frame_charge :: "glyphs eventFrame \<Rightarrow> nat" where
 "frame_charge (ArgF xs) = Suc (length xs)"
| "frame_charge (NodeF b) = leaf_mass b"
| "frame_charge (FieldsF bs bss xs) =
     Suc (forestB_mass bs + sum_list (map (\<lambda>ns. Suc (sum_list ns)) (map (map leaf_mass) bss)) + length xs)"

abbreviation decoder_mass where "decoder_mass s \<equiv> sum_list (map frame_charge s)"

lemma field_step_cost:
 "ecost (readField c es) \<le> Suc (ecost es)"
proof (cases c)
 case (Inl x) then show ?thesis by simp
next
 case (Inr x) then show ?thesis by (cases x; auto split: list.splits sum.splits)
qed

lemma field_fold_cost:
 "ecost (foldr readField w []) \<le> length w"
proof (induction w)
 case Nil then show ?case by simp
next
 case (Cons c cs)
 show ?case using Cons.IH field_step_cost[of c "foldr readField cs []"]
   by (simp only: foldr_Cons comp_apply list.size; arith)
qed

lemma event_step_cost:
 "decoder_mass (readEvent e s) \<le> event_cost e + decoder_mass s"
proof (cases e)
 case (Inr x)
 then show ?thesis by simp
next
 case (Inl tag)
 show ?thesis unfolding Inl by (cases tag; auto split: list.splits eventFrame.splits; arith)
qed

lemma event_fold_cost:
 "decoder_mass (foldr readEvent es []) \<le> ecost es"
proof (induction es)
 case Nil then show ?case by simp
next
 case (Cons e es)
 show ?case using Cons.IH event_step_cost[of e "foldr readEvent es []"]
   by (simp only: foldr_Cons comp_apply list.map sum_list.Cons; arith)
qed

theorem event_decoder_space:
 "decoder_mass (foldr readEvent (unpack_events w) []) \<le> length w"
 unfolding unpack_events_def by (rule order_trans[OF event_fold_cost field_fold_cost])

lemma readField_live:
 assumes "w = pre @ suf"
 shows "length pre + ecost (foldr readField suf []) \<le> length w"
 using field_fold_cost[of suf] by (simp add: assms)

lemma readEvent_live:
 assumes "unpack_events w = pre @ suf"
 shows "ecost pre + decoder_mass (foldr readEvent suf []) \<le> length w"
proof -
 have "ecost (unpack_events w) \<le> length w" unfolding unpack_events_def by (rule field_fold_cost)
 then have "ecost pre + ecost suf \<le> length w" by (simp add: assms)
 with event_fold_cost[of suf] show ?thesis by arith
qed

lemma unpack_blocks_bound:
 "forestB_mass (unpack_blocks w) \<le> length w"
proof -
 have h: "forestB_mass (case s of [FieldsF bs _ _] \<Rightarrow> bs | _ \<Rightarrow> []) \<le> decoder_mass s"
   for s by (auto split: list.splits eventFrame.splits)
 show ?thesis unfolding unpack_blocks_def unstream_def
   by (rule order_trans[OF h event_decoder_space])
qed

end
