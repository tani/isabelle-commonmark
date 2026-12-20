theory Block_Budget
imports Extraction_Space Block_Stack
begin

section \<open>Every reachable block state, including suspended siblings\<close>

definition startBlock where
 "startBlock xs = InvokeB (Suc (2 * length xs)) None False (initialB xs) []"
abbreviation liveBlocks where "liveBlocks u \<equiv> payloadB sib_mass tape_mass u"
definition line_cost where
 "line_cost u = (case firstB u of None \<Rightarrow> 0 | Some l \<Rightarrow> column l + colmass (content l))"

definition spaceB where
 "spaceB u = active_fuel u + length (callsB u) + liveBlocks u +
   rows_mass (sourceB (currentB u)) + line_cost u"

theorem blocks_run:
 "block_run t (startBlock xs) (YieldB (Suc (2*length xs)) (finalB t xs) [])"
 unfolding startBlock_def finalB_def by (rule sequence_simulation[where ks="[]", simplified])

lemma visible_payload:
 assumes run: "block_run t (startBlock xs) u"
 shows "liveBlocks u \<le> blocksK t * Suc (length xs)"
proof -
 have h: "liveBlocks u \<le> cursor_cost sib_mass tape_mass (finalB t xs)"
   unfolding finalB_def
 proof (rule reachable_payload_bound[OF _ _ _ _ _ run[unfolded startBlock_def]])
  show "\<And>s v. sib_mass s \<le> sib_mass (addB s v)" by (simp add: add_mass)
  show "\<And>s. sib_mass s \<le> sib_mass (blankB s)" by simp
  show "\<And>s c. sib_mass s + sib_mass c \<le> sib_mass (addB s (Some (Quote (rev (flushB c)))))"
    by (simp add: quote_mass)
  show "\<And>s d k c. sib_mass s + sib_mass c \<le> sib_mass (addItem s d k c)"
    by (rule item_growth[THEN conjunct1])
  show "\<And>v ds. tape_mass ds \<le> tape_mass (v#ds)" by (simp add: tape_mass_def)
 qed
 have "cursor_cost sib_mass tape_mass (finalB t xs) \<le> creditB t (finalB t xs)"
   by (cases "finalB t xs") simp
 then show ?thesis using h block_credit[of t xs] by arith
qed

theorem blocks_space:
 assumes run: "block_run t (startBlock xs) u"
 shows "spaceB u \<le> (blocksK t + 10) * Suc (length xs)"
   and "set (controlB u) \<subseteq> return_alphabet"
proof -
 note h = run[unfolded startBlock_def]
 note ctrl = block_control_bound[OF h]
 show "set (controlB u) \<subseteq> return_alphabet" using ctrl by blast
 obtain pre where inpt: "rowsOf xs = pre @ sourceB (currentB u)"
   using reachable_suffix[OF h] by (auto simp: initialB_def)
 have sz: "rows_mass (sourceB (currentB u)) \<le> 4 * Suc (length xs)"
   using cols_rows[of xs] by (simp only: inpt rows_mass_append; arith)
 have first: "line_cost u \<le> rows_mass (sourceB (currentB u))"
 proof (cases "firstB u")
  case None
  then show ?thesis by (simp add: line_cost_def)
 next
  case (Some l)
  obtain x ys where eq: "sourceB (currentB u)=x#ys"
    "column l + colmass (content l) \<le> colmass x"
     using reachable_firstLine[OF h Some] by blast
  show ?thesis using eq by (simp add: line_cost_def Some; arith)
 qed
 show "spaceB u \<le> (blocksK t + 10) * Suc (length xs)"
   unfolding spaceB_def distrib_right
   using ctrl[THEN conjunct1] sz first visible_payload[OF run] by arith
qed
end
