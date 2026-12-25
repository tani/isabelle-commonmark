theory Emphasis_Output_Length imports Emphasis_Scan begin

abbreviation output1 where "output1 i \<equiv> ebytes (inline_events False i)"
abbreviation outputL where "outputL xs \<equiv> ebytes (inline_stream False xs)"

definition charge where
  "charge i n \<longleftrightarrow>
    (mark True \<in> set (output1 i) \<longleftrightarrow> fst (ast i)) \<and>
    length (output1 i) = n + 7 * snd (ast i)"
definition tally where
  "tally xs n \<longleftrightarrow>
    (mark True \<in> set (outputL xs) \<longleftrightarrow> fst (stats xs)) \<and>
    length (outputL xs) = n + 7 * snd (stats xs)"

lemma tally0: "tally [] 0" by (simp add: tally_def)
lemma tally_cons:
  "charge i n \<Longrightarrow> tally xs m \<Longrightarrow> tally (i#xs) (n+m)"
  by (simp add: tally_def charge_def plusP_def algebra_simps)

lemma charge_em:
  "tally xs n \<Longrightarrow> charge (Emphasis xs) (Suc (Suc n))"
  by (simp add: tally_def charge_def stats_def plusP_def ascii_def mark_def 
       point_scalar_of scalar_valid_def)

lemma charge_mark: "charge (Text [mark b]) 1"
  by (cases b; simp add: charge_def mark_def event_text_def point_scalar_of scalar_valid_def)
lemma charge_a: "charge (Text [aa]) 1" "charge (Text [spc]) 1"
  by (simp_all add: charge_def event_text_def mark_def point_scalar_of scalar_valid_def)

inductive budget :: "ec_entry list \<Rightarrow> nat \<Rightarrow> bool" where
  nil: "budget [] 0"
| done1: "charge i k \<Longrightarrow> budget s n \<Longrightarrow> budget (EcDone i # s) (k+n)"
| run1: "budget s n \<Longrightarrow> budget (EcOpen (mark b) 1 1 False # s) (Suc n)"

lemma finish_budget:
  "budget s n \<Longrightarrow> tally acc m \<Longrightarrow> tally (ec_collect s acc) (m+n)"
proof (induction arbitrary: m acc rule: budget.induct)
  case nil then show ?case by simp
next
  case (done1 i k s n)
  show ?case using done1.IH[OF tally_cons[OF done1.hyps(1) done1.prems]] by (simp add: ec_inline_def ac_simps)
next
  case (run1 s n b)
  show ?case using run1.IH[OF tally_cons[OF charge_mark[of b] run1.prems]] by (simp add: ec_inline_def)
qed

lemma seek_budget:
  "budget s n \<Longrightarrow> tally acc m \<Longrightarrow>
   ec_seek (mark b) 1 False s acc = Some z \<Longrightarrow>
   \<exists>xs t u v. z = EcHit xs 1 1 False t \<and> budget t u \<and> tally xs v \<and> Suc (v+u) = m+n"
proof (induction arbitrary: m acc rule: budget.induct)
  case nil then show ?case by simp
next
  case (done1 i k s n)
  have h: "ec_seek (mark b) 1 False s (i#acc) = Some z" using done1.prems(2) by simp
  show ?case using done1.IH[OF tally_cons[OF done1.hyps(1) done1.prems(1)] h]
    by (simp add: ac_simps)
next
  case (run1 s n a)
  show ?case
  proof (cases "a=b")
    case True
    have z: "z = EcHit acc 1 1 False s" using run1.prems(2) True by (simp add: ec_fits_def)
    show ?thesis by (intro exI[of _ acc] exI[of _ s] exI[of _ n] exI[of _ m]) (simp add: z run1.hyps run1.prems)
  next
    case False
    have h: "ec_seek (mark b) 1 False s (Text [mark a]#acc) = Some z"
      using run1.prems(2) False by (cases a; cases b; simp add: ec_fits_def)
    show ?thesis using run1.IH[OF tally_cons[OF charge_mark[of a] run1.prems(1)] h] by simp
  qed
qed

inductive singles :: "piece list \<Rightarrow> bool" where
  stop0: "singles []"
| glyph1: "charge i 1 \<Longrightarrow> singles ps \<Longrightarrow> singles (Node i#ps)"
| left1: "singles ps \<Longrightarrow> singles (op1 b#ps)"
| right1: "singles ps \<Longrightarrow> singles (cl1 b#ps)"

lemma budget_loop:
  "singles ps \<Longrightarrow> budget s n \<Longrightarrow> tally (ec_loop s EcIdle ps) (length ps+n)"
proof (induction arbitrary: s n rule: singles.induct)
  case stop0 then show ?case using finish_budget[OF stop0.prems tally0] by simp
next
  case (glyph1 i ps)
  show ?case using glyph1.IH[OF budget.done1[OF glyph1.hyps(1) glyph1.prems]] by simp
next
  case (left1 ps b)
  show ?case using left1.IH[OF budget.run1[OF left1.prems, of b]] by simp
next
  case (right1 ps b)
  show ?case
  proof (cases "ec_seek (mark b) 1 False s []")
    case None
    show ?thesis using right1.IH[OF budget.done1[OF charge_mark[of b] right1.prems]]
      by (simp add: None[simplified] Let_def)
  next
    case (Some z)
    obtain xs t u v where z: "z=EcHit xs 1 1 False t" and bt: "budget t u" and tx: "tally xs v" and n: "Suc (v+u)=0+n"
      using seek_budget[OF right1.prems tally0 Some] by blast
    have e: "ec_seek (mark b) 1 False s [] = Some (EcHit xs 1 1 False t)" using Some z by simp
    have nn: "n = Suc (v+u)" using n by simp
    show ?thesis using right1.IH[OF budget.done1[OF charge_em[OF tx] bt]]
      by (simp add: e[simplified] nn Let_def)
  qed
qed

lemma pre_open: "opens (pre x g) (False#x)"
proof -
  have tail: "opens (replicate g (lit1 aa)) []"
    by (induction g; simp only: replicate.simps; intro opens.intros; auto)
  have h: "opens (lp z @ replicate g (lit1 aa)) z" for z
    by (induction z; simp only: lp.simps append.simps; intro tail opens.intros; auto)
  show ?thesis unfolding pre_def by (simp only: append.simps, rule opens.plain, simp, rule opens.plain, simp, rule h)
qed

lemma post_closed: "closes (rp z) z"
  by (induction z; simp only: rp.simps; intro closes.intros; auto)

lemma singles_ps: "singles (pieces x g y)"
proof -
  have r: "singles (rp z)" for z
    by (induction z; simp only: rp.simps; intro singles.intros charge_a; assumption)
  have gap: "singles (replicate g (lit1 aa) @ rp (rev y))"
    by (induction g; simp only: replicate.simps append.simps; intro r singles.intros charge_a; assumption)
  have l: "singles (lp z @ replicate g (lit1 aa) @ rp (rev y))" for z
    by (induction z; simp only: lp.simps append.simps; intro gap singles.intros charge_a; assumption)
  show ?thesis unfolding pieces_def pre_def
    by (simp only: append_assoc append.simps; rule singles.glyph1[OF charge_a(1)]; rule singles.glyph1[OF charge_a(2)]; rule l)
qed

lemma ps_len: "length (pieces x g y) = length (G.doc x g y)"
proof -
  have l: "length (lp z) = length (lhs z)" for z by (induction z) simp_all
  have r: "length (rp z) = length (rhs z)" for z by (induction z) simp_all
  show ?thesis by (simp add: pieces_def pre_def doc_eq l r)
qed

definition printed where
 "printed x g y = para (outputL (resolve_runs (pieces x g y)))"

lemma para_out:
  "mark True \<in> set (para h) \<longleftrightarrow> mark True \<in> set h"
  "length (para h) = length h + 8"
  by (simp_all add: para_def ascii_def mark_def)

theorem rendered_profile:
  "(mark True \<in> set (printed x g y) \<longleftrightarrow> fst (profile x y)) \<and>
   length (printed x g y) = length (G.doc x g y) + 8 + 7 * snd (profile x y)"
proof -
  have st: "stats (resolve_runs (pieces x g y)) = profile x y"
    unfolding pieces_def by (rule runs_profile[OF pre_open post_closed])
  have t: "tally (resolve_runs (pieces x g y)) (length (pieces x g y))"
    unfolding resolve_runs_def using budget_loop[OF singles_ps[of x g y] budget.nil] by simp
  show ?thesis using t by (simp add: tally_def st ps_len printed_def para_out ac_simps)
qed

lemma walk_printed:
 "walk True (block_stream (inline_stream False) False
    [Paragraph (cvi_merges (resolve_runs (pieces x g y)))]) = printed x g y"
  unfolding printed_def by (simp only: para_walk[where F="inline_stream False", OF inline_free_stream] merges_events)
end
