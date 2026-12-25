theory Shortcut_Clock
  imports CommonMark_Grammar.Shortcut_Link Key_Source CommonMark_Attributes.Inline_Attributes
begin

section \<open>Positions of outstanding brackets\<close>

inductive clock_on :: "source \<Rightarrow> cvi_bracket list \<Rightarrow> source \<Rightarrow> clock_cell list \<Rightarrow> bool" for base where
  nil: "base = u @ xs \<Longrightarrow> clock_on base [] xs (ticks (length base))"
| push: "src = u @ xs \<Longrightarrow> clock_on base st src (ticks (length src) @ ws) \<Longrightarrow>
     clock_on base (Bracket img act src par # st) xs (ticks (length src) @ hint (prediction src) @ ws)"

lemma clock_advance:
  assumes "clock_on base st xs ws" "\<exists>u. xs = u @ ys"
  shows "clock_on base st ys ws"
  using assms
proof (induction rule: clock_on.induct)
  case (nil u xs)
  obtain v where v: "xs = v @ ys" using nil.prems by blast
  show ?case by (rule clock_on.nil[where u="u@v"]) (simp add: nil.hyps v)
next
  case (push src u xs st z img act par)
  obtain v where v: "xs = v @ ys" using push.prems by blast
  show ?case by (rule clock_on.push[where u="u@v", OF _ push.hyps(2)]) (simp add: push.hyps(1) v)
qed

lemma clock_deactivate:
  "clock_on base st xs ws \<Longrightarrow> clock_on base (map cvi_deact st) xs ws"
proof (induction rule: clock_on.induct)
  case nil show ?case by (simp only: list.map, rule clock_on.nil[OF nil])
next
  case (push src u xs st z img act par)
  have d: "cvi_deact (Bracket img act src par) = Bracket img (img \<and> act) src par" by (simp add: cvi_deact_def)
  show ?case unfolding list.map d by (rule clock_on.push[OF push.hyps(1) push.IH])
qed

lemma clock_hint_size: "length (hint (prediction src)) \<le> 4000"
proof (cases "prediction src")
  case None then show ?thesis by simp
next
  case (Some pair)
  obtain key k where eq: "prediction src = Some (key,k)" using Some by (cases pair) auto
  show ?thesis using prediction_bound[OF eq] by (simp add: eq)
qed

lemma clock_bound:
  "clock_on base st xs ws \<Longrightarrow> length ws \<le> length base + 4000 * length st"
proof (induction rule: clock_on.induct)
  case nil show ?case by simp
next
  case (push src u xs st ws img act par)
  show ?case using push.IH clock_hint_size[of src] by (simp; arith)
qed

lemma clock_front:
  "clock_on base st xs ws \<Longrightarrow> \<exists>v. ws = ticks (length xs) @ v"
proof (induction rule: clock_on.induct)
  case (nil u xs)
  have len: "length base = length xs + length u" using nil by (simp add: add.commute)
  show ?case by (intro exI[of _ "ticks (length u)"]) (simp only: len replicate_add)
next
  case (push src u xs st z img act par)
  have len: "length src = length xs + length u" using push.hyps(1) by (simp add: add.commute)
  show ?case by (intro exI[of _ "ticks (length u) @ hint (prediction src) @ z"])
    (simp only: len replicate_add append_assoc)
qed

lemma clock_open:
  assumes on: "clock_on base st xs ws" and room: "length base + 4000 * Suc (length st) \<le> n"
  obtains v where "derives n ck_open (clock xs ws) [] (clock xs v)"
    "clock_on base (Bracket img True xs par # st) xs v"
proof -
  obtain z where ws: "ws = ticks (length xs) @ z" using clock_front[OF on] by blast
  have cap: "length xs + length (hint (prediction xs)) + length z \<le> n"
    using room clock_bound[OF on] clock_hint_size[of xs] by (simp add: ws; arith)
  have run: "derives n ck_open (clock xs ws) [] (clock xs (ticks (length xs) @ hint (prediction xs) @ z))"
    unfolding ws by (rule ck_open_derives[OF cap prediction_window])
  show thesis by (rule that[OF run clock_on.push[where u="[]"]]) (use ws on in simp_all)
qed

lemma clock_close:
  assumes on: "clock_on base (Bracket img act src par # st) (cvi_rbr # after) ws" and room: "length ws \<le> n"
  defines "raw \<equiv> take (length src - length after - 1) src"
  obtains v where "derives n ck_close (clock (cvi_rbr # after) ws) []
      (ck_at (cvi_rbr # after) [] v 0 (ck_result (raw_choice raw)))"
    "clock_on base st (cvi_rbr # after) v"
proof -
  let ?xs = "cvi_rbr # after"
  obtain u z where src: "src = u @ ?xs" and stack: "clock_on base st src (ticks (length src) @ z)"
    and ws: "ws = ticks (length src) @ hint (prediction src) @ z" using on by (cases rule: clock_on.cases) auto
  have raw: "raw = u" by (simp add: raw_def src)
  have chk: "verify_prediction (prediction src) (min 1000 (length u)) = raw_choice raw"
    using prediction_match[of src u after] src raw by (simp only: cvi_rbr_def)
  have len: "length ?xs + length u = length src" by (simp add: src add.commute)
  have cap: "length ?xs + length u + length (hint (prediction src)) + length z \<le> n"
    using room by (simp only: ws len length_append length_replicate add.assoc)
  have run: "derives n ck_close (clock ?xs ws) [] (ck_at ?xs [] (ticks (length src) @ z) 0 (ck_result (raw_choice raw)))"
    using ck_close_derives[OF cap clock_hint_size] by (simp only: chk len ws)
  show thesis by (rule that[OF run clock_advance[OF stack]]) (use src in blast)
qed

end
