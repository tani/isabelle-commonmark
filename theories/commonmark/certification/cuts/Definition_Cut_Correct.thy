theory Definition_Cut_Correct
  imports CommonMark_Grammar.Definition_Cut Leaf_Lines_Correct
begin

section \<open>Testing definition exhaustion before a setext underline\<close>

abbreviation def_remainder :: "source \<Rightarrow> source option" where
  "def_remainder xs \<equiv> map_option (\<lambda>(l,d,t,r). r) (rd_def xs)"

locale definition_cut =
  fixes p :: cut_phrase and n :: nat
  assumes pos: "0<n" and cut: "\<And>xs ys. length xs + length ys \<le> n \<Longrightarrow> cuts n p xs ys (def_remainder xs)"
begin

lemma cut_loop_derives:
  assumes cap: "length xs + length ys \<le> n"
  obtains u r where "xs = u @ r" "derives n (cut_loop p) (cut_at xs ys True) []
    (cut_at r (rev u @ ys) (snd (rd_defs acc xs) = []))"
  using cap
proof (induction "length xs" arbitrary: acc xs ys thesis rule: less_induct)
  case less
  show ?case
  proof (cases "xs=[]")
    case True
    have stop: "derives n (cut_loop p) (cut_at [] ys True) [] (cut_at [] ys True)" by (rule cut_done) simp
    have fail: "rd_def [] = None" by (simp add: rd_def_def rd_label_scan_def)
    show ?thesis by (rule less.prems(1)[of "[]" "[]"], simp add: True)
      (subst rd_defs.simps, simp add: True fail stop)
  next
    case nonempty: False
    note c = cut[OF less.prems(2)]
    show ?thesis
    proof (cases "rd_def xs")
      case None
      obtain u r where x: "xs=u@r" and a: "derives n p (cut_at xs ys False) [] (cut_at r (rev u @ ys) False)"
        using c unfolding cuts_def by (simp add: None; blast)
      have stop: "derives n (cut_loop p) (cut_at r (rev u @ ys) False) [] (cut_at r (rev u @ ys) False)" by (rule cut_done) simp
      have step: "derives n (cut_loop p) (cut_at xs ys True) [] (cut_at r (rev u @ ys) False)"
        by (rule cut_more[OF nonempty a stop]) simp
      show ?thesis by (rule less.prems(1)[OF x], subst rd_defs.simps)
        (simp add: None nonempty step)
    next
      case (Some v)
      obtain l d t r where eq: "rd_def xs = Some (l,d,t,r)" using Some by (cases v) (auto split: prod.splits)
      obtain u where x: "xs = u @ r" and a: "derives n p (cut_at xs ys False) [] (cut_at r (rev u @ ys) True)"
        using c unfolding cuts_def by (simp add: eq; blast)
      have room: "length r + length (rev u @ ys) \<le> n" using less.prems(2) by (simp add: x; linarith)
      obtain w z where y: "r = w @ z" and b: "derives n (cut_loop p) (cut_at r (rev u @ ys) True) []
           (cut_at z (rev w @ rev u @ ys) (snd (rd_defs (rd_entry l d t # acc) r) = []))"
        by (rule less.hyps[OF rd_def_lt[OF eq] _ room])
      have h: "xs = (u@w) @ z" using x y by simp
      have shrink: "length r < length xs" by (rule rd_def_lt[OF eq])
      have step: "derives n (cut_loop p) (cut_at xs ys True) []
           (cut_at z (rev w @ rev u @ ys) (snd (rd_defs (rd_entry l d t # acc) r) = []))"
        by (rule cut_more[OF nonempty a b]) (simp add: shrink)
      show ?thesis by (rule less.prems(1)[OF h], subst rd_defs.simps)
        (simp only: eq option.case prod.case rev_append append_assoc step)
    qed
  qed
qed

lemma cut_probe_derives:
  assumes "length xs \<le> n"
  shows "derives n (cut_probe p) (cut_at xs [] False) [] (cut_at xs [] (snd (read_defs xs) = []))"
proof -
  have cap: "length xs + length ([]::source) \<le> n" using assms by simp
  obtain u r where x: "xs = u@r" and run: "derives n (cut_loop p) (cut_at xs [] True) []
     (cut_at r (rev u @ []) (snd (rd_defs [] xs) = []))" by (rule cut_loop_derives[OF cap])
  have restore: "derives n (drain CutSaved CutSrc) (cut_at r (rev u @ []) (snd (rd_defs [] xs) = [])) []
     (cut_at xs [] (snd (read_defs xs) = []))" unfolding read_defs_def x by (simp, rule cut_restore) (use assms x in simp)
  show ?thesis unfolding cut_probe_def by (rule derives_seq0[OF cut_flag_put[OF pos] derives_seq0[OF run restore]])
qed

lemma test_buffer:
  assumes "line_budget ls \<le> n"
  shows "derives n (test_para (cut_probe p)) (test_state [] (rev (bc_lines ls)) [] False) []
      (test_state [] (rev (bc_lines ls)) [] (snd (read_defs (bc_ptext ls)) = []))"
proof -
  have eq: "rev (dropWhile horizontal (tl (rev (bc_lines ls)))) = bc_ptext ls"
    by (cases ls) (simp add: bc_ptext_def bc_lines_def, simp only: bc_lines_cons_buffer list.sel bc_ptext_nonempty)
  have l: "length (bc_ptext ls) \<le> n" using assms length_dropWhile_le[of horizontal "tl (rev (bc_lines ls))"]
    by (subst eq[symmetric]) simp
  show ?thesis by (rule test_para_derives) (use assms cut_probe_derives[OF l] in \<open>simp_all add: eq\<close>)
qed

end

end
