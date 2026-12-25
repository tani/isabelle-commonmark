theory Container_Matching_Correct
  imports CommonMark_Grammar.Container_Matching Container_Frames_Correct Chain_Columns CommonMark_Cuts.Block_Budget
begin

section \<open>A physical cut records the matched prefix\<close>

definition pointer :: "bool \<Rightarrow> bc_ln \<Rightarrow> match_sym" where
  "pointer b l = position b (if snd l = [] then 0 else fst l)"

definition mat :: "bc_frame list \<Rightarrow> bc_frame list \<Rightarrow> source \<Rightarrow> match_sym list \<Rightarrow> match_store" where
  "mat fs ps xs reg = (\<lambda>i. case i of MLine \<Rightarrow> map MChar xs | MWork \<Rightarrow> []
     | MOuter \<Rightarrow> map (MFrame \<circ> fr_sum) fs | MInner \<Rightarrow> map (MFrame \<circ> fr_sum) ps | MCursor \<Rightarrow> reg)"

lemma mat_simps [simp]:
  "mat fs ps xs reg MLine = map MChar xs" "mat fs ps xs reg MWork = []"
  "mat fs ps xs reg MOuter = map (MFrame \<circ> fr_sum) fs"
  "mat fs ps xs reg MInner = map (MFrame \<circ> fr_sum) ps" "mat fs ps xs reg MCursor = reg"
  by (simp_all add: mat_def)

lemma mat_upd:
  "(mat fs ps xs r)(MLine := map MChar ys) = mat fs ps ys r"
  "(mat fs ps xs r)(MCursor := p) = mat fs ps xs p"
  "(mat (f#fs) ps xs r)(MOuter := map (MFrame \<circ> fr_sum) fs, MInner := MFrame (fr_sum f) # map (MFrame \<circ> fr_sum) ps) = mat fs (f#ps) xs r"
  by (rule ext; case_tac x; simp)+

lemma mat_mark:
  assumes "0 < n"
  shows "derives n (mark_position b c) (mat fs ps xs []) [] (mat fs ps xs [pointer b (c,xs)])"
proof -
  have p: "\<And>a. derives n (Store MCursor a) (mat fs ps xs []) [] (mat fs ps xs [a])"
    using scalar_put[where s="mat fs ps xs []" and i=MCursor and n=n] assms by (simp add: mat_upd)
  have e: "(peek (mat fs ps xs []) MLine = None) = (xs = [])" by (cases xs; simp add: peek_def)
  show ?thesis unfolding mark_position_def by (rule derives.inspect) (simp only: e pointer_def fst_conv snd_conv p)
qed

lemma mat_commit:
  assumes space: "length ps < n"
  shows "derives n (commit_match c) (mat (f#fs) ps xs []) [] (mat fs (f#ps) xs [pointer True (c,xs)])"
proof -
  have a: "derives n (move1 MOuter MInner) (mat (f#fs) ps xs []) [] (mat fs (f#ps) xs [])"
    using move1_derives[where src=MOuter and dst=MInner and s="mat (f#fs) ps xs []" and n=n
       and x="MFrame (fr_sum f)" and xs="map (MFrame \<circ> fr_sum) fs"] space by (simp add: mat_upd)
  show ?thesis unfolding commit_match_def by (rule derives_seq0[OF a mat_mark]) (use space in simp)
qed

lemma blank_lead_empty:
  "bc_blank xs \<Longrightarrow> snd (bc_skip (bc_lead c xs) (c,xs)) = []"
proof (induction "bc_lead c xs" arbitrary: c xs rule: less_induct)
  case less
  show ?case
  proof (cases xs)
    case Nil then show ?thesis by simp
  next
    case (Cons x ys)
    have x: "point x = 32 \<or> point x = 9" and y: "bc_blank ys"
      using less.prems Cons by (auto simp: bc_blank_def horizontal_def)
    then show ?thesis
    proof (cases "point x = 32")
      case True
      then show ?thesis using less.hyps[of "Suc c" ys] y Cons by simp
    next
      case False
      then have tab: "point x = 9" using x by simp
      let ?zs = "replicate (3 - c mod 4) bc_sp @ ys"
      have e: "Suc c + (3 - c mod 4) = c + (4 - c mod 4)" using mod_less_divisor[of 4 c] by simp
      have four: "4 - c mod 4 = Suc (3 - c mod 4)" using mod_less_divisor[of 4 c] by simp
      have eq: "bc_lead c xs = Suc (bc_lead (Suc c) ?zs)"
        by (subst Cons, simp only: bc_lead.simps tab bc_lead_replicate_sp e, simp only: four; simp)
      have r: "\<And>k. bc_blank (replicate k bc_sp @ ys)" by (induct_tac k; use y in \<open>simp_all add: bc_blank_def horizontal_def bc_sp_def point_scalar_of scalar_valid_def\<close>)
      have blank: "bc_blank ?zs" by (rule r)
      have rec: "snd (bc_skip (bc_lead (Suc c) ?zs) (Suc c,?zs)) = []"
        by (rule less.hyps[OF _ blank]) (simp only: eq lessI)
      show ?thesis by (subst eq, subst Cons) (simp add: tab rec)
    qed
  qed
qed
definition step_store :: "bc_frame \<Rightarrow> bc_frame list \<Rightarrow> bc_frame list \<Rightarrow> bc_ln \<Rightarrow> bc_ln option \<Rightarrow> match_store" where
  "step_store f fs ps l r = (case r of None \<Rightarrow> mat (f#fs) ps (snd l) [pointer False l]
      | Some z \<Rightarrow> mat fs (f#ps) (snd z) [pointer True z])"

lemma ptr_cong: "a mod 4 = b mod 4 \<Longrightarrow> pointer flag (a,xs) = pointer flag (b,xs)"
  by (cases "xs=[]"; simp add: pointer_def position_def)

lemma mat_quote:
  assumes space: "length ps < n" and cap: "indent_weight xs \<le> n"
  shows "derives n (match_quote (col mod 4)) (mat (f#fs) ps xs []) []
    (step_store f fs ps (col,xs) (bc_quote (col,xs)))"
proof -
  let ?s = "mat (f#fs) ps xs []"
  have size: "length (?s MLine) \<le> n" using cap indent_weight_length[of xs] by simp
  have obs: "observes n (quote_probe MLine mchar col) ?s (quote_info col xs)"
    by (rule quote_probe_observes[where s="?s" and i=MLine and dec=mchar and enc=MChar, OF size mchar.simps(1) mat_simps(1)])
  show ?thesis
  proof (cases "bc_quote (col,xs)")
    case None
    have q: "quote_info col xs = None" using quote_info_bc[of col xs] None by simp
    show ?thesis unfolding match_quote_def quote_probe_mod
      apply (rule observes_derives[OF obs])
      apply (simp only: q None option.case reject_match_def step_store_def snd_conv)
      using mat_mark[where n=n and b=False and c="col mod 4" and fs="f#fs" and xs=xs and ps=ps] space
      by (cases "xs = []"; simp add: pointer_def position_def)
  next
    case (Some z)
    obtain c ys where z: "z = (c,ys)" by (cases z)
    note q = Some[unfolded z]
    obtain a sp where info: "quote_info col xs = Some (a,sp)" and ind: "a = bc_ind (col,xs)"
      using quote_info_bc[of col xs] q by simp
    have entry: "derives n (enter_quote MLine MChar mchar col a) ?s [] (mat (f#fs) ps ys [])"
      using enter_quote_bc_derives[where s="?s" and i=MLine and dec=mchar and enc=MChar,
        OF mchar.simps(1) mat_simps(1) cap q] by (simp only: mat_upd snd_conv ind)
    have pe: "pointer True (col mod 4 + a + 1 + (if sp then 1 else 0), ys) = pointer True (c,ys)"
      by (rule ptr_cong, subst quote_col[OF info q], rule mod4_plus, rule mod4_add)
    show ?thesis unfolding match_quote_def quote_probe_mod
      apply (rule observes_derives[OF obs])
      apply (simp only: q info step_store_def option.case prod.case snd_conv enter_quote_mod)
      apply (rule derives_seq0[OF entry])
      using mat_commit[OF space, where c="col mod 4 + a + 1 + (if sp then 1 else 0)" and f=f and fs=fs and xs=ys]
      by (simp only: pe)
  qed
qed
lemma mat_reject:
  "0 < n \<Longrightarrow> derives n (reject_match (col mod 4)) (mat fs ps xs []) [] (mat fs ps xs [pointer False (col,xs)])"
  unfolding reject_match_def using mat_mark[where n=n and c="col mod 4" and b=False and xs=xs and fs=fs and ps=ps]
  by (simp only: ptr_cong[of "col mod 4" col, OF mod_mod_trivial])

lemma mat_item:
  assumes space: "length ps < n" and cap: "indent_weight xs \<le> n"
  shows "derives n (match_item (col mod 4) need hc) (mat (f#fs) ps xs []) []
    (step_store f fs ps (col,xs)
       (if bc_blank xs then (if hc then Some (bc_skip (bc_ind (col,xs)) (col,xs)) else None)
        else if need \<le> bc_ind (col,xs) then Some (bc_skip need (col,xs)) else None))"
proof -
  let ?s = "mat (f#fs) ps xs []"
  have size: "length (?s MLine) \<le> n" using cap indent_weight_length[of xs] by simp
  have eq: "list_all (\<lambda>a. horizontal (mchar a)) (?s MLine) = bc_blank xs"
    by (simp add: bc_blank_def list_all_iff)
  have pos: "0 < n" using space by simp
  show ?thesis unfolding match_item_def
    apply (rule all_probe_derives[where s="?s" and i=MLine and j=MWork, OF _ mat_simps(2) size], simp, simp only: eq indent_probe_mod)
    subgoal
  proof (cases "bc_blank xs")
    case True
    have e: "snd (bc_skip (bc_ind (col,xs)) (col,xs)) = []" using blank_lead_empty[OF True, of col] by (simp add: bc_ind_def)
    have p: "pointer True (bc_skip (bc_ind (col,xs)) (col,xs)) = pointer True (0,[])"
      by (simp add: pointer_def e)
    have a: "derives n (clear_stack MLine) ?s [] (mat (f#fs) ps [] [])"
      using clear_stack_derives[where s="?s" and i=MLine and n=n] mat_upd(1)[where fs="f#fs" and ps=ps and xs=xs and r="[]" and ys="[]"] by simp
    show ?thesis by (cases hc; simp only: True if_True if_False step_store_def option.case p e snd_conv
        mat_reject[OF pos] derives_seq0[OF a mat_commit[OF space]])
  next
    case False
    show ?thesis
      apply (simp only: False if_False bc_ind_def fst_conv snd_conv)
      apply (rule indent_probe_bc_lead_derives[where s="?s" and i=MLine and dec=mchar and enc=MChar, OF size mchar.simps(1) mat_simps(1)])
      subgoal
    proof (cases "need \<le> bc_lead col xs")
      case False
      then show ?thesis by (simp add: min_def step_store_def mat_reject[OF pos])
    next
      case True
      let ?z = "bc_skip need (col,xs)"
      have a: "derives n (skip_indent MLine MChar mchar (col mod 4) need) ?s [] (mat (f#fs) ps (snd ?z) [])"
        using skip_indent_bc_mod_derives[where s="?s" and i=MLine and dec=mchar and enc=MChar and col=col and amount=need,
         OF mchar.simps(1) mat_simps(1) cap] by (simp only: mat_upd)
      have p: "pointer True (col mod 4 + need,snd ?z) = pointer True ?z"
        by (cases "snd ?z = []"; simp add: pointer_def position_def bc_skip_col[OF True] mod_add_left_eq)
      show ?thesis using derives_seq0[OF a mat_commit[OF space, where c="col mod 4 + need"]]
        by (simp only: min_absorb1[OF True] HOL.refl True if_True step_store_def option.case p)
    qed
    done
  qed
  done
qed
lemma mat_frame:
  assumes space: "length ps < n" and cap: "indent_weight xs \<le> n" and valid: "bc_frame_ok f"
  shows "derives n (match_frame (col mod 4) hc (fr_sum f)) (mat (f#fs) ps xs []) []
     (step_store f fs ps (col,xs) (bc_mat1 f hc (col,xs)))"
proof -
  have stay: "derives n (commit_match (col mod 4)) (mat (f#fs) ps xs []) []
      (mat fs (f#ps) xs [pointer True (col,xs)])"
    using mat_commit[OF space, where c="col mod 4" and f=f and fs=fs and xs=xs]
    by (simp only: ptr_cong[of "col mod 4" col, OF mod_mod_trivial])
  show ?thesis
  proof (cases f)
    case (BFItem k ks g)
    have val: "point (scalar_of k) = k" using valid BFItem by (simp add: point_scalar_of)
    show ?thesis unfolding BFItem using mat_item[OF space cap, where col=col and need=k and hc="hc \<or> ks \<noteq> []"
        and f="BFItem k ks g" and fs=fs] by (simp only: fr_sum.simps bc_mat1.simps match_frame.simps val snd_conv)
  qed (use stay mat_quote[OF space cap, where col=col and f=f and fs=fs] in
    \<open>simp_all add: step_store_def split: prod.splits\<close>)
qed

lemma mat_frame_empty:
  "step_store f fs ps (0,[]) (bc_mat1 f hc (0,[])) = step_store f fs ps (col,[]) (bc_mat1 f hc (col,[]))"
  by (cases f; simp add: bc_quote_def bc_rest_def bc_blank_def bc_ind_def step_store_def pointer_def split: if_splits)

lemma mat_turn:
  assumes space: "length ps < n" and cap: "indent_weight xs \<le> n" and valid: "bc_frame_ok f"
    and room: "length fs < n"
  shows "derives n (match_body leaf) (mat (f#fs) ps xs [pointer True (col,xs)]) []
     (step_store f fs ps (col,xs) (bc_mat1 f (fs \<noteq> [] \<or> leaf) (col,xs)))"
proof -
  let ?c = "if xs=[] then 0 else col"
  let ?s = "mat (f#fs) ps xs []"
  let ?z = "step_store f fs ps (col,xs) (bc_mat1 f (fs \<noteq> [] \<or> leaf) (col,xs))"
  have a: "derives n (match_frame (?c mod 4) (fs \<noteq> [] \<or> leaf) (fr_sum f)) ?s [] ?z"
    using mat_frame[OF space cap valid, where col="?c" and hc="fs \<noteq> [] \<or> leaf" and fs=fs]
    by (cases "xs = []"; simp only: if_True if_False mat_frame_empty[where col=col] HOL.refl)
  have r: "length (?s MOuter) \<le> n" using room by simp
  have b: "derives n (match_turn leaf (?c mod 4)) ?s [] ?z"
    unfolding match_turn_def by (rule window_derives[where i=MOuter and s="?s", OF r]) (cases fs; use a in simp_all)
  have head: "derives n (Discard MCursor) (mat (f#fs) ps xs [pointer True (col,xs)]) [] ?s"
    using scalar_toss[where i=MCursor and s="mat (f#fs) ps xs [pointer True (col,xs)]" and n=n and xs="[]"
          and a="pointer True (col,xs)"] by (simp add: mat_upd)
  have small: "?c mod 4 < 55296" by (rule less_trans[of _ 4]) simp_all
  show ?thesis unfolding match_body_def by (rule derives.inspect)
    (simp only: peek_def mat_simps pointer_def position_def snd_conv fst_conv list.case option.case match_sym.case
       bool.case point_scalar_of_small[OF small] derives_seq0[OF head b, unfolded pointer_def position_def snd_conv fst_conv])
qed
lemma mat_stop:
  "derives n (match_loop leaf) (mat fs ps xs [pointer False z]) [] (mat fs ps xs [pointer False z])"
  unfolding match_loop_def by (rule derives.stop) (simp add: peek_def pointer_def position_def)

lemma mat_more:
  assumes body: "derives n (match_body leaf) (mat fs ps xs [pointer True l]) [] s"
    and tail: "derives n (match_loop leaf) s [] t"
    and less: "match_active (peek s MCursor) \<Longrightarrow> length (s MOuter) < length fs"
  shows "derives n (match_loop leaf) (mat fs ps xs [pointer True l]) [] t"
  unfolding match_loop_def
proof (rule derives_more0[OF _ body tail[unfolded match_loop_def]])
  show "match_active (peek (mat fs ps xs [pointer True l]) MCursor)"
    by (simp add: peek_def pointer_def position_def)
next
  assume "match_active (peek s MCursor)"
  then show "decreases (Consume MOuter) (mat fs ps xs [pointer True l]) s" using less by simp
qed

lemma mat_inactive:
  "match_active (peek (mat fs ps xs [pointer False z]) MCursor) \<Longrightarrow> P"
  by (simp add: peek_def pointer_def position_def)

lemma mat_last:
  assumes pos: "0 < n"
  shows "derives n (match_loop leaf) (mat [] ps xs [pointer True (c,xs)]) []
           (mat [] ps xs [pointer False (c,xs)])"
proof -
  let ?d = "if xs=[] then 0 else c"
  have small: "?d mod 4 < 55296" by (rule less_trans[of _ 4]) simp_all
  have h: "derives n (Discard MCursor) (mat [] ps xs [pointer True (c,xs)]) [] (mat [] ps xs [])"
    using scalar_toss[where i=MCursor and s="mat [] ps xs [pointer True (c,xs)]" and n=n and xs="[]"
          and a="pointer True (c,xs)"] by (simp add: mat_upd)
  have r: "derives n (match_turn leaf (?d mod 4)) (mat [] ps xs []) [] (mat [] ps xs [pointer False (c,xs)])"
    unfolding match_turn_def by (rule window_derives; simp)
      (use mat_reject[OF pos, where fs="[]" and ps=ps and xs=xs and col="?d"] in
        \<open>cases "xs=[]"; simp add: pointer_def\<close>)
  show ?thesis
    apply (rule mat_more[OF _ mat_stop mat_inactive[where P="length (mat [] ps xs [pointer False (c,xs)] MOuter) < length ([] :: bc_frame list)"]])
    unfolding match_body_def by (rule derives.inspect)
      (simp only: peek_def mat_simps pointer_def position_def snd_conv fst_conv list.case option.case match_sym.case
        bool.case point_scalar_of_small[OF small] derives_seq0[OF h r, unfolded pointer_def position_def snd_conv fst_conv])
qed

theorem match_loop_derives:
  assumes pos: "0 < n" and depth: "length fs + length ps \<le> n"
    and cap: "indent_weight xs \<le> n" and ok: "list_all bc_frame_ok fs"
    and parse: "bc_matchl fs lf (c,xs) = (k,z)"
  shows "derives n (match_loop (lf \<noteq> BLNone)) (mat fs ps xs [pointer True (c,xs)]) []
       (mat (drop k fs) (rev (take k fs) @ ps) (snd z) [pointer False z])"
  using depth cap ok parse
proof (induction fs arbitrary: ps c xs k z)
  case Nil
  have "z=(c,xs)" using Nil.prems by simp
  then show ?case by (simp add: mat_last[OF pos])
next
  case (Cons f fs)
  have room: "length ps < n" "length fs < n" using Cons.prems(1) by simp_all
  have valid: "bc_frame_ok f" "list_all bc_frame_ok fs" using Cons.prems(3) by simp_all
  note step = mat_turn[OF room(1) Cons.prems(2) valid(1) room(2), where leaf="lf \<noteq> BLNone" and col=c]
  show ?case
  proof (cases "bc_mat1 f (fs \<noteq> [] \<or> lf \<noteq> BLNone) (c,xs)")
    case None
    have e: "k=0" "z=(c,xs)" using Cons.prems(4) None by simp_all
    have b: "derives n (match_body (lf \<noteq> BLNone)) (mat (f#fs) ps xs [pointer True (c,xs)]) []
        (mat (f#fs) ps xs [pointer False (c,xs)])"
      using step by (simp only: None step_store_def option.case snd_conv)
    show ?thesis using mat_more[OF b mat_stop mat_inactive[where P="length (mat (f#fs) ps xs [pointer False (c,xs)] MOuter) < length (f#fs)"]]
      by (simp add: e)
  next
    case (Some l)
    obtain d ys where l: "l=(d,ys)" by (cases l)
    obtain j where j: "bc_matchl fs lf (d,ys) = (j,z)" "k=Suc j" using Cons.prems(4) Some l
      by (auto split: prod.splits)
    have bound: "indent_weight ys \<le> n" using bc_mat1_capacity[OF Some] Cons.prems(2)
      by (simp add: l source_capacity_def indent_weight_def)
    have tail: "derives n (match_loop (lf \<noteq> BLNone)) (mat fs (f#ps) ys [pointer True (d,ys)]) []
        (mat (drop j fs) (rev (take j fs) @ f # ps) (snd z) [pointer False z])"
      by (rule Cons.IH[OF _ bound valid(2) j(1)]) (use Cons.prems(1) in simp)
    have body: "derives n (match_body (lf \<noteq> BLNone)) (mat (f#fs) ps xs [pointer True (c,xs)]) []
       (mat fs (f#ps) ys [pointer True (d,ys)])" using step by (simp only: step_store_def Some l option.case snd_conv)
    have less: "match_active (peek (mat fs (f#ps) ys [pointer True (d,ys)]) MCursor) \<Longrightarrow>
        length (mat fs (f#ps) ys [pointer True (d,ys)] MOuter) < length (f#fs)" by simp
    show ?thesis using mat_more[OF body tail less] by (simp add: j(2))
  qed
qed

corollary match_containers_derives:
  assumes "0 < n" "length fs \<le> n" "indent_weight xs \<le> n" "list_all bc_frame_ok fs"
    "bc_matchl fs lf (0,xs) = (k,z)"
  shows "derives n (match_containers (lf \<noteq> BLNone)) (mat fs [] xs []) []
      (mat (drop k fs) (rev (take k fs)) (snd z) [pointer False z])"
proof -
  have start: "derives n (Store MCursor (position True 0)) (mat fs [] xs []) [] (mat fs [] xs [pointer True (0,xs)])"
    using scalar_put[where i=MCursor and s="mat fs [] xs []" and n=n and a="position True 0"] assms(1)
    by (cases "xs=[]"; simp add: mat_upd pointer_def)
  show ?thesis unfolding match_containers_def
    using match_loop_derives[OF assms(1) _ assms(3-5), where ps="[]"] assms(2)
    by (intro derives_seq0[OF start]) simp
qed

end
