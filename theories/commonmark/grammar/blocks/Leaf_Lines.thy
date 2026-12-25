theory Leaf_Lines
  imports RTG.RTG_Syntax Line_Extraction Two_Sided_Trimming
begin

section \<open>Reverse line buffers of paragraphs and code\<close>

text \<open>A buffer lane holds the text of the lines read so far, newest line first
  in the list of lines, stored as a stack, so that its top is the last
  scalar of the newest line. Adding an isolated forward scalar line drains
  it directly onto the buffer, one scalar per step, followed by the line
  feed. No unbounded counter or position is kept: the buffer is a stack
  of fixed cells.\<close>

subsection \<open>Buffer contents\<close>

definition line_step :: "scalar list \<Rightarrow> scalar list \<Rightarrow> scalar list" where
  "line_step acc l = l @ scalar_of 10 # acc"

definition lines_text :: "scalar list list \<Rightarrow> scalar list" where
  "lines_text ls = foldl line_step [] ls"

lemma lines_text_fold: "foldl line_step A ls = lines_text ls @ A"
proof (induction ls arbitrary: A)
  case Nil
  show ?case by (simp add: lines_text_def)
next
  case (Cons x ls)
  have "foldl line_step A (x # ls) = foldl line_step (line_step A x) ls" by simp
  also have "\<dots> = lines_text ls @ line_step A x" by (rule Cons.IH)
  finally have a: "foldl line_step A (x # ls) = lines_text ls @ line_step A x" .
  have "lines_text (x # ls) = foldl line_step (line_step [] x) ls" by (simp add: lines_text_def)
  also have "\<dots> = lines_text ls @ line_step [] x" by (rule Cons.IH)
  finally have b: "lines_text (x # ls) = lines_text ls @ line_step [] x" .
  have c: "line_step A x = line_step [] x @ A" by (simp add: line_step_def)
  show ?case using a b c by (simp only: append_assoc)
qed

lemma lines_text_Nil [simp]: "lines_text [] = []"
  by (simp add: lines_text_def)

lemma lines_text_cons: "lines_text (l # ls) = lines_text ls @ l @ [scalar_of 10]"
proof -
  have "lines_text (l # ls) = foldl line_step (line_step [] l) ls" by (simp add: lines_text_def)
  also have "\<dots> = lines_text ls @ line_step [] l" by (rule lines_text_fold)
  finally show ?thesis by (simp add: line_step_def)
qed

lemma lines_text_append: "lines_text (xs @ ys) = lines_text ys @ lines_text xs"
  by (induction xs) (simp_all add: lines_text_cons)

lemma lines_text_length:
  "length (lines_text ls) = sum_list (map (\<lambda>l. Suc (length l)) ls)"
  by (induction ls) (simp_all add: lines_text_cons)

definition para_text :: "(scalar \<Rightarrow> bool) \<Rightarrow> scalar list list \<Rightarrow> scalar list" where
  "para_text hz ls = rev (dropWhile hz (rev
     (case ls of [] \<Rightarrow> [] | l # r \<Rightarrow> foldl line_step l r)))"

lemma rev_lines_text_cons:
  "rev (lines_text (l # ls)) = scalar_of 10 # rev l @ rev (lines_text ls)"
  by (simp add: lines_text_cons)

subsection \<open>Adding an isolated line\<close>

rtg_fragment add_leaf_line :: "'i \<Rightarrow> 'i \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('i,'a,scalar) phrase" where
  "add_leaf_line src dst enc" ::=
    \<open>drain src dst\<close>
    push "dst" "enc (scalar_of 10)"
  rtg_end

lemma add_leaf_line_derives:
  assumes ne: "src \<noteq> dst" and src: "s src = map enc l"
    and room: "length (s dst) + length l + 1 \<le> n"
  shows "derives n (add_leaf_line src dst enc) s []
    (s(src := [], dst := map enc (scalar_of 10 # rev l) @ s dst))"
proof -
  define t where "t = s(src := [], dst := rev (map enc l) @ s dst)"
  have a: "derives n (drain src dst) s [] t"
    using drain_derives[of src dst s n] ne src room by (simp add: t_def)
  have cap: "length (t dst) < n" using ne room by (simp add: t_def)
  have b: "derives n (Store dst (enc (scalar_of 10))) t [] (t(dst := enc (scalar_of 10) # t dst))"
    by (rule derives.put) (rule cap)
  have eq: "t(dst := enc (scalar_of 10) # t dst) =
    s(src := [], dst := map enc (scalar_of 10 # rev l) @ s dst)"
    using ne by (auto simp: t_def fun_eq_iff rev_map)
  show ?thesis unfolding add_leaf_line_def eq[symmetric]
    by (rule derives_seq0[OF a b])
qed

lemma add_leaf_line_buffer:
  assumes ne: "src \<noteq> dst" and src: "s src = map enc l"
    and dst: "s dst = map enc (rev (lines_text ls))"
    and room: "length (s dst) + length l + 1 \<le> n"
  shows "derives n (add_leaf_line src dst enc) s []
    (s(src := [], dst := map enc (rev (lines_text (l # ls)))))"
proof -
  have "derives n (add_leaf_line src dst enc) s []
    (s(src := [], dst := map enc (scalar_of 10 # rev l) @ s dst))"
    by (rule add_leaf_line_derives) (use ne src room in simp_all)
  then show ?thesis using dst by (simp add: lines_text_cons)
qed

subsection \<open>Finishing paragraphs\<close>

text \<open>All lines, including the newest, carry a line feed. Remove that
  final feed, then remove horizontal whitespace from the exposed end before
  reversing the surviving text onto the output lane. An empty buffer is a
  separate case and is not popped.\<close>

rtg_fragment finish_para :: "'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('i,'a,scalar) phrase" where
  "finish_para src dst p" ::=
    inspect "v" (
      case_top "v src"
        on "None" (empty)
        on "Some _" (pop "src"))
    \<open>toss_while src p\<close>
    \<open>drain src dst\<close>
  rtg_end

lemma finish_para_empty:
  assumes "src \<noteq> dst" "s src = []" "length (s dst) \<le> n"
  shows "derives n (finish_para src dst p) s [] s"
proof -
  have a: "derives n (Predict (\<lambda>v. case v src of None \<Rightarrow> Silent | Some _ \<Rightarrow> Discard src)) s [] s"
    by (rule derives.inspect) (use assms in \<open>simp add: peek_def derives.skip\<close>)
  have eq: "s(src := []) = s" using assms(2) by (auto simp: fun_eq_iff)
  have b: "derives n (toss_while src p) s [] s"
    using toss_while_derives[of n src p s] assms(2) eq by simp
  have c: "derives n (drain src dst) s [] s"
    using drain_derives[of src dst s n] assms eq by simp
  show ?thesis unfolding finish_para_def by (rule derives_seq0[OF a derives_seq0[OF b c]])
qed

lemma finish_para_nonempty:
  assumes ne: "src \<noteq> dst" and src: "s src = a # xs"
    and room: "length xs + length (s dst) \<le> n"
  shows "derives n (finish_para src dst p) s []
    (s(src := [], dst := rev (dropWhile p xs) @ s dst))"
proof -
  define t where "t = s(src := xs)"
  have a: "derives n (Predict (\<lambda>v. case v src of None \<Rightarrow> Silent | Some _ \<Rightarrow> Discard src)) s [] t"
    unfolding t_def by (rule derives.inspect) (use src derives.toss in \<open>simp add: peek_def\<close>)
  define u where "u = t(src := dropWhile p xs)"
  have b: "derives n (toss_while src p) t [] u"
    using toss_while_derives[of n src p t] by (simp add: t_def u_def)
  have cap: "length (u src) + length (u dst) \<le> n"
    using length_dropWhile_le[of p xs] room ne by (simp add: u_def t_def)
  have c: "derives n (drain src dst) u [] (u(src := [], dst := rev (u src) @ u dst))"
    by (rule drain_derives) (use ne cap in simp_all)
  have eq: "u(src := [], dst := rev (u src) @ u dst) =
    s(src := [], dst := rev (dropWhile p xs) @ s dst)"
    using ne by (auto simp: t_def u_def fun_eq_iff)
  show ?thesis unfolding finish_para_def eq[symmetric]
    by (rule derives_seq0[OF a derives_seq0[OF b c]])
qed

subsection \<open>Pending blank code lines\<close>

text \<open>Pending blank lines retain all their original characters, including
  tabs and spaces. A nonblank line commits them by two reversals; if the
  leaf closes while they are pending, the pending lane is discarded.\<close>

rtg_fragment commit_pending :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "commit_pending pending scratch dst" ::=
    \<open>drain pending scratch\<close>
    \<open>drain scratch dst\<close>
  rtg_end

lemma commit_pending_derives:
  assumes ps: "pending \<noteq> scratch" and pd: "pending \<noteq> dst" and sd: "scratch \<noteq> dst"
    and empty: "s scratch = []" and cap: "length (s pending) + length (s dst) \<le> n"
  shows "derives n (commit_pending pending scratch dst) s []
    (s(pending := [], dst := s pending @ s dst))"
proof -
  define t where "t = s(pending := [], scratch := rev (s pending))"
  have a: "derives n (drain pending scratch) s [] t"
    using drain_derives[of pending scratch s n] assms by (simp add: t_def)
  have cap': "length (t scratch) + length (t dst) \<le> n"
    using assms by (simp add: t_def)
  have b: "derives n (drain scratch dst) t [] (t(scratch := [], dst := rev (t scratch) @ t dst))"
    by (rule drain_derives) (use sd cap' in simp_all)
  have eq: "t(scratch := [], dst := rev (t scratch) @ t dst) =
    s(pending := [], dst := s pending @ s dst)"
    using assms by (auto simp: t_def fun_eq_iff)
  show ?thesis unfolding commit_pending_def eq[symmetric] by (rule derives_seq0[OF a b])
qed

rtg_fragment indent_leaf_line :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> (scalar \<Rightarrow> 'a) \<Rightarrow> ('i,'a,scalar) phrase" where
  "indent_leaf_line src pending scratch dst p enc" ::=
    \<open>scan_while src pending p\<close>
    inspect "v" (
      case_top "v src"
        on "None" (push "pending" "enc (scalar_of 10)")
        on "Some _" (
          \<open>commit_pending pending scratch dst\<close>
          \<open>add_leaf_line src dst enc\<close>))
  rtg_end

rtg_fragment finish_indent :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "finish_indent pending buf dst" ::=
    \<open>clear_stack pending\<close>
    \<open>drain buf dst\<close>
  rtg_end

lemma indent_leaf_line_blank:
  assumes sp: "src \<noteq> pending" and src: "s src = xs"
    and blank: "list_all p xs" and cap: "length xs + length (s pending) + 1 \<le> n"
  shows "derives n (indent_leaf_line src pending scratch dst p enc) s []
    (s(src := [], pending := enc (scalar_of 10) # rev xs @ s pending))"
proof -
  have take: "takeWhile p xs = xs" using blank by (induction xs) simp_all
  have drop: "dropWhile p xs = []" using blank by (induction xs) simp_all
  define t where "t = s(src := [], pending := rev xs @ s pending)"
  have a: "derives n (scan_while src pending p) s [] t"
    using scan_while_derives[of src pending s n p] sp src cap take drop by (simp add: t_def)
  have ts: "t src = []" using sp by (simp add: t_def)
  have room: "length (t pending) < n" using sp cap by (simp add: t_def)
  have b: "derives n (Store pending (enc (scalar_of 10))) t [] (t(pending := enc (scalar_of 10) # t pending))"
    by (rule derives.put) (rule room)
  have branch: "derives n (Predict (\<lambda>v. case v src of None \<Rightarrow> Store pending (enc (scalar_of 10))
    | Some _ \<Rightarrow> commit_pending pending scratch dst ;; add_leaf_line src dst enc)) t []
    (t(pending := enc (scalar_of 10) # t pending))"
    by (rule derives.inspect) (use ts b in \<open>simp add: peek_def\<close>)
  have eq: "t(pending := enc (scalar_of 10) # t pending) =
    s(src := [], pending := enc (scalar_of 10) # rev xs @ s pending)"
    using sp by (auto simp: t_def fun_eq_iff)
  show ?thesis unfolding indent_leaf_line_def eq[symmetric] by (rule derives_seq0[OF a branch])
qed
lemma add_leaf_line_cells:
  assumes ne: "src \<noteq> dst" and src: "s src = xs"
    and room: "length (s dst) + length xs + 1 \<le> n"
  shows "derives n (add_leaf_line src dst enc) s []
    (s(src := [], dst := enc (scalar_of 10) # rev xs @ s dst))"
proof -
  define t where "t = s(src := [], dst := rev xs @ s dst)"
  have a: "derives n (drain src dst) s [] t"
    using drain_derives[of src dst s n] ne src room by (simp add: t_def)
  have cap: "length (t dst) < n" using ne room by (simp add: t_def)
  have b: "derives n (Store dst (enc (scalar_of 10))) t [] (t(dst := enc (scalar_of 10) # t dst))"
    by (rule derives.put) (rule cap)
  have eq: "t(dst := enc (scalar_of 10) # t dst) =
    s(src := [], dst := enc (scalar_of 10) # rev xs @ s dst)"
    using ne by (auto simp: t_def fun_eq_iff)
  show ?thesis unfolding add_leaf_line_def eq[symmetric] by (rule derives_seq0[OF a b])
qed

lemma indent_leaf_line_nonblank:
  assumes sp: "src \<noteq> pending" and ss: "src \<noteq> scratch" and sd: "src \<noteq> dst"
    and ps: "pending \<noteq> scratch" and pd: "pending \<noteq> dst" and td: "scratch \<noteq> dst"
    and src: "s src = xs" and empty: "s scratch = []"
    and nonblank: "\<not> list_all p xs"
    and cap: "length xs + length (s pending) + length (s dst) + 1 \<le> n"
  shows "derives n (indent_leaf_line src pending scratch dst p enc) s []
    (s(src := [], pending := [], dst := enc (scalar_of 10) # rev xs @ s pending @ s dst))"
proof -
  define a where "a = takeWhile p xs"
  define b where "b = dropWhile p xs"
  have split: "a @ b = xs" by (simp add: a_def b_def)
  have bn: "b \<noteq> []" using nonblank unfolding b_def
    by (induction xs) auto
  define t where "t = s(src := b, pending := rev a @ s pending)"
  have first: "derives n (scan_while src pending p) s [] t"
    using scan_while_derives[of src pending s n p] sp src cap
    by (simp add: t_def a_def b_def)
  have ts: "t src = b" and tp: "t pending = rev a @ s pending" and te: "t scratch = []" and tdv: "t dst = s dst"
    using assms by (simp_all add: t_def)
  have len: "length a + length b = length xs" using split by (metis length_append)
  have room: "length (t pending) + length (t dst) \<le> n" using cap len tp tdv by simp
  define u where "u = t(pending := [], dst := t pending @ t dst)"
  have commit: "derives n (commit_pending pending scratch dst) t [] u"
    unfolding u_def by (rule commit_pending_derives) (use ps pd td te room in simp_all)
  have us: "u src = b" and ud: "u dst = rev a @ s pending @ s dst"
    using assms ts tp tdv by (simp_all add: u_def)
  have cap': "length (u dst) + length b + 1 \<le> n" using cap len ud by simp
  have add: "derives n (add_leaf_line src dst enc) u []
    (u(src := [], dst := enc (scalar_of 10) # rev b @ u dst))"
    by (rule add_leaf_line_cells) (use sd us cap' in simp_all)
  have branch: "derives n (Predict (\<lambda>v. case v src of None \<Rightarrow> Store pending (enc (scalar_of 10))
    | Some _ \<Rightarrow> commit_pending pending scratch dst ;; add_leaf_line src dst enc)) t []
    (u(src := [], dst := enc (scalar_of 10) # rev b @ u dst))"
    by (rule derives.inspect) (use bn ts derives_seq0[OF commit add] in \<open>cases b; simp add: peek_def\<close>)
  have revsplit: "rev b @ rev a = rev xs" using split by (metis rev_append)
  have eq: "u(src := [], dst := enc (scalar_of 10) # rev b @ u dst) =
    s(src := [], pending := [], dst := enc (scalar_of 10) # rev xs @ s pending @ s dst)"
    using sp ss sd ps pd td empty revsplit by (auto simp: u_def t_def fun_eq_iff)
  show ?thesis unfolding indent_leaf_line_def eq[symmetric] by (rule derives_seq0[OF first branch])
qed
lemma finish_indent_derives:
  assumes pb: "pending \<noteq> buf" and pd: "pending \<noteq> dst" and bd: "buf \<noteq> dst"
    and cap: "length (s buf) + length (s dst) \<le> n"
  shows "derives n (finish_indent pending buf dst) s []
    (s(pending := [], buf := [], dst := rev (s buf) @ s dst))"
proof -
  define t where "t = s(pending := [])"
  have a: "derives n (clear_stack pending) s [] t" by (simp add: t_def clear_stack_derives)
  have room: "length (t buf) + length (t dst) \<le> n" using pb pd cap by (simp add: t_def)
  have b: "derives n (drain buf dst) t [] (t(buf := [], dst := rev (t buf) @ t dst))"
    by (rule drain_derives) (use bd room in simp_all)
  have eq: "t(buf := [], dst := rev (t buf) @ t dst) =
    s(pending := [], buf := [], dst := rev (s buf) @ s dst)"
    using pb pd by (auto simp: t_def fun_eq_iff)
  show ?thesis unfolding finish_indent_def eq[symmetric] by (rule derives_seq0[OF a b])
qed
end