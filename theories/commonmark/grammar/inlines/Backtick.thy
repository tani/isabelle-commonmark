theory Backtick
  imports RTG.RTG_Syntax Run_Length_Comparison
begin

section \<open>Matching a saved run length\<close>

rtg_fragment backtick_search :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> ('i,'a,scalar) phrase" where
  "backtick_search i j u v b f p flag" ::=
    while "\<lambda>h. h i \<noteq> None \<and> h f = None" decreases "i"
      (inspect "h"
         (case_top "h i"
            on "None" (empty)
            on "Some x"
              (when_top "p x"
                 (\<open>compare_run i j u v p
                    (\<lambda>le ge. if le \<and> ge then toss_while i p ;; Store f flag
                             else scan_while i b p)\<close>)
               otherwise_top
                 (\<open>move1 i b\<close>))))
rtg_end

lemma backtick_search_stop:
  assumes "s i = [] \<or> s f \<noteq> []"
  shows "derives n (backtick_search i j u v b f p flag) s [] s"
  unfolding backtick_search_def
  by (rule derives.stop) (use assms in \<open>auto simp: peek_def split: list.splits\<close>)

lemma backtick_search_step:
  assumes head: "s i = x # xs" and clear: "s f = []"
    and body: "derives n (if p x then compare_run i j u v p
      (\<lambda>le ge. if le \<and> ge then toss_while i p ;; Store f flag
               else scan_while i b p) else move1 i b) s [] t"
    and dec: "t i \<noteq> [] \<Longrightarrow> t f = [] \<Longrightarrow> length (t i) < length (s i)"
    and tail: "derives n (backtick_search i j u v b f p flag) t out z"
  shows "derives n (backtick_search i j u v b f p flag) s out z"
  unfolding backtick_search_def
proof (rule derives_more0)
  show "(\<lambda>h. h i \<noteq> None \<and> h f = None) (peek s)"
    using head clear by (simp add: peek_def)
  show "derives n (Predict (\<lambda>h. case h i of None \<Rightarrow> Silent | Some x \<Rightarrow>
    if p x then compare_run i j u v p
      (\<lambda>le ge. if le \<and> ge then toss_while i p ;; Store f flag
               else scan_while i b p) else move1 i b)) s [] t"
    by (rule derives.inspect) (use head body in \<open>simp add: peek_def\<close>)
  show "derives n (Repeat (Consume i) (\<lambda>h. h i \<noteq> None \<and> h f = None)
    (Predict (\<lambda>h. case h i of None \<Rightarrow> Silent | Some x \<Rightarrow>
      if p x then compare_run i j u v p
        (\<lambda>le ge. if le \<and> ge then toss_while i p ;; Store f flag
                 else scan_while i b p) else move1 i b))) t out z"
    using tail by (simp only: backtick_search_def)
  show "(\<lambda>h. h i \<noteq> None \<and> h f = None) (peek t) \<Longrightarrow> decreases (Consume i) s t"
    using dec by (simp add: exposed_empty)
qed

lemma backtick_search_match:
  assumes dis: "distinct [i,j,u,v,b,f]"
    and head: "s i = x # xs" "p x"
    and empty: "s j = []" "s v = []" "s f = []"
    and cap: "length (s i) + length (s b) \<le> n" "length (s u) \<le> n" "s u \<noteq> []"
    and eq: "length (takeWhile p (s i)) = length (s u)"
  shows "derives n (backtick_search i j u v b f p flag) s []
    (s(i := dropWhile p (s i), f := [flag]))"
proof -
  define t where "t = s(i := dropWhile p (s i))"
  define z where "z = t(f := [flag])"
  have toss: "derives n (toss_while i p) s [] t"
    by (simp only: t_def toss_while_derives)
  have room: "length (t f) < n" using dis empty cap head by (auto simp: t_def)
  have put: "derives n (Store f flag) t [] z"
  proof -
    have h: "derives n (Store f flag) t [] (t(f := flag # t f))"
      by (rule derives.put) (rule room)
    have tf: "t f = []" using dis empty by (auto simp: t_def)
    show ?thesis using h by (simp only: z_def tf)
  qed
  have seq: "derives n (toss_while i p ;; Store f flag) s [] z"
    by (rule derives_seq0[OF toss put])
  have compare: "derives n (compare_run i j u v p
    (\<lambda>le ge. if le \<and> ge then toss_while i p ;; Store f flag else scan_while i b p)) s [] z"
    by (rule compare_run_derives) (use dis empty cap eq seq in auto)
  have body: "derives n (if p x then compare_run i j u v p
      (\<lambda>le ge. if le \<and> ge then toss_while i p ;; Store f flag else scan_while i b p)
      else move1 i b) s [] z"
    using head compare by simp
  have stop: "derives n (backtick_search i j u v b f p flag) z [] z"
    by (rule backtick_search_stop) (use dis in \<open>simp add: z_def\<close>)
  have dec: "z i \<noteq> [] \<Longrightarrow> z f = [] \<Longrightarrow> length (z i) < length (s i)"
    by (simp add: z_def)
  have run: "derives n (backtick_search i j u v b f p flag) s [] z"
    by (rule backtick_search_step[OF head(1) empty(3) body dec stop])
  show ?thesis using run by (simp only: z_def t_def)
qed

lemma backtick_search_mismatch:
  assumes dis: "distinct [i,j,u,v,b,f]"
    and head: "s i = x # xs" "p x"
    and empty: "s j = []" "s v = []" "s f = []"
    and cap: "length (s i) + length (s b) \<le> n" "length (s u) \<le> n"
    and neq: "length (takeWhile p (s i)) \<noteq> length (s u)"
    and tail: "derives n (backtick_search i j u v b f p flag)
      (s(i := dropWhile p (s i), b := rev (takeWhile p (s i)) @ s b)) out z"
  shows "derives n (backtick_search i j u v b f p flag) s out z"
proof -
  let ?t = "s(i := dropWhile p (s i), b := rev (takeWhile p (s i)) @ s b)"
  have scan: "derives n (scan_while i b p) s [] ?t"
    by (rule scan_while_derives) (use dis cap in auto)
  have compare: "derives n (compare_run i j u v p
    (\<lambda>le ge. if le \<and> ge then toss_while i p ;; Store f flag else scan_while i b p)) s [] ?t"
    by (rule compare_run_derives) (use dis empty cap neq scan in auto)
  have body: "derives n (if p x then compare_run i j u v p
      (\<lambda>le ge. if le \<and> ge then toss_while i p ;; Store f flag else scan_while i b p)
      else move1 i b) s [] ?t"
    using head compare by simp
  have dec: "?t i \<noteq> [] \<Longrightarrow> ?t f = [] \<Longrightarrow> length (?t i) < length (s i)"
    using head dis by (simp add: le_imp_less_Suc length_dropWhile_le)
  show ?thesis by (rule backtick_search_step[OF head(1) empty(3) body dec tail])
qed

lemma backtick_search_plain:
  assumes dis: "i \<noteq> b" and head: "s i = x # xs" "\<not> p x"
    and clear: "s f = []" and cap: "length (s i) + length (s b) \<le> n"
    and tail: "derives n (backtick_search i j u v b f p flag)
      (s(i := xs, b := x # s b)) out z"
  shows "derives n (backtick_search i j u v b f p flag) s out z"
proof -
  have room: "length (s b) < n" using cap head by simp
  have step: "derives n (move1 i b) s [] (s(i := xs, b := x # s b))"
    by (rule move1_derives[OF dis head(1) room])
  have dec: "(s(i := xs, b := x # s b)) i \<noteq> [] \<Longrightarrow> (s(i := xs, b := x # s b)) f = [] \<Longrightarrow>
    length ((s(i := xs, b := x # s b)) i) < length (s i)"
    using head dis by simp
  show ?thesis by (rule backtick_search_step[OF head(1) clear _ dec tail]) (use head step in simp)
qed

end
