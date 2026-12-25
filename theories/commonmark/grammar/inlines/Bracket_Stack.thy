theory Bracket_Stack
  imports RTG.RTG_Syntax Inline_Pieces Two_Sided_Trimming
begin

datatype b_cell = BP piece_cell | BO bool bool

instance b_cell :: finite
proof
  have e: "UNIV = range BP \<union> range (\<lambda>(a,b). BO a b)"
    by (rule UNIV_eq_I; case_tac x; auto simp: image_iff)
  show "finite (UNIV :: b_cell set)" by (subst e) simp
qed

datatype b_lane = BAcc | BNow | BScratch
instance b_lane :: finite
proof
  have e: "UNIV = {BAcc, BNow, BScratch}" by (rule UNIV_eq_I; case_tac x; simp_all)
  show "finite (UNIV :: b_lane set)" by (subst e) simp
qed

type_synonym b_phrase = "(b_lane,b_cell,scalar) phrase"
type_synonym b_store = "(b_lane,b_cell) store"

definition b_at :: "b_cell list \<Rightarrow> piece_cell list \<Rightarrow> b_store" where
  "b_at zs w = (\<lambda>i. case i of BAcc \<Rightarrow> zs | BNow \<Rightarrow> map BP w | BScratch \<Rightarrow> [])"

lemma b_at_simps [simp]:
  "b_at zs w BAcc = zs" "b_at zs w BNow = map BP w" "b_at zs w BScratch = []"
  by (simp_all add: b_at_def)

abbreviation b_word where "b_word w \<equiv> map BP (rev w)"
abbreviation b_lit where "b_lit c \<equiv> DoneCell (literal c)"
abbreviation b_opener where
  "b_opener img \<equiv> (if img then [b_lit (scalar_of 33), b_lit (scalar_of 91)] else [b_lit (scalar_of 91)])"

fun b_off :: "b_cell \<Rightarrow> b_cell" where
  "b_off (BP x) = BP x" | "b_off (BO img act) = BO img (img \<and> act)"
fun b_flat :: "b_cell \<Rightarrow> piece_cell list" where
  "b_flat (BP x) = [x]" | "b_flat (BO img act) = rev (b_opener img)"
abbreviation b_flatten where "b_flatten zs \<equiv> rev (concat (map b_flat zs))"

fun b_is_piece :: "b_cell \<Rightarrow> bool" where
  "b_is_piece (BP x) = True" | "b_is_piece (BO img act) = False"

rtg_fragment b_split :: b_phrase where
  "b_split" ::= \<open>scan_while BAcc BNow b_is_piece\<close>
rtg_end

rtg_fragment b_join :: b_phrase where
  "b_join" ::= \<open>drain BNow BAcc\<close>
rtg_end

rtg_fragment b_fail :: "bool \<Rightarrow> b_phrase" where
  "b_fail img" ::=
    pop "BAcc"
    \<open>pushes BAcc (map BP (b_opener img))\<close>
    b_join
    push "BAcc" "BP (b_lit (scalar_of (ASCII '']'')))"
rtg_end

rtg_fragment b_commit :: "bool \<Rightarrow> b_phrase" where
  "b_commit img" ::=
    pop "BAcc"
    (when_top "img"
       (empty)
     otherwise_top
       (\<open>route BAcc BScratch (\<lambda>x. [b_off x])\<close>
        \<open>drain BScratch BAcc\<close>))
rtg_end

rtg_fragment b_finish :: b_phrase where
  "b_finish" ::= \<open>route BAcc BNow (\<lambda>x. map BP (b_flat x))\<close>
rtg_end

lemma b_at_updates [simp]:
  "(b_at zs w)(BAcc := zz) = b_at zz w"
  "(b_at zs w)(BNow := map BP ww) = b_at zs ww"
  "(b_at zs w)(BNow := []) = b_at zs []"
  "(b_at zs w)(BNow := BP x # map BP w) = b_at zs (x # w)"
  "(b_at zs w)(BScratch := []) = b_at zs w"
  by (auto simp: b_at_def fun_eq_iff split: b_lane.splits)

lemma b_join_derives:
  assumes "length zs + length w \<le> n"
  shows "derives n b_join (b_at zs w) [] (b_at (b_word w @ zs) [])"
proof -
  have r: "derives n (drain BNow BAcc) (b_at zs w) []
    ((b_at zs w)(BNow := [], BAcc := rev (b_at zs w BNow) @ b_at zs w BAcc))"
    by (rule drain_derives) (use assms in simp_all)
  show ?thesis using r by (simp add: b_join_def rev_map)
qed

lemma b_split_aux:
  assumes stop: "zs = [] \<or> (\<exists>img act rest. zs = BO img act # rest)"
    and cap: "length xs + length w \<le> n"
  shows "derives n b_split (b_at (map BP xs @ zs) w) [] (b_at zs (rev xs @ w))"
  using cap
proof (induction xs arbitrary: w)
  case Nil
  have "derives n b_split (b_at zs w) [] (b_at zs w)"
    unfolding b_split_def scan_while_def
    by (rule derives.stop) (use stop in \<open>auto simp: peek_def\<close>)
  then show ?case by simp
next
  case (Cons x xs)
  have move: "derives n (move1 BAcc BNow) (b_at (BP x # map BP xs @ zs) w) []
      (b_at (map BP xs @ zs) (x # w))"
    using move1_derives[of BAcc BNow "b_at (BP x # map BP xs @ zs) w" "BP x" "map BP xs @ zs" n]
      Cons.prems by simp
  have tail: "derives n b_split (b_at (map BP xs @ zs) (x # w)) []
      (b_at zs (rev xs @ (x # w)))"
    by (rule Cons.IH) (use Cons.prems in simp)
  have guard: "(case peek (b_at (BP x # map BP xs @ zs) w) BAcc of None \<Rightarrow> False | Some x \<Rightarrow> b_is_piece x)"
    by (simp add: peek_def)
  have dec: "length (b_at (map BP xs @ zs) (x # w) BAcc) < length (b_at (BP x # map BP xs @ zs) w BAcc)"
    by (simp add: b_at_def)
  show ?case unfolding b_split_def scan_while_def
    using derives_more0[where R="Consume BAcc" and g="\<lambda>v. case v BAcc of None \<Rightarrow> False | Some x \<Rightarrow> b_is_piece x" and a="move1 BAcc BNow", OF guard move] tail dec unfolding b_split_def scan_while_def by simp
qed

lemma b_split_derives:
  assumes "zs = [] \<or> (\<exists>img act rest. zs = BO img act # rest)" "length w \<le> n"
  shows "derives n b_split (b_at (b_word w @ zs) []) [] (b_at zs w)"
  using b_split_aux[OF assms(1), of "rev w" "[]" n] assms(2) by simp

lemma b_flat_bound: "length (concat (map b_flat zs)) \<le> 2 * length zs"
proof (induction zs)
  case Nil then show ?case by simp
next
  case (Cons a zs)
  have "length (b_flat a) \<le> 2" by (cases a) (auto split: bool.splits)
  then show ?case using Cons.IH by simp
qed

lemma b_flat_map: "concat (map (\<lambda>x. map BP (b_flat x)) zs) = map BP (concat (map b_flat zs))"
  by (induction zs) simp_all

lemma b_finish_derives:
  assumes "2 * length zs \<le> n"
  shows "derives n b_finish (b_at zs []) [] (b_at [] (b_flatten zs))"
proof -
  have bound: "length (concat (map (\<lambda>x. map BP (b_flat x)) zs)) \<le> n"
    using b_flat_bound[of zs] assms by (simp add: b_flat_map)
  have r: "derives n (route BAcc BNow (\<lambda>x. map BP (b_flat x))) (b_at zs []) []
    ((b_at zs [])(BAcc := [], BNow := rev (concat (map (\<lambda>x. map BP (b_flat x)) zs))))"
    using route_derives[of BAcc BNow "b_at zs []" "\<lambda>x. map BP (b_flat x)" n] bound by simp
  show ?thesis using r by (simp add: b_finish_def b_flat_map rev_map)
qed

lemma b_fail_derives:
  assumes cap: "length zs + length w + 3 \<le> n"
  shows "derives n (b_fail img) (b_at (BO img act # zs) w) []
    (b_at (b_word (b_opener img @ w @ [b_lit (scalar_of 93)]) @ zs) [])"
proof -
  define op where "op = b_opener img"
  have olen: "length op \<le> 2" unfolding op_def by (cases img) simp_all
  have a: "derives n (Discard BAcc) (b_at (BO img act # zs) w) [] (b_at zs w)"
    using scalar_toss[of "b_at (BO img act # zs) w" BAcc "BO img act" zs n] by simp
  have b: "derives n (pushes BAcc (map BP op)) (b_at zs w) [] (b_at (b_word op @ zs) w)"
    using pushes_derives[of "b_at zs w" BAcc "map BP op" n] cap olen
    by (simp add: rev_map)
  have c: "derives n b_join (b_at (b_word op @ zs) w) []
      (b_at (b_word w @ b_word op @ zs) [])"
    using b_join_derives[of "b_word op @ zs" w n] cap olen by simp
  have d: "derives n (Store BAcc (BP (b_lit (scalar_of 93))))
      (b_at (b_word w @ b_word op @ zs) []) []
      (b_at (BP (b_lit (scalar_of 93)) # b_word w @ b_word op @ zs) [])"
    using scalar_put[of "b_at (b_word w @ b_word op @ zs) []" BAcc n "BP (b_lit (scalar_of 93))"] cap olen by simp
  show ?thesis using derives_seq0[OF a derives_seq0[OF b derives_seq0[OF c d]]]
    by (simp add: b_fail_def op_def rev_map)
qed

lemma b_commit_derives:
  assumes cap: "length zs \<le> n"
  shows "derives n (b_commit img) (b_at (BO img act # zs) w) []
    (b_at (if img then zs else map b_off zs) w)"
proof -
  have pop: "derives n (Discard BAcc) (b_at (BO img act # zs) w) [] (b_at zs w)"
    using scalar_toss[of "b_at (BO img act # zs) w" BAcc "BO img act" zs n] by simp
  define t where "t = (b_at [] w)(BScratch := rev (map b_off zs))"
  have route: "derives n (route BAcc BScratch (\<lambda>x. [b_off x])) (b_at zs w) [] t"
    using route_derives[of BAcc BScratch "b_at zs w" "\<lambda>x. [b_off x]" n] cap
    by (simp add: t_def)
  have drain: "derives n (drain BScratch BAcc) t [] (b_at (map b_off zs) w)"
  proof -
    have eq: "t(BScratch := [], BAcc := rev (t BScratch) @ t BAcc) = b_at (map b_off zs) w"
      unfolding t_def by (auto simp: b_at_def fun_eq_iff split: b_lane.splits)
    have r: "derives n (drain BScratch BAcc) t []
        (t(BScratch := [], BAcc := rev (t BScratch) @ t BAcc))"
      using drain_derives[of BScratch BAcc t n] cap by (simp add: t_def)
    show ?thesis using r eq by simp
  qed
  have rest: "derives n (if img then Silent else route BAcc BScratch (\<lambda>x. [b_off x]) ;; drain BScratch BAcc)
      (b_at zs w) [] (b_at (if img then zs else map b_off zs) w)"
    using derives_seq0[OF route drain] by (cases img) (simp_all add: derives.skip)
  show ?thesis unfolding b_commit_def by (rule derives_seq0[OF pop rest])
qed

end
