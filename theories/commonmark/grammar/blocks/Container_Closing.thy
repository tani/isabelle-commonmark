theory Container_Closing
  imports RTG.RTG_Syntax Block_Skeleton
begin

section \<open>Restoring the matched cut and closing by depth\<close>

rtg_fragment join_frames :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> ('i,'a,scalar) phrase" where
  "join_frames outer inner debt tick" ::=
    while "\<lambda>v. v outer \<noteq> None" decreases "outer" (
      \<open>move1 outer inner\<close>
      push "debt" "tick")
  rtg_end

lemma join_frames_derives:
  assumes dis: "distinct [i,j,d]" and src: "s i = xs"
    and dst: "length xs + length (s j) \<le> n" and room: "length xs + length (s d) \<le> n"
  shows "derives n (join_frames i j d tick) s []
     (s(i := [], j := rev xs @ s j, d := replicate (length xs) tick @ s d))"
  using src dst room
proof (induction xs arbitrary: s)
  case Nil
  have e: "s(i := [], j := rev [] @ s j, d := replicate (length []) tick @ s d) = s"
    using Nil by (auto simp: fun_eq_iff)
  show ?case unfolding join_frames_def e by (rule derives.stop) (simp add: peek_def Nil)
next
  case (Cons x xs)
  let ?a = "s(i := xs, j := x # s j)"
  let ?b = "?a(d := tick # s d)"
  have a: "derives n (move1 i j) s [] ?a" by (rule move1_derives) (use dis Cons.prems in auto)
  have b: "derives n (Store d tick) ?a [] ?b" using scalar_put[where s="?a" and n=n and i=d and a=tick]
    Cons.prems dis by auto
  have tail: "derives n (join_frames i j d tick) ?b []
      (?b(i := [], j := rev xs @ ?b j, d := replicate (length xs) tick @ ?b d))"
    by (rule Cons.IH) (use dis Cons.prems in auto)
  have e: "?b(i := [], j := rev xs @ ?b j, d := replicate (length xs) tick @ ?b d) =
      s(i := [], j := rev (x#xs) @ s j, d := replicate (length (x#xs)) tick @ s d)"
    using dis by (auto simp: fun_eq_iff replicate_append_same)
  show ?case unfolding join_frames_def
    by (rule derives_more0[OF _ derives_seq0[OF a b] tail[unfolded e join_frames_def]]) (use dis Cons.prems in \<open>simp_all add: peek_def\<close>)
qed

locale close_codec = frame_codec enc dec for enc :: "fr_sym \<Rightarrow> 'a" and dec +
  fixes raw :: "beam \<Rightarrow> 'a"
begin

definition close_frame :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "close_frame f b = (Predict (\<lambda>v. case v f of None \<Rightarrow> Silent | Some x \<Rightarrow> Store b (raw (frame_end (dec x)))) ;;
      pop_frame f)"

definition pay_frames :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "pay_frames f b d = Repeat (Consume d) (\<lambda>v. v d \<noteq> None) (Discard d ;; close_frame f b)"

end

end
