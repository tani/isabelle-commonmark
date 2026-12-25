theory Tape_Stack_Representation imports Tape_Grammar begin

definition view where
 "view xs R = (R = map Some (tl xs) \<or> (xs\<noteq>[] \<and> R = map Some (tl xs) @ [None]))"

definition stores where
 "stores B s u = (\<forall>i. view (s i) (u (i,True)) \<and> length (u (i,False))+length (s i) \<le> Suc B)"

lemma has_room: "stores B s u \<Longrightarrow> room (Suc B) u i"
  unfolding stores_def room_def by (drule spec[of _ i], cases "s i"; auto simp: view_def; arith)

lemma left_step:
  assumes s: "stores B s u" and fit: "length (s i)<B"
  shows "stores B (s(i:=a#s i)) (side u i False (peek s i))"
proof -
  have b: "length (tl (u (i,False))) + Suc (length (s i)) \<le> Suc B"
    using s[unfolded stores_def, rule_format, of i] fit by (simp; arith)
  show ?thesis unfolding stores_def
  proof
    fix j
    show "view ((s(i:=a#s i)) j) (side u i False (peek s i) (j,True)) \<and>
      length (side u i False (peek s i) (j,False)) + length ((s(i:=a#s i)) j) \<le> Suc B"
      using s[unfolded stores_def, rule_format, of j] b
      by (cases "j=i"; cases "s i"; auto simp: view_def side_def peek_def)
  qed
qed

lemma right_step:
 assumes s: "stores B s u" and top: "s i=a#xs"
 shows "stores B (s(i:=xs)) (side u i True None)"
       "(peek s)(i:=getcell None (u (i,True))) = peek (s(i:=xs))"
proof -
  show "stores B (s(i:=xs)) (side u i True None)"
    unfolding stores_def
  proof
    fix j
    show "view ((s(i:=xs)) j) (side u i True None (j,True)) \<and>
      length (side u i True None (j,False)) + length ((s(i:=xs)) j) \<le> Suc B"
      using s[unfolded stores_def, rule_format, of j]
      by (cases "j=i"; cases xs; auto simp: side_def top view_def)
  qed
  show "(peek s)(i:=getcell None (u (i,True))) = peek (s(i:=xs))"
    using s[unfolded stores_def, rule_format, of i]
    by (rule_tac ext; cases xs; auto simp: top view_def getcell_def peek_def)
qed
end
