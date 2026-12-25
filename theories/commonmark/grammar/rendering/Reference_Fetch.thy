theory Reference_Fetch
  imports Packets
begin

lemma erase_derives:
  "derives n (erase i) s [] (s(i := []))"
proof (induction "length (s i)" arbitrary: s rule: less_induct)
  case less
  show ?case
  proof (cases "s i")
    case Nil
    have eq: "s(i := []) = s" using Nil by (simp add: fun_eq_iff)
    show ?thesis unfolding eq erase_def
      by (rule derives.stop) (simp add: peek_def Nil)
  next
    case (Cons x xs)
    have body: "derives n (Discard i) s [] (s(i := xs))"
      by (rule derives.toss) (rule Cons)
    have tail: "derives n (erase i) (s(i := xs)) [] (s(i := []))"
      using less.hyps[of "s(i := xs)"] Cons by simp
    have dec: "(\<lambda>v. v i \<noteq> None) (peek (s(i := xs))) \<Longrightarrow> decreases (Consume i) s (s(i := xs))"
      using Cons by simp
    have guard: "(\<lambda>v. v i \<noteq> None) (peek s)" using Cons by (simp add: peek_def)
    show ?thesis unfolding erase_def
      by (rule derives_more0[OF guard body tail[unfolded erase_def]]) (use dec in simp)
  qed
qed

lemma scan_key_prefix:
  assumes "s src = xs @ sym KeyEnd # rest" "src \<noteq> dst"
    "length xs + length (s dst) \<le> n" "\<forall>x\<in>set xs. on_key x"
  shows "derives n (scan_while src dst on_key) s []
    (s(src := sym KeyEnd # rest, dst := rev xs @ s dst))"
  using assms
proof (induction xs arbitrary: s)
  case Nil
  have eq: "s(src := sym KeyEnd # rest, dst := s dst) = s"
    using Nil.prems by (auto simp: fun_eq_iff)
  have stop: "derives n (scan_while src dst on_key) s [] s"
    unfolding scan_while_def by (rule derives.stop) (simp add: peek_def Nil.prems)
  show ?case using stop eq by (simp only: rev.simps append_Nil eq)
next
  case (Cons x xs)
  have src: "s src = x # (xs @ sym KeyEnd # rest)" using Cons.prems by simp
  define t where "t = s(src := xs @ sym KeyEnd # rest, dst := x # s dst)"
  have room: "length (s dst) < n" using Cons.prems by simp
  have body: "derives n (move1 src dst) s [] t"
    unfolding t_def by (rule move1_derives[OF Cons.prems(2) src room])
  have tail: "derives n (scan_while src dst on_key) t []
      (t(src := sym KeyEnd # rest, dst := rev xs @ t dst))"
    by (rule Cons.IH) (use Cons.prems in \<open>auto simp: t_def\<close>)
  have eq: "t(src := sym KeyEnd # rest, dst := rev xs @ t dst) =
      s(src := sym KeyEnd # rest, dst := rev (x # xs) @ s dst)"
    using Cons.prems(2) by (auto simp: t_def fun_eq_iff)
  have guard: "(case peek s src of None \<Rightarrow> False | Some x \<Rightarrow> on_key x)"
    using src Cons.prems by (simp add: peek_def)
  have dec: "(case peek t src of None \<Rightarrow> False | Some x \<Rightarrow> on_key x) \<Longrightarrow> decreases (Consume src) s t"
    using src Cons.prems(2) by (simp add: t_def)
  show ?case unfolding scan_while_def
    by (rule derives_more0[OF guard body tail[unfolded eq scan_while_def]]) (use dec in simp)
qed

lemma fetch_derives:
  fixes s :: "('i channel, 'a symbol) store" and rest :: "'a symbol list"
  assumes pos: "0 < n" and keycap: "length key \<le> n"
    and defcap: "length (ref_tape rs) \<le> n"
    and seek: "ref_seek key rs = Some suffix"
  obtains bk where
    "derives n fetch (packet_store s rs (rev (map (sym \<circ> KeyChar) key) @ sym KeyEnd # rest) f) []
      ((packet_store s rs rest f)(Inl Defs := map sym suffix, Inl DefBack := bk))"
    "rev bk @ map sym suffix = map sym (ref_tape rs)"
proof -
  let ?xs = "map (sym \<circ> KeyChar) key :: 'a symbol list"
  let ?s0 = "packet_store s rs (rev ?xs @ sym KeyEnd # rest) f"
  let ?s1 = "?s0(Inl Events := sym KeyEnd # rest, Inl Key := ?xs)"
  let ?s2 = "?s1(Inl Events := rest)"
  have chars: "\<forall>x\<in>set (rev ?xs). on_key x" by auto
  have scan: "derives n (scan_while (Inl Events) (Inl Key) on_key) ?s0 [] ?s1"
    using scan_key_prefix[where s="?s0" and src="Inl Events" and dst="Inl Key"
      and xs="rev ?xs" and rest=rest and n=n] keycap chars
    by (simp add: packet_store_def)
  have toss: "derives n (Discard (Inl Events)) ?s1 [] ?s2"
    unfolding atomize_eq by (rule derives.toss) (simp add: packet_store_def)
  have search_ex: "\<exists>t. derives n (ref_search (Inl Key) (Inl KeyBack) (Inl Defs) (Inl DefBack)
        (Inl Found) marker unref) ?s2 [] t \<and>
      t (Inl Key) = ?s2 (Inl Key) \<and> t (Inl KeyBack) = [] \<and>
      t (Inl Defs) = map sym suffix \<and>
      rev (t (Inl DefBack)) @ t (Inl Defs) = map sym (ref_tape rs) \<and>
      t (Inl Found) = [marker] \<and>
      (\<forall>i. i \<notin> {Inl Key, Inl KeyBack, Inl Defs, Inl DefBack, Inl Found} \<longrightarrow> t i = ?s2 i)"
    using ref_search_all[where kr="Inl Key" and kb="Inl KeyBack" and dr="Inl Defs"
      and db="Inl DefBack" and flag="Inl Found" and dec=unref and enc=sym and s="?s2"
      and mark=marker and key=key and rs=rs and n=n] pos keycap defcap seek
    by (simp add: packet_store_def)
  then obtain t where search: "derives n (ref_search (Inl Key) (Inl KeyBack) (Inl Defs) (Inl DefBack)
        (Inl Found) marker unref) ?s2 [] t"
    and facts: "t (Inl Key) = ?xs" "t (Inl KeyBack) = []"
      "t (Inl Defs) = map sym suffix"
      "rev (t (Inl DefBack)) @ t (Inl Defs) = map sym (ref_tape rs)"
      "t (Inl Found) = [marker]"
      "\<And>i. i \<notin> {Inl Key, Inl KeyBack, Inl Defs, Inl DefBack, Inl Found} \<Longrightarrow> t i = ?s2 i"
    by (auto simp: packet_store_def)
  let ?t1 = "t(Inl Found := [])"
  have clearflag: "derives n (Discard (Inl Found)) t [] ?t1"
    by (rule derives.toss) (rule facts(5))
  have clearkey: "derives n (erase (Inl Key)) ?t1 [] (?t1(Inl Key := []))"
    by (rule erase_derives)
  have eq: "?t1(Inl Key := []) =
      (packet_store s rs rest f)(Inl Defs := map sym suffix, Inl DefBack := t (Inl DefBack))"
    using facts by (auto simp: packet_store_def fun_eq_iff)
  have run: "derives n fetch ?s0 []
      ((packet_store s rs rest f)(Inl Defs := map sym suffix, Inl DefBack := t (Inl DefBack)))"
    unfolding fetch_def
    using derives_seq0[OF scan derives_seq0[OF toss derives_seq0[OF search derives_seq0[OF clearflag clearkey]]]] eq
    by (simp only: eq)
  show thesis by (rule that[OF run]) (use facts in simp)
qed

end
