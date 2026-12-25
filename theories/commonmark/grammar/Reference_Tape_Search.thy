theory Reference_Tape_Search
  imports Track_Transfer
begin

section \<open>Reference tape encoding\<close>

datatype ref_symbol = KeyChar scalar | KeyEnd | DestChar scalar | TitleChar scalar | RefEnd

definition ref_entry :: "source \<times> target \<Rightarrow> ref_symbol list" where
  "ref_entry e = (case e of (key, Target dest title) \<Rightarrow>
    map KeyChar key @ [KeyEnd] @ map DestChar dest @
      map TitleChar (case title of None \<Rightarrow> [] | Some t \<Rightarrow> t) @ [RefEnd])"

definition ref_tape :: "references \<Rightarrow> ref_symbol list" where
  "ref_tape rs = concat (map ref_entry rs)"

text \<open>A stack-to-stack transfer uses only the exposed source head and never
  emits output.  Its result is suitable for restoring either cursor.\<close>

definition cursor_transfer :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "cursor_transfer src dst = Repeat (Consume src) (\<lambda>v. v src \<noteq> None)
    (Predict (\<lambda>v. case v src of None \<Rightarrow> Silent
       | Some x \<Rightarrow> Discard src ;; Store dst x))"

lemma cursor_transfer_derives_gen:
  assumes distinct: "src \<noteq> dst" and size: "length (s src) = k"
    and room: "length (s src) + length (s dst) \<le> n"
  shows "derives n (cursor_transfer src dst) s [] (transfer_store src dst id s)"
  using size room
proof (induction k arbitrary: s)
  case 0
  then have empty: "s src = []" by simp
  have st: "transfer_store src dst id s = s"
    using empty by (auto simp: transfer_store_def fun_eq_iff)
  show ?case unfolding st cursor_transfer_def
    by (rule derives.stop) (simp add: peek_def empty)
next
  case (Suc k)
  then obtain x xs where src: "s src = x # xs" and len: "length xs = k"
    by (cases "s src") auto
  define s1 where "s1 = s(src := xs)"
  define s2 where "s2 = s1(dst := x # s1 dst)"
  have guard: "(\<lambda>v. v src \<noteq> None) (peek s)"
    using src by (simp add: peek_def)
  have toss: "derives n (Discard src) s [] s1"
    unfolding s1_def by (rule derives.toss) (rule src)
  have cap: "length (s1 dst) < n"
    using Suc.prems(2) src distinct by (simp add: s1_def)
  have put: "derives n (Store dst x) s1 [] s2"
    unfolding s2_def by (rule derives.put) (rule cap)
  have body: "derives n (Predict (\<lambda>v. case v src of None \<Rightarrow> Silent
       | Some x \<Rightarrow> Discard src ;; Store dst x)) s [] s2"
  proof (rule derives.inspect)
    show "derives n ((case peek s src of None \<Rightarrow> Silent
       | Some x \<Rightarrow> Discard src ;; Store dst x)) s [] s2"
      using derives.seq[OF toss put] src by (simp add: peek_def)
  qed
  have size2: "length (s2 src) = k"
    using distinct len by (simp add: s1_def s2_def)
  have room2: "length (s2 src) + length (s2 dst) \<le> n"
    using Suc.prems(2) src distinct by (simp add: s1_def s2_def)
  have same: "transfer_store src dst id s2 = transfer_store src dst id s"
    using src distinct by (auto simp: transfer_store_def s1_def s2_def fun_eq_iff)
  have rest: "derives n (cursor_transfer src dst) s2 [] (transfer_store src dst id s)"
    using Suc.IH[OF size2 room2] same by metis
  have dec: "(\<lambda>v. v src \<noteq> None) (peek s2) \<Longrightarrow> decreases (Consume src) s s2"
    using Suc.prems(1) size2 by simp
  show ?case
    unfolding cursor_transfer_def
    by (rule derives_more0[OF guard body rest[unfolded cursor_transfer_def]]) (use dec in simp)
qed

theorem cursor_transfer_derives:
  assumes "src \<noteq> dst" "length (s src) + length (s dst) \<le> n"
  shows "derives n (cursor_transfer src dst) s [] (transfer_store src dst id s)"
  by (rule cursor_transfer_derives_gen[OF assms(1) HOL.refl assms(2)])

definition cursor_move :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a,scalar) phrase" where
  "cursor_move src dst = Predict (\<lambda>v. case v src of None \<Rightarrow> Silent
     | Some x \<Rightarrow> Discard src ;; Store dst x)"

definition ref_match_heads :: "('a \<Rightarrow> ref_symbol) \<Rightarrow> 'a option \<Rightarrow> 'a option \<Rightarrow> bool" where
  "ref_match_heads dec k d = (case (k,d) of
      (Some a, Some b) \<Rightarrow> (case (dec a, dec b) of
        (KeyChar x, KeyChar y) \<Rightarrow> x = y | _ \<Rightarrow> False)
    | _ \<Rightarrow> False)"

definition ref_compare :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('a \<Rightarrow> ref_symbol) \<Rightarrow> ('i,'a,scalar) phrase" where
  "ref_compare kr kb dr db dec = Repeat (Consume kr) (\<lambda>v. ref_match_heads dec (v kr) (v dr))
      (cursor_move kr kb ;; cursor_move dr db)"

definition ref_candidate ::
  "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> ref_symbol) \<Rightarrow> ('i,'a,scalar) phrase" where
  "ref_candidate kr kb dr db flag mark dec =
    ref_compare kr kb dr db dec ;;
    Predict (\<lambda>v. if v kr = None \<and> map_option dec (v dr) = Some KeyEnd then
      cursor_move dr db ;; cursor_transfer kb kr ;; Store flag mark
    else cursor_transfer kb kr ;;
      Repeat (Consume dr) (\<lambda>w. w dr \<noteq> None \<and> map_option dec (w dr) \<noteq> Some RefEnd)
        (cursor_move dr db) ;;
      cursor_move dr db)"

definition ref_search ::
  "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> ref_symbol) \<Rightarrow> ('i,'a,scalar) phrase" where
  "ref_search kr kb dr db flag mark dec =
    Repeat (Consume dr) (\<lambda>v. v flag = None \<and> v dr \<noteq> None)
      (ref_candidate kr kb dr db flag mark dec)"

definition ref_payload :: "target \<Rightarrow> ref_symbol list" where
  "ref_payload t = (case t of Target dest title \<Rightarrow>
    map DestChar dest @ map TitleChar (case title of None \<Rightarrow> [] | Some xs \<Rightarrow> xs) @ [RefEnd])"

lemma ref_entry_parts [simp]:
  "ref_entry (key, t) = map KeyChar key @ [KeyEnd] @ ref_payload t"
  by (cases t) (simp add: ref_entry_def ref_payload_def)

lemma ref_tape_cons [simp]:
  "ref_tape (e # es) = ref_entry e @ ref_tape es"
  by (simp add: ref_tape_def)

fun ref_seek :: "source \<Rightarrow> references \<Rightarrow> ref_symbol list option" where
  "ref_seek key [] = None"
| "ref_seek key ((candidate, t) # rs) =
    (if key = candidate then Some (ref_payload t @ ref_tape rs) else ref_seek key rs)"

lemma ref_seek_first:
  assumes "\<forall>p\<in>set before. fst p \<noteq> key"
  shows "ref_seek key (before @ (key,t) # after) = Some (ref_payload t @ ref_tape after)"
  using assms by (induction before) (auto split: prod.splits)

lemma ref_seek_none:
  "ref_seek key rs = None \<longleftrightarrow> (\<forall>p\<in>set rs. fst p \<noteq> key)"
  by (induction rs) (auto split: prod.splits if_splits)

lemma cursor_move_derives:
  assumes "src \<noteq> dst" "s src = x # xs" "length (s dst) < n"
  shows "derives n (cursor_move src dst) s [] (s(src := xs, dst := x # s dst))"
proof -
  have a: "derives n (Discard src) s [] (s(src := xs))"
    using assms(2) by (rule derives.toss)
  have b: "derives n (Store dst x) (s(src := xs)) [] (s(src := xs, dst := x # s dst))"
    using assms(1,3) scalar_put[of "s(src := xs)" dst n x] by simp
  have "derives n (Discard src ;; Store dst x) s ([] @ []) (s(src := xs, dst := x # s dst))"
    by (rule derives.seq[OF a b])
  then show ?thesis using assms by (simp add: cursor_move_def peek_def derives.inspect)
qed

lemma ref_search_empty:
  assumes "s dr = []"
  shows "derives n (ref_search kr kb dr db flag mark dec) s [] s"
  unfolding ref_search_def
  by (rule derives.stop) (simp add: peek_def assms)

lemma ref_compare_derives:
  assumes distinct: "distinct [kr,kb,dr,db]"
    and keys: "s kr = xs @ krem" and defs: "s dr = xs @ drem"
    and chars: "\<forall>x\<in>set xs. \<exists>c. dec x = KeyChar c"
    and keycap: "length (s kr) + length (s kb) \<le> n"
    and defcap: "length (s dr) + length (s db) \<le> n"
    and stop: "\<not> ref_match_heads dec (case krem of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)
      (case drem of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
  shows "derives n (ref_compare kr kb dr db dec) s []
    (s(kr := krem, kb := rev xs @ s kb, dr := drem, db := rev xs @ s db))"
  using keys defs chars keycap defcap
proof (induction xs arbitrary: s)
  case Nil
  have eq: "s(kr := krem, kb := rev [] @ s kb, dr := drem, db := rev [] @ s db) = s"
    using Nil.prems(1,2) by (auto simp: fun_eq_iff)
  show ?case unfolding eq ref_compare_def
    by (rule derives.stop) (use Nil.prems(1,2) stop in \<open>simp add: peek_def\<close>)
next
  case (Cons x xs)
  have neq: "kr \<noteq> kb" "kr \<noteq> dr" "kr \<noteq> db" "kb \<noteq> dr" "kb \<noteq> db" "dr \<noteq> db"
    using distinct by auto
  have sk: "s kr = x # (xs @ krem)" and sd: "s dr = x # (xs @ drem)"
    using Cons.prems(1,2) by simp_all
  define s1 where "s1 = s(kr := xs @ krem, kb := x # s kb)"
  define s2 where "s2 = s1(dr := xs @ drem, db := x # s1 db)"
  have kroom: "length (s kb) < n" using Cons.prems(4) sk by simp
  have droom: "length (s1 db) < n"
    using Cons.prems(5) sd neq by (simp add: s1_def)
  have first: "derives n (cursor_move kr kb) s [] s1"
    unfolding s1_def by (rule cursor_move_derives[OF neq(1) sk kroom])
  have second: "derives n (cursor_move dr db) s1 [] s2"
    unfolding s2_def apply (rule cursor_move_derives[OF neq(6)])
    using sd neq unfolding s1_def apply simp
    using droom by (simp add: s1_def)
  have body: "derives n (cursor_move kr kb ;; cursor_move dr db) s [] s2"
    using derives.seq[OF first second] by simp
  have guard: "ref_match_heads dec (peek s kr) (peek s dr)"
    using Cons.prems(3) sk sd by (auto simp: peek_def ref_match_heads_def)
  have ks: "s2 kr = xs @ krem" and ds: "s2 dr = xs @ drem"
    using neq by (simp_all add: s1_def s2_def)
  have cs: "\<forall>x\<in>set xs. \<exists>c. dec x = KeyChar c" using Cons.prems(3) by simp
  have kc: "length (s2 kr) + length (s2 kb) \<le> n"
    using Cons.prems(4) sk neq by (simp add: s1_def s2_def)
  have dc: "length (s2 dr) + length (s2 db) \<le> n"
    using Cons.prems(5) sd neq by (simp add: s1_def s2_def)
  have eq: "s2(kr := krem, kb := rev xs @ s2 kb, dr := drem, db := rev xs @ s2 db) =
      s(kr := krem, kb := rev (x # xs) @ s kb, dr := drem, db := rev (x # xs) @ s db)"
    using neq by (auto simp: s1_def s2_def fun_eq_iff)
  have tail: "derives n (ref_compare kr kb dr db dec) s2 []
      (s(kr := krem, kb := rev (x # xs) @ s kb, dr := drem, db := rev (x # xs) @ s db))"
    using Cons.IH[OF ks ds cs kc dc] eq by metis
  have dec: "(\<lambda>v. ref_match_heads dec (v kr) (v dr)) (peek s2) \<Longrightarrow> decreases (Consume kr) s s2"
    using sk ks by simp
  show ?case unfolding ref_compare_def
    by (rule derives_more0[OF guard body tail[unfolded ref_compare_def]]) (use dec in simp)
qed

lemma ref_candidate_success:
  assumes dist: "distinct [kr,kb,dr,db,flag]"
    and inverse: "\<And>v. dec (enc v) = v"
    and sk: "s kr = map (enc \<circ> KeyChar) key" and sb: "s kb = []"
    and sd: "s dr = map (enc \<circ> KeyChar) key @ enc KeyEnd # rest"
    and sf: "s flag = []"
    and capk: "length key \<le> n"
    and capd: "length (s dr) + length (s db) \<le> n"
    and positive: "0 < n"
  obtains t where "derives n (ref_candidate kr kb dr db flag mark dec) s [] t"
    "t kr = s kr" "t kb = []" "t dr = rest"
    "t db = enc KeyEnd # rev (map (enc \<circ> KeyChar) key) @ s db"
    "t flag = [mark]"
    "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
proof -
  let ?xs = "map (enc \<circ> KeyChar) key"
  have neq: "distinct [kr,kb,dr,db]" "kr \<noteq> kb" "kr \<noteq> dr" "kr \<noteq> db"
      "kr \<noteq> flag" "kb \<noteq> dr" "kb \<noteq> db" "kb \<noteq> flag" "dr \<noteq> db"
      "dr \<noteq> flag" "db \<noteq> flag" using dist by auto
  define s1 where "s1 = s(kr := [], kb := rev ?xs @ s kb,
    dr := enc KeyEnd # rest, db := rev ?xs @ s db)"
  have chars: "\<forall>x\<in>set ?xs. \<exists>c. dec x = KeyChar c" using inverse by auto
  have stop: "\<not> ref_match_heads dec (case [] of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)
    (case enc KeyEnd # rest of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
    by (simp add: ref_match_heads_def)
  have comp: "derives n (ref_compare kr kb dr db dec) s [] s1"
    unfolding s1_def
    apply (rule ref_compare_derives[OF neq(1), where xs="?xs" and krem="[]" and drem="enc KeyEnd # rest"])
    using sk sd chars capk sb capd stop by simp_all
  define s2 where "s2 = s1(dr := rest, db := enc KeyEnd # s1 db)"
  have s1dr: "s1 dr = enc KeyEnd # rest" using neq by (simp add: s1_def)
  have room: "length (s1 db) < n"
    using capd sd neq by (simp add: s1_def)
  have move: "derives n (cursor_move dr db) s1 [] s2"
    unfolding s2_def by (rule cursor_move_derives[OF neq(9) s1dr room])
  define s3 where "s3 = transfer_store kb kr id s2"
  have restorecap: "length (s2 kb) + length (s2 kr) \<le> n"
    using capk sb neq by (simp add: s1_def s2_def)
  have restore: "derives n (cursor_transfer kb kr) s2 [] s3"
    unfolding s3_def by (rule cursor_transfer_derives) (use neq restorecap in auto)
  have s3flag: "s3 flag = []"
    using neq sf by (simp add: s3_def transfer_store_def s2_def s1_def)
  define t where "t = s3(flag := [mark])"
  have p: "derives n (Store flag mark) s3 [] (s3(flag := mark # s3 flag))"
    by (rule derives.put) (use positive s3flag in simp)
  have put: "derives n (Store flag mark) s3 [] t"
    unfolding t_def using p by (simp only: s3flag)
  have seq1: "derives n (cursor_transfer kb kr ;; Store flag mark) s2 [] t"
    using derives.seq[OF restore put] by simp
  have seq2: "derives n (cursor_move dr db ;; cursor_transfer kb kr ;; Store flag mark) s1 [] t"
    using derives.seq[OF move seq1] by simp
  have branch: "derives n (Predict (\<lambda>v. if v kr = None \<and> map_option dec (v dr) = Some KeyEnd then
      cursor_move dr db ;; cursor_transfer kb kr ;; Store flag mark
    else cursor_transfer kb kr ;;
      Repeat (Consume dr) (\<lambda>w. w dr \<noteq> None \<and> map_option dec (w dr) \<noteq> Some RefEnd)
        (cursor_move dr db) ;; cursor_move dr db)) s1 [] t"
    apply (rule derives.inspect)
    using seq2 neq inverse by (simp add: s1_def peek_def)
  have run: "derives n (ref_candidate kr kb dr db flag mark dec) s [] t"
    unfolding ref_candidate_def using derives.seq[OF comp branch] by simp
  have results: "t kr = s kr" "t kb = []" "t dr = rest"
    "t db = enc KeyEnd # rev ?xs @ s db" "t flag = [mark]"
    using neq sk sb sf by (simp_all add: t_def s3_def transfer_store_def s2_def s1_def)
  have other: "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
    by (simp add: t_def s3_def transfer_store_def s2_def s1_def)
  show thesis by (rule that[OF run results other])
qed

lemma ref_search_first:
  assumes dist: "distinct [kr,kb,dr,db,flag]"
    and inverse: "\<And>v. dec (enc v) = v"
    and sk: "s kr = map (enc \<circ> KeyChar) key" and sb: "s kb = []"
    and sd: "s dr = map (enc \<circ> KeyChar) key @ enc KeyEnd # rest"
    and sf: "s flag = []"
    and capk: "length key \<le> n"
    and capd: "length (s dr) + length (s db) \<le> n"
    and positive: "0 < n"
  obtains t where "derives n (ref_search kr kb dr db flag mark dec) s [] t"
    "t kr = s kr" "t kb = []" "t dr = rest"
    "t db = enc KeyEnd # rev (map (enc \<circ> KeyChar) key) @ s db"
    "t flag = [mark]"
    "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
proof -
  obtain t where cand: "derives n (ref_candidate kr kb dr db flag mark dec) s [] t"
    and facts: "t kr = s kr" "t kb = []" "t dr = rest"
      "t db = enc KeyEnd # rev (map (enc \<circ> KeyChar) key) @ s db"
      "t flag = [mark]" "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
    by (rule ref_candidate_success[where mark=mark, OF assms]) blast
  have guard: "(\<lambda>v. v flag = None \<and> v dr \<noteq> None) (peek s)"
    using sf sd by (cases key) (simp_all add: peek_def)
  have stop: "derives n (ref_search kr kb dr db flag mark dec) t [] t"
    unfolding ref_search_def by (rule derives.stop) (simp add: peek_def facts)
  have dec: "(\<lambda>v. v flag = None \<and> v dr \<noteq> None) (peek t) \<Longrightarrow> decreases (Consume dr) s t"
    by (simp add: peek_def facts)
  have run: "derives n (ref_search kr kb dr db flag mark dec) s [] t"
    unfolding ref_search_def
    by (rule derives_more0[OF guard cand stop[unfolded ref_search_def]]) (use dec in simp)
  show thesis by (rule that[OF run facts])
qed

lemma ref_scan_derives:
  assumes distinct: "src \<noteq> dst"
    and word: "s src = xs @ e # rest"
    and chars: "\<forall>x\<in>set xs. dec x \<noteq> RefEnd" and terminal: "dec e = RefEnd"
    and cap: "length (s src) + length (s dst) \<le> n"
  shows "derives n (Repeat (Consume src) (\<lambda>w. w src \<noteq> None \<and> map_option dec (w src) \<noteq> Some RefEnd)
        (cursor_move src dst) ;; cursor_move src dst) s []
     (s(src := rest, dst := e # rev xs @ s dst))"
proof -
  let ?p = "\<lambda>x. dec x \<noteq> RefEnd"
  have eq: "Repeat (Consume src) (\<lambda>w. w src \<noteq> None \<and> map_option dec (w src) \<noteq> Some RefEnd)
        (cursor_move src dst) = scan_while src dst ?p"
    unfolding scan_while_def cursor_move_def move1_def
    by (rule arg_cong2[where f="Repeat (Consume src)"]) (auto simp: fun_eq_iff split: option.splits)
  have take: "takeWhile ?p (s src) = xs"
    unfolding word using chars terminal by (induction xs) auto
  have drop: "dropWhile ?p (s src) = e # rest"
    unfolding word using chars terminal by (induction xs) auto
  define t where "t = s(src := e # rest, dst := rev xs @ s dst)"
  have scan: "derives n (scan_while src dst ?p) s [] t"
    using scan_while_derives[OF distinct cap, of ?p] unfolding take drop t_def .
  have src: "t src = e # rest" using distinct by (simp add: t_def)
  have room: "length (t dst) < n" using cap word distinct by (simp add: t_def)
  have move: "derives n (cursor_move src dst) t [] (t(src := rest, dst := e # t dst))"
    by (rule cursor_move_derives[OF distinct src room])
  have final: "t(src := rest, dst := e # t dst) = (s(src := rest, dst := e # rev xs @ s dst))"
    using distinct by (auto simp: t_def fun_eq_iff)
  show ?thesis using derives.seq[OF scan move] unfolding eq[symmetric] final by simp
qed

lemma ref_candidate_mismatch:
  assumes dist: "distinct [kr,kb,dr,db,flag]"
    and sk: "s kr = xs @ krem" and sb: "s kb = []"
    and sd: "s dr = xs @ ds @ e # rest"
    and chars: "\<forall>x\<in>set xs. \<exists>c. dec x = KeyChar c"
    and noend: "\<forall>x\<in>set ds. dec x \<noteq> RefEnd" and terminal: "dec e = RefEnd"
    and stop: "\<not> ref_match_heads dec (case krem of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)
      (case ds @ e # rest of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
    and failed: "krem \<noteq> [] \<or> map_option dec (case ds @ e # rest of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) \<noteq> Some KeyEnd"
    and capk: "length (s kr) \<le> n"
    and capd: "length (s dr) + length (s db) \<le> n"
  obtains t where "derives n (ref_candidate kr kb dr db flag mark dec) s [] t"
    "t kr = s kr" "t kb = []" "t dr = rest"
    "t db = e # rev (xs @ ds) @ s db" "t flag = s flag"
    "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
proof -
  have neq: "distinct [kr,kb,dr,db]" "kr \<noteq> kb" "kr \<noteq> dr" "kr \<noteq> db"
      "kr \<noteq> flag" "kb \<noteq> dr" "kb \<noteq> db" "kb \<noteq> flag" "dr \<noteq> db"
      "dr \<noteq> flag" "db \<noteq> flag" using dist by auto
  define s1 where "s1 = s(kr := krem, kb := rev xs @ s kb,
    dr := ds @ e # rest, db := rev xs @ s db)"
  have comp: "derives n (ref_compare kr kb dr db dec) s [] s1"
    unfolding s1_def
    apply (rule ref_compare_derives[OF neq(1), where xs=xs and krem=krem and drem="ds @ e # rest"])
    using sk sd chars capk sb capd stop by simp_all
  define s2 where "s2 = transfer_store kb kr id s1"
  have restorecap: "length (s1 kb) + length (s1 kr) \<le> n"
    using capk sk sb neq by (simp add: s1_def)
  have restore: "derives n (cursor_transfer kb kr) s1 [] s2"
    unfolding s2_def by (rule cursor_transfer_derives) (use neq restorecap in auto)
  have source: "s2 dr = ds @ e # rest"
    using neq by (simp add: s2_def transfer_store_def s1_def)
  have capacity: "length (s2 dr) + length (s2 db) \<le> n"
    using capd sd neq by (simp add: s2_def transfer_store_def s1_def)
  define t where "t = s2(dr := rest, db := e # rev ds @ s2 db)"
  have scan: "derives n (Repeat (Consume dr) (\<lambda>w. w dr \<noteq> None \<and> map_option dec (w dr) \<noteq> Some RefEnd)
        (cursor_move dr db) ;; cursor_move dr db) s2 [] t"
    unfolding t_def by (rule ref_scan_derives[OF neq(9) source noend terminal capacity])
  have seq: "derives n (cursor_transfer kb kr ;;
      Repeat (Consume dr) (\<lambda>w. w dr \<noteq> None \<and> map_option dec (w dr) \<noteq> Some RefEnd)
        (cursor_move dr db) ;; cursor_move dr db) s1 [] t"
    using derives.seq[OF restore scan] by simp
  have branch: "derives n (Predict (\<lambda>v. if v kr = None \<and> map_option dec (v dr) = Some KeyEnd then
      cursor_move dr db ;; cursor_transfer kb kr ;; Store flag mark
    else cursor_transfer kb kr ;;
      Repeat (Consume dr) (\<lambda>w. w dr \<noteq> None \<and> map_option dec (w dr) \<noteq> Some RefEnd)
        (cursor_move dr db) ;; cursor_move dr db)) s1 [] t"
    apply (rule derives.inspect)
    using seq failed neq by (simp add: s1_def peek_def split: list.splits)
  have run: "derives n (ref_candidate kr kb dr db flag mark dec) s [] t"
    unfolding ref_candidate_def using derives.seq[OF comp branch] by simp
  have results: "t kr = s kr" "t kb = []" "t dr = rest"
    "t db = e # rev (xs @ ds) @ s db" "t flag = s flag"
    using neq sk sb by (simp_all add: t_def s2_def transfer_store_def s1_def)
  have other: "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
    by (simp add: t_def s2_def transfer_store_def s1_def)
  show thesis by (rule that[OF run results other])
qed

fun ref_lcp :: "source \<Rightarrow> source \<Rightarrow> source" where
  "ref_lcp [] ys = []"
| "ref_lcp (x # xs) [] = []"
| "ref_lcp (x # xs) (y # ys) =
     (if x = y then x # ref_lcp xs ys else [])"

lemma ref_lcp_decomposition:
  "\<exists>u v. xs = ref_lcp xs ys @ u \<and> ys = ref_lcp xs ys @ v \<and>
    (u = [] \<or> v = [] \<or> hd u \<noteq> hd v)"
  by (induction xs ys rule: ref_lcp.induct) auto

lemma ref_mismatch_guards:
  assumes inverse: "\<And>v. dec (enc v) = v"
    and mismatch: "u = [] \<or> v = [] \<or> hd u \<noteq> hd v"
    and unequal: "u \<noteq> [] \<or> v \<noteq> []"
  shows "\<not> ref_match_heads dec
      (case map (enc \<circ> KeyChar) u of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)
      (case map (enc \<circ> KeyChar) v @ enc KeyEnd # tail of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
    and "map (enc \<circ> KeyChar) u \<noteq> [] \<or>
      map_option dec (case map (enc \<circ> KeyChar) v @ enc KeyEnd # tail of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) \<noteq> Some KeyEnd"
proof -
  show "\<not> ref_match_heads dec
      (case map (enc \<circ> KeyChar) u of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)
      (case map (enc \<circ> KeyChar) v @ enc KeyEnd # tail of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
    using mismatch inverse by (cases u; cases v) (auto simp: ref_match_heads_def)
  show "map (enc \<circ> KeyChar) u \<noteq> [] \<or>
      map_option dec (case map (enc \<circ> KeyChar) v @ enc KeyEnd # tail of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) \<noteq> Some KeyEnd"
    using unequal inverse by (cases u; cases v) auto
qed

lemma ref_payload_parts:
  obtains body where "ref_payload t = body @ [RefEnd]" "RefEnd \<notin> set body"
proof -
  obtain dest title where t: "t = Target dest title" by (cases t)
  let ?body = "map DestChar dest @ map TitleChar (case title of None \<Rightarrow> [] | Some xs \<Rightarrow> xs)"
  have "ref_payload t = ?body @ [RefEnd]" "RefEnd \<notin> set ?body"
    by (auto simp: t ref_payload_def split: option.splits)
  then show thesis by (rule that)
qed

lemma ref_candidate_unequal:
  assumes dist: "distinct [kr,kb,dr,db,flag]"
    and inverse: "\<And>v. dec (enc v) = v"
    and different: "key \<noteq> candidate"
    and sk: "s kr = map (enc \<circ> KeyChar) key" and sb: "s kb = []"
    and sd: "s dr = map enc (ref_entry (candidate, target)) @ rest"
    and capk: "length key \<le> n"
    and capd: "length (s dr) + length (s db) \<le> n"
  obtains t where "derives n (ref_candidate kr kb dr db flag mark dec) s [] t"
    "t kr = s kr" "t kb = []" "t dr = rest"
    "t db = rev (map enc (ref_entry (candidate,target))) @ s db" "t flag = s flag"
    "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
proof -
  obtain u v where ku: "key = ref_lcp key candidate @ u"
    and cv: "candidate = ref_lcp key candidate @ v"
    and mismatch: "u = [] \<or> v = [] \<or> hd u \<noteq> hd v"
    using ref_lcp_decomposition[of key candidate] by blast
  have unequal: "u \<noteq> [] \<or> v \<noteq> []" using different ku cv by auto
  obtain body where payload: "ref_payload target = body @ [RefEnd]"
    and body: "RefEnd \<notin> set body" by (rule ref_payload_parts)
  let ?xs = "map (enc \<circ> KeyChar) (ref_lcp key candidate)"
  let ?kr = "map (enc \<circ> KeyChar) u"
  let ?ds = "map (enc \<circ> KeyChar) v @ enc KeyEnd # map enc body"
  have mapkey: "map (enc \<circ> KeyChar) key = ?xs @ ?kr"
    using arg_cong[OF ku, of "map (enc \<circ> KeyChar)"] by simp
  have mapcandidate: "map (enc \<circ> KeyChar) candidate = ?xs @ map (enc \<circ> KeyChar) v"
    using arg_cong[OF cv, of "map (enc \<circ> KeyChar)"] by simp
  have sourcek: "s kr = ?xs @ ?kr" using sk mapkey by simp
  have sourced: "s dr = ?xs @ ?ds @ enc RefEnd # rest"
    using sd mapcandidate payload by simp
  have chars: "\<forall>x\<in>set ?xs. \<exists>c. dec x = KeyChar c" using inverse by auto
  have noend: "\<forall>x\<in>set ?ds. dec x \<noteq> RefEnd" using inverse body by auto
  have terminal: "dec (enc RefEnd) = RefEnd" by (rule inverse)
  have guards: "\<not> ref_match_heads dec
      (case ?kr of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)
      (case ?ds @ enc RefEnd # rest of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
    "?kr \<noteq> [] \<or> map_option dec (case ?ds @ enc RefEnd # rest of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) \<noteq> Some KeyEnd"
  proof -
    show "\<not> ref_match_heads dec (case ?kr of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)
      (case ?ds @ enc RefEnd # rest of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"
      using mismatch inverse by (cases u; cases v) (auto simp: ref_match_heads_def)
    show "?kr \<noteq> [] \<or> map_option dec (case ?ds @ enc RefEnd # rest of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x) \<noteq> Some KeyEnd"
      using unequal inverse by (cases u; cases v) auto
  qed
  have keycap: "length (s kr) \<le> n" using capk sk by simp
  obtain t where run: "derives n (ref_candidate kr kb dr db flag mark dec) s [] t"
    and facts: "t kr = s kr" "t kb = []" "t dr = rest"
      "t db = enc RefEnd # rev (?xs @ ?ds) @ s db" "t flag = s flag"
      "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
    by (rule ref_candidate_mismatch[where xs="?xs" and krem="?kr" and ds="?ds" and e="enc RefEnd" and mark=mark,
          OF dist sourcek sb sourced chars noend terminal guards keycap capd]) blast
  have db: "t db = rev (map enc (ref_entry (candidate,target))) @ s db"
    using facts(4) mapcandidate payload by simp
  show thesis by (rule that[OF run facts(1-3) db facts(5,6)])
qed

lemma ref_tape_nil [simp]: "ref_tape [] = []"
  by (simp add: ref_tape_def)

lemma ref_search_all:
  assumes dist: "distinct [kr,kb,dr,db,flag]"
    and inverse: "\<And>v. dec (enc v) = v"
    and sk: "s kr = map (enc \<circ> KeyChar) key" and sb: "s kb = []"
    and sd: "s dr = map enc (ref_tape rs)" and sf: "s flag = []"
    and capk: "length key \<le> n"
    and capd: "length (s dr) + length (s db) \<le> n"
    and positive: "0 < n"
  shows "\<exists>t. derives n (ref_search kr kb dr db flag mark dec) s [] t \<and>
    t kr = s kr \<and> t kb = [] \<and>
    t dr = (case ref_seek key rs of None \<Rightarrow> [] | Some suffix \<Rightarrow> map enc suffix) \<and>
    rev (t db) @ t dr = rev (s db) @ s dr \<and>
    t flag = (if ref_seek key rs = None then [] else [mark]) \<and>
    (\<forall>i. i \<notin> {kr,kb,dr,db,flag} \<longrightarrow> t i = s i)"
  using sk sb sd sf capd
proof (induction rs arbitrary: s)
  case Nil
  have run: "derives n (ref_search kr kb dr db flag mark dec) s [] s"
    by (rule ref_search_empty) (use Nil.prems in simp)
  show ?case using run Nil.prems by auto
next
  case (Cons entry rs)
  obtain candidate target where entry: "entry = (candidate,target)" by (cases entry)
  show ?case
  proof (cases "key = candidate")
    case True
    have source: "s dr = map (enc \<circ> KeyChar) key @ enc KeyEnd #
        map enc (ref_payload target @ ref_tape rs)"
      using Cons.prems(3) True by (simp add: entry)
    obtain t where run: "derives n (ref_search kr kb dr db flag mark dec) s [] t"
      and facts: "t kr = s kr" "t kb = []"
        "t dr = map enc (ref_payload target @ ref_tape rs)"
        "t db = enc KeyEnd # rev (map (enc \<circ> KeyChar) key) @ s db"
        "t flag = [mark]" "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
      by (rule ref_search_first[where enc=enc and mark=mark, OF dist inverse Cons.prems(1,2) source Cons.prems(4) capk Cons.prems(5) positive]) blast
    have invariant: "rev (t db) @ t dr = rev (s db) @ s dr"
      using facts(3,4) source by simp
    show ?thesis using run facts invariant True by (auto simp: entry)
  next
    case False
    have source: "s dr = map enc (ref_entry (candidate,target)) @ map enc (ref_tape rs)"
      using Cons.prems(3) by (simp add: entry)
    obtain t where cand: "derives n (ref_candidate kr kb dr db flag mark dec) s [] t"
      and facts: "t kr = s kr" "t kb = []" "t dr = map enc (ref_tape rs)"
        "t db = rev (map enc (ref_entry (candidate,target))) @ s db"
        "t flag = s flag" "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
      by (rule ref_candidate_unequal[where enc=enc and mark=mark, OF dist inverse False Cons.prems(1,2) source capk Cons.prems(5)]) blast
    have tcap: "length (t dr) + length (t db) \<le> n"
      using facts(3,4) source Cons.prems(5) by simp
    have tk: "t kr = map (enc \<circ> KeyChar) key" using facts(1) Cons.prems(1) by simp
    have tf: "t flag = []" using facts(5) Cons.prems(4) by simp
    have ih: "\<exists>w. derives n (ref_search kr kb dr db flag mark dec) t [] w \<and>
      w kr = t kr \<and> w kb = [] \<and>
      w dr = (case ref_seek key rs of None \<Rightarrow> [] | Some suffix \<Rightarrow> map enc suffix) \<and>
      rev (w db) @ w dr = rev (t db) @ t dr \<and>
      w flag = (if ref_seek key rs = None then [] else [mark]) \<and>
      (\<forall>i. i \<notin> {kr,kb,dr,db,flag} \<longrightarrow> w i = t i)"
      by (rule Cons.IH[OF tk facts(2,3) tf tcap])
    obtain w where tail: "derives n (ref_search kr kb dr db flag mark dec) t [] w"
      and wfacts: "w kr = t kr" "w kb = []"
       "w dr = (case ref_seek key rs of None \<Rightarrow> [] | Some suffix \<Rightarrow> map enc suffix)"
       "rev (w db) @ w dr = rev (t db) @ t dr"
       "w flag = (if ref_seek key rs = None then [] else [mark])"
       "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> w i = t i"
      using ih by blast
    have guard: "(\<lambda>v. v flag = None \<and> v dr \<noteq> None) (peek s)"
      using Cons.prems(4) source by (cases candidate) (auto simp: peek_def)
    have dec: "(\<lambda>v. v flag = None \<and> v dr \<noteq> None) (peek t) \<Longrightarrow> decreases (Consume dr) s t"
      using facts(3) source by simp
    have run: "derives n (ref_search kr kb dr db flag mark dec) s [] w"
      unfolding ref_search_def
      by (rule derives_more0[OF guard cand tail[unfolded ref_search_def]]) (use dec in simp)
    have invariant: "rev (w db) @ w dr = rev (s db) @ s dr"
      using wfacts(4) facts(3,4) source by simp
    show ?thesis using run facts wfacts invariant False by (auto simp: entry)
  qed
qed

corollary ref_search_bounded:
  assumes n_def: "n = max 1 (max (length key) (length (ref_tape rs)))"
    and dist: "distinct [kr,kb,dr,db,flag]"
    and inverse: "\<And>v. dec (enc v) = v"
    and sk: "s kr = map (enc \<circ> KeyChar) key" and sb: "s kb = []"
    and sd: "s dr = map enc (ref_tape rs)" and db: "s db = []" and sf: "s flag = []"
    and fit: "fits n s"
  obtains t where "derives n (ref_search kr kb dr db flag mark dec) s [] t"
    "t kr = s kr" "t kb = []"
    "t dr = (case ref_seek key rs of None \<Rightarrow> [] | Some suffix \<Rightarrow> map enc suffix)"
    "rev (t db) @ t dr = map enc (ref_tape rs)"
    "t flag = (if ref_seek key rs = None then [] else [mark])"
    "fits n t"
    "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
proof -
  have capk: "length key \<le> n" and capd: "length (s dr) + length (s db) \<le> n" and positive: "0 < n"
    using sd db by (simp_all add: n_def)
  obtain t where run: "derives n (ref_search kr kb dr db flag mark dec) s [] t"
    and facts: "t kr = s kr" "t kb = []"
      "t dr = (case ref_seek key rs of None \<Rightarrow> [] | Some suffix \<Rightarrow> map enc suffix)"
      "rev (t db) @ t dr = rev (s db) @ s dr"
      "t flag = (if ref_seek key rs = None then [] else [mark])"
      "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
    using ref_search_all[where enc=enc and mark=mark, OF dist inverse sk sb sd sf capk capd positive] by blast
  have invariant: "rev (t db) @ t dr = map enc (ref_tape rs)"
    using facts(4) sd db by simp
  have tf: "fits n t" by (rule derives_preserves_fits[OF run fit])
  show thesis by (rule that[OF run facts(1-3) invariant facts(5) tf facts(6)])
qed

corollary ref_search_bounded_first:
  assumes rs_def: "rs = before @ (key,target) # after"
    and n_def: "n = max 1 (max (length key) (length (ref_tape rs)))"
    and noearly: "\<forall>p\<in>set before. fst p \<noteq> key"
    and dist: "distinct [kr,kb,dr,db,flag]" and inverse: "\<And>v. dec (enc v) = v"
    and sk: "s kr = map (enc \<circ> KeyChar) key" and sb: "s kb = []"
    and sd: "s dr = map enc (ref_tape rs)" and db: "s db = []" and sf: "s flag = []" and fit: "fits n s"
  obtains t where "derives n (ref_search kr kb dr db flag mark dec) s [] t"
    "t kr = s kr" "t kb = []"
    "t dr = map enc (ref_payload target @ ref_tape after)"
    "rev (t db) @ t dr = map enc (ref_tape rs)"
    "t flag = [mark]" "fits n t"
    "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
proof -
  have seek: "ref_seek key rs = Some (ref_payload target @ ref_tape after)"
    unfolding rs_def by (rule ref_seek_first[OF noearly])
  obtain t where run: "derives n (ref_search kr kb dr db flag mark dec) s [] t"
    and facts: "t kr = s kr" "t kb = []"
      "t dr = (case ref_seek key rs of None \<Rightarrow> [] | Some suffix \<Rightarrow> map enc suffix)"
      "rev (t db) @ t dr = map enc (ref_tape rs)"
      "t flag = (if ref_seek key rs = None then [] else [mark])"
      "fits n t" "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
    by (rule ref_search_bounded[where enc=enc and mark=mark, OF n_def dist inverse sk sb sd db sf fit]) blast
  show thesis by (rule that[OF run facts(1,2) _ facts(4) _ facts(6,7)]) (use facts seek in simp_all)
qed

lemma ref_restore_definitions:
  assumes distinct: "db \<noteq> dr"
    and invariant: "rev (s db) @ s dr = contents"
    and bound: "length contents \<le> n"
  obtains t where "derives n (cursor_transfer db dr) s [] t"
    "t db = []" "t dr = contents"
    "\<And>i. i \<noteq> db \<Longrightarrow> i \<noteq> dr \<Longrightarrow> t i = s i"
proof -
  have cap: "length (s db) + length (s dr) \<le> n"
    using arg_cong[OF invariant, of length] bound by simp
  let ?t = "transfer_store db dr id s"
  have run: "derives n (cursor_transfer db dr) s [] ?t"
    by (rule cursor_transfer_derives[OF distinct cap])
  have cleared: "?t db = []" using distinct by (rule transfer_store_src)
  have remaining: "?t dr = contents"
    using distinct invariant by (simp add: transfer_store_dst)
  have other: "\<And>i. i \<noteq> db \<Longrightarrow> i \<noteq> dr \<Longrightarrow> ?t i = s i"
    by (rule transfer_store_other)
  show thesis by (rule that[OF run cleared remaining other])
qed

corollary ref_search_bounded_miss:
  assumes n_def: "n = max 1 (max (length key) (length (ref_tape rs)))"
    and absent: "\<forall>p\<in>set rs. fst p \<noteq> key"
    and dist: "distinct [kr,kb,dr,db,flag]" and inverse: "\<And>v. dec (enc v) = v"
    and sk: "s kr = map (enc \<circ> KeyChar) key" and sb: "s kb = []"
    and sd: "s dr = map enc (ref_tape rs)" and db: "s db = []" and sf: "s flag = []" and fit: "fits n s"
  obtains t where "derives n (ref_search kr kb dr db flag mark dec) s [] t"
    "t kr = s kr" "t kb = []" "t dr = []"
    "rev (t db) = map enc (ref_tape rs)" "t flag = []" "fits n t"
    "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
proof -
  have seek: "ref_seek key rs = None" using absent ref_seek_none by blast
  obtain t where run: "derives n (ref_search kr kb dr db flag mark dec) s [] t"
    and facts: "t kr = s kr" "t kb = []"
      "t dr = (case ref_seek key rs of None \<Rightarrow> [] | Some suffix \<Rightarrow> map enc suffix)"
      "rev (t db) @ t dr = map enc (ref_tape rs)"
      "t flag = (if ref_seek key rs = None then [] else [mark])"
      "fits n t" "\<And>i. i \<notin> {kr,kb,dr,db,flag} \<Longrightarrow> t i = s i"
    by (rule ref_search_bounded[where enc=enc and mark=mark, OF n_def dist inverse sk sb sd db sf fit]) blast
  show thesis by (rule that[OF run facts(1,2) _ _ _ facts(6,7)]) (use facts seek in simp_all)
qed

end
