theory Closing_Brackets
  imports Invariant Find
begin

section \<open>Resolving or restoring a matched bracket interval\<close>

locale close_room = inline_room +
  fixes after src :: source and img act :: bool and acc par :: "piece list" and st :: "cvi_bracket list"
    and ws :: "clock_cell list" and zs :: "b_cell list" and w :: "piece_cell list"
  assumes clock: "clock_on base st (cvi_rbr#after) ws"
    and parent: "grouped rs par st zs" and cells: "pieces_on rs (rev acc) w"
    and depth: "length st + length after \<le> length base"
    and credit: "length zs + length w + 3100 * (length after + 1) \<le> 3100 * length base"
begin

abbreviation raw where "raw \<equiv> take (length src - length after - 1) src"
abbreviation verdict where "verdict \<equiv> cvi_close rs after (Bracket img act src par) acc st"
abbreviation parents where "parents \<equiv> if img then zs else map b_off zs"
abbreviation opened where "opened \<equiv> BO img act # zs"
abbreviation content where "content \<equiv> resolve_runs (rev acc)"

lemma after_clock: "clock_on base st after ws"
  by (rule clock_advance[OF clock], intro exI[of _ "[cvi_rbr]"]) simp

lemma restore_bracket:
  assumes fail: "\<not>(img \<or> act) \<or> read_tail rs raw after = None"
  shows "arrives (use_b (b_fail img)) (i_at after (Some cvi_rbr) archive ws opened w) verdict"
proof -
  have eq: "verdict = (Some cvi_rbr, after, (cvi_text [cvi_rbr] # acc) @ rev (cvi_opener img) @ par, st)"
    using fail by (auto simp: cvi_close_def Let_def)
  have cap: "length zs + length w + 3 \<le> n" using credit i_positive(3) by (simp add: distrib_left; linarith)
  have op: "length (b_opener img) \<le> 2" by (cases img; simp)
  show ?thesis unfolding eq by (rule arrival[OF use_b_derives[OF b_fail_derives[OF cap]]], unfold held_def,
    intro conjI after_clock grouped_fail[OF parent cells] depth)
    (use credit op in \<open>simp only: length_append length_map length_rev list.size distrib_left; linarith\<close>)
qed

lemma prepare_hit:
  obtains u where "paints rs u content" "length u \<le> length w"
    "derives n (use_b (b_commit img) ;; use_e e_resolve)
       (i_full r q archive ws opened w d t k) [] (i_full r q archive ws parents (finished u) d t k)"
proof -
  have z: "length zs \<le> n" and b: "length w \<le> n" using credit i_positive(3) by simp_all
  obtain u where p: "paints rs u content" and l: "length u \<le> length w"
    and run: "derives n e_resolve (e_idle w []) [] (e_idle (finished u) [])"
    by (rule resolve_in_place[OF cells b])
  show thesis by (rule that[OF p l derives_seq0[OF use_b_derives[OF b_commit_derives[OF z]] use_e_derives[OF run]]])
qed

lemma shorter:
  "read_tail rs raw after = Some (a,r) \<Longrightarrow> length r \<le> length after"
  by (drule read_tail_suffix) auto

lemma hit_post:
  assumes active: "img \<or> act" and hit: "read_tail rs raw after = Some (a,r)"
    and p: "paints rs v [if img then Image a content else Link a content]"
    and size: "length v + 3100 * length r \<le> length w + 3100 * (length after + 1)"
  shows "i_post verdict (i_live r (Some cvi_rbr) archive ws (b_word (finished v) @ parents))"
proof -
  have eq: "verdict = (Some cvi_rbr,r,Node (if img then Image a content else Link a content)#par,
      if img then st else map cvi_deact st)"
    using active hit by (cases img; simp add: cvi_close_def Let_def)
  have c: "clock_on base st r ws" by (rule clock_advance[OF after_clock read_tail_suffix[OF hit]])
  have c': "clock_on base (if img then st else map cvi_deact st) r ws" by (cases img; simp add: c clock_deactivate)
  have l: "length (if img then st else map cvi_deact st) + length r \<le> length base"
    using shorter[OF hit] depth by (cases img; simp; linarith)
  have z: "length parents = length zs" by (cases img; simp)
  show ?thesis unfolding eq i_post.simps held_def
    by (intro exI[of _ ws] exI[of _ "b_word (finished v) @ parents"] conjI HOL.refl c' grouped_link[OF parent p] l)
       (use credit size in \<open>simp only: length_append length_map length_rev z; linarith\<close>)
qed

lemma direct_hit:
  assumes active: "img \<or> act" and hit: "read_tail rs raw after = Some (Target d t,r)"
    and cost: "length d + length (title_text t) \<le> 4 * (length after - length r)"
  shows "arrives (i_hit img False) (i_full r (Some cvi_rbr) archive ws opened w (rev d) (rev (title_text t)) []) verdict"
proof -
  let ?s = "i_full r (Some cvi_rbr) archive ws opened w (rev d) (rev (title_text t)) []"
  obtain u where paint: "paints rs u content" and len: "length u \<le> length w"
    and run: "derives n (use_b (b_commit img) ;; use_e e_resolve) ?s []
      (i_full r (Some cvi_rbr) archive ws parents (finished u) (rev d) (rev (title_text t)) [])"
    by (rule prepare_hit)
  have z: "length parents = length zs" by (cases img; simp)
  have room: "length parents + length d + length (title_text t) + length u + 10 \<le> n"
    using z credit cost len shorter[OF hit] i_positive(3) by (simp only: distrib_left; linarith)
  obtain v where p: "paints rs v [if img then Image (Target d t) content else Link (Target d t) content]"
    and size: "length v \<le> length d + length (title_text t) + length u + 10"
    and join: "derives n (i_wrap_join img False)
      (i_full r (Some cvi_rbr) archive ws parents (finished u) (rev d) (rev (title_text t)) []) []
      (i_live r (Some cvi_rbr) archive ws (b_word (finished v) @ parents))"
    by (rule i_wrap_direct[OF paint room])
  have bound: "length v + 3100 * length r \<le> length w + 3100 * (length after + 1)"
    using len cost shorter[OF hit] size by (simp only: distrib_left; linarith)
  show ?thesis unfolding i_hit_def arrives_def
    using run join hit_post[OF active hit p bound] by (blast intro: derives_seq0 elim: derives.cases)
qed

lemma cite_hit:
  assumes active: "img \<or> act" and hit: "read_tail rs raw after = Some (Target d t,r)"
    and seek: "ref_seek key rs = Some (ref_payload (Target d t) @ suffix)" and cost: "length key \<le> 2997"
  shows "arrives (i_hit img True) (i_full r (Some cvi_rbr) archive ws opened w [] [] key) verdict"
proof -
  let ?s = "i_full r (Some cvi_rbr) archive ws opened w [] [] key"
  obtain u where paint: "paints rs u content" and len: "length u \<le> length w"
    and run: "derives n (use_b (b_commit img) ;; use_e e_resolve) ?s []
      (i_full r (Some cvi_rbr) archive ws parents (finished u) [] [] key)"
    by (rule prepare_hit)
  have z: "length parents = length zs" by (cases img; simp)
  have room: "length parents + length key + length u + 10 \<le> n"
    using z credit cost len i_positive(3) by (simp only: distrib_left; linarith)
  obtain v where p: "paints rs v [if img then Image (Target d t) content else Link (Target d t) content]"
    and size: "length v \<le> length key + length u + 10"
    and join: "derives n (i_wrap_join img True)
      (i_full r (Some cvi_rbr) archive ws parents (finished u) [] [] key) []
      (i_live r (Some cvi_rbr) archive ws (b_word (finished v) @ parents))"
    by (rule i_wrap_cite[OF seek paint room])
  have bound: "length v + 3100 * length r \<le> length w + 3100 * (length after + 1)"
    using len cost shorter[OF hit] size by (simp only: distrib_left; linarith)
  show ?thesis unfolding i_hit_def arrives_def
    using run join hit_post[OF active hit p bound] by (blast intro: derives_seq0 elim: derives.cases)
qed

lemma after_match:
  "arrives (if img \<or> act then i_find (use_b (b_fail img)) (i_hit img)
            else clear_stack (IC CkOut) ;; use_b (b_fail img))
    (i_out after (Some cvi_rbr) archive ws opened w (ck_result (raw_choice raw))) verdict"
proof (cases "img \<or> act")
  case False
  have no: "\<not>(img \<or> act) \<or> read_tail rs raw after = None" using False by simp
  show ?thesis by (simp only: False if_False, rule before_arrival[OF i_clear_candidate restore_bracket[OF no]])
next
  case True
  have n: "32 * length after \<le> n" using depth space by (simp add: distrib_left; linarith)
  show ?thesis unfolding arrives_def by (simp only: True if_True,
     rule i_find_post[OF n i_positive(2) defs])
    (fold arrives_def; intro restore_bracket direct_hit[OF True] cite_hit[OF True]; simp)+
qed

end

context inline_room
begin

lemma matched_close:
  assumes inv: "held (cvi_rbr # after) acc (b#st) ws zs"
  shows "arrives i_right (i_live (cvi_rbr # after) q archive ws zs) (cvi_close rs after b acc st)"
proof -
  let ?xs = "cvi_rbr#after"
  obtain img act src par where b: "b = Bracket img act src par" by (cases b)
  have c: "clock_on base (Bracket img act src par # st) ?xs ws"
    and g: "grouped rs acc (Bracket img act src par # st) zs"
    and a: "length (b#st) + length ?xs \<le> length base"
    and z: "length zs + 3100 * length ?xs \<le> 3100 * length base" using inv unfolding held_def b by blast+
  obtain rest w where zs: "zs = b_word w @ BO img act # rest" and p: "grouped rs par st rest"
    and cells: "pieces_on rs (rev acc) w" using g by (cases rule: grouped.cases) auto
  let ?op = "BO img act # rest"
  let ?mid = "i_at ?xs q archive ws ?op w"
  let ?key = "ck_result (raw_choice (take (length src - length after - 1) src))"
  obtain v where run: "derives n ck_close (clock ?xs ws) [] (ck_at ?xs [] v 0 ?key)"
    and c': "clock_on base st ?xs v" by (rule clock_close[OF c held_sizes(2)[OF inv]])
  have depth: "length st + length after \<le> length base" using a by simp
  have credit: "length rest + length w + 3100 * (length after + 1) \<le> 3100 * length base"
    using z by (simp add: zs distrib_left; linarith)
  interpret cl: close_room base rs n after src img act acc par st v rest w
    by unfold_locales (rule c', rule p, rule cells, rule depth, rule credit)
  have len: "length w \<le> n" using held_sizes(3)[OF inv] by (simp add: zs)
  have split: "derives n (use_b b_split) (i_live ?xs q archive ws zs) [] ?mid"
    unfolding zs by (rule use_b_derives[OF b_split_derives[OF _ len]]) auto
  have eat: "derives n (i_eat 1 (scalar_of 93)) (i_out ?xs q archive v ?op w ?key) []
      (i_out after (Some cvi_rbr) archive v ?op w ?key)"
    using i_eat_derives[OF i_positive(1), where pre="[cvi_rbr]" and m=1 and c=cvi_rbr and xs=after and q=q
       and ar=archive and ws=v and zs="?op" and w=w and out="?key"] by (simp only: cvi_rbr_def list.size One_nat_def append_Cons append_Nil)
  have close: "arrives (i_close img act) ?mid (cvi_close rs after b acc st)"
    unfolding b i_close_def by (rule before_arrival[OF i_clock_derives[OF run] before_arrival[OF eat cl.after_match]])
  show ?thesis unfolding i_right_def by (rule before_arrival[OF split], rule observe_arrival) (simp add: peek_def close)
qed

end

end
