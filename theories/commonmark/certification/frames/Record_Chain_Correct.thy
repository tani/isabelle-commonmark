theory Record_Chain_Correct
  imports CommonMark_Grammar.Record_Chain Container_Closing_Correct Opening_Chain_Push_Correct
begin

definition add_open :: "bc_open \<Rightarrow> bc_frame list \<Rightarrow> bc_frame list" where
  "add_open x fs = (case x of BOQuote \<Rightarrow> BFQuote [] # fs
      | BOItem key st need \<Rightarrow> BFItem need [] False #
         (case fs of BFList key' st' its g # fs' \<Rightarrow> if key' = key then fs else BFList key st [] False # fs
          | _ \<Rightarrow> BFList key st [] False # fs))"

lemma push_add: "bc_push (x#xs) fs = bc_push xs (add_open x fs)"
  by (simp only: bc_push.simps add_open_def)

lemma add_open_length: "length (add_open x fs) \<le> length fs + 2"
  by (cases x; cases fs; simp add: add_open_def split: bc_frame.splits if_splits)

lemma first_join: "fr_joins (fst (fr_key k)) (snd (fr_key k)) (fr_sum (BFList k' s items g)) = (k'=k)"
  by (cases k; cases k'; simp add: fr_joins_def)

lemma add_open_beams:
  assumes "bc_open_ok x"
  shows "frame_beams (add_open x fs) = rev (start_beams (open_view x)
         (case fs of [] \<Rightarrow> None | f#_ \<Rightarrow> Some (fr_sum f))) @ frame_beams fs"
proof (cases x)
  case BOQuote then show ?thesis by (simp add: add_open_def)
next
  case (BOItem key st need)
  obtain k c hi lo where view: "open_view x = ItemOpen k c hi lo (scalar_of need)"
    "k = fst (fr_key key)" "c = snd (fr_key key)" "(if k then Some (hi,lo) else None) = map_option enc_num st"
    using BOItem assms by (cases key; cases st; auto simp: numbered_def enc_num_def)
  show ?thesis
  proof (cases fs)
    case Nil then show ?thesis by (subst view(1), simp add: add_open_def BOItem view(4))
  next
    case (Cons f ys)
    show ?thesis
      apply (subst view(1), simp only: Cons start_beams.simps view(4) list.case option.case)
      apply (simp only: view(2,3) BOItem add_open_def bc_open.case)
      apply (cases f; simp only: first_join bc_frame.case)
      by (simp_all add: fr_joins_def split: if_splits)
  qed
qed

context record_codec
begin

definition waiting :: "'i \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> ('i,'a) store \<Rightarrow> bc_frame list \<Rightarrow> bc_open list \<Rightarrow> ('i,'a) store" where
  "waiting i j p s fs xs = framed i j (s(p := map oenc (map open_view xs))) fs"

lemma record_step:
  assumes dis: "distinct [i,j,p]" and ok: "bc_open_ok x" and room: "length fs + 2 \<le> n"
    and cap: "length (frame_beams fs) + 2 \<le> n"
  shows "derives n (record_one p i j) (waiting i j p s fs (x#xs)) [] (waiting i j p s (add_open x fs) xs)"
proof -
  let ?s = "waiting i j p s fs (x#xs)"
  have h: "?s p = map oenc (open_view x # map open_view xs)" "?s i = map enc (fr_sums fs)"
    "?s j = map raw (frame_beams fs)" using dis by (auto simp: waiting_def framed_def)
  have e: "map_option dec (peek ?s i) = (case fs of [] \<Rightarrow> None | f#_ \<Rightarrow> Some (fr_sum f))"
    by (simp only: peek_def h(2); cases fs; simp add: fr_sums_def)
  have len: "length (fr_sums fs) + 2 \<le> n" "length (?s j) + 2 \<le> n" using room cap h by (simp_all add: fr_sums_def)
  note a = record_one_derives[where s="?s" and p=p and i=i and j=j, OF dis h(1,2) len]
  have view: "fr_sums (add_open x fs) = fr_push1 (open_view x) (fr_sums fs)"
    by (simp only: add_open_def push1_sum[OF ok])
  have eq: "?s(j := rev (map raw (start_beams (open_view x) (map_option dec (peek ?s i)))) @ ?s j,
          p := map oenc (map open_view xs), i := map enc (fr_push1 (open_view x) (fr_sums fs))) =
      waiting i j p s (add_open x fs) xs"
    apply (simp only: e h(3))
    apply (simp only: waiting_def framed_def view add_open_beams[OF ok] map_append rev_map)
    using dis by (auto simp: fun_eq_iff)
  show ?thesis using a by (simp only: eq)
qed

theorem record_chain_derives:
  assumes dis: "distinct [i,j,p]" and ok: "list_all bc_open_ok xs"
    and room: "length fs + 2 * length xs \<le> n" and cap: "length (frame_beams fs) + 2 * length xs \<le> n"
  shows "derives n (record_chain p i j) (waiting i j p s fs xs) [] (framed i j (s(p := [])) (bc_push xs fs))"
  using ok room cap
proof (induction xs arbitrary: fs)
  case Nil
  show ?case unfolding record_chain_def waiting_def list.map bc_push.simps
    by (rule derives.stop) (use dis in \<open>auto simp: peek_def framed_def\<close>)
next
  case (Cons x xs)
  have ok: "bc_open_ok x" "list_all bc_open_ok xs" using Cons.prems(1) by simp_all
  have step: "derives n (record_one p i j) (waiting i j p s fs (x#xs)) [] (waiting i j p s (add_open x fs) xs)"
    by (rule record_step[OF dis ok(1)]) (use Cons.prems in simp_all)
  have lim: "length (frame_beams (add_open x fs)) \<le> 2 + length (frame_beams fs)"
    by (simp only: add_open_beams[OF ok(1)] length_append length_rev add_le_cancel_right start_beams_length)
  have depth: "length (add_open x fs) + 2 * length xs \<le> n" using add_open_length[of x fs] Cons.prems(2) by simp
  have space: "length (frame_beams (add_open x fs)) + 2 * length xs \<le> n" using lim Cons.prems(3) by simp
  note tail = Cons.IH[OF ok(2) depth space]
  show ?case unfolding record_chain_def push_add by (rule derives_more0[OF _ step tail[unfolded record_chain_def]])
    (use dis in \<open>auto simp: peek_def waiting_def framed_def\<close>)
qed

end

end
