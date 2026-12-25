theory Track_Relocation
  imports Offset_Probes
begin

section \<open>Relocating a scanner to a private bank of tracks\<close>

text \<open>Relocation is a static operation on program syntax. A symbol is
  encoded on a push and decoded at a test. No operation scans or copies
  the bank when passing control to a subprogram. The store embedding is
  used only in the proof.\<close>

definition subheads :: "('i \<Rightarrow> 'j) \<Rightarrow> ('b \<Rightarrow> 'a) \<Rightarrow> ('j,'b) tops \<Rightarrow> ('i,'a) tops" where
  "subheads f dec v = (\<lambda>i. map_option dec (v (f i)))"

primrec relocate :: "('i \<Rightarrow> 'j) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> ('b \<Rightarrow> 'a) \<Rightarrow> ('i,'a,scalar) phrase \<Rightarrow> ('j,'b,scalar) phrase" where
  "relocate f enc dec Silent = Silent"
| "relocate f enc dec (Store i a) = Store (f i) (enc a)"
| "relocate f enc dec (Discard i) = Discard (f i)"
| "relocate f enc dec (Yield c) = Yield c"
| "relocate f enc dec (p ;; q) = (relocate f enc dec p ;; relocate f enc dec q)"
| "relocate f enc dec (Predict k) = Predict (\<lambda>v. relocate f enc dec (k (subheads f dec v)))"
| "relocate f enc dec (Repeat R g p) = Repeat (map_loop_rank f R) (\<lambda>v. g (subheads f dec v)) (relocate f enc dec p)"

definition bank :: "('i \<Rightarrow> 'j) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> (('i,'a) store \<Rightarrow> ('j,'b) store) \<Rightarrow> bool" where
  "bank f enc lift \<longleftrightarrow> (\<forall>s i. lift s (f i) = map enc (s i)) \<and>
    (\<forall>s i xs. lift (s(i := xs)) = (lift s)(f i := map enc xs))"

lemma bank_heads:
  assumes bank: "bank f enc lift" and inv: "\<And>x. dec (enc x) = x"
  shows "subheads f dec (peek (lift s)) = peek s"
proof (rule ext)
  fix i
  have src: "lift s (f i) = map enc (s i)" using bank by (simp add: bank_def)
  show "subheads f dec (peek (lift s)) i = peek s i"
    unfolding subheads_def peek_def src by (cases "s i") (simp_all add: inv)
qed

lemma relocate_derives:
  assumes bank: "bank f enc lift" and inv: "\<And>x. dec (enc x) = x" and run: "derives n p s out t"
  shows "derives n (relocate f enc dec p) (lift s) out (lift t)"
proof -
  have lane: "lift s (f i) = map enc (s i)" and update: "lift (s(i := xs)) = (lift s)(f i := map enc xs)"
    for s i xs using bank unfolding bank_def by auto
  note heads = bank_heads[OF bank inv]
  show ?thesis using run
  proof induction
    case (skip s) then show ?case by (simp add: derives.skip)
  next
    case (put s i a)
    have cap: "length (lift s (f i)) < n" using put.hyps by (simp add: lane)
    show ?case using scalar_put[where s="lift s" and i="f i" and a="enc a", OF cap]
      by (simp only: relocate.simps update lane list.map)
  next
    case (toss s i a xs)
    have pop: "lift s (f i) = enc a # map enc xs" by (simp add: lane toss.hyps)
    show ?case by (simp only: relocate.simps update, rule scalar_toss[where a="enc a"], rule pop)
  next
    case (send c s) then show ?case by (simp add: derives.send)
  next
    case (seq p s ys t q zs w)
    show ?case by (simp only: relocate.simps, rule derives.seq[OF seq.IH])
  next
    case (inspect k s ys t)
    show ?case by (simp only: relocate.simps, rule derives.inspect) (simp only: heads inspect.IH)
  next
    case (stop g s R a)
    show ?case by (simp only: relocate.simps, rule derives.stop) (simp only: heads stop.hyps simp_thms)
  next
    case (more g s a ys t R zs w)
    show ?case by (simp only: relocate.simps, rule derives.more)
      (simp only: heads more.hyps(1), rule more.IH(1), rule more.IH(2)[unfolded relocate.simps],
       use more.hyps(4) in \<open>cases R; auto simp: heads lane\<close>)
  qed
qed

definition mount :: "('a \<Rightarrow> 'b) \<Rightarrow> ('j,'b) store \<Rightarrow> ('i,'a) store \<Rightarrow> ('i + 'j,'b) store" where
  "mount enc r s = case_sum (\<lambda>i. map enc (s i)) r"

lemma mount_bank: "bank Inl enc (mount enc r)"
  unfolding bank_def mount_def by (auto simp: fun_eq_iff split: sum.splits)

lemma mount_derives:
  "(\<And>x. dec (enc x) = x) \<Longrightarrow> derives n p s out t \<Longrightarrow>
    derives n (relocate Inl enc dec p) (mount enc r s) out (mount enc r t)"
  by (rule relocate_derives[OF mount_bank], assumption+)

text \<open>A bank may share its input track with its caller, rather than
  occupying a contiguous summand of the track space. A decoder of lane
  names specifies exactly the tracks that the scanner owns.\<close>

definition place :: "('j \<Rightarrow> 'i option) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> ('j,'b) store \<Rightarrow> ('i,'a) store \<Rightarrow> ('j,'b) store" where
  "place pick enc r s = (\<lambda>j. case pick j of None \<Rightarrow> r j | Some i \<Rightarrow> map enc (s i))"

lemma place_bank:
  assumes pick: "\<And>j i. pick j = Some i \<longleftrightarrow> j = f i"
  shows "bank f enc (place pick enc r)"
proof -
  have inv: "pick (f i) = Some i" for i by (simp add: pick)
  have miss: "pick j = None \<Longrightarrow> j \<noteq> f i" for j i using inv[of i] by auto
  show ?thesis unfolding bank_def place_def
    by (auto simp: inv fun_eq_iff split: option.splits dest: miss) (use pick in auto)
qed

lemma place_current:
  assumes "\<And>j i. pick j = Some i \<longleftrightarrow> j = f i" "\<And>i. r (f i) = map enc (s i)"
  shows "place pick enc r s = r"
  by (auto simp: place_def fun_eq_iff assms split: option.splits)

lemma relocate_at:
  assumes pick: "\<And>j i. pick j = Some i \<longleftrightarrow> j = f i" and inv: "\<And>x. dec (enc x) = x"
    and start: "\<And>i. r (f i) = map enc (s i)" and run: "derives n p s out t"
  shows "derives n (relocate f enc dec p) r out (place pick enc r t)"
  using relocate_derives[OF place_bank[OF pick, where r=r and enc=enc] inv run]
  by (simp only: place_current[where r=r and s=s and enc=enc and f=f, OF pick start])

end
