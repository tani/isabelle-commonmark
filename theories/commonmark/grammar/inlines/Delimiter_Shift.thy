theory Delimiter_Shift
  imports RTG.RTG_Syntax Delimiter_Stack
begin

section \<open>Moving delimiter runs to their physical stack\<close>

rtg_fragment e_shelf :: e_phrase where
  "e_shelf" ::=
    inspect "v"
      (case_top "v EReg"
         on "Some (RunHead (Desc d r co cc))"
           (pop "EReg"
            (when_top "co"
               (push "EStack" "Bottom"
                \<open>route EPending EStack (\<lambda>_. [OpenUnit d r cc])\<close>)
             otherwise_top
               (\<open>route EPending EStack (\<lambda>_. [DoneCell (literal d)])\<close>)))
         on "_" (empty))
rtg_end

rtg_fragment e_miss :: e_phrase where
  "e_miss" ::= e_shelf
rtg_end

rtg_fragment e_shift :: e_phrase where
  "e_shift" ::=
    inspect "v"
      (case_top "v EInput"
         on "Some (DoneCell a)" (\<open>move1 EInput EStack\<close>)
         on "Some (RunHead h)"
           (\<open>move1 EInput EReg\<close>
            \<open>scan_while EInput EPending (\<lambda>c. c = RunUnit)\<close>
            inspect "w"
              (case_top "w EPending"
                 on "None" (pop "EReg")
                 on "Some _"
                   (case_top "w EReg"
                      on "Some (RunHead (Desc d r co cc))"
                        (when_top "cc" (empty) otherwise_top (e_shelf))
                      on "_" (empty))))
         on "_" (empty))
rtg_end
lemma e_shelf_derives:
  assumes cap: "length s + (m + 1) \<le> n"
  shows "derives n e_shelf (e_at xs s (replicate m RunUnit) [RunHead (Desc d r co cc)] []) []
    (e_idle xs (e_shelve d r m co cc @ s))"
proof -
  have pop: "derives n (Discard EReg) (e_at xs s (replicate m RunUnit) [RunHead (Desc d r co cc)] []) []
      (e_at xs s (replicate m RunUnit) [] [])"
    using scalar_toss[where s="e_at xs s (replicate m RunUnit) [RunHead (Desc d r co cc)] []" and i=EReg and a="RunHead (Desc d r co cc)" and xs="[]" and n=n] by simp
  show ?thesis
  proof (cases co)
    case False
    have route: "derives n (route EPending EStack (\<lambda>_. [DoneCell (literal d)]))
      (e_at xs s (replicate m RunUnit) [] []) []
      (e_idle xs (replicate m (DoneCell (literal d)) @ s))"
      using route_derives[where src=EPending and dst=EStack and
        s="e_at xs s (replicate m RunUnit) [] []" and f="\<lambda>_. [DoneCell (literal d)]" and n=n]
        cap by simp
    show ?thesis using derives_seq0[OF pop route] False
      by (simp add: e_shelf_def peek_def derives.inspect)
  next
    case True
    have put: "derives n (Store EStack Bottom) (e_at xs s (replicate m RunUnit) [] []) []
      (e_at xs (Bottom # s) (replicate m RunUnit) [] [])"
      using scalar_put[where s="e_at xs s (replicate m RunUnit) [] []" and i=EStack and a=Bottom and n=n] cap by simp
    have route: "derives n (route EPending EStack (\<lambda>_. [OpenUnit d r cc]))
      (e_at xs (Bottom # s) (replicate m RunUnit) [] []) []
      (e_idle xs (replicate m (OpenUnit d r cc) @ Bottom # s))"
      using route_derives[where src=EPending and dst=EStack and
        s="e_at xs (Bottom # s) (replicate m RunUnit) [] []" and
        f="\<lambda>_. [OpenUnit d r cc]" and n=n] cap by simp
    show ?thesis using derives_seq0[OF pop derives_seq0[OF put route]] True
      by (simp add: e_shelf_def peek_def derives.inspect)
  qed
qed

lemma e_miss_derives:
  assumes "m > 0" "length xs + length s + (m + 1) \<le> n"
  shows "derives n e_miss (e_pending xs s d r m co) []
    (e_idle xs (e_shelve d r m co True @ s))"
  unfolding e_miss_def by (rule e_shelf_derives) (use assms in simp)

lemma e_shift_done:
  assumes cap: "length (DoneCell a # xs) + length s \<le> n"
  shows "derives n e_shift (e_idle (DoneCell a # xs) s) [] (e_idle xs (DoneCell a # s))"
proof -
  have move: "derives n (move1 EInput EStack) (e_idle (DoneCell a # xs) s) []
      (e_idle xs (DoneCell a # s))"
    using move1_derives[where src=EInput and dst=EStack and s="e_idle (DoneCell a # xs) s" and
      x="DoneCell a" and xs=xs and n=n] cap by simp
  show ?thesis using move by (simp add: e_shift_def peek_def derives.inspect)
qed

lemma e_shift_run:
  assumes stop: "xs = [] \<or> hd xs \<noteq> RunUnit"
    and cap: "length (run_cells d m co cc @ xs) + length s \<le> n"
  shows "derives n e_shift (e_idle (run_cells d m co cc @ xs) s) []
    (if m = 0 then e_idle xs s else if cc then e_pending xs s d (residue_of m) m co
     else e_idle xs (e_shelve d (residue_of m) m co False @ s))"
proof -
  let ?h = "RunHead (Desc d (residue_of m) co cc)"
  let ?z = "e_at xs s (replicate m RunUnit) [?h] []"
  have move: "derives n (move1 EInput EReg) (e_idle (run_cells d m co cc @ xs) s) []
      (e_at (replicate m RunUnit @ xs) s [] [?h] [])"
    using move1_derives[where src=EInput and dst=EReg and
      s="e_idle (run_cells d m co cc @ xs) s" and x="?h" and xs="replicate m RunUnit @ xs" and n=n]
      cap by (simp add: run_cells_def)
  have base1: "takeWhile (\<lambda>c. c = RunUnit) xs = []"
    using stop by (cases xs) auto
  have base2: "dropWhile (\<lambda>c. c = RunUnit) xs = xs"
    using stop by (cases xs) auto
  have take: "takeWhile (\<lambda>c. c = RunUnit) (replicate m RunUnit @ xs) = replicate m RunUnit"
    by (induction m) (simp_all add: base1 base2)
  have drop: "dropWhile (\<lambda>c. c = RunUnit) (replicate m RunUnit @ xs) = xs"
    by (induction m) (simp_all add: base1 base2)
  have scan: "derives n (scan_while EInput EPending (\<lambda>c. c = RunUnit))
      (e_at (replicate m RunUnit @ xs) s [] [?h] []) [] ?z"
    using scan_while_derives[where src=EInput and dst=EPending and
      s="e_at (replicate m RunUnit @ xs) s [] [?h] []" and p="\<lambda>c. c = RunUnit" and n=n]
      cap by (simp add: run_cells_def take drop)
  have finish: "derives n (Predict (\<lambda>w. case w EPending of None \<Rightarrow> Discard EReg
          | Some _ \<Rightarrow> (case w EReg of Some (RunHead (Desc d r co cc)) \<Rightarrow>
              if cc then Silent else e_shelf | _ \<Rightarrow> Silent))) ?z []
    (if m = 0 then e_idle xs s else if cc then e_pending xs s d (residue_of m) m co
     else e_idle xs (e_shelve d (residue_of m) m co False @ s))"
  proof (cases "m = 0")
    case True
    have toss: "derives n (Discard EReg) ?z [] (e_idle xs s)"
      using scalar_toss[where s="?z" and i=EReg and a="?h" and xs="[]" and n=n] True by simp
    show ?thesis using toss True by (simp add: peek_def derives.inspect)
  next
    case False
    show ?thesis
    proof (cases cc)
      case True
      show ?thesis using False True by (cases m) (simp_all add: peek_def derives.inspect derives.skip)
    next
      case Falsecc: False
      have shelf: "derives n e_shelf ?z []
          (e_idle xs (e_shelve d (residue_of m) m co False @ s))"
        using e_shelf_derives[where s=s and m=m and n=n and xs=xs and d=d and r="residue_of m" and co=co and cc=False] cap Falsecc
        by (simp add: run_cells_def)
      show ?thesis using shelf False Falsecc by (cases m) (simp_all add: peek_def derives.inspect)
    qed
  qed
  show ?thesis using derives_seq0[OF move derives_seq0[OF scan finish]]
    by (simp add: e_shift_def run_cells_def peek_def derives.inspect)
qed

lemma e_shelve_length:
  "length (e_shelve d r m co cc) \<le> m + 1"
  by (cases co) simp_all

lemma e_shift_workspace:
  "length xs + length (e_shelve d r m co cc @ s) \<le>
    length (run_cells d m co cc @ xs) + length s"
  using e_shelve_length[where d=d and r=r and m=m and co=co and cc=cc]
  by (simp add: run_cells_def)

lemma e_miss_workspace:
  "length xs + length (e_shelve d r m co True @ s) \<le>
    length xs + length s + (m + 1)"
  using e_shelve_length[where d=d and r=r and m=m and co=co and cc=True] by simp

end