theory Stack_To_Offline
  imports Offline_Machine
begin

section \<open>From stack programs to off-line transducers\<close>

text \<open>A stack is stored with its top under the head and deeper cells to its
  right. The input is first copied from the read-only tape onto the raw lane:
  the copy runs from the right end leftwards, so the first letter ends on
  top. Afterwards every budget operation is simulated in at most two steps.\<close>

datatype ('q,'i,'a) ostate =
    Seek | Check | Copy | Run 'q | WriteState 'q 'i 'a

definition front_machine ::
  "'i \<Rightarrow> ('inp \<Rightarrow> 'a) \<Rightarrow> ('q,'i,'a,'o) program \<Rightarrow> 'q \<Rightarrow>
   (('q,'i,'a) ostate,'i,'a option,'inp,'o) offline" where
  "front_machine i0 code p q0 = (\<lambda>s sc h.
    case s of
      Seek \<Rightarrow> Some (OStep (case sc of RightEnd \<Rightarrow> Check | _ \<Rightarrow> Seek)
                    (case sc of RightEnd \<Rightarrow> MoveLeft | _ \<Rightarrow> MoveRight)
                    (\<lambda>j. (h j, Stay)) None)
    | Check \<Rightarrow> (case sc of
        Letter x \<Rightarrow> Some (OStep Copy MoveLeft
          (\<lambda>j. if j = i0 then (Some (code x), MoveLeft) else (h j, Stay)) None)
      | _ \<Rightarrow> Some (OStep (Run q0) Stay
          (\<lambda>j. if j = i0 then (h j, MoveRight) else (h j, Stay)) None))
    | Copy \<Rightarrow> (case sc of
        Letter x \<Rightarrow> Some (OStep Copy MoveLeft
          (\<lambda>j. if j = i0 then (Some (code x), MoveLeft) else (h j, Stay)) None)
      | _ \<Rightarrow> Some (OStep (Run q0) Stay
          (\<lambda>j. if j = i0 then (h j, MoveRight) else (h j, Stay)) None))
    | Run q \<Rightarrow> (case p q h of
        Finish \<Rightarrow> None
      | Jump r \<Rightarrow> Some (OStep (Run r) Stay (\<lambda>j. (h j, Stay)) None)
      | Emit r c \<Rightarrow> Some (OStep (Run r) Stay (\<lambda>j. (h j, Stay)) (Some c))
      | Push r j a \<Rightarrow> Some (OStep (WriteState r j a) Stay
          (\<lambda>k. if k = j then (h k, MoveLeft) else (h k, Stay)) None)
      | Pop r j \<Rightarrow> Some (OStep (Run r) Stay
          (\<lambda>k. if k = j then (h k, MoveRight) else (h k, Stay)) None))
    | WriteState r j a \<Rightarrow> Some (OStep (Run r) Stay
          (\<lambda>k. if k = j then (Some a, Stay) else (h k, Stay)) None))"

definition tail_rep where
  "tail_rep z c s t f \<longleftrightarrow>
     (\<forall>k. f (t + int k) = (if k < length s then c (s ! k) else z))"

abbreviation stack_base :: "'i \<Rightarrow> 'i \<Rightarrow> int" where
  "stack_base i0 i \<equiv> (if i = i0 then 1 else 0)"

definition stack_at :: "'i \<Rightarrow> 'i \<Rightarrow> ('i,'a) store \<Rightarrow> 'i \<Rightarrow> int" where
  "stack_at i0 i0' s i = stack_base i0 i - int (length (s i))"

definition run_ok ::
  "'i \<Rightarrow> ('q,'i,'a,'o) program \<Rightarrow> 'q \<Rightarrow> ('i,'a) store \<Rightarrow> nat \<Rightarrow>
   (('q,'i,'a) ostate,'i,'a option,'o) oconfig \<Rightarrow> bool" where
  "run_ok i0 p q s n C \<longleftrightarrow>
     ost C = Run q \<and> oip C = 0 \<and>
     (\<forall>i. tail_rep None Some (s i) (stack_at i0 i s i) (ocell C i)) \<and>
     (\<forall>i. ohd C i = stack_at i0 i s i) \<and>
     fits n s"

definition write_ok ::
  "'i \<Rightarrow> ('q,'i,'a,'o) program \<Rightarrow> 'q \<Rightarrow> 'i \<Rightarrow> 'a \<Rightarrow> ('i,'a) store \<Rightarrow> nat \<Rightarrow>
   (('q,'i,'a) ostate,'i,'a option,'o) oconfig \<Rightarrow> bool" where
  "write_ok i0 p r j a s n C \<longleftrightarrow>
     ost C = WriteState r j a \<and> oip C = 0 \<and>
     (\<forall>i. if i = j then True else tail_rep None Some (s i) (stack_at i0 i s i) (ocell C i)) \<and>
     (\<forall>i. if i = j then ohd C i = stack_base i0 j - int (length (s j)) - 1
                 else ohd C i = stack_at i0 i s i) \<and>
     tail_rep None Some (s j) (ohd C j + 1) (ocell C j) \<and>
     length (s j) < n \<and> fits n s"

lemma odelta_Stay [simp]: "odelta Stay = 0"
  by (simp add: odelta_def)

lemma odelta_Left [simp]: "odelta MoveLeft = -1"
  by (simp add: odelta_def)

lemma odelta_Right [simp]: "odelta MoveRight = 1"
  by (simp add: odelta_def)

lemma ocell_write [simp]:
  "(\<lambda>i k. if k = ohd C i then fst (ocell C i (ohd C i), m) else ocell C i k) = ocell C"
  by (rule ext, rule ext) auto

lemma step_input_Stay [simp]: "step_input n Stay p = p"
  by (simp add: step_input_def)

lemma step_input_MoveRight_lt [simp]: "p \<le> n \<Longrightarrow> step_input n MoveRight p = p + 1"
  by (simp add: step_input_def)

lemma step_input_MoveLeft_pos [simp]: "0 < p \<Longrightarrow> step_input n MoveLeft p = p - 1"
  by (simp add: step_input_def)

lemma step_input_MoveLeft_zero [simp]: "step_input n MoveLeft 0 = 0"
  by (simp add: step_input_def)

lemma scan_lt_right [simp]: "j \<le> length xs \<Longrightarrow> scan xs j \<noteq> RightEnd"
  by (simp add: scan_def)

lemma scan_pos_left [simp]: "scan xs 0 = LeftEnd"
  by (simp add: scan_def)

lemma scan_mid [simp]: "0 < j \<Longrightarrow> j \<le> length xs \<Longrightarrow> scan xs j = Letter (xs ! (j - 1))"
  by (simp add: scan_def)

lemma step_input_MoveLeft_pred:
  assumes "Suc (Suc r) \<le> n"
  shows "step_input n MoveLeft (n - Suc r) = n - Suc (Suc r)"
proof -
  have ppos: "0 < n - Suc r" using assms by arith
  have "step_input n MoveLeft (n - Suc r) = (n - Suc r) - 1"
    using ppos by (rule step_input_MoveLeft_pos)
  also have "... = n - Suc (Suc r)" using assms by arith
  finally show ?thesis .
qed

lemma scan_motion_right: "scan xs j \<noteq> RightEnd \<Longrightarrow>
  (case scan xs j of RightEnd \<Rightarrow> MoveLeft | _ \<Rightarrow> MoveRight) = MoveRight"
  by (cases "scan xs j") simp_all

lemma scan_state_seek: "scan xs j \<noteq> RightEnd \<Longrightarrow>
  (case scan xs j of RightEnd \<Rightarrow> Check | _ \<Rightarrow> Seek) = Seek"
  by (cases "scan xs j") simp_all

lemma ocell_lit [simp]: "ocell (| ost = x, oip = y, ohd = h, ocell = c, oout = oo |) = c"
  by simp

lemma ocell_lit_apply [simp]:
  "ocell (| ost = x, oip = y, ohd = h, ocell = c, oout = oo |) i k = c i k"
  by simp

lemma seek_cells [simp]: "ocell (| ost = Seek, oip = j, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |) = (\<lambda>_ _. None)"
  by simp

lemma seek_cells_write [simp]: "(\<lambda>i k. if k = 0 then fst (None, Stay) else ocell (| ost = Seek, oip = j, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |) i k) = (\<lambda>_ _. None)"
  by (rule ext, rule ext) simp

lemma seek_iter:
  assumes "k + j \<le> length xs + 1"
  shows "orun xs (front_machine i0 code p q0) j
    (| ost = Seek, oip = k, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |) =
   Some (| ost = Seek, oip = k + j, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
  using assms
proof (induction j arbitrary: k)
  case 0 show ?case by simp
next
  case (Suc j)
  have klt: "k \<le> length xs" using Suc.prems by arith
  let ?C = "(| ost = Seek, oip = k, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
  have step: "ostep xs (front_machine i0 code p q0) ?C = Some
      (| ost = Seek, oip = k + 1, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
    using klt by (simp add: front_machine_def ostep_def scan_lt_right scan_motion_right scan_state_seek)
  have ih: "orun xs (front_machine i0 code p q0) j
      (| ost = Seek, oip = k + 1, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |) =
      Some (| ost = Seek, oip = k + 1 + j, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
    using Suc.IH[of "k + 1"] Suc.prems by simp
  have first: "orun xs (front_machine i0 code p q0) (Suc j) ?C =
      orun xs (front_machine i0 code p q0) j
        (| ost = Seek, oip = k + 1, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
    using step by (simp add: orun.simps)
  show ?case using first ih by (simp add: add.commute add.left_commute)
qed

lemma seek_at_right:
  "orun xs (front_machine i0 code p q0) (length xs + 1) (ostart Seek None) =
    Some (| ost = Seek, oip = length xs + 1, ohd = (\<lambda>_. 0),
            ocell = (\<lambda>_ _. None), oout = [] |)"
  using seek_iter[of 0 "length xs + 1" xs i0 code p q0] by (simp add: ostart_def)

lemma seek_end:
  "orun xs (front_machine i0 code p q0) (Suc (Suc (length xs))) (ostart Seek None) =
    Some (| ost = Check, oip = length xs, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
proof -
  let ?n = "length xs"
  let ?C = "(| ost = Seek, oip = ?n + 1, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
  have tr: "orun xs (front_machine i0 code p q0) (Suc ?n) (ostart Seek None) = Some ?C"
    using seek_at_right[of xs i0 code p q0] by simp
  have sc: "scan xs (Suc (length xs)) = RightEnd" by (simp add: scan_def)
  have st: "ostep xs (front_machine i0 code p q0) ?C = Some
      (| ost = Check, oip = ?n, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
    using sc by (simp add: front_machine_def ostep_def step_input_MoveLeft_pos)
  have comb: "orun xs (front_machine i0 code p q0) (Suc (Suc ?n)) (ostart Seek None) =
      (case orun xs (front_machine i0 code p q0) (Suc ?n) (ostart Seek None) of
        None \<Rightarrow> None | Some C \<Rightarrow> orun xs (front_machine i0 code p q0) 1 C)"
    using orun_add[of xs "front_machine i0 code p q0" "Suc ?n" 1 "ostart Seek None"] by simp
  show ?thesis using comb tr st by (simp add: orun.simps)
qed

lemma cell_same [simp]:
  "(\<lambda>k. if k = ohd C i then fst (ocell C i (ohd C i), m) else ocell C i k) = ocell C i"
  by (rule ext) simp

lemma letter_step:
  assumes st: "ost C = Check \<or> ost C = Copy"
    and sc: "scan xs (oip C) = Letter x"
  shows "ostep xs (front_machine i0 code p q0) C = Some (| ost = Copy,
    oip = step_input (length xs) MoveLeft (oip C),
    ohd = (\<lambda>i. if i = i0 then ohd C i - 1 else ohd C i),
    ocell = (\<lambda>i k. if i = i0 \<and> k = ohd C i0 then Some (code x) else ocell C i k),
    oout = oout C |)"
  using sc st
  by (cases "ost C") (simp_all add: front_machine_def ostep_def fun_eq_iff split: if_splits)

lemma start_run_step:
  assumes st: "ost C = Check \<or> ost C = Copy"
    and sc: "scan xs (oip C) = LeftEnd \<or> scan xs (oip C) = RightEnd"
  shows "ostep xs (front_machine i0 code p q0) C = Some (| ost = Run q0,
    oip = oip C,
    ohd = (\<lambda>i. if i = i0 then ohd C i + 1 else ohd C i),
    ocell = ocell C,
    oout = oout C |)"
  using sc st
  by (cases "ost C"; cases "scan xs (oip C)";
      simp_all add: front_machine_def ostep_def fun_eq_iff split: if_splits)

lemma neg_int_le_iff: "(- int a \<le> - int b) = (b \<le> a)"
  by simp

lemma neg_int_lt_iff: "(- int a < - int b) = (b < a)"
  by simp

lemma neg_int_le_zero: "- int a \<le> 0"
  by simp

lemma nat_int_sub: "q \<le> n \<Longrightarrow> nat (int n - int q) = n - q"
proof -
  assume qn: "q \<le> n"
  show ?thesis using qn by simp
qed

lemma nat_idx_q:
  assumes "q < n"
  shows "nat (int n - 1 + - int q) = n - 1 - q"
proof -
  have n1: "1 \<le> n" using assms by arith
  have h: "int n - 1 + - int q = int (n - 1) - int q" using n1 by simp
  have qle: "q \<le> n - 1" using assms by arith
  show ?thesis using h nat_int_sub[OF qle] by (simp only: h nat_int_sub[OF qle])
qed

lemma nat_idx_r:
  assumes "r + 2 \<le> n"
  shows "nat (int n - 1 + (-1 - int r)) = n - 2 - r"
proof -
  have h: "int n - 1 + (-1 - int r) = int n - int (r + 2)" by simp
  have eq: "nat (int n - int (r + 2)) = n - (r + 2)"
    using assms by (rule nat_int_sub)
  have arith: "n - (r + 2) = n - 2 - r" using assms by arith
  show ?thesis using h eq arith by (simp only: h eq arith)
qed

lemma nat_idx_0:
  assumes "1 \<le> n"
  shows "nat (int n - 1) = n - 1"
proof -
  have h: "int n - 1 = int (n - 1)" using assms by simp
  show ?thesis
  proof (subst h)
    show "nat (int (n - 1)) = n - 1" by (rule nat_int)
  qed
qed

definition copy_cell where
  "copy_cell r xs code p = (if - int r \<le> p \<and> p \<le> 0 \<and> - int (length xs) < p then
     Some (code (xs ! nat (int (length xs) - 1 + p))) else None)"

definition copy_conf where
  "copy_conf r xs code i0 = (| ost = Copy,
     oip = length xs - 1 - r,
     ohd = (\<lambda>i. if i = i0 then -1 - int r else 0),
     ocell = (\<lambda>i k. if i = i0 then copy_cell r xs code k else None),
     oout = [] |)"

lemma copy_conf_ost [simp]: "ost (copy_conf r xs code i0) = Copy"
  by (simp add: copy_conf_def)

lemma copy_conf_oip [simp]: "oip (copy_conf r xs code i0) = length xs - 1 - r"
  by (simp add: copy_conf_def)

lemma copy_conf_ohd [simp]: "ohd (copy_conf r xs code i0) = (\<lambda>i. if i = i0 then -1 - int r else 0)"
  by (simp add: copy_conf_def)

lemma copy_conf_ocell [simp]:
  "ocell (copy_conf r xs code i0) = (\<lambda>i k. if i = i0 then copy_cell r xs code k else None)"
  by (simp add: copy_conf_def)

lemma copy_conf_oout [simp]: "oout (copy_conf r xs code i0) = []"
  by (simp add: copy_conf_def)

lemma copy_cell_neg [simp]:
  "copy_cell r xs code (- int q) =
    (if q \<le> r \<and> q < length xs then Some (code (xs ! (length xs - 1 - q))) else None)"
proof -
  show ?thesis
  proof (cases "q \<le> r")
    case qr: True
    show ?thesis
    proof (cases "q < length xs")
      case qn: True
      have idx: "nat (int (length xs) - 1 + - int q) = length xs - 1 - q"
        by (rule nat_idx_q[OF qn])
      show ?thesis using qr qn idx by (simp add: copy_cell_def)
    next
      case qn: False
      show ?thesis using qr qn by (simp add: copy_cell_def)
    qed
  next
    case qr: False
    show ?thesis using qr by (simp add: copy_cell_def)
  qed
qed

lemma copy_cell_step:
  assumes A: "r + 1 \<le> length xs - 1"
  shows "copy_cell (r + 1) xs code k =
    (if k = -1 - int r then Some (code (xs ! (length xs - 2 - r))) else copy_cell r xs code k)"
proof (cases "k = -1 - int r")
  case True
  have r2: "r + 2 \<le> length xs" using A by arith
  have idx: "nat (int (length xs) - 1 + k) = length xs - 2 - r"
  proof -
    have "int (length xs) - 1 + k = int (length xs) - 1 + (-1 - int r)"
      using True by simp
    then show ?thesis using nat_idx_r[OF r2] by simp
  qed
  show ?thesis using True r2 idx A by (simp add: copy_cell_def)
next
  case False
  show ?thesis
  proof (cases "k \<le> 0")
    case kpos: False
    then show ?thesis by (simp add: copy_cell_def)
  next
    case k0: True
    let ?q = "nat (- k)"
    have k_eq: "k = - int ?q" using k0 by simp
    have goal_q: "copy_cell (r + 1) xs code (- int ?q) =
        (if - int ?q = -1 - int r then Some (code (xs ! (length xs - 2 - r)))
         else copy_cell r xs code (- int ?q))"
    proof (cases "?q \<le> r")
      case qle: True
      have qn: "?q < length xs" using qle A by arith
      have qle1: "?q \<le> r + 1" using qle by arith
      have neq: "- int ?q \<noteq> -1 - int r" using qle qn
        by (simp add: of_nat_Suc) linarith
      have idx: "nat (int (length xs) - 1 + - int ?q) = length xs - 1 - ?q"
        by (rule nat_idx_q[OF qn])
      show ?thesis using qle qle1 qn neq idx by (simp add: copy_cell_def)
    next
      case qgt: False
      have qne: "?q \<noteq> r + 1"
      proof
        assume h: "?q = r + 1"
        have "-1 - int r = k" using k_eq h by simp
        with False show False by simp
      qed
      have qgt2: "r + 1 < ?q" using qgt qne by arith
      have neq: "- int ?q \<noteq> -1 - int r" using qgt2
        by (simp add: of_nat_Suc) linarith
      show ?thesis using qgt qgt2 neq by (simp add: copy_cell_def)
    qed
    show ?thesis using goal_q k_eq by (metis)
  qed
qed

lemma copy_cell_step_Suc:
  assumes A2: "Suc (Suc r) \<le> length xs"
  shows "copy_cell (Suc r) xs code k =
    (if k = -1 - int r then Some (code (xs ! (length xs - Suc (Suc r))))
     else copy_cell r xs code k)"
proof -
  have A: "r + 1 \<le> length xs - 1" using A2 by arith
  have ar: "length xs - 2 - r = length xs - Suc (Suc r)" using A2 by arith
  have E: "copy_cell (r + 1) xs code k =
      (if k = -1 - int r then Some (code (xs ! (length xs - 2 - r)))
       else copy_cell r xs code k)"
    using copy_cell_step[OF A] .
  have E2: "copy_cell (r + 1) xs code k =
      (if k = -1 - int r then Some (code (xs ! (length xs - Suc (Suc r))))
       else copy_cell r xs code k)"
    using E ar by (simp only: ar)
  show ?thesis by (subst Suc_eq_plus1) (rule E2)
qed

lemma check_empty_step:
  assumes "length xs = 0"
  shows "ostep xs (front_machine i0 code p q0)
    (| ost = Check, oip = length xs, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |) =
  Some (| ost = Run q0, oip = length xs,
    ohd = (\<lambda>i. if i = i0 then 1 else 0),
    ocell = (\<lambda>_ _. None), oout = [] |)"
  using assms
  by (simp add: front_machine_def ostep_def step_input_Stay fun_eq_iff scan_def split: if_splits)

lemma check_to_copy:
  assumes "1 \<le> length xs"
  shows "ostep xs (front_machine i0 code p q0)
    (| ost = Check, oip = length xs, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |) =
  Some (copy_conf 0 xs code i0)"
proof -
  have ne: "xs \<noteq> []" using assms by auto
  have idx: "nat (int (length xs) - 1) = length xs - 1" by (rule nat_idx_0[OF assms])
  show ?thesis using assms ne idx
    by (simp add: front_machine_def ostep_def copy_conf_def copy_cell_def Let_def
        fun_eq_iff scan_def split: if_splits)
qed

lemma copy_iter:
  assumes n: "1 \<le> length xs" and r: "r \<le> length xs - 1"
  shows "orun xs (front_machine i0 code p q0) r (copy_conf 0 xs code i0) =
    Some (copy_conf r xs code i0)"
  using n r
proof (induction r)
  case 0 show ?case by simp
next
  case (Suc r)
  have A: "r + 1 \<le> length xs - 1" using Suc.prems by arith
  have A2: "Suc (Suc r) \<le> length xs" using A by arith
  have rle: "r \<le> length xs - 1" using Suc.prems by arith
  have ih: "orun xs (front_machine i0 code p q0) r (copy_conf 0 xs code i0) =
      Some (copy_conf r xs code i0)"
    using Suc.IH[OF Suc.prems(1) rle] .
  have pos: "0 < length xs - 1 - r"
    using Suc.prems by arith
  have pos2: "0 < length xs - Suc r"
    using pos by arith
  have sc: "scan xs (length xs - 1 - r) =
      Letter (xs ! (length xs - 2 - r))"
    using pos Suc.prems(1) by (simp add: scan_def)
  have ostc: "ost (copy_conf r xs code i0) = Check \<or> ost (copy_conf r xs code i0) = Copy"
    by (simp add: copy_conf_def)
  have sc2: "scan xs (oip (copy_conf r xs code i0)) =
      Letter (xs ! (length xs - 2 - r))"
    using sc by (simp add: copy_conf_def)
  have st0: "ostep xs (front_machine i0 code p q0) (copy_conf r xs code i0) =
      Some (| ost = Copy, oip = step_input (length xs) MoveLeft (oip (copy_conf r xs code i0)),
        ohd = (\<lambda>i. if i = i0 then ohd (copy_conf r xs code i0) i - 1
                       else ohd (copy_conf r xs code i0) i),
        ocell = (\<lambda>i k. if i = i0 \<and> k = ohd (copy_conf r xs code i0) i0
                        then Some (code (xs ! (length xs - 2 - r)))
                        else ocell (copy_conf r xs code i0) i k),
        oout = oout (copy_conf r xs code i0) |)"
    using sc by (simp add: front_machine_def ostep_def copy_conf_def fun_eq_iff split: if_splits)
  have st: "ostep xs (front_machine i0 code p q0) (copy_conf r xs code i0) =
      Some (| ost = Copy,
        oip = length xs - 1 - (r + 1),
        ohd = (\<lambda>i. if i = i0 then -1 - int (r + 1) else 0),
        ocell = (\<lambda>i k. if i = i0 then
          (if k = -1 - int r then Some (code (xs ! (length xs - 2 - r)))
           else copy_cell r xs code k) else None),
        oout = [] |)"
    by (subst st0) (simp add: step_input_MoveLeft_pred[OF A2] pos2
        fun_eq_iff copy_cell_step[OF A] split: if_splits)
  have res: "copy_conf (Suc r) xs code i0 = (| ost = Copy,
        oip = length xs - 1 - Suc r,
        ohd = (\<lambda>i. if i = i0 then -1 - int (Suc r) else 0),
        ocell = (\<lambda>i k. if i = i0 then
          (if k = -1 - int r then Some (code (xs ! (length xs - Suc (Suc r))))
           else copy_cell r xs code k) else None),
        oout = [] |)"
    by (simp add: copy_conf_def fun_eq_iff copy_cell_step_Suc[OF A2])
  have goalr: "orun xs (front_machine i0 code p q0) (r + 1) (copy_conf 0 xs code i0) =
      orun xs (front_machine i0 code p q0) 1 (copy_conf r xs code i0)"
  proof -
    have h: "orun xs (front_machine i0 code p q0) (r + 1) (copy_conf 0 xs code i0) =
        (case orun xs (front_machine i0 code p q0) r (copy_conf 0 xs code i0) of
          None \<Rightarrow> None | Some C \<Rightarrow> orun xs (front_machine i0 code p q0) 1 C)"
      by (rule orun_add)
    show ?thesis using h ih by simp
  qed
  have nxt: "orun xs (front_machine i0 code p q0) (Suc r) (copy_conf 0 xs code i0) =
      orun xs (front_machine i0 code p q0) 1 (copy_conf r xs code i0)"
    by (subst Suc_eq_plus1) (rule goalr)
  have ar: "length xs - (r + 1 + 1) = length xs - 2 - r" using A2 by arith
  have fin: "orun xs (front_machine i0 code p q0) 1 (copy_conf r xs code i0) =
      Some (copy_conf (Suc r) xs code i0)"
    by (simp add: orun.simps st res; simp only: fun_eq_iff Suc_eq_plus1 ar; auto)
  show ?case by (rule trans[OF nxt fin])
qed

section \<open>Simulating budget steps\<close>

lemma Run_step:
  assumes ost: "ost C = Run q"
  shows "ostep xs (front_machine i0 code p q0) C =
   (case p q (\<lambda>i. ocell C i (ohd C i)) of
      Finish \<Rightarrow> None
    | Jump r \<Rightarrow> Some (| ost = Run r, oip = oip C, ohd = ohd C,
          ocell = ocell C, oout = oout C |)
    | Emit r c \<Rightarrow> Some (| ost = Run r, oip = oip C, ohd = ohd C,
          ocell = ocell C, oout = oout C @ [c] |)
    | Push r j a \<Rightarrow> Some (| ost = WriteState r j a, oip = oip C,
          ohd = (\<lambda>i. if i = j then ohd C i - 1 else ohd C i),
          ocell = ocell C, oout = oout C |)
    | Pop r j \<Rightarrow> Some (| ost = Run r, oip = oip C,
          ohd = (\<lambda>i. if i = j then ohd C i + 1 else ohd C i),
          ocell = ocell C, oout = oout C |))"
  using ost
  by (simp add: front_machine_def ostep_def fun_eq_iff ocell_write split: if_splits action.splits)

lemma Write_step:
  assumes ost: "ost C = WriteState r j a"
  shows "ostep xs (front_machine i0 code p q0) C =
    Some (| ost = Run r, oip = oip C, ohd = ohd C,
      ocell = (\<lambda>i k. if i = j \<and> k = ohd C j then Some a else ocell C i k),
      oout = oout C |)"
  using ost
  by (simp add: front_machine_def ostep_def fun_eq_iff split: if_splits)

lemma Run_halt:
  assumes ost: "ost C = Run q" and fin: "p q (\<lambda>i. ocell C i (ohd C i)) = Finish"
  shows "ostep xs (front_machine i0 code p q0) C = None"
  using ost fin by (simp add: front_machine_def ostep_def)

lemma Run_jump:
  assumes ost: "ost C = Run q" and act: "p q (\<lambda>i. ocell C i (ohd C i)) = Jump r"
  shows "ostep xs (front_machine i0 code p q0) C =
    Some (| ost = Run r, oip = oip C, ohd = ohd C, ocell = ocell C, oout = oout C |)"
  using ost act by (simp add: front_machine_def ostep_def)

lemma Run_emit:
  assumes ost: "ost C = Run q" and act: "p q (\<lambda>i. ocell C i (ohd C i)) = Emit r c"
  shows "ostep xs (front_machine i0 code p q0) C =
    Some (| ost = Run r, oip = oip C, ohd = ohd C, ocell = ocell C,
            oout = oout C @ [c] |)"
  using ost act by (simp add: front_machine_def ostep_def)

lemma Run_pop:
  assumes ost: "ost C = Run q" and act: "p q (\<lambda>i. ocell C i (ohd C i)) = Pop r j"
  shows "ostep xs (front_machine i0 code p q0) C =
    Some (| ost = Run r, oip = oip C,
      ohd = (\<lambda>i. if i = j then ohd C i + 1 else ohd C i),
      ocell = ocell C, oout = oout C |)"
  using ost act
  by (simp add: front_machine_def ostep_def fun_eq_iff split: if_splits)

lemma Run_push:
  assumes ost: "ost C = Run q" and act: "p q (\<lambda>i. ocell C i (ohd C i)) = Push r j a"
  shows "ostep xs (front_machine i0 code p q0) C =
    Some (| ost = WriteState r j a, oip = oip C,
      ohd = (\<lambda>i. if i = j then ohd C i - 1 else ohd C i),
      ocell = ocell C, oout = oout C |)"
  using ost act
  by (simp add: front_machine_def ostep_def fun_eq_iff split: if_splits)

lemma tail_rep_head:
  assumes "tail_rep z c s t f"
  shows "f t = (case s of [] \<Rightarrow> z | a # _ \<Rightarrow> c a)"
proof -
  have h: "f (t + int 0) = (if 0 < length s then c (s ! 0) else z)"
    using assms unfolding tail_rep_def by blast
  show ?thesis using h by (cases s) simp_all
qed

lemma tail_rep_pop:
  assumes "tail_rep z c (a # xs) t f"
  shows "tail_rep z c xs (t + 1) f"
  unfolding tail_rep_def
proof
  fix k
  have h: "f (t + int (Suc k)) =
      (if Suc k < length (a # xs) then c ((a # xs) ! Suc k) else z)"
    using assms unfolding tail_rep_def by blast
  have ar: "t + 1 + int k = t + int (Suc k)" by simp
  have goal: "f (t + int (Suc k)) = (if k < length xs then c (xs ! k) else z)"
    using h by simp
  show "f (t + 1 + int k) = (if k < length xs then c (xs ! k) else z)"
    by (subst ar) (rule goal)
qed

lemma tail_rep_write:
  assumes "tail_rep z c s t f"
  shows "tail_rep z c (a # s) (t - 1) (\<lambda>k. if k = t - 1 then c a else f k)"
  unfolding tail_rep_def
proof
  fix k
  show "(if t - 1 + int k = t - 1 then c a else f (t - 1 + int k)) =
      (if k < length (a # s) then c ((a # s) ! k) else z)"
  proof (cases k)
    case 0
    then show ?thesis using assms unfolding tail_rep_def by simp
  next
    case (Suc k')
    have h: "f (t + int k') = (if k' < length s then c (s ! k') else z)"
      using assms unfolding tail_rep_def by blast
    have ar: "t - 1 + int (Suc k') = t + int k'" by simp
    show ?thesis using h ar Suc by simp
  qed
qed

lemma run_ok_heads:
  assumes ok: "run_ok i0 p q s n C"
  shows "(\<lambda>i. ocell C i (ohd C i)) = peek s"
proof (rule ext)
  fix i
  have rep: "tail_rep None Some (s i) (stack_at i0 i s i) (ocell C i)"
    using ok unfolding run_ok_def by blast
  have hd: "ohd C i = stack_at i0 i s i"
    using ok unfolding run_ok_def by blast
  show "ocell C i (ohd C i) = peek s i"
    using tail_rep_head[OF rep] hd by (cases "s i"; simp add: peek_def)
qed

lemma run_ok_pop:
  assumes ok: "run_ok i0 p q s n C" and top: "s j = a # xs"
  shows "run_ok i0 p r (s(j := xs)) n
    (| ost = Run r, oip = oip C,
       ohd = (\<lambda>i. if i = j then ohd C i + 1 else ohd C i),
       ocell = ocell C, oout = oout C |)"
proof -
  have pos: "ohd C j = stack_at i0 j s j" using ok unfolding run_ok_def by blast
  have repj: "tail_rep None Some (s j) (stack_at i0 j s j) (ocell C j)"
    using ok unfolding run_ok_def by blast
  have repxs: "tail_rep None Some xs (stack_at i0 j s j + 1) (ocell C j)"
    using tail_rep_pop[OF repj[unfolded top]] by simp
  have lenj: "stack_at i0 j (s(j := xs)) j = stack_at i0 j s j + 1"
    unfolding stack_at_def top by simp
  have repall: "\<forall>i. tail_rep None Some ((s(j := xs)) i) (stack_at i0 i (s(j := xs)) i) (ocell C i)"
  proof
    fix i
    show "tail_rep None Some ((s(j := xs)) i) (stack_at i0 i (s(j := xs)) i) (ocell C i)"
    proof (cases "i = j")
      case True
      then show ?thesis using repxs lenj by simp
    next
      case False
      have rep: "tail_rep None Some (s i) (stack_at i0 i s i) (ocell C i)"
        using ok unfolding run_ok_def by blast
      show ?thesis using False rep by (simp add: stack_at_def)
    qed
  qed
  have hdall: "\<forall>i. (if i = j then ohd C i + 1 else ohd C i) = stack_at i0 i (s(j := xs)) i"
  proof
    fix i
    show "(if i = j then ohd C i + 1 else ohd C i) = stack_at i0 i (s(j := xs)) i"
    proof (cases "i = j")
      case True then show ?thesis using pos lenj by simp
    next
      case False
      have h: "ohd C i = stack_at i0 i s i" using ok unfolding run_ok_def by blast
      show ?thesis using False h by (simp add: stack_at_def)
    qed
  qed
  have fit: "fits n (s(j := xs))"
    using ok top unfolding run_ok_def by (intro fits_pop) (auto simp: run_ok_def top)
  show ?thesis using repall hdall fit ok
    unfolding run_ok_def top by simp
qed

lemma run_ok_same:
  assumes ok: "run_ok i0 p q s n C"
  shows "run_ok i0 p r s n (| ost = Run r, oip = oip C, ohd = ohd C,
            ocell = ocell C, oout = out |)"
  using ok unfolding run_ok_def by simp

lemma stack_base_same [simp]: "stack_base i0 i0 = 1"
  by simp

lemma stack_base_other [simp]: "i \<noteq> i0 \<Longrightarrow> stack_base i0 i = 0"
  by simp

lemma run_ok_push:
  assumes ok: "run_ok i0 p q s n C"
    and act: "p q (peek s) = Push r j a" and len: "length (s j) < n"
  shows "write_ok i0 p r j a s n (| ost = WriteState r j a, oip = oip C,
            ohd = (\<lambda>i. if i = j then ohd C i - 1 else ohd C i),
            ocell = ocell C, oout = oout C |)"
proof -
  let ?C' = "(| ost = WriteState r j a, oip = oip C,
            ohd = (\<lambda>i. if i = j then ohd C i - 1 else ohd C i),
            ocell = ocell C, oout = oout C |)"
  have ro1: "ost C = Run q" using ok unfolding run_ok_def by blast
  have ro2: "oip C = 0" using ok unfolding run_ok_def by blast
  have ro3: "\<forall>i. tail_rep None Some (s i) (stack_at i0 i s i) (ocell C i)"
    using ok unfolding run_ok_def by blast
  have ro4: "\<forall>i. ohd C i = stack_at i0 i s i"
    using ok unfolding run_ok_def by blast
  have ro5: "fits n s" using ok unfolding run_ok_def by blast
  show ?thesis unfolding write_ok_def
  proof (intro conjI)
    show "ost ?C' = WriteState r j a" by simp
    show "oip ?C' = 0" using ro2 by simp
    show "\<forall>i. (if i = j then True else
        tail_rep None Some (s i) (stack_at i0 i s i) (ocell ?C' i))"
    proof (intro allI)
      fix i
      show "if i = j then True else
        tail_rep None Some (s i) (stack_at i0 i s i) (ocell ?C' i)"
        using ro3[rule_format, of i] by simp
    qed
    show "\<forall>i. (if i = j then ohd ?C' i = stack_base i0 j - int (length (s j)) - 1
                    else ohd ?C' i = stack_at i0 i s i)"
    proof (intro allI)
      fix i
      show "if i = j then ohd ?C' i = stack_base i0 j - int (length (s j)) - 1
                    else ohd ?C' i = stack_at i0 i s i"
      proof (cases "i = j")
        case True
        have h: "ohd C j = stack_at i0 j s j"
          using ro4[rule_format, of j] by blast
        show ?thesis using True h by (simp add: stack_at_def)
      next
        case False
        show ?thesis using False ro4[rule_format, of i] by simp
      qed
    qed
    show "tail_rep None Some (s j) (ohd ?C' j + 1) (ocell ?C' j)"
    proof -
      have h: "ohd C j = stack_at i0 j s j"
        using ro4[rule_format, of j] by blast
      show ?thesis using ro3[rule_format, of j] h by simp
    qed
    show "length (s j) < n" using len .
    show "fits n s" using ro5 .
  qed
qed

lemma write_ok_to_run:
  assumes wok: "write_ok i0 p r j a s n C"
  shows "run_ok i0 p r (s(j := a # s j)) n
    (| ost = Run r, oip = 0, ohd = ohd C,
       ocell = (\<lambda>i k. if i = j \<and> k = ohd C j then Some a else ocell C i k),
       oout = oout C |)"
proof -
  have ost: "ost C = WriteState r j a" using wok[unfolded write_ok_def] by (auto split: if_splits)
  have oip: "oip C = 0" using wok[unfolded write_ok_def] by (auto split: if_splits)
  have others: "\<forall>i. i \<noteq> j \<longrightarrow> tail_rep None Some (s i) (stack_at i0 i s i) (ocell C i)"
    using wok[unfolded write_ok_def] by (auto split: if_splits)
  have hds: "\<forall>i. (if i = j then ohd C i = stack_base i0 j - int (length (s j)) - 1
                         else ohd C i = stack_at i0 i s i)"
    using wok[unfolded write_ok_def] by (auto split: if_splits)
  have repj: "tail_rep None Some (s j) (ohd C j + 1) (ocell C j)"
    using wok[unfolded write_ok_def] by (auto split: if_splits)
  have len: "length (s j) < n" using wok[unfolded write_ok_def] by (auto split: if_splits)
  have fit: "fits n s" using wok[unfolded write_ok_def] by (auto split: if_splits)
  have repnew: "tail_rep None Some (a # s j) (ohd C j)
      (\<lambda>k. if k = ohd C j then Some a else ocell C j k)"
    using tail_rep_write[OF repj] by simp
  have stacknew: "stack_at i0 j (s(j := a # s j)) j = ohd C j"
    using hds by (simp add: stack_at_def)
  have repall: "\<forall>i. tail_rep None Some ((s(j := a # s j)) i)
      (stack_at i0 i (s(j := a # s j)) i)
      (\<lambda>k. if i = j \<and> k = ohd C j then Some a else ocell C i k)"
  proof
    fix i
    show "tail_rep None Some ((s(j := a # s j)) i) (stack_at i0 i (s(j := a # s j)) i)
        (\<lambda>k. if i = j \<and> k = ohd C j then Some a else ocell C i k)"
    proof (cases "i = j")
      case i_eq: True
      have eqfun: "(\<lambda>k. if k = ohd C j then Some a else ocell C i k) =
          (\<lambda>k. if k = ohd C j then Some a else ocell C j k)"
        using i_eq by auto
      have s_eq: "(s(j := a # s j)) i = a # s j" using i_eq by simp
      have t_eq: "stack_at i0 i (s(j := a # s j)) i = ohd C j"
        using i_eq stacknew by simp
      show ?thesis by (simp add: i_eq repnew eqfun s_eq stacknew)
    next
      case i_neq: False
      have r: "tail_rep None Some (s i) (stack_at i0 i s i) (ocell C i)"
        using others i_neq by simp
      show ?thesis using i_neq r by (simp add: stack_at_def)
    qed
  qed
  have hdall: "\<forall>i. ohd C i = stack_at i0 i (s(j := a # s j)) i"
  proof
    fix i
    show "ohd C i = stack_at i0 i (s(j := a # s j)) i"
    proof (cases "i = j")
      case i_eq: True
      then show ?thesis by (simp add: i_eq stacknew)
    next
      case i_neq: False
      have h: "ohd C i = stack_at i0 i s i" using hds i_neq by simp
      show ?thesis using i_neq h by (simp add: stack_at_def)
    qed
  qed
  have fitn: "fits n (s(j := a # s j))"
    by (rule fits_push[OF fit len])
  show ?thesis using repall hdall fitn oip unfolding run_ok_def by simp
qed

lemma jump_step_ok:
  assumes ok: "run_ok i0 p q s n C" and act: "p q (peek s) = Jump r"
  defines "C' \<equiv> (| ost = Run r, oip = oip C, ohd = ohd C, ocell = ocell C, oout = oout C |)"
  shows "ostep xs (front_machine i0 code p q0) C = Some C'"
    "run_ok i0 p r s n C'"
proof -
  have ost: "ost C = Run q" using ok unfolding run_ok_def by blast
  have hd: "(\<lambda>i. ocell C i (ohd C i)) = peek s" by (rule run_ok_heads[OF ok])
  have acth: "p q (\<lambda>i. ocell C i (ohd C i)) = Jump r" using hd act by simp
  have step: "ostep xs (front_machine i0 code p q0) C =
      Some (| ost = Run r, oip = oip C, ohd = ohd C, ocell = ocell C, oout = oout C |)"
  proof (rule Run_jump)
    show "ost C = Run q" by (rule ost)
    show "p q (\<lambda>i. ocell C i (ohd C i)) = Jump r" by (rule acth)
  qed
  show "ostep xs (front_machine i0 code p q0) C = Some C'"
    using step unfolding C'_def by simp
  show "run_ok i0 p r s n C'"
    using run_ok_same[OF ok, where r=r and out="oout C"] unfolding C'_def by simp
qed

lemma emit_step_ok:
  assumes ok: "run_ok i0 p q s n C" and act: "p q (peek s) = Emit r c"
  defines "C' \<equiv> (| ost = Run r, oip = oip C, ohd = ohd C, ocell = ocell C,
                  oout = oout C @ [c] |)"
  shows "ostep xs (front_machine i0 code p q0) C = Some C'"
    "run_ok i0 p r s n C'"
proof -
  have ost: "ost C = Run q" using ok unfolding run_ok_def by blast
  have hd: "(\<lambda>i. ocell C i (ohd C i)) = peek s" by (rule run_ok_heads[OF ok])
  have acth: "p q (\<lambda>i. ocell C i (ohd C i)) = Emit r c" using hd act by simp
  have step: "ostep xs (front_machine i0 code p q0) C =
      Some (| ost = Run r, oip = oip C, ohd = ohd C, ocell = ocell C,
              oout = oout C @ [c] |)"
  proof (rule Run_emit)
    show "ost C = Run q" by (rule ost)
    show "p q (\<lambda>i. ocell C i (ohd C i)) = Emit r c" by (rule acth)
  qed
  show "ostep xs (front_machine i0 code p q0) C = Some C'"
    using step unfolding C'_def by simp
  show "run_ok i0 p r s n C'"
    using run_ok_same[OF ok, where r=r and out="oout C @ [c]"] unfolding C'_def by simp
qed

lemma pop_step_ok:
  assumes ok: "run_ok i0 p q s n C" and act: "p q (peek s) = Pop r j"
    and top: "s j = a # xs"
  defines "C' \<equiv> (| ost = Run r, oip = oip C,
                  ohd = (\<lambda>i. if i = j then ohd C i + 1 else ohd C i),
                  ocell = ocell C, oout = oout C |)"
  shows "ostep xs (front_machine i0 code p q0) C = Some C'"
    "run_ok i0 p r (s(j := xs)) n C'"
proof -
  have ost: "ost C = Run q" using ok unfolding run_ok_def by blast
  have hd: "(\<lambda>i. ocell C i (ohd C i)) = peek s" by (rule run_ok_heads[OF ok])
  have acth: "p q (\<lambda>i. ocell C i (ohd C i)) = Pop r j" using hd act by simp
  have step: "ostep xs (front_machine i0 code p q0) C =
      Some (| ost = Run r, oip = oip C,
        ohd = (\<lambda>i. if i = j then ohd C i + 1 else ohd C i),
        ocell = ocell C, oout = oout C |)"
  proof (rule Run_pop)
    show "ost C = Run q" by (rule ost)
    show "p q (\<lambda>i. ocell C i (ohd C i)) = Pop r j" by (rule acth)
  qed
  show "ostep xs (front_machine i0 code p q0) C = Some C'"
    using step unfolding C'_def by simp
  show "run_ok i0 p r (s(j := xs)) n C'"
    using run_ok_pop[OF ok top] unfolding C'_def by simp
qed

subsection \<open>Every intermediate head stays in a fixed window\<close>

definition within ::
  "'x list \<Rightarrow> ('q,'i,'a,'x,'o) offline \<Rightarrow> nat \<Rightarrow> ('q,'i,'a,'o) oconfig \<Rightarrow>
     ('i \<Rightarrow> int set) \<Rightarrow> bool" where
  "within xs M j C W \<longleftrightarrow> (\<forall>r\<le>j. \<exists>D. orun xs M r C = Some D \<and> (\<forall>i. ohd D i \<in> W i))"

lemma within_0:
  assumes "\<And>i. ohd C i \<in> W i"
  shows "within xs M 0 C W"
  using assms by (simp add: within_def)

lemma within_step:
  assumes st: "ostep xs M C = Some C1" and hd: "\<And>i. ohd C i \<in> W i"
    and rest: "within xs M j C1 W"
  shows "within xs M (Suc j) C W"
  unfolding within_def
proof (intro allI impI)
  fix r assume r: "r \<le> Suc j"
  show "\<exists>D. orun xs M r C = Some D \<and> (\<forall>i. ohd D i \<in> W i)"
  proof (cases r)
    case 0
    then show ?thesis using hd by simp
  next
    case (Suc k)
    then have "k \<le> j" using r by simp
    then obtain D where "orun xs M k C1 = Some D" "\<forall>i. ohd D i \<in> W i"
      using rest unfolding within_def by blast
    then show ?thesis using st Suc by simp
  qed
qed

abbreviation window :: "'i \<Rightarrow> nat \<Rightarrow> 'i \<Rightarrow> int set" where
  "window i0 n i \<equiv> {stack_base i0 i - int n .. stack_base i0 i}"

lemma run_ok_window:
  assumes "run_ok i0 p q s n C"
  shows "ohd C i \<in> window i0 n i"
proof -
  have hd: "ohd C i = stack_base i0 i - int (length (s i))"
    and len: "length (s i) \<le> n"
    using assms unfolding run_ok_def stack_at_def fits_def by blast+
  show ?thesis unfolding hd using len by simp
qed

lemma write_ok_window:
  assumes ok: "write_ok i0 p r j a s n C"
  shows "ohd C i \<in> window i0 n i"
proof (cases "i = j")
  case True
  have hds: "\<forall>i. if i = j then ohd C i = stack_base i0 j - int (length (s j)) - 1
      else ohd C i = stack_at i0 i s i"
    and len: "length (s j) < n"
    using ok unfolding write_ok_def by blast+
  have "ohd C j = stack_base i0 j - int (length (s j)) - 1"
    using hds[rule_format, of j] by simp
  then show ?thesis using True len by simp
next
  case False
  have hds: "\<forall>i. if i = j then ohd C i = stack_base i0 j - int (length (s j)) - 1
      else ohd C i = stack_at i0 i s i"
    and fit: "fits n s"
    using ok unfolding write_ok_def by blast+
  have "ohd C i = stack_base i0 i - int (length (s i))"
    using hds[rule_format, of i] False by (simp add: stack_at_def)
  moreover have "length (s i) \<le> n" using fit unfolding fits_def by blast
  ultimately show ?thesis by simp
qed

lemma simulate_budget:
  "budget n m p q s ys \<Longrightarrow> run_ok i0 p q s n C \<Longrightarrow>
   \<exists>j C'. j \<le> 2 * m \<and>
    orun xs (front_machine i0 code p q0) j C = Some C' \<and>
    ostep xs (front_machine i0 code p q0) C' = None \<and>
    oout C' = oout C @ ys \<and>
    within xs (front_machine i0 code p q0) j C (window i0 n)"
proof (induction arbitrary: C rule: budget.induct)
  case (finish p q s m)
  have ok: "run_ok i0 p q s n C" using finish.prems .
  have ost: "ost C = Run q" using ok unfolding run_ok_def by blast
  have hd: "(\<lambda>i. ocell C i (ohd C i)) = peek s" by (rule run_ok_heads[OF ok])
  have halt: "ostep xs (front_machine i0 code p q0) C = None"
  proof (rule Run_halt)
    show "ost C = Run q" by (rule ost)
    show "p q (\<lambda>i. ocell C i (ohd C i)) = Finish" by (simp only: hd finish.hyps)
  qed
  have inside: "within xs (front_machine i0 code p q0) 0 C (window i0 n)"
    by (rule within_0) (rule run_ok_window[OF ok])
  show ?case
    by (rule exI[of _ 0], rule exI[of _ C]) (simp add: halt inside)
next
  case (jump p q s r m ys)
  let ?M = "front_machine i0 code p q0"
  have ok: "run_ok i0 p q s n C" using jump.prems .
  let ?C1 = "(| ost = Run r, oip = oip C, ohd = ohd C, ocell = ocell C, oout = oout C |)"
  have st1: "ostep xs ?M C = Some ?C1"
    by (simp add: jump_step_ok(1)[OF ok jump.hyps(1)])
  have ok1: "run_ok i0 p r s n ?C1"
    by (simp add: jump_step_ok(2)[OF ok jump.hyps(1)])
  obtain j C' where jle: "j \<le> 2 * m" and runj: "orun xs ?M j ?C1 = Some C'"
    and halt: "ostep xs ?M C' = None" and out: "oout C' = oout ?C1 @ ys"
    and inside: "within xs ?M j ?C1 (window i0 n)"
    using jump.IH[OF ok1] by auto
  have run1: "orun xs ?M (Suc j) C = Some C'" using st1 runj by simp
  have inside1: "within xs ?M (Suc j) C (window i0 n)"
    by (rule within_step[OF st1 run_ok_window[OF ok] inside])
  have time: "Suc j \<le> 2 * Suc m" using jle by simp
  have out1: "oout C' = oout C @ ys" using out by simp
  show ?case
    by (intro exI[of _ "Suc j"] exI[of _ C'] conjI time run1 halt out1 inside1)
next
  case (emit p q s r d m ys)
  let ?M = "front_machine i0 code p q0"
  have ok: "run_ok i0 p q s n C" using emit.prems .
  let ?C1 = "(| ost = Run r, oip = oip C, ohd = ohd C, ocell = ocell C,
              oout = oout C @ [d] |)"
  have st1: "ostep xs ?M C = Some ?C1"
    by (simp add: emit_step_ok(1)[OF ok emit.hyps(1)])
  have ok1: "run_ok i0 p r s n ?C1"
    by (simp add: emit_step_ok(2)[OF ok emit.hyps(1)])
  obtain j C' where jle: "j \<le> 2 * m" and runj: "orun xs ?M j ?C1 = Some C'"
    and halt: "ostep xs ?M C' = None" and out: "oout C' = oout ?C1 @ ys"
    and inside: "within xs ?M j ?C1 (window i0 n)"
    using emit.IH[OF ok1] by auto
  have run1: "orun xs ?M (Suc j) C = Some C'" using st1 runj by simp
  have inside1: "within xs ?M (Suc j) C (window i0 n)"
    by (rule within_step[OF st1 run_ok_window[OF ok] inside])
  have time: "Suc j \<le> 2 * Suc m" using jle by simp
  have out1: "oout C' = oout C @ (d # ys)" using out by simp
  show ?case
    by (intro exI[of _ "Suc j"] exI[of _ C'] conjI time run1 halt out1 inside1)
next
  case (pop p q s r i a zs m ys)
  let ?M = "front_machine i0 code p q0"
  have ok: "run_ok i0 p q s n C" using pop.prems .
  let ?C1 = "(| ost = Run r, oip = oip C,
              ohd = (\<lambda>k. if k = i then ohd C k + 1 else ohd C k),
              ocell = ocell C, oout = oout C |)"
  have ost: "ost C = Run q" using ok unfolding run_ok_def by blast
  have hd: "(\<lambda>k. ocell C k (ohd C k)) = peek s" by (rule run_ok_heads[OF ok])
  have acth: "p q (\<lambda>k. ocell C k (ohd C k)) = Pop r i" by (simp only: hd pop.hyps(1))
  have st1: "ostep xs ?M C = Some ?C1"
  proof (rule Run_pop)
    show "ost C = Run q" by (rule ost)
    show "p q (\<lambda>k. ocell C k (ohd C k)) = Pop r i" by (rule acth)
  qed
  have ok1: "run_ok i0 p r (s(i := zs)) n ?C1"
    by (rule run_ok_pop[OF ok pop.hyps(2)])
  obtain j C' where jle: "j \<le> 2 * m" and runj: "orun xs ?M j ?C1 = Some C'"
    and halt: "ostep xs ?M C' = None" and out: "oout C' = oout ?C1 @ ys"
    and inside: "within xs ?M j ?C1 (window i0 n)"
    using pop.IH[OF ok1] by auto
  have run1: "orun xs ?M (Suc j) C = Some C'" using st1 runj by simp
  have inside1: "within xs ?M (Suc j) C (window i0 n)"
    by (rule within_step[OF st1 run_ok_window[OF ok] inside])
  have time: "Suc j \<le> 2 * Suc m" using jle by simp
  have out1: "oout C' = oout C @ ys" using out by simp
  show ?case
    by (intro exI[of _ "Suc j"] exI[of _ C'] conjI time run1 halt out1 inside1)
next
  case (push p q s r j a m ys)
  let ?M = "front_machine i0 code p q0"
  have ok: "run_ok i0 p q s n C" using push.prems .
  let ?C1 = "(| ost = WriteState r j a, oip = oip C,
             ohd = (\<lambda>k. if k = j then ohd C k - 1 else ohd C k),
             ocell = ocell C, oout = oout C |)"
  let ?C2 = "(| ost = Run r, oip = oip ?C1, ohd = ohd ?C1,
             ocell = (\<lambda>k l. if k = j \<and> l = ohd ?C1 j then Some a else ocell ?C1 k l),
             oout = oout ?C1 |)"
  have ost: "ost C = Run q" using ok unfolding run_ok_def by blast
  have hd: "(\<lambda>k. ocell C k (ohd C k)) = peek s" by (rule run_ok_heads[OF ok])
  have acth: "p q (\<lambda>k. ocell C k (ohd C k)) = Push r j a" by (simp only: hd push.hyps(1))
  have st1: "ostep xs ?M C = Some ?C1"
  proof (rule Run_push)
    show "ost C = Run q" by (rule ost)
    show "p q (\<lambda>k. ocell C k (ohd C k)) = Push r j a" by (rule acth)
  qed
  have wok: "write_ok i0 p r j a s n ?C1"
    by (rule run_ok_push[OF ok push.hyps(1) push.hyps(2)])
  have ost1: "ost ?C1 = WriteState r j a" by simp
  have st2: "ostep xs ?M ?C1 = Some ?C2"
  proof (rule Write_step)
    show "ost ?C1 = WriteState r j a" by (rule ost1)
  qed
  have oip1: "oip ?C1 = 0" using wok unfolding write_ok_def by blast
  have ok2: "run_ok i0 p r (s(j := a # s j)) n ?C2"
    using write_ok_to_run[OF wok] oip1 by (simp only:)
  obtain k C' where kle: "k \<le> 2 * m" and runk: "orun xs ?M k ?C2 = Some C'"
    and halt: "ostep xs ?M C' = None" and out: "oout C' = oout ?C2 @ ys"
    and inside: "within xs ?M k ?C2 (window i0 n)"
    using push.IH[OF ok2] by auto
  have run1: "orun xs ?M (Suc (Suc k)) C = Some C'"
    by (simp only: orun.simps st1 st2 option.case runk)
  have inside1: "within xs ?M (Suc (Suc k)) C (window i0 n)"
    by (rule within_step[OF st1 run_ok_window[OF ok]
          within_step[OF st2 write_ok_window[OF wok] inside]])
  have time: "Suc (Suc k) \<le> 2 * Suc m" using kle by simp
  have out1: "oout C' = oout C @ ys" using out by simp
  show ?case
    by (intro exI[of _ "Suc (Suc k)"] exI[of _ C'] conjI time run1 halt out1 inside1)
qed

lemma orun_append:
  assumes a: "orun xs M i C = Some C1" and b: "orun xs M j C1 = Some C2"
  shows "orun xs M (i + j) C = Some C2"
proof -
  have h: "orun xs M (i + j) C =
      (case orun xs M i C of None \<Rightarrow> None | Some D \<Rightarrow> orun xs M j D)"
    by (rule orun_add)
  have eq: "orun xs M (i + j) C = orun xs M j C1" by (simp add: h a)
  show ?thesis using eq b by simp
qed

lemma copy_cell_tail:
  "tail_rep None Some (map code xs) (1 - int (length xs))
     (copy_cell (length xs - 1) xs code)"
proof -
  have P: "\<forall>k::nat. copy_cell (length xs - 1) xs code (1 - int (length xs) + int k) =
      (if k < length xs then Some (code (xs ! k)) else None)"
  proof
    fix k :: nat
    let ?n = "length xs"
    have goal_k: "copy_cell (?n - 1) xs code (1 - int ?n + int k) =
        (if k < ?n then Some (code (xs ! k)) else None)"
    proof (cases "k < ?n")
      case True
      have qle: "nat (- (1 - int ?n + int k)) = ?n - 1 - k"
      proof -
        have "1 - int ?n + int k = - int (?n - 1 - k)"
          using True by simp
        then show ?thesis by simp
      qed
      have ineq: "-(int (?n - 1)) \<le> 1 - int ?n + int k" using True by simp
      have le0: "1 - int ?n + int k \<le> 0" using True by simp
      have gt: "- int ?n < 1 - int ?n + int k" using True by simp
      have idx: "nat (int ?n - 1 + (1 - int ?n + int k)) = k" using True by simp
      show ?thesis using True qle ineq le0 gt idx by (simp add: copy_cell_def)
    next
      case False
      have nle: "\<not> (1 - int ?n + int k \<le> 0)"
      proof -
        have "int ?n \<le> int k" using False by simp
        then show ?thesis by linarith
      qed
      show ?thesis using False nle by (simp add: copy_cell_def)
    qed
    from goal_k show "copy_cell (length xs - 1) xs code (1 - int (length xs) + int k) =
        (if k < length xs then Some (code (xs ! k)) else None)"
      by simp
  qed
  have P2: "\<forall>k::nat. copy_cell (length xs - 1) xs code (1 - int (length xs) + int k) =
      (if k < length (map code xs) then Some (map code xs ! k) else None)"
  proof
    fix k
    show "copy_cell (length xs - 1) xs code (1 - int (length xs) + int k) =
        (if k < length (map code xs) then Some (map code xs ! k) else None)"
      using P[rule_format, of k] by simp
  qed
  show ?thesis
    unfolding tail_rep_def
    by (rule P2)
qed


lemma copy_cell_tail_Suc:
  "tail_rep None Some (map code xs) (1 - int (length xs))
     (copy_cell (length xs - Suc 0) xs code)"
proof -
  have eq: "(Suc 0::nat) = 1" by simp
  show ?thesis unfolding eq by (rule copy_cell_tail)
qed

lemma tail_rep_empty [simp]: "tail_rep z c [] t (\<lambda>_. z)"
  by (simp add: tail_rep_def)

definition copy_result where
  "copy_result i0 code xs q0 = (| ost = Run q0, oip = 0,
    ohd = (\<lambda>i. if i = i0 then 1 - int (length xs) else 0),
    ocell = (\<lambda>i k. if i = i0 then copy_cell (length xs - 1) xs code k else None),
    oout = [] |)"

lemma copy_phase_run:
  assumes K: "3 \<le> K"
  shows "orun xs (front_machine i0 code p q0) (2 * length xs + 3) (ostart Seek None) =
      Some (copy_result i0 code xs q0)"
    "run_ok i0 p q0 (raw i0 (map code xs)) (K * (length xs + 1) - 2)
      (copy_result i0 code xs q0)"
proof -
  let ?M = "front_machine i0 code p q0"
  let ?n = "length xs"
  let ?B = "K * (?n + 1) - 2"
  let ?Cr = "copy_result i0 code xs q0"
  have run_copy: "orun xs ?M (2 * ?n + 3) (ostart Seek None) = Some ?Cr"
  proof (cases "?n = 0")
    case True
    have xs0: "xs = []" using True by simp
    let ?Ch = "(| ost = Check, oip = ?n, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
    have se: "orun xs ?M (Suc (Suc (length xs))) (ostart Seek None) = Some ?Ch"
      by (rule seek_end[of xs i0 code p q0])
    have eqn: "2 = Suc (Suc (length xs))" using True by simp
    have ab: "orun xs ?M 2 (ostart Seek None) = Some ?Ch"
      by (subst eqn) (rule se)
    have ostep: "ostep xs ?M ?Ch = Some ?Cr"
      by (simp add: xs0 front_machine_def ostep_def copy_result_def copy_cell_def
          fun_eq_iff split: if_splits)
    have bc: "orun xs ?M 1 ?Ch = Some ?Cr" using ostep by (simp add: orun.simps)
    have got: "orun xs ?M (2 + 1) (ostart Seek None) = Some ?Cr"
      using orun_append[OF ab bc] by simp
    show ?thesis using got True by simp
  next
    case False
    have n1: "1 \<le> ?n" using False by arith
    let ?Ch = "(| ost = Check, oip = ?n, ohd = (\<lambda>_. 0), ocell = (\<lambda>_ _. None), oout = [] |)"
    have ab: "orun xs ?M (Suc (Suc ?n)) (ostart Seek None) = Some ?Ch"
      by (rule seek_end[of xs i0 code p q0])
    have ostep: "ostep xs ?M ?Ch = Some (copy_conf 0 xs code i0)"
      by (rule check_to_copy[OF n1])
    have bc: "orun xs ?M 1 ?Ch = Some (copy_conf 0 xs code i0)" using ostep by (simp add: orun.simps)
    have abc: "orun xs ?M (Suc (Suc ?n) + 1) (ostart Seek None) = Some (copy_conf 0 xs code i0)"
      using orun_append[OF ab bc] .
    have rle: "?n - 1 \<le> ?n - 1" by simp
    have cd: "orun xs ?M (?n - 1) (copy_conf 0 xs code i0) = Some (copy_conf (?n - 1) xs code i0)"
      by (rule copy_iter[OF n1 rle])
    have abcd: "orun xs ?M ((Suc (Suc ?n) + 1) + (?n - 1)) (ostart Seek None) =
        Some (copy_conf (?n - 1) xs code i0)"
      using orun_append[OF abc cd] .
    let ?Cc = "copy_conf (?n - 1) xs code i0"
    have scan: "scan xs (oip ?Cc) = LeftEnd"
      using n1 by (simp add: copy_conf_def scan_def)
    have ostc: "ost ?Cc = Copy" by simp
    have idx: "int (?n - 1) = int ?n - 1" using n1 by simp
    have st_raw: "ostep xs ?M ?Cc = Some (| ost = Run q0, oip = oip ?Cc,
        ohd = (\<lambda>k. if k = i0 then ohd ?Cc k + 1 else ohd ?Cc k),
        ocell = ocell ?Cc, oout = oout ?Cc |)"
      by (simp add: front_machine_def ostep_def copy_conf_def fun_eq_iff split: if_splits)
    have arith_eq: "- int (?n - Suc 0) = 1 - int ?n" using n1 by simp
    have arith_eq1: "- int (?n - 1) = 1 - int ?n" using n1 by simp
    have raw_eq: "(| ost = Run q0, oip = oip ?Cc,
        ohd = (\<lambda>k. if k = i0 then ohd ?Cc k + 1 else ohd ?Cc k),
        ocell = ocell ?Cc, oout = oout ?Cc |) = ?Cr"
      by (simp add: copy_result_def copy_conf_def idx arith_eq fun_eq_iff)
    have step: "ostep xs ?M ?Cc = Some ?Cr"
      by (simp add: front_machine_def ostep_def copy_result_def copy_conf_def
          fun_eq_iff arith_eq arith_eq1 idx split: if_splits)
    have de: "orun xs ?M 1 ?Cc = Some ?Cr" using step by (simp add: orun.simps)
    have got: "orun xs ?M (((Suc (Suc ?n) + 1) + (?n - 1)) + 1) (ostart Seek None) = Some ?Cr"
      using orun_append[OF abcd de] .
    have eqtot: "((Suc (Suc ?n) + 1) + (?n - 1)) + 1 = 2 * ?n + 3" using n1 by arith
    have revtot: "(2 * ?n + 3) = ((Suc (Suc ?n) + 1) + (?n - 1)) + 1"
      using eqtot by simp
    have got2: "orun xs ?M (2 * ?n + 3) (ostart Seek None) = Some ?Cr"
    proof (subst revtot)
      show "orun xs ?M (((Suc (Suc ?n) + 1) + (?n - 1)) + 1) (ostart Seek None) = Some ?Cr"
        by (rule got)
    qed
    show ?thesis by (rule got2)
  qed
  show "orun xs ?M (2 * ?n + 3) (ostart Seek None) = Some ?Cr" by (rule run_copy)
  have le1: "3 * (?n + 1) \<le> K * (?n + 1)" using K by (rule mult_le_mono1)
  have nB: "?n \<le> ?B" using le1 by arith
  have Bpos: "0 \<le> ?B" using K by arith
  show "run_ok i0 p q0 (raw i0 (map code xs)) ?B ?Cr"
    using nB Bpos
    unfolding run_ok_def copy_result_def fits_def raw_def
    by (auto simp: stack_at_def stack_base_same stack_base_other copy_cell_tail
        copy_cell_tail_Suc length_map split: if_splits)
qed
end
