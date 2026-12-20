theory Block_Decode
imports Block_Code Event_Decode
begin

section \<open>Executable recovery of the entire block configuration\<close>

text \<open>Readers return the previously unread suffix of the word together
with the value just consumed. The inverse laws allow arbitrary following
fields. Only encodings produced by the machine are used in the simulation.
Other words have total default interpretations.\<close>

primrec read_field_acc :: "bword \<Rightarrow> (bcell \<Rightarrow> 'a) \<Rightarrow> 'a list
                            \<Rightarrow> 'a list \<times> bword" where
 "read_field_acc [] f acc = (rev acc,[])"
| "read_field_acc (z#zs) f acc =
    (case z of None \<Rightarrow> (rev acc,zs) | Some c \<Rightarrow> read_field_acc zs f (f c#acc))"

definition read_fieldB where "read_fieldB f w = read_field_acc w f []"

lemma read_field_prefix:
 assumes inv: "\<And>x. f (g x) = x"
 shows "read_fieldB f (fieldB g xs @ rest) = (xs,rest)"
proof -
 have aux: "read_field_acc (fieldB g xs @ rest) f acc = (rev acc @ xs,rest)" for acc
   unfolding fieldB_def by (induction xs arbitrary: acc) (simp_all add: inv)
 show ?thesis by (simp add: read_fieldB_def aux)
qed

definition get_glyph where "get_glyph c = (case c of GlyphC x \<Rightarrow> x | _ \<Rightarrow> 0)"
definition get_block where "get_block c = (case c of BlockC x \<Rightarrow> x | _ \<Rightarrow> Inr None)"
definition get_ref where "get_ref c = (case c of DataC x \<Rightarrow> x | _ \<Rightarrow> None)"

lemma read_glyph_field [simp]:
 "read_fieldB get_glyph (fieldB GlyphC xs @ rest) = (xs,rest)"
 by (rule read_field_prefix) (simp add: get_glyph_def)
lemma read_block_field [simp]:
 "read_fieldB get_block (fieldB BlockC xs @ rest) = (xs,rest)"
 by (rule read_field_prefix) (simp add: get_block_def)
lemma read_ref_field [simp]:
 "read_fieldB get_ref (fieldB DataC xs @ rest) = (xs,rest)"
 by (rule read_field_prefix) (simp add: get_ref_def)

primrec read_unary_acc :: "bword \<Rightarrow> nat \<Rightarrow> nat \<times> bword" where
 "read_unary_acc [] k = (k,[])"
| "read_unary_acc (z#zs) k =
   (case z of None \<Rightarrow> (k,zs) | Some c \<Rightarrow> read_unary_acc zs (Suc k))"

lemma read_unary_prefix [simp]:
 "read_unary_acc (unaryB n @ rest) k = (n+k,rest)"
 unfolding unaryB_def by (induction n arbitrary: k) simp_all

definition read_lineB :: "bword \<Rightarrow> line option \<times> bword" where
 "read_lineB w =
    (case w of Some DotC#zs \<Rightarrow>
       (let (n,u) = read_unary_acc zs 0;
            (xs,v) = read_fieldB get_glyph u
        in (Some (Line n xs),v))
     | _ \<Rightarrow> (None,tl w))"

lemma read_line_empty [simp]: "read_lineB (None#rest) = (None,rest)"
 by (simp add: read_lineB_def)

lemma read_line_prefix [simp]:
 "read_lineB (line_code fl @ rest) = (fl,rest)"
proof (cases fl)
 case None
 then show ?thesis by (simp add: read_lineB_def)
next
 case (Some l)
 then show ?thesis by (cases l) (simp add: read_lineB_def)
qed

section \<open>Suspended siblings and their pending lists\<close>

definition restore_siblings :: "(nat option \<times> bool \<times> bool \<times> bool)
                               \<Rightarrow> block list \<Rightarrow> siblings" where
 "restore_siblings f bs = (case f of (marker,seen,sep,wasGap) \<Rightarrow>
    (case (marker,bs) of (Some d,Listing k tight items#xs) \<Rightarrow>
           Siblings xs (Some (Batch d k tight (rev items))) seen sep wasGap
     | _ \<Rightarrow> Siblings bs None seen sep wasGap))"

lemma restore_siblings_flush [simp]: "restore_siblings (flagsB s) (flushB s) = s"
proof (cases s)
 case (Siblings ds p seen sep wasGap)
 show ?thesis
 proof (cases p)
  case None
  with Siblings show ?thesis by (simp add: restore_siblings_def flagsB_def flushB_def)
 next
  case (Some a)
  with Siblings show ?thesis by (cases a) (simp add: restore_siblings_def flagsB_def flushB_def)
 qed
qed

definition read_siblingsB :: "bword \<Rightarrow> siblings \<times> bword" where
 "read_siblingsB w =
   (case w of Some (FlagC f)#zs \<Rightarrow>
     (let (bs,u) = read_fieldB get_block zs in (restore_siblings f (unpack_blocks bs),u))
    | _ \<Rightarrow> (emptyB,[]))"

lemma read_siblings_prefix [simp]:
 "read_siblingsB (siblings_code s @ rest) = (s,rest)"
 by (simp add: read_siblingsB_def siblings_code_def)

section \<open>Rows and stack frames\<close>

text \<open>The outer loops take at most the length of their input word:
every row and every frame begins with a dedicated cell. Their accumulators
hold only the values already decoded.\<close>

primrec read_rows_acc :: "nat \<Rightarrow> bword \<Rightarrow> linesCM \<Rightarrow> linesCM \<times> bword" where
 "read_rows_acc 0 w acc = (rev acc,tl w)"
| "read_rows_acc (Suc n) w acc =
    (case w of Some DotC#zs \<Rightarrow>
       (let (x,u) = read_fieldB get_glyph zs in read_rows_acc n u (x#acc))
     | _ \<Rightarrow> (rev acc,tl w))"

lemma read_rows_prefix:
 assumes "length rows \<le> n"
 shows "read_rows_acc n (rows_code rows @ rest) acc = (rev acc @ rows,rest)"
 using assms
proof (induction rows arbitrary: n acc)
 case Nil
 show ?case by (cases n) simp_all
next
 case (Cons x xs)
 obtain m where m: "n = Suc m" using Cons.prems by (cases n) auto
 have le: "length xs \<le> m" using Cons.prems m by simp
 show ?case by (simp add: m Cons.IH[OF le])
qed

lemma rows_min_size: "length rows \<le> length (rows_code rows)"
 by (induction rows) simp_all

definition read_rowsB where "read_rowsB w = read_rows_acc (length w) w []"

lemma read_rows_code [simp]:
 "read_rowsB (rows_code rows @ rest) = (rows,rest)"
proof -
 have le: "length rows \<le> length (rows_code rows @ rest)"
    using rows_min_size[of rows] by simp
 show ?thesis unfolding read_rowsB_def by (subst read_rows_prefix[OF le]) simp
qed

definition read_cursorB :: "bword \<Rightarrow> cursorB \<times> bword" where
 "read_cursorB w =
    (let (s,u) = read_siblingsB w;
         (ds,v) = read_fieldB get_ref u;
         (rows,z) = read_rowsB v
     in (Cursor s (unpack_refs ds) rows,z))"

lemma read_cursor_prefix [simp]: "read_cursorB (cursor_code c @ rest) = (c,rest)"
 by (cases c) (simp add: read_cursorB_def)

primrec read_slots_acc :: "nat \<Rightarrow> bword \<Rightarrow> block_slot list \<Rightarrow> block_slot list" where
 "read_slots_acc 0 w acc = rev acc"
| "read_slots_acc (Suc n) w acc =
   (case w of
      Some (RetC None)#zs \<Rightarrow> read_slots_acc n zs (Spent#acc)
    | Some (RetC (Some r))#zs \<Rightarrow>
       (let (s,u) = read_siblingsB zs in read_slots_acc n u (Saved r s#acc))
    | _ \<Rightarrow> rev acc)"

lemma read_slots_prefix:
 assumes "length ks \<le> n"
 shows "read_slots_acc n (slots_code ks @ rest) acc = rev acc @ ks"
 using assms
proof (induction ks arbitrary: n acc)
 case Nil
 show ?case by (cases n) simp_all
next
 case (Cons k ks)
 obtain m where m: "n = Suc m" using Cons.prems by (cases n) auto
 have le: "length ks \<le> m" using Cons.prems m by simp
 show ?case by (cases k) (simp_all add: m Cons.IH[OF le])
qed

lemma slots_min_size: "length ks \<le> length (slots_code ks)"
proof (induction ks)
 case Nil
 then show ?case by simp
next
 case (Cons k ks)
 then show ?case by (cases k) simp_all
qed

definition read_slotsB where "read_slotsB w = read_slots_acc (length w) w []"

lemma read_slots_code [simp]: "read_slotsB (slots_code ks @ rest) = ks"
proof -
 have le: "length ks \<le> length (slots_code ks @ rest)"
   using slots_min_size[of ks] by simp
 show ?thesis unfolding read_slotsB_def by (subst read_slots_prefix[OF le]) simp
qed

section \<open>Block machine inverse\<close>

definition unpack_machine :: "bword \<Rightarrow> block_machine" where
 "unpack_machine w =
    (case w of Some (ModeC mode)#zs \<Rightarrow>
      (let (n,u) = read_unary_acc zs 0;
           (fl,v) = read_lineB u;
           (c,z) = read_cursorB v;
           ks = read_slotsB z
       in case mode of None \<Rightarrow> YieldB n c ks | Some e \<Rightarrow> InvokeB n fl e c ks)
     | _ \<Rightarrow> YieldB 0 (Cursor emptyB [] []) [])"

theorem unpack_machine_code [simp]: "unpack_machine (machine_code s) = s"
 by (cases s) (simp_all add: machine_code_def unpack_machine_def Let_def)

end
