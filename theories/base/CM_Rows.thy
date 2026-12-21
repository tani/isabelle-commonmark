theory CM_Rows
  imports "HOL-Library.Code_Target_Nat"
begin

section \<open>Pinned lexical rows\<close>

text \<open>The fixed Unicode and entity rows of @{text "cli/Unicode.txt"} are turned into
  balanced literal search trees when this theory is loaded.  The ML generator below reads the
  tracked fixture once, checks its SHA-1 digest against the pinned value (the fixture's SHA-256
  is @{text "00feae6c8a285993ae28db7f8cd0eb6865cf25c415e603c7f7a0c5d442d2285e"}) and defines the
  constants @{text rows_0}, @{text rows_1}, @{text rows_2}, @{text rows_3}; the resulting
  constants are plain literal data, so exported programs perform no parsing.

  Row format (one row per line, fields separated by single spaces):
  @{text "group lo hi v1 ... vn"}.  A row of group @{text g} binds every key @{text k} with
  @{text "lo \<le> k \<le> hi"} (inclusive) to the value list @{text "[v1, ..., vn]"}.
  \<^item> group 0: Unicode whitespace ranges (no values);
  \<^item> group 1: ASCII-punctuation and Unicode punctuation/symbol ranges (no values);
  \<^item> group 2: full case-fold expansions of a scalar (one to three scalars);
  \<^item> group 3: HTML named entities; the key is the packed entity name and the values are the
    one or two replacement scalars.\<close>

subsection \<open>Search trees over inclusive ranges\<close>

datatype rtree = RLeaf | RNode rtree nat nat "nat list" rtree

primrec rt_lookup :: "rtree \<Rightarrow> nat \<Rightarrow> nat list option" where
  "rt_lookup RLeaf k = None"
| "rt_lookup (RNode l lo hi vs r) k =
    (if k < lo then rt_lookup l k else if hi < k then rt_lookup r k else Some vs)"

primrec rt_rows :: "rtree \<Rightarrow> (nat \<times> nat \<times> nat list) list" where
  "rt_rows RLeaf = []"
| "rt_rows (RNode l lo hi vs r) = rt_rows l @ (lo, hi, vs) # rt_rows r"

primrec rt_size :: "rtree \<Rightarrow> nat" where
  "rt_size RLeaf = 0"
| "rt_size (RNode l lo hi vs r) = rt_size l + 1 + rt_size r"

fun lt_opt :: "nat \<Rightarrow> nat option \<Rightarrow> bool" where
  "lt_opt x None = True"
| "lt_opt x (Some n) = (x < n)"

text \<open>Linear shape invariant: rows are non-empty ranges, strictly increasing and disjoint.\<close>

primrec rt_ok :: "rtree \<Rightarrow> nat \<Rightarrow> nat option \<Rightarrow> bool" where
  "rt_ok RLeaf a b = True"
| "rt_ok (RNode l lo hi vs r) a b =
    (a \<le> lo \<and> lo \<le> hi \<and> lt_opt hi b \<and> rt_ok l a (Some lo) \<and> rt_ok r (Suc hi) b)"

definition rt_valid :: "rtree \<Rightarrow> bool" where
  "rt_valid t = rt_ok t 0 None"

lemma rt_size_length: "rt_size t = length (rt_rows t)"
  by (induction t) simp_all

lemma rt_ok_rows:
  "rt_ok t a b \<Longrightarrow> (lo, hi, vs) \<in> set (rt_rows t) \<Longrightarrow> a \<le> lo \<and> lo \<le> hi \<and> lt_opt hi b"
proof (induction t arbitrary: a b)
  case RLeaf
  then show ?case by simp
next
  case (RNode l lo' hi' vs' r)
  from RNode.prems(1) have okl: "rt_ok l a (Some lo')" and okr: "rt_ok r (Suc hi') b"
    and h: "a \<le> lo'" "lo' \<le> hi'" "lt_opt hi' b" by simp_all
  from RNode.prems(2) have "(lo, hi, vs) \<in> set (rt_rows l) \<or> (lo, hi, vs) = (lo', hi', vs')
      \<or> (lo, hi, vs) \<in> set (rt_rows r)" by auto
  then show ?case
  proof (elim disjE)
    assume "(lo, hi, vs) \<in> set (rt_rows l)"
    from RNode.IH(1)[OF okl this] have "a \<le> lo" "lo \<le> hi" "hi < lo'" by simp_all
    with h show ?thesis by (cases b) auto
  next
    assume "(lo, hi, vs) = (lo', hi', vs')"
    with h show ?thesis by simp
  next
    assume "(lo, hi, vs) \<in> set (rt_rows r)"
    from RNode.IH(2)[OF okr this] have "Suc hi' \<le> lo" "lo \<le> hi" "lt_opt hi b" by simp_all
    with h show ?thesis by simp
  qed
qed

lemma rt_lookup_Some:
  assumes "rt_ok t a b"
  shows "rt_lookup t k = Some vs \<longleftrightarrow>
    (\<exists>lo hi. (lo, hi, vs) \<in> set (rt_rows t) \<and> lo \<le> k \<and> k \<le> hi)"
  using assms
proof (induction t arbitrary: a b)
  case RLeaf
  then show ?case by simp
next
  case (RNode l lo hi vs' r)
  note ok = RNode.prems
  have okl: "rt_ok l a (Some lo)" and okr: "rt_ok r (Suc hi) b" and lh: "lo \<le> hi"
    using ok by simp_all
  show ?case
  proof (cases "k < lo")
    case True
    have "\<And>lo' hi'. (lo', hi', vs) \<in> set (rt_rows r) \<Longrightarrow> \<not> (lo' \<le> k \<and> k \<le> hi')"
      using rt_ok_rows[OF okr] True lh by force
    with True RNode.IH(1)[OF okl] show ?thesis by auto
  next
    case False
    note ge = False
    show ?thesis
    proof (cases "hi < k")
      case True
      have "\<And>lo' hi'. (lo', hi', vs) \<in> set (rt_rows l) \<Longrightarrow> \<not> (lo' \<le> k \<and> k \<le> hi')"
        using rt_ok_rows[OF okl] True lh by force
      with True ge RNode.IH(2)[OF okr] show ?thesis by auto
    next
      case False
      with ge have in_node: "lo \<le> k" "k \<le> hi" by simp_all
      have l_none: "\<And>lo' hi'. (lo', hi', vs) \<in> set (rt_rows l) \<Longrightarrow> \<not> (lo' \<le> k \<and> k \<le> hi')"
        using rt_ok_rows[OF okl] in_node by force
      have r_none: "\<And>lo' hi'. (lo', hi', vs) \<in> set (rt_rows r) \<Longrightarrow> \<not> (lo' \<le> k \<and> k \<le> hi')"
        using rt_ok_rows[OF okr] in_node by force
      show ?thesis using ge False l_none r_none in_node by auto
    qed
  qed
qed

lemma rt_lookup_None:
  assumes "rt_ok t a b"
  shows "rt_lookup t k = None \<longleftrightarrow>
    (\<nexists>lo hi vs. (lo, hi, vs) \<in> set (rt_rows t) \<and> lo \<le> k \<and> k \<le> hi)"
proof
  assume none: "rt_lookup t k = None"
  show "\<nexists>lo hi vs. (lo, hi, vs) \<in> set (rt_rows t) \<and> lo \<le> k \<and> k \<le> hi"
  proof
    assume "\<exists>lo hi vs. (lo, hi, vs) \<in> set (rt_rows t) \<and> lo \<le> k \<and> k \<le> hi"
    then obtain lo hi vs where "(lo, hi, vs) \<in> set (rt_rows t)" "lo \<le> k" "k \<le> hi" by blast
    with rt_lookup_Some[OF assms, of k vs] none show False by auto
  qed
next
  assume no_row: "\<nexists>lo hi vs. (lo, hi, vs) \<in> set (rt_rows t) \<and> lo \<le> k \<and> k \<le> hi"
  show "rt_lookup t k = None"
  proof (cases "rt_lookup t k")
    case None
    then show ?thesis .
  next
    case (Some vs)
    with rt_lookup_Some[OF assms, of k vs] no_row show ?thesis by blast
  qed
qed

subsection \<open>Generated data\<close>

text \<open>The generator splits each group into sorted rows and builds a balanced tree whose lower
  subtrees (at most 64 rows) are separate constants.  This keeps individual definitions, kernel
  terms and generated Scala methods small.\<close>

external_file "../../cli/Unicode.txt"

ML \<open>
structure CM_Rows_Gen =
struct
  val digest = "09268c25d6a0503b009d580c006e96a8ad72634f"  (* SHA-1 of cli/Unicode.txt *)
  val chunk = 64

  fun parse_nat s =
    (case Int.fromString s of
      SOME n => if n >= 0 andalso forall Symbol.is_ascii_digit (raw_explode s) then n
                else error ("CM_Rows: bad number " ^ quote s)
    | NONE => error ("CM_Rows: bad number " ^ quote s))

  (* rows of one group: (lo, hi, values), sorted by lo, checked disjoint and non-empty *)
  fun read_rows path =
    let
      val text = File.read path
      val _ = if SHA1.rep (SHA1.digest text) = digest then ()
              else error "CM_Rows: cli/Unicode.txt does not match the pinned digest"
      val lines = filter_out (fn l => l = "") (split_lines text)
      fun row line =
        (case map parse_nat (space_explode " " line) of
          g :: lo :: hi :: vs =>
            if g > 3 orelse lo > hi orelse (g <= 1 andalso not (null vs))
               orelse (g >= 2 andalso null vs)
            then error ("CM_Rows: malformed row " ^ quote line)
            else (g, (lo, hi, vs))
        | _ => error ("CM_Rows: malformed row " ^ quote line))
      val all = map row lines
      fun group g =
        let
          val rows = sort (fn ((lo1, _, _), (lo2, _, _)) => int_ord (lo1, lo2))
            (map snd (filter (fn (g', _) => g' = g) all))
          fun disjoint ((_, hi, _) :: (rest as ((lo, _, _) :: _))) =
                if hi < lo then disjoint rest else error "CM_Rows: overlapping rows"
            | disjoint _ = ()
          val _ = disjoint rows
        in rows end
    in map group [0, 1, 2, 3] end

  fun nat n = HOLogic.mk_number HOLogic.natT n

  fun node l (lo, hi, vs) r =
    \<^Const>\<open>RNode for l \<open>nat lo\<close> \<open>nat hi\<close>
      \<open>HOLogic.mk_list HOLogic.natT (map nat vs)\<close> r\<close>

  fun define name rhs lthy =
    let
      val code = Attrib.check_src lthy (Token.make_src ("code", Position.none) [])
      val ((c, _), lthy') =
        Local_Theory.define
          ((Binding.name name, NoSyn), ((Binding.name (name ^ "_def"), [code]), rhs)) lthy
    in (c, lthy') end

  fun build g rows lthy =
    let
      val rows = Vector.fromList rows
      val get = fn i => Vector.sub (rows, i)
      val counter = Unsynchronized.ref 0
      fun lit i j =
        if i >= j then \<^Const>\<open>RLeaf\<close>
        else
          let val m = (i + j) div 2
          in node (lit i m) (get m) (lit (m + 1) j) end
      fun go i j lthy =
        if i >= j then (\<^Const>\<open>RLeaf\<close>, lthy)
        else if j - i <= chunk then
          let
            val n = !counter
            val _ = counter := n + 1
          in define ("rows_" ^ string_of_int g ^ "_chunk_" ^ string_of_int n) (lit i j) lthy end
        else
          let
            val m = (i + j) div 2
            val (l, lthy1) = go i m lthy
            val (r, lthy2) = go (m + 1) j lthy1
          in (node l (get m) r, lthy2) end
    in go 0 (Vector.length rows) lthy end

  fun generate lthy =
    let
      val thy = Proof_Context.theory_of lthy
      val path = Path.append (Resources.master_directory thy) (Path.explode "../../cli/Unicode.txt")
      val groups = read_rows path
      fun one (g, rows) lthy =
        let val (t, lthy1) = build g rows lthy
        in #2 (define ("rows_" ^ string_of_int g) t lthy1) end
    in fold one (map_index I groups) lthy end
end
\<close>

local_setup \<open>CM_Rows_Gen.generate\<close>

subsection \<open>Interface\<close>

definition row_table :: "nat \<Rightarrow> rtree" where
  "row_table g =
    (if g = 0 then rows_0 else if g = 1 then rows_1 else if g = 2 then rows_2
     else if g = 3 then rows_3 else RLeaf)"

definition row_lookup :: "nat \<Rightarrow> nat \<Rightarrow> nat list option" where
  "row_lookup g k = rt_lookup (row_table g) k"

text \<open>Specification of the lookup for a valid table (the generator rejects overlapping or empty
  ranges when the fixture is read): a key is found exactly when some row range contains it, and
  then yields that row's values.  Groups above 3 are empty.\<close>

lemma row_lookup_Some:
  assumes "rt_valid (row_table g)"
  shows "row_lookup g k = Some vs \<longleftrightarrow>
    (\<exists>lo hi. (lo, hi, vs) \<in> set (rt_rows (row_table g)) \<and> lo \<le> k \<and> k \<le> hi)"
  using rt_lookup_Some[of "row_table g" 0 None k vs] assms
  by (simp add: row_lookup_def rt_valid_def)

lemma row_lookup_None:
  assumes "rt_valid (row_table g)"
  shows "row_lookup g k = None \<longleftrightarrow>
    (\<nexists>lo hi vs. (lo, hi, vs) \<in> set (rt_rows (row_table g)) \<and> lo \<le> k \<and> k \<le> hi)"
  using rt_lookup_None[of "row_table g" 0 None k] assms
  by (simp add: row_lookup_def rt_valid_def)

lemma row_lookup_group_out_of_range: "3 < g \<Longrightarrow> row_lookup g k = None"
  by (simp add: row_lookup_def row_table_def)

end
