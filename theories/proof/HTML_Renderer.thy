theory HTML_Renderer
imports Inline_Rules
begin

text \<open>Compile the unresolved document into commands that share the definition tape. The
  trace and capacity arguments separate the output still to be written from the state
  that must fit on the work tape.\<close>

section \<open>Computation of a single output fragment\<close>

text \<open>Implement quotient and remainder for a fixed divisor above one using an
  accumulator. Used in C_dmH.\<close>
lemma C_divmodH:
 assumes "1 < (k::nat)"
 shows "wire \<turnstile>\<^sub>C (\<lambda>(n,a::nat). (a + n div k, n mod k))"
proof -
 let ?s = "\<lambda>(n::nat,a::nat). if n < k then Inl (a,n) else Inr (n-k,Suc a)"
 have c: "wire \<turnstile>\<^sub>C ?s" by wire
 show ?thesis
 proof (rule C_tail_decreasing[OF c])
  fix u :: "nat \<times> nat"
  obtain n a where u: "u=(n,a)" by (cases u)
  have d: "n div k = (if n<k then 0 else (n-k) div k + 1)" using assms by (subst div_if) auto
  have m: "n mod k = (if n<k then n else (n-k) mod k)" using assms by (subst mod_if) auto
  show "(case ?s u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> (case z of (n,a) \<Rightarrow> (a + n div k, n mod k))) =
         (case u of (n,a) \<Rightarrow> (a + n div k, n mod k))"
    using d m by (auto simp: u split: if_splits)
 next
  fix u z assume "?s u = Inr z"
  then show "\<parallel>wire z\<parallel> < \<parallel>wire u\<parallel>"
    using assms by (cases u) (auto simp: column_nat_size split: if_splits)
 qed
qed

text \<open>Initialize the division accumulator to obtain both results for a computed input.
  Used in C_divH.\<close>
lemma C_dmH:
 assumes f: "A \<turnstile>\<^sub>C f"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. ((f s::nat) div k, f s mod k))"
proof (cases "1 < k")
 case True
 show ?thesis using C_comp[OF C_pair[OF f C_const[where a="0::nat"]] C_divmodH[OF True]] by simp
next
 case False
 then have "k=0 \<or> k=1" by arith
 then show ?thesis using C_pair[OF f C_const[where a="0::nat"]] C_pair[OF C_const[where a="0::nat"] f] by auto
qed

text \<open>Select the quotient of constant division for digit extraction. The wire method
  applies this rule to matching goals.\<close>
lemma C_divH [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. (f s::nat) div k)"
 using C_fst[OF C_dmH[where f=f and k=k and A=A]] by simp

text \<open>Select the remainder of constant division for the next digit. The wire method
  applies this rule to matching goals.\<close>
lemma C_modH [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. (f s::nat) mod k)"
 using C_snd[OF C_dmH[where f=f and k=k and A=A]] by simp

text \<open>Build the decimal text used for ordered list starts. The wire method applies this
  rule to matching goals.\<close>
lemma C_decimalH [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. decimal k (f s))"
proof (induction k arbitrary: f)
 case 0 then show ?case unfolding decimal.simps by wire
next
 case (Suc k) show ?case unfolding decimal.simps by (wire Suc.IH Suc.prems)
qed

text \<open>Implement the case distinction that escapes one HTML character. The wire method
  applies this rule to matching goals.\<close>
lemma C_escapeCharH [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. escapeChar (f s))"
 unfolding escapeChar_def by wire

text \<open>Map the character escape program over a string and concatenate its fragments. The
  wire method applies this rule to matching goals.\<close>
lemma C_escapeHTMLH [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. escapeHTML (f s))"
 unfolding escapeHTML_def by wire

text \<open>Compute the bytes of a code point for percent encoding. The wire method applies
  this rule to matching goals.\<close>
lemma C_utfH [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. utf (f s))"
 unfolding utf_def by wire

text \<open>Select a hexadecimal character from a bounded digit value. The wire method applies
  this rule to matching goals.\<close>
lemma C_hexH [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. hex (f s))"
 unfolding hex_def by wire

text \<open>Construct the three characters of a percent escape. The wire method applies this
  rule to matching goals.\<close>
lemma C_percentH [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. percent (f s))"
 unfolding percent_def by wire

text \<open>Compose the byte and escape programs for URI attributes. The wire method applies
  this rule to matching goals.\<close>
lemma C_uriH [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. uri (f s))"
 unfolding uri_def by wire

text \<open>Conditionally produce a title attribute from its text. The wire method applies this
  rule to matching goals.\<close>
lemma C_titleAttrH [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. titleAttr (f s))"
 unfolding titleAttr_def attr_def by wire

text \<open>Produce the language class from the first information-string component. The wire
  method applies this rule to matching goals.\<close>
lemma C_languageAttrH [wired]: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. languageAttr (f s))"
 unfolding languageAttr_def attr_def by wire

text \<open>Resolve a direct address or look up a reference in the stored tape. The wire method
  applies this rule to matching goals.\<close>
lemma C_addressH [wired]:
 assumes d: "A \<turnstile>\<^sub>C ds" and k: "A \<turnstile>\<^sub>C key"
 shows "A \<turnstile>\<^sub>C (\<lambda>s. addressOf (ds s) (Indirect (key s)))"
proof -
 let ?p = "\<lambda>k (d::glyphs \<times> target). fst d = k"
 have f: "A \<turnstile>\<^sub>C (\<lambda>s. filter (?p (key s)) (ds s))" by (rule C_filter[OF k d]) wire
 have a: "addressOf ds (Indirect k) =
    (case filter (?p k) ds of [] \<Rightarrow> ([],[]) | x#xs \<Rightarrow> snd x)" for ds k
   by (induction ds) (auto split: prod.splits)
 show ?thesis unfolding a by (wire f)
qed

text \<open>Command tags are natural numbers in the wire encoding. Only the
  reference commands consult the shared tape. Their payload is a key.\<close>

text \<open>Pair a command discriminator with its character argument for deferred rendering.\<close>
type_synonym cmdH = "nat \<times> glyphs"

text \<open>Collect commands in output order so fragments can be emitted on demand.\<close>
type_synonym planH = "cmdH list"

text \<open>Mark literal text for emission without further escaping.\<close>
abbreviation (input) rawTagH :: nat where "rawTagH \<equiv> 0"

text \<open>Mark a field that needs HTML escaping before output.\<close>
abbreviation (input) escapeTagH :: nat where "escapeTagH \<equiv> 1"

text \<open>Request URI encoding of the supplied destination.\<close>
abbreviation (input) uriTagH :: nat where "uriTagH \<equiv> 2"

text \<open>Request an optional title attribute from the supplied text.\<close>
abbreviation (input) titleTagH :: nat where "titleTagH \<equiv> 3"

text \<open>Defer destination lookup by keeping the reference key in the command.\<close>
abbreviation (input) refUriTagH :: nat where "refUriTagH \<equiv> 4"

text \<open>Defer title lookup until the reference is rendered.\<close>
abbreviation (input) refTitleTagH :: nat where "refTitleTagH \<equiv> 5"

text \<open>Request the language class derived from a fence information string.\<close>
abbreviation (input) languageTagH :: nat where "languageTagH \<equiv> 6"

text \<open>Select the heading markup for the encoded level.\<close>
abbreviation (input) headingTagH :: nat where "headingTagH \<equiv> 7"

text \<open>Select the start attribute for an ordered list.\<close>
abbreviation (input) startTagH :: nat where "startTagH \<equiv> 8"

text \<open>Interpret one command with the ordered tape available for lookup.\<close>
definition fragH :: "tape \<Rightarrow> cmdH \<Rightarrow> glyphs" where
  "fragH ds cmd = (case cmd of (n,x) \<Rightarrow>
      if n = rawTagH then x
      else if n = escapeTagH then escapeHTML x
      else if n = uriTagH then uri x
      else if n = titleTagH then titleAttr x
      else if n = refUriTagH then uri (fst (addressOf ds (Indirect x)))
      else if n = refTitleTagH then titleAttr (snd (addressOf ds (Indirect x)))
      else if n = languageTagH then languageAttr x
      else if n = headingTagH then glyph ''h'' # decimal 1 (hd x)
      else if hd x = 1 then [] else attr ''start'' (decimal 9 (hd x)))"

text \<open>Interpret a single deferred rendering command within a linear tree budget. The wire
  method applies this rule to matching goals.\<close>
lemma C_fragH [wired]: "A \<turnstile>\<^sub>C ds \<Longrightarrow> A \<turnstile>\<^sub>C c \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. fragH (ds s) (c s))"
 unfolding fragH_def attr_def by wire

text \<open>Define the output of a plan by concatenating its interpreted fragments.\<close>
definition playH where "playH ds cs = concat (map (fragH ds) cs)"

text \<open>Reduce interpretation of elementary plan operations to concatenation of output
  fragments. The simplifier applies this rule automatically.\<close>
lemma play_simps [simp]:
 "playH ds [] = []"
 "playH ds (c#cs) = fragH ds c @ playH ds cs"
 "playH ds (xs@ys) = playH ds xs @ playH ds ys"
 by (simp_all add: playH_def)

text \<open>Construct a command that contributes its argument verbatim.\<close>
abbreviation literalH :: "glyphs \<Rightarrow> cmdH" where "literalH xs \<equiv> (rawTagH, xs)"

text \<open>Reuse a literal line feed when separating block fragments.\<close>
abbreviation nlH where "nlH \<equiv> literalH [lf]"

text \<open>Surround a deferred body with the opening and closing tag commands.\<close>
definition wrapH :: "cmdH \<Rightarrow> planH \<Rightarrow> planH \<Rightarrow> planH" where
 "wrapH tag atts body = [literalH codes ''<'',tag] @ atts @ [literalH codes ''>''] @ body @
                              [literalH codes ''</'',tag,literalH codes ''>'']"

text \<open>Add attribute delimiters around a deferred value.\<close>
definition attrH :: "glyphs \<Rightarrow> planH \<Rightarrow> planH" where
 "attrH name body = [literalH [sp],literalH name,literalH [glyph ''='', dquote]] @ body @ [literalH [dquote]]"

text \<open>Show that interpreting a wrapper produces the required opening tag, body and
  closing tag. The simplifier applies this rule automatically.\<close>
lemma play_wrapH [simp]: "playH ds (wrapH t a b) = wrap (fragH ds t) (playH ds a) (playH ds b)"
 by (simp add: wrapH_def fragH_def wrap_def)

text \<open>Check attribute quoting by interpreting the deferred attribute commands. The
  simplifier applies this rule automatically.\<close>
lemma play_attrH [simp]: "playH ds (attrH (ascii s) b) = attr s (playH ds b)"
 by (simp add: attrH_def fragH_def attr_def)

section \<open>A stack of fragments with two possible rendering modes\<close>

text \<open>Remember block and paragraph boundaries needed for tight list formatting.\<close>
type_synonym flagsH = "bool \<times> bool \<times> bool \<times> bool"

text \<open>Keep raw text, layout flags and both rendering alternatives together.\<close>
type_synonym boxH = "flagsH \<times> glyphs \<times> planH \<times> planH"

text \<open>Select text awaiting interpretation by an inline operation.\<close>
abbreviation rawH :: "boxH \<Rightarrow> glyphs" where "rawH b \<equiv> fst (snd b)"

text \<open>Choose the ordinary markup plan of a completed box.\<close>
abbreviation fullH :: "boxH \<Rightarrow> planH" where "fullH b \<equiv> fst (snd (snd b))"

text \<open>Choose the alternative plan needed for image text or compact paragraph layout.\<close>
abbreviation altH :: "boxH \<Rightarrow> planH" where "altH b \<equiv> snd (snd (snd b))"

text \<open>Combine two alternative plans with neutral layout flags.\<close>
abbreviation box :: "planH \<Rightarrow> planH \<Rightarrow> boxH" where
 "box u v \<equiv> ((False,False,False,False),[],u,v)"

text \<open>Store a raw field until the enclosing operation decides how it should be escaped.\<close>
abbreviation fieldH :: "glyphs \<Rightarrow> boxH" where
 "fieldH w \<equiv> ((False,False,False,False),w,[],[])"

text \<open>The two plans are alternatives. An image may reuse its description
in both modes. Charging their maximum prevents repeated doubling under
nesting. Two copies of a raw field pay for a URL key and a title key.\<close>

text \<open>Measure one box including both pending alternatives.\<close>
definition massH :: "boxH \<Rightarrow> nat" where
 "massH b = 20 + 2 * refSizeW (rawH b) + max (\<parallel>wire (fullH b)\<parallel>) (\<parallel>wire (altH b)\<parallel>)"

text \<open>Sum the costs of live boxes on the intermediate stack.\<close>
primrec payH where
 "payH [] = (1::nat)"
| "payH (x#xs) = massH x + payH xs"

text \<open>Compare the box stack allowance with its structural tree size in both directions.
  Used in C_stackH.\<close>
lemma pay_boundsH: "\<parallel>wire xs\<parallel> \<le> 2 * payH xs \<and> payH xs \<le> 20 * \<parallel>wire xs\<parallel>"
proof (induction xs)
 case Nil show ?case by simp
next
 case (Cons x xs)
 obtain a b c d w u v where x: "x=((a,b,c,d),w,u,v)" by (cases x) (metis prod_cases5 prod_cases4)
 have f: "\<parallel>wire (a,b,c,d)\<parallel> \<le> 15" by (cases a; cases b; cases c; cases d) simp_all
 have g: "\<parallel>wire x\<parallel> = 3 + \<parallel>wire (a,b,c,d)\<parallel> + refSizeW w + \<parallel>wire u\<parallel> + \<parallel>wire v\<parallel>"
   by (simp add: x)
 show ?case using Cons.IH f g unfolding payH.simps massH_def
    by (simp only: wire_eqs bitsL.simps length_Cons length_append, simp add: x max_def split: if_splits; arith)
qed

text \<open>Implement a stack fold whose intermediate boxes satisfy the stated growth bound.
  Used in C_spansH.\<close>
lemma C_stackH:
 fixes f :: "'a::coded \<Rightarrow> boxH list \<Rightarrow> boxH list"
   and D :: nat
 assumes act: "wire \<turnstile>\<^sub>C (\<lambda>(x,ys). f x ys)"
 and grow: "\<And>x ys. payH (f x ys) \<le> payH ys + 2 * \<parallel>wire x\<parallel> + D"
 shows "wire \<turnstile>\<^sub>C (\<lambda>xs. fold f xs [])"
proof -
 let ?s = "\<lambda>u::'a list \<times> boxH list. case fst u of [] \<Rightarrow> Inl (snd u)
       | x#xs \<Rightarrow> Inr (xs,f x (snd u))"
 let ?v = "\<lambda>u::'a list \<times> boxH list. 1 + 2 * (2 * \<parallel>wire (fst u)\<parallel> + payH (snd u) + D * length (fst u))"
 have one: "wire \<turnstile>\<^sub>C (\<lambda>s::'a list \<times> boxH list. f (hd (fst s)) (snd s))"
   using C_comp[OF C_pair[OF C_hd[OF C_fst[OF C_id]] C_snd[OF C_id]] act] by simp
 have st: "wire \<turnstile>\<^sub>C ?s" by (wire one)
 have all: "wire \<turnstile>\<^sub>C (\<lambda>u. fold f (fst u) (snd u))"
 proof (rule C_tail_id[OF st, where V="?v" and K="42+2*D" and m="\<lambda>u. length (fst u)"])
  fix u :: "'a list \<times> boxH list"
  show "(case ?s u of Inl y \<Rightarrow> y | Inr z \<Rightarrow> fold f (fst z) (snd z)) = fold f (fst u) (snd u)"
    by (cases "fst u") auto
  show "\<parallel>wire u\<parallel> \<le> ?v u" using pay_boundsH[of "snd u"] by (cases u) (simp; arith)
  have l: "length (fst u) \<le> \<parallel>wire (fst u)\<parallel>"
    using listL_length_bound[of "fst u" wire] by (simp add: wire_list_def)
  show "?v u \<le> (42+2*D) * \<parallel>wire u\<parallel>"
    using pay_boundsH[of "snd u"] mult_le_mono2[OF l, of D]
    by (cases u) (simp only: Suc_eq_plus1 fst_conv snd_conv wire_eqs bitsL.simps length_Cons length_append add_mult_distrib distrib_left mult.assoc; arith)
 next
  fix u z :: "'a list \<times> boxH list" assume h: "?s u = Inr z"
  then show "length (fst z) < length (fst u)" by (auto split: list.splits)
  show "?v z \<le> ?v u" using h grow[of "hd (fst u)" "snd u"]
    by (cases "fst u") (auto simp: algebra_simps)
 qed
 show ?thesis using C_comp[OF C_pair[OF C_id C_const[where a="[]::boxH list"]] all] by simp
qed

text \<open>Transform the top box for a unary rendering operation.\<close>
definition oneH :: "(boxH \<Rightarrow> boxH) \<Rightarrow> boxH list \<Rightarrow> boxH list" where
 "oneH f vs = (case vs of [] \<Rightarrow> [] | a#xs \<Rightarrow> f a # xs)"

text \<open>Replace the top two boxes by one result when combining adjacent fragments or
  combining a link description with a field.\<close>
definition twoH :: "(boxH \<Rightarrow> boxH \<Rightarrow> boxH) \<Rightarrow> boxH list \<Rightarrow> boxH list" where
 "twoH f vs = (case vs of a#b#xs \<Rightarrow> f a b # xs | _ \<Rightarrow> [])"

text \<open>Consume three boxes when an operation needs a body and two fields.\<close>
definition threeH :: "(boxH \<Rightarrow> boxH \<Rightarrow> boxH \<Rightarrow> boxH) \<Rightarrow> boxH list \<Rightarrow> boxH list" where
 "threeH f vs = (case vs of a#b#c#xs \<Rightarrow> f a b c # xs | _ \<Rightarrow> [])"

text \<open>Bound a unary plan operation from its change to the top box. Used in span_boundH.\<close>
lemma oneH_bound: "(\<And>a. massH (f a) \<le> massH a + k) \<Longrightarrow> payH (oneH f vs) \<le> payH vs + k"
 unfolding oneH_def by (cases vs) (auto simp: add.assoc add.commute add.left_commute)

text \<open>Charge a binary combination to the two boxes removed from the stack. Used in
  span_boundH.\<close>
lemma twoH_bound: "(\<And>a b. massH (f a b) \<le> massH a + massH b + k) \<Longrightarrow> payH (twoH f vs) \<le> payH vs + k"
 unfolding twoH_def by (auto split: list.splits; fastforce simp: algebra_simps)

text \<open>Charge a ternary combination to its three operands. Used in span_boundH.\<close>
lemma threeH_bound: "(\<And>a b c. massH (f a b c) \<le> massH a + massH b + massH c + k) \<Longrightarrow>
    payH (threeH f vs) \<le> payH vs + k"
 unfolding threeH_def by (auto split: list.splits; fastforce simp: algebra_simps)

text \<open>Account for fixed markup introduced from literal character strings. Used in
  span_boundH.\<close>
lemma asciiH:
 "refSizeW (ascii ''code'') = 831"
 "refSizeW (ascii ''strong'') = 1351"
 "refSizeW (ascii ''em'') = 425"
 "refSizeW (ascii ''<br />'') = 839"
 "refSizeW (ascii ''<img'') = 763"
 "refSizeW (ascii ''src'') = 663"
 "refSizeW (ascii ''alt'') = 649"
 "refSizeW (ascii '' />'') = 289"
 "refSizeW (ascii ''href'') = 851"
 "refSizeW (ascii ''pre'') = 661"
 "refSizeW (ascii ''<hr />'') = 851"
 "refSizeW (ascii ''blockquote'') = 2183"
 "refSizeW (ascii ''li'') = 431"
 "refSizeW (ascii ''ol'') = 443"
 "refSizeW (ascii ''ul'') = 455"
 by (simp_all add: ascii_def column_nat_size; code_simp)+

text \<open>Bound the representation of concatenated plans. Used in span_boundH.\<close>
lemma appH: "\<parallel>wire (xs@ys)\<parallel> = \<parallel>wire xs\<parallel> + \<parallel>wire ys\<parallel> - 1"
 using listL_append_cost[of wire xs ys] by (simp add: wire_list_def)

section \<open>Postfix inline instructions\<close>

text \<open>Represent an inline instruction by an opcode, numeric argument and flag.\<close>
type_synonym opH = "nat \<times> nat \<times> bool"

text \<open>Begin an empty inline value on the plan stack.\<close>
abbreviation (input) emptyOpH :: nat where "emptyOpH \<equiv> 0"

text \<open>Add a single character to the current raw field.\<close>
abbreviation (input) glyphOpH :: nat where "glyphOpH \<equiv> 1"

text \<open>Finish plain text with the appropriate escaping.\<close>
abbreviation (input) plainOpH :: nat where "plainOpH \<equiv> 2"

text \<open>Request inline code formatting of the accumulated field.\<close>
abbreviation (input) codeOpH :: nat where "codeOpH \<equiv> 3"

text \<open>Treat inline HTML as raw markup in the ordinary rendering.\<close>
abbreviation (input) htmlOpH :: nat where "htmlOpH \<equiv> 4"

text \<open>Distinguish line breaks from other inline instructions.\<close>
abbreviation (input) breakOpH :: nat where "breakOpH \<equiv> 5"

text \<open>Wrap the pending body in emphasis markup.\<close>
abbreviation (input) emphOpH :: nat where "emphOpH \<equiv> 6"

text \<open>Build a link or image from explicit target fields.\<close>
abbreviation (input) directOpH :: nat where "directOpH \<equiv> 7"

text \<open>Build a link or image whose target is a reference key.\<close>
abbreviation (input) indirectOpH :: nat where "indirectOpH \<equiv> 8"

text \<open>Combine consecutive inline values in source order.\<close>
abbreviation (input) appendOpH :: nat where "appendOpH \<equiv> 9"

text \<open>Translate a stored span cell into a compact plan instruction.\<close>
fun opH :: "span_cell \<Rightarrow> opH" where
 "opH (GlyphToken n) = (glyphOpH, n,False)"
| "opH EndPlain = (plainOpH, 0,False)"
| "opH EndCode = (codeOpH, 0,False)"
| "opH EndHTML = (htmlOpH, 0,False)"
| "opH (EndBreak b) = (breakOpH, 0,b)"
| "opH (EndEmph b) = (emphOpH, 0,b)"
| "opH (EndDirect b) = (directOpH, 0,b)"
| "opH (EndIndirect b) = (indirectOpH, 0,b)"
| "opH AddNode = (appendOpH, 0,False)"
| "opH _ = (emptyOpH, 0,False)"

text \<open>Select link or image layout while retaining deferred destination and title
  commands.\<close>
definition linkH :: "bool \<Rightarrow> cmdH \<Rightarrow> cmdH \<Rightarrow> boxH \<Rightarrow> boxH" where
 "linkH img url title a = box
    (if img then [literalH (ascii ''<img'')] @ attrH (ascii ''src'') [url] @
              attrH (ascii ''alt'') (altH a) @ [title,literalH (ascii '' />'')]
     else wrapH (literalH codes ''a'') (attrH (ascii ''href'') [url] @ [title]) (fullH a)) (altH a)"

text \<open>Execute one inline instruction on the stack of alternative plans.\<close>
definition spanStepH :: "opH \<Rightarrow> boxH list \<Rightarrow> boxH list" where
 "spanStepH opn vs = (case opn of (j,n,b) \<Rightarrow>
   if j = glyphOpH then
     oneH (\<lambda>a. fieldH (n#rawH a)) vs
   else if j = plainOpH then
     oneH (\<lambda>a. box [(escapeTagH, rawH a)] [(escapeTagH, rawH a)]) vs
   else if j = codeOpH then
     oneH (\<lambda>a. box (wrapH (literalH (ascii ''code'')) [] [(escapeTagH, rawH a)]) [(escapeTagH, rawH a)]) vs
   else if j = htmlOpH then
     oneH (\<lambda>a. box [(rawTagH, rawH a)] [(escapeTagH, rawH a)]) vs
   else if j = breakOpH then
     box (if b then [literalH (ascii ''<br />''),nlH] else [nlH]) [nlH] # vs
   else if j = emphOpH then
     oneH (\<lambda>a. box (wrapH (literalH (if b then ascii ''strong'' else ascii ''em''))
                               [] (fullH a)) (altH a)) vs
   else if j = directOpH then
     threeH (\<lambda>t u a. linkH b (uriTagH, rawH u) (titleTagH, rawH t) a) vs
   else if j = indirectOpH then
     twoH (\<lambda>k a. linkH b (refUriTagH, rawH k) (refTitleTagH, rawH k) a) vs
   else if j = appendOpH then
     twoH (\<lambda>a d. box (fullH a @ fullH d) (altH a @ altH d)) vs
   else box [] [] # vs)"

text \<open>Build the bounded program that acts on one inline instruction and its operands.
  Used in C_spansH.\<close>
lemma C_spanStepH: "wire \<turnstile>\<^sub>C (\<lambda>(x,vs). spanStepH x vs)"
 unfolding spanStepH_def oneH_def twoH_def threeH_def linkH_def attrH_def wrapH_def by wire

text \<open>Account for selecting between alternative plans. Used in span_boundH.\<close>
lemma branchH: "payH x \<le> v \<Longrightarrow> payH y \<le> v \<Longrightarrow> payH (if b then x else y) \<le> v"
 by simp

text \<open>Limit the increase in live stack cost caused by a single inline instruction. Used
  in C_spansH.\<close>
lemma span_boundH: "payH (spanStepH x vs) \<le> payH vs + 2 * \<parallel>wire x\<parallel> + 10000"
proof -
 obtain j n b where x: "x=(j,n,b)" by (cases x) auto
 show ?thesis
   unfolding x spanStepH_def prod.case
   apply (subst add.assoc)
   apply (intro branchH oneH_bound twoH_bound threeH_bound)
   apply (cases b; simp add: massH_def linkH_def attrH_def wrapH_def appH asciiH column_nat_size max_def split: if_splits; arith)+
   done
qed

text \<open>Extract the resulting plan after all inline instructions have run.\<close>
definition spansH where
 "spansH ops = fullH (hd (fold spanStepH ops []))"

text \<open>Traverse the span instructions using the box-stack bound. Used in C_pipelineH.\<close>
lemma C_spansH: "wire \<turnstile>\<^sub>C spansH"
 unfolding spansH_def[abs_def] by (wire C_stackH[OF C_spanStepH span_boundH])

text \<open>Describe a span program acting above an arbitrary stack suffix.\<close>
abbreviation walkH where "walkH w \<equiv> fold spanStepH (map opH w)"

text \<open>Resolve the addresses of one inline tree for the specification of the plan.\<close>
abbreviation mappedH where "mappedH ds \<equiv> map_spanNode (addressOf ds)"

text \<open>Relate the plan body to the corresponding inline rendering.\<close>
abbreviation bodyH where "bodyH ds xs \<equiv> childrenHTML (map spanHTML (map (mappedH ds) xs))"

text \<open>Require a span computation to preserve its stack suffix and implement both output
  modes.\<close>
definition okH where
 "okH ds w f \<longleftrightarrow> (\<exists>a. (\<forall>s. walkH w s = a # s) \<and>
                playH ds (fullH a) = f False \<and> playH ds (altH a) = f True)"

text \<open>Collect the correct raw field when processing a sequence of glyph instructions. The
  simplifier applies this rule automatically.\<close>
lemma walk_textH [simp]: "walkH (text_cells xs) s = fieldH xs # s"
 by (induction xs) (simp_all add: spanStepH_def oneH_def)

text \<open>Extend the two-mode plan invariant to a list of adjacent spans. Used in
  spanH_correct.\<close>
lemma nodesH:
 assumes "\<And>x. x\<in>set xs \<Longrightarrow> okH ds (enc_span x) (spanHTML (mappedH ds x))"
 shows "okH ds (node_sequence (map enc_span xs)) (bodyH ds xs)"
 using assms
proof (induction xs)
 case Nil
 show ?case by (auto simp: okH_def childrenHTML_def spanStepH_def)
next
 case (Cons x xs)
 have a: "okH ds (enc_span x) (spanHTML (mappedH ds x))" by (rule Cons.prems) simp
 have b: "okH ds (node_sequence (map enc_span xs)) (bodyH ds xs)"
    by (rule Cons.IH) (auto intro: Cons.prems)
 show ?case using a b unfolding okH_def
    by (elim exE conjE; simp add: childrenHTML_def spanStepH_def twoH_def; auto simp: playH_def)
qed

text \<open>Account for explicit targets in the inline plan without a reference lookup. The
  simplifier applies this rule automatically.\<close>
lemma directH [simp]: "address_cells b (Direct d) = text_cells (fst d) @ text_cells (snd d) @ [EndDirect b]" by (cases d) simp

text \<open>Prove the ordinary and alternative rendering equations by induction on inline
  trees. Used in play_spansH.\<close>
lemma spanH_correct: "okH ds (enc_span x) (spanHTML (mappedH ds x))"
proof (induction x)
 case (Emphasis b xs)
 show ?case using nodesH[of xs ds, OF Emphasis.IH, simplified] unfolding okH_def
   by (elim exE conjE; simp add: spanStepH_def oneH_def fragH_def Let_def split: if_splits)
next
 case (Link b dest xs)
 show ?case using nodesH[of xs ds, OF Link.IH, simplified] unfolding okH_def
    by (elim exE conjE; cases dest; cases b;
        simp add: spanStepH_def twoH_def threeH_def linkH_def fragH_def Let_def split: prod.splits)
qed (auto simp: okH_def spanStepH_def oneH_def fragH_def split: if_splits)

text \<open>Recover the direct output of an inline forest by playing the compiled plan. The
  simplifier applies this rule automatically.\<close>
lemma play_spansH [simp]:
 "playH ds (spansH (map opH (enc_nodes xs))) = spansHTML (map (mappedH ds) xs)"
 using nodesH[of xs ds, OF spanH_correct] by (auto simp: spansH_def enc_nodes_def okH_def spansHTML_def)

section \<open>Block sequences and list items\<close>

text \<open>The four flags record a single block, a leading paragraph,
nonemptiness and a trailing paragraph. The tight plan defers a final
paragraph newline until the next sibling is known.\<close>

text \<open>Construct a one-block plan without paragraph suppression.\<close>
abbreviation singleH :: "planH \<Rightarrow> boxH" where
 "singleH u \<equiv> ((True,False,True,False),[],u,u)"

text \<open>Provide both wrapped and unwrapped forms of a paragraph.\<close>
abbreviation paraH :: "planH \<Rightarrow> boxH" where
 "paraH u \<equiv> ((True,True,True,True),[],wrapH (literalH codes ''p'') [] u @ [nlH],u)"

text \<open>Read whether the sequence begins with a paragraph.\<close>
abbreviation firstH :: "boxH \<Rightarrow> bool" where "firstH a \<equiv> fst (snd (fst a))"

text \<open>Check whether the sequence contains any blocks before inserting separators.\<close>
abbreviation nonemptyH :: "boxH \<Rightarrow> bool" where "nonemptyH a \<equiv> fst (snd (snd (fst a)))"

text \<open>Read whether the sequence ends with a paragraph.\<close>
abbreviation lastH :: "boxH \<Rightarrow> bool" where "lastH a \<equiv> snd (snd (snd (fst a)))"

text \<open>Choose the list item wrapper and surrounding line breaks from the boundary flags.\<close>
definition liH :: "bool \<Rightarrow> boxH \<Rightarrow> planH" where
 "liH t a = wrapH (literalH (ascii ''li'')) []
   ((if nonemptyH a \<and> \<not>(t \<and> firstH a) then [nlH] else []) @
    (if t then altH a else fullH a)) @ [nlH]"

text \<open>Join adjacent plans while retaining the outer paragraph flags.\<close>
definition joinH :: "boxH \<Rightarrow> boxH \<Rightarrow> boxH" where
 "joinH a b = (if fst (fst a) then
    ((False,firstH a,True,if nonemptyH b then lastH b else firstH a),[],
      fullH a @ fullH b,
      altH a @ (if firstH a \<and> nonemptyH b then [nlH] else []) @ altH b)
    else box (liH False a @ fullH b) (liH True a @ altH b))"

text \<open>Construct list markup for the selected list type and tightness.\<close>
definition listH :: "nat option \<Rightarrow> bool \<Rightarrow> boxH \<Rightarrow> boxH" where
 "listH k t a = singleH (wrapH (literalH (if k=None then ascii ''ul'' else ascii ''ol''))
    (case k of None \<Rightarrow> [] | Some n \<Rightarrow> [(startTagH, [n])])
    (nlH # (if t then altH a else fullH a)) @ [nlH])"

text \<open>Interpret a structural event on the stack of block plans.\<close>
definition blockStepH :: "planH event \<Rightarrow> boxH list \<Rightarrow> boxH list" where
 "blockStepH e vs = (case e of Inr v \<Rightarrow> box v [] # vs | Inl z \<Rightarrow> (case z of
     ParaT \<Rightarrow> oneH (\<lambda>a. paraH (fullH a)) vs
   | HeadT k \<Rightarrow> oneH (\<lambda>a. singleH (wrapH (headingTagH, [k]) [] (fullH a) @ [nlH])) vs
   | RuleT \<Rightarrow> singleH [literalH (ascii ''<hr />''),nlH] # vs
   | CodeT \<Rightarrow> twoH (\<lambda>a b. singleH (wrapH (literalH (ascii ''pre'')) []
                   (wrapH (literalH (ascii ''code'')) [(languageTagH, rawH a)] [(escapeTagH, rawH b)]) @ [nlH])) vs
   | RawT \<Rightarrow> oneH (\<lambda>a. singleH [(rawTagH, rawH a)]) vs
   | QuoteT \<Rightarrow> oneH (\<lambda>a. singleH (wrapH (literalH (ascii ''blockquote'')) [] (nlH#fullH a) @ [nlH])) vs
   | ListT k t \<Rightarrow> oneH (listH k t) vs
   | MoreT \<Rightarrow> twoH joinH vs
   | EndT \<Rightarrow> box [] [] # vs
   | LetterT n \<Rightarrow> oneH (\<lambda>a. fieldH (n#rawH a)) vs))"

text \<open>Implement the structural operation that combines child plans into a block plan.
  Used in C_pipelineH.\<close>
lemma C_blockStepH: "wire \<turnstile>\<^sub>C (\<lambda>(e,vs). blockStepH e vs)"
 unfolding blockStepH_def oneH_def twoH_def listH_def joinH_def liH_def wrapH_def by wire

text \<open>Control the cost of joining adjacent block boxes. Used in block_boundH.\<close>
lemma join_boundH:
 "massH (joinH a b) \<le> massH a + massH b + 10000"
 by (simp add: massH_def joinH_def liH_def wrapH_def asciiH appH column_nat_size max_def
       split: if_splits; arith)

text \<open>Limit the growth of the plan stack under one block event. Used in C_pipelineH.\<close>
lemma block_boundH: "payH (blockStepH x vs) \<le> payH vs + 2 * \<parallel>wire x\<parallel> + 10000"
proof (cases x)
 case (Inr v)
 then show ?thesis by (simp add: blockStepH_def massH_def max_def split: if_splits; arith)
next
 case (Inl z)
 show ?thesis
   unfolding Inl blockStepH_def sum.case
   apply (subst add.assoc)
   apply (cases z)
   apply (simp only: tagB.case; (intro oneH_bound twoH_bound)?; (rule order_trans[OF join_boundH])?;
          simp add: massH_def listH_def wrapH_def wire_tagB_def asciiH column_nat_size appH max_def
             split: if_splits option.splits; arith)+
   done
qed

text \<open>Compile an inline forest through its stored node sequence.\<close>
abbreviation planI where "planI xs \<equiv> spansH (map opH (enc_nodes xs))"

text \<open>Resolve addresses throughout a block for comparison with direct rendering.\<close>
abbreviation rB where "rB ds \<equiv> map_blockNode (map (mappedH ds))"

text \<open>Fold structural events with their text replaced by inline plans.\<close>
abbreviation goH where "goH w \<equiv> foldr blockStepH (map (onText planI) w)"

text \<open>Describe the required child output after resolving the blocks.\<close>
abbreviation linesH where "linesH ds bs \<equiv> childrenHTML (map blockHTML (map (rB ds) bs))"

text \<open>Relate a single block plan and its boundary flags to the direct block renderer.\<close>
definition blockOK where
 "blockOK ds x \<longleftrightarrow> (\<exists>a. (\<forall>s. goH (events x) s = a#s) \<and> fst (fst a) \<and>
    firstH a = isPara (rB ds x) \<and> playH ds (fullH a) = blockHTML (rB ds x) False \<and>
    blockHTML (rB ds x) True = playH ds (altH a) @ (if firstH a then [lf] else []))"

text \<open>Lift the rendering invariant to a sequence with first and last paragraph
  information.\<close>
definition seqOK where
 "seqOK ds xs \<longleftrightarrow> (\<exists>a. (\<forall>s. goH (chunks (map events xs)) s = a#s) \<and> \<not>fst (fst a) \<and>
    nonemptyH a = (xs\<noteq>[]) \<and> firstH a = (xs\<noteq>[] \<and> isPara (rB ds (hd xs))) \<and>
    lastH a = (xs\<noteq>[] \<and> isPara (rB ds (last xs))) \<and>
    playH ds (fullH a) = linesH ds xs False \<and>
    linesH ds xs True = playH ds (altH a) @ (if lastH a then [lf] else []))"

text \<open>Combine the invariants of individual blocks into a sequence invariant. Used in
  blockH_correct.\<close>
lemma seqH: "(\<And>x. x\<in>set xs \<Longrightarrow> blockOK ds x) \<Longrightarrow> seqOK ds xs"
proof (induction xs)
 case Nil show ?case by (simp add: seqOK_def blockStepH_def childrenHTML_def)
next
 case (Cons x xs)
 obtain a where a: "\<forall>s. goH (events x) s = a#s" "fst (fst a)"
    "firstH a = isPara (rB ds x)" "playH ds (fullH a) = blockHTML (rB ds x) False"
    "blockHTML (rB ds x) True = playH ds (altH a) @ (if firstH a then [lf] else [])"
   using Cons.prems[of x] unfolding blockOK_def by auto
 have "seqOK ds xs" by (rule Cons.IH) (auto intro: Cons.prems)
 then show ?case unfolding seqOK_def
   apply (elim exE conjE)
   subgoal for b
    apply (rule exI[where x="joinH a b"])
    using a by (cases "xs=[]"; simp add: blockStepH_def twoH_def joinH_def childrenHTML_def fragH_def
                   split: if_splits)
   done
qed

text \<open>Specify the item body by applying the ordinary renderer to resolved children.\<close>
abbreviation liBodyH where
 "liBodyH ds t xs \<equiv> itemHTML t (map (rB ds) xs) (map blockHTML (map (rB ds) xs))"

text \<open>Frame the event sequences for nested lists of blocks.\<close>
abbreviation chunksH where "chunksH xss \<equiv> chunks (map chunks (map (map events) xss))"

text \<open>Interpret one item with the required paragraph boundaries. Used in itemsH.\<close>
lemma itemH:
 assumes "seqOK ds xs"
 shows "\<exists>a. (\<forall>s. goH (chunks (map events xs)) s = a#s) \<and> \<not>fst (fst a) \<and>
        (\<forall>t. playH ds (liH t a) = liBodyH ds t xs)"
 using assms unfolding seqOK_def
 apply (elim exE conjE)
 subgoal for a
  apply (rule exI[where x=a], intro conjI, assumption, assumption, intro allI)
  subgoal for t
    by (cases t; cases "xs=[]"; simp add: liH_def itemHTML_def Let_def fragH_def hd_map
        last_map split: if_splits)
  done
 done

text \<open>Lift item rendering to the whole list while preserving item order. Used in
  blockH_correct.\<close>
lemma itemsH:
 assumes "\<And>xs. xs\<in>set xss \<Longrightarrow> seqOK ds xs"
 shows "\<exists>a. (\<forall>s. goH (chunksH xss) s = a#s) \<and>
     playH ds (fullH a) = concat (map (liBodyH ds False) xss) \<and>
     playH ds (altH a) = concat (map (liBodyH ds True) xss)"
 using assms
proof (induction xss)
 case Nil show ?case by (simp add: blockStepH_def)
next
 case (Cons xs xss)
 have here: "seqOK ds xs" by (rule Cons.prems) simp
 note a = itemH[OF here]
 have sub: "\<And>xs. xs\<in>set xss \<Longrightarrow> seqOK ds xs" by (rule Cons.prems) simp
 note b = Cons.IH[OF sub]
 have step: "blockStepH (Inl MoreT) (a#b#s) = joinH a b # s" for a b s
   by (simp add: blockStepH_def twoH_def)
 from a obtain u where u: "(\<forall>s. goH (chunks (map events xs)) s = u#s) \<and> \<not>fst (fst u) \<and>
       (\<forall>t. playH ds (liH t u) = liBodyH ds t xs)" ..
 from b obtain v where v: "(\<forall>s. goH (chunksH xss) s = v#s) \<and>
     playH ds (fullH v) = concat (map (liBodyH ds False) xss) \<and>
     playH ds (altH v) = concat (map (liBodyH ds True) xss)" ..
 show ?case apply (rule exI[where x="joinH u v"])
   apply (simp only: list.map chunks.simps map_append onText_left foldr_append foldr.simps step u[THEN conjunct1, THEN spec] v[THEN conjunct1, THEN spec])
   using u v by (simp add: step joinH_def del: map_map id_def)
qed

text \<open>Align the paired sequences used to render list items. Used in blockH_correct.\<close>
lemma zipH:
 "concat (map (\<lambda>(bs,gs). itemHTML t bs gs)
       (zip (map (map (rB ds)) xss) (map (map blockHTML) (map (map (rB ds)) xss)))) =
  concat (map (liBodyH ds t) xss)"
 by (induction xss) simp_all

text \<open>Relate the processing of a text event to the plan for its inline payload. The
  simplifier applies this rule automatically.\<close>
lemma text_walkH [simp]: "foldr blockStepH (textB xs) s = fieldH xs # s"
 by (induction xs) (simp_all add: textB_def blockStepH_def oneH_def)

text \<open>Verify the flags and both rendering alternatives for every block constructor. Used
  in blocks_playH.\<close>
lemma blockH_correct: "blockOK ds x"
proof (induction x)
 case (Quote xs)
 have "seqOK ds xs" by (rule seqH[OF Quote.IH])
 then show ?case unfolding blockOK_def seqOK_def
   apply (elim exE conjE)
   by (simp add: blockStepH_def oneH_def fragH_def)
next
 case (Listing k t xss)
 have h: "\<And>xs. xs\<in>set xss \<Longrightarrow> seqOK ds xs" by (rule seqH) (auto intro: Listing.IH)
 obtain a where a: "(\<forall>s. goH (chunksH xss) s = a#s) \<and>
     playH ds (fullH a) = concat (map (liBodyH ds False) xss) \<and>
     playH ds (altH a) = concat (map (liBodyH ds True) xss)"
    using itemsH[OF h] ..
 show ?case unfolding blockOK_def
    apply (rule exI[where x="listH k t a"])
    apply (simp only: events.simps list.map onText_left foldr.simps a[THEN conjunct1, THEN spec])
    using a by (cases k; cases t;
      simp add: listH_def listingHTML_def Let_def zipH fragH_def oneH_def blockStepH_def
           del: map_map split: if_splits)
qed (simp_all add: blockOK_def blockStepH_def oneH_def twoH_def fragH_def)

text \<open>Recover the rendering of a whole resolved block sequence from its plan. Used in
  compiled_correctH.\<close>
lemma blocks_playH:
 "playH ds (fullH (hd (goH (streamB xs) []))) = render (map (rB ds) xs)"
 using seqH[of xs ds, OF blockH_correct] by (auto simp: seqOK_def streamB_def render_def)

section \<open>From the encoded document to a linear plan\<close>

text \<open>Distinguish reference symbols from structural and inline instructions in the input
  stream.\<close>
type_synonym tokenH = "nat option + (tagB + opH option) option"

text \<open>Separate the gathered reference word from the events awaiting compilation.\<close>
type_synonym fieldsH = "nat option list \<times> opH list event list"

text \<open>Translate a syntax cell while retaining the surrounding event boundaries.\<close>
abbreviation tokenH where "tokenH \<equiv> onText (map_option (onText (map_option opH)))"

text \<open>Collect reference fields and inline instructions from one token.\<close>
definition gatherH :: "tokenH \<Rightarrow> fieldsH \<Rightarrow> fieldsH" where
 "gatherH x u = (case u of (ds,es) \<Rightarrow> case x of Inl c \<Rightarrow> (c#ds,es)
  | Inr None \<Rightarrow> u | Inr (Some e) \<Rightarrow> (case e of
      Inl d \<Rightarrow> (ds,Inl d#es) | Inr None \<Rightarrow> (ds,Inr []#es)
    | Inr (Some c) \<Rightarrow> (case es of Inr cs#zs \<Rightarrow> (ds,Inr (c#cs)#zs) | _ \<Rightarrow> u)))"

text \<open>Relate gathering translated tokens to the original definitions and structural
  stream. Used in compiled_correctH.\<close>
lemma gather_mapH:
 "foldr gatherH (map tokenH w) ([],[]) =
  map_prod id (map (onText (map opH))) (foldr collect_syntax w ([],[]))"
proof (induction w)
 case Nil show ?case by simp
next
 case (Cons c cs)
 have step: "gatherH (tokenH c) (map_prod id (map (onText (map opH))) u) =
    map_prod id (map (onText (map opH))) (collect_syntax c u)" for c u
   by (induction c u rule: collect_syntax.induct) (simp_all add: gatherH_def)
 show ?case by (simp only: list.map foldr.simps comp_apply Cons.IH step)
qed

text \<open>Read a token into the appropriate reference or event accumulator. Used in
  C_pipelineH.\<close>
lemma C_gatherH: "wire \<turnstile>\<^sub>C (\<lambda>w. foldr gatherH w ([],[]))"
 unfolding foldr_conv_fold
 apply (rule C_fold_linear[where c=10])
 subgoal unfolding gatherH_def by wire
 subgoal for x u by (cases u) (auto simp: gatherH_def split: sum.splits option.splits list.splits)
 by wire+

text \<open>Produce a deferred plan and its shared definition tape from the collected tokens.\<close>
definition pipelineH :: "tokenH list \<Rightarrow> planH \<times> tape" where
 "pipelineH w = (case foldr gatherH w ([],[]) of (ds,es) \<Rightarrow>
    (fullH (hd (foldr blockStepH (map (onText spansH) es) [])),unpack_refs ds))"

text \<open>Compose gathering and plan construction without expanding indirect targets. Used in
  builds_compiledH.\<close>
lemma C_pipelineH: "wire \<turnstile>\<^sub>C pipelineH"
proof -
 have f: "wire \<turnstile>\<^sub>C (onText spansH :: opH list event \<Rightarrow> planH event)"
   by (rule builds_change[where B="\<lambda>x. wire (case x of Inl a \<Rightarrow> Inl a | Inr b \<Rightarrow> Inr (spansH b))"])
      (wire C_comp[OF _ C_spansH], rename_tac x, case_tac x, simp_all)
 note g = C_stackH[OF C_blockStepH block_boundH]
 show ?thesis unfolding pipelineH_def[abs_def] foldr_conv_fold
    by (wire f C_comp[OF _ g] C_gatherH[unfolded foldr_conv_fold])
qed

text \<open>Apply the plan compiler to the canonical encoding of a document.\<close>
abbreviation compiledH where "compiledH d \<equiv> pipelineH (map tokenH (encodeDoc d))"

text \<open>Require the serialized document to use the finite output alphabet.\<close>
abbreviation validH where "validH t d \<equiv> set (encodeDoc d) \<subseteq> output_cells t"

text \<open>Identify the binary tree handed from the parser to the renderer.\<close>
abbreviation inputH where "inputH t d \<equiv> outL t (encodeDoc d)"

text \<open>Identify the output of the plan built from encoded syntax with rendering after
  reference resolution. This permits delayed lookup during emission. Used in
  rendererW_proved.\<close>
lemma compiled_correctH:
 "playH (snd (compiledH d)) (fst (compiledH d)) = render (resolveRefs d)"
proof -
 have a: "map (onText spansH) (map (onText (map opH)) (map (onText enc_nodes) es)) =
    map (onText planI) es" for es :: "inline list event list"
    by (induction es rule: writeTree.induct) simp_all
 show ?thesis unfolding pipelineH_def encodeDoc_def resolveRefs_def
   by (simp only: gather_mapH foldr_append refs_read tree_read prod.simps id_apply
            fst_conv snd_conv map_prod_simp unpack_encode_refs a streamB_def[symmetric] blocks_playH)
qed

text \<open>Compile a valid document code into a plan and its shared reference tape by a
  bounded tree program. Used in initialH.\<close>
lemma builds_compiledH:
 "(validH t) \<turnstile>\<^sub>L (inputH t) \<longmapsto> (\<lambda>d. wire (compiledH d))"
proof -
 have a: "(validH t) \<turnstile>\<^sub>L (inputH t) \<longmapsto> (\<lambda>d. wire (map tokenH (encodeDoc d)))"
   unfolding wire_list_def
   by (rule builds_map[OF builds_id builds_finite[OF output_finite inj_symbolL[OF output_finite]]])
      auto
 show ?thesis by (rule builds_seq[OF a C_pipelineH]) simp
qed

section \<open>One bit at a time with a bounded continuation\<close>

text \<open>Encode the characters of a fragment without the final list terminator.\<close>
definition payloadH :: "glyphs \<Rightarrow> bool list" where
 "payloadH xs = concat (map (\<lambda>n. True # concat (replicate n [True,False]) @ [False]) xs)"

text \<open>Expose the bit pattern of one structurally encoded natural number. Used in
  payload_bitsH.\<close>
lemma nat_bitsH: "bitsL (wire (k::nat)) = concat (replicate k [True,False]) @ [False]" by (induction k) simp_all

text \<open>Combine character codes into the fragment payload without a final list marker. Used
  in next_traceH.\<close>
lemma payload_bitsH: "bitsL (wire (xs::glyphs)) = payloadH xs @ [False]"
 by (induction xs) (simp_all add: payloadH_def nat_bitsH)

text \<open>Discard leading commands that contribute no output for the current definitions.\<close>
abbreviation skipH where "skipH ds \<equiv> dropWhile (\<lambda>c. fragH ds c = [])"

text \<open>Remove commands with empty output without changing the interpreted word. Used in
  next_traceH.\<close>
lemma skip_playH: "playH ds (skipH ds cs) = playH ds cs"
 by (induction cs) auto

text \<open>Retain buffered bits, pending commands and the shared tape between output steps.\<close>
type_synonym stateH = "bool list \<times> planH \<times> tape"

text \<open>Return one bit and the optional state needed to continue rendering.\<close>
definition nextH :: "stateH \<Rightarrow> bool \<times> stateH option" where
 "nextH s = (case s of (bs,cs,ds) \<Rightarrow> case bs of
    b#rs \<Rightarrow> (b,Some (rs,cs,ds))
  | [] \<Rightarrow> (case skipH ds cs of [] \<Rightarrow> (False,None)
          | c#ys \<Rightarrow> (True,Some (tl (payloadH (fragH ds c)),ys,ds))))"

text \<open>Find the next command with nonempty output by a bounded prefix scan. The wire
  method applies this rule to matching goals.\<close>
lemma C_skipH [wired]:
 "A \<turnstile>\<^sub>C ds \<Longrightarrow> A \<turnstile>\<^sub>C cs \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. skipH (ds s) (cs s))"
 by (rule C_dropWhile[where p="\<lambda>d c. fragH d c = []"]) (assumption, assumption, wire)

text \<open>Realize the buffer and refill cases of one bit-producing step. Used in next_costH.\<close>
lemma C_nextH: "wire \<turnstile>\<^sub>C nextH" unfolding nextH_def[abs_def] payloadH_def by wire

text \<open>Specify all remaining output bits for a state, including termination.\<close>
fun traceH :: "stateH option \<Rightarrow> bool list" where
 "traceH None = []"
| "traceH (Some (bs,cs,ds)) = bs @ bitsL (wire (playH ds cs))"

text \<open>Expose the first bit of the semantic output and identify the remaining trace with
  the continuation returned by nextH. Used in executeH.\<close>
lemma next_traceH:
 "traceH (Some s) = fst (nextH s) # traceH (snd (nextH s))"
proof -
 obtain bs cs ds where s: "s=(bs,cs,ds)" by (cases s) auto
 show ?thesis
 proof (cases bs)
  case Nil
  note emp = Nil
  show ?thesis
  proof (cases "skipH ds cs")
   case Nil
   have "playH ds cs=[]" using skip_playH[of ds cs] Nil by simp
   then show ?thesis by (simp add: nextH_def s emp Nil)
  next
   case (Cons c ys)
   have h: "fragH ds c \<noteq> []" using Cons by (induction cs) (auto split: if_splits)
   have p: "playH ds cs = fragH ds c @ playH ds ys"
     using skip_playH[of ds cs] Cons by simp
   show ?thesis using h by (cases "fragH ds c") (simp_all add: s Nil nextH_def Cons p payload_bitsH payloadH_def nat_bitsH)
  qed
 next
  case (Cons b rs) then show ?thesis by (simp add: s nextH_def)
 qed
qed

text \<open>Bound the tree size returned by one bit-producing transition. Used in
  rendererW_proved.\<close>
lemma next_costH: "\<exists>c. \<forall>s. \<parallel>wire (nextH s)\<parallel> \<le> c * \<parallel>wire s\<parallel>"
proof -
 obtain p c where h: "\<And>s. (c * \<parallel>wire s\<parallel>) \<turnstile>\<^sub>E p : (wire s) \<Down> (wire (nextH s))"
   using C_nextH by (elim buildsE) blast
 show ?thesis by (intro exI[where x=c] allI) (rule conjunct2[OF evalL_cost[OF h]])
qed

text \<open>Between fragments the pending buffer is empty. A refill costs
at most a fixed multiple of the remaining plan and tape. Every subsequent
bit consumes one buffer entry until the next refill.\<close>

text \<open>Reserve space for the current state and the next buffer refill under one bound.\<close>
definition capH :: "nat \<Rightarrow> stateH \<Rightarrow> nat" where
 "capH c s = max (\<parallel>wire s\<parallel>) (c * (2 + \<parallel>wire (snd s)\<parallel>))"

text \<open>Show that the continuation stays within the previous capacity even when the bit
  buffer is refilled. This keeps one budget valid for the whole stream. Used in
  executeH.\<close>
lemma cap_nextH:
 assumes bound: "\<forall>s. \<parallel>wire (nextH s)\<parallel> \<le> c * \<parallel>wire s\<parallel>"
 and eq: "snd (nextH s) = Some r"
 shows "capH c r \<le> capH c s"
proof -
 obtain bs cs ds where s: "s=(bs,cs,ds)" by (cases s) auto
 show ?thesis
 proof (cases bs)
  case (Cons b rs)
  have "r=(rs,cs,ds)" using eq by (simp add: nextH_def s Cons)
  then show ?thesis unfolding s Cons capH_def by (simp add: max_def split: if_splits; arith)
 next
  case Nil
  obtain a ys where h: "skipH ds cs = a#ys" "snd r = (ys,ds)"
    using eq by (cases "skipH ds cs") (auto simp: nextH_def s Nil)
  have "\<parallel>wire ys\<parallel> \<le> \<parallel>wire cs\<parallel>"
    using h(1) by (induction cs) (auto split: if_splits)
  then have l: "\<parallel>wire (snd r)\<parallel> \<le> \<parallel>wire (snd s)\<parallel>" by (simp add: h s)
  have z: "\<parallel>wire r\<parallel> \<le> c * (2 + \<parallel>wire (snd s)\<parallel>)"
    using bound[rule_format, of s] eq
    by (cases "nextH s") (simp add: s Nil; arith)
  show ?thesis unfolding capH_def
    by (rule max.boundedI, rule order_trans[OF z max.cobounded2],
        rule order_trans[OF _ max.cobounded2], rule mult_le_mono2) (simp add: l)
 qed
qed

section \<open>Disjoint input and continuation formats\<close>

text \<open>Choose a continuation marker distinguishable from every input symbol.\<close>
definition markerH where
 "markerH t = wire (Suc (symbol_widthL (output_cells t)))"

text \<open>Distinguish marked continuations from the initial document input. Used in
  dispatchH.\<close>
lemma marker_diffH: "symbolL (output_cells t) x \<noteq> markerH t"
proof
 assume eq: "symbolL (output_cells t) x = markerH t"
 show False using symbol_widthL_total[OF output_finite, of t x]
   unfolding eq markerH_def by (simp add: column_nat_size)
qed

text \<open>Distinguish an initial document job from a resumed stream job.\<close>
type_synonym jobH = "documentCM + stateH option"

text \<open>Tag a continuation so the program can tell it apart from a document.\<close>
abbreviation stateCodeH :: "tables \<Rightarrow> stateH option \<Rightarrow> datumL" where
 "stateCodeH t r \<equiv> PairL (markerH t) (wire r)"

text \<open>Start with an empty bit buffer and the compiled plan and tape.\<close>
abbreviation startH :: "documentCM \<Rightarrow> stateH" where
 "startH d \<equiv> ([],compiledH d)"

text \<open>Select the input code or continuation code for a rendering job.\<close>
fun jobCodeH :: "tables \<Rightarrow> jobH \<Rightarrow> datumL" where
 "jobCodeH t (Inl d) = inputH t d"
| "jobCodeH t (Inr r) = stateCodeH t r"

text \<open>Require the alphabet invariant on initial jobs and permit any continuation.\<close>
fun jobOKH :: "tables \<Rightarrow> jobH \<Rightarrow> bool" where
 "jobOKH t (Inl d) = validH t d"
| "jobOKH t (Inr _) = True"

text \<open>Interpret either kind of job as the corresponding semantic stream state.\<close>
fun jobStateH :: "jobH \<Rightarrow> stateH option" where
 "jobStateH (Inl d) = Some (startH d)"
| "jobStateH (Inr r) = r"

text \<open>Expose the stop or bit-and-continuation tree expected by the stream executor.\<close>
definition transitionH where
 "transitionH t r = (case r of None \<Rightarrow> NilL
   | Some s \<Rightarrow> PairL (wire (fst (nextH s))) (stateCodeH t (snd (nextH s))))"

text \<open>Treat an already computed structural code as a program value without re-encoding
  its contents. Used in C_transitionH.\<close>
lemma C_codeH: "A \<turnstile>\<^sub>C f \<Longrightarrow> A \<turnstile>\<^sub>C (\<lambda>s. wire (f s))"
 by (simp only: wire_datumL_def)

text \<open>Construct the tree returned by the streaming interface for a stop or an emitted
  bit. Used in step_programH.\<close>
lemma C_transitionH: "wire \<turnstile>\<^sub>C (transitionH t)"
proof -
 have a: "wire \<turnstile>\<^sub>C (\<lambda>r. case r of None \<Rightarrow> NilL | Some s \<Rightarrow>
            wire (fst (nextH s),markerH t,snd (nextH s)))"
    by (wire C_comp[OF _ C_nextH] C_codeH)
 show ?thesis by (rule builds_change[OF a]) (simp add: transitionH_def split: option.splits)
qed

text \<open>Relate the initial rendering state to the required output bits. Used in
  rendererW_proved.\<close>
lemma initialH: "(validH t) \<turnstile>\<^sub>L (inputH t) \<longmapsto> (\<lambda>d. wire (Some (startH d)))"
 by (simp only: wire_eqs, rule builds_fork[OF builds_nil builds_fork[OF builds_nil builds_compiledH]])

text \<open>Select the document or continuation case from its encoded marker. Used in
  step_programH.\<close>
lemma dispatchH: "(jobOKH t) \<turnstile>\<^sub>L (jobCodeH t) \<longmapsto> (\<lambda>j. wire (jobStateH j))"
proof -
 let ?g = "\<lambda>j. case j of Inl d \<Rightarrow> symbolL (output_cells t) (hd (encodeDoc d)) | Inr r \<Rightarrow> markerH t"
 let ?b = "\<lambda>j. case j of Inl d \<Rightarrow> outL t (tl (encodeDoc d)) | Inr r \<Rightarrow> wire r"
 have pair: "(jobOKH t) \<turnstile>\<^sub>L (jobCodeH t) \<longmapsto> (\<lambda>j. PairL (?g j) (?b j))"
 proof (rule builds_change[OF builds_id])
  fix j :: jobH
  have ne: "encodeDoc d \<noteq> []" for d by (simp add: encodeDoc_def writeRefs_def)
  show "jobCodeH t j = PairL (?g j) (?b j)"
    by (cases j; simp; metis hd_Cons_tl listL.simps(2) ne)
 qed
 show ?thesis
   apply (rule builds_equal[OF builds_left[OF pair], where a="markerH t"])
   apply (rule builds_change[OF builds_weaken[OF builds_right[OF pair]]])
   subgoal by simp
   subgoal for j by (cases j) (auto simp: marker_diffH)
   apply (rule builds_cong[OF initialH[where t=t], where f=leftW])
   by (rename_tac j, case_tac j, auto simp: leftW_def)+
qed

text \<open>Construct a single program that handles both the initial and subsequent output
  jobs. Used in rendererW_proved.\<close>
theorem step_programH:
 "(jobOKH t) \<turnstile>\<^sub>L (jobCodeH t) \<longmapsto> (\<lambda>j. transitionH t (jobStateH j))"
 using builds_seq[OF dispatchH[where t=t] C_transitionH[where t=t]] by (simp only: wire_datumL_def)

end
