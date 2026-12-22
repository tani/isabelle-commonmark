theory Spec_Emphasis
  imports CommonMark_Base.Vocabulary
begin

section \<open>CommonMark 6.2: emphasis and strong emphasis\<close>

text \<open>Pieces of a leaf's inline stream as seen by emphasis resolution. An
  @{text Atom} is an already resolved inline (text, code span, raw HTML, link,
  image, break, escaped delimiter). A @{text Run} is a maximal delimiter run
  of @{text "*"} or @{text "_"}: the delimiter, its ORIGINAL length, and the
  flags "can open" and "can close" computed by @{text spec_flank}.\<close>

datatype spec_piece = Atom inline | Run scalar nat bool bool

subsection \<open>Delimiter runs and flanking (section 6.2, definitions)\<close>

text \<open>@{text None} is the beginning or the end of the leaf, which counts as
  Unicode whitespace. Unicode punctuation is the P and S general categories.\<close>

definition emph_space :: "scalar option \<Rightarrow> bool" where
  "emph_space x = (case x of None \<Rightarrow> True | Some c \<Rightarrow> unicode_space c)"

definition emph_punct :: "scalar option \<Rightarrow> bool" where
  "emph_punct x = (case x of None \<Rightarrow> False
     | Some c \<Rightarrow> ascii_punct c \<or> unicode_punct c)"

definition emph_star :: scalar where "emph_star = scalar_of 42"
definition emph_under :: scalar where "emph_under = scalar_of 95"

definition emph_delim :: "scalar \<Rightarrow> bool" where
  "emph_delim d = (d = emph_star \<or> d = emph_under)"

text \<open>Left-flanking: (1) not followed by whitespace and either (2a) not
  followed by punctuation or (2b) followed by punctuation and preceded by
  whitespace or punctuation.\<close>

definition emph_left_flanking :: "scalar option \<Rightarrow> scalar option \<Rightarrow> bool" where
  "emph_left_flanking p n =
     (\<not> emph_space n \<and> (\<not> emph_punct n \<or> (emph_punct n \<and> (emph_space p \<or> emph_punct p))))"

text \<open>Right-flanking: (1) not preceded by whitespace and either (2a) not
  preceded by punctuation or (2b) preceded by punctuation and followed by
  whitespace or punctuation.\<close>

definition emph_right_flanking :: "scalar option \<Rightarrow> scalar option \<Rightarrow> bool" where
  "emph_right_flanking p n =
     (\<not> emph_space p \<and> (\<not> emph_punct p \<or> (emph_punct p \<and> (emph_space n \<or> emph_punct n))))"

text \<open>Rules 1 to 8 (a single or double delimiter can open resp. close
  emphasis resp. strong emphasis under the same conditions). @{text "*"}
  opens iff left-flanking and closes iff right-flanking. @{text "_"} opens iff
  left-flanking and either not right-flanking or preceded by punctuation, and
  closes iff right-flanking and either not left-flanking or followed by
  punctuation.\<close>

definition emph_can_open :: "scalar option \<Rightarrow> scalar \<Rightarrow> scalar option \<Rightarrow> bool" where
  "emph_can_open p d n =
     (emph_left_flanking p n \<and>
       (d = emph_star \<or> (d = emph_under \<and>
          (\<not> emph_right_flanking p n \<or> emph_punct p))))"

definition emph_can_close :: "scalar option \<Rightarrow> scalar \<Rightarrow> scalar option \<Rightarrow> bool" where
  "emph_can_close p d n =
     (emph_right_flanking p n \<and>
       (d = emph_star \<or> (d = emph_under \<and>
          (\<not> emph_left_flanking p n \<or> emph_punct n))))"

text \<open>@{text "spec_flank p d n o c"}: for a delimiter run of @{text d}
  preceded by the character @{text p} and followed by @{text n} (outside the
  run), @{text o} is "can open" and @{text c} is "can close". The delimiter
  must be @{text "*"} or @{text "_"}.\<close>

definition spec_flank ::
  "scalar option \<Rightarrow> scalar \<Rightarrow> scalar option \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "spec_flank p d n co cc =
     (emph_delim d \<and> co = emph_can_open p d n \<and> cc = emph_can_close p d n)"

subsection \<open>Resolution state\<close>

text \<open>The state is the left context of the item being read, in document
  order. @{text EDone} holds finished material. @{text "ELive d orig n cc"}
  is a delimiter run that is still a potential opener: delimiter, ORIGINAL run
  length (used by the multiple-of-3 restriction), RESIDUAL count @{text "n > 0"}
  of delimiters not yet used up (used to choose strong or plain emphasis and
  for the literal text left over) and its can-close flag. Used delimiters are
  taken from the inner end: residue of an opener stays left of the new node,
  residue of a closer stays right of it.\<close>

datatype emph_item = EDone "inline list" | ELive scalar nat nat bool

fun emph_flatten :: "emph_item list \<Rightarrow> inline list" where
  "emph_flatten [] = []"
| "emph_flatten (EDone ins # xs) = ins @ emph_flatten xs"
| "emph_flatten (ELive d orig n cc # xs) = Text (replicate n d) # emph_flatten xs"

subsection \<open>Admissible openers (rules 1 to 12)\<close>

text \<open>Rules 9 and 10: if the closer can both open and close or the opener
  can both open and close, the sum of the ORIGINAL lengths of the two
  delimiter runs must not be a multiple of 3 unless both lengths are
  multiples of 3. (Items on the left context can open by construction.)\<close>

definition emph_sum_ok :: "bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "emph_sum_ok closer_opens opener_closes lo lc =
     ((closer_opens \<or> opener_closes) \<longrightarrow>
        (lo + lc) mod 3 \<noteq> 0 \<or> (lo mod 3 = 0 \<and> lc mod 3 = 0))"

text \<open>@{text "emph_admissible d orig co x"}: left-context item @{text x} may
  open for a closer of delimiter @{text d} whose run has original length
  @{text orig} and can-open flag @{text co}: same delimiter character
  (rules 9, 10), delimiters remaining, and the restriction above. Opener and
  closer belong to separate runs because the closer is never on the left
  context while its opener is sought.\<close>

definition emph_admissible :: "scalar \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> emph_item \<Rightarrow> bool" where
  "emph_admissible d orig co x =
     (case x of ELive d' lo n cc \<Rightarrow> d' = d \<and> 0 < n \<and> emph_sum_ok co cc lo orig
              | EDone _ \<Rightarrow> False)"

text \<open>Rule 16 (and the "minimal nesting" part of rule 13): the opener is the
  LATEST admissible one, i.e. no admissible item lies between it and the
  closer.\<close>

definition emph_latest ::
  "emph_item list \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> emph_item list \<Rightarrow> emph_item \<Rightarrow>
   emph_item list \<Rightarrow> bool" where
  "emph_latest st d orig co pre x mid =
     (st = pre @ x # mid \<and> emph_admissible d orig co x \<and>
      (\<forall>y \<in> set mid. \<not> emph_admissible d orig co y))"

text \<open>Rules 13 and 14: a match uses two delimiters (strong emphasis) when
  both opener and closer still have at least two, otherwise one (plain
  emphasis). In @{text "***a***"} the strong node is therefore built first and
  the remaining single delimiters then wrap it in plain emphasis, giving
  @{text "<em><strong>a</strong></em>"}.\<close>
definition emph_uses :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "emph_uses n m k =
     ((2 \<le> n \<and> 2 \<le> m \<and> k = 2) \<or> (\<not> (2 \<le> n \<and> 2 \<le> m) \<and> k = 1))"
definition emph_wrap :: "nat \<Rightarrow> inline list \<Rightarrow> inline" where
  "emph_wrap k xs = (if k = 2 then Strong xs else Emphasis xs)"

definition emph_residue :: "scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> emph_item list" where
  "emph_residue d lo n cc k = (if k < n then [ELive d lo (n - k) cc] else [])"

text \<open>Everything strictly between opener and closer leaves the delimiter
  stack: remaining delimiter runs there become literal text (rules 15, 16;
  overlapping spans never both survive).\<close>

definition emph_after ::
  "emph_item list \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> emph_item list \<Rightarrow>
   emph_item list" where
  "emph_after pre d lo n cc k mid =
     pre @ emph_residue d lo n cc k @ [EDone [emph_wrap k (emph_flatten mid)]]"

subsection \<open>Processing delimiter runs in order\<close>

text \<open>@{text "emph_go st cur ps r"}: reading the remaining pieces
  @{text ps} with left context @{text st} yields the final inlines @{text r}.
  When @{text cur} is @{text None}, the next piece is read; the earliest
  unprocessed potential closer is always the next one (rule 15: when spans
  overlap the first, i.e. the one that closes first, wins). When @{text cur}
  is @{text "Some (ECur d orig m co)"}, a closer run (delimiter @{text d},
  original length @{text orig}, residual @{text "m > 0"}, can-open @{text co})
  is being matched against the left context and is retried with its residue
  after each match. Atoms (code spans, links, images, raw HTML, escapes,
  breaks, text; rule 17) are opaque, so no emphasis crosses or splits them.
  A run that can neither open nor close is literal text. A closer without an
  admissible opener stays literal, but remains a potential opener if it can
  open. Leftover delimiters are separate @{text Text} nodes, one per run.\<close>

datatype emph_cur = ECur scalar nat nat bool

inductive emph_go ::
  "emph_item list \<Rightarrow> emph_cur option \<Rightarrow> spec_piece list \<Rightarrow> inline list \<Rightarrow> bool"
where
  emph_eof: "emph_go st None [] (emph_flatten st)"
| emph_atom:
    "emph_go (st @ [EDone [a]]) None ps r \<Longrightarrow> emph_go st None (Atom a # ps) r"
| emph_inert:
    "\<lbrakk> 0 < n; \<not> co; \<not> cc;
       emph_go (st @ [EDone [Text (replicate n d)]]) None ps r \<rbrakk>
     \<Longrightarrow> emph_go st None (Run d n co cc # ps) r"
| emph_opener:
    "\<lbrakk> 0 < n; co; \<not> cc; emph_go (st @ [ELive d n n False]) None ps r \<rbrakk>
     \<Longrightarrow> emph_go st None (Run d n co cc # ps) r"
| emph_closer:
    "\<lbrakk> 0 < n; cc; emph_go st (Some (ECur d n n co)) ps r \<rbrakk>
     \<Longrightarrow> emph_go st None (Run d n co cc # ps) r"
| emph_more:
    "\<lbrakk> emph_latest st d orig co pre (ELive d lo n opcc) mid;
       emph_uses n m k; k < m;
       emph_go (emph_after pre d lo n opcc k mid) (Some (ECur d orig (m - k) co)) ps r \<rbrakk>
     \<Longrightarrow> emph_go st (Some (ECur d orig m co)) ps r"
| emph_last:
    "\<lbrakk> emph_latest st d orig co pre (ELive d lo n opcc) mid;
       emph_uses n m k; k = m;
       emph_go (emph_after pre d lo n opcc k mid) None ps r \<rbrakk>
     \<Longrightarrow> emph_go st (Some (ECur d orig m co)) ps r"
| emph_fail_open:
    "\<lbrakk> 0 < m; co; \<forall>x \<in> set st. \<not> emph_admissible d orig co x;
       emph_go (st @ [ELive d orig m True]) None ps r \<rbrakk>
     \<Longrightarrow> emph_go st (Some (ECur d orig m co)) ps r"
| emph_fail_text:
    "\<lbrakk> 0 < m; \<not> co; \<forall>x \<in> set st. \<not> emph_admissible d orig co x;
       emph_go (st @ [EDone [Text (replicate m d)]]) None ps r \<rbrakk>
     \<Longrightarrow> emph_go st (Some (ECur d orig m co)) ps r"

text \<open>Resolution of the delimiter runs of one leaf (or of the content of one
  link or image, which is resolved before the enclosing leaf continues).\<close>

definition spec_emphasis :: "spec_piece list \<Rightarrow> inline list \<Rightarrow> bool" where
  "spec_emphasis ps r = emph_go [] None ps r"

end
