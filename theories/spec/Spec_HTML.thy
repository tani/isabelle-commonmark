theory Spec_HTML
  imports CommonMark_Base.Vocabulary
begin

section \<open>CommonMark 6.6 and 4.6: raw HTML grammar\<close>

text \<open>Lexical building blocks. Line endings inside inline HTML are LF because
  the source has been normalized. All predicates are pure grammar judgments
  over scalar lists; they relate a complete lexeme to nothing else.\<close>

definition html_lf :: source where
  "html_lf = ascii [CHR 0x0A]"

definition html_ch :: "char \<Rightarrow> scalar" where
  "html_ch c = scalar_of (of_char c)"

definition html_lower :: "scalar \<Rightarrow> scalar" where
  "html_lower c = (if 65 \<le> point c \<and> point c \<le> 90 then scalar_of (point c + 32) else c)"

text \<open>Spaces, tabs and at most one line ending (6.6, attribute and tag
  whitespace). The variant without the non-emptiness requirement is optional
  whitespace.\<close>

definition html_ows :: "source \<Rightarrow> bool" where
  "html_ows xs = (\<exists>a b c. xs = a @ b @ c \<and> list_all horizontal a \<and>
      (b = [] \<or> b = html_lf) \<and> list_all horizontal c)"

definition html_ws :: "source \<Rightarrow> bool" where
  "html_ws xs = (xs \<noteq> [] \<and> html_ows xs)"

definition html_contains :: "source \<Rightarrow> source \<Rightarrow> bool" where
  "html_contains xs pat = (\<exists>a b. xs = a @ pat @ b)"

text \<open>Tag name: ASCII letter followed by letters, digits or hyphens.\<close>

definition html_tag_name :: "source \<Rightarrow> bool" where
  "html_tag_name xs = (\<exists>c cs. xs = c # cs \<and> ascii_alpha c \<and>
      list_all (\<lambda>d. ascii_alnum d \<or> d = html_ch (CHR ''-'')) cs)"

text \<open>Attribute name: a letter, underscore or colon, then letters, digits,
  underscore, period, colon or hyphen.\<close>

definition html_attr_name :: "source \<Rightarrow> bool" where
  "html_attr_name xs = (\<exists>c cs. xs = c # cs \<and>
      (ascii_alpha c \<or> c = html_ch (CHR ''_'') \<or> c = html_ch (CHR '':'')) \<and>
      list_all (\<lambda>d. ascii_alnum d \<or> d = html_ch (CHR ''_'') \<or> d = html_ch (CHR ''.'') \<or>
                    d = html_ch (CHR '':'') \<or> d = html_ch (CHR ''-'')) cs)"

text \<open>Attribute values: unquoted (nonempty, none of space, tab, line ending,
  quotes, @{text "= < > `"}), single-quoted, double-quoted.\<close>

definition html_unquoted :: "source \<Rightarrow> bool" where
  "html_unquoted xs = (xs \<noteq> [] \<and> list_all (\<lambda>c. \<not> horizontal c \<and> [c] \<noteq> html_lf \<and>
      c \<noteq> html_ch (CHR 0x22) \<and> c \<noteq> html_ch (CHR 0x27) \<and> c \<noteq> html_ch (CHR ''='') \<and>
      c \<noteq> html_ch (CHR ''<'') \<and> c \<noteq> html_ch (CHR ''>'') \<and> c \<noteq> html_ch (CHR 0x60)) xs)"

definition html_quoted :: "scalar \<Rightarrow> source \<Rightarrow> bool" where
  "html_quoted q xs = (\<exists>b. xs = q # b @ [q] \<and> q \<notin> set b)"

definition html_attr_value :: "source \<Rightarrow> bool" where
  "html_attr_value xs = (html_unquoted xs \<or> html_quoted (html_ch (CHR 0x27)) xs \<or>
      html_quoted (html_ch (CHR 0x22)) xs)"

definition html_attr_spec :: "source \<Rightarrow> bool" where
  "html_attr_spec xs = (\<exists>w1 w2 v. xs = w1 @ ascii ''='' @ w2 @ v \<and>
      html_ows w1 \<and> html_ows w2 \<and> html_attr_value v)"

definition html_attribute :: "source \<Rightarrow> bool" where
  "html_attribute xs = (\<exists>w n s. xs = w @ n @ s \<and> html_ws w \<and> html_attr_name n \<and>
      (s = [] \<or> html_attr_spec s))"

section \<open>Inline tags\<close>

text \<open>Open tag with a given tag name.\<close>

definition html_open_named :: "source \<Rightarrow> source \<Rightarrow> bool" where
  "html_open_named nm xs = (\<exists>as w sl. html_tag_name nm \<and> list_all html_attribute as \<and>
      html_ows w \<and> (sl = [] \<or> sl = ascii ''/'') \<and>
      xs = ascii ''<'' @ nm @ concat as @ w @ sl @ ascii ''>'')"

definition html_open_tag :: "source \<Rightarrow> bool" where
  "html_open_tag xs = (\<exists>nm. html_open_named nm xs)"

definition html_closing_tag :: "source \<Rightarrow> bool" where
  "html_closing_tag xs = (\<exists>nm w. html_tag_name nm \<and> html_ows w \<and>
      xs = ascii ''</'' @ nm @ w @ ascii ''>'')"

text \<open>Comment: @{text "<!-->"}, @{text "<!--->"}, or @{text "<!--"} body
  @{text "-->"} with no @{text "-->"} inside the body.\<close>

definition html_comment :: "source \<Rightarrow> bool" where
  "html_comment xs = (xs = ascii ''<!-->'' \<or> xs = ascii ''<!--->'' \<or>
      (\<exists>b. xs = ascii ''<!--'' @ b @ ascii ''-->'' \<and> \<not> html_contains b (ascii ''-->'')))"

definition html_pi :: "source \<Rightarrow> bool" where
  "html_pi xs = (\<exists>b. xs = ascii ''<?'' @ b @ ascii ''?>'' \<and> \<not> html_contains b (ascii ''?>''))"

definition html_declaration :: "source \<Rightarrow> bool" where
  "html_declaration xs = (\<exists>c b. xs = ascii ''<!'' @ [c] @ b @ ascii ''>'' \<and>
      ascii_alpha c \<and> html_ch (CHR ''>'') \<notin> set b)"

definition html_cdata :: "source \<Rightarrow> bool" where
  "html_cdata xs = (\<exists>b. xs = ascii ''<![CDATA['' @ b @ ascii '']]>'' \<and>
      \<not> html_contains b (ascii '']]>''))"

text \<open>A complete raw inline HTML lexeme (6.6).\<close>

definition spec_html_inline :: "source \<Rightarrow> bool" where
  "spec_html_inline xs = (html_open_tag xs \<or> html_closing_tag xs \<or> html_comment xs \<or>
      html_pi xs \<or> html_declaration xs \<or> html_cdata xs)"


section \<open>HTML blocks (4.6)\<close>

definition html_block_names :: "string list" where
  "html_block_names = [''address'', ''article'', ''aside'', ''base'', ''basefont'',
    ''blockquote'', ''body'', ''caption'', ''center'', ''col'', ''colgroup'', ''dd'',
    ''details'', ''dialog'', ''dir'', ''div'', ''dl'', ''dt'', ''fieldset'', ''figcaption'',
    ''figure'', ''footer'', ''form'', ''frame'', ''frameset'', ''h1'', ''h2'', ''h3'', ''h4'',
    ''h5'', ''h6'', ''head'', ''header'', ''hr'', ''html'', ''iframe'', ''legend'', ''li'',
    ''link'', ''main'', ''menu'', ''menuitem'', ''nav'', ''noframes'', ''ol'', ''optgroup'',
    ''option'', ''p'', ''param'', ''search'', ''section'', ''summary'', ''table'', ''tbody'',
    ''td'', ''tfoot'', ''th'', ''thead'', ''title'', ''tr'', ''track'', ''ul'']"

definition html_raw_names :: "string list" where
  "html_raw_names = [''pre'', ''script'', ''style'', ''textarea'']"

text \<open>Case-insensitive (ASCII) equality with a lowercase name from a list.\<close>

definition html_name_in :: "string list \<Rightarrow> source \<Rightarrow> bool" where
  "html_name_in names xs = (\<exists>s\<in>set names. map html_lower xs = ascii s)"

definition html_begins :: "source \<Rightarrow> source \<Rightarrow> bool" where
  "html_begins l pat = (\<exists>r. l = pat @ r)"

definition html_blank_line :: "source \<Rightarrow> bool" where
  "html_blank_line l = list_all horizontal l"

text \<open>Start conditions of types 1 to 7, without the first-match restriction.\<close>

definition html_cond1 :: "source \<Rightarrow> bool" where
  "html_cond1 l = (\<exists>nm r. l = ascii ''<'' @ nm @ r \<and> html_name_in html_raw_names nm \<and>
      (r = [] \<or> horizontal (hd r) \<or> hd r = html_ch (CHR ''>'')))"

definition html_cond2 :: "source \<Rightarrow> bool" where
  "html_cond2 l = html_begins l (ascii ''<!--'')"

definition html_cond3 :: "source \<Rightarrow> bool" where
  "html_cond3 l = html_begins l (ascii ''<?'')"

definition html_cond4 :: "source \<Rightarrow> bool" where
  "html_cond4 l = (\<exists>c r. l = ascii ''<!'' @ c # r \<and> ascii_alpha c)"

definition html_cond5 :: "source \<Rightarrow> bool" where
  "html_cond5 l = html_begins l (ascii ''<![CDATA['')"

definition html_cond6 :: "source \<Rightarrow> bool" where
  "html_cond6 l = (\<exists>sl nm r. (sl = ascii ''<'' \<or> sl = ascii ''</'') \<and> l = sl @ nm @ r \<and>
      html_name_in html_block_names nm \<and>
      (r = [] \<or> horizontal (hd r) \<or> hd r = html_ch (CHR ''>'') \<or>
       html_begins r (ascii ''/>'')))"

definition html_cond7 :: "source \<Rightarrow> bool" where
  "html_cond7 l = (\<exists>t r. l = t @ r \<and> list_all horizontal r \<and>
      ((\<exists>nm. html_open_named nm t \<and> \<not> html_name_in html_raw_names nm) \<or>
       html_closing_tag t))"

definition html_cond :: "nat \<Rightarrow> source \<Rightarrow> bool" where
  "html_cond n l = ((n = 1 \<and> html_cond1 l) \<or> (n = 2 \<and> html_cond2 l) \<or> (n = 3 \<and> html_cond3 l) \<or>
      (n = 4 \<and> html_cond4 l) \<or> (n = 5 \<and> html_cond5 l) \<or> (n = 6 \<and> html_cond6 l) \<or>
      (n = 7 \<and> html_cond7 l))"

text \<open>Type n is the first matching start condition. The input line has its
  initial indentation (at most three columns) already removed.\<close>

definition spec_html_start :: "source \<Rightarrow> nat \<Rightarrow> bool" where
  "spec_html_start l n = (1 \<le> n \<and> n \<le> 7 \<and> html_cond n l \<and> (\<forall>m. 1 \<le> m \<longrightarrow> m < n \<longrightarrow> \<not> html_cond m l))"

text \<open>End conditions. Types 1 to 5: the line contains the terminator. Types 6
  and 7 end before a blank line, which is not part of the block.\<close>

definition spec_html_end :: "nat \<Rightarrow> source \<Rightarrow> bool" where
  "spec_html_end n l = (
      (n = 1 \<and> (\<exists>a nm b. l = a @ ascii ''</'' @ nm @ ascii ''>'' @ b \<and>
                    html_name_in html_raw_names nm)) \<or>
      (n = 2 \<and> html_contains l (ascii ''-->'')) \<or>
      (n = 3 \<and> html_contains l (ascii ''?>'')) \<or>
      (n = 4 \<and> html_contains l (ascii ''>'')) \<or>
      (n = 5 \<and> html_contains l (ascii '']]>'')) \<or>
      ((n = 6 \<or> n = 7) \<and> html_blank_line l))"

end
