theory HTML_Prefix
  imports HTML_Stop Offset_Probes RTG.RTG_Syntax
begin

section \<open>CommonMark 4.6: start conditions 1 to 6 by a fixed window\<close>

text \<open>The decision reads at most sixteen scalars after the stripped
  indentation (the longest case is @{text "</"}, a ten-letter block name and
  the two-scalar follow-up @{text "/>"}). Raw and block names are listed
  independently of the converter. Type 7 is not recognised.\<close>

rtg_render tape_raw_tags :: "string list" where
  "tape_raw_tags" ::=
    "[''pre'', ''script'', ''style'', ''textarea'']"
rtg_end

rtg_render tape_block_tags :: "string list" where
  "tape_block_tags" ::=
    "[''address'', ''article'', ''aside'', ''base'', ''basefont'',
      ''blockquote'', ''body'', ''caption'', ''center'', ''col'', ''colgroup'', ''dd'',
      ''details'', ''dialog'', ''dir'', ''div'', ''dl'', ''dt'', ''fieldset'', ''figcaption'',
      ''figure'', ''footer'', ''form'', ''frame'', ''frameset'', ''h1'', ''h2'', ''h3'', ''h4'',
      ''h5'', ''h6'', ''head'', ''header'', ''hr'', ''html'', ''iframe'', ''legend'', ''li'',
      ''link'', ''main'', ''menu'', ''menuitem'', ''nav'', ''noframes'', ''ol'', ''optgroup'',
      ''option'', ''p'', ''param'', ''search'', ''section'', ''summary'', ''table'', ''tbody'',
      ''td'', ''tfoot'', ''th'', ''thead'', ''title'', ''tr'', ''track'', ''ul'']"
rtg_end

rtg_predicate tape_tagch :: "scalar \<Rightarrow> bool" where
  "tape_tagch c" ::=
    "(ascii_alnum c \<or> c = scalar_of (ASCII ''-''))"
rtg_end

rtg_predicate tape_name_then :: "string list \<Rightarrow> (scalar list \<Rightarrow> bool) \<Rightarrow> scalar list \<Rightarrow> bool" where
  "tape_name_then names P xs" ::=
    "(\<exists>s\<in>set names. map tape_html_lower (take (length s) xs) = ascii s \<and> P (drop (length s) xs))"
rtg_end

rtg_predicate tape_follow1 :: "scalar list \<Rightarrow> bool" where
  "tape_follow1 r" ::=
    "(case r of [] \<Rightarrow> True | d # _ \<Rightarrow> tape_horizontal d \<or> d = scalar_of (ASCII ''>''))"
rtg_end

rtg_predicate tape_follow6 :: "scalar list \<Rightarrow> bool" where
  "tape_follow6 r" ::=
    "(tape_follow1 r \<or> take 2 r = ascii ''/>'')"
rtg_end

rtg_predicate tape_hp1 :: "scalar list \<Rightarrow> bool" where
  "tape_hp1 xs" ::=
    "(case xs of c # r \<Rightarrow> c = scalar_of (ASCII ''<'') \<and> tape_name_then tape_raw_tags tape_follow1 r
      | [] \<Rightarrow> False)"
rtg_end

rtg_predicate tape_hp2 :: "scalar list \<Rightarrow> bool" where
  "tape_hp2 xs" ::=
    "(take 4 xs = ascii ''<!--'')"
rtg_end

rtg_predicate tape_hp3 :: "scalar list \<Rightarrow> bool" where
  "tape_hp3 xs" ::=
    "(take 2 xs = ascii ''<?'')"
rtg_end

rtg_predicate tape_hp4 :: "scalar list \<Rightarrow> bool" where
  "tape_hp4 xs" ::=
    "(case xs of c # b # d # _ \<Rightarrow> c = scalar_of (ASCII ''<'') \<and> b = scalar_of (ASCII ''!'') \<and> ascii_alpha d
      | _ \<Rightarrow> False)"
rtg_end

rtg_predicate tape_hp5 :: "scalar list \<Rightarrow> bool" where
  "tape_hp5 xs" ::=
    "(take 9 xs = ascii ''<![CDATA['')"
rtg_end

rtg_predicate tape_hp6 :: "scalar list \<Rightarrow> bool" where
  "tape_hp6 xs" ::=
    "(case xs of
      [] \<Rightarrow> False
      | c # r \<Rightarrow> c = scalar_of (ASCII ''<'') \<and>
      (tape_name_then tape_block_tags tape_follow6 r \<or>
      (case r of s # r' \<Rightarrow> s = scalar_of (ASCII ''/'') \<and> tape_name_then tape_block_tags tape_follow6 r'
      | [] \<Rightarrow> False)))"
rtg_end

rtg_render tape_html_prefix :: "scalar list \<Rightarrow> nat option" where
  "tape_html_prefix xs" ::=
    "(if tape_hp1 xs then Some 1 else if tape_hp2 xs then Some 2 else if tape_hp3 xs then Some 3
      else if tape_hp4 xs then Some 4 else if tape_hp5 xs then Some 5
      else if tape_hp6 xs then Some 6 else None)"
rtg_end

rtg_fragment html_prefix_probe :: "'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    (nat option \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "html_prefix_probe i dec k" ::=
    bind_top "window i 16" "xs" (\<open>k (tape_html_prefix (map dec xs))\<close>)
rtg_end

lemma html_prefix_observes:
  "length (s i) \<le> n \<Longrightarrow>
     observes n (html_prefix_probe i dec) s (tape_html_prefix (map dec (take 16 (s i))))"
  by (rule observesI) (unfold html_prefix_probe_def; rule window_derives; assumption)

section \<open>A raw-text name starts an open tag\<close>

text \<open>The name of the open tag at the start of the input is the scalar
  after the bracket together with the following name characters. It names a
  raw-text element exactly when a listed raw name is followed by the end of
  the window or a non-name scalar; at most ten scalars are read.\<close>

rtg_predicate tape_open_raw :: "scalar list \<Rightarrow> bool" where
  "tape_open_raw xs" ::=
    "(\<exists>s\<in>set tape_raw_tags.
      map tape_html_lower (take (length s) (drop 1 xs)) = ascii s \<and>
      (case drop (Suc (length s)) xs of [] \<Rightarrow> True | c # _ \<Rightarrow> \<not> tape_tagch c))"
rtg_end

rtg_fragment html_raw_name_probe :: "'i \<Rightarrow> ('a \<Rightarrow> scalar) \<Rightarrow>
    (bool \<Rightarrow> ('i,'a,scalar) phrase) \<Rightarrow> ('i,'a,scalar) phrase" where
  "html_raw_name_probe i dec k" ::=
    bind_top "window i 10" "xs" (\<open>k (tape_open_raw (map dec xs))\<close>)
rtg_end

lemma html_raw_name_observes:
  "length (s i) \<le> n \<Longrightarrow>
     observes n (html_raw_name_probe i dec) s (tape_open_raw (map dec (take 10 (s i))))"
  by (rule observesI) (unfold html_raw_name_probe_def; rule window_derives; assumption)

end