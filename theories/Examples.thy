theory Examples
  imports Machine
begin

section \<open>Raw input regression runs\<close>

text \<open>These finite tests use the very same transition table with five
  columns per input scalar plus a constant reserve rather than sweeping
  the conservative worst-case padding. Neither timeout nor an undefined
  transition in a non-accepting state counts as success.\<close>

definition cm_trial :: cm_machine where
  "cm_trial = Transducer 5 (input_track cm_lbt) (line_track cm_lbt)
    (inject_raw cm_lbt) (extract_raw cm_lbt) (inject_line cm_lbt) (body cm_lbt)"

lemma sample_table: "local_table cm_trial = local_table cm_lbt"
  by (simp only: cm_trial_def code_of_def transducer.sel)

type_synonym trial_cfg = "((cm_lane,cm_cell) location,cm_lane,cm_cell) machine_config"
fun local_trial :: "nat \<Rightarrow> trial_cfg \<Rightarrow> (nat \<times> html) option" where
  "local_trial 0 c = None"
| "local_trial (Suc fuel) c = (case stepL (local_table cm_lbt) c of
     None \<Rightarrow> (case control c of Accept \<Rightarrow> Some (tape_size c, result c) | _ \<Rightarrow> None)
   | Some d \<Rightarrow> local_trial fuel d)"

definition raw_case :: "source \<Rightarrow> html \<Rightarrow> (nat \<times> nat \<times> bool) option" where
  "raw_case xs ys = map_option (\<lambda>(sz,z). (sz,length z,z=ys))
     (local_trial 12000000 (initial cm_trial xs))"

abbreviation nl :: source where "nl \<equiv> [scalar_of 10]"
abbreviation dq :: source where "dq \<equiv> [scalar_of 34]"

definition reference_example :: "nat \<Rightarrow> source" where
  "reference_example m = ascii ''[a]'' @ concat (replicate (m-1) (ascii '' [a]'')) @ nl @ nl @ ascii ''[a]: '' @ replicate m (scalar_of 97)"

definition reference_expected :: "nat \<Rightarrow> html" where
  "reference_expected m = (let anchor = ascii ''<a href='' @ dq @ replicate m (scalar_of 97) @ dq @ ascii ''>a</a>''
    in ascii ''<p>'' @ anchor @ concat (replicate (m-1) (scalar_of 32 # anchor)) @ ascii ''</p>'' @ nl)"

lemma example_length:
  assumes "0<m"
  shows "length (reference_example m) = 5*m + 6"
proof -
  have space: "length (concat (replicate n (ascii '' [a]''))) = 4*n" for n
    by (induction n; simp add: ascii_def)
  show ?thesis unfolding reference_example_def
    by (simp only: length_append space length_replicate; simp add: ascii_def; use assms in linarith)
qed

theorem reference_work_bound:
  assumes "0<m" "reachL (local_table cm_lbt) (initial cm_lbt (reference_example m)) t"
  shows "tape_size t = 46000000 * (5*m + 7)"
  using reachable_bounds(2)[OF cm_proper assms(2)]
  by (simp add: example_length[OF assms(1)] cm_factor)

definition raw_cases :: "(source \<times> html) list" where
  "raw_cases = [([],[]), (ascii ''*x*'', ascii ''<p><em>x</em></p>'' @ nl),
     (ascii ''[x][a]'' @ nl @ nl @ ascii ''[a]: /first'' @ nl @ ascii ''[a]: /second'',
      ascii ''<p><a href='' @ dq @ ascii ''/first'' @ dq @ ascii ''>x</a></p>'' @ nl),
     (ascii ''a'' @ [scalar_of 13, scalar_of 10, scalar_of 0, scalar_of 128512],
      ascii ''<p>a'' @ nl @ [scalar_of 65533, scalar_of 128512] @ ascii ''</p>'' @ nl),
     (ascii ''![a ![b](v)](u)'', ascii ''<p><img src='' @ dq @ ascii ''u'' @ dq @ ascii '' alt='' @ dq @ ascii ''a b'' @ dq @ ascii '' /></p>'' @ nl),
     (ascii ''[x](a b)'', ascii ''<p>[x](a b)</p>'' @ nl),
     (ascii ''[a]: /foo'' @ nl @ ascii ''==='', ascii ''<p>===</p>'' @ nl),
     (ascii ''[a]: /foo'' @ nl @ ascii ''[a]'' @ nl @ ascii ''---'',
        ascii ''<h2><a href='' @ dq @ ascii ''/foo'' @ dq @ ascii ''>a</a></h2>'' @ nl),
     (ascii ''> - *a*'',ascii ''<blockquote>'' @ nl @ ascii ''<ul>'' @ nl @ ascii ''<li><em>a</em></li>'' @ nl @ ascii ''</ul>'' @ nl @ ascii ''</blockquote>'' @ nl),
     (ascii ''~~~js'' @ nl @ ascii ''<x>'' @ nl @ ascii ''~~~'',
        ascii ''<pre><code class='' @ dq @ ascii ''language-js'' @ dq @ ascii ''>&lt;x&gt;'' @ nl @ ascii ''</code></pre>'' @ nl)]
       @ map (\<lambda>m. (reference_example m, reference_expected m)) [1,2,5,10]"

definition raw_checks :: "unit \<Rightarrow> bool" where
  "raw_checks u = list_all (\<lambda>(x,y). raw_case x y = Some (5*(length x+1), length y, True)) raw_cases"

ML_val \<open>if @{code raw_checks} () then () else error "raw stepL regression"\<close>

end
