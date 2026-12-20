theory Wire_Angle
imports Wire_Inline Wire_Markup
begin

section \<open>Autolinks and inline HTML\<close>

lemma C_autoLink_spanW [wired]:
 "C A url \<Longrightarrow> C A body \<Longrightarrow>
  C A (\<lambda>s. enc_span (Link False (Direct (url s,[])) [Plain (body s)]))"
 unfolding enc_span.simps list.map node_sequence.simps address_cells.simps by wire

theorem D_angleStep [wired]:
 "D A s \<Longrightarrow> C A cs \<Longrightarrow> D A (\<lambda>x. angleStep (s x) (cs x))"
 unfolding angleStep_def by wire

end
