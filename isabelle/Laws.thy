theory Laws
imports CommonMark
begin

section \<open>Judgements and equational laws\<close>

abbreviation runs :: "tables \<Rightarrow> flow \<Rightarrow> datum \<Rightarrow> datum \<Rightarrow> bool"
  ("_ \<turnstile>\<^sub>g _ \<bullet> _ \<Down> _" [51,51,51,51] 50)
  where "t \<turnstile>\<^sub>g f \<bullet> x \<Down> y \<equiv> evaluate t f x = Some y"

lemma sequence_iff:
  "t \<turnstile>\<^sub>g f \<rhd> g \<bullet> x \<Down> z \<longleftrightarrow>
   (\<exists>y. (t \<turnstile>\<^sub>g f \<bullet> x \<Down> y) \<and> (t \<turnstile>\<^sub>g g \<bullet> y \<Down> z))"
  by (cases "evaluate t f x") auto

lemma pairing_iff:
  "t \<turnstile>\<^sub>g \<langle>f,g\<rangle> \<bullet> x \<Down> PairD y z \<longleftrightarrow>
   (t \<turnstile>\<^sub>g f \<bullet> x \<Down> y) \<and> (t \<turnstile>\<^sub>g g \<bullet> x \<Down> z)"
  by (cases "evaluate t f x"; cases "evaluate t g x") auto

lemma sequence_assoc:
  "evaluate t ((f \<rhd> g) \<rhd> h) x = evaluate t (f \<rhd> g \<rhd> h) x"
  by (cases "evaluate t f x") simp_all

lemma share_input:
  "evaluate t (f \<rhd> \<langle>g,h\<rangle>) x = evaluate t \<langle>f \<rhd> g, f \<rhd> h\<rangle> x"
  by (cases "evaluate t f x") simp_all

text \<open>Regression checks for the concrete syntax and the original core term.\<close>
lemma elaborated_grammar:
  "grammar = Seq Normalize (Seq Extract
    (Seq (Both Second (Seq (Both (Seq Second Presence) First) (Each BuildTree))) Document))"
  by (simp only: grammar_def forest_def)

lemma wrong_order: "\<not> (Source \<turnstile> Extract \<rhd> Normalize \<longrightarrow>\<^sub>g Syntax)"
  by (auto elim: typed.cases)


text \<open>Exercise the declaration checker itself. No probe is installed.\<close>
local_setup \<open>fn ctxt =>
  let
    fun reject rhs expected =
      (case Exn.capture (CM_Production.declare
          (((Binding.name "probe", "Source"), "Syntax"), rhs)) ctxt of
        Exn.Exn (ERROR msg) =>
          if String.isSubstring expected msg then () else error msg
      | Exn.Exn exn => Exn.reraise exn
      | Exn.Res _ => error ("Unexpectedly accepted " ^ rhs))
    val _ = reject "Extract \<rhd> Normalize" "Ill-typed production"
    val _ = reject "if True then grammar else Document" "Not a grammar production"
    val _ = reject "missing_rule" "Expected a closed"
  in ctxt end\<close>
end
