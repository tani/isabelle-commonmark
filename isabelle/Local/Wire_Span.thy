theory Wire_Span
imports Wire_Base
begin

instantiation span_cell :: coded
begin

definition wire_span_cell where
 "wire (c::span_cell) = (case c of GlyphToken x \<Rightarrow> doneL (wire x)
   | _ \<Rightarrow> moreL (symbolL (span_alphabet {}) c))"

instance ..
end

lemma wire_glyph [simp]: "wire (GlyphToken x) = doneL (wire x)"
 by (simp add: wire_span_cell_def)

lemma wire_nonglyph: "c \<in> span_alphabet {} \<Longrightarrow> wire c = moreL (symbolL (span_alphabet {}) c)"
 by (cases c) (auto simp: wire_span_cell_def span_alphabet_def)

lemma span_casesW: "(\<exists>n. c = GlyphToken n) \<or> c \<in> span_alphabet {}"
 by (cases c) (auto simp: span_alphabet_def image_iff)

lemma inj_wire_span: "inj (wire :: span_cell \<Rightarrow> datumL)"
proof (rule injI)
 fix x y :: span_cell
 assume e: "wire x = wire y"
 have fin: "finite (span_alphabet {})" by (rule finite_span_alphabet) simp
 have clash: "wire (GlyphToken n) \<noteq> wire z" if a: "z \<in> span_alphabet {}" for z n
  by (simp only: wire_glyph wire_nonglyph[OF a] datumL.inject datumL.distinct, simp)
 have same: "wire (GlyphToken n) = wire (GlyphToken m) \<Longrightarrow> n=m" for n m
  by (simp add: inj_eq[OF inj_wire_nat])
 have reg: "x=y" if a: "x \<in> span_alphabet {}" "y \<in> span_alphabet {}"
   using e unfolding wire_nonglyph[OF a(1)] wire_nonglyph[OF a(2)]
    by (auto intro: inj_onD[OF inj_symbolL[OF fin] _ a(1) a(2)])
 show "x=y" using e span_casesW[of x] span_casesW[of y] by (metis reg same clash)
qed
lemma C_glyph [wired]: "C A f \<Longrightarrow> C A (\<lambda>s. GlyphToken (f s))"
 by (simp only: wire_glyph, rule builds_fork[OF builds_nil])
end
