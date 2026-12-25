theory Unicode_Scalar
  imports "HOL-Library.Code_Target_Nat"
begin

text \<open>Unicode scalar values, including zero. CommonMark 2.3 replaces zero at
  the normalization stage, not at the input boundary.\<close>

definition scalar_valid :: "nat \<Rightarrow> bool" where
  "scalar_valid n = (n \<le> 1114111 \<and> (n < 55296 \<or> 57344 \<le> n))"

typedef scalar = "{n. scalar_valid n}"
  morphisms point Abs_scalar
  by (rule exI[of _ 0]) (simp add: scalar_valid_def)

setup_lifting type_definition_scalar

lemma point_valid [simp]: "scalar_valid (point c)"
  using point by simp

instance scalar :: finite
proof
  have "finite {n. scalar_valid n}"
    by (rule finite_subset[of _ \<open>{..1114111::nat}\<close>]) (auto simp: scalar_valid_def)
  then show "finite (UNIV :: scalar set)"
    by (rule finite_surj[where f=Abs_scalar]) (metis image_eqI point point_inverse subsetI)
qed

lift_definition scalar_of :: "nat \<Rightarrow> scalar" is
  "\<lambda>n. if scalar_valid n then n else 65533"
  by (auto simp: scalar_valid_def)

lemma point_scalar_of:
  "point (scalar_of n) = (if scalar_valid n then n else 65533)"
  by (rule scalar_of.rep_eq)

lemma scalar_of_point [simp]: "scalar_of (point c) = c"
  by (simp add: point_inject[symmetric] point_scalar_of)

instantiation scalar :: equal
begin
lift_definition equal_scalar :: "scalar \<Rightarrow> scalar \<Rightarrow> bool" is "(=)" .
instance by standard (simp add: equal_scalar.rep_eq point_inject)
end

type_synonym source = "scalar list"
type_synonym html = "scalar list"

end
