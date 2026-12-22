theory LBT
  imports Splicing Averaging
begin

section \<open>Linear bounded transducers\<close>

text \<open>The relation @{const computesL} records accepting computations;
  @{thm computesL_time} recovers their exact transition counts. The bound
  @{thm spaceL} applies even to nonterminating runs. For lower bounds,
  @{thm splice} and @{thm sum_cuts} reason about local runs independently
  of any particular input encoding or grammar.\<close>

end
