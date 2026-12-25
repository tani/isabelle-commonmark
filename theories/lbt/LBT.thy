theory LBT
  imports Splicing Crossing_Counting
begin

section \<open>Linear bounded transducers\<close>

text \<open>The relation @{const computesL} records accepting computations;
  @{thm computesL_time} recovers their exact transition counts. The bound
  @{thm reachL_space} applies even to nonterminating runs. For lower bounds,
  @{thm passes_splice} and @{thm crossing_lower_bound} reason about local runs independently
  of any particular input encoding or grammar.\<close>

end
