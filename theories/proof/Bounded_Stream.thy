theory Bounded_Stream
  imports Wire LBATG_Productions.LBATG_Transducer
begin

text \<open>Specialize the finite-table contract to the injective source
  code used by the document machine.\<close>
abbreviation tableComputesW where
 "tableComputesW S F \<equiv> tableComputesG S (symbolL S) F"

text \<open>Enumerate the reachable control and alphabet choices as rows. This turns the local
  machine specification into the explicit table contract. Used in unicode_table.\<close>
theorem machine_table:
 assumes "wordMachineL S F"
 shows "tableComputesW S F"
proof -
 obtain p K Q where ctl: "finite_control Q UNIV UNIV machineS"
     and tab: "finite (finite_table Q UNIV machineS)"
     and exec: "\<And>xs. set xs \<subseteq> S \<Longrightarrow> successfulL Q p (K * Suc (length xs))
                         (sourceBitsL S xs) (F xs)"
   using assms unfolding wordMachineL_def by blast
 obtain rows where rows: "set rows = finite_table Q UNIV machineS"
   using finite_list[OF tab] by blast
 show ?thesis by (rule table_from_rows[OF ctl rows exec])
qed

end
