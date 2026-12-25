theory Interpreter_Checks
  imports RTG.Well_Formedness_Code
begin

section \<open>Executable checks at the rank and capacity boundaries\<close>

text \<open>The final body in the first loop is allowed to leave its rank
  unchanged. The second loop has two full stacks of height one, and uses
  all three units of fuel. Its last iteration writes only the stop flag.\<close>

definition interpreter_checks :: "unit \<Rightarrow> bool" where
  "interpreter_checks u = (let
     bits = (\<lambda>r. Grammar 3 () id () r :: (unit,unit,bool,bool,bool) grammar);
     test = (\<lambda>p. execute (bits [((),inline_rhs p)]) []);
     empty = (\<lambda>_. []) :: (bool option, bool) store;
     until = (\<lambda>v. v None = None);
     body = Predict (\<lambda>v.
       if v (Some True) \<noteq> None then Discard (Some True) ;; Yield True
       else if v (Some False) \<noteq> None then Discard (Some False) ;; Yield False
       else Store None True ;; Yield True);
     last = Repeat (Consume None) until (Store None True);
     both = Repeat (Consume2 (Some True) (Some False)) until body;
     grow = Repeat (Accumulate None) (\<lambda>v. v None \<noteq> Some True)
       (Predict (\<lambda>v. Store None (v None \<noteq> None)));
     result = (\<lambda>B p s. map_option (\<lambda>(y,t,k). (y,t None,k)) (evaluate B p s))
   in result 1 last empty = Some ([] :: bool list,[True],1) \<and>
      result 1 both (empty(Some True := [True], Some False := [False])) =
        Some ([True,False,True],[True],1) \<and>
      result 2 grow empty = Some ([] :: bool list,[True,False],2) \<and>
      result 1 grow empty = (None :: (bool list \<times> bool list \<times> nat) option) \<and>
      test (Discard ()) = None \<and> test (Store () True ;; Store () True) = None \<and>
      test (Repeat (Consume ()) (\<lambda>_. True) Silent) = None \<and>
      test (Yield True ;; Yield False) = Some [True,False] \<and>
      execute (bits []) [] = None \<and> execute (bits [((),Call ())]) [] = None \<and>
      execute (bits [((),Observe (\<lambda>v. if v () = None then Terminal Epsilon else Call ()))]) [] = None \<and>
      execute (Grammar 3 () (\<lambda>_. False) () [((),Terminal Epsilon)]) [True] = (None :: bool list option))"

ML_val \<open>if @{code interpreter_checks} () then () else error "RTG execution boundary checks"\<close>

end
