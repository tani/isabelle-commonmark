theory Opening_Chain
  imports RTG.RTG_Syntax Leaf_Classification
begin

section \<open>Chains of container openings\<close>

text \<open>One symbol records each accepted marker. The base-32768 digits
  encode a start number of at most nine decimal places. The control lane
  holds a column residue and the two interrupt flags, or the final leaf
  marker. No line position survives an iteration.\<close>

datatype open_symbol = QuoteOpen | ItemOpen bool scalar scalar scalar scalar

datatype chain_reg = LookingFor scalar bool bool | Decided scalar leaf_tag

datatype chain_sym = CChar scalar | CTag tag_state | COpen open_symbol | CReg chain_reg

datatype chain_lane = ChLine | ChAux | ChTag | ChBlanks | ChStarts | ChControl

instance open_symbol :: finite
proof
  have e: "UNIV = insert QuoteOpen (range (\<lambda>(k,c,h,l,n). ItemOpen k c h l n))"
    by (rule UNIV_eq_I; case_tac x; auto simp: image_iff)
  show "finite (UNIV :: open_symbol set)" by (subst e) simp
qed

instance chain_reg :: finite
proof
  have e: "UNIV = range (\<lambda>(c,i,j). LookingFor c i j) \<union> range (\<lambda>(c,t). Decided c t)"
    by (rule UNIV_eq_I; case_tac x; auto simp: image_iff)
  show "finite (UNIV :: chain_reg set)" by (subst e) simp
qed

instance chain_sym :: finite
proof
  have e: "UNIV = range CChar \<union> range CTag \<union> range COpen \<union> range CReg"
    by (rule UNIV_eq_I; case_tac x; auto)
  show "finite (UNIV :: chain_sym set)" by (subst e) simp
qed

instance chain_lane :: finite
proof
  have e: "UNIV = {ChLine,ChAux,ChTag,ChBlanks,ChStarts,ChControl}"
    by (rule UNIV_eq_I; case_tac x; simp)
  show "finite (UNIV :: chain_lane set)" by (subst e) simp
qed

type_synonym chain_phrase = "(chain_lane,chain_sym,scalar) phrase"
type_synonym chain_store = "(chain_lane,chain_sym) store"

fun chain_char :: "chain_sym \<Rightarrow> scalar" where
  "chain_char (CChar c) = c"
| "chain_char _ = scalar_of 0"

fun chain_tag :: "chain_sym \<Rightarrow> tag_state" where
  "chain_tag (CTag q) = q"
| "chain_tag _ = TagStart False"

definition numbered :: "bool \<Rightarrow> scalar \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> open_symbol" where
  "numbered ord c v need = ItemOpen ord c (scalar_of (v div 32768))
    (scalar_of (v mod 32768)) (scalar_of need)"

definition decided :: "nat \<Rightarrow> leaf_tag \<Rightarrow> chain_reg" where
  "decided col t = Decided (scalar_of (if t = IndentLine then col mod 4 else 0)) t"

lemma decided_mod [simp]: "decided (col mod 4) t = decided col t"
  by (simp add: decided_def)

lemma decided_empty [simp]: "decided col EmptyLine = Decided (scalar_of 0) EmptyLine"
  by (simp add: decided_def)

rtg_fragment seek :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> chain_phrase" where
  "seek c ip it" ::=
    inspect "v" (
      push "ChControl" "CReg (if v ChLine = None then Decided (scalar_of 0) EmptyLine
        else LookingFor (scalar_of (c mod 4)) ip it)")
  rtg_end

rtg_fragment record_open :: "open_symbol \<Rightarrow> nat \<Rightarrow> chain_phrase" where
  "record_open o' c" ::=
    push "ChStarts" "COpen o'"
    \<open>seek c False False\<close>
  rtg_end

rtg_fragment quote_turn :: "nat \<Rightarrow> nat \<times> bool \<Rightarrow> chain_phrase" where
  "quote_turn col z" ::=
    \<open>enter_quote ChLine CChar chain_char col (fst z)\<close>
    \<open>record_open QuoteOpen (col + fst z + 1 + (if snd z then 1 else 0))\<close>
  rtg_end

rtg_fragment item_turn :: "nat \<Rightarrow> item_head \<Rightarrow> chain_phrase" where
  "item_turn col h" ::=
    \<open>enter_item ChLine CChar chain_char col h\<close>
    (case_top "h"
       on "(ord,m,v,w,a,b)" (
         \<open>record_open (numbered ord m v (a + (w + b))) (col + (a + (w + b)))\<close>))
  rtg_end

rtg_fragment decide_leaf :: "nat \<Rightarrow> bool \<Rightarrow> chain_phrase" where
  "decide_leaf col it" ::=
    bind_top "leaf_probe ChLine ChAux ChTag ChBlanks CTag chain_tag chain_char col it" "tag" (
      push "ChControl" "CReg (decided col tag)")
  rtg_end

rtg_fragment try_list :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> chain_phrase" where
  "try_list col ip it" ::=
    bind_top "item_probe ChLine ChAux ChBlanks chain_char col ip" "r" (
      case_top "r"
        on "None" (\<open>decide_leaf col it\<close>)
        on "Some h" (\<open>item_turn col h\<close>))
  rtg_end

rtg_fragment chain_turn :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> chain_phrase" where
  "chain_turn col ip it" ::=
    bind_top "quote_probe ChLine chain_char col" "r" (
      case_top "r"
        on "None" (\<open>try_list col ip it\<close>)
        on "Some z" (\<open>quote_turn col z\<close>))
  rtg_end

fun pending :: "chain_sym option \<Rightarrow> bool" where
  "pending (Some (CReg (LookingFor _ _ _))) = True"
| "pending _ = False"

rtg_fragment chain_body :: chain_phrase where
  "chain_body" ::=
    inspect "v" (
      case_top "v ChControl"
        on "Some (CReg (LookingFor c ip it))" (
          pop "ChControl"
          \<open>chain_turn (point c) ip it\<close>)
        on "_" (empty))
  rtg_end

rtg_fragment chain_loop :: chain_phrase where
  "chain_loop" ::=
    while "\<lambda>v. pending (v ChControl)" increases "ChStarts" (chain_body)
  rtg_end

rtg_fragment scan_chain :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> chain_phrase" where
  "scan_chain c ip it" ::= \<open>seek c ip it\<close> chain_loop
  rtg_end

definition chain_at :: "source \<Rightarrow> open_symbol list \<Rightarrow> chain_reg option \<Rightarrow> chain_store" where
  "chain_at xs os r = (\<lambda>i. case i of ChLine \<Rightarrow> map CChar xs | ChStarts \<Rightarrow> map COpen os
      | ChControl \<Rightarrow> (case r of None \<Rightarrow> [] | Some q \<Rightarrow> [CReg q]) | _ \<Rightarrow> [])"

lemma chain_at_simps [simp]:
  "chain_at xs os r ChLine = map CChar xs" "chain_at xs os r ChStarts = map COpen os"
  "chain_at xs os None ChControl = []" "chain_at xs os (Some q) ChControl = [CReg q]"
  "chain_at xs os r ChAux = []" "chain_at xs os r ChTag = []" "chain_at xs os r ChBlanks = []"
  by (simp_all add: chain_at_def)

lemma chain_change:
  "(chain_at xs os r)(ChLine := map CChar ys) = chain_at ys os r"
  "(chain_at xs os r)(ChControl := []) = chain_at xs os None"
  "(chain_at xs os r)(ChControl := [CReg q]) = chain_at xs os (Some q)"
  "(chain_at xs os r)(ChStarts := COpen o' # map COpen os) = chain_at xs (o' # os) r"
  by (rule ext; simp add: chain_at_def split: chain_lane.splits)+

definition seeking :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> source \<Rightarrow> chain_reg" where
  "seeking col ip it xs = (if xs = [] then Decided (scalar_of 0) EmptyLine else LookingFor (scalar_of (col mod 4)) ip it)"

lemma set_reg_derives:
  "0 < n \<Longrightarrow> derives n (Store ChControl (CReg q)) (chain_at xs os None) [] (chain_at xs os (Some q))"
  using scalar_put[of "chain_at xs os None" ChControl n "CReg q"] by (simp only: chain_at_simps chain_change list.size)

lemma seek_derives:
  assumes "0 < n"
  shows "derives n (seek col ip it) (chain_at xs os None) [] (chain_at xs os (Some (seeking col ip it xs)))"
  unfolding seek_def by (rule derives.inspect) (simp only: exposed_empty chain_at_simps map_is_Nil_conv
    seeking_def set_reg_derives[OF assms])

lemma record_open_derives:
  assumes room: "length os < n"
    and eq: "ys \<noteq> [] \<Longrightarrow> c mod 4 = d mod 4"
  shows "derives n (record_open o' c) (chain_at ys os None) []
    (chain_at ys (o' # os) (Some (seeking d False False ys)))"
proof -
  have push: "derives n (Store ChStarts (COpen o')) (chain_at ys os None) [] (chain_at ys (o' # os) None)"
    using scalar_put[of "chain_at ys os None" ChStarts n "COpen o'"] room
    by (simp only: chain_at_simps length_map chain_change)
  have same: "seeking c False False ys = seeking d False False ys"
    unfolding seeking_def using eq by auto
  have pos: "0 < n" using room by simp
  show ?thesis unfolding record_open_def same[symmetric] by (rule derives_seq0[OF push seek_derives[OF pos]])
qed

lemma chain_finished:
  "derives n chain_loop (chain_at xs os (Some (decided col tag))) [] (chain_at xs os (Some (decided col tag)))"
  unfolding chain_loop_def by (rule derives.stop) (simp add: peek_def decided_def)

lemma chain_more:
  assumes ne: "xs \<noteq> []"
    and turn: "derives n (chain_turn (col mod 4) ip it) (chain_at xs os None) [] t"
    and prog: "pending (peek t ChControl) \<Longrightarrow> length os < length (t ChStarts)"
    and rest: "derives n chain_loop t [] z"
  shows "derives n chain_loop (chain_at xs os (Some (seeking col ip it xs))) [] z"
proof -
  let ?q = "LookingFor (scalar_of (col mod 4)) ip it"
  let ?s = "chain_at xs os (Some ?q)"
  have small: "col mod 4 < 4" by simp
  have pc: "point (scalar_of (col mod 4)) = col mod 4"
    using small by (auto simp: point_scalar_of scalar_valid_def)
  have a: "derives n (Discard ChControl) ?s [] (chain_at xs os None)"
    by (rule scalar_toss[where s="?s" and i=ChControl and xs="[]" and a="CReg ?q", unfolded chain_change]) simp
  have step: "derives n chain_body ?s [] t" unfolding chain_body_def
    by (rule derives.inspect) (simp only: peek_def chain_at_simps list.case option.case chain_sym.case chain_reg.case pc
       derives_seq0[OF a turn])
  have loop: "derives n chain_loop ?s [] z" unfolding chain_loop_def
  proof (rule derives_more0[OF _ step rest[unfolded chain_loop_def]])
    show "pending (peek ?s ChControl)" by (simp add: peek_def)
  next
    assume "pending (peek t ChControl)"
    then show "decreases (Accumulate ChStarts) ?s t" using prog by simp
  qed
  show ?thesis by (simp only: seeking_def ne if_False, rule loop)
qed

end
