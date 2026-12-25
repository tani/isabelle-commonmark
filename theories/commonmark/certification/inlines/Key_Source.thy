theory Key_Source
  imports CommonMark_Grammar.Reference_Key_Prediction CommonMark_Lookahead.Link_Label_Correct
begin

lemma prediction_window: "prediction (take 1000 src) = prediction src"
  unfolding prediction_def
  using label_decision_window[of "scalar_of 91 # src"] label_decision_full[of "scalar_of 91 # src"]
  by simp

lemma prediction_bound:
  assumes "prediction src = Some (key,k)"
  shows "length key \<le> 2997 \<and> k \<le> 999"
proof -
  from assms obtain n where dec: "label_decision (scalar_of 91 # src) = Some (key,n)" and k: "k = n - 2"
    by (auto simp: prediction_def split: option.splits prod.splits)
  from dec obtain l r where scan: "label_body src = Some (l,r)" and len: "length l \<le> 999"
    and n: "n = length (scalar_of 91 # src) - length r"
    by (auto simp: label_decision_def split: option.splits prod.splits if_splits)
  have "src = l @ scalar_of 93 # r" by (rule label_body_extent[OF scan])
  with len n k label_decision_key_bound[OF dec] show ?thesis by simp
qed

lemma choose_after_correct:
  "choose_after (raw_choice raw) (take 1001 after) = choice_decision raw after"
  unfolding choose_after_def choice_decision_def
  using label_decision_window[of after] label_decision_full[of after]
  by (cases after rule: choice_collapsed.cases) auto

lemma prediction_match:
  assumes src: "src = raw @ scalar_of 93 # after"
  shows "verify_prediction (prediction src) (min 1000 (length raw)) = raw_choice raw"
proof (cases "length raw \<le> 999")
  case short: True
  show ?thesis
  proof (cases "raw_choice raw")
    case (Some key)
    then have valid: "length raw \<le> 999" "\<exists>d\<in>set raw. \<not> horizontal d \<and> point d \<noteq> 10"
      "label_body (raw @ [scalar_of 93]) = Some (raw,[])" "key = fold_key raw"
      by (auto simp: raw_choice_def split: if_splits)
    have scan: "label_body src = Some (raw,after)"
      using label_body_append[OF valid(3), of after] src by simp
    with valid short Some show ?thesis
      by (simp add: prediction_def verify_prediction_def label_decision_def point_scalar_of scalar_valid_def src)
  next
    case None
    show ?thesis
    proof (cases "prediction src")
      case None with \<open>raw_choice raw = None\<close> show ?thesis by (simp add: verify_prediction_def)
    next
      case (Some pair)
      obtain key k where pair: "pair = (key,k)" by (cases pair)
      from Some pair obtain l r where scan: "label_body src = Some (l,r)"
        and valid: "length l \<le> 999" "\<exists>d\<in>set l. \<not> horizontal d \<and> point d \<noteq> 10"
        and key: "key = fold_key l" and k: "k = Suc (length src) - length r - 2"
        by (auto simp: prediction_def label_decision_def point_scalar_of scalar_valid_def
          split: option.splits prod.splits if_splits)
      have ext: "src = l @ scalar_of 93 # r" by (rule label_body_extent[OF scan])
      have kl: "k = length l" using ext k by simp
      show ?thesis
      proof (cases "k = length raw")
        case True
        have eq: "l = raw"
          using arg_cong[OF trans[OF ext[symmetric] src], of "take (length l)"] True kl by simp
        have closed: "label_body (l @ [scalar_of 93]) = Some (l,[])"
          by (rule label_body_closed[OF scan])
        have "raw_choice raw = Some key" using eq valid key closed by (simp add: raw_choice_def)
        with \<open>raw_choice raw = None\<close> show ?thesis by simp
      next
        case False
        with Some pair short \<open>raw_choice raw = None\<close> show ?thesis
          by (simp add: verify_prediction_def)
      qed
    qed
  qed
next
  case False
  have none: "raw_choice raw = None" using False by (simp add: raw_choice_def)
  show ?thesis
  proof (cases "prediction src")
    case None with none show ?thesis by (simp add: verify_prediction_def)
  next
    case (Some pair)
    obtain key k where pair: "pair = (key,k)" by (cases pair)
    have "k \<le> 999" using prediction_bound Some pair by blast
    with Some pair False none show ?thesis by (simp add: verify_prediction_def)
  qed
qed

end
