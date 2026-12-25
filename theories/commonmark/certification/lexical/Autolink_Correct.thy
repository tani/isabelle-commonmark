theory Autolink_Correct
  imports CommonMark_Grammar.Autolink URI_Autolink_Correct Email_Autolink_Correct
begin

section \<open>Autolink scanner agreement (CommonMark 6.5)\<close>

lemma al_brackets: "al_lt = cvi_lt" "em_gt = cvi_gt"
  by (simp_all add: al_lt_def cvi_lt_def em_consts)

lemma al_class_eq:
  "al_class xs = (let b = takeWhile (\<lambda>x. x \<noteq> cvi_gt) xs in
     case dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs of [] \<Rightarrow> None | _ # _ \<Rightarrow>
       if cvi_is_uri b then Some True else if cvi_is_email b then Some False else None)"
proof -
  have mem: "(cvi_gt \<in> set xs) = (dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs \<noteq> [])" by auto
  show ?thesis unfolding al_class_def al_uri_def uri_probe_pure_agreement em_answer_eq mem Let_def
    by (cases "dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs") (simp_all only: list.case list.distinct simp_thms if_True if_False)
qed

text \<open>The URI bit selects the destination prefix without storing a second
  copy of the body. The expansion here is only for interpreting the tracks.\<close>

definition al_destination :: "bool \<Rightarrow> source \<Rightarrow> source" where
  "al_destination uri b = (if uri then b else ascii ''mailto:'' @ b)"

lemma al_destination_uri [simp]: "(al_destination uri b = b) = uri"
  by (cases uri) (simp_all add: al_destination_def ascii_def)

theorem al_result_agrees:
  "cvi_autolink s = map_option (\<lambda>(uri,b,r). (al_destination uri b,b,r)) (al_result s)"
proof (cases s)
  case Nil then show ?thesis by (simp add: cvi_autolink_def al_result_def)
next
  case (Cons c xs)
  show ?thesis unfolding Cons al_result_def cvi_autolink_def al_brackets al_class_eq Let_def
    by (cases "dropWhile (\<lambda>x. x \<noteq> cvi_gt) xs")
       (simp_all add: al_destination_def del: dropWhile_eq_Nil_conv split: if_splits)
qed

lemma al_after_eq:
  "al_after s = (case cvi_autolink s of None \<Rightarrow> em_store s
     | Some (dest,b,r) \<Rightarrow> al_done (dest = b) b r)"
  unfolding al_result_agrees al_after_def
  by (cases "al_result s") (auto split: prod.splits)

theorem al_scan_agrees:
  assumes "length s \<le> n"
  shows "derives n al_scan (em_store s) []
    (case cvi_autolink s of None \<Rightarrow> em_store s | Some (dest,b,r) \<Rightarrow> al_done (dest = b) b r)"
  using al_scan_derives[OF assms] by (simp only: al_after_eq)

corollary al_scan_failure:
  "length s \<le> n \<Longrightarrow> cvi_autolink s = None \<Longrightarrow> derives n al_scan (em_store s) [] (em_store s)"
  using al_scan_agrees[of s n] by simp

lemma al_result_span:
  assumes "al_result s = Some (uri,b,r)"
  shows "s = al_lt # (b @ em_gt # r)"
proof -
  obtain xs where start: "s = al_lt # xs" and hit: "al_class xs = Some uri"
    and body: "b = takeWhile (\<lambda>x. x \<noteq> em_gt) xs"
    and rest: "r = tl (dropWhile (\<lambda>x. x \<noteq> em_gt) xs)"
    using assms by (cases s) (auto simp: al_result_def split: if_splits option.splits)
  obtain c ys where drop: "dropWhile (\<lambda>x. x \<noteq> em_gt) xs = c # ys"
    by (rule al_class_close[OF hit])
  have "c = em_gt" by (rule em_drop_head[OF drop])
  with takeWhile_dropWhile_id[of "\<lambda>x. x \<noteq> em_gt" xs] show ?thesis
    by (simp add: start body rest drop)
qed

text \<open>On a hit the character before the unread suffix is the consumed
  closing angle, independent of the incoming flanking context. Failure
  returns the unchanged store to the caller and makes no lexer decision.\<close>

theorem al_scan_cvi_lex:
  assumes cap: "length s \<le> n" and hit: "cvi_autolink s = Some (dest,b,r)"
  shows "derives n al_scan (em_store s) [] (al_done (dest = b) b r)"
    and "dest = al_destination (dest = b) b"
    and "s = al_lt # (b @ em_gt # r)"
    and "last (take (length s - length r) s) = em_gt"
    and "cvi_lex q s = ([Node (Link (Target dest None) [Text b])], Some em_gt, r)"
proof -
  show "derives n al_scan (em_store s) [] (al_done (dest = b) b r)"
    using al_scan_agrees[OF cap] hit by simp
  obtain uri where result: "al_result s = Some (uri,b,r)" and target: "dest = al_destination uri b"
    using hit unfolding al_result_agrees by (cases "al_result s") (auto split: prod.splits)
  show "dest = al_destination (dest = b) b" by (simp add: target)
  have span: "s = al_lt # (b @ em_gt # r)" by (rule al_result_span[OF result])
  then show "s = al_lt # (b @ em_gt # r)" .
  show "last (take (length s - length r) s) = em_gt" by (simp add: span)
  have start: "s = cvi_lt # (b @ em_gt # r)" using span al_brackets by simp
  have distinct: "cvi_lt \<noteq> cvi_tick" "cvi_lt \<noteq> cvi_bslash" "cvi_lt \<noteq> cvi_amp"
    by (simp_all add: cvi_defs)
  show "cvi_lex q s = ([Node (Link (Target dest None) [Text b])], Some em_gt, r)"
    using hit start by (simp add: cvi_lex_def distinct al_brackets del: entity_at.simps)
qed

end