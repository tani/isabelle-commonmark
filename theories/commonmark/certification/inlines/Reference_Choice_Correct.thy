theory Reference_Choice_Correct
  imports CommonMark_Grammar.Reference_Choice CommonMark_Lookahead.Link_Label_Correct
begin

section \<open>Reference choice correspondence\<close>

lemma rd_label_closed: "rd_label [] xs = Some (l,r) \<longleftrightarrow> label_body xs = Some (l,r)"
  using rd_label_body[of "[]" xs] by (cases "label_body xs") auto

lemma raw_choice_full:
  "raw_choice raw = (if rd_raw_ok raw then Some (label_key raw) else None)"
  by (auto simp: raw_choice_def rd_raw_ok_def rd_label_ok_def rd_label_closed
      fold_key_agrees list_ex_iff split: if_splits)

lemma raw_choice_window:
  "raw_choice (take 1000 raw) = raw_choice raw"
proof (cases "length raw \<le> 999")
  case True then show ?thesis by simp
next
  case False
  then have "1000 \<le> length raw" by simp
  with False show ?thesis by (simp add: raw_choice_def)
qed

lemma label_scan_suffix:
  assumes "rd_label_scan xs = Some (lab,r)"
  shows "drop (length xs - length r) xs = r"
proof -
  from assms obtain c cs where xs: "xs = c # cs" and body: "label_body cs = Some (lab,r)"
    by (auto simp: rd_label_scan_def rd_label_closed split: list.splits if_splits option.splits prod.splits)
  from label_body_extent[OF body] xs show ?thesis by simp
qed
 
lemma choice_reference:
  "(case choice_decision raw after of None \<Rightarrow> None
    | Some (key,n) \<Rightarrow> map_option (\<lambda>t. (t, drop n after)) (find_target refs key)) =
    rd_reference refs raw after"
  unfolding choice_decision_def rd_reference_def rd_lookup_def
  by (auto simp: raw_choice_full label_decision_full
      split: list.splits option.splits prod.splits if_splits dest: label_scan_suffix)

lemma choice_collapsed_window:
  "choice_collapsed (take 1001 after) = choice_collapsed after"
  by (cases after rule: choice_collapsed.cases) simp_all

lemma choice_window:
  "choice_decision (take 1000 raw) (take 1001 after) = choice_decision raw after"
proof -
  have eq: "label_decision (take 1001 after) = label_decision after"
    using label_decision_window[of after] label_decision_full[of after] by simp
  show ?thesis unfolding choice_decision_def
    by (simp only: raw_choice_window choice_collapsed_window eq)
qed
 
theorem choice_probe_agrees_derives:
  assumes "length (s raw_track) \<le> n" "length (s after_track) \<le> n"
    "s raw_track = map enc raw" "s after_track = map enc after"
    "\<And>c. dec (enc c) = c"
    "derives n (k (choice_decision raw after)) s out t"
  shows "derives n (choice_probe raw_track after_track dec k) s out t"
  by (rule choice_probe_derives[where s=s and raw=raw_track and after=after_track
        and enc=enc and xs=raw and ys=after and dec=dec and n=n, OF assms(1-5)])
     (simp only: choice_window assms(6))

theorem choice_probe_prefix_agrees_derives:
  assumes "length (s raw_track) \<le> n" "length (s after_track) \<le> n"
    "s raw_track = map enc (take 1000 raw)" "s after_track = map enc after"
    "\<And>c. dec (enc c) = c"
    "derives n (k (choice_decision raw after)) s out t"
  shows "derives n (choice_probe raw_track after_track dec k) s out t"
  by (rule choice_probe_derives[where s=s and raw=raw_track and after=after_track
        and enc=enc and xs="take 1000 raw" and ys=after and dec=dec and n=n,
        OF assms(1-5)])
     (simp only: take_take min.idem choice_window assms(6))

corollary choice_decision_bounds:
  assumes "choice_decision raw after = Some (key, consumed)"
  shows "length key \<le> 2997" "consumed \<le> 1001" "consumed \<le> length after"
  using choice_window_bounds[of raw after key consumed] assms choice_window by simp_all

end
