theory Packet_Store
  imports Packets
begin

section \<open>Streaming packet derivations\<close>

lemma packet_store_Events [simp]: "packet_store s rs xs f (Inl Events) = xs"
  by (simp add: packet_store_def)
lemma packet_store_Last [simp]: "packet_store s rs xs f (Inl Last) = fresh_flag marker f"
  by (simp add: packet_store_def)
lemma packet_store_Defs [simp]: "packet_store s rs xs f (Inl Defs) = map sym (ref_tape rs)"
  by (simp add: packet_store_def)
lemma packet_store_DefBack [simp]: "packet_store s rs xs f (Inl DefBack) = []"
  by (simp add: packet_store_def)

lemma packet_store_change:
  "(packet_store s rs xs f)(Inl Events := ys, Inl Last := fresh_flag marker g) = packet_store s rs ys g"
  by (rule ext) (simp add: packet_store_def)

abbreviation paused where
  "paused s rs xs f ds bs \<equiv> (packet_store s rs xs f)(Inl Defs := ds, Inl DefBack := bs)"

lemma paused_advance:
  "(paused s rs xs f ds bs)(Inl Defs := ys, Inl DefBack := zs, Inl Last := fresh_flag marker g) =
      paused s rs xs g ys zs"
  by (rule ext) (simp add: packet_store_def)

lemma paused_gap:
  "(paused s rs xs f ds bs)(Inl Events := ys, Inl Last := fresh_flag marker g) =
      paused s rs ys g ds bs"
  by (rule ext) (simp add: packet_store_def)

lemma paused_restore:
  assumes eq: "rev bs @ ds = map sym (ref_tape rs)" and size: "length (ref_tape rs) \<le> n"
  shows "derives n (drain (Inl DefBack) (Inl Defs)) (paused s rs xs f ds bs) [] (packet_store s rs xs f)"
proof -
  let ?u = "paused s rs xs f ds bs"
  have cap: "length (?u (Inl DefBack)) + length (?u (Inl Defs)) \<le> n"
    using arg_cong[OF eq, of length] size by simp
  have final: "?u(Inl DefBack := [], Inl Defs := rev (?u (Inl DefBack)) @ ?u (Inl Defs)) = packet_store s rs xs f"
    by (rule ext) (simp add: packet_store_def eq)
  have diff: "(Inl DefBack :: 'i channel) \<noteq> Inl Defs" by simp
  show ?thesis by (rule drain_derives[where s="?u" and src="Inl DefBack" and dst="Inl Defs", OF diff cap, unfolded final])
qed

lemma paused_url:
  assumes pos: "0 < n" and bound: "length ds + length bs \<le> n"
    and head: "ds = map sym (ref_payload (Target d t)) @ rest"
  shows "derives n (stream_url (Inl Defs) (Inl DefBack) (Inl Last) marker unref)
    (paused s rs xs f ds bs) (walk f (map UrlChar d))
    (paused s rs xs (walk_end f (map UrlChar d))
      (map (sym \<circ> TitleChar) (title_text t) @ sym RefEnd # rest)
      (rev (map (sym \<circ> DestChar) d) @ bs))"
proof -
  let ?u = "paused s rs xs f ds bs"
  have run: "derives n (stream_url (Inl Defs) (Inl DefBack) (Inl Last) marker unref)
      ?u (walk f (map UrlChar d))
      (?u(Inl Defs := map (sym \<circ> TitleChar) (title_text t) @ sym RefEnd # rest,
          Inl DefBack := rev (map (sym \<circ> DestChar) d) @ ?u (Inl DefBack),
          Inl Last := fresh_flag marker (walk_end f (map UrlChar d))))"
    by (rule stream_url_derives[where enc=sym and t=t and rest=rest]) (use bound in \<open>simp_all add: pos head\<close>)
  show ?thesis using run by (simp only: fun_upd_same paused_advance)
qed

lemma paused_title:
  assumes pos: "0 < n" and bound: "length ds + length bs \<le> n"
    and head: "ds = map (sym \<circ> TitleChar) (title_text t) @ sym RefEnd # rest"
  shows "derives n (stream_title (Inl Defs) (Inl DefBack) (Inl Last) marker unref)
    (paused s rs xs f ds bs) (walk f (title_events t))
    (paused s rs xs (walk_end f (title_events t)) (sym RefEnd # rest)
      (rev (map (sym \<circ> TitleChar) (title_text t)) @ bs))"
proof -
  let ?u = "paused s rs xs f ds bs"
  have run: "derives n (stream_title (Inl Defs) (Inl DefBack) (Inl Last) marker unref)
      ?u (walk f (title_events t))
      (?u(Inl Defs := sym RefEnd # rest,
          Inl DefBack := rev (map (sym \<circ> TitleChar) (title_text t)) @ ?u (Inl DefBack),
          Inl Last := fresh_flag marker (walk_end f (title_events t))))"
    by (rule stream_title_derives[where enc=sym and rest=rest]) (use bound in \<open>simp_all add: pos head\<close>)
  show ?thesis using run by (simp only: fun_upd_same paused_advance)
qed

end
