import OMAStatements.S_g_slow_server_threshold

namespace OMA_g_slow_server_threshold_proof

open OMA.S_g_slow_server_threshold Function Finset

private structure StructProps {k : ℕ} (hk : 0 < k) (V : ℕ → (Fin k → Bool) → ℚ) : Prop where
  hQ : ∀ q b, V q b ≤ V (q + 1) b
  hB : ∀ q b₁ b₂, (∀ i, b₁ i = true → b₂ i = true) → V q b₁ ≤ V q b₂
  hF : ∀ q b i j, i < j → b i = false → b j = false →
    V q (update b i true) ≤ V q (update b j true)
  hN : ∀ q b, b ⟨0, hk⟩ = false → V q (update b ⟨0, hk⟩ true) ≤ V (q + 1) b

private lemma hc_mono {k q r : ℕ} {b c : Fin k → Bool} (hq : q ≤ r)
    (hb : ∀ i, b i = true → c i = true) : holdingCost q b ≤ holdingCost r c := by
  unfold holdingCost
  gcongr with i
  split_ifs <;> simp_all

private lemma hc_upd {k : ℕ} (q : ℕ) {b : Fin k → Bool} {x : Fin k} (hx : b x = false) :
    holdingCost q (update b x true) = holdingCost (q + 1) b := by
  have h : ∀ i, (if update b x true i then (1 : ℚ) else 0) =
      (if b i then 1 else 0) + if i = x then 1 else 0 := fun i => by
    by_cases h : i = x <;> simp [h, hx]
  simp [holdingCost, h, sum_add_distrib]
  ring

private lemma W_le {k : ℕ} {lam beta : ℚ} {mu : Fin k → ℚ} (hpos : ∀ i, 0 < mu i) (hl : 0 < lam)
    (hbeta : 0 ≤ beta) {V : ℕ → (Fin k → Bool) → ℚ} {q r : ℕ} {b c : Fin k → Bool}
    (h1 : holdingCost q b ≤ holdingCost r c) (h2 : V (q + 1) b ≤ V (r + 1) c)
    (h3 : ∑ i, mu i * V q (update b i false) ≤ ∑ i, mu i * V r (update c i false)) :
    bellmanW lam mu beta V q b ≤ bellmanW lam mu beta V r c := by
  have := sum_nonneg fun i (_ : i ∈ univ) => (hpos i).le
  unfold bellmanW
  gcongr

private lemma bellmanW_preserves {k : ℕ} (hk : 0 < k) {lam beta : ℚ} {mu : Fin k → ℚ}
    (hmu : StrictAnti mu) (hpos : ∀ i, 0 < mu i) (hl : 0 < lam) (hbeta : 0 ≤ beta)
    {V : ℕ → (Fin k → Bool) → ℚ} (hV : StructProps hk V) :
    StructProps hk (bellmanW lam mu beta V) := by
  refine ⟨fun q b => W_le hpos hl hbeta (hc_mono q.le_succ fun _ => id) (hV.hQ _ _)
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hV.hQ q _) (hpos i).le),
    fun q b₁ b₂ hb => W_le hpos hl hbeta (hc_mono le_rfl hb) (hV.hB _ _ _ hb)
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hV.hB q _ _ fun m => ?_) (hpos i).le),
    fun q b i j hij hi hj => W_le hpos hl hbeta ((hc_upd q hi).trans (hc_upd q hj).symm).le
      (hV.hF _ _ _ _ hij hi hj) ?_,
    fun q b hz => W_le hpos hl hbeta (hc_upd q hz).le (hV.hN _ _ hz)
      (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (hpos m).le)⟩
  · simp only [update_apply]
    split_ifs
    exacts [id, hb m]
  · have e : ∀ x, b x = false → update b x false = b := fun x h => update_eq_self_iff.2 h.symm
    simp only [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hij.ne', mem_univ j⟩), ← add_assoc, update_idem,
      update_comm hij.ne, update_comm hij.ne', e i hi, e j hj]
    refine add_le_add ?_ (sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (hpos m).le)
    · nlinarith [hmu hij, hpos j, hV.hF q b i j hij hi hj,
        hV.hB q b (update b i true) fun m hm => by simp [update_apply, hm]]
    · rw [update_comm (ne_of_mem_erase (mem_of_mem_erase hm)).symm,
        update_comm (ne_of_mem_erase hm).symm]
      exact hV.hF q _ i j hij (by simp [update_apply, hi]) (by simp [update_apply, hj])
  · rcases eq_or_ne m ⟨0, hk⟩ with rfl | h
    · rw [update_idem]
      exact hV.hQ q _
    · rw [update_comm h.symm]
      exact hV.hN q _ (by simp [update_apply, hz])

private lemma act_ins {k : ℕ} (b : Fin k → Bool) (x : Fin k) (S : Finset (Fin k)) :
    activate b (insert x S) = update (activate b S) x true := by
  funext i
  by_cases h : i = x <;> simp [activate, h]

private lemma act_upd {k : ℕ} (b : Fin k → Bool) (x : Fin k) (S : Finset (Fin k)) :
    activate (update b x true) S = update (activate b S) x true := by
  funext i
  by_cases h : i = x <;> simp [activate, h]

private lemma act_erase {k : ℕ} {b : Fin k → Bool} {x : Fin k} {S : Finset (Fin k)} (h : x ∈ S) :
    activate b S = update (activate b (S.erase x)) x true := by
  rw [← act_ins, insert_erase h]

private lemma V_le {k : ℕ} {lam beta : ℚ} {mu : Fin k → ℚ} {V : ℕ → (Fin k → Bool) → ℚ}
    {q r : ℕ} {b c : Fin k → Bool} (h : ∀ S : Finset (Fin k), S.card ≤ r →
      (∀ i ∈ S, c i = false) → ∃ T : Finset (Fin k), (T.card ≤ q ∧ ∀ i ∈ T, b i = false) ∧
        bellmanW lam mu beta V (q - T.card) (activate b T) ≤
          bellmanW lam mu beta V (r - S.card) (activate c S)) :
    bellmanV lam mu beta V q b ≤ bellmanV lam mu beta V r c :=
  le_inf' _ _ fun S hS => by
    obtain ⟨T, hT, e⟩ := h S (mem_filter.1 hS).2.1 (mem_filter.1 hS).2.2
    exact inf'_le_of_le _ (mem_filter.2 ⟨mem_univ T, hT⟩) e

private lemma bellmanV_preserves {k : ℕ} (hk : 0 < k) {lam beta : ℚ} {mu : Fin k → ℚ}
    {V : ℕ → (Fin k → Bool) → ℚ} (hW : StructProps hk (bellmanW lam mu beta V)) :
    StructProps hk (bellmanV lam mu beta V) := by
  refine ⟨fun q b => V_le fun S hS hf => ?_, fun q b₁ b₂ hb => V_le fun S hS hf => ?_,
    fun q b i j hij hi hj => V_le fun S hS hf => ?_, fun q b hz => V_le fun S hS hf => ?_⟩
  · by_cases h : S.card ≤ q
    · exact ⟨S, ⟨h, hf⟩, by rw [Nat.sub_add_comm h]; exact hW.hQ _ _⟩
    · obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < S.card)
      rw [← card_erase_add_one hx] at hS ⊢
      refine ⟨S.erase x, ⟨by omega, fun m hm => hf m (mem_of_mem_erase hm)⟩, ?_⟩
      rw [Nat.add_sub_add_right]
      exact hW.hB _ _ _ fun i => by
        simp only [activate, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.imp_right mem_of_mem_erase
  · exact ⟨S, ⟨hS, fun i hi => by simpa [hf i hi] using mt (hb i)⟩, hW.hB _ _ _ fun i => by
      simp only [activate, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.imp_left (hb i)⟩
  · have hjS : j ∉ S := fun h => by simpa using hf j h
    have hb' : ∀ m ∈ S, b m = false := fun m hm =>
      (update_of_ne (hm.ne_of_notMem hjS) ..).symm.trans (hf m hm)
    by_cases hiS : i ∈ S
    · have hc : (insert j (S.erase i)).card = S.card := by
        rw [card_insert_of_notMem (mt mem_of_mem_erase hjS), card_erase_add_one hiS]
      exact ⟨_, ⟨hc.trans_le hS, (forall_mem_insert _ _ _).2 ⟨by simp [hij.ne', hj],
        fun m hm => (update_of_ne (ne_of_mem_erase hm) ..).trans (hb' m (mem_of_mem_erase hm))⟩⟩,
        by rw [hc, act_ins, act_upd, act_upd, act_erase hiS]⟩
    · refine ⟨S, ⟨hS, fun m hm => (update_of_ne (hm.ne_of_notMem hiS) ..).trans (hb' m hm)⟩, ?_⟩
      rw [act_upd, act_upd]
      exact hW.hF _ _ i j hij (by simp [activate, hi, hiS]) (by simp [activate, hj, hjS])
  · by_cases hzS : (⟨0, hk⟩ : Fin k) ∈ S
    · rw [← card_erase_add_one hzS] at hS ⊢
      exact ⟨S.erase ⟨0, hk⟩, ⟨by omega, fun m hm =>
        (update_of_ne (ne_of_mem_erase hm) ..).trans (hf m (mem_of_mem_erase hm))⟩,
        by rw [Nat.add_sub_add_right, act_upd, act_erase hzS]⟩
    · by_cases h : S.card ≤ q
      · exact ⟨S, ⟨h, fun m hm => (update_of_ne (hm.ne_of_notMem hzS) ..).trans (hf m hm)⟩,
          by rw [act_upd, Nat.sub_add_comm h]; exact hW.hN _ _ (by simp [activate, hz, hzS])⟩
      · obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < S.card)
        rw [← card_erase_add_one hj] at hS ⊢
        refine ⟨S.erase j, ⟨by omega, fun m hm => (update_of_ne
          ((mem_of_mem_erase hm).ne_of_notMem hzS) ..).trans (hf m (mem_of_mem_erase hm))⟩, ?_⟩
        rw [Nat.add_sub_add_right, act_upd, act_erase hj]
        exact hW.hF _ _ _ _
          (Fin.lt_def.2 (Nat.pos_of_ne_zero fun h => hzS ((Fin.ext h : j = ⟨0, hk⟩) ▸ hj)))
          (by simp [activate, hz, hzS]) (by simp [activate, hf j hj])

private lemma optVal_struct {k : ℕ} (hk : 0 < k) {lam beta : ℚ} {mu : Fin k → ℚ}
    (hmu : StrictAnti mu) (hpos : ∀ i, 0 < mu i) (hl : 0 < lam) (hbeta : 0 ≤ beta) :
    ∀ n, StructProps hk (optVal lam mu beta n)
  | 0 => by constructor <;> intros <;> exact le_rfl
  | n + 1 =>
    bellmanV_preserves hk
      (bellmanW_preserves hk hmu hpos hl hbeta (optVal_struct hk hmu hpos hl hbeta n))

private lemma exists_opt {k : ℕ} (hk : 0 < k) {lam beta : ℚ} {mu : Fin k → ℚ} {n : ℕ}
    (hW : StructProps hk (bellmanW lam mu beta (optVal lam mu beta n))) (q : ℕ)
    (b : Fin k → Bool) : ∃ S, IsOptimalAct lam mu beta n q b S ∧ UsesFastestFreeAct b S ∧
      NeverIdlesFastestAct hk q b S := by
  classical
  set W := bellmanW lam mu beta (optVal lam mu beta n)
  obtain ⟨S₀, h₀, e₀⟩ := exists_mem_eq_inf' (s := validActs q b) ⟨∅, by simp [validActs]⟩
    fun T => W (q - T.card) (activate b T)
  obtain ⟨S, hS, hmin⟩ := exists_min_image (univ.filter (IsOptimalAct lam mu beta n q b))
    (fun S => q - S.card + ∑ m ∈ S, m.val) ⟨S₀, mem_filter.2 ⟨mem_univ _, (mem_filter.1 h₀).2, e₀.symm⟩⟩
  obtain ⟨-, ⟨hc, hf⟩, hv⟩ := mem_filter.1 hS
  have key : ∀ T ∈ validActs q b, W (q - T.card) (activate b T) ≤ W (q - S.card) (activate b S) →
      q - S.card + ∑ m ∈ S, m.val ≤ q - T.card + ∑ m ∈ T, m.val := fun T hT h =>
    hmin T (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hT).2, le_antisymm (h.trans hv.le) (inf'_le _ hT)⟩)
  have hU : UsesFastestFreeAct b S := by
    intro i j hi hj hij
    by_contra hiS
    have hi' : i ∉ S.erase j := mt mem_of_mem_erase hiS
    have hT : (insert i (S.erase j)).card = S.card := by
      rw [card_insert_of_notMem hi', card_erase_add_one hj]
    have := key _ (mem_filter.2 ⟨mem_univ _, hT.trans_le hc,
      (forall_mem_insert _ _ _).2 ⟨hi, fun m hm => hf m (mem_of_mem_erase hm)⟩⟩) (by
        rw [hT, act_ins, act_erase hj]
        exact hW.hF _ _ _ _ hij (by simp [activate, hi, hiS]) (by simp [activate, hf j hj]))
    rw [hT, sum_insert hi', ← add_sum_erase _ _ hj] at this
    have : i.val < j.val := hij
    omega
  refine ⟨S, (mem_filter.1 hS).2, hU, fun hq hz => ?_⟩
  by_contra hzS
  by_cases hlt : S.card < q
  · have := key (insert ⟨0, hk⟩ S) (mem_filter.2 ⟨mem_univ _, by rw [card_insert_of_notMem hzS]; omega,
      (forall_mem_insert _ _ _).2 ⟨hz, hf⟩⟩) (by
        rw [card_insert_of_notMem hzS, act_ins, show q - S.card = q - (S.card + 1) + 1 by omega]
        exact hW.hN _ _ (by simp [activate, hz, hzS]))
    simp only [sum_insert hzS, card_insert_of_notMem hzS] at this
    omega
  · obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < S.card)
    exact hzS (hU _ j hz hj (Fin.lt_def.2 (Nat.pos_of_ne_zero fun h => hzS ((Fin.ext h : j = ⟨0, hk⟩) ▸ hj))))

end OMA_g_slow_server_threshold_proof

theorem OMA.solution : type_of% @OMA.S_g_slow_server_threshold.main := by
  intro k hk lam beta mu hmu hpos hl hbeta n
  have hS := OMA_g_slow_server_threshold_proof.optVal_struct hk hmu hpos hl hbeta n
  exact ⟨hS.hQ, hS.hB, hS.hF, hS.hN, OMA_g_slow_server_threshold_proof.exists_opt hk
    (OMA_g_slow_server_threshold_proof.bellmanW_preserves hk hmu hpos hl hbeta hS)⟩
