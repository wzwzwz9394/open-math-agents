import OMAReductions.R_mo_459658_R1

/- Credit: @bigdegenenergy. -/

open Set Filter Topology

namespace OMA.HilbertSmithOne

variable {M : Type*} [TopologicalSpace M]
variable {p : ℕ} [Fact p.Prime] [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M]

private theorem tendsto_powers : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simpa only [PadicInt.norm_p_pow, zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ p))
      (inv_lt_one_of_one_lt₀ hp)

/-- Joint continuity gives a uniform local bound for sufficiently small group elements. -/
private theorem small_action {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ (a : ℤ_[p]), ‖a‖ < ε → ∀ y ∈ V, a +ᵥ y ∈ U := by
  have h : (fun q : ℤ_[p] × M => q.1 +ᵥ q.2) ⁻¹' U ∈ 𝓝 ((0 : ℤ_[p]), x) :=
    (hU.preimage continuous_vadd).mem_nhds (by simpa using hx)
  obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.mp hV
  refine ⟨ε, hε, W, hWo, hxW, fun a ha y hy => ?_⟩
  have haA : a ∈ A := hball (by simpa [Metric.mem_ball, dist_zero_right] using ha)
  exact hAV (show (a, y) ∈ A ×ˢ V from ⟨haA, hWV hy⟩)

private theorem chart_interval (e : OpenPartialHomeomorph M ℝ) {x : M}
    (hx : x ∈ e.source) {V : Set M} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ l u : ℝ, e x ∈ Ioo l u ∧ Ioo l u ⊆ e.target ∧ e.symm '' Ioo l u ⊆ V := by
  have hO := e.isOpen_image_of_subset_source (hV.inter e.open_source)
    (inter_subset_right : V ∩ e.source ⊆ e.source)
  obtain ⟨l, u, hlu, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hO.mem_nhds (mem_image_of_mem e ⟨hxV, hx⟩))
  refine ⟨l, u, hlu, ?_, ?_⟩
  · intro t ht
    obtain ⟨y, hy, rfl⟩ := hs ht
    exact e.map_source hy.2
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hs ht
    simpa only [e.left_inv hy.2] using hy.1

private theorem chart_order (e : OpenPartialHomeomorph M ℝ) {l u : ℝ}
    (hlu : l < u) (ht : Ioo l u ⊆ e.target) {a : ℤ_[p]}
    (ha : MapsTo (fun y : M => a +ᵥ y) (e.symm '' Ioo l u) e.source) :
    let S := e.symm '' Ioo l u
    (∀ x ∈ S, ∀ y ∈ S, e x < e y → e (a +ᵥ x) < e (a +ᵥ y)) ∨
    (∀ x ∈ S, ∀ y ∈ S, e x < e y → e (a +ᵥ y) < e (a +ᵥ x)) := by
  let f := fun t : ℝ => e (a +ᵥ e.symm t)
  have hc : ContinuousOn f (Ioo l u) :=
    e.continuousOn.comp
      ((continuous_const_vadd a).comp_continuousOn (e.continuousOn_symm.mono ht))
      (fun t ht' => ha (mem_image_of_mem _ ht'))
  have hi : InjOn f (Ioo l u) := by
    intro s hs t ht' h
    have h' := e.injOn (ha (mem_image_of_mem _ hs)) (ha (mem_image_of_mem _ ht')) h
    have h'' := congrArg (fun y : M => (-a) +ᵥ y) h'
    exact e.symm.injOn (ht hs) (ht ht') (by simpa [← add_vadd] using h'')
  rcases hc.strictMonoOn_of_injOn_Ioo hlu hi with hm | hm
  · left
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht', rfl⟩ h
    exact hm hs ht' (by simpa only [e.right_inv (ht hs), e.right_inv (ht ht')] using h)
  · right
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht', rfl⟩ h
    exact hm hs ht' (by simpa only [e.right_inv (ht hs), e.right_inv (ht ht')] using h)

private theorem orbit_bound {r : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hs : ∀ i j, i < N → j < N → r i < r j → r (i+1) < r (j+1)) :
    (r 0 < r 1 → r 1 ≤ r N) ∧ (r 1 < r 0 → r N ≤ r 1) := by
  have path (f : ℕ → ℝ) (hf : ∀ i, i+1 < N → f i < f (i+1) → f (i+1) < f (i+2))
      (h : f 0 < f 1) : f 1 ≤ f N := by
    have aux : ∀ k, k < N → f k < f (k+1) ∧ f 1 ≤ f (k+1) := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨h, le_rfl⟩
      | succ k ih =>
        intro hk
        have h' := ih (by omega)
        exact ⟨hf k hk h'.1, h'.2.trans (hf k hk h'.1).le⟩
    obtain ⟨k, rfl⟩ : ∃ k, N = k+1 := ⟨N-1, by omega⟩
    exact (aux k (by omega)).2
  refine ⟨path r (fun i hi h => hs i (i+1) (by omega) hi h), ?_⟩
  intro h
  have hv := path (fun i => -r i) (fun i hi hi' =>
    neg_lt_neg (hs (i+1) i hi (by omega) (by simpa using hi'))) (by simpa using h)
  simpa using hv

/-- A sufficiently deep doubled power acts as the identity near any specified point. -/
private theorem locally_fixed (e : OpenPartialHomeomorph M ℝ) {x : M} (hx : x ∈ e.source)
    (k₀ : ℕ) : ∃ k ≥ k₀, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, (((p : ℤ_[p]) ^ k + (p : ℤ_[p]) ^ k)) +ᵥ y = y := by
  obtain ⟨ε, hε, W, hWo, hxW, hW⟩ := small_action (p := p) e.open_source hx
  obtain ⟨l, u, hlu, ht, hSW⟩ := chart_interval e hx hWo hxW
  let S := e.symm '' Ioo l u
  have hxS : x ∈ S := ⟨e x, hlu, e.left_inv hx⟩
  have hSo : IsOpen S := e.isOpen_image_symm_of_subset_target isOpen_Ioo ht
  have hSe : S ⊆ e.source := by
    rintro _ ⟨t, ht', rfl⟩
    exact e.map_target (ht ht')
  obtain ⟨δ, hδ, V, hVo, hxV, hV⟩ := small_action (p := p) hSo hxS
  have hpow : ∀ᶠ k : ℕ in atTop, ‖(p : ℤ_[p]) ^ k‖ < min ε δ :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_powers (p := p)) (Iio_mem_nhds (lt_min hε hδ))
  obtain ⟨k, hk₀, hk⟩ := ((eventually_ge_atTop k₀).and hpow).exists
  let c : ℤ_[p] := (p : ℤ_[p]) ^ k
  have hct : MapsTo (fun y : M => c +ᵥ y) S e.source :=
    fun y hy => hW c (lt_of_lt_of_le hk (min_le_left ..)) y (hSW hy)
  have horbit (z : ℤ_[p]) (y : M) (hy : y ∈ V) : (z * c) +ᵥ y ∈ S := by
    apply hV _ _ _ hy
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg c) (PadicInt.norm_le_one z)).trans_lt
      (hk.trans_le (min_le_right ..))
  have hord := chart_order e (hlu.1.trans hlu.2) ht hct
  refine ⟨k, hk₀, V, hVo, hxV, fun y hy => ?_⟩
  let b : ℤ_[p] := c + c
  let q : ℕ → M := fun i => (i • b) +ᵥ y
  have hq (i : ℕ) : q i ∈ S := by
    change (i • (c+c)) +ᵥ y ∈ S
    rw [nsmul_eq_mul, ← two_mul, ← mul_assoc]
    exact horbit _ y hy
  have hcq (i : ℕ) : c +ᵥ q i ∈ S := by
    change c +ᵥ ((i • (c+c)) +ᵥ y) ∈ S
    rw [← add_vadd, nsmul_eq_mul, ← two_mul, ← mul_assoc, ← one_add_mul]
    exact horbit _ y hy
  have hsucc (i : ℕ) : q (i+1) = c +ᵥ (c +ᵥ q i) := by
    change (i+1) • b +ᵥ y = c +ᵥ (c +ᵥ (i • b +ᵥ y))
    rw [succ_nsmul, add_comm (i • b) b, add_vadd]
    exact add_vadd c c _
  let r : ℕ → ℝ := fun i => e (q i)
  have hstep (i j : ℕ) (h : r i < r j) : r (i+1) < r (j+1) := by
    change e (q (i+1)) < e (q (j+1))
    rw [hsucc, hsucc]
    rcases hord with hm | hm
    · exact hm _ (hcq i) _ (hcq j) (hm _ (hq i) _ (hq j) h)
    · exact hm _ (hcq j) _ (hcq i) (hm _ (hq i) _ (hq j) h)
  have htend : Tendsto (fun m : ℕ => r (p^m)) atTop (𝓝 (r 0)) := by
    have hpw : Tendsto (fun m : ℕ => (p^m : ℕ) • b) atTop (𝓝 0) := by
      simpa [nsmul_eq_mul, Nat.cast_pow] using (tendsto_powers (p := p)).mul_const b
    have hq' : Tendsto (fun m : ℕ => q (p^m)) atTop (𝓝 (q 0)) := by
      simpa [q] using hpw.vadd (tendsto_const_nhds (x := y))
    exact (e.continuousOn.continuousAt (e.open_source.mem_nhds (hSe (hq 0)))).tendsto.comp hq'
  have heq : r 1 = r 0 := by
    have hd (m : ℕ) := orbit_bound (r := r) (N := p^m)
      (pow_pos (Fact.out : p.Prime).pos _) (fun i j _ _ => hstep i j)
    rcases lt_trichotomy (r 1) (r 0) with h | h | h
    · exact (h.not_ge (le_of_tendsto' htend fun m => (hd m).2 h)).elim
    · exact h
    · exact (h.not_ge (ge_of_tendsto' htend fun m => (hd m).1 h)).elim
  have hf := e.injOn (hSe (hq 1)) (hSe (hq 0)) heq
  simpa [q, b, c] using hf

/-- On a connected one-manifold, the interior of the fixed set of a doubled power is closed.
At a boundary point, two nearby fixed points rule out order reversal. A deeper power
then gives a finite return to the starting point, which rules out strict motion. -/
private theorem fixed_interior_closed [T2Space M]
    (E : M → OpenPartialHomeomorph M ℝ) (hE : ∀ x, x ∈ (E x).source) (k₀ : ℕ) :
    IsClosed (interior {y : M | ((p : ℤ_[p]) ^ k₀ + (p : ℤ_[p]) ^ k₀) +ᵥ y = y}) := by
  let a : ℤ_[p] := (p : ℤ_[p]) ^ k₀ + (p : ℤ_[p]) ^ k₀
  let F := {y : M | a +ᵥ y = y}
  let U := interior F
  have hF : IsClosed F := isClosed_eq (continuous_const_vadd a) continuous_id
  change IsClosed U
  apply closure_subset_iff_isClosed.mp
  intro x hx
  by_cases hxU : x ∈ U
  · exact hxU
  have hxF : a +ᵥ x = x := closure_minimal interior_subset hF hx
  let e := E x
  have hxe : x ∈ e.source := hE x
  obtain ⟨l, u, hlu, ht, hsub⟩ := chart_interval e hxe
    (e.open_source.preimage (continuous_const_vadd a)) (by simpa [hxF] using hxe)
  let S := e.symm '' Ioo l u
  have hSo : IsOpen S := e.isOpen_image_symm_of_subset_target isOpen_Ioo ht
  have hxS : x ∈ S := ⟨e x, hlu, e.left_inv hxe⟩
  have hSe : S ⊆ e.source := by
    rintro _ ⟨t, ht', rfl⟩
    exact e.map_target (ht ht')
  have hm : ∀ y ∈ S, ∀ z ∈ S, e y < e z → e (a +ᵥ y) < e (a +ᵥ z) := by
    rcases chart_order e (hlu.1.trans hlu.2) ht hsub with hm | hm
    · exact hm
    · obtain ⟨z, hzS, hzU⟩ := mem_closure_iff.mp hx S hSo hxS
      have hzF : a +ᵥ z = z := show z ∈ F from interior_subset hzU
      have hne : e x ≠ e z := fun h => hxU ((e.injOn hxe (hSe hzS) h).symm ▸ hzU)
      rcases lt_or_gt_of_ne hne with h | h
      · have hf := hm x hxS z hzS h
        rw [hxF, hzF] at hf
        exact (h.asymm hf).elim
      · have hf := hm z hzS x hxS h
        rw [hxF, hzF] at hf
        exact (h.asymm hf).elim
  obtain ⟨k, hk, V, hVo, hxV, hV⟩ := locally_fixed (p := p) e hxe k₀
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  let N := p ^ d
  have hN : 0 < N := pow_pos (Fact.out : p.Prime).pos _
  have haN : N • a = (p : ℤ_[p]) ^ (k₀+d) + (p : ℤ_[p]) ^ (k₀+d) := by
    simp only [N, a, nsmul_eq_mul, Nat.cast_pow, pow_add]
    ring
  let W := V ∩ ⋂ i : Fin (N+1), (fun y : M => ((i : ℕ) • a) +ᵥ y) ⁻¹' S
  have hWo : IsOpen W := hVo.inter (isOpen_iInter_of_finite fun i =>
    hSo.preimage (continuous_const_vadd ((i : ℕ) • a)))
  have hxW : x ∈ W := by
    refine ⟨hxV, mem_iInter.mpr fun i => ?_⟩
    have hfix (j : ℕ) : (j • a) +ᵥ x = x := by
      induction j with
      | zero => simp
      | succ j ih => rw [succ_nsmul, add_vadd, hxF, ih]
    change ((i : ℕ) • a) +ᵥ x ∈ S
    rw [hfix]
    exact hxS
  apply mem_interior_iff_mem_nhds.mpr (mem_nhds_iff.mpr ⟨W, ?_, hWo, hxW⟩)
  intro y hy
  let q : ℕ → M := fun i => (i • a) +ᵥ y
  have hq (i : ℕ) (hi : i ≤ N) : q i ∈ S :=
    mem_iInter.mp hy.2 ⟨i, by omega⟩
  have hqN : q N = y := by
    change (N • a) +ᵥ y = y
    rw [haN]
    exact hV y hy.1
  have hq0 : q 0 = y := by simp [q]
  have hsucc (i : ℕ) : q (i+1) = a +ᵥ q i := by
    change ((i+1) • a) +ᵥ y = a +ᵥ ((i • a) +ᵥ y)
    rw [succ_nsmul, add_comm (i • a) a, add_vadd]
  let r := fun i => e (q i)
  have hrN : r N = r 0 := congrArg e (hqN.trans hq0.symm)
  have hstep (i j : ℕ) (hi : i < N) (hj : j < N) (h : r i < r j) : r (i+1) < r (j+1) := by
    change e (q (i+1)) < e (q (j+1))
    rw [hsucc, hsucc]
    exact hm _ (hq _ hi.le) _ (hq _ hj.le) h
  have hd := orbit_bound hN hstep
  have heq : r 1 = r 0 := by
    rcases lt_trichotomy (r 1) (r 0) with h | h | h
    · exact (h.not_ge (hrN ▸ hd.2 h)).elim
    · exact h
    · exact (h.not_ge (hrN ▸ hd.1 h)).elim
  have hf := e.injOn (hSe (hq 1 hN)) (hSe (hq 0 (Nat.zero_le _))) heq
  change a +ᵥ y = y
  simpa [q] using hf

end OMA.HilbertSmithOne

open OMA.HilbertSmithOne in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_459658_R1.H1 := by
  intro p hp n M t hT hC hChart hConn hAdd hCont hn hf
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · have : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
    have : Subsingleton M := ⟨fun x y => by
      have hc : IsClopen ({x} : Set M) := ⟨isClosed_singleton, isOpen_discrete _⟩
      have hu := hc.eq_univ ⟨x, mem_singleton x⟩
      have hy : y ∈ ({x} : Set M) := hu.symm ▸ mem_univ y
      exact (mem_singleton_iff.mp hy).symm⟩
    have he : (1 : ℤ_[p]) = 0 := eq_of_vadd_eq_vadd fun y : M => Subsingleton.elim _ _
    exact one_ne_zero he
  · let L : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
    let E := fun x : M => (chartAt (EuclideanSpace ℝ (Fin 1)) x).transHomeomorph L
    have hE (x : M) : x ∈ (E x).source := mem_chart_source _ x
    let x : M := Classical.choice (inferInstance : Nonempty M)
    obtain ⟨k, _, V, hVo, hxV, hV⟩ := locally_fixed (p := p) (E x) (hE x) 0
    let a : ℤ_[p] := (p : ℤ_[p]) ^ k + (p : ℤ_[p]) ^ k
    let F := {y : M | a +ᵥ y = y}
    have hc : IsClopen (interior F) := ⟨fixed_interior_closed E hE k, isOpen_interior⟩
    have hxF : x ∈ interior F := mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (hVo.mem_nhds hxV) hV)
    have hu : interior F = univ := hc.eq_univ ⟨x, hxF⟩
    have ha : a = 0 := eq_of_vadd_eq_vadd fun y : M => by
      have hy : y ∈ interior F := by rw [hu]; exact mem_univ y
      have hy' : y ∈ F := interior_subset hy
      change a +ᵥ y = y at hy'
      simpa only [zero_vadd] using hy'
    have hp' : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact (mul_ne_zero two_ne_zero (pow_ne_zero k hp')) ((two_mul _).trans ha)
