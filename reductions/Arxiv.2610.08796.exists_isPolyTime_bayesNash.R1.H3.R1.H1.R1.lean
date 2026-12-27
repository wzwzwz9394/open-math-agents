import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1

-- Reduction Arxiv.2610.08796.exists_isPolyTime_bayesNash.R1.H3.R1.H1.R1 of step Arxiv.2610.08796.exists_isPolyTime_bayesNash.R1.H3.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1_H1_R1

open ComplexityTheory Arxiv.«2610.08796» Finset
open scoped Classical

-- The separation of attack and coverage constraints follows the pattern
-- method in Kintali, Security Games, section 2.1 (Hexagon 2612.01198).
-- Here the gap between successive thresholds preserves strict flags too.

-- Among feasible points of no greater slack, maximize the number of tight
-- inequalities. A kernel direction would reach a new tight row.
private theorem pick_vertex {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℚ) (b : I → ℚ) (a : J)
    (bounded : ∀ d : J → ℚ, d ≠ 0 → ∃ i, 0 < A.mulVec d i)
    (x : J → ℚ) (hx : ∀ i, A.mulVec x i ≤ b i) :
    ∃ z : J → ℚ, (∀ i, A.mulVec z i ≤ b i) ∧ z a ≤ x a ∧
      ∀ d : J → ℚ, (∀ i, A.mulVec z i = b i → A.mulVec d i = 0) → d = 0 := by
  classical
  let tight := fun y : J → ℚ => Finset.univ.filter fun i => A.mulVec y i = b i
  let choose := fun m : ℕ => ∃ y : J → ℚ,
    (∀ i, A.mulVec y i ≤ b i) ∧ y a ≤ x a ∧ (tight y).card = m
  have hmem (y : J → ℚ) (hy : ∀ i, A.mulVec y i ≤ b i) (ha : y a ≤ x a) :
      (tight y).card ∈ (range (Fintype.card I + 1)).filter choose :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)), y, hy, ha, rfl⟩
  let S := (range (Fintype.card I + 1)).filter choose
  have hne : S.Nonempty := ⟨_, hmem x hx le_rfl⟩
  obtain ⟨z, hz, hza, hmax⟩ := (mem_filter.mp (max'_mem S hne)).2
  refine ⟨z, hz, hza, ?_⟩
  suffices ∀ d : J → ℚ, (∀ i, A.mulVec z i = b i → A.mulVec d i = 0) → d a ≤ 0 → d = 0 by
    intro d hd
    rcases le_total (d a) 0 with h|h
    · exact this d hd h
    · have hh := this (-d) (by
        intro i hi
        simp [Matrix.mulVec_neg, hd i hi]) (by simpa using h)
      exact neg_eq_zero.mp hh
  intro d hd ha
  by_contra hne'
  let pos := univ.filter fun i => 0 < A.mulVec d i
  obtain ⟨i, hi⟩ := bounded d hne'
  have posne : pos.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let step := fun k => (b k - A.mulVec z k) / A.mulVec d k
  obtain ⟨j, hj, hmin⟩ := exists_min_image pos step posne
  have dj := (mem_filter.mp hj).2
  have nottight : A.mulVec z j ≠ b j := fun h => dj.ne' (hd j h)
  have hstep : 0 < step j :=
    div_pos (sub_pos.mpr (lt_of_le_of_ne (hz j) nottight)) dj
  let y := z + step j • d
  have eq (k : I) : A.mulVec y k = A.mulVec z k + step j * A.mulVec d k := by
    simp [y, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hfeas (k : I) : A.mulVec y k ≤ b k := by
    rw [eq]
    by_cases hk : 0 < A.mulVec d k
    · have h := (le_div_iff₀ hk).mp (hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩))
      linarith
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hstep.le
        (le_of_not_gt hk))).trans (hz k)
  have hcost : y a ≤ x a :=
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hstep.le ha)).trans hza
  have hlim := le_max' S _ (hmem y hfeas hcost)
  rw [← hmax] at hlim
  apply (not_lt_of_ge hlim) (card_lt_card ?_)
  refine ⟨?_, ?_⟩
  · intro k hk
    have he := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [eq, hd k he, mul_zero, add_zero, he]⟩
  · intro h
    have hnew : j ∈ tight y := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [eq]
      simp [step, div_mul_cancel₀ _ dj.ne']
    exact nottight (mem_filter.mp (h hnew)).2

private theorem gram_control {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (D : Matrix I J ℤ) (v : I → ℤ) (z : J → ℚ) (a : J)
    (eqs : (D.map (Int.castRingHom ℚ)).mulVec z = fun i => (v i : ℚ))
    (full : ∀ d : J → ℚ, (D.map (Int.castRingHom ℚ)).mulVec d = 0 → d = 0) :
    (D.transpose * D).det ≠ 0 ∧
    ∃ u : ℤ, (u : ℚ) = ((D.transpose * D).det : ℚ) * z a := by
  let f := Int.castRingHom ℚ
  let P := D.map f
  let G := D.transpose * D
  have eg : f.mapMatrix G = P.transpose * P := by
    unfold G P
    ext i j
    simp [Matrix.mul_apply, f]
  have hne : (P.transpose * P).det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (P.transpose * P).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot'.mpr full
  constructor
  · intro e
    apply hne
    rw [← eg, ← RingHom.map_det, show G.det = 0 from e, map_zero]
  · let w := D.transpose.mulVec v
    have mv (A : Matrix J I ℤ) (b : I → ℤ) :
        (A.map f).mulVec (fun i => (b i : ℚ)) = fun j => ((A.mulVec b j : ℤ) : ℚ) := by
      ext j
      simp [Matrix.mulVec, dotProduct, f]
    have eq : (f.mapMatrix G).mulVec z = fun j => (w j : ℚ) := by
      rw [eg, ← Matrix.mulVec_mulVec]
      change P.transpose.mulVec ((D.map (Int.castRingHom ℚ)).mulVec z) = _
      rw [eqs]
      exact mv D.transpose v
    refine ⟨G.adjugate.mulVec w a, ?_⟩
    have he : (f.mapMatrix G.adjugate).mulVec (fun j => (w j : ℚ)) =
        fun j => ((G.adjugate.mulVec w j : ℤ) : ℚ) := by
      ext j
      simp [Matrix.mulVec, dotProduct, f]
    rw [← eq, Matrix.mulVec_mulVec, ← map_mul, Matrix.adjugate_mul] at he
    have hf : f.mapMatrix (G.det • (1 : Matrix J J ℤ)) = f G.det • (1 : Matrix J J ℚ) := by
      ext i j
      change f ((G.det • (1 : Matrix J J ℤ)) i j) = _
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.one_apply, apply_ite f,
        map_one, map_zero]
    rw [hf, Matrix.smul_mulVec, Matrix.one_mulVec] at he
    exact (congrFun he a).symm

private theorem det_estimate {J : Type} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℤ) (B : ℤ) (h : ∀ j k, |A j k| ≤ B) :
    |A.det| ≤ (Fintype.card J).factorial * B ^ Fintype.card J := by
  rw [Matrix.det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ : Equiv.Perm J, B ^ Fintype.card J := by
      apply sum_le_sum
      intro σ _
      have hsign : |(↑(Equiv.Perm.sign σ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [abs_mul, Int.cast_id, hsign, one_mul, Finset.abs_prod]
      simpa only [prod_const, card_univ] using
        (prod_le_prod (s := univ) (fun i _ => abs_nonneg _) (fun i _ => h (σ i) i))
    _ = _ := by simp [Fintype.card_perm]

-- A nonzero scaled slack has numerator of absolute value at least one.
private theorem small_slack {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (b : I → ℤ) (a : J) (B : ℕ)
    (bound : ∀ i j, |A i j| ≤ (B : ℤ))
    (bounds : ∀ d : J → ℚ, d ≠ 0 → ∃ i, 0 < (A.map (Int.castRingHom ℚ)).mulVec d i)
    (nonneg : ∀ y : J → ℚ,
      (∀ i, (A.map (Int.castRingHom ℚ)).mulVec y i ≤ b i) → 0 ≤ y a)
    (x : J → ℚ) (hx : ∀ i, (A.map (Int.castRingHom ℚ)).mulVec x i ≤ b i)
    (tiny : ((Fintype.card J).factorial : ℚ) *
      ((Fintype.card I : ℚ) * B ^ 2) ^ Fintype.card J * x a < 1) :
    ∃ y : J → ℚ, (∀ i, (A.map (Int.castRingHom ℚ)).mulVec y i ≤ b i) ∧ y a = 0 := by
  classical
  let f := Int.castRingHom ℚ
  obtain ⟨z, hz, hza, full⟩ := pick_vertex (A.map f) (fun i => (b i : ℚ)) a bounds x hx
  let active := fun i => (A.map f).mulVec z i = b i
  let D : Matrix I J ℤ := Matrix.of fun i j => if active i then A i j else 0
  let v : I → ℤ := fun i => if active i then b i else 0
  have mv (d : J → ℚ) (i : I) :
      (D.map f).mulVec d i =
        if active i then (A.map f).mulVec d i else 0 := by
    by_cases hi : active i <;> simp [Matrix.mulVec, dotProduct, D, hi]
  have eqs : (D.map f).mulVec z = fun i => (v i : ℚ) := by
    funext i
    rw [mv]
    by_cases hi : active i
    · simpa only [v, if_pos hi] using (show (A.map f).mulVec z i = b i from hi)
    · simp [v, hi]
  have fact : ∀ d : J → ℚ, (D.map f).mulVec d = 0 → d = 0 := by
    intro d hd
    apply full
    intro i hi
    have e := congrFun hd i
    rw [mv, if_pos (show active i from hi)] at e
    exact e
  obtain ⟨hnz, u, hu⟩ := gram_control D v z a eqs fact
  have hD (i : I) (j : J) : |D i j| ≤ (B : ℤ) := by
    by_cases hi : active i
    · simpa [D, hi] using bound i j
    · simp [D, hi]
  have hG (j k : J) : |(D.transpose * D) j k| ≤ (Fintype.card I : ℤ) * B ^ 2 := by
    rw [Matrix.mul_apply]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _i : I, (B : ℤ)^2 := by
        refine sum_le_sum fun i _ => ?_
        rw [Matrix.transpose_apply, abs_mul, sq]
        exact mul_le_mul (hD i j) (hD i k) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have hdet : |((D.transpose * D).det : ℚ)| ≤ ((Fintype.card J).factorial : ℚ) *
      ((Fintype.card I : ℚ) * B ^ 2) ^ Fintype.card J := by
    exact_mod_cast det_estimate (D.transpose * D) _ hG
  refine ⟨z, hz, ?_⟩
  have hz0 := nonneg z hz
  have hu' : |(u : ℚ)| < 1 := by
    rw [hu, abs_mul, abs_of_nonneg hz0]
    exact lt_of_le_of_lt (mul_le_mul hdet hza hz0 (by positivity)) tiny
  have hu0 : |u| < 1 := by exact_mod_cast hu'
  have hu1 : u = 0 := by have := abs_lt.mp hu0; omega
  rw [hu1, Int.cast_zero] at hu
  exact (mul_eq_zero.mp hu.symm).resolve_left (Int.cast_ne_zero.mpr hnz)

private theorem scaled_error {c d L : ℚ} (hL : 0 < L)
    (hc : 1 / L ≤ c) (h : c * d ≤ 1 / L ^ 2) : d ≤ 1 / L := by
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 / L) hc)
  apply h.trans
  rw [show (1:ℚ) / L ^ 2 = 1 / L * (1 / L) by rw [div_mul_div_comm, one_mul, sq]]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

private theorem trial_residual
    (g : GameInput) (P U : Fin g.numTargets → Prop)
    (E : Fin g.numTypes → Fin g.numTargets → Prop)
    (x : Fin g.numTargets → ℚ) (y : Fin g.numTypes → Fin g.numTargets → ℚ)
    {D K L : ℚ} (hK : 1 ≤ K) (hD : 1 ≤ D) (hL : K * D ≤ L)
    (h :
    let V i t := (1 - x t) * (g.attackerPayoff i t).1 + x t * (g.attackerPayoff i t).2
    let G t := (∑ i, g.prior i * y i t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
    (∑ t, x t) = (g.1 : ℚ) ∧ (∀ t, 0 ≤ x t ∧ x t ≤ 1) ∧
    (∀ i, (∑ t, y i t) = 1 ∧ ∀ t, 0 ≤ y i t) ∧
    (∀ i t u, y i t * (V i u - V i t) ≤ 1 / L ^ 2) ∧
    ∀ t u, x t * (1 - x u) * (G u - G t) ≤ 1 / L ^ 3)
    (flags :
    (∀ t, (P t → 1 / D ≤ x t) ∧ (¬P t → x t ≤ 1 / (K * D)) ∧
      (U t → 1 / D ≤ 1 - x t) ∧ (¬U t → 1 - x t ≤ 1 / (K * D))) ∧
    ∀ i t, (E i t → 1 / L ≤ y i t) ∧ (¬E i t → y i t ≤ 1 / L)) :
    let s := 1 / (K * D)
    let V i t := (1 - x t) * (g.attackerPayoff i t).1 + x t * (g.attackerPayoff i t).2
    let G t := (∑ i, g.prior i * y i t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
    (∑ t, x t) = (g.1 : ℚ) ∧ (∀ t, 0 ≤ x t ∧ x t ≤ 1) ∧
    (∀ i, (∑ t, y i t) = 1 ∧ ∀ t, 0 ≤ y i t) ∧
    (∀ t, (P t → 1 / D ≤ x t) ∧ (¬P t → x t ≤ s) ∧
      (U t → 1 / D ≤ 1 - x t) ∧ (¬U t → 1 - x t ≤ s)) ∧
    (∀ i t, (¬E i t → y i t ≤ s) ∧ (E i t → ∀ u, V i u - V i t ≤ s)) ∧
    ∀ t u, P t → U u → G u - G t ≤ s := by
  have kp : 0 < K := by linarith
  have dp : 0 < D := by linarith
  have lp : 0 < L := lt_of_lt_of_le (by positivity) hL
  have dl : D ≤ L := (le_mul_of_one_le_left dp.le hK).trans hL
  have small := one_div_le_one_div_of_le (by positivity : 0 < K * D) hL
  have large := one_div_le_one_div_of_le dp dl
  obtain ⟨hb, hx, hy, ha, hg⟩ := h
  obtain ⟨hf, he⟩ := flags
  refine ⟨hb, hx, hy, hf, ?_, ?_⟩
  · intro i t
    exact ⟨fun ne => ((he i t).2 ne).trans small, fun et u =>
      (scaled_error lp ((he i t).1 et) (ha i t u)).trans small⟩
  · intro t u ht hu
    have xt := large.trans ((hf t).1 ht)
    have xu := large.trans ((hf u).2.2.1 hu)
    have hgu := hg t u
    rw [mul_assoc, show (1:ℚ) / L ^ 3 = 1 / L * (1 / L ^ 2) by
      rw [div_mul_div_comm, one_mul, show L ^ 3 = L * L ^ 2 by ring]] at hgu
    have hh : _ ≤ 1 / L ^ 2 := le_of_mul_le_mul_left
      (hgu.trans (mul_le_mul_of_nonneg_right xt (by positivity)))
      (lt_of_lt_of_le (by positivity : 0 < 1 / L) xt)
    exact (scaled_error lp xu hh).trans small

private theorem build_lists
    (g : GameInput) (P U : Fin g.numTargets → Prop)
    (E : Fin g.numTypes → Fin g.numTargets → Prop)
    (x : Fin g.numTargets → ℚ) (y : Fin g.numTypes → Fin g.numTargets → ℚ)
    {D : ℚ} (hd : 0 < D) (h :
    let s := (0 : ℚ)
    let V i t := (1 - x t) * (g.attackerPayoff i t).1 + x t * (g.attackerPayoff i t).2
    let G t := (∑ i, g.prior i * y i t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
    (∑ t, x t) = (g.1 : ℚ) ∧ (∀ t, 0 ≤ x t ∧ x t ≤ 1) ∧
    (∀ i, (∑ t, y i t) = 1 ∧ ∀ t, 0 ≤ y i t) ∧
    (∀ t, (P t → 1 / D ≤ x t) ∧ (¬P t → x t ≤ s) ∧
      (U t → 1 / D ≤ 1 - x t) ∧ (¬U t → 1 - x t ≤ s)) ∧
    (∀ i t, (¬E i t → y i t ≤ s) ∧ (E i t → ∀ u, V i u - V i t ≤ s)) ∧
    ∀ t u, P t → U u → G u - G t ≤ s) :
    let feasible (y : List (List ℚ)) :=
      let row (i : Fin g.numTypes) := y[i.val]?.getD []
      let mass (i : Fin g.numTypes) (t : Fin g.numTargets) := (row i)[t.val]?.getD 0
      let gain (t : Fin g.numTargets) :=
        (∑ i : Fin g.numTypes, g.prior i * mass i t) *
          ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
      y.length = g.numTypes ∧
      (∀ i, (row i).length = g.numTargets ∧ (∑ t, mass i t) = 1 ∧ ∀ t, 0 ≤ mass i t) ∧
      (∀ i t, 0 < mass i t → E i t) ∧
      ∀ t u, P t → U u → gain u ≤ gain t
    (∃ x : List ℚ,
      let coord (t : Fin g.numTargets) := x[t.val]?.getD 0
      let value (i : Fin g.numTypes) (t : Fin g.numTargets) :=
        (1 - coord t) * (g.attackerPayoff i t).1 + coord t * (g.attackerPayoff i t).2
      x.length = g.numTargets ∧ (∑ t, coord t) = (g.1 : ℚ) ∧
      (∀ t, 0 ≤ coord t ∧ coord t ≤ 1) ∧
      (∀ t, (P t ↔ 0 < coord t) ∧ (U t ↔ coord t < 1)) ∧
      ∀ i t u, E i t → value i u ≤ value i t) ∧
    ∃ y, feasible y := by
  obtain ⟨hb, hx, hy, hf, ha, hg⟩ := h
  have flags (t : Fin g.numTargets) : (P t ↔ 0 < x t) ∧ (U t ↔ x t < 1) := by
    have q : 0 < 1 / D := by positivity
    obtain ⟨p, np, u, nu⟩ := hf t
    refine ⟨⟨fun h => q.trans_le (p h), fun h => Classical.byContradiction fun hn => h.not_ge (np hn)⟩,
      ⟨fun h => sub_pos.mp (q.trans_le (u h)), fun h =>
        Classical.byContradiction fun hn => (sub_pos.mpr h).not_ge (nu hn)⟩⟩
  have ex (t : Fin g.numTargets) : (List.ofFn x)[t.val]?.getD 0 = x t := by
    simp
  have er (i : Fin g.numTypes) :
      (List.ofFn (fun j => List.ofFn (y j)))[i.val]?.getD [] = List.ofFn (y i) := by
    simp
  have ey (i : Fin g.numTypes) (t : Fin g.numTargets) :
      (List.ofFn (y i))[t.val]?.getD 0 = y i t := by simp
  refine ⟨⟨List.ofFn x, ?_⟩, ⟨List.ofFn (fun j => List.ofFn (y j)), ?_⟩⟩
  · simp only [List.length_ofFn, ex, true_and]
    exact ⟨hb, hx, flags, fun i t u h => sub_nonpos.mp ((ha i t).2 h u)⟩
  · simp only [List.length_ofFn, er, ey, true_and]
    refine ⟨hy, ?_, fun t u ht hu => sub_nonpos.mp (hg t u ht hu)⟩
    intro i t hit
    exact Classical.byContradiction fun hn => hit.not_ge ((ha i t).1 hn)

-- Multiply the trial tables by D to give every retained flag unit margin.
private theorem recover_pattern
    (g : GameInput) (P U : Fin g.numTargets → Prop)
    (E : Fin g.numTypes → Fin g.numTargets → Prop)
    (x : Fin g.numTargets → ℚ) (y : Fin g.numTypes → Fin g.numTargets → ℚ)
    {D K L : ℚ} (hK : 1 ≤ K) (hD : 1 ≤ D) (hL : K * D ≤ L)
    (h :
    let V i t := (1 - x t) * (g.attackerPayoff i t).1 + x t * (g.attackerPayoff i t).2
    let G t := (∑ i, g.prior i * y i t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
    (∑ t, x t) = (g.1 : ℚ) ∧ (∀ t, 0 ≤ x t ∧ x t ≤ 1) ∧
    (∀ i, (∑ t, y i t) = 1 ∧ ∀ t, 0 ≤ y i t) ∧
    (∀ i t u, y i t * (V i u - V i t) ≤ 1 / L ^ 2) ∧
    ∀ t u, x t * (1 - x u) * (G u - G t) ≤ 1 / L ^ 3)
    (flags :
    (∀ t, (P t → 1 / D ≤ x t) ∧ (¬P t → x t ≤ 1 / (K * D)) ∧
      (U t → 1 / D ≤ 1 - x t) ∧ (¬U t → 1 - x t ≤ 1 / (K * D))) ∧
    ∀ i t, (E i t → 1 / L ≤ y i t) ∧ (¬E i t → y i t ≤ 1 / L))
    (lp :
    let J := Option (Fin g.numTargets ⊕ (Fin g.numTypes × Fin g.numTargets))
    ∃ n B : ℕ, ∃ A : Matrix (Fin n) J ℤ, ∃ b : Fin n → ℤ,
    let M := A.map (Int.castRingHom ℚ)
    ((Fintype.card J).factorial : ℚ) * ((n : ℚ) * B ^ 2) ^ Fintype.card J < K ∧
    (∀ i j, |A i j| ≤ (B : ℤ)) ∧
    (∀ d : J → ℚ, d ≠ 0 → ∃ i, 0 < M.mulVec d i) ∧
    ∀ z : J → ℚ, (∀ i, M.mulVec z i ≤ b i) ↔
    let s := z none / D
    let x t := z (some (.inl t)) / D
    let y i t := z (some (.inr (i,t))) / D
    0 ≤ s ∧ s ≤ 1 ∧
    let V i t := (1 - x t) * (g.attackerPayoff i t).1 + x t * (g.attackerPayoff i t).2
    let G t := (∑ i, g.prior i * y i t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
    (∑ t, x t) = (g.1 : ℚ) ∧ (∀ t, 0 ≤ x t ∧ x t ≤ 1) ∧
    (∀ i, (∑ t, y i t) = 1 ∧ ∀ t, 0 ≤ y i t) ∧
    (∀ t, (P t → 1 / D ≤ x t) ∧ (¬P t → x t ≤ s) ∧
      (U t → 1 / D ≤ 1 - x t) ∧ (¬U t → 1 - x t ≤ s)) ∧
    (∀ i t, (¬E i t → y i t ≤ s) ∧ (E i t → ∀ u, V i u - V i t ≤ s)) ∧
    ∀ t u, P t → U u → G u - G t ≤ s) :
    let feasible (y : List (List ℚ)) :=
      let row (i : Fin g.numTypes) := y[i.val]?.getD []
      let mass (i : Fin g.numTypes) (t : Fin g.numTargets) := (row i)[t.val]?.getD 0
      let gain (t : Fin g.numTargets) :=
        (∑ i : Fin g.numTypes, g.prior i * mass i t) *
          ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
      y.length = g.numTypes ∧
      (∀ i, (row i).length = g.numTargets ∧ (∑ t, mass i t) = 1 ∧ ∀ t, 0 ≤ mass i t) ∧
      (∀ i t, 0 < mass i t → E i t) ∧
      ∀ t u, P t → U u → gain u ≤ gain t
    (∃ x : List ℚ,
      let coord (t : Fin g.numTargets) := x[t.val]?.getD 0
      let value (i : Fin g.numTypes) (t : Fin g.numTargets) :=
        (1 - coord t) * (g.attackerPayoff i t).1 + coord t * (g.attackerPayoff i t).2
      x.length = g.numTargets ∧ (∑ t, coord t) = (g.1 : ℚ) ∧
      (∀ t, 0 ≤ coord t ∧ coord t ≤ 1) ∧
      (∀ t, (P t ↔ 0 < coord t) ∧ (U t ↔ coord t < 1)) ∧
      ∀ i t u, E i t → value i u ≤ value i t) ∧
    ∃ y, feasible y := by
  classical
  have kp : 0 < K := by linarith
  have dp : 0 < D := by linarith
  have residual := trial_residual g P U E x y hK hD hL h flags
  obtain ⟨n, B, A, b, price, hB, bounded, system⟩ := lp
  let J := Option (Fin g.numTargets ⊕ (Fin g.numTypes × Fin g.numTargets))
  let z : J → ℚ
    | none => 1 / K
    | some (.inl t) => x t * D
    | some (.inr (i,t)) => y i t * D
  have e0 : z none / D = 1 / (K * D) := by
    change (1:ℚ) / K / D = _
    field_simp
  have ex (t : Fin g.numTargets) : z (some (.inl t)) / D = x t :=
    mul_div_cancel_right₀ (x t) dp.ne'
  have ey (i : Fin g.numTypes) (t : Fin g.numTargets) : z (some (.inr (i,t))) / D = y i t :=
    mul_div_cancel_right₀ (y i t) dp.ne'
  have hz : ∀ i, (A.map (Int.castRingHom ℚ)).mulVec z i ≤ b i := by
    apply (system z).mpr
    simp only [e0, ex, ey]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le hK hD),
      residual⟩
  have small : ((Fintype.card J).factorial : ℚ) *
      ((Fintype.card (Fin n) : ℚ) * B ^ 2) ^ Fintype.card J * z none < 1 := by
    rw [Fintype.card_fin, show z none = 1 / K from rfl, ← mul_div_assoc, mul_one]
    exact (div_lt_one kp).mpr price
  obtain ⟨w, hw, hw0⟩ := small_slack A b (none : J) B hB bounded
    (fun u hu => by simpa only [le_div_iff₀ dp, zero_mul] using ((system u).mp hu).1) z hz small
  have sol := ((system w).mp hw).2.2
  simp only [hw0, zero_div] at sol
  exact build_lists g P U E (fun t => w (some (.inl t)) / D)
    (fun i t => w (some (.inr (i,t))) / D) dp sol

-- A gap for all 2m endpoint distances exists among 2m+1 open intervals.
private theorem free_scale {m : ℕ} (w : Bool × Fin m → ℚ)
    {K : ℚ} (hk : 1 ≤ K) :
    ((range (2 * m + 1)).filter (fun j => ∀ i, w i ≤ 1 / K ^ (j+1) ∨
      1 / K ^ j ≤ w i)).Nonempty := by
  have kp : 0 < K := by linarith
  by_contra h
  have bad (j : Fin (2*m+1)) : ∃ i, 1 / K ^ (j.val+1) < w i ∧ w i < 1 / K ^ j.val := by
    by_contra! no
    exact h ⟨j.val, mem_filter.mpr ⟨mem_range.mpr j.isLt, fun i =>
      or_iff_not_imp_left.mpr fun hn => no i (lt_of_not_ge hn)⟩⟩
  choose f hf using bad
  have mono {j k : Fin (2*m+1)} (lt : j < k) : w (f k) < w (f j) := by
    have hle : j.val+1 ≤ k.val := lt
    exact (hf k).2.trans ((one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hk hle)).trans_lt (hf j).1)
  have hi : Function.Injective f := by
    intro j k e
    rcases lt_trichotomy j k with h|h|h
    · exact False.elim ((mono h).ne (congrArg w e.symm))
    · exact h
    · exact False.elim ((mono h).ne (congrArg w e))
  have hn := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hn
  omega

private theorem flag_witness
    (g : GameInput) (x : Fin g.numTargets → ℚ) (y : Fin g.numTypes → Fin g.numTargets → ℚ)
    (K : ℚ) (hk : 1 ≤ K) (hk' : ∃ k : ℕ, K = k) :
    let L := K ^ (2 * g.numTargets + 1)
    let mask :=
      let w (i : Bool × Fin g.numTargets) := if i.1 then x i.2 else 1 - x i.2
      let S := (range (2 * g.numTargets + 1)).filter fun j =>
        ∀ i, w i ≤ 1 / K ^ (j+1) ∨ 1 / K ^ j ≤ w i
      let j := if h : S.Nonempty then S.min' h else 0
      (List.ofFn (fun t => decide (1 / K ^ j ≤ x t)),
        List.ofFn (fun t => decide (1 / K ^ j ≤ 1 - x t)),
        List.ofFn (fun i => List.ofFn (fun t => decide (1 / L ≤ y i t))))
    let P (t : Fin g.numTargets) := mask.1[t.val]?.getD false = true
    let U (t : Fin g.numTargets) := mask.2.1[t.val]?.getD false = true
    let E (i : Fin g.numTypes) (t : Fin g.numTargets) :=
      (mask.2.2[i.val]?.getD [])[t.val]?.getD false = true
    ∃ d : ℕ, 1 ≤ (d : ℚ) ∧ K * d ≤ L ∧
    let D := (d : ℚ)
    (∀ t, (P t → 1 / D ≤ x t) ∧ (¬P t → x t ≤ 1 / (K * D)) ∧
      (U t → 1 / D ≤ 1 - x t) ∧ (¬U t → 1 - x t ≤ 1 / (K * D))) ∧
    ∀ i t, (E i t → 1 / L ≤ y i t) ∧ (¬E i t → y i t ≤ 1 / L) := by
  let w (i : Bool × Fin g.numTargets) := if i.1 then x i.2 else 1 - x i.2
  let S := (range (2 * g.numTargets + 1)).filter fun j =>
    ∀ i, w i ≤ 1 / K ^ (j+1) ∨ 1 / K ^ j ≤ w i
  have hs : S.Nonempty := free_scale w hk
  let j := S.min' hs
  have hj : (if h : S.Nonempty then S.min' h else 0) = j := dif_pos hs
  obtain ⟨jlt, gap⟩ := mem_filter.mp (min'_mem S hs)
  have le : j + 1 ≤ 2 * g.numTargets + 1 := mem_range.mp jlt
  obtain ⟨k, ek⟩ := hk'
  have ed : ((k ^ j : ℕ) : ℚ) = K ^ j := by rw [Nat.cast_pow, ek]
  refine ⟨k ^ j, ed.symm ▸ one_le_pow₀ hk, ?_, ?_⟩
  · rw [ed, ← pow_succ']
    exact pow_le_pow_right₀ hk le
  · simp only [ed]
    constructor
    · intro t
      have gl : x t ≤ 1 / (K * K ^ j) ∨ 1 / K ^ j ≤ x t := by
        simpa [w, pow_succ'] using gap (true,t)
      have gu : 1 - x t ≤ 1 / (K * K ^ j) ∨ 1 / K ^ j ≤ 1 - x t := by
        simpa [w, pow_succ'] using gap (false,t)
      simp only [List.getElem?_ofFn, dif_pos t.isLt, Fin.eta, Option.getD_some, decide_eq_true_eq]
      change (1 / K ^ (if h : S.Nonempty then S.min' h else 0) ≤ x t → _) ∧
        (¬1 / K ^ (if h : S.Nonempty then S.min' h else 0) ≤ x t → _) ∧
        (1 / K ^ (if h : S.Nonempty then S.min' h else 0) ≤ 1 - x t → _) ∧
        (¬1 / K ^ (if h : S.Nonempty then S.min' h else 0) ≤ 1 - x t → _)
      rw [hj]
      exact ⟨id, gl.resolve_right, id, gu.resolve_right⟩
    · intro i t
      simp
      grind

/-- Produce probability tables with small complementarity products. No support
or threshold decisions are required, including for zero-prior types. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ F : GameInput → EquilibriumOutput, IsPolyTime F ∧
    ∀ g : GameInput, g.Valid →
    let K := (2 : ℚ) ^ (((BitstringEncoding.bitEncode g).length + 2) ^ k)
    let L := K ^ (2 * g.numTargets + 1)
    let x (t : Fin g.numTargets) := (F g).1[t.val]?.getD 0
    let y (i : Fin g.numTypes) (t : Fin g.numTargets) := ((F g).2[i.val]?.getD [])[t.val]?.getD 0
    let V i t := (1 - x t) * (g.attackerPayoff i t).1 + x t * (g.attackerPayoff i t).2
    let G t := (∑ i, g.prior i * y i t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
    (∑ t, x t) = (g.1 : ℚ) ∧ (∀ t, 0 ≤ x t ∧ x t ≤ 1) ∧
    (∀ i, (∑ t, y i t) = 1 ∧ ∀ t, 0 ≤ y i t) ∧
    (∀ i t u, y i t * (V i u - V i t) ≤ 1 / L ^ 2) ∧
    ∀ t u, x t * (1 - x u) * (G u - G t) ≤ 1 / L ^ 3

/-- Bit complexity of a fixed scan of the input and the trial tables.
There are two distances to check per target and one cutoff for the rows. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ F : GameInput → EquilibriumOutput, IsPolyTime F →
    IsPolyTime (fun g : GameInput =>
    let K := (2 : ℚ) ^ (((BitstringEncoding.bitEncode g).length + 2) ^ k)
    let L := K ^ (2 * g.numTargets + 1)
    let x (t : Fin g.numTargets) := (F g).1[t.val]?.getD 0
    let y (i : Fin g.numTypes) (t : Fin g.numTargets) := ((F g).2[i.val]?.getD [])[t.val]?.getD 0
    let w (i : Bool × Fin g.numTargets) := if i.1 then x i.2 else 1 - x i.2
    let S := (range (2 * g.numTargets + 1)).filter fun j =>
      ∀ i, w i ≤ 1 / K ^ (j+1) ∨ 1 / K ^ j ≤ w i
    let j := if h : S.Nonempty then S.min' h else 0
    (List.ofFn (fun t => decide (1 / K ^ j ≤ x t)),
      List.ofFn (fun t => decide (1 / K ^ j ≤ 1 - x t)),
      List.ofFn (fun i => List.ofFn (fun t => decide (1 / L ≤ y i t)))))

/-- Clear denominators in the scaled inequalities. The scale D need only
enter the right hand side, so the coefficient bound is uniform in D. -/
def H3 : Prop :=
  ∃ k : ℕ, ∀ g : GameInput, g.Valid → ∀ d : ℕ, 1 ≤ (d : ℚ) →
    ∀ P U : Fin g.numTargets → Prop, ∀ E : Fin g.numTypes → Fin g.numTargets → Prop,
    let D := (d : ℚ)
    let K := (2 : ℚ) ^ (((BitstringEncoding.bitEncode g).length + 2) ^ k)
    let J := Option (Fin g.numTargets ⊕ (Fin g.numTypes × Fin g.numTargets))
    ∃ n B : ℕ, ∃ A : Matrix (Fin n) J ℤ, ∃ b : Fin n → ℤ,
    let M := A.map (Int.castRingHom ℚ)
    ((Fintype.card J).factorial : ℚ) * ((n : ℚ) * B ^ 2) ^ Fintype.card J < K ∧
    (∀ i j, |A i j| ≤ (B : ℤ)) ∧
    (∀ d : J → ℚ, d ≠ 0 → ∃ i, 0 < M.mulVec d i) ∧
    ∀ z : J → ℚ, (∀ i, M.mulVec z i ≤ b i) ↔
    let s := z none / D
    let x t := z (some (.inl t)) / D
    let y i t := z (some (.inr (i,t))) / D
    0 ≤ s ∧ s ≤ 1 ∧
    let V i t := (1 - x t) * (g.attackerPayoff i t).1 + x t * (g.attackerPayoff i t).2
    let G t := (∑ i, g.prior i * y i t) * ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
    (∑ t, x t) = (g.1 : ℚ) ∧ (∀ t, 0 ≤ x t ∧ x t ≤ 1) ∧
    (∀ i, (∑ t, y i t) = 1 ∧ ∀ t, 0 ≤ y i t) ∧
    (∀ t, (P t → 1 / D ≤ x t) ∧ (¬P t → x t ≤ s) ∧
      (U t → 1 / D ≤ 1 - x t) ∧ (¬U t → 1 - x t ≤ s)) ∧
    (∀ i t, (¬E i t → y i t ≤ s) ∧ (E i t → ∀ u, V i u - V i t ≤ s)) ∧
    ∀ t u, P t → U u → G u - G t ≤ s

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1.H1 := by
  intro approx scan rows
  obtain ⟨k, rep⟩ := rows
  obtain ⟨F, hf, good⟩ := approx k
  refine ⟨_, scan k F hf, ?_⟩
  intro g hg
  let K := (2 : ℚ) ^ (((BitstringEncoding.bitEncode g).length + 2) ^ k)
  let L := K ^ (2 * g.numTargets + 1)
  let x (t : Fin g.numTargets) := (F g).1[t.val]?.getD 0
  let y (i : Fin g.numTypes) (t : Fin g.numTargets) := ((F g).2[i.val]?.getD [])[t.val]?.getD 0
  have hk : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hk' : ∃ v : ℕ, K = v := by
    exact ⟨(2 : ℕ) ^ (((BitstringEncoding.bitEncode g).length + 2) ^ k), by simp [K]⟩
  obtain ⟨d, hd, hdl, flags⟩ := flag_witness g x y K hk hk'
  exact recover_pattern g _ _ _ x y hk hd hdl (good g hg) flags (rep g hg d hd _ _ _)

end OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1_H1_R1
