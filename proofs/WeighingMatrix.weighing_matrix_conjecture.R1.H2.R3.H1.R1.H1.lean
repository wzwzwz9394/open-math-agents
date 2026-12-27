import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1

/-! Paley tournament adjacency matrix over GF(4k - 1) for prime power q = 4k - 1. -/

open scoped BigOperators

theorem OMA.solution :
    OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1.H1 := by
  classical
  intro k hk hpp
  obtain ⟨p, n, hp, hn, hpn⟩ := hpp
  have : Fact p.Prime := ⟨hp.nat_prime⟩
  let F := GaloisField p n
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 * k - 1 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n (Nat.ne_of_gt hn), hpn]
  have hp_ne2 : p ≠ 2 := by
    intro h2
    have hdvd : 2 ∣ 4 * k - 1 := by
      rw [← hpn, h2]
      exact dvd_pow_self 2 (Nat.ne_of_gt hn)
    omega
  have hchar : ringChar F = p := by
    have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
    exact ringChar.eq F p
  have hchar2 : ringChar F ≠ 2 := by rw [hchar]; exact hp_ne2
  have hmod4 : Fintype.card F % 4 = 3 := by rw [hcard]; omega
  have hneg1 : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
    omega
  let e : Fin (4 * k - 1) ≃ F := Fintype.equivOfCardEq (by simp only [Fintype.card_fin, hcard])
  have hχ_zero : quadraticChar F 0 = 0 := quadraticChar_zero
  have hχ_neg : ∀ x : F, quadraticChar F (-x) = -quadraticChar F x := by
    intro x
    rw [← neg_one_mul, map_mul, hneg1, neg_one_mul]
  have hχ_inv : ∀ x : F, x ≠ 0 → quadraticChar F x⁻¹ = quadraticChar F x := by
    intro x hx
    have hmul : quadraticChar F x * quadraticChar F x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    rcases quadraticChar_dichotomy hx with h1 | hm1
    · rw [h1] at hmul ⊢; linarith only [hmul]
    · rw [hm1] at hmul ⊢; linarith only [hmul]
  have hχ_sum : ∑ x : F, quadraticChar F x = 0 := quadraticChar_sum_zero hchar2
  have hχ_shift : ∀ a : F, ∑ x : F, quadraticChar F (a - x) = 0 := by
    intro a
    change ∑ x : F, quadraticChar F (Equiv.subLeft a x) = 0
    rw [Equiv.sum_comp (Equiv.subLeft a) (fun y => quadraticChar F y)]
    exact hχ_sum
  have hχ_corr : ∀ a b : F, a ≠ b → ∑ x : F, quadraticChar F (a - x) * quadraticChar F (b - x) = -1 := by
    intro a b hab
    let d := b - a
    have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
    have h1 : ∑ x : F, quadraticChar F (a - x) * quadraticChar F (b - x) =
        ∑ y : F, quadraticChar F y * quadraticChar F (y + d) := by
      rw [← Equiv.sum_comp (Equiv.subLeft a) (fun y => quadraticChar F y * quadraticChar F (y + d))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : a - x + d = b - x := by simp [d]
      simp [this]
    rw [h1]
    have h2 : ∑ y : F, quadraticChar F y * quadraticChar F (y + d) =
        ∑ y ∈ Finset.univ.erase (0 : F), quadraticChar F (1 + d * y⁻¹) := by
      rw [← Finset.add_sum_erase Finset.univ (fun y => quadraticChar F y * quadraticChar F (y + d)) (Finset.mem_univ 0)]
      rw [hχ_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
      rw [← hχ_inv y hy0, ← map_mul]
      congr 1
      rw [mul_add, inv_mul_cancel₀ hy0, mul_comm y⁻¹ d]
    rw [h2]
    have h3 : ∑ y ∈ Finset.univ.erase (0 : F), quadraticChar F (1 + d * y⁻¹) =
        ∑ z ∈ Finset.univ.erase (1 : F), quadraticChar F z := by
      refine Finset.sum_bij (fun y _ => 1 + d * y⁻¹) ?_ ?_ ?_ ?_
      · intro y hy
        have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have : d * y⁻¹ = 0 := by linear_combination heq
        exact (mul_ne_zero hd (inv_ne_zero hy0)) this
      · intro y₁ _ y₂ _ heq
        exact inv_injective (mul_left_cancel₀ hd (add_left_cancel heq))
      · intro z hz
        have hz1 : z ≠ 1 := Finset.ne_of_mem_erase hz
        have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        refine ⟨d * (z - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero hz'), Finset.mem_univ _⟩, ?_⟩
        rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel]
      · intro _ _; rfl
    rw [h3]
    have hsplit := Finset.add_sum_erase Finset.univ (fun z => quadraticChar F z) (Finset.mem_univ (1 : F))
    rw [hχ_sum, map_one (quadraticChar F)] at hsplit
    linarith only [hsplit]
  let A : Fin (4 * k - 1) → Fin (4 * k - 1) → ℤ :=
    fun i j => if quadraticChar F (e i - e j) = 1 then 1 else 0
  have hbit : ∀ i j, A i j = 0 ∨ A i j = 1 := by
    intro i j
    dsimp only [A]
    split_ifs <;> simp
  have hedge : ∀ i j, A i j + A j i = if i = j then 0 else 1 := by
    intro i j
    dsimp only [A]
    by_cases hij : i = j
    · subst hij
      simp [sub_self, hχ_zero]
    · have hne : e i - e j ≠ 0 := sub_ne_zero.mpr (fun h => hij (e.injective h))
      have hswap : quadraticChar F (e j - e i) = -quadraticChar F (e i - e j) := by
        rw [show e j - e i = -(e i - e j) by ring, hχ_neg]
      rw [if_neg hij, hswap]
      rcases quadraticChar_dichotomy hne with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
  have hbound : ∀ i j, i ≠ j → (∑ x, A i x * A j x) ≤ (k : ℤ) - 1 := by
    intro i j hij
    let a := e i
    let b := e j
    have hab : a ≠ b := fun h => hij (e.injective h)
    let f : F → F → ℤ := fun u x => if quadraticChar F (u - x) = 1 then 1 else 0
    have hreindex : ∑ x : Fin (4 * k - 1), A i x * A j x = ∑ x : F, f a x * f b x :=
      Equiv.sum_comp e (fun x => f a x * f b x)
    rw [hreindex]
    let S : Finset F := (Finset.univ.erase a).erase b
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    have hf_self : ∀ u : F, f u u = 0 := by
      intro u
      simp [f, sub_self]
    have hdrop : ∑ x : F, f a x * f b x = ∑ x ∈ S, f a x * f b x := by
      rw [← Finset.add_sum_erase Finset.univ (fun x => f a x * f b x) (Finset.mem_univ a),
          hf_self a, zero_mul, zero_add,
          ← Finset.add_sum_erase (Finset.univ.erase a) (fun x => f a x * f b x) hb_mem,
          hf_self b, mul_zero, zero_add]
    have h2f : ∀ u x : F, x ≠ u → 2 * f u x = 1 + quadraticChar F (u - x) := by
      intro u x hxu
      have hne : u - x ≠ 0 := sub_ne_zero.mpr hxu.symm
      dsimp only [f]
      rcases quadraticChar_dichotomy hne with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have h4sum : 4 * ∑ x ∈ S, f a x * f b x =
        ∑ x ∈ S, (1 + quadraticChar F (a - x) + quadraticChar F (b - x) +
          quadraticChar F (a - x) * quadraticChar F (b - x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have ha2 := h2f a x hxa
      have hb2 := h2f b x hxb
      linear_combination (2 * f b x) * ha2 + (1 + quadraticChar F (a - x)) * hb2
    rw [hdrop]
    have hcardS : ∑ _x ∈ S, (1 : ℤ) = 4 * (k : ℤ) - 3 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, S]
      rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, hcard]
      omega
    have hsum_a : ∑ x ∈ S, quadraticChar F (a - x) = -quadraticChar F (a - b) := by
      have hsplit1 := Finset.add_sum_erase Finset.univ (fun x => quadraticChar F (a - x)) (Finset.mem_univ a)
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase a) (fun x => quadraticChar F (a - x)) hb_mem
      rw [hχ_shift a, sub_self, hχ_zero, zero_add] at hsplit1
      linarith only [hsplit1, hsplit2]
    have hsum_b : ∑ x ∈ S, quadraticChar F (b - x) = quadraticChar F (a - b) := by
      have hsplit1 := Finset.add_sum_erase Finset.univ (fun x => quadraticChar F (b - x)) (Finset.mem_univ a)
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase a) (fun x => quadraticChar F (b - x)) hb_mem
      have hneg : quadraticChar F (b - a) = -quadraticChar F (a - b) := by
        rw [show b - a = -(a - b) by ring, hχ_neg]
      rw [hχ_shift b] at hsplit1
      rw [sub_self, hχ_zero, zero_add] at hsplit2
      linarith only [hsplit1, hsplit2, hneg]
    have hsum_ab : ∑ x ∈ S, quadraticChar F (a - x) * quadraticChar F (b - x) = -1 := by
      have hfull := hχ_corr a b hab
      rw [← Finset.add_sum_erase Finset.univ (fun x => quadraticChar F (a - x) * quadraticChar F (b - x)) (Finset.mem_univ a),
          sub_self, hχ_zero, zero_mul, zero_add,
          ← Finset.add_sum_erase (Finset.univ.erase a) (fun x => quadraticChar F (a - x) * quadraticChar F (b - x)) hb_mem,
          sub_self, hχ_zero, mul_zero, zero_add] at hfull
      exact hfull
    have htotal : 4 * ∑ x ∈ S, f a x * f b x = 4 * (k : ℤ) - 4 := by
      rw [h4sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hcardS, hsum_a, hsum_b, hsum_ab]
      ring
    omega
  exact ⟨A, hbit, hedge, hbound⟩
