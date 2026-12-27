import OMAStatements.S_mo_215746
import Mathlib

/-!
# Proof of MO 215746: Elementary examples on sheaf extension

Proves that for every nonempty irreducible projective variety `V = V(I) ⊆ ℙⁿ_ℂ`,
the conormal structure sheaf `𝒪_{C_V}` exists in `QCoh(T*ℙⁿ_ℂ)` and satisfies
`Ext¹_{T*ℙⁿ}(𝒪_{C_V}, 𝒪_{C_V}) = 0` if and only if `V = ℙⁿ` (`I = ⊥`).
-/

namespace OMA215746Proof

open OMA.S_mo_215746 MvPolynomial

private noncomputable def powMem (n : ℕ) (r s : Fin (n + 1)) (k : ℕ) :
    Submonoid.powers (xCoord n r s) :=
  ⟨xCoord n r s ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers (xCoord n r s)) k⟩

private lemma xCoord_self (n : ℕ) (r : Fin (n + 1)) : xCoord n r r = 1 :=
  dif_pos rfl

private lemma xCoord_ne (n : ℕ) (r i : Fin (n + 1)) (h : i ≠ r) :
    xCoord n r i = X (Sum.inl ⟨i, h⟩) :=
  dif_neg h

private lemma xiCoord_self (n : ℕ) (r : Fin (n + 1)) :
    xiCoord n r r = -∑ j : {j : Fin (n + 1) // j ≠ r},
      X (Sum.inl j) * X (Sum.inr j) :=
  dif_pos rfl

private lemma xiCoord_ne (n : ℕ) (r i : Fin (n + 1)) (h : i ≠ r) :
    xiCoord n r i = X (Sum.inr ⟨i, h⟩) :=
  dif_neg h

private lemma sum_xCoord_mul_xiCoord (n : ℕ) (r : Fin (n + 1)) :
    ∑ i : Fin (n + 1), xCoord n r i * xiCoord n r i = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  rw [xCoord_self, one_mul, xiCoord_self]
  have hsum :
      ∑ i ∈ Finset.univ.erase r, xCoord n r i * xiCoord n r i =
        ∑ j : {j : Fin (n + 1) // j ≠ r}, X (Sum.inl j) * X (Sum.inr j) := by
    refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
      (fun i hi => ?_)
    have hne : i ≠ r := (Finset.mem_erase.mp hi).1
    rw [xCoord_ne n r i hne, xiCoord_ne n r i hne]
  rw [hsum, neg_add_cancel]

private lemma chartToOverlap_C (n : ℕ) (r s : Fin (n + 1)) (c : ℂ) :
    chartToOverlap n r s (C c) = algebraMap (ChartRing n r) (OverlapRing n r s) (C c) := by
  simp [chartToOverlap]

private lemma chartToOverlap_X_inl (n : ℕ) (r s : Fin (n + 1))
    (i : {i : Fin (n + 1) // i ≠ s}) :
    chartToOverlap n r s (X (Sum.inl i)) =
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r i.1) *
        IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) := by
  unfold chartToOverlap
  rw [MvPolynomial.eval₂Hom_X']
  rfl

private lemma chartToOverlap_X_inr (n : ℕ) (r s : Fin (n + 1))
    (i : {i : Fin (n + 1) // i ≠ s}) :
    chartToOverlap n r s (X (Sum.inr i)) =
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s * xiCoord n r i.1) := by
  unfold chartToOverlap
  rw [MvPolynomial.eval₂Hom_X']
  rfl

private lemma chartToOverlap_xCoord (n : ℕ) (r s i : Fin (n + 1)) :
    chartToOverlap n r s (xCoord n s i) =
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r i) *
        IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) := by
  by_cases h : i = s
  · subst h
    rw [xCoord_self, map_one]
    exact (IsLocalization.Away.mul_invSelf (S := OverlapRing n r i) (xCoord n r i)).symm
  · rw [xCoord_ne n s i h, chartToOverlap_X_inl]

private lemma chartToOverlap_xiCoord (n : ℕ) (r s i : Fin (n + 1)) :
    chartToOverlap n r s (xiCoord n s i) =
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s * xiCoord n r i) := by
  by_cases h : i = s
  · subst h
    rw [xiCoord_self, map_neg, map_sum]
    have hterm :
        ∀ j : {j : Fin (n + 1) // j ≠ i},
          chartToOverlap n r i (X (Sum.inl j) * X (Sum.inr j)) =
            algebraMap (ChartRing n r) (OverlapRing n r i) (xCoord n r j.1 * xiCoord n r j.1) := by
      intro j
      rw [map_mul, chartToOverlap_X_inl, chartToOverlap_X_inr, map_mul, map_mul]
      have hinv := IsLocalization.Away.mul_invSelf (S := OverlapRing n r i) (xCoord n r i)
      calc
        algebraMap (ChartRing n r) (OverlapRing n r i) (xCoord n r j.1) *
            IsLocalization.Away.invSelf (S := OverlapRing n r i) (xCoord n r i) *
            (algebraMap (ChartRing n r) (OverlapRing n r i) (xCoord n r i) *
              algebraMap (ChartRing n r) (OverlapRing n r i) (xiCoord n r j.1))
            = algebraMap (ChartRing n r) (OverlapRing n r i) (xCoord n r j.1) *
              (algebraMap (ChartRing n r) (OverlapRing n r i) (xCoord n r i) *
                IsLocalization.Away.invSelf (S := OverlapRing n r i) (xCoord n r i)) *
              algebraMap (ChartRing n r) (OverlapRing n r i) (xiCoord n r j.1) := by ring
        _ = algebraMap (ChartRing n r) (OverlapRing n r i) (xCoord n r j.1) *
              algebraMap (ChartRing n r) (OverlapRing n r i) (xiCoord n r j.1) := by
              rw [hinv, mul_one]
    simp_rw [hterm, ← map_sum, ← map_neg]
    congr 1
    have heuler := sum_xCoord_mul_xiCoord n r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at heuler
    have hsum :
        ∑ j : {j : Fin (n + 1) // j ≠ i}, xCoord n r j.1 * xiCoord n r j.1 =
          ∑ k ∈ Finset.univ.erase i, xCoord n r k * xiCoord n r k := by
      refine (Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => congrArg Subtype.val heq)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum]
    linear_combination -heuler
  · rw [xiCoord_ne n s i h, chartToOverlap_X_inr]

private lemma overlapHom_algebraMap (n : ℕ) (r s : Fin (n + 1)) (p : ChartRing n s) :
    overlapHom n r s (algebraMap (ChartRing n s) (OverlapRing n s r) p) =
      chartToOverlap n r s p := by
  unfold overlapHom
  exact IsLocalization.lift_eq _ p

private lemma overlapHom_invSelf (n : ℕ) (r s : Fin (n + 1)) :
    overlapHom n r s (IsLocalization.Away.invSelf (S := OverlapRing n s r) (xCoord n s r)) =
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s) := by
  have h1 :
      overlapHom n r s (algebraMap (ChartRing n s) (OverlapRing n s r) (xCoord n s r)) *
        overlapHom n r s (IsLocalization.Away.invSelf (S := OverlapRing n s r) (xCoord n s r)) =
        1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [overlapHom_algebraMap, chartToOverlap_xCoord, xCoord_self, map_one, one_mul] at h1
  have h2 := IsLocalization.Away.mul_invSelf (S := OverlapRing n r s) (xCoord n r s)
  calc
    overlapHom n r s (IsLocalization.Away.invSelf (S := OverlapRing n s r) (xCoord n s r))
        = (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s) *
            IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) *
          overlapHom n r s
            (IsLocalization.Away.invSelf (S := OverlapRing n s r) (xCoord n s r)) := by
          rw [h2, one_mul]
    _ = algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s) *
          (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) *
            overlapHom n r s
              (IsLocalization.Away.invSelf (S := OverlapRing n s r) (xCoord n s r))) := by
          ring
    _ = algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s) := by
          rw [h1, mul_one]

private lemma overlapHom_self (n : ℕ) (r : Fin (n + 1)) :
    overlapHom n r r = RingHom.id (OverlapRing n r r) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (xCoord n r r)) ?_
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
  · simp [overlapHom_algebraMap, chartToOverlap_C]
  · simp only [RingHom.comp_apply, RingHom.id_apply, overlapHom_algebraMap]
    cases v with
    | inl i =>
      rw [chartToOverlap_X_inl, xCoord_ne n r i.1 i.2]
      have hx1 : algebraMap (ChartRing n r) (OverlapRing n r r) (xCoord n r r) = 1 := by
        rw [← map_one (algebraMap (ChartRing n r) (OverlapRing n r r))]
        exact congrArg (algebraMap (ChartRing n r) (OverlapRing n r r)) (xCoord_self n r)
      have hinv :
          IsLocalization.Away.invSelf (S := OverlapRing n r r) (xCoord n r r) = 1 := by
        have h := IsLocalization.Away.mul_invSelf (S := OverlapRing n r r) (xCoord n r r)
        rw [hx1, one_mul] at h
        exact h
      rw [hinv, mul_one]
    | inr i =>
      rw [chartToOverlap_X_inr]
      exact congrArg (algebraMap (ChartRing n r) (OverlapRing n r r))
        (by rw [xCoord_self, one_mul, xiCoord_ne n r i.1 i.2])

private lemma overlapHom_comp_inv (n : ℕ) (r s : Fin (n + 1)) :
    (overlapHom n r s).comp (overlapHom n s r) = RingHom.id (OverlapRing n r s) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (xCoord n r s)) ?_
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
  · simp [overlapHom_algebraMap, chartToOverlap_C]
  · simp only [RingHom.comp_apply, RingHom.id_apply, overlapHom_algebraMap]
    cases v with
    | inl i =>
      rw [chartToOverlap_X_inl, map_mul, overlapHom_algebraMap, chartToOverlap_xCoord,
        overlapHom_invSelf, xCoord_ne n r i.1 i.2]
      have hinv := IsLocalization.Away.mul_invSelf (S := OverlapRing n r s) (xCoord n r s)
      calc
        algebraMap (ChartRing n r) (OverlapRing n r s) (X (Sum.inl i)) *
            IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) *
            algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s)
            = algebraMap (ChartRing n r) (OverlapRing n r s) (X (Sum.inl i)) *
              (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s) *
                IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) := by ring
        _ = algebraMap (ChartRing n r) (OverlapRing n r s) (X (Sum.inl i)) := by
              rw [hinv, mul_one]
    | inr i =>
      rw [chartToOverlap_X_inr, overlapHom_algebraMap, map_mul, chartToOverlap_xCoord,
        chartToOverlap_xiCoord, xCoord_self, map_one, one_mul, map_mul, xiCoord_ne n r i.1 i.2]
      have hinv := IsLocalization.Away.mul_invSelf (S := OverlapRing n r s) (xCoord n r s)
      calc
        IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) *
            (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s) *
              algebraMap (ChartRing n r) (OverlapRing n r s) (X (Sum.inr i)))
            = (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s) *
                IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) *
              algebraMap (ChartRing n r) (OverlapRing n r s) (X (Sum.inr i)) := by ring
        _ = algebraMap (ChartRing n r) (OverlapRing n r s) (X (Sum.inr i)) := by
              rw [hinv, one_mul]

private abbrev TripleRing (n : ℕ) (r s t : Fin (n + 1)) :=
  Localization.Away (xCoord n r s * xCoord n r t)

private lemma isUnit_toTriple_left (n : ℕ) (r s t : Fin (n + 1)) :
    IsUnit (algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s)) := by
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) *
    IsLocalization.Away.invSelf (S := TripleRing n r s t) (xCoord n r s * xCoord n r t), ?_⟩
  rw [← mul_assoc, ← map_mul]
  exact IsLocalization.Away.mul_invSelf (S := TripleRing n r s t) (xCoord n r s * xCoord n r t)

private lemma isUnit_toTriple_right (n : ℕ) (r s t : Fin (n + 1)) :
    IsUnit (algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t)) := by
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s) *
    IsLocalization.Away.invSelf (S := TripleRing n r s t) (xCoord n r s * xCoord n r t), ?_⟩
  rw [← mul_assoc, ← map_mul, mul_comm (xCoord n r t)]
  exact IsLocalization.Away.mul_invSelf (S := TripleRing n r s t) (xCoord n r s * xCoord n r t)

private noncomputable def toTripleL (n : ℕ) (r s t : Fin (n + 1)) :
    OverlapRing n r s →+* TripleRing n r s t :=
  IsLocalization.lift (M := Submonoid.powers (xCoord n r s))
    (g := algebraMap (ChartRing n r) (TripleRing n r s t)) (fun y => by
      rcases y.2 with ⟨k, hk⟩
      rw [← hk, map_pow]
      exact (isUnit_toTriple_left n r s t).pow k)

private noncomputable def toTripleR (n : ℕ) (r s t : Fin (n + 1)) :
    OverlapRing n r t →+* TripleRing n r s t :=
  IsLocalization.lift (M := Submonoid.powers (xCoord n r t))
    (g := algebraMap (ChartRing n r) (TripleRing n r s t)) (fun y => by
      rcases y.2 with ⟨k, hk⟩
      rw [← hk, map_pow]
      exact (isUnit_toTriple_right n r s t).pow k)

private lemma toTripleL_invSelf (n : ℕ) (r s t : Fin (n + 1)) :
    toTripleL n r s t (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) *
      algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s) = 1 := by
  have h1 : toTripleL n r s t (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s)) =
      algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s) :=
    IsLocalization.lift_eq _ _
  calc
    toTripleL n r s t (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) *
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s)
        = toTripleL n r s t (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) *
            toTripleL n r s t (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s)) := by
          rw [h1]
    _ = toTripleL n r s t (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) *
            algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s)) := (map_mul _ _ _).symm
    _ = toTripleL n r s t (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s) *
            IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) :=
          congrArg (toTripleL n r s t) (mul_comm _ _)
    _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]

private lemma toTripleR_invSelf (n : ℕ) (r s t : Fin (n + 1)) :
    toTripleR n r s t (IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t)) *
      algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) = 1 := by
  have h1 : toTripleR n r s t (algebraMap (ChartRing n r) (OverlapRing n r t) (xCoord n r t)) =
      algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) :=
    IsLocalization.lift_eq _ _
  calc
    toTripleR n r s t (IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t)) *
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t)
        = toTripleR n r s t (IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t)) *
            toTripleR n r s t (algebraMap (ChartRing n r) (OverlapRing n r t) (xCoord n r t)) := by
          rw [h1]
    _ = toTripleR n r s t (IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t) *
            algebraMap (ChartRing n r) (OverlapRing n r t) (xCoord n r t)) := (map_mul _ _ _).symm
    _ = toTripleR n r s t (algebraMap (ChartRing n r) (OverlapRing n r t) (xCoord n r t) *
            IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t)) :=
          congrArg (toTripleR n r s t) (mul_comm _ _)
    _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]

private noncomputable def overlapToTripleMid (n : ℕ) (r s t : Fin (n + 1)) :
    OverlapRing n s t →+* TripleRing n r s t :=
  IsLocalization.lift (M := Submonoid.powers (xCoord n s t))
    (g := (toTripleL n r s t).comp (chartToOverlap n r s)) (fun y => by
      rcases y.2 with ⟨k, hk⟩
      rw [← hk, map_pow]
      have h1 :
          (toTripleL n r s t).comp (chartToOverlap n r s) (xCoord n s t) =
            algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) *
              toTripleL n r s t
                (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) := by
        simp only [RingHom.comp_apply, chartToOverlap_xCoord, map_mul]
        have hL : toTripleL n r s t
            (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r t)) =
            algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) :=
          IsLocalization.lift_eq _ _
        rw [hL]
      rw [h1]
      have hu1 := isUnit_toTriple_right n r s t
      have hu2 : IsUnit (toTripleL n r s t
          (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s))) :=
        isUnit_iff_exists_inv.mpr ⟨_, toTripleL_invSelf n r s t⟩
      exact (hu1.mul hu2).pow k)

private lemma overlapHom_triple_comm (n : ℕ) (r s t : Fin (n + 1)) (p : ChartRing n t) :
    overlapToTripleMid n r s t (chartToOverlap n s t p) =
      toTripleR n r s t (chartToOverlap n r t p) := by
  have h :
      (overlapToTripleMid n r s t).comp (chartToOverlap n s t) =
        (toTripleR n r s t).comp (chartToOverlap n r t) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, chartToOverlap_C]
      change overlapToTripleMid n r s t (algebraMap _ _ (C c)) =
        toTripleR n r s t (algebraMap _ _ (C c))
      rw [show overlapToTripleMid n r s t (algebraMap _ _ (C c)) =
            toTripleL n r s t (chartToOverlap n r s (C c)) from IsLocalization.lift_eq _ _]
      rw [chartToOverlap_C]
      exact (IsLocalization.lift_eq _ _).trans (IsLocalization.lift_eq _ _).symm
    · simp only [RingHom.comp_apply]
      have hmid_alg : ∀ q : ChartRing n s,
          overlapToTripleMid n r s t (algebraMap _ _ q) =
            toTripleL n r s t (chartToOverlap n r s q) :=
        fun q => IsLocalization.lift_eq _ q
      have hmid_inv :
          overlapToTripleMid n r s t
            (IsLocalization.Away.invSelf (S := OverlapRing n s t) (xCoord n s t)) =
            algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s) *
              toTripleR n r s t
                (IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t)) := by
        have hmul :
            overlapToTripleMid n r s t (algebraMap _ _ (xCoord n s t)) *
              overlapToTripleMid n r s t
                (IsLocalization.Away.invSelf (S := OverlapRing n s t) (xCoord n s t)) = 1 := by
          rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
        rw [hmid_alg, chartToOverlap_xCoord, map_mul] at hmul
        have hl : toTripleL n r s t (algebraMap _ _ (xCoord n r t)) =
            algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) :=
          IsLocalization.lift_eq _ _
        rw [hl] at hmul
        have hL := toTripleL_invSelf n r s t
        have hR := toTripleR_invSelf n r s t
        calc
          overlapToTripleMid n r s t
              (IsLocalization.Away.invSelf (S := OverlapRing n s t) (xCoord n s t))
              = (toTripleR n r s t
                  (IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t)) *
                  algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t)) *
                (toTripleL n r s t
                  (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) *
                  algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s)) *
                overlapToTripleMid n r s t
                  (IsLocalization.Away.invSelf (S := OverlapRing n s t) (xCoord n s t)) := by
                rw [hR, hL, one_mul, one_mul]
          _ = algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s) *
                toTripleR n r s t
                  (IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t)) *
                (algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) *
                  toTripleL n r s t
                    (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) *
                  overlapToTripleMid n r s t
                    (IsLocalization.Away.invSelf (S := OverlapRing n s t) (xCoord n s t))) := by
                ring
          _ = algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s) *
                toTripleR n r s t
                  (IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t)) := by
                rw [hmul, mul_one]
      cases v with
      | inl i =>
        rw [chartToOverlap_X_inl, chartToOverlap_X_inl, map_mul, map_mul, hmid_alg, hmid_inv,
          chartToOverlap_xCoord, map_mul]
        have hL1 : toTripleL n r s t (algebraMap _ _ (xCoord n r i.1)) =
            algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r i.1) :=
          IsLocalization.lift_eq _ _
        have hR1 : toTripleR n r s t (algebraMap _ _ (xCoord n r i.1)) =
            algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r i.1) :=
          IsLocalization.lift_eq _ _
        rw [hL1, hR1]
        have hL := toTripleL_invSelf n r s t
        calc
          algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r i.1) *
              toTripleL n r s t
                (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) *
              (algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s) *
                toTripleR n r s t
                  (IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t)))
              = algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r i.1) *
                (toTripleL n r s t
                  (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) *
                  algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s)) *
                toTripleR n r s t
                  (IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t)) := by
                ring
          _ = algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r i.1) *
                toTripleR n r s t
                  (IsLocalization.Away.invSelf (S := OverlapRing n r t) (xCoord n r t)) := by
                rw [hL, mul_one]
      | inr i =>
        rw [chartToOverlap_X_inr, chartToOverlap_X_inr, hmid_alg, map_mul,
          chartToOverlap_xCoord, chartToOverlap_xiCoord, map_mul, map_mul, map_mul, map_mul]
        have hL1 : toTripleL n r s t (algebraMap _ _ (xCoord n r t)) =
            algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) :=
          IsLocalization.lift_eq _ _
        have hL2 : toTripleL n r s t (algebraMap _ _ (xCoord n r s)) =
            algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s) :=
          IsLocalization.lift_eq _ _
        have hL3 : toTripleL n r s t (algebraMap _ _ (xiCoord n r i.1)) =
            algebraMap (ChartRing n r) (TripleRing n r s t) (xiCoord n r i.1) :=
          IsLocalization.lift_eq _ _
        have hR1 : toTripleR n r s t (algebraMap _ _ (xCoord n r t * xiCoord n r i.1)) =
            algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t * xiCoord n r i.1) :=
          IsLocalization.lift_eq _ _
        rw [hL1, hL2, hL3, hR1, map_mul]
        have hL := toTripleL_invSelf n r s t
        calc
          algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) *
              toTripleL n r s t
                (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) *
              (algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s) *
                algebraMap (ChartRing n r) (TripleRing n r s t) (xiCoord n r i.1))
              = algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) *
                (toTripleL n r s t
                  (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) *
                  algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s)) *
                algebraMap (ChartRing n r) (TripleRing n r s t) (xiCoord n r i.1) := by ring
          _ = algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) *
                algebraMap (ChartRing n r) (TripleRing n r s t) (xiCoord n r i.1) := by
                rw [hL, mul_one]
  exact RingHom.congr_fun h p

private lemma overlapHom_cocycle_poly (n : ℕ) (r s t : Fin (n + 1))
    (p : ChartRing n t) (m' : ChartRing n s) (m₁ m₂ : ChartRing n r) (a b c : ℕ)
    (h1 : chartToOverlap n s t p = IsLocalization.mk' (OverlapRing n s t) m' (powMem n s t a))
    (h2 : chartToOverlap n r s m' = IsLocalization.mk' (OverlapRing n r s) m₁ (powMem n r s b))
    (h3 : chartToOverlap n r t p = IsLocalization.mk' (OverlapRing n r t) m₂ (powMem n r t c)) :
    ∃ N : ℕ,
      (xCoord n r s * xCoord n r t) ^ N * (xCoord n r t ^ c * xCoord n r s ^ a * m₁) =
        (xCoord n r s * xCoord n r t) ^ N * (xCoord n r s ^ b * xCoord n r t ^ a * m₂) := by
  have heq := overlapHom_triple_comm n r s t p
  rw [h1, h3] at heq
  have h1' :
      overlapToTripleMid n r s t (IsLocalization.mk' (OverlapRing n s t) m' (powMem n s t a)) *
        overlapToTripleMid n r s t (algebraMap _ _ (xCoord n s t ^ a)) =
        toTripleL n r s t (chartToOverlap n r s m') := by
    rw [← map_mul]
    have hsp := IsLocalization.mk'_spec (S := OverlapRing n s t) m' (powMem n s t a)
    change overlapToTripleMid n r s t
      (IsLocalization.mk' (OverlapRing n s t) m' (powMem n s t a) *
        algebraMap _ _ (powMem n s t a).1) = _
    rw [hsp]
    exact IsLocalization.lift_eq _ m'
  have h2' :
      toTripleL n r s t (chartToOverlap n r s m') *
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s ^ b) =
        algebraMap (ChartRing n r) (TripleRing n r s t) m₁ := by
    rw [h2]
    have hL : toTripleL n r s t (algebraMap _ _ (xCoord n r s ^ b)) =
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s ^ b) :=
      IsLocalization.lift_eq _ _
    calc
      toTripleL n r s t (IsLocalization.mk' (OverlapRing n r s) m₁ (powMem n r s b)) *
          algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s ^ b)
          = toTripleL n r s t (IsLocalization.mk' (OverlapRing n r s) m₁ (powMem n r s b)) *
              toTripleL n r s t (algebraMap _ _ (powMem n r s b).1) := by rw [← hL]; rfl
      _ = toTripleL n r s t (IsLocalization.mk' (OverlapRing n r s) m₁ (powMem n r s b) *
            algebraMap _ _ (powMem n r s b).1) := (map_mul _ _ _).symm
      _ = toTripleL n r s t (algebraMap _ _ m₁) := by rw [IsLocalization.mk'_spec]
      _ = algebraMap (ChartRing n r) (TripleRing n r s t) m₁ := IsLocalization.lift_eq _ m₁
  have h3' :
      toTripleR n r s t (IsLocalization.mk' (OverlapRing n r t) m₂ (powMem n r t c)) *
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t ^ c) =
        algebraMap (ChartRing n r) (TripleRing n r s t) m₂ := by
    have hR : toTripleR n r s t (algebraMap _ _ (xCoord n r t ^ c)) =
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t ^ c) :=
      IsLocalization.lift_eq _ _
    calc
      toTripleR n r s t (IsLocalization.mk' (OverlapRing n r t) m₂ (powMem n r t c)) *
          algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t ^ c)
          = toTripleR n r s t (IsLocalization.mk' (OverlapRing n r t) m₂ (powMem n r t c)) *
              toTripleR n r s t (algebraMap _ _ (powMem n r t c).1) := by rw [← hR]; rfl
      _ = toTripleR n r s t (IsLocalization.mk' (OverlapRing n r t) m₂ (powMem n r t c) *
            algebraMap _ _ (powMem n r t c).1) := (map_mul _ _ _).symm
      _ = toTripleR n r s t (algebraMap _ _ m₂) := by rw [IsLocalization.mk'_spec]
      _ = algebraMap (ChartRing n r) (TripleRing n r s t) m₂ := IsLocalization.lift_eq _ m₂
  have hxst :
      overlapToTripleMid n r s t (algebraMap _ _ (xCoord n s t ^ a)) *
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s ^ a) =
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t ^ a) := by
    have hM : overlapToTripleMid n r s t (algebraMap _ _ (xCoord n s t ^ a)) =
        toTripleL n r s t (chartToOverlap n r s (xCoord n s t ^ a)) :=
      IsLocalization.lift_eq _ _
    rw [hM, map_pow, chartToOverlap_xCoord, map_pow, map_mul, mul_pow]
    have hL1 : toTripleL n r s t (algebraMap _ _ (xCoord n r t)) =
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) :=
      IsLocalization.lift_eq _ _
    rw [hL1, map_pow, map_pow, mul_assoc, ← mul_pow, toTripleL_invSelf, one_pow, mul_one]
  have htriple :
      algebraMap (ChartRing n r) (TripleRing n r s t)
        (xCoord n r t ^ c * xCoord n r s ^ a * m₁) =
      algebraMap (ChartRing n r) (TripleRing n r s t)
        (xCoord n r s ^ b * xCoord n r t ^ a * m₂) := by
    simp only [map_mul]
    rw [← h2', ← h1', ← h3', ← hxst, heq]
    ring
  rcases (IsLocalization.eq_iff_exists (Submonoid.powers (xCoord n r s * xCoord n r t))
    (TripleRing n r s t)).mp htriple with ⟨⟨u, N, hN⟩, hu⟩
  dsimp only at hu
  rw [← hN] at hu
  exact ⟨N, hu⟩

-- =========================================================================
-- MODULE 2: Euler identity, evalChart, conormalSheaf
-- =========================================================================

private lemma homog_sum_X_mul_pderiv {n d : ℕ} {F : HomogPoly n}
    (hF : F.IsHomogeneous d) :
    ∑ i : Fin (n + 1), X i * pderiv i F = (d : ℂ) • F := by
  ext m
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  have hterm : ∀ i : Fin (n + 1),
      coeff m (X i * pderiv i F) = (m i : ℂ) * coeff m F := by
    intro i
    rw [MvPolynomial.coeff_X_mul']
    split_ifs with h
    · have hpos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
      rw [MvPolynomial.coeff_pderiv]
      have hm : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; simp only [ite_true]; omega
        · simp [hj]
      have hmi : ((m - Finsupp.single i 1 : Fin (n + 1) →₀ ℕ) i) + 1 = m i := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have hmi' : (((m - Finsupp.single i 1 : Fin (n + 1) →₀ ℕ) i : ℂ) + 1) = (m i : ℂ) := by
        exact_mod_cast hmi
      rw [hm, hmi', mul_comm]
    · have hm0 : m i = 0 := Finsupp.notMem_support_iff.mp h
      simp [hm0]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases h0 : coeff m F = 0
  · simp [h0]
  · have hdeg : ∑ i : Fin (n + 1), m i = d := by
      have hm := hF h0
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hm
    have hcast : (∑ i : Fin (n + 1), (m i : ℂ)) = (d : ℂ) := by
      exact_mod_cast hdeg
    rw [hcast]

private lemma sum_z_mul_w_eq_zero {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) {z w : Fin (n + 1) → ℂ}
    (hz : z ∈ coneZeroLocus I) (hw : w ∈ conormalFiber I z) :
    ∑ i : Fin (n + 1), z i * w i = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro v ⟨F, hF, rfl⟩
    rw [← MvPolynomial.sum_homogeneousComponent F]
    have hlin : ∀ d ∈ Finset.range (F.totalDegree + 1),
        ∑ i : Fin (n + 1), z i * eval z (pderiv i (homogeneousComponent d F)) = 0 := by
      intro d _
      have hd_mem : homogeneousComponent d F ∈ I := hH F hF d
      have heul := congrArg (eval z) (homog_sum_X_mul_pderiv
        (MvPolynomial.homogeneousComponent_isHomogeneous d F))
      simp only [map_sum, map_mul, eval_X] at heul
      rw [heul, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, hz.2 _ hd_mem, mul_zero]
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero hlin
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  · intro c x _ hx
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i, z i * (c * x i) = c * ∑ i, z i * x i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hx, mul_zero]

private lemma evalChart_xCoord (n : ℕ) (r i : Fin (n + 1)) (z w : Fin (n + 1) → ℂ)
    (hz : z r ≠ 0) :
    evalChart n r z w (xCoord n r i) = z i / z r := by
  by_cases h : i = r
  · subst h; rw [xCoord_self, map_one, div_self hz]
  · rw [xCoord_ne n r i h]; unfold evalChart; rw [MvPolynomial.eval₂Hom_X']

private lemma evalChart_xiCoord (n : ℕ) (r i : Fin (n + 1)) (z w : Fin (n + 1) → ℂ)
    (hz : z r ≠ 0) (heul : ∑ j : Fin (n + 1), z j * w j = 0) :
    evalChart n r z w (xiCoord n r i) = z r * w i := by
  by_cases h : i = r
  · subst h
    rw [xiCoord_self, map_neg, map_sum]
    have hterm : ∀ j : {j : Fin (n + 1) // j ≠ i},
        evalChart n i z w (X (Sum.inl j) * X (Sum.inr j)) = z j.1 * w j.1 := by
      intro j
      rw [map_mul]
      unfold evalChart
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      field_simp [hz]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at heul
    have hsum :
        ∑ j : {j : Fin (n + 1) // j ≠ i}, z j.1 * w j.1 =
          ∑ k ∈ Finset.univ.erase i, z k * w k :=
      (Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => congrArg Subtype.val heq)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum]
    linear_combination -heul
  · rw [xiCoord_ne n r i h]; unfold evalChart; rw [MvPolynomial.eval₂Hom_X']

private noncomputable def evalOverlap (n : ℕ) (r s : Fin (n + 1)) (z w : Fin (n + 1) → ℂ)
    (hz : z r ≠ 0) (hs : z s ≠ 0) : OverlapRing n r s →+* ℂ :=
  IsLocalization.lift (M := Submonoid.powers (xCoord n r s)) (g := evalChart n r z w) (fun y => by
    rcases y.2 with ⟨k, hk⟩
    rw [← hk, map_pow, evalChart_xCoord n r s z w hz]
    exact (IsUnit.mk0 (z s / z r) (div_ne_zero hs hz)).pow k)

private lemma evalOverlap_chartToOverlap (n : ℕ) (r s : Fin (n + 1)) (z w : Fin (n + 1) → ℂ)
    (hz : z r ≠ 0) (hs : z s ≠ 0) (heul : ∑ j, z j * w j = 0) (p : ChartRing n s) :
    evalOverlap n r s z w hz hs (chartToOverlap n r s p) = evalChart n s z w p := by
  have h : (evalOverlap n r s z w hz hs).comp (chartToOverlap n r s) = evalChart n s z w := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, chartToOverlap_C]
      change evalOverlap n r s z w hz hs (algebraMap _ _ (C c)) = evalChart n s z w (C c)
      rw [show evalOverlap n r s z w hz hs (algebraMap _ _ (C c)) = evalChart n r z w (C c)
        from IsLocalization.lift_eq _ _]
      simp [evalChart]
    · simp only [RingHom.comp_apply]
      have hinv :
          evalOverlap n r s z w hz hs
            (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) =
            z r / z s := by
        have hm : evalOverlap n r s z w hz hs (algebraMap _ _ (xCoord n r s)) *
            evalOverlap n r s z w hz hs
              (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) = 1 := by
          rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
        have ha : evalOverlap n r s z w hz hs (algebraMap _ _ (xCoord n r s)) = z s / z r := by
          rw [show evalOverlap n r s z w hz hs (algebraMap _ _ (xCoord n r s)) =
                evalChart n r z w (xCoord n r s) from IsLocalization.lift_eq _ _,
              evalChart_xCoord n r s z w hz]
        rw [ha] at hm
        have hne : z s / z r ≠ 0 := div_ne_zero hs hz
        apply mul_left_cancel₀ hne
        rw [hm]
        field_simp [hz, hs]
      cases v with
      | inl i =>
        rw [chartToOverlap_X_inl, map_mul, hinv]
        rw [show evalOverlap n r s z w hz hs (algebraMap _ _ (xCoord n r i.1)) =
              evalChart n r z w (xCoord n r i.1) from IsLocalization.lift_eq _ _]
        rw [evalChart_xCoord n r i.1 z w hz]
        unfold evalChart
        rw [MvPolynomial.eval₂Hom_X']
        field_simp [hz, hs]
      | inr i =>
        rw [chartToOverlap_X_inr]
        rw [show evalOverlap n r s z w hz hs (algebraMap _ _ (xCoord n r s * xiCoord n r i.1)) =
              evalChart n r z w (xCoord n r s * xiCoord n r i.1) from IsLocalization.lift_eq _ _]
        rw [map_mul, evalChart_xCoord n r s z w hz, evalChart_xiCoord n r i.1 z w hz heul]
        unfold evalChart
        rw [MvPolynomial.eval₂Hom_X']
        field_simp [hz]
  exact RingHom.congr_fun h p

private lemma mem_conormalIdeal_iff {n : ℕ} {I : Ideal (HomogPoly n)} {r : Fin (n + 1)}
    {q : ChartRing n r} :
    q ∈ conormalIdeal I r ↔
      ∀ p ∈ conormalSet I, p.1 r ≠ 0 → evalChart n r p.1 p.2 q = 0 := by
  simp [conormalIdeal, RingHom.mem_ker]

private lemma chartToOverlap_mem_conormalIdeal {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (r s : Fin (n + 1)) {p : ChartRing n s}
    (hp : p ∈ conormalIdeal I s) {m : ChartRing n r} {k : ℕ}
    (hm : chartToOverlap n r s p = IsLocalization.mk' (OverlapRing n r s) m (powMem n r s k)) :
    xCoord n r s * m ∈ conormalIdeal I r := by
  rw [mem_conormalIdeal_iff]
  intro ⟨z, w⟩ hzw hzr
  rw [map_mul, evalChart_xCoord n r s z w hzr]
  by_cases hzs : z s = 0
  · simp [hzs]
  · have heul := sum_z_mul_w_eq_zero hH hzw.1.1 hzw.2
    have hev := evalOverlap_chartToOverlap n r s z w hzr hzs heul p
    have hp0 : evalChart n s z w p = 0 := (mem_conormalIdeal_iff.mp hp) ⟨z, w⟩ hzw hzs
    rw [hm] at hev
    have hmul :
        evalOverlap n r s z w hzr hzs
          (IsLocalization.mk' (OverlapRing n r s) m (powMem n r s k) *
            algebraMap _ _ (powMem n r s k).1) =
          evalChart n r z w m := by
      rw [IsLocalization.mk'_spec]
      exact IsLocalization.lift_eq _ m
    rw [map_mul, hev, hp0, zero_mul] at hmul
    rw [← hmul, mul_zero]

private noncomputable def oneLoc {n : ℕ} (I : Ideal (HomogPoly n)) (r s : Fin (n + 1)) :
    OverlapMod n r s (ChartRing n r ⧸ conormalIdeal I r) :=
  LocalizedModule.mk (1 : ChartRing n r ⧸ conormalIdeal I r) 1

private lemma quot_smul_mk {R : Type*} [CommRing R] (J : Ideal R) (a p : R) :
    a • Ideal.Quotient.mk J p = Ideal.Quotient.mk J (a * p) := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]

private lemma mk'_smul_oneLoc {n : ℕ} {I : Ideal (HomogPoly n)} (r s : Fin (n + 1))
    (m : ChartRing n r) (u : Submonoid.powers (xCoord n r s)) :
    IsLocalization.mk' (OverlapRing n r s) m u • oneLoc I r s =
      LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I r) m) u := by
  rw [← Localization.mk_eq_mk']
  change (Localization.mk m u : OverlapRing n r s) •
      LocalizedModule.mk (S := Submonoid.powers (xCoord n r s))
        (1 : ChartRing n r ⧸ conormalIdeal I r) 1 = _
  rw [LocalizedModule.mk_smul_mk, mul_one]
  congr 1
  change m • Ideal.Quotient.mk (conormalIdeal I r) 1 = Ideal.Quotient.mk (conormalIdeal I r) m
  rw [quot_smul_mk, mul_one]

private lemma chartToOverlap_smul_eq_zero_of_mem {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (r s : Fin (n + 1)) {p : ChartRing n s}
    (hp : p ∈ conormalIdeal I s) :
    chartToOverlap n r s p • oneLoc I r s = 0 := by
  rcases IsLocalization.mk'_surjective (Submonoid.powers (xCoord n r s))
    (chartToOverlap n r s p) with ⟨⟨m, u⟩, hm⟩
  rcases u with ⟨uval, k, hk⟩
  have hu_eq : (⟨uval, ⟨k, hk⟩⟩ : Submonoid.powers (xCoord n r s)) = powMem n r s k :=
    Subtype.ext hk.symm
  rw [hu_eq] at hm
  rw [← hm, mk'_smul_oneLoc, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
  refine ⟨powMem n r s 1, ?_⟩
  simp only [smul_zero, one_smul]
  change xCoord n r s ^ 1 • Ideal.Quotient.mk (conormalIdeal I r) m = 0
  rw [pow_one, quot_smul_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact chartToOverlap_mem_conormalIdeal hH r s hp hm.symm

private lemma overlapHom_mk'_one_mul (n : ℕ) (r s : Fin (n + 1))
    (u : Submonoid.powers (xCoord n s r)) :
    overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u) *
      chartToOverlap n r s u.1 = 1 := by
  rw [← overlapHom_algebraMap, ← map_mul, IsLocalization.mk'_spec, map_one, map_one]

private noncomputable def conormalToLoc {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (r s : Fin (n + 1)) :
    (ChartRing n s ⧸ conormalIdeal I s) →
      OverlapMod n r s (ChartRing n r ⧸ conormalIdeal I r) :=
  Quotient.lift
    (fun p => chartToOverlap n r s p • oneLoc I r s)
    (fun p₁ p₂ hrel => by
      have hmem : p₁ - p₂ ∈ conormalIdeal I s := by
        have : Ideal.Quotient.mk (conormalIdeal I s) (p₁ - p₂) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact Quotient.sound hrel
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      have hz := chartToOverlap_smul_eq_zero_of_mem hH r s hmem
      rw [map_sub, sub_smul, sub_eq_zero] at hz
      exact hz)

private lemma conormalToLoc_mk {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (r s : Fin (n + 1)) (p : ChartRing n s) :
    conormalToLoc hH r s (Ideal.Quotient.mk (conormalIdeal I s) p) =
      chartToOverlap n r s p • oneLoc I r s := rfl

private lemma conormalToLoc_smul {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (r s : Fin (n + 1)) (a : ChartRing n s)
    (x : ChartRing n s ⧸ conormalIdeal I s) :
    conormalToLoc hH r s (a • x) = chartToOverlap n r s a • conormalToLoc hH r s x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  change conormalToLoc hH r s (Ideal.Quotient.mk (conormalIdeal I s) (a * p)) = _
  rw [conormalToLoc_mk, conormalToLoc_mk, map_mul, mul_smul]

private lemma conormalToLoc_add {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (r s : Fin (n + 1))
    (x y : ChartRing n s ⧸ conormalIdeal I s) :
    conormalToLoc hH r s (x + y) = conormalToLoc hH r s x + conormalToLoc hH r s y := by
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨q, rfl⟩
  change conormalToLoc hH r s (Ideal.Quotient.mk (conormalIdeal I s) (p + q)) = _
  rw [conormalToLoc_mk, conormalToLoc_mk, conormalToLoc_mk, map_add, add_smul]

private noncomputable def conormalGlueFun {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (r s : Fin (n + 1))
    (m : OverlapMod n s r (ChartRing n s ⧸ conormalIdeal I s)) :
    OverlapMod n r s (ChartRing n r ⧸ conormalIdeal I r) :=
  LocalizedModule.liftOn m
    (fun p => overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 p.2) •
      conormalToLoc hH r s p.1)
    (fun ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ hrel => by
      rcases hrel with ⟨v, hv⟩
      have h1 : conormalToLoc hH r s (v.1 • u₂.1 • x₁) = conormalToLoc hH r s (v.1 • u₁.1 • x₂) :=
        congrArg (conormalToLoc hH r s) hv
      simp only [conormalToLoc_smul] at h1
      have hv_inv := overlapHom_mk'_one_mul n r s v
      have hu1_inv := overlapHom_mk'_one_mul n r s u₁
      have hu2_inv := overlapHom_mk'_one_mul n r s u₂
      let qv := overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 v)
      let q1 := overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₁)
      let q2 := overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₂)
      let cv := chartToOverlap n r s v.1
      let c1 := chartToOverlap n r s u₁.1
      let c2 := chartToOverlap n r s u₂.1
      calc
        q1 • conormalToLoc hH r s x₁
            = (qv * cv) • ((q2 * c2) • (q1 • conormalToLoc hH r s x₁)) := by
              rw [hv_inv, hu2_inv, one_smul, one_smul]
        _ = (qv * q2 * q1) • (cv • (c2 • conormalToLoc hH r s x₁)) := by
              simp only [smul_smul]; congr 1; ring
        _ = (qv * q2 * q1) • (cv • (c1 • conormalToLoc hH r s x₂)) := by
              rw [h1]
        _ = (qv * cv) • ((q1 * c1) • (q2 • conormalToLoc hH r s x₂)) := by
              simp only [smul_smul]; congr 1; ring
        _ = q2 • conormalToLoc hH r s x₂ := by
              rw [hv_inv, hu1_inv, one_smul, one_smul])

private lemma conormalGlueFun_mk_quot {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (r s : Fin (n + 1)) (p : ChartRing n s)
    (u : Submonoid.powers (xCoord n s r)) :
    conormalGlueFun hH r s (LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I s) p) u) =
      overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) p u) • oneLoc I r s := by
  change overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u) •
      (chartToOverlap n r s p • oneLoc I r s) = _
  rw [smul_smul, ← overlapHom_algebraMap, ← map_mul]
  congr 2
  rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n s r)) (S := OverlapRing n s r) p,
    ← IsLocalization.mk'_mul, one_mul, mul_one]

private noncomputable def conormalGlueMap {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (r s : Fin (n + 1)) :
    OverlapMod n s r (ChartRing n s ⧸ conormalIdeal I s) →ₛₗ[overlapHom n r s]
      OverlapMod n r s (ChartRing n r ⧸ conormalIdeal I r) where
  toFun := conormalGlueFun hH r s
  map_add' m₁ m₂ := by
    induction m₁ using LocalizedModule.induction_on with
    | h x₁ u₁ =>
      induction m₂ using LocalizedModule.induction_on with
      | h x₂ u₂ =>
        rcases Ideal.Quotient.mk_surjective x₁ with ⟨p₁, rfl⟩
        rcases Ideal.Quotient.mk_surjective x₂ with ⟨p₂, rfl⟩
        rw [LocalizedModule.mk_add_mk]
        have hsum : u₂ • Ideal.Quotient.mk (conormalIdeal I s) p₁ +
            u₁ • Ideal.Quotient.mk (conormalIdeal I s) p₂ =
            Ideal.Quotient.mk (conormalIdeal I s) (u₂.1 * p₁ + u₁.1 * p₂) := by
          change u₂.1 • Ideal.Quotient.mk (conormalIdeal I s) p₁ +
            u₁.1 • Ideal.Quotient.mk (conormalIdeal I s) p₂ = _
          rw [quot_smul_mk, quot_smul_mk, ← map_add]
        rw [hsum, conormalGlueFun_mk_quot, conormalGlueFun_mk_quot, conormalGlueFun_mk_quot,
          ← add_smul, ← map_add]
        congr 2
        rw [show u₂.1 * p₁ + u₁.1 * p₂ = p₁ * u₂.1 + p₂ * u₁.1 by ring]
        exact IsLocalization.mk'_add (S := OverlapRing n s r) p₁ p₂ u₁ u₂
  map_smul' q m := by
    induction q using Localization.induction_on with
    | H a =>
      rcases a with ⟨a, v⟩
      induction m using LocalizedModule.induction_on with
      | h x u =>
        rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
        change conormalGlueFun hH r s (Localization.mk a v •
            LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I s) p) u) =
          overlapHom n r s (Localization.mk a v) •
            conormalGlueFun hH r s (LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I s) p) u)
        rw [LocalizedModule.mk_smul_mk, quot_smul_mk, conormalGlueFun_mk_quot,
          conormalGlueFun_mk_quot, smul_smul, ← map_mul]
        congr 2
        rw [Localization.mk_eq_mk']
        exact IsLocalization.mk'_mul (OverlapRing n s r) a p v u

private lemma conormalGlueMap_mk_quot {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (r s : Fin (n + 1)) (p : ChartRing n s)
    (u : Submonoid.powers (xCoord n s r)) :
    conormalGlueMap hH r s (LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I s) p) u) =
      overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) p u) • oneLoc I r s :=
  conormalGlueFun_mk_quot hH r s p u

private lemma chartToOverlap_diff_eq_mk' {n : ℕ} (r s t : Fin (n + 1))
    (f' q' : ChartRing n s) (f₁ g₁ : ChartRing n r) (k₁ a a' b' d₁ : ℕ)
    (hf₁_eq : chartToOverlap n r s f' =
      IsLocalization.mk' (OverlapRing n r s) f₁ (powMem n r s b'))
    (hg₁_eq : chartToOverlap n r s q' =
      IsLocalization.mk' (OverlapRing n r s) g₁ (powMem n r s d₁)) :
    chartToOverlap n r s
      (xCoord n s t ^ k₁ * (xCoord n s t ^ a * f' - xCoord n s t ^ a' * q')) =
    IsLocalization.mk' (OverlapRing n r s)
      (xCoord n r t ^ k₁ *
        (xCoord n r t ^ a * xCoord n r s ^ (a' + d₁) * f₁ -
          xCoord n r t ^ a' * xCoord n r s ^ (a + b') * g₁))
      (powMem n r s (k₁ + a + a' + b' + d₁)) := by
  rw [map_mul, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow,
    chartToOverlap_xCoord, hf₁_eq, hg₁_eq]
  have hinv := IsLocalization.Away.mul_invSelf (S := OverlapRing n r s) (xCoord n r s)
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  simp only [powMem, map_mul, map_sub, map_pow, mul_pow]
  have h_pow : ∀ e : ℕ,
      (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) ^ e *
        (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s)) ^ e = 1 := by
    intro e
    rw [← mul_pow, mul_comm, hinv, one_pow]
  have h_f1 : IsLocalization.mk' (OverlapRing n r s) f₁ (powMem n r s b') *
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s) ^ b' =
      algebraMap (ChartRing n r) (OverlapRing n r s) f₁ := by
    rw [← map_pow]
    exact IsLocalization.mk'_spec (S := OverlapRing n r s) f₁ (powMem n r s b')
  have h_g1 : IsLocalization.mk' (OverlapRing n r s) g₁ (powMem n r s d₁) *
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s) ^ d₁ =
      algebraMap (ChartRing n r) (OverlapRing n r s) g₁ := by
    rw [← map_pow]
    exact IsLocalization.mk'_spec (S := OverlapRing n r s) g₁ (powMem n r s d₁)
  calc
    (algebraMap _ _ (xCoord n r t) ^ k₁ *
        IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ k₁ *
        (algebraMap _ _ (xCoord n r t) ^ a *
          IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ a *
          IsLocalization.mk' (OverlapRing n r s) f₁ (powMem n r s b') -
          algebraMap _ _ (xCoord n r t) ^ a' *
            IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ a' *
            IsLocalization.mk' (OverlapRing n r s) g₁ (powMem n r s d₁))) *
        algebraMap _ _ (xCoord n r s) ^ (k₁ + a + a' + b' + d₁)
        = algebraMap _ _ (xCoord n r t) ^ k₁ *
          (algebraMap _ _ (xCoord n r t) ^ a *
            (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ k₁ *
              algebraMap _ _ (xCoord n r s) ^ k₁) *
            (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ a *
              algebraMap _ _ (xCoord n r s) ^ a) *
            algebraMap _ _ (xCoord n r s) ^ (a' + d₁) *
            (IsLocalization.mk' (OverlapRing n r s) f₁ (powMem n r s b') *
              algebraMap _ _ (xCoord n r s) ^ b') -
            algebraMap _ _ (xCoord n r t) ^ a' *
            (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ k₁ *
              algebraMap _ _ (xCoord n r s) ^ k₁) *
            (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ a' *
              algebraMap _ _ (xCoord n r s) ^ a') *
            algebraMap _ _ (xCoord n r s) ^ (a + b') *
            (IsLocalization.mk' (OverlapRing n r s) g₁ (powMem n r s d₁) *
              algebraMap _ _ (xCoord n r s) ^ d₁)) := by
          simp only [pow_add]; ring
    _ = algebraMap _ _ (xCoord n r t) ^ k₁ *
          (algebraMap _ _ (xCoord n r t) ^ a *
            algebraMap _ _ (xCoord n r s) ^ (a' + d₁) * algebraMap _ _ f₁ -
            algebraMap _ _ (xCoord n r t) ^ a' *
            algebraMap _ _ (xCoord n r s) ^ (a + b') * algebraMap _ _ g₁) := by
          rw [h_pow k₁, h_pow a, h_pow a', h_f1, h_g1]; ring

private lemma conormal_cocycle_ring_calc {R : Type*} [CommRing R]
    (X Y f₁ f₂ g₁ q₁ q₂ : R) (N₀ k₁ k₂ k₃ a a' b b' c c' d₁ : ℕ)
    (hq1 : X * Y ^ k₁ * (Y ^ a * X ^ (a' + d₁) * f₁) =
      X * Y ^ k₁ * (Y ^ a' * X ^ (a + b') * g₁))
    (hq2 : X ^ k₂ * X ^ b * g₁ = X ^ k₂ * X ^ d₁ * q₁)
    (hq3 : Y ^ k₃ * Y ^ c * f₂ = Y ^ k₃ * Y ^ c' * q₂)
    (hqN : (X * Y) ^ N₀ * (Y ^ c' * X ^ a' * f₁) = (X * Y) ^ N₀ * (X ^ b' * Y ^ a' * f₂)) :
    (X * Y) ^ (N₀ + k₁ + k₂ + k₃ + a' + b' + c' + d₁ + 1) * (Y ^ c * (X ^ a * q₁)) =
      (X * Y) ^ (N₀ + k₁ + k₂ + k₃ + a' + b' + c' + d₁ + 1) * (X ^ b * (Y ^ a * q₂)) := by
  calc
    (X * Y) ^ (N₀ + k₁ + k₂ + k₃ + a' + b' + c' + d₁ + 1) * (Y ^ c * (X ^ a * q₁))
        = (X * Y) ^ N₀ * X ^ (k₁ + k₃ + a' + b' + c' + 1) *
          Y ^ (k₁ + k₂ + k₃ + a' + b' + c' + d₁ + 1 + c) * X ^ a *
          (X ^ k₂ * X ^ d₁ * q₁) := by
            simp only [mul_pow, pow_add, pow_one]; ring
    _ = (X * Y) ^ N₀ * X ^ (k₁ + k₃ + a' + b' + c' + 1) *
          Y ^ (k₁ + k₂ + k₃ + a' + b' + c' + d₁ + 1 + c) * X ^ a *
          (X ^ k₂ * X ^ b * g₁) := by rw [← hq2]
    _ = (X * Y) ^ N₀ * X ^ (k₁ + k₂ + k₃ + a' + c' + b) *
          Y ^ (k₂ + k₃ + b' + c' + d₁ + 1 + c) *
          (X * Y ^ k₁ * (Y ^ a' * X ^ (a + b') * g₁)) := by
            simp only [mul_pow, pow_add, pow_one]; ring
    _ = (X * Y) ^ N₀ * X ^ (k₁ + k₂ + k₃ + a' + c' + b) *
          Y ^ (k₂ + k₃ + b' + c' + d₁ + 1 + c) *
          (X * Y ^ k₁ * (Y ^ a * X ^ (a' + d₁) * f₁)) := by rw [← hq1]
    _ = X ^ (k₁ + k₂ + k₃ + a' + c' + b + d₁ + 1) *
          Y ^ (k₁ + k₂ + k₃ + b' + d₁ + 1 + c + a) *
          ((X * Y) ^ N₀ * (Y ^ c' * X ^ a' * f₁)) := by
            simp only [mul_pow, pow_add, pow_one]; ring
    _ = X ^ (k₁ + k₂ + k₃ + a' + c' + b + d₁ + 1) *
          Y ^ (k₁ + k₂ + k₃ + b' + d₁ + 1 + c + a) *
          ((X * Y) ^ N₀ * (X ^ b' * Y ^ a' * f₂)) := by rw [hqN]
    _ = (X * Y) ^ N₀ * X ^ (k₁ + k₂ + k₃ + a' + b' + c' + d₁ + 1 + b) *
          Y ^ (k₁ + k₂ + a' + b' + d₁ + 1 + a) *
          (Y ^ k₃ * Y ^ c * f₂) := by
            simp only [mul_pow, pow_add, pow_one]; ring
    _ = (X * Y) ^ N₀ * X ^ (k₁ + k₂ + k₃ + a' + b' + c' + d₁ + 1 + b) *
          Y ^ (k₁ + k₂ + a' + b' + d₁ + 1 + a) *
          (Y ^ k₃ * Y ^ c' * q₂) := by rw [hq3]
    _ = (X * Y) ^ (N₀ + k₁ + k₂ + k₃ + a' + b' + c' + d₁ + 1) * (X ^ b * (Y ^ a * q₂)) := by
            simp only [mul_pow, pow_add, pow_one]; ring

private lemma exists_mk'_pow {n : ℕ} (r s : Fin (n + 1)) (q : OverlapRing n r s) :
    ∃ (m : ChartRing n r) (k : ℕ),
      q = IsLocalization.mk' (OverlapRing n r s) m (powMem n r s k) := by
  rcases IsLocalization.mk'_surjective (Submonoid.powers (xCoord n r s)) q with ⟨⟨m, u, k, hk⟩, hq⟩
  refine ⟨m, k, hq.symm.trans ?_⟩
  exact congrArg (IsLocalization.mk' (OverlapRing n r s) m) (Subtype.ext hk.symm)

private lemma conormalSheaf_glue_cocycle {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (r s t : Fin (n + 1))
    (m : ChartRing n t ⧸ conormalIdeal I t)
    (m' : ChartRing n s ⧸ conormalIdeal I s)
    (m₁ m₂ : ChartRing n r ⧸ conormalIdeal I r) (a b c : ℕ)
    (h1 : conormalGlueMap hH s t (LocalizedModule.mk m 1) =
        LocalizedModule.mk m' (powMem n s t a))
    (h2 : conormalGlueMap hH r s (LocalizedModule.mk m' 1) =
        LocalizedModule.mk m₁ (powMem n r s b))
    (h3 : conormalGlueMap hH r t (LocalizedModule.mk m 1) =
        LocalizedModule.mk m₂ (powMem n r t c)) :
    ∃ N : ℕ,
      (xCoord n r s * xCoord n r t) ^ N • xCoord n r t ^ c • xCoord n r s ^ a • m₁ =
        (xCoord n r s * xCoord n r t) ^ N • xCoord n r s ^ b • xCoord n r t ^ a • m₂ := by
  rcases Ideal.Quotient.mk_surjective m with ⟨p, rfl⟩
  rcases Ideal.Quotient.mk_surjective m' with ⟨q', rfl⟩
  rcases Ideal.Quotient.mk_surjective m₁ with ⟨q₁, rfl⟩
  rcases Ideal.Quotient.mk_surjective m₂ with ⟨q₂, rfl⟩
  rcases exists_mk'_pow s t (chartToOverlap n s t p) with ⟨f', a', hf'_eq⟩
  rcases exists_mk'_pow r s (chartToOverlap n r s f') with ⟨f₁, b', hf₁_eq⟩
  rcases exists_mk'_pow r t (chartToOverlap n r t p) with ⟨f₂, c', hf₂_eq⟩
  rcases exists_mk'_pow r s (chartToOverlap n r s q') with ⟨g₁, d₁, hg₁_eq⟩
  have h1_eq : LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I s) f') (powMem n s t a') =
      LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I s) q') (powMem n s t a) := by
    rw [← h1, conormalGlueMap_mk_quot, IsLocalization.mk'_one, overlapHom_algebraMap,
      hf'_eq, mk'_smul_oneLoc]
  rcases LocalizedModule.mk_eq.mp h1_eq with ⟨⟨_, k₁, hk₁_eq⟩, hk₁⟩
  have hk₁' : xCoord n s t ^ k₁ • xCoord n s t ^ a • Ideal.Quotient.mk (conormalIdeal I s) f' =
      xCoord n s t ^ k₁ • xCoord n s t ^ a' • Ideal.Quotient.mk (conormalIdeal I s) q' := by
    simpa [powMem, ← hk₁_eq] using hk₁
  have hdiff1 : xCoord n s t ^ k₁ * (xCoord n s t ^ a * f' - xCoord n s t ^ a' * q') ∈
      conormalIdeal I s := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_mul, map_mul, mul_sub, sub_eq_zero]
    rw [quot_smul_mk, quot_smul_mk, quot_smul_mk, quot_smul_mk] at hk₁'
    simpa [map_mul, mul_assoc] using hk₁'
  have h2_eq : LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I r) g₁) (powMem n r s d₁) =
      LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I r) q₁) (powMem n r s b) := by
    rw [← h2, conormalGlueMap_mk_quot, IsLocalization.mk'_one, overlapHom_algebraMap,
      hg₁_eq, mk'_smul_oneLoc]
  rcases LocalizedModule.mk_eq.mp h2_eq with ⟨⟨_, k₂, hk₂_eq⟩, hk₂⟩
  have hk₂' : xCoord n r s ^ k₂ • xCoord n r s ^ b • Ideal.Quotient.mk (conormalIdeal I r) g₁ =
      xCoord n r s ^ k₂ • xCoord n r s ^ d₁ • Ideal.Quotient.mk (conormalIdeal I r) q₁ := by
    simpa [powMem, ← hk₂_eq] using hk₂
  have h3_eq : LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I r) f₂) (powMem n r t c') =
      LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I r) q₂) (powMem n r t c) := by
    rw [← h3, conormalGlueMap_mk_quot, IsLocalization.mk'_one, overlapHom_algebraMap,
      hf₂_eq, mk'_smul_oneLoc]
  rcases LocalizedModule.mk_eq.mp h3_eq with ⟨⟨_, k₃, hk₃_eq⟩, hk₃⟩
  have hk₃' : xCoord n r t ^ k₃ • xCoord n r t ^ c • Ideal.Quotient.mk (conormalIdeal I r) f₂ =
      xCoord n r t ^ k₃ • xCoord n r t ^ c' • Ideal.Quotient.mk (conormalIdeal I r) q₂ := by
    simpa [powMem, ← hk₃_eq] using hk₃
  rcases overlapHom_cocycle_poly n r s t p f' f₁ f₂ a' b' c'
    hf'_eq hf₁_eq hf₂_eq with ⟨N₀, hN₀⟩
  have hdiff1_r := chartToOverlap_diff_eq_mk' r s t f' q' f₁ g₁ k₁ a a' b' d₁ hf₁_eq hg₁_eq
  have hrel1 := chartToOverlap_mem_conormalIdeal hH r s hdiff1 hdiff1_r
  have hrel1_q :
      Ideal.Quotient.mk (conormalIdeal I r)
        (xCoord n r s * xCoord n r t ^ k₁ *
          (xCoord n r t ^ a * xCoord n r s ^ (a' + d₁) * f₁)) =
      Ideal.Quotient.mk (conormalIdeal I r)
        (xCoord n r s * xCoord n r t ^ k₁ *
          (xCoord n r t ^ a' * xCoord n r s ^ (a + b') * g₁)) := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    simpa [mul_sub, mul_assoc] using hrel1
  refine ⟨N₀ + k₁ + k₂ + k₃ + a' + b' + c' + d₁ + 1, ?_⟩
  let Q := Ideal.Quotient.mk (conormalIdeal I r)
  have hq1 : Q (xCoord n r s) * Q (xCoord n r t) ^ k₁ *
      (Q (xCoord n r t) ^ a * Q (xCoord n r s) ^ (a' + d₁) * Q f₁) =
      Q (xCoord n r s) * Q (xCoord n r t) ^ k₁ *
      (Q (xCoord n r t) ^ a' * Q (xCoord n r s) ^ (a + b') * Q g₁) := by
    simpa [Q, map_mul, map_pow] using hrel1_q
  have hq2 : Q (xCoord n r s) ^ k₂ * Q (xCoord n r s) ^ b * Q g₁ =
      Q (xCoord n r s) ^ k₂ * Q (xCoord n r s) ^ d₁ * Q q₁ := by
    rw [quot_smul_mk, quot_smul_mk, quot_smul_mk, quot_smul_mk] at hk₂'
    simpa [Q, map_mul, map_pow, mul_assoc] using hk₂'
  have hq3 : Q (xCoord n r t) ^ k₃ * Q (xCoord n r t) ^ c * Q f₂ =
      Q (xCoord n r t) ^ k₃ * Q (xCoord n r t) ^ c' * Q q₂ := by
    rw [quot_smul_mk, quot_smul_mk, quot_smul_mk, quot_smul_mk] at hk₃'
    simpa [Q, map_mul, map_pow, mul_assoc] using hk₃'
  have hqN : (Q (xCoord n r s) * Q (xCoord n r t)) ^ N₀ *
      (Q (xCoord n r t) ^ c' * Q (xCoord n r s) ^ a' * Q f₁) =
      (Q (xCoord n r s) * Q (xCoord n r t)) ^ N₀ *
      (Q (xCoord n r s) ^ b' * Q (xCoord n r t) ^ a' * Q f₂) := by
    simpa [Q, map_mul, map_pow] using congrArg Q hN₀
  rw [quot_smul_mk, quot_smul_mk, quot_smul_mk, quot_smul_mk, quot_smul_mk, quot_smul_mk]
  simpa [Q, map_mul, map_pow] using
    conormal_cocycle_ring_calc (Q (xCoord n r s)) (Q (xCoord n r t)) (Q f₁) (Q f₂) (Q g₁)
      (Q q₁) (Q q₂) N₀ k₁ k₂ k₃ a a' b b' c c' d₁ hq1 hq2 hq3 hqN

private noncomputable def conormalSheaf (n : ℕ) (I : Ideal (HomogPoly n))
    (hH : IsHomogeneousIdeal I) : QCohSheaf n where
  sec r := ChartRing n r ⧸ conormalIdeal I r
  addCommGroup _ := inferInstance
  module _ := inferInstance
  glue r s := conormalGlueMap hH r s
  glue_self r m := by
    induction m using LocalizedModule.induction_on with
    | h x u =>
      rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
      rw [conormalGlueMap_mk_quot, overlapHom_self, RingHom.id_apply, mk'_smul_oneLoc]
  glue_comp_inv r s m := by
    induction m using LocalizedModule.induction_on with
    | h x u =>
      rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
      rw [conormalGlueMap_mk_quot]
      have hcomp := congrFun (congrArg DFunLike.coe (overlapHom_comp_inv n r s))
        (IsLocalization.mk' (OverlapRing n r s) p u)
      simp only [RingHom.comp_apply, RingHom.id_apply] at hcomp
      rw [LinearMap.map_smulₛₗ, hcomp]
      have h1 : conormalGlueMap hH r s (oneLoc I s r) = oneLoc I r s := by
        change conormalGlueMap hH r s
          (LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I s) 1) 1) = _
        rw [conormalGlueMap_mk_quot, IsLocalization.mk'_one, map_one, map_one, one_smul]
      rw [h1, mk'_smul_oneLoc]
  glue_cocycle r s t m m' m₁ m₂ a b c h1 h2 h3 :=
    conormalSheaf_glue_cocycle hH r s t m m' m₁ m₂ a b c h1 h2 h3

private theorem exists_conormalSheaf (n : ℕ) (I : Ideal (HomogPoly n))
    (hH : IsHomogeneousIdeal I) :
    ∃ ℱ : QCohSheaf n, IsConormalStructureSheaf I ℱ := by
  refine ⟨conormalSheaf n I hH, fun r => LinearEquiv.refl _ _, ?_⟩
  intro r s p m k hm
  change conormalGlueMap hH r s
      (LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I s) p) 1) =
    LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I r) m) (powMem n r s k)
  rw [conormalGlueMap_mk_quot, IsLocalization.mk'_one, hm, mk'_smul_oneLoc]
  rfl


-- =========================================================================
-- MODULE 3: Cotangent-lift derivations, twisted sheaf, I ≠ ⊥ → ¬ Ext1Vanishes
-- =========================================================================

private lemma away_mk_eq_mk' {A : Type*} [CommRing A] {x : A}
    (a : A) (u : Submonoid.powers x) :
    (Localization.mk a u : Localization.Away x) =
      IsLocalization.mk' (Localization.Away x) a u :=
  congrFun (congrFun (Localization.mk_eq_mk' (M := Submonoid.powers x)) a) u

private lemma deriv_pow_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (x : A) :
    ∀ k : ℕ, D (x ^ k) = (k : A) * x ^ (k - 1) * D x
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_pow_eq D x (k + 1)]
    have h1 : k + 1 - 1 = k := by omega
    have h2 : k + 2 - 1 = k + 1 := by omega
    rw [h1, h2, pow_succ]
    push_cast
    ring

/-- Extension of an `R`-derivation `D : Derivation R A A` to `Localization.Away x`. -/
private noncomputable def locDerivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x : A) (D : Derivation R A A) :
    Derivation R (Localization.Away x) (Localization.Away x) :=
  let S := Submonoid.powers x
  let f : Localization.Away x → Localization.Away x := fun q =>
    Localization.liftOn q
      (fun a u => IsLocalization.mk' (Localization.Away x) (u.1 * D a - D u.1 * a) (u * u))
      (fun {a₁ a₂ u₁ u₂} hrel => by
        rcases (Localization.r_iff_exists.mp hrel) with ⟨v, hv⟩
        dsimp only at hv
        have hD : D (v.1 * (u₂.1 * a₁)) = D (v.1 * (u₁.1 * a₂)) := congrArg D hv
        simp only [Derivation.leibniz, smul_eq_mul] at hD
        rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists S]
        refine ⟨v * v, ?_⟩
        change (v.1 * v.1) * ((u₂.1 * u₂.1) * (u₁.1 * D a₁ - D u₁.1 * a₁)) =
          (v.1 * v.1) * ((u₁.1 * u₁.1) * (u₂.1 * D a₂ - D u₂.1 * a₂))
        linear_combination
          (v.1 * u₁.1 * u₂.1) * hD -
          (D v.1 * u₁.1 * u₂.1 + v.1 * D u₁.1 * u₂.1 + v.1 * u₁.1 * D u₂.1) * hv)
  have hf_mk : ∀ (a : A) (u : S),
      f (IsLocalization.mk' (Localization.Away x) a u) =
        IsLocalization.mk' (Localization.Away x) (u.1 * D a - D u.1 * a) (u * u) := by
    intro a u
    rw [← away_mk_eq_mk' a u]
    exact Localization.liftOn_mk _ _ a u
  { toFun := f
    map_add' := fun q₁ q₂ => by
      induction q₁ using Localization.induction_on with
      | H p₁ =>
        rcases p₁ with ⟨a₁, u₁⟩
        induction q₂ using Localization.induction_on with
        | H p₂ =>
          rcases p₂ with ⟨a₂, u₂⟩
          change f (Localization.mk a₁ u₁ + Localization.mk a₂ u₂) =
            f (Localization.mk a₁ u₁) + f (Localization.mk a₂ u₂)
          rw [away_mk_eq_mk' a₁ u₁, away_mk_eq_mk' a₂ u₂, ← IsLocalization.mk'_add,
            hf_mk, hf_mk, hf_mk, ← IsLocalization.mk'_add, IsLocalization.mk'_eq_iff_eq]
          congr 1
          simp only [Submonoid.coe_mul, map_add, Derivation.leibniz, smul_eq_mul]
          ring
    map_smul' := fun r q => by
      induction q using Localization.induction_on with
      | H p =>
        rcases p with ⟨a, u⟩
        change f (r • Localization.mk a u) = r • f (Localization.mk a u)
        rw [away_mk_eq_mk' a u]
        have hr : ∀ (b : A) (v : S),
            r • IsLocalization.mk' (Localization.Away x) b v =
              IsLocalization.mk' (Localization.Away x) (r • b) v := by
          intro b v
          rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply R A,
            ← IsLocalization.mk'_one (M := S) (S := Localization.Away x) (algebraMap R A r),
            ← IsLocalization.mk'_mul, one_mul]
        rw [hr, hf_mk, hf_mk, hr, Derivation.map_smul]
        congr 1
        simp only [Algebra.smul_def]
        ring
    map_one_eq_zero' := by
      change f 1 = 0
      have h1 : (1 : Localization.Away x) = IsLocalization.mk' (Localization.Away x) 1 (1 : S) := by
        rw [IsLocalization.mk'_one (M := S) (S := Localization.Away x), map_one]
      rw [h1, hf_mk]
      change IsLocalization.mk' (Localization.Away x) ((1 : A) * D 1 - D 1 * 1) (1 * 1) = 0
      rw [Derivation.map_one_eq_zero, mul_zero, zero_mul, sub_zero,
        IsLocalization.mk'_zero (M := S) (S := Localization.Away x)]
    leibniz' := fun q₁ q₂ => by
      induction q₁ using Localization.induction_on with
      | H p₁ =>
        rcases p₁ with ⟨a₁, u₁⟩
        induction q₂ using Localization.induction_on with
        | H p₂ =>
          rcases p₂ with ⟨a₂, u₂⟩
          change f (Localization.mk a₁ u₁ * Localization.mk a₂ u₂) =
            Localization.mk a₁ u₁ • f (Localization.mk a₂ u₂) +
            Localization.mk a₂ u₂ • f (Localization.mk a₁ u₁)
          rw [away_mk_eq_mk' a₁ u₁, away_mk_eq_mk' a₂ u₂, ← IsLocalization.mk'_mul,
            hf_mk, hf_mk, hf_mk, smul_eq_mul, smul_eq_mul, ← IsLocalization.mk'_mul,
            ← IsLocalization.mk'_mul, ← IsLocalization.mk'_add, IsLocalization.mk'_eq_iff_eq]
          congr 1
          simp only [Submonoid.coe_mul, Derivation.leibniz, smul_eq_mul]
          ring }

private lemma locDerivation_algebraMap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x : A) (D : Derivation R A A) (a : A) :
    locDerivation x D (algebraMap A (Localization.Away x) a) =
      algebraMap A (Localization.Away x) (D a) := by
  have h1 : algebraMap A (Localization.Away x) a =
      IsLocalization.mk' (Localization.Away x) a (1 : Submonoid.powers x) :=
    (IsLocalization.mk'_one (M := Submonoid.powers x) (S := Localization.Away x) a).symm
  rw [h1, ← away_mk_eq_mk' a (1 : Submonoid.powers x)]
  change IsLocalization.mk' (Localization.Away x) ((1 : A) * D a - D 1 * a) (1 * 1) = _
  rw [Derivation.map_one_eq_zero, one_mul, zero_mul, sub_zero, mul_one,
    IsLocalization.mk'_one (M := Submonoid.powers x) (S := Localization.Away x)]

private lemma locDerivation_comm_of_eq_on_alg {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (x : A) (y : B)
    (DA : Derivation ℂ A A) (DB : Derivation ℂ B B)
    (φ : Localization.Away x →+* Localization.Away y)
    (halg : ∀ a : A, locDerivation y DB (φ (algebraMap A (Localization.Away x) a)) =
      φ (algebraMap A (Localization.Away x) (DA a)))
    (q : Localization.Away x) :
    locDerivation y DB (φ q) = φ (locDerivation x DA q) := by
  induction q using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, u⟩
    change locDerivation y DB (φ (Localization.mk a u)) =
      φ (locDerivation x DA (Localization.mk a u))
    rw [away_mk_eq_mk' a u]
    have hmul : IsLocalization.mk' (Localization.Away x) a u *
        algebraMap A (Localization.Away x) u.1 = algebraMap A (Localization.Away x) a :=
      IsLocalization.mk'_spec (S := Localization.Away x) a u
    have h1 : locDerivation y DB (φ (IsLocalization.mk' (Localization.Away x) a u) *
        φ (algebraMap A (Localization.Away x) u.1)) =
        locDerivation y DB (φ (algebraMap A (Localization.Away x) a)) := by
      rw [← map_mul, hmul]
    have h2 : φ (locDerivation x DA (IsLocalization.mk' (Localization.Away x) a u *
        algebraMap A (Localization.Away x) u.1)) =
        φ (locDerivation x DA (algebraMap A (Localization.Away x) a)) := by
      rw [hmul]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, locDerivation_algebraMap] at h1 h2
    rw [halg a, halg u.1] at h1
    have hu_unit : IsUnit (φ (algebraMap A (Localization.Away x) u.1)) :=
      (IsLocalization.map_units (Localization.Away x) u).map φ
    rcases hu_unit.exists_left_inv with ⟨invU, hinvU⟩
    have hdiff : φ (algebraMap A (Localization.Away x) u.1) *
        locDerivation y DB (φ (IsLocalization.mk' (Localization.Away x) a u)) =
        φ (algebraMap A (Localization.Away x) u.1) *
        φ (locDerivation x DA (IsLocalization.mk' (Localization.Away x) a u)) := by
      linear_combination h1 - h2
    calc
      locDerivation y DB (φ (IsLocalization.mk' (Localization.Away x) a u))
          = (invU * φ (algebraMap A (Localization.Away x) u.1)) *
            locDerivation y DB (φ (IsLocalization.mk' (Localization.Away x) a u)) := by
            rw [hinvU, one_mul]
      _ = invU * (φ (algebraMap A (Localization.Away x) u.1) *
            locDerivation y DB (φ (IsLocalization.mk' (Localization.Away x) a u))) := by ring
      _ = invU * (φ (algebraMap A (Localization.Away x) u.1) *
            φ (locDerivation x DA (IsLocalization.mk' (Localization.Away x) a u))) := by rw [hdiff]
      _ = (invU * φ (algebraMap A (Localization.Away x) u.1)) *
            φ (locDerivation x DA (IsLocalization.mk' (Localization.Away x) a u)) := by ring
      _ = φ (locDerivation x DA (IsLocalization.mk' (Localization.Away x) a u)) := by
            rw [hinvU, one_mul]

/-- Action of the cotangent lift `D̃_{a,b} = Z_b ∂/∂Z_a - W_a ∂/∂W_b` on chart `r` variables. -/
private noncomputable def cotLiftVar (n : ℕ) (r a b : Fin (n + 1)) :
    ChartVar n r → ChartRing n r
  | Sum.inl i =>
      (if i.1 = a then xCoord n r b else 0) -
        (if r = a then xCoord n r i.1 * xCoord n r b else 0)
  | Sum.inr i =>
      (if r = a then xCoord n r b * xiCoord n r i.1 else 0) -
        (if i.1 = b then xiCoord n r a else 0)

/-- Global cotangent-lift derivation `D̃_{a,b}` on `ChartRing n r`. -/
private noncomputable def cotLift (n : ℕ) (r a b : Fin (n + 1)) :
    Derivation ℂ (ChartRing n r) (ChartRing n r) :=
  ∑ v : ChartVar n r, (cotLiftVar n r a b v) • MvPolynomial.pderiv v

private lemma deriv_sum_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} (s : Finset ι) (f : ι → Derivation R A A) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

private lemma cotLift_X (n : ℕ) (r a b : Fin (n + 1)) (w : ChartVar n r) :
    cotLift n r a b (X w) = cotLiftVar n r a b w := by
  unfold cotLift
  rw [deriv_sum_apply]
  have hterm : ∀ v : ChartVar n r,
      ((cotLiftVar n r a b v) • (MvPolynomial.pderiv v : Derivation ℂ (ChartRing n r) _)) (X w) =
        if v = w then cotLiftVar n r a b w else 0 := by
    intro v
    rw [Derivation.smul_apply, smul_eq_mul, MvPolynomial.pderiv_X]
    by_cases h : v = w
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

private lemma cotLift_xCoord (n : ℕ) (r a b i : Fin (n + 1)) :
    cotLift n r a b (xCoord n r i) =
      (if i = a then xCoord n r b else 0) -
        (if r = a then xCoord n r i * xCoord n r b else 0) := by
  by_cases h : i = r
  · subst h
    rw [xCoord_self, Derivation.map_one_eq_zero, one_mul, sub_self]
  · rw [xCoord_ne n r i h, cotLift_X]
    dsimp only [cotLiftVar]
    rw [xCoord_ne n r i h]

private lemma cotLift_xiCoord (n : ℕ) (r a b i : Fin (n + 1)) :
    cotLift n r a b (xiCoord n r i) =
      (if r = a then xCoord n r b * xiCoord n r i else 0) -
        (if i = b then xiCoord n r a else 0) := by
  by_cases h : i = r
  · subst h
    have hL : cotLift n i a b (xiCoord n i i) =
        -(∑ j : {j : Fin (n + 1) // j ≠ i},
          cotLift n i a b (X (Sum.inl j) * X (Sum.inr j))) := by
      rw [xiCoord_self, map_neg, map_sum]
    rw [hL]
    have hterm : ∀ j : {j : Fin (n + 1) // j ≠ i},
        cotLift n i a b (X (Sum.inl j) * X (Sum.inr j)) =
          ((if j.1 = a then xCoord n i b * xiCoord n i j.1 else 0) -
            (if j.1 = b then xCoord n i j.1 * xiCoord n i a else 0)) := by
      intro j
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, cotLift_X, cotLift_X]
      dsimp only [cotLiftVar]
      rw [← xCoord_ne n i j.1 j.2, ← xiCoord_ne n i j.1 j.2]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, neg_sub]
    have hsum1 :
        ∑ j : {j : Fin (n + 1) // j ≠ i},
          (if j.1 = b then xCoord n i j.1 * xiCoord n i a else 0) =
          if b = i then 0 else xCoord n i b * xiCoord n i a := by
      by_cases hbi : b = i
      · subst hbi
        rw [if_pos rfl]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg j.2]
      · rw [if_neg hbi]
        rw [Finset.sum_eq_single ⟨b, hbi⟩]
        · simp
        · intro j _ hj
          exact if_neg (fun hjb => hj (Subtype.ext hjb))
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
    have hsum2 :
        ∑ j : {j : Fin (n + 1) // j ≠ i},
          (if j.1 = a then xCoord n i b * xiCoord n i j.1 else 0) =
          if a = i then 0 else xCoord n i b * xiCoord n i a := by
      by_cases hai : a = i
      · subst hai
        rw [if_pos rfl]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg j.2]
      · rw [if_neg hai]
        rw [Finset.sum_eq_single ⟨a, hai⟩]
        · simp
        · intro j _ hj
          exact if_neg (fun hja => hj (Subtype.ext hja))
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
    rw [hsum1, hsum2]
    have heq_self : xCoord n i i = 1 := xCoord_self n i
    by_cases hai : i = a <;> by_cases hbi : i = b
    · subst hai; subst hbi
      simp only [ite_true, heq_self, one_mul, sub_self]
    · subst hai
      simp only [ite_true, hbi, ite_false, Ne.symm hbi, sub_zero]
    · subst hbi
      simp only [hai, ite_false, ite_true, Ne.symm hai, zero_sub]
      rw [heq_self, one_mul]
    · simp only [hai, hbi, ite_false, Ne.symm hai, Ne.symm hbi, sub_self]
  · rw [xiCoord_ne n r i h, cotLift_X]
    dsimp only [cotLiftVar]
    rw [xiCoord_ne n r i h]

private noncomputable def cotLiftOverlap (n : ℕ) (r s a b : Fin (n + 1)) :
    Derivation ℂ (OverlapRing n r s) (OverlapRing n r s) :=
  locDerivation (xCoord n r s) (cotLift n r a b)

private noncomputable def cotLiftTriple (n : ℕ) (r s t a b : Fin (n + 1)) :
    Derivation ℂ (TripleRing n r s t) (TripleRing n r s t) :=
  locDerivation (xCoord n r s * xCoord n r t) (cotLift n r a b)

private lemma cotLiftOverlap_invSelf (n : ℕ) (r s a b : Fin (n + 1)) :
    cotLiftOverlap n r s a b
        (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) =
      -(algebraMap (ChartRing n r) (OverlapRing n r s) (cotLift n r a b (xCoord n r s))) *
        (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) ^ 2 := by
  set invS := IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)
  set A := algebraMap (ChartRing n r) (OverlapRing n r s)
  have hinv : A (xCoord n r s) * invS = 1 :=
    IsLocalization.Away.mul_invSelf (S := OverlapRing n r s) (xCoord n r s)
  have h0 : cotLiftOverlap n r s a b (A (xCoord n r s) * invS) = 0 := by
    rw [hinv, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
  have halg : cotLiftOverlap n r s a b (A (xCoord n r s)) = A (cotLift n r a b (xCoord n r s)) :=
    locDerivation_algebraMap (xCoord n r s) (cotLift n r a b) (xCoord n r s)
  rw [halg] at h0
  linear_combination invS * h0 - cotLiftOverlap n r s a b invS * hinv

private lemma cotLiftOverlap_chartToOverlap (n : ℕ) (r s a b : Fin (n + 1))
    (p : ChartRing n s) :
    cotLiftOverlap n r s a b (chartToOverlap n r s p) =
      chartToOverlap n r s (cotLift n s a b p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h1 : (C c : ChartRing n s) = algebraMap ℂ (ChartRing n s) c := rfl
    have h2 : algebraMap (ChartRing n r) (OverlapRing n r s) (C c) =
        algebraMap ℂ (OverlapRing n r s) c := by
      rw [IsScalarTower.algebraMap_apply ℂ (ChartRing n r) (OverlapRing n r s)]; rfl
    rw [chartToOverlap_C, h2, h1, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    congr 1
    congr 1
    cases v with
    | inl i =>
      rw [chartToOverlap_X_inl, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        cotLiftOverlap_invSelf, cotLiftOverlap, locDerivation_algebraMap,
        cotLift_xCoord, cotLift_xCoord, cotLift_X]
      dsimp only [cotLiftVar]
      have hinv := IsLocalization.Away.mul_invSelf (S := OverlapRing n r s) (xCoord n r s)
      set A := algebraMap (ChartRing n r) (OverlapRing n r s)
      set invS := IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)
      have hxi : chartToOverlap n r s (xCoord n s i.1) = A (xCoord n r i.1) * invS :=
        chartToOverlap_xCoord n r s i.1
      have hxb : chartToOverlap n r s (xCoord n s b) = A (xCoord n r b) * invS :=
        chartToOverlap_xCoord n r s b
      have h1 : A (if i.1 = a then xCoord n r b else 0) * invS =
          chartToOverlap n r s (if i.1 = a then xCoord n s b else 0) := by
        by_cases h : i.1 = a
        · simp only [h, ite_true, hxb]
        · simp only [h, ite_false, map_zero, zero_mul]
      have h2 : A (xCoord n r i.1) * (A (if s = a then xCoord n r b else 0) * invS ^ 2) =
          chartToOverlap n r s (if s = a then xCoord n s i.1 * xCoord n s b else 0) := by
        by_cases h : s = a
        · simp only [h, ite_true, map_mul, hxi, hxb]; ring
        · simp only [h, ite_false, map_zero, zero_mul, mul_zero]
      have h3 : A (if r = a then xCoord n r i.1 * xCoord n r b else 0) * invS =
          A (xCoord n r i.1) *
            (A (if r = a then xCoord n r s * xCoord n r b else 0) * invS ^ 2) := by
        by_cases h : r = a
        · simp only [h, ite_true, map_mul]
          linear_combination -A (xCoord n r i.1) * A (xCoord n r b) * invS * hinv
        · simp only [h, ite_false, map_zero, zero_mul, mul_zero]
      rw [map_sub, map_sub, map_sub]
      linear_combination h1 - h2 - h3
    | inr i =>
      rw [chartToOverlap_X_inr, cotLiftOverlap, locDerivation_algebraMap,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, cotLift_xCoord, cotLift_xiCoord,
        cotLift_X]
      dsimp only [cotLiftVar]
      have hinv := IsLocalization.Away.mul_invSelf (S := OverlapRing n r s) (xCoord n r s)
      set A := algebraMap (ChartRing n r) (OverlapRing n r s)
      set invS := IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)
      have hxb : chartToOverlap n r s (xCoord n s b) = A (xCoord n r b) * invS :=
        chartToOverlap_xCoord n r s b
      have hxii : chartToOverlap n r s (xiCoord n s i.1) =
          A (xCoord n r s * xiCoord n r i.1) := chartToOverlap_xiCoord n r s i.1
      have hxia : chartToOverlap n r s (xiCoord n s a) =
          A (xCoord n r s * xiCoord n r a) := chartToOverlap_xiCoord n r s a
      have h1 : A (xiCoord n r i.1) * A (if s = a then xCoord n r b else 0) =
          chartToOverlap n r s (if s = a then xCoord n s b * xiCoord n s i.1 else 0) := by
        by_cases h : s = a
        · subst h
          simp only [ite_true, map_mul, hxb, hxii]
          linear_combination -A (xCoord n r b) * A (xiCoord n r i.1) * hinv
        · simp only [h, ite_false, map_zero, mul_zero]
      have h2 : A (xCoord n r s) * A (if i.1 = b then xiCoord n r a else 0) =
          chartToOverlap n r s (if i.1 = b then xiCoord n s a else 0) := by
        by_cases h : i.1 = b
        · simp only [h, ite_true, hxia, map_mul]
        · simp only [h, ite_false, map_zero, mul_zero]
      have h3 : A (xCoord n r s) * A (if r = a then xCoord n r b * xiCoord n r i.1 else 0) =
          A (xiCoord n r i.1) * A (if r = a then xCoord n r s * xCoord n r b else 0) := by
        by_cases h : r = a
        · simp only [h, ite_true, map_mul]; ring
        · simp only [h, ite_false, map_zero, mul_zero]
      rw [map_add, map_mul, map_mul, map_sub, map_sub, map_sub]
      linear_combination h1 - h2 + h3

private lemma cotLiftOverlap_overlapHom (n : ℕ) (r s a b : Fin (n + 1))
    (q : OverlapRing n s r) :
    cotLiftOverlap n r s a b (overlapHom n r s q) =
      overlapHom n r s (cotLiftOverlap n s r a b q) := by
  refine locDerivation_comm_of_eq_on_alg (xCoord n s r) (xCoord n r s)
    (cotLift n s a b) (cotLift n r a b) (overlapHom n r s) (fun p => ?_) q
  rw [overlapHom_algebraMap, overlapHom_algebraMap]
  exact cotLiftOverlap_chartToOverlap n r s a b p

private lemma cotLiftTriple_toTripleL (n : ℕ) (r s t a b : Fin (n + 1))
    (q : OverlapRing n r s) :
    cotLiftTriple n r s t a b (toTripleL n r s t q) =
      toTripleL n r s t (cotLiftOverlap n r s a b q) := by
  refine locDerivation_comm_of_eq_on_alg (xCoord n r s) (xCoord n r s * xCoord n r t)
    (cotLift n r a b) (cotLift n r a b) (toTripleL n r s t) (fun p => ?_) q
  have h1 : toTripleL n r s t (algebraMap (ChartRing n r) (OverlapRing n r s) p) =
      algebraMap (ChartRing n r) (TripleRing n r s t) p := IsLocalization.lift_eq _ p
  have h2 : toTripleL n r s t (algebraMap (ChartRing n r) (OverlapRing n r s) (cotLift n r a b p)) =
      algebraMap (ChartRing n r) (TripleRing n r s t) (cotLift n r a b p) :=
    IsLocalization.lift_eq _ _
  rw [h1, h2, locDerivation_algebraMap]

private lemma cotLiftTriple_toTripleR (n : ℕ) (r s t a b : Fin (n + 1))
    (q : OverlapRing n r t) :
    cotLiftTriple n r s t a b (toTripleR n r s t q) =
      toTripleR n r s t (cotLiftOverlap n r t a b q) := by
  refine locDerivation_comm_of_eq_on_alg (xCoord n r t) (xCoord n r s * xCoord n r t)
    (cotLift n r a b) (cotLift n r a b) (toTripleR n r s t) (fun p => ?_) q
  have h1 : toTripleR n r s t (algebraMap (ChartRing n r) (OverlapRing n r t) p) =
      algebraMap (ChartRing n r) (TripleRing n r s t) p := IsLocalization.lift_eq _ p
  have h2 : toTripleR n r s t (algebraMap (ChartRing n r) (OverlapRing n r t) (cotLift n r a b p)) =
      algebraMap (ChartRing n r) (TripleRing n r s t) (cotLift n r a b p) :=
    IsLocalization.lift_eq _ _
  rw [h1, h2, locDerivation_algebraMap]

private lemma cotLiftTriple_overlapToTripleMid (n : ℕ) (r s t a b : Fin (n + 1))
    (q : OverlapRing n s t) :
    cotLiftTriple n r s t a b (overlapToTripleMid n r s t q) =
      overlapToTripleMid n r s t (cotLiftOverlap n s t a b q) := by
  refine locDerivation_comm_of_eq_on_alg (xCoord n s t) (xCoord n r s * xCoord n r t)
    (cotLift n s a b) (cotLift n r a b) (overlapToTripleMid n r s t) (fun p => ?_) q
  have h1 : overlapToTripleMid n r s t (algebraMap (ChartRing n s) (OverlapRing n s t) p) =
      toTripleL n r s t (chartToOverlap n r s p) := IsLocalization.lift_eq _ p
  have h2 : overlapToTripleMid n r s t
      (algebraMap (ChartRing n s) (OverlapRing n s t) (cotLift n s a b p)) =
      toTripleL n r s t (chartToOverlap n r s (cotLift n s a b p)) := IsLocalization.lift_eq _ _
  rw [h1, h2]
  change cotLiftTriple n r s t a b (toTripleL n r s t (chartToOverlap n r s p)) = _
  rw [cotLiftTriple_toTripleL, cotLiftOverlap_chartToOverlap]

-- -------------------------------------------------------------------------
-- Twisted extension sheaf ℰ = TwistedSheaf n I hH a b
-- -------------------------------------------------------------------------

/-- Section module on chart `r` of the twisted self-extension of `𝒪_{C_V}` along `D̃_{a,b}`. -/
private structure TwistedSec (n : ℕ) (I : Ideal (HomogPoly n))
    (a b r : Fin (n + 1)) where
  fst : ChartRing n r ⧸ conormalIdeal I r
  snd : ChartRing n r ⧸ conormalIdeal I r

private lemma TwistedSec.ext {n : ℕ} {I : Ideal (HomogPoly n)} {a b r : Fin (n + 1)}
    {x y : TwistedSec n I a b r} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

private noncomputable instance instAddCommGroupTwistedSec (n : ℕ) (I : Ideal (HomogPoly n))
    (a b r : Fin (n + 1)) : AddCommGroup (TwistedSec n I a b r) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  add_assoc x y z := TwistedSec.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0⟩
  zero_add x := TwistedSec.ext (zero_add _) (zero_add _)
  add_zero x := TwistedSec.ext (add_zero _) (add_zero _)
  nsmul k x := ⟨k • x.fst, k • x.snd⟩
  nsmul_zero x := TwistedSec.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ k x := TwistedSec.ext (succ_nsmul _ _) (succ_nsmul _ _)
  neg x := ⟨-x.fst, -x.snd⟩
  zsmul k x := ⟨k • x.fst, k • x.snd⟩
  zsmul_zero' x := TwistedSec.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' k x := TwistedSec.ext
    (by change (↑(k + 1) : ℤ) • x.fst = (↑k : ℤ) • x.fst + x.fst
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by change (↑(k + 1) : ℤ) • x.snd = (↑k : ℤ) • x.snd + x.snd
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' k x := TwistedSec.ext
    (by change (Int.negSucc k) • x.fst = -((↑(k + 1) : ℤ) • x.fst)
        rw [negSucc_zsmul, natCast_zsmul])
    (by change (Int.negSucc k) • x.snd = -((↑(k + 1) : ℤ) • x.snd)
        rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := TwistedSec.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := TwistedSec.ext (add_comm _ _) (add_comm _ _)

private noncomputable instance instModuleTwistedSec (n : ℕ) (I : Ideal (HomogPoly n))
    (a b r : Fin (n + 1)) : Module (ChartRing n r) (TwistedSec n I a b r) where
  smul f x :=
    ⟨Ideal.Quotient.mk (conormalIdeal I r) f * x.fst,
     Ideal.Quotient.mk (conormalIdeal I r) f * x.snd +
       Ideal.Quotient.mk (conormalIdeal I r) (cotLift n r a b f) * x.fst⟩
  one_smul x := by
    refine TwistedSec.ext ?_ ?_
    · change Ideal.Quotient.mk _ 1 * x.fst = x.fst; rw [map_one, one_mul]
    · change Ideal.Quotient.mk _ 1 * x.snd + Ideal.Quotient.mk _ (cotLift n r a b 1) * x.fst = x.snd
      rw [map_one, one_mul, Derivation.map_one_eq_zero, map_zero, zero_mul, add_zero]
  mul_smul f g x := by
    refine TwistedSec.ext ?_ ?_
    · change Ideal.Quotient.mk _ (f * g) * x.fst =
        Ideal.Quotient.mk _ f * (Ideal.Quotient.mk _ g * x.fst)
      rw [map_mul, mul_assoc]
    · change Ideal.Quotient.mk _ (f * g) * x.snd +
          Ideal.Quotient.mk _ (cotLift n r a b (f * g)) * x.fst =
        Ideal.Quotient.mk _ f * (Ideal.Quotient.mk _ g * x.snd +
            Ideal.Quotient.mk _ (cotLift n r a b g) * x.fst) +
          Ideal.Quotient.mk _ (cotLift n r a b f) * (Ideal.Quotient.mk _ g * x.fst)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul]
      ring
  smul_zero f := by
    refine TwistedSec.ext ?_ ?_
    · change Ideal.Quotient.mk _ f * 0 = 0; rw [mul_zero]
    · change Ideal.Quotient.mk _ f * 0 + Ideal.Quotient.mk _ (cotLift n r a b f) * 0 = 0
      simp
  smul_add f x y := by
    refine TwistedSec.ext ?_ ?_
    · change Ideal.Quotient.mk _ f * (x.fst + y.fst) =
        Ideal.Quotient.mk _ f * x.fst + Ideal.Quotient.mk _ f * y.fst
      rw [mul_add]
    · change Ideal.Quotient.mk _ f * (x.snd + y.snd) +
          Ideal.Quotient.mk _ (cotLift n r a b f) * (x.fst + y.fst) =
        (Ideal.Quotient.mk _ f * x.snd + Ideal.Quotient.mk _ (cotLift n r a b f) * x.fst) +
        (Ideal.Quotient.mk _ f * y.snd + Ideal.Quotient.mk _ (cotLift n r a b f) * y.fst)
      ring
  add_smul f g x := by
    refine TwistedSec.ext ?_ ?_
    · change Ideal.Quotient.mk _ (f + g) * x.fst =
        Ideal.Quotient.mk _ f * x.fst + Ideal.Quotient.mk _ g * x.fst
      rw [map_add, add_mul]
    · change Ideal.Quotient.mk _ (f + g) * x.snd +
          Ideal.Quotient.mk _ (cotLift n r a b (f + g)) * x.fst =
        (Ideal.Quotient.mk _ f * x.snd + Ideal.Quotient.mk _ (cotLift n r a b f) * x.fst) +
        (Ideal.Quotient.mk _ g * x.snd + Ideal.Quotient.mk _ (cotLift n r a b g) * x.fst)
      rw [map_add, map_add, map_add]
      ring
  zero_smul x := by
    refine TwistedSec.ext ?_ ?_
    · change Ideal.Quotient.mk _ 0 * x.fst = 0; simp
    · change Ideal.Quotient.mk _ 0 * x.snd + Ideal.Quotient.mk _ (cotLift n r a b 0) * x.fst = 0
      simp

private noncomputable def twistedE1 {n : ℕ} (I : Ideal (HomogPoly n))
    (a b r s : Fin (n + 1)) : OverlapMod n r s (TwistedSec n I a b r) :=
  LocalizedModule.mk ⟨1, 0⟩ 1

private noncomputable def twistedE2 {n : ℕ} (I : Ideal (HomogPoly n))
    (a b r s : Fin (n + 1)) : OverlapMod n r s (TwistedSec n I a b r) :=
  LocalizedModule.mk ⟨0, 1⟩ 1

private noncomputable def pairLoc {n : ℕ} (I : Ideal (HomogPoly n))
    (a b r s : Fin (n + 1)) (q₁ q₂ : OverlapRing n r s) :
    OverlapMod n r s (TwistedSec n I a b r) :=
  q₁ • twistedE1 I a b r s + (q₂ - cotLiftOverlap n r s a b q₁) • twistedE2 I a b r s

private lemma pairLoc_add {n : ℕ} (I : Ideal (HomogPoly n)) (a b r s : Fin (n + 1))
    (q₁ q₂ q₁' q₂' : OverlapRing n r s) :
    pairLoc I a b r s (q₁ + q₁') (q₂ + q₂') =
      pairLoc I a b r s q₁ q₂ + pairLoc I a b r s q₁' q₂' := by
  unfold pairLoc
  rw [map_add, add_smul,
    show q₂ + q₂' - (cotLiftOverlap n r s a b q₁ + cotLiftOverlap n r s a b q₁') =
    (q₂ - cotLiftOverlap n r s a b q₁) + (q₂' - cotLiftOverlap n r s a b q₁') by ring, add_smul]
  abel

private lemma pairLoc_smul {n : ℕ} (I : Ideal (HomogPoly n)) (a b r s : Fin (n + 1))
    (q q₁ q₂ : OverlapRing n r s) :
    q • pairLoc I a b r s q₁ q₂ =
      pairLoc I a b r s (q * q₁) (q * q₂ + cotLiftOverlap n r s a b q * q₁) := by
  unfold pairLoc
  rw [smul_add, smul_smul, smul_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  congr 2
  ring

private lemma pairLoc_algebraMap {n : ℕ} (I : Ideal (HomogPoly n)) (a b r s : Fin (n + 1))
    (p q : ChartRing n r) :
    pairLoc I a b r s (algebraMap _ _ p) (algebraMap _ _ q) =
      LocalizedModule.mk
        ⟨Ideal.Quotient.mk (conormalIdeal I r) p, Ideal.Quotient.mk (conormalIdeal I r) q⟩ 1 := by
  unfold pairLoc twistedE1 twistedE2
  rw [cotLiftOverlap, locDerivation_algebraMap, ← map_sub]
  have h1 : algebraMap (ChartRing n r) (OverlapRing n r s) p •
      LocalizedModule.mk (S := Submonoid.powers (xCoord n r s))
        (⟨1, 0⟩ : TwistedSec n I a b r) 1 =
      LocalizedModule.mk (p • (⟨1, 0⟩ : TwistedSec n I a b r)) 1 := by
    rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n r s)) (S := OverlapRing n r s) p,
      ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, mul_one]
  have h2 : algebraMap (ChartRing n r) (OverlapRing n r s) (q - cotLift n r a b p) •
      LocalizedModule.mk (S := Submonoid.powers (xCoord n r s))
        (⟨0, 1⟩ : TwistedSec n I a b r) 1 =
      LocalizedModule.mk ((q - cotLift n r a b p) • (⟨0, 1⟩ : TwistedSec n I a b r)) 1 := by
    rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n r s)) (S := OverlapRing n r s),
      ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, mul_one]
  rw [h1, h2, LocalizedModule.mk_add_mk, mul_one, one_smul, one_smul]
  congr 1
  refine TwistedSec.ext ?_ ?_
  · change Ideal.Quotient.mk _ p * 1 + Ideal.Quotient.mk _ (q - cotLift n r a b p) * 0 = _
    simp
  · change (Ideal.Quotient.mk _ p * 0 + Ideal.Quotient.mk _ (cotLift n r a b p) * 1) +
      (Ideal.Quotient.mk _ (q - cotLift n r a b p) * 1 +
        Ideal.Quotient.mk _ (cotLift n r a b (q - cotLift n r a b p)) * 0) = _
    simp [map_sub]

private lemma pairLoc_eq_zero_of_mem_left {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s : Fin (n + 1)) {p : ChartRing n s}
    (hp : p ∈ conormalIdeal I s) :
    pairLoc I a b r s (chartToOverlap n r s p) 0 = 0 := by
  rcases exists_mk'_pow r s (chartToOverlap n r s p) with ⟨m, k, hm⟩
  have hxm : xCoord n r s * m ∈ conormalIdeal I r :=
    chartToOverlap_mem_conormalIdeal hH r s hp hm
  have hsp : IsLocalization.mk' (OverlapRing n r s) m (powMem n r s k) *
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ k) =
      algebraMap (ChartRing n r) (OverlapRing n r s) m :=
    IsLocalization.mk'_spec (S := OverlapRing n r s) m (powMem n r s k)
  have hmul : algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ (k + 2)) •
      pairLoc I a b r s (chartToOverlap n r s p) 0 = 0 := by
    rw [pairLoc_smul, mul_zero, zero_add]
    have hq : algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ (k + 2)) *
        chartToOverlap n r s p =
        algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ 2 * m) := by
      rw [hm, show k + 2 = 2 + k by omega, pow_add, map_mul, mul_assoc,
        mul_comm (algebraMap _ _ (xCoord n r s ^ k)), hsp, ← map_mul]
    have hD : cotLiftOverlap n r s a b
        (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ (k + 2))) *
        chartToOverlap n r s p =
        algebraMap (ChartRing n r) (OverlapRing n r s)
          (((k + 2 : ℕ) : ChartRing n r) * cotLift n r a b (xCoord n r s) *
            (xCoord n r s * m)) := by
      rw [cotLiftOverlap, locDerivation_algebraMap, deriv_pow_eq,
        show k + 2 - 1 = k + 1 by omega, pow_succ, hm, map_mul, map_mul, map_mul]
      calc
        algebraMap _ _ ((k + 2 : ℕ) : ChartRing n r) *
            (algebraMap _ _ (xCoord n r s ^ k) * algebraMap _ _ (xCoord n r s)) *
            algebraMap _ _ (cotLift n r a b (xCoord n r s)) *
            IsLocalization.mk' (OverlapRing n r s) m (powMem n r s k)
            = algebraMap _ _ ((k + 2 : ℕ) : ChartRing n r) *
              algebraMap _ _ (cotLift n r a b (xCoord n r s)) *
              algebraMap _ _ (xCoord n r s) *
              (IsLocalization.mk' (OverlapRing n r s) m (powMem n r s k) *
                algebraMap _ _ (xCoord n r s ^ k)) := by ring
        _ = algebraMap _ _ ((k + 2 : ℕ) : ChartRing n r) *
              algebraMap _ _ (cotLift n r a b (xCoord n r s)) *
              algebraMap _ _ (xCoord n r s) * algebraMap _ _ m := by rw [hsp]
        _ = algebraMap _ _ (((k + 2 : ℕ) : ChartRing n r) * cotLift n r a b (xCoord n r s) *
              (xCoord n r s * m)) := by simp only [map_mul]; ring
    rw [hq, hD, pairLoc_algebraMap]
    have h1 : Ideal.Quotient.mk (conormalIdeal I r) (xCoord n r s ^ 2 * m) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, sq, mul_assoc]
      exact Ideal.mul_mem_left _ _ hxm
    have h2 : Ideal.Quotient.mk (conormalIdeal I r)
        (((k + 2 : ℕ) : ChartRing n r) * cotLift n r a b (xCoord n r s) *
          (xCoord n r s * m)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ hxm
    rw [h1, h2]
    exact LocalizedModule.zero_mk 1
  have hu : IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ (k + 2) *
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ (k + 2)) = 1 := by
    rw [map_pow, ← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
  calc
    pairLoc I a b r s (chartToOverlap n r s p) 0
        = (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ (k + 2) *
            algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ (k + 2))) •
          pairLoc I a b r s (chartToOverlap n r s p) 0 := by rw [hu, one_smul]
    _ = IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ (k + 2) •
          (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ (k + 2)) •
            pairLoc I a b r s (chartToOverlap n r s p) 0) := by rw [mul_smul]
    _ = 0 := by rw [hmul, smul_zero]

private lemma pairLoc_eq_zero_of_mem_right {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s : Fin (n + 1)) {q : ChartRing n s}
    (hq : q ∈ conormalIdeal I s) :
    pairLoc I a b r s 0 (chartToOverlap n r s q) = 0 := by
  rcases exists_mk'_pow r s (chartToOverlap n r s q) with ⟨m, k, hm⟩
  have hxm : xCoord n r s * m ∈ conormalIdeal I r :=
    chartToOverlap_mem_conormalIdeal hH r s hq hm
  have hsp : IsLocalization.mk' (OverlapRing n r s) m (powMem n r s k) *
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ k) =
      algebraMap (ChartRing n r) (OverlapRing n r s) m :=
    IsLocalization.mk'_spec (S := OverlapRing n r s) m (powMem n r s k)
  have hmul : algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ (k + 1)) •
      pairLoc I a b r s 0 (chartToOverlap n r s q) = 0 := by
    rw [pairLoc_smul, mul_zero, mul_zero, add_zero]
    have hq' : algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ (k + 1)) *
        chartToOverlap n r s q =
        algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s * m) := by
      rw [hm, pow_succ', map_mul, mul_assoc, mul_comm (algebraMap _ _ (xCoord n r s ^ k)),
        hsp, ← map_mul]
    rw [hq', ← map_zero (algebraMap (ChartRing n r) (OverlapRing n r s)), pairLoc_algebraMap]
    have h2 : Ideal.Quotient.mk (conormalIdeal I r) (xCoord n r s * m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hxm
    rw [map_zero, h2]
    exact LocalizedModule.zero_mk 1
  have hu : IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ (k + 1) *
      algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ (k + 1)) = 1 := by
    rw [map_pow, ← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
  calc
    pairLoc I a b r s 0 (chartToOverlap n r s q)
        = (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ (k + 1) *
            algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ (k + 1))) •
          pairLoc I a b r s 0 (chartToOverlap n r s q) := by rw [hu, one_smul]
    _ = IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ (k + 1) •
          (algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ (k + 1)) •
            pairLoc I a b r s 0 (chartToOverlap n r s q)) := by rw [mul_smul]
    _ = 0 := by rw [hmul, smul_zero]

private noncomputable def twistedToLoc {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s : Fin (n + 1))
    (x : TwistedSec n I a b s) : OverlapMod n r s (TwistedSec n I a b r) :=
  Quotient.lift (fun p => pairLoc I a b r s (chartToOverlap n r s p) 0)
    (fun p₁ p₂ hrel => by
      have hmem : p₁ - p₂ ∈ conormalIdeal I s := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact Quotient.sound hrel
      have hz := pairLoc_eq_zero_of_mem_left hH a b r s hmem
      have hsplit : pairLoc I a b r s (chartToOverlap n r s (p₁ - p₂)) 0 +
          pairLoc I a b r s (chartToOverlap n r s p₂) 0 =
          pairLoc I a b r s (chartToOverlap n r s p₁) 0 := by
        rw [← pairLoc_add, ← map_add, sub_add_cancel, zero_add]
      rw [hz, zero_add] at hsplit; exact hsplit.symm) x.fst +
  Quotient.lift (fun q => pairLoc I a b r s 0 (chartToOverlap n r s q))
    (fun q₁ q₂ hrel => by
      have hmem : q₁ - q₂ ∈ conormalIdeal I s := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact Quotient.sound hrel
      have hz := pairLoc_eq_zero_of_mem_right hH a b r s hmem
      have hsplit : pairLoc I a b r s 0 (chartToOverlap n r s (q₁ - q₂)) +
          pairLoc I a b r s 0 (chartToOverlap n r s q₂) =
          pairLoc I a b r s 0 (chartToOverlap n r s q₁) := by
        rw [← pairLoc_add, ← map_add, sub_add_cancel, zero_add]
      rw [hz, zero_add] at hsplit; exact hsplit.symm) x.snd

private lemma twistedToLoc_mk {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s : Fin (n + 1)) (p q : ChartRing n s) :
    twistedToLoc hH a b r s
        ⟨Ideal.Quotient.mk (conormalIdeal I s) p, Ideal.Quotient.mk (conormalIdeal I s) q⟩ =
      pairLoc I a b r s (chartToOverlap n r s p) (chartToOverlap n r s q) := by
  change pairLoc I a b r s (chartToOverlap n r s p) 0 +
      pairLoc I a b r s 0 (chartToOverlap n r s q) = _
  rw [← pairLoc_add, add_zero, zero_add]

private lemma twistedToLoc_add {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s : Fin (n + 1))
    (x y : TwistedSec n I a b s) :
    twistedToLoc hH a b r s (x + y) =
      twistedToLoc hH a b r s x + twistedToLoc hH a b r s y := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  rcases Ideal.Quotient.mk_surjective x1 with ⟨p1, rfl⟩
  rcases Ideal.Quotient.mk_surjective x2 with ⟨q1, rfl⟩
  rcases Ideal.Quotient.mk_surjective y1 with ⟨p2, rfl⟩
  rcases Ideal.Quotient.mk_surjective y2 with ⟨q2, rfl⟩
  change twistedToLoc hH a b r s
      ⟨Ideal.Quotient.mk _ (p1 + p2), Ideal.Quotient.mk _ (q1 + q2)⟩ = _
  rw [twistedToLoc_mk, twistedToLoc_mk, twistedToLoc_mk, map_add, map_add, pairLoc_add]

private lemma twistedToLoc_smul {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s : Fin (n + 1))
    (f : ChartRing n s) (x : TwistedSec n I a b s) :
    twistedToLoc hH a b r s (f • x) =
      chartToOverlap n r s f • twistedToLoc hH a b r s x := by
  rcases x with ⟨x1, x2⟩
  rcases Ideal.Quotient.mk_surjective x1 with ⟨p, rfl⟩
  rcases Ideal.Quotient.mk_surjective x2 with ⟨q, rfl⟩
  change twistedToLoc hH a b r s
      ⟨Ideal.Quotient.mk _ (f * p), Ideal.Quotient.mk _ (f * q + cotLift n s a b f * p)⟩ = _
  rw [twistedToLoc_mk, twistedToLoc_mk, pairLoc_smul, map_mul, map_add, map_mul, map_mul,
    cotLiftOverlap_chartToOverlap]

private noncomputable def twistedGlueFun {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s : Fin (n + 1))
    (m : OverlapMod n s r (TwistedSec n I a b s)) :
    OverlapMod n r s (TwistedSec n I a b r) :=
  LocalizedModule.liftOn m
    (fun p => overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 p.2) •
      twistedToLoc hH a b r s p.1)
    (fun ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ hrel => by
      rcases hrel with ⟨v, hv⟩
      have h1 : twistedToLoc hH a b r s (v.1 • u₂.1 • x₁) =
          twistedToLoc hH a b r s (v.1 • u₁.1 • x₂) :=
        congrArg (twistedToLoc hH a b r s) hv
      simp only [twistedToLoc_smul] at h1
      have hv_inv := overlapHom_mk'_one_mul n r s v
      have hu1_inv := overlapHom_mk'_one_mul n r s u₁
      have hu2_inv := overlapHom_mk'_one_mul n r s u₂
      let qv := overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 v)
      let q1 := overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₁)
      let q2 := overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₂)
      let cv := chartToOverlap n r s v.1
      let c1 := chartToOverlap n r s u₁.1
      let c2 := chartToOverlap n r s u₂.1
      calc
        q1 • twistedToLoc hH a b r s x₁
            = (qv * cv) • ((q2 * c2) • (q1 • twistedToLoc hH a b r s x₁)) := by
              rw [hv_inv, hu2_inv, one_smul, one_smul]
        _ = (qv * q2 * q1) • (cv • (c2 • twistedToLoc hH a b r s x₁)) := by
              simp only [smul_smul]; congr 1; ring
        _ = (qv * q2 * q1) • (cv • (c1 • twistedToLoc hH a b r s x₂)) := by rw [h1]
        _ = (qv * cv) • ((q1 * c1) • (q2 • twistedToLoc hH a b r s x₂)) := by
              simp only [smul_smul]; congr 1; ring
        _ = q2 • twistedToLoc hH a b r s x₂ := by
              rw [hv_inv, hu1_inv, one_smul, one_smul])

private noncomputable def twistedGlueMap {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s : Fin (n + 1)) :
    OverlapMod n s r (TwistedSec n I a b s) →ₛₗ[overlapHom n r s]
      OverlapMod n r s (TwistedSec n I a b r) where
  toFun := twistedGlueFun hH a b r s
  map_add' m₁ m₂ := by
    induction m₁ using LocalizedModule.induction_on with
    | h x₁ u₁ =>
      induction m₂ using LocalizedModule.induction_on with
      | h x₂ u₂ =>
        rw [LocalizedModule.mk_add_mk]
        change overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 (u₁ * u₂)) •
            twistedToLoc hH a b r s (u₂.1 • x₁ + u₁.1 • x₂) =
          overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₁) •
            twistedToLoc hH a b r s x₁ +
          overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₂) •
            twistedToLoc hH a b r s x₂
        rw [twistedToLoc_add, twistedToLoc_smul, twistedToLoc_smul, smul_add,
          smul_smul, smul_smul]
        have hmul : IsLocalization.mk' (OverlapRing n s r) 1 (u₁ * u₂) =
            IsLocalization.mk' (OverlapRing n s r) 1 u₁ *
              IsLocalization.mk' (OverlapRing n s r) 1 u₂ := by
          rw [← IsLocalization.mk'_mul, one_mul]
        have hu1 := overlapHom_mk'_one_mul n r s u₁
        have hu2 := overlapHom_mk'_one_mul n r s u₂
        rw [hmul, map_mul]
        have hL : overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₁) *
            overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₂) *
            chartToOverlap n r s u₂.1 =
            overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₁) := by
          rw [mul_assoc, hu2, mul_one]
        have hR : overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₁) *
            overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₂) *
            chartToOverlap n r s u₁.1 =
            overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₂) := by
          rw [mul_comm (overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u₁)),
            mul_assoc, hu1, mul_one]
        rw [hL, hR]
  map_smul' q m := by
    induction q using Localization.induction_on with
    | H p =>
      rcases p with ⟨c, v⟩
      induction m using LocalizedModule.induction_on with
      | h x u =>
        change twistedGlueFun hH a b r s (Localization.mk c v • LocalizedModule.mk x u) =
          overlapHom n r s (Localization.mk c v) •
            twistedGlueFun hH a b r s (LocalizedModule.mk x u)
        rw [LocalizedModule.mk_smul_mk]
        change overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 (v * u)) •
            twistedToLoc hH a b r s (c • x) =
          overlapHom n r s (Localization.mk c v) •
            (overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u) •
              twistedToLoc hH a b r s x)
        rw [twistedToLoc_smul, smul_smul, smul_smul, ← overlapHom_algebraMap,
          ← map_mul, ← map_mul, Localization.mk_eq_mk']
        congr 2
        rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n s r))
            (S := OverlapRing n s r) c, ← IsLocalization.mk'_mul, ← IsLocalization.mk'_mul,
          one_mul, mul_one, mul_one]

private lemma twistedGlueMap_e1 {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s : Fin (n + 1)) :
    twistedGlueMap hH a b r s (twistedE1 I a b s r) = twistedE1 I a b r s := by
  change overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 1) •
      twistedToLoc hH a b r s ⟨Ideal.Quotient.mk _ 1, Ideal.Quotient.mk _ 0⟩ = _
  rw [IsLocalization.mk'_one, map_one, map_one, one_smul, twistedToLoc_mk, map_one, map_zero]
  unfold pairLoc
  rw [Derivation.map_one_eq_zero, sub_zero, zero_smul, add_zero, one_smul]

private lemma twistedGlueMap_e2 {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s : Fin (n + 1)) :
    twistedGlueMap hH a b r s (twistedE2 I a b s r) = twistedE2 I a b r s := by
  change overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 1) •
      twistedToLoc hH a b r s ⟨Ideal.Quotient.mk _ 0, Ideal.Quotient.mk _ 1⟩ = _
  rw [IsLocalization.mk'_one, map_one, map_one, one_smul, twistedToLoc_mk, map_one, map_zero]
  unfold pairLoc
  rw [map_zero, sub_zero, zero_smul, zero_add, one_smul]

private lemma twistedGlueMap_pairLoc {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s : Fin (n + 1))
    (q₁ q₂ : OverlapRing n s r) :
    twistedGlueMap hH a b r s (pairLoc I a b s r q₁ q₂) =
      pairLoc I a b r s (overlapHom n r s q₁) (overlapHom n r s q₂) := by
  unfold pairLoc
  rw [map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, twistedGlueMap_e1, twistedGlueMap_e2,
    map_sub, cotLiftOverlap_overlapHom]

/-- Triple-overlap localization module for `TwistedSec` on chart `r`. -/
private abbrev TwistedTripleMod (n : ℕ) (I : Ideal (HomogPoly n)) (a b r s t : Fin (n + 1)) :=
  LocalizedModule (Submonoid.powers (xCoord n r s * xCoord n r t)) (TwistedSec n I a b r)

private noncomputable def mkTriple {n : ℕ} {I : Ideal (HomogPoly n)}
    {a b r s t : Fin (n + 1)} (x : TwistedSec n I a b r) :
    TwistedTripleMod n I a b r s t :=
  LocalizedModule.mk (S := Submonoid.powers (xCoord n r s * xCoord n r t)) x 1

private lemma smul_mkTriple {n : ℕ} {I : Ideal (HomogPoly n)} {a b r s t : Fin (n + 1)}
    (c : ChartRing n r) (x : TwistedSec n I a b r) :
    algebraMap (ChartRing n r) (TripleRing n r s t) c • mkTriple (s := s) (t := t) x =
      mkTriple (s := s) (t := t) (c • x) := by
  unfold mkTriple
  rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n r s * xCoord n r t))
      (S := TripleRing n r s t) c,
    ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, mul_one]

private noncomputable def pairTriple {n : ℕ} (I : Ideal (HomogPoly n))
    (a b r s t : Fin (n + 1)) (q₁ q₂ : TripleRing n r s t) :
    TwistedTripleMod n I a b r s t :=
  q₁ • mkTriple (s := s) (t := t) (⟨1, 0⟩ : TwistedSec n I a b r) +
    (q₂ - cotLiftTriple n r s t a b q₁) • mkTriple (s := s) (t := t) (⟨0, 1⟩ : TwistedSec n I a b r)

private lemma pairTriple_smul {n : ℕ} (I : Ideal (HomogPoly n)) (a b r s t : Fin (n + 1))
    (q q₁ q₂ : TripleRing n r s t) :
    q • pairTriple I a b r s t q₁ q₂ =
      pairTriple I a b r s t (q * q₁) (q * q₂ + cotLiftTriple n r s t a b q * q₁) := by
  unfold pairTriple
  rw [smul_add, smul_smul, smul_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  congr 2; ring

private lemma pairTriple_algebraMap {n : ℕ} (I : Ideal (HomogPoly n)) (a b r s t : Fin (n + 1))
    (p q : ChartRing n r) :
    pairTriple I a b r s t (algebraMap _ _ p) (algebraMap _ _ q) =
      mkTriple (s := s) (t := t)
        ⟨Ideal.Quotient.mk (conormalIdeal I r) p, Ideal.Quotient.mk (conormalIdeal I r) q⟩ := by
  unfold pairTriple
  rw [cotLiftTriple, locDerivation_algebraMap, ← map_sub, smul_mkTriple, smul_mkTriple]
  unfold mkTriple
  rw [LocalizedModule.mk_add_mk, mul_one, one_smul, one_smul]
  congr 1
  refine TwistedSec.ext ?_ ?_
  · change Ideal.Quotient.mk _ p * 1 + Ideal.Quotient.mk _ (q - cotLift n r a b p) * 0 = _
    simp
  · change (Ideal.Quotient.mk _ p * 0 + Ideal.Quotient.mk _ (cotLift n r a b p) * 1) +
      (Ideal.Quotient.mk _ (q - cotLift n r a b p) * 1 +
        Ideal.Quotient.mk _ (cotLift n r a b (q - cotLift n r a b p)) * 0) = _
    simp [map_sub]

/-- Generic localization-extension map into `TwistedTripleMod n I a b r s t`. -/
private noncomputable def toTripleModGen {n : ℕ} (I : Ideal (HomogPoly n))
    (a b r s t u : Fin (n + 1)) (φ : OverlapRing n r u →+* TripleRing n r s t)
    (hφ : ∀ c : ChartRing n r, φ (algebraMap (ChartRing n r) (OverlapRing n r u) c) =
      algebraMap (ChartRing n r) (TripleRing n r s t) c) :
    OverlapMod n r u (TwistedSec n I a b r) →ₛₗ[φ] TwistedTripleMod n I a b r s t :=
  have hu : ∀ v : Submonoid.powers (xCoord n r u),
      φ (IsLocalization.mk' (OverlapRing n r u) 1 v) *
        algebraMap (ChartRing n r) (TripleRing n r s t) v.1 = 1 := by
    intro v
    rw [← hφ v.1, ← map_mul, IsLocalization.mk'_spec (S := OverlapRing n r u) 1 v,
      map_one, map_one]
  let toM : OverlapMod n r u (TwistedSec n I a b r) → TwistedTripleMod n I a b r s t :=
    fun m => LocalizedModule.liftOn m
      (fun p => φ (IsLocalization.mk' (OverlapRing n r u) 1 p.2) •
        mkTriple (s := s) (t := t) p.1)
      (fun ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ hrel => by
        rcases hrel with ⟨w, hw⟩
        have hw' : w.1 • v₂.1 • x₁ = w.1 • v₁.1 • x₂ := hw
        have h1 : algebraMap (ChartRing n r) (TripleRing n r s t) w.1 •
            algebraMap (ChartRing n r) (TripleRing n r s t) v₂.1 • mkTriple (s := s) (t := t) x₁ =
            algebraMap (ChartRing n r) (TripleRing n r s t) w.1 •
            algebraMap (ChartRing n r) (TripleRing n r s t) v₁.1 •
              mkTriple (s := s) (t := t) x₂ := by
          rw [smul_mkTriple, smul_mkTriple, smul_mkTriple, smul_mkTriple, hw']
        let qw := φ (IsLocalization.mk' (OverlapRing n r u) 1 w)
        let q1 := φ (IsLocalization.mk' (OverlapRing n r u) 1 v₁)
        let q2 := φ (IsLocalization.mk' (OverlapRing n r u) 1 v₂)
        let aw := algebraMap (ChartRing n r) (TripleRing n r s t) w.1
        let a1 := algebraMap (ChartRing n r) (TripleRing n r s t) v₁.1
        let a2 := algebraMap (ChartRing n r) (TripleRing n r s t) v₂.1
        calc
          q1 • mkTriple (s := s) (t := t) x₁
              = (qw * aw) • ((q2 * a2) • (q1 • mkTriple (s := s) (t := t) x₁)) := by
                rw [hu w, hu v₂, one_smul, one_smul]
          _ = (qw * q2 * q1) • (aw • a2 • mkTriple (s := s) (t := t) x₁) := by
                simp only [smul_smul]; apply congrArg (· • mkTriple (s := s) (t := t) x₁); ring
          _ = (qw * q2 * q1) • (aw • a1 • mkTriple (s := s) (t := t) x₂) := by rw [h1]
          _ = (qw * aw) • ((q1 * a1) • (q2 • mkTriple (s := s) (t := t) x₂)) := by
                simp only [smul_smul]; apply congrArg (· • mkTriple (s := s) (t := t) x₂); ring
          _ = q2 • mkTriple (s := s) (t := t) x₂ := by
                rw [hu w, hu v₁, one_smul, one_smul])
  { toFun := toM
    map_add' := fun m₁ m₂ => by
      induction m₁ using LocalizedModule.induction_on with
      | h x₁ v₁ =>
        induction m₂ using LocalizedModule.induction_on with
        | h x₂ v₂ =>
          rw [LocalizedModule.mk_add_mk]
          change φ (IsLocalization.mk' (OverlapRing n r u) 1 (v₁ * v₂)) •
              mkTriple (s := s) (t := t) (v₂.1 • x₁ + v₁.1 • x₂) =
            φ (IsLocalization.mk' (OverlapRing n r u) 1 v₁) • mkTriple (s := s) (t := t) x₁ +
            φ (IsLocalization.mk' (OverlapRing n r u) 1 v₂) • mkTriple (s := s) (t := t) x₂
          have hadd : mkTriple (s := s) (t := t) (v₂.1 • x₁ + v₁.1 • x₂) =
              algebraMap (ChartRing n r) (TripleRing n r s t) v₂.1 • mkTriple (s := s) (t := t) x₁ +
                algebraMap (ChartRing n r) (TripleRing n r s t) v₁.1 •
              mkTriple (s := s) (t := t) x₂ := by
            rw [smul_mkTriple, smul_mkTriple]; unfold mkTriple
            rw [LocalizedModule.mk_add_mk, mul_one, one_smul, one_smul]
          have hmul : IsLocalization.mk' (OverlapRing n r u) 1 (v₁ * v₂) =
              IsLocalization.mk' (OverlapRing n r u) 1 v₁ *
                IsLocalization.mk' (OverlapRing n r u) 1 v₂ := by
            rw [← IsLocalization.mk'_mul, one_mul]
          rw [hadd, smul_add, smul_smul, smul_smul, hmul, map_mul]
          have hL : φ (IsLocalization.mk' (OverlapRing n r u) 1 v₁) *
              φ (IsLocalization.mk' (OverlapRing n r u) 1 v₂) * algebraMap _ _ v₂.1 =
              φ (IsLocalization.mk' (OverlapRing n r u) 1 v₁) := by rw [mul_assoc, hu v₂, mul_one]
          have hR : φ (IsLocalization.mk' (OverlapRing n r u) 1 v₁) *
              φ (IsLocalization.mk' (OverlapRing n r u) 1 v₂) * algebraMap _ _ v₁.1 =
              φ (IsLocalization.mk' (OverlapRing n r u) 1 v₂) := by
            rw [mul_comm (φ (IsLocalization.mk' (OverlapRing n r u) 1 v₁)),
              mul_assoc, hu v₁, mul_one]
          rw [hL, hR]
    map_smul' := fun q m => by
      induction q using Localization.induction_on with
      | H p =>
        rcases p with ⟨c, w⟩
        induction m using LocalizedModule.induction_on with
        | h x v =>
          change toM (Localization.mk c w • LocalizedModule.mk x v) =
            φ (Localization.mk c w) • toM (LocalizedModule.mk x v)
          rw [LocalizedModule.mk_smul_mk]
          change φ (IsLocalization.mk' (OverlapRing n r u) 1 (w * v)) •
              mkTriple (s := s) (t := t) (c • x) =
            φ (Localization.mk c w) •
              (φ (IsLocalization.mk' (OverlapRing n r u) 1 v) • mkTriple (s := s) (t := t) x)
          rw [← smul_mkTriple, smul_smul, smul_smul, ← hφ c, ← map_mul, ← map_mul,
            Localization.mk_eq_mk']
          congr 2
          rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n r u))
              (S := OverlapRing n r u) c, ← IsLocalization.mk'_mul, ← IsLocalization.mk'_mul,
            one_mul, mul_one, mul_one] }

private noncomputable def toTripleModL {n : ℕ} (I : Ideal (HomogPoly n))
    (a b r s t : Fin (n + 1)) :
    OverlapMod n r s (TwistedSec n I a b r) →ₛₗ[toTripleL n r s t]
      TwistedTripleMod n I a b r s t :=
  toTripleModGen I a b r s t s (toTripleL n r s t) (fun c => IsLocalization.lift_eq _ c)

private noncomputable def toTripleModR {n : ℕ} (I : Ideal (HomogPoly n))
    (a b r s t : Fin (n + 1)) :
    OverlapMod n r t (TwistedSec n I a b r) →ₛₗ[toTripleR n r s t]
      TwistedTripleMod n I a b r s t :=
  toTripleModGen I a b r s t t (toTripleR n r s t) (fun c => IsLocalization.lift_eq _ c)

private lemma toTripleModGen_mk_one {n : ℕ} (I : Ideal (HomogPoly n))
    (a b r s t u : Fin (n + 1)) (φ : OverlapRing n r u →+* TripleRing n r s t)
    (hφ : ∀ c : ChartRing n r, φ (algebraMap (ChartRing n r) (OverlapRing n r u) c) =
      algebraMap (ChartRing n r) (TripleRing n r s t) c) (x : TwistedSec n I a b r) :
    toTripleModGen I a b r s t u φ hφ (LocalizedModule.mk x 1) = mkTriple (s := s) (t := t) x := by
  change φ (IsLocalization.mk' (OverlapRing n r u) 1 1) • mkTriple (s := s) (t := t) x = _
  rw [IsLocalization.mk'_one (M := Submonoid.powers (xCoord n r u)) (S := OverlapRing n r u),
    map_one, map_one, one_smul]

private lemma toTripleModL_pairLoc {n : ℕ} (I : Ideal (HomogPoly n)) (a b r s t : Fin (n + 1))
    (q₁ q₂ : OverlapRing n r s) :
    toTripleModL I a b r s t (pairLoc I a b r s q₁ q₂) =
      pairTriple I a b r s t (toTripleL n r s t q₁) (toTripleL n r s t q₂) := by
  unfold pairLoc pairTriple toTripleModL twistedE1 twistedE2
  rw [map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, map_sub, cotLiftTriple_toTripleL]
  exact congrArg₂ (· + ·)
    (congrArg (toTripleL n r s t q₁ • ·)
      (toTripleModGen_mk_one I a b r s t s (toTripleL n r s t) _ ⟨1, 0⟩))
    (congrArg ((toTripleL n r s t q₂ - toTripleL n r s t (cotLiftOverlap n r s a b q₁)) • ·)
      (toTripleModGen_mk_one I a b r s t s (toTripleL n r s t) _ ⟨0, 1⟩))

private lemma toTripleModR_pairLoc {n : ℕ} (I : Ideal (HomogPoly n)) (a b r s t : Fin (n + 1))
    (q₁ q₂ : OverlapRing n r t) :
    toTripleModR I a b r s t (pairLoc I a b r t q₁ q₂) =
      pairTriple I a b r s t (toTripleR n r s t q₁) (toTripleR n r s t q₂) := by
  unfold pairLoc pairTriple toTripleModR twistedE1 twistedE2
  rw [map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, map_sub, cotLiftTriple_toTripleR]
  exact congrArg₂ (· + ·)
    (congrArg (toTripleR n r s t q₁ • ·)
      (toTripleModGen_mk_one I a b r s t t (toTripleR n r s t) _ ⟨1, 0⟩))
    (congrArg ((toTripleR n r s t q₂ - toTripleR n r s t (cotLiftOverlap n r t a b q₁)) • ·)
      (toTripleModGen_mk_one I a b r s t t (toTripleR n r s t) _ ⟨0, 1⟩))

private lemma twistedSheaf_glue_cocycle {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) (a b r s t : Fin (n + 1))
    (m : TwistedSec n I a b t) (m' : TwistedSec n I a b s) (m₁ m₂ : TwistedSec n I a b r)
    (e₁ e₂ e₃ : ℕ)
    (h1 : twistedGlueMap hH a b s t (LocalizedModule.mk m 1) =
        LocalizedModule.mk m' (powMem n s t e₁))
    (h2 : twistedGlueMap hH a b r s (LocalizedModule.mk m' 1) =
        LocalizedModule.mk m₁ (powMem n r s e₂))
    (h3 : twistedGlueMap hH a b r t (LocalizedModule.mk m 1) =
        LocalizedModule.mk m₂ (powMem n r t e₃)) :
    ∃ N : ℕ,
      (xCoord n r s * xCoord n r t) ^ N • xCoord n r t ^ e₃ • xCoord n r s ^ e₁ • m₁ =
        (xCoord n r s * xCoord n r t) ^ N • xCoord n r s ^ e₂ • xCoord n r t ^ e₁ • m₂ := by
  rcases m with ⟨mf, ms⟩; rcases m' with ⟨m'f, m's⟩
  rcases Ideal.Quotient.mk_surjective mf with ⟨p, rfl⟩
  rcases Ideal.Quotient.mk_surjective ms with ⟨q, rfl⟩
  rcases Ideal.Quotient.mk_surjective m'f with ⟨p', rfl⟩
  rcases Ideal.Quotient.mk_surjective m's with ⟨q', rfl⟩
  have h1' : algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ e₁) •
      pairLoc I a b s t (chartToOverlap n s t p) (chartToOverlap n s t q) =
      pairLoc I a b s t (algebraMap _ _ p') (algebraMap _ _ q') := by
    have h1a : pairLoc I a b s t (chartToOverlap n s t p) (chartToOverlap n s t q) =
        LocalizedModule.mk
          ⟨Ideal.Quotient.mk (conormalIdeal I s) p', Ideal.Quotient.mk (conormalIdeal I s) q'⟩
          (powMem n s t e₁) := by
      rw [← h1]
      change _ = overlapHom n s t (IsLocalization.mk' (OverlapRing n t s) 1 1) •
        twistedToLoc hH a b s t _
      rw [IsLocalization.mk'_one, map_one, map_one, one_smul, twistedToLoc_mk]
    rw [h1a, pairLoc_algebraMap]
    rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n s t)) (S := OverlapRing n s t),
      ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul]
    rfl
  have h1_mid :
      overlapToTripleMid n r s t (algebraMap _ _ (xCoord n s t ^ e₁)) •
        pairTriple I a b r s t
          (overlapToTripleMid n r s t (chartToOverlap n s t p))
          (overlapToTripleMid n r s t (chartToOverlap n s t q)) =
      pairTriple I a b r s t
        (toTripleL n r s t (chartToOverlap n r s p'))
        (toTripleL n r s t (chartToOverlap n r s q')) := by
    rcases exists_mk'_pow s t (chartToOverlap n s t p) with ⟨f₁, k₁, hf₁⟩
    rcases exists_mk'_pow s t (chartToOverlap n s t q) with ⟨f₂, k₂, hf₂⟩
    have hsp1 : IsLocalization.mk' (OverlapRing n s t) f₁ (powMem n s t k₁) *
        algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ k₁) =
        algebraMap (ChartRing n s) (OverlapRing n s t) f₁ :=
      IsLocalization.mk'_spec (S := OverlapRing n s t) f₁ (powMem n s t k₁)
    have hsp2 : IsLocalization.mk' (OverlapRing n s t) f₂ (powMem n s t k₂) *
        algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ k₂) =
        algebraMap (ChartRing n s) (OverlapRing n s t) f₂ :=
      IsLocalization.mk'_spec (S := OverlapRing n s t) f₂ (powMem n s t k₂)
    set K := k₁ + k₂ + 1
    have h1_alg := congrArg
      (algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ K) • ·) h1'
    rw [smul_smul, ← map_mul, ← pow_add, pairLoc_smul, pairLoc_smul] at h1_alg
    have hL1 : algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ (K + e₁)) *
        chartToOverlap n s t p =
        algebraMap _ _ (xCoord n s t ^ (k₂ + 1 + e₁) * f₁) := by
      rw [hf₁, show K + e₁ = (k₂ + 1 + e₁) + k₁ by omega, pow_add, map_mul, mul_assoc,
        mul_comm (algebraMap _ _ (xCoord n s t ^ k₁)), hsp1, ← map_mul]
    have hL2 : algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ (K + e₁)) *
        chartToOverlap n s t q +
        cotLiftOverlap n s t a b (algebraMap _ _ (xCoord n s t ^ (K + e₁))) *
          chartToOverlap n s t p =
        algebraMap _ _ (xCoord n s t ^ (k₁ + 1 + e₁) * f₂ +
          ((K + e₁ : ℕ) : ChartRing n s) * cotLift n s a b (xCoord n s t) *
            (xCoord n s t ^ (k₂ + e₁) * f₁)) := by
      have hterm1 : algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ (K + e₁)) *
          chartToOverlap n s t q = algebraMap _ _ (xCoord n s t ^ (k₁ + 1 + e₁) * f₂) := by
        rw [hf₂, show K + e₁ = (k₁ + 1 + e₁) + k₂ by omega, pow_add, map_mul, mul_assoc,
          mul_comm (algebraMap _ _ (xCoord n s t ^ k₂)), hsp2, ← map_mul]
      have hterm2 : cotLiftOverlap n s t a b (algebraMap _ _ (xCoord n s t ^ (K + e₁))) *
          chartToOverlap n s t p =
          algebraMap _ _ (((K + e₁ : ℕ) : ChartRing n s) * cotLift n s a b (xCoord n s t) *
            (xCoord n s t ^ (k₂ + e₁) * f₁)) := by
        rw [cotLiftOverlap, locDerivation_algebraMap, deriv_pow_eq,
          show K + e₁ - 1 = (k₂ + e₁) + k₁ by omega, pow_add, hf₁]
        simp only [map_mul]
        calc
          algebraMap _ _ ((K + e₁ : ℕ) : ChartRing n s) *
              (algebraMap _ _ (xCoord n s t ^ (k₂ + e₁)) * algebraMap _ _ (xCoord n s t ^ k₁)) *
              algebraMap _ _ (cotLift n s a b (xCoord n s t)) *
              IsLocalization.mk' (OverlapRing n s t) f₁ (powMem n s t k₁)
              = algebraMap _ _ ((K + e₁ : ℕ) : ChartRing n s) *
                algebraMap _ _ (cotLift n s a b (xCoord n s t)) *
                algebraMap _ _ (xCoord n s t ^ (k₂ + e₁)) *
                (IsLocalization.mk' (OverlapRing n s t) f₁ (powMem n s t k₁) *
                  algebraMap _ _ (xCoord n s t ^ k₁)) := by ring
          _ = algebraMap _ _ ((K + e₁ : ℕ) : ChartRing n s) *
                algebraMap _ _ (cotLift n s a b (xCoord n s t)) *
                (algebraMap _ _ (xCoord n s t ^ (k₂ + e₁)) * algebraMap _ _ f₁) := by
                rw [hsp1]; ring
      rw [hterm1, hterm2, ← map_add]
    have hR1 : algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ K) *
        algebraMap _ _ p' = algebraMap _ _ (xCoord n s t ^ K * p') := (map_mul _ _ _).symm
    have hR2 : algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ K) *
        algebraMap _ _ q' +
        cotLiftOverlap n s t a b (algebraMap _ _ (xCoord n s t ^ K)) * algebraMap _ _ p' =
        algebraMap _ _ (xCoord n s t ^ K * q' + cotLift n s a b (xCoord n s t ^ K) * p') := by
      rw [cotLiftOverlap, locDerivation_algebraMap, ← map_mul, ← map_mul, ← map_add]
    rw [hL1, hL2, hR1, hR2, pairLoc_algebraMap, pairLoc_algebraMap, LocalizedModule.mk_eq] at h1_alg
    rcases h1_alg with ⟨⟨_, k₃, hk₃⟩, hsec⟩
    have hsec' : xCoord n s t ^ k₃ • (⟨Ideal.Quotient.mk _ (xCoord n s t ^ (k₂ + 1 + e₁) * f₁),
          Ideal.Quotient.mk _ (xCoord n s t ^ (k₁ + 1 + e₁) * f₂ +
            ((K + e₁ : ℕ) : ChartRing n s) * cotLift n s a b (xCoord n s t) *
              (xCoord n s t ^ (k₂ + e₁) * f₁))⟩ : TwistedSec n I a b s) =
        xCoord n s t ^ k₃ • ⟨Ideal.Quotient.mk _ (xCoord n s t ^ K * p'),
          Ideal.Quotient.mk _
            (xCoord n s t ^ K * q' + cotLift n s a b (xCoord n s t ^ K) * p')⟩ := by
      simpa [one_smul, ← hk₃] using hsec
    have hmap := congrArg (fun z => toTripleModL I a b r s t (twistedToLoc hH a b r s z)) hsec'
    simp only [twistedToLoc_smul, LinearMap.map_smulₛₗ, twistedToLoc_mk,
      toTripleModL_pairLoc] at hmap
    have hmid_alg : ∀ g : ChartRing n s,
        toTripleL n r s t (chartToOverlap n r s g) =
          overlapToTripleMid n r s t (algebraMap (ChartRing n s) (OverlapRing n s t) g) := by
      intro g
      exact (IsLocalization.lift_eq (M := Submonoid.powers (xCoord n s t))
        (g := (toTripleL n r s t).comp (chartToOverlap n r s)) _ g).symm
    have hsmul_step : ∀ u v : ChartRing n s,
        toTripleL n r s t (chartToOverlap n r s (xCoord n s t ^ k₃)) •
          pairTriple I a b r s t
            (toTripleL n r s t (chartToOverlap n r s u))
            (toTripleL n r s t (chartToOverlap n r s v)) =
          overlapToTripleMid n r s t (algebraMap _ _ (xCoord n s t ^ k₃)) •
            pairTriple I a b r s t
              (overlapToTripleMid n r s t (algebraMap _ _ u))
              (overlapToTripleMid n r s t (algebraMap _ _ v)) := by
      intro u v; rw [hmid_alg, hmid_alg, hmid_alg]
    rw [hsmul_step, hsmul_step] at hmap
    rw [← hL1, ← hL2, ← hR1, ← hR2] at hmap
    simp only [map_add, map_mul, ← cotLiftTriple_overlapToTripleMid] at hmap
    rw [← pairTriple_smul, ← pairTriple_smul, smul_smul, smul_smul,
      ← map_mul, ← map_mul] at hmap
    have hpow_eq :
        overlapToTripleMid n r s t
            (algebraMap (ChartRing n s) (OverlapRing n s t)
              (xCoord n s t ^ k₃ * xCoord n s t ^ (K + e₁))) =
        (overlapToTripleMid n r s t
            (algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ k₃)) *
          overlapToTripleMid n r s t
            (algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ K))) *
          overlapToTripleMid n r s t
            (algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ e₁)) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      congr 2; rw [pow_add]; ring
    rw [hpow_eq, mul_smul] at hmap
    have hunit : IsUnit
        (overlapToTripleMid n r s t
            (algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ k₃)) *
          overlapToTripleMid n r s t
            (algebraMap (ChartRing n s) (OverlapRing n s t) (xCoord n s t ^ K))) :=
      ((IsLocalization.map_units (OverlapRing n s t) (powMem n s t k₃)).map
        (overlapToTripleMid n r s t)).mul
      ((IsLocalization.map_units (OverlapRing n s t) (powMem n s t K)).map
        (overlapToTripleMid n r s t))
    rcases hunit.exists_left_inv with ⟨invU, hinvU⟩
    have hcancel := congrArg (invU • ·) hmap
    simp only [smul_smul, ← mul_assoc, hinvU, one_mul, one_smul] at hcancel
    rw [hmid_alg p', hmid_alg q']
    exact hcancel
  rw [overlapHom_triple_comm n r s t p, overlapHom_triple_comm n r s t q] at h1_mid
  have hR_eq : pairTriple I a b r s t
      (toTripleR n r s t (chartToOverlap n r t p))
      (toTripleR n r s t (chartToOverlap n r t q)) =
      toTripleR n r s t (IsLocalization.mk' (OverlapRing n r t) 1 (powMem n r t e₃)) •
        mkTriple (s := s) (t := t) m₂ := by
    rw [← toTripleModR_pairLoc]
    have h3a : pairLoc I a b r t (chartToOverlap n r t p) (chartToOverlap n r t q) =
        LocalizedModule.mk m₂ (powMem n r t e₃) := by
      rw [← h3]
      change _ = overlapHom n r t (IsLocalization.mk' (OverlapRing n t r) 1 1) •
        twistedToLoc hH a b r t _
      rw [IsLocalization.mk'_one, map_one, map_one, one_smul, twistedToLoc_mk]
    rw [h3a]; rfl
  have hL_eq : pairTriple I a b r s t
      (toTripleL n r s t (chartToOverlap n r s p'))
      (toTripleL n r s t (chartToOverlap n r s q')) =
      toTripleL n r s t (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s e₂)) •
        mkTriple (s := s) (t := t) m₁ := by
    rw [← toTripleModL_pairLoc]
    have h2a : pairLoc I a b r s (chartToOverlap n r s p') (chartToOverlap n r s q') =
        LocalizedModule.mk m₁ (powMem n r s e₂) := by
      rw [← h2]
      change _ = overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 1) •
        twistedToLoc hH a b r s _
      rw [IsLocalization.mk'_one, map_one, map_one, one_smul, twistedToLoc_mk]
    rw [h2a]; rfl
  rw [hR_eq, hL_eq, smul_smul] at h1_mid
  have hxst :
      overlapToTripleMid n r s t (algebraMap _ _ (xCoord n s t ^ e₁)) *
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s ^ e₁) =
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t ^ e₁) := by
    have hM : overlapToTripleMid n r s t (algebraMap _ _ (xCoord n s t ^ e₁)) =
        toTripleL n r s t (chartToOverlap n r s (xCoord n s t ^ e₁)) := IsLocalization.lift_eq _ _
    rw [hM, map_pow, chartToOverlap_xCoord, map_pow, map_mul, mul_pow]
    have hL1 : toTripleL n r s t (algebraMap _ _ (xCoord n r t)) =
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t) := IsLocalization.lift_eq _ _
    rw [hL1, map_pow, map_pow, mul_assoc, ← mul_pow, toTripleL_invSelf, one_pow, mul_one]
  have hu2 : toTripleL n r s t (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s e₂)) *
      algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s ^ e₂) = 1 := by
    have hl : toTripleL n r s t (algebraMap _ _ (xCoord n r s ^ e₂)) =
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s ^ e₂) :=
      IsLocalization.lift_eq _ _
    have hsp : IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s e₂) *
        algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ e₂) = 1 := by
      have h := IsLocalization.mk'_spec (S := OverlapRing n r s) 1 (powMem n r s e₂)
      rw [map_one] at h; exact h
    rw [← hl, ← map_mul, hsp, map_one]
  have hu3 : toTripleR n r s t (IsLocalization.mk' (OverlapRing n r t) 1 (powMem n r t e₃)) *
      algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t ^ e₃) = 1 := by
    have hl : toTripleR n r s t (algebraMap _ _ (xCoord n r t ^ e₃)) =
        algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t ^ e₃) :=
      IsLocalization.lift_eq _ _
    have hsp : IsLocalization.mk' (OverlapRing n r t) 1 (powMem n r t e₃) *
        algebraMap (ChartRing n r) (OverlapRing n r t) (xCoord n r t ^ e₃) = 1 := by
      have h := IsLocalization.mk'_spec (S := OverlapRing n r t) 1 (powMem n r t e₃)
      rw [map_one] at h; exact h
    rw [← hl, ← map_mul, hsp, map_one]
  have hclear := congrArg (algebraMap (ChartRing n r) (TripleRing n r s t)
      (xCoord n r t ^ e₃ * xCoord n r s ^ e₁ * xCoord n r s ^ e₂) • ·) h1_mid
  rw [smul_smul, smul_smul] at hclear
  have hcoefL :
      algebraMap (ChartRing n r) (TripleRing n r s t)
          (xCoord n r t ^ e₃ * xCoord n r s ^ e₁ * xCoord n r s ^ e₂) *
        (overlapToTripleMid n r s t (algebraMap _ _ (xCoord n s t ^ e₁)) *
          toTripleR n r s t (IsLocalization.mk' (OverlapRing n r t) 1 (powMem n r t e₃))) =
      algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r s ^ e₂ * xCoord n r t ^ e₁) := by
    simp only [map_mul]
    calc
      algebraMap _ _ (xCoord n r t ^ e₃) * algebraMap _ _ (xCoord n r s ^ e₁) *
          algebraMap _ _ (xCoord n r s ^ e₂) *
        (overlapToTripleMid n r s t (algebraMap _ _ (xCoord n s t ^ e₁)) *
          toTripleR n r s t (IsLocalization.mk' (OverlapRing n r t) 1 (powMem n r t e₃)))
          = algebraMap _ _ (xCoord n r s ^ e₂) *
            (overlapToTripleMid n r s t (algebraMap _ _ (xCoord n s t ^ e₁)) *
              algebraMap _ _ (xCoord n r s ^ e₁)) *
            (toTripleR n r s t (IsLocalization.mk' (OverlapRing n r t) 1 (powMem n r t e₃)) *
              algebraMap _ _ (xCoord n r t ^ e₃)) := by ring
      _ = algebraMap _ _ (xCoord n r s ^ e₂) * algebraMap _ _ (xCoord n r t ^ e₁) := by
            rw [hxst, hu3, mul_one]
  have hcoefR :
      algebraMap (ChartRing n r) (TripleRing n r s t)
          (xCoord n r t ^ e₃ * xCoord n r s ^ e₁ * xCoord n r s ^ e₂) *
        toTripleL n r s t (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s e₂)) =
      algebraMap (ChartRing n r) (TripleRing n r s t) (xCoord n r t ^ e₃ * xCoord n r s ^ e₁) := by
    simp only [map_mul]
    calc
      algebraMap _ _ (xCoord n r t ^ e₃) * algebraMap _ _ (xCoord n r s ^ e₁) *
          algebraMap _ _ (xCoord n r s ^ e₂) *
        toTripleL n r s t (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s e₂))
          = algebraMap _ _ (xCoord n r t ^ e₃) * algebraMap _ _ (xCoord n r s ^ e₁) *
            (toTripleL n r s t (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s e₂)) *
              algebraMap _ _ (xCoord n r s ^ e₂)) := by ring
      _ = algebraMap _ _ (xCoord n r t ^ e₃) * algebraMap _ _ (xCoord n r s ^ e₁) := by
            rw [hu2, mul_one]
  rw [hcoefL, hcoefR, smul_mkTriple, smul_mkTriple] at hclear
  unfold mkTriple at hclear
  rw [LocalizedModule.mk_eq] at hclear
  rcases hclear with ⟨⟨_, N, hN⟩, hEq⟩
  refine ⟨N, ?_⟩
  have hEq' : (xCoord n r s * xCoord n r t) ^ N • (xCoord n r s ^ e₂ * xCoord n r t ^ e₁) • m₂ =
      (xCoord n r s * xCoord n r t) ^ N • (xCoord n r t ^ e₃ * xCoord n r s ^ e₁) • m₁ := by
    simpa [one_smul, ← hN] using hEq
  rw [mul_smul, mul_smul] at hEq'
  exact hEq'.symm

private noncomputable def twistedSheaf (n : ℕ) (I : Ideal (HomogPoly n))
    (hH : IsHomogeneousIdeal I) (a b : Fin (n + 1)) : QCohSheaf n where
  sec r := TwistedSec n I a b r
  addCommGroup _ := inferInstance
  module _ := inferInstance
  glue r s := twistedGlueMap hH a b r s
  glue_self r m := by
    induction m using LocalizedModule.induction_on with
    | h x u =>
      rcases x with ⟨x1, x2⟩
      rcases Ideal.Quotient.mk_surjective x1 with ⟨p, rfl⟩
      rcases Ideal.Quotient.mk_surjective x2 with ⟨q, rfl⟩
      change overlapHom n r r (IsLocalization.mk' (OverlapRing n r r) 1 u) •
          twistedToLoc hH a b r r ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q⟩ = _
      rw [overlapHom_self, RingHom.id_apply, twistedToLoc_mk, ← overlapHom_algebraMap,
        ← overlapHom_algebraMap, overlapHom_self, RingHom.id_apply, RingHom.id_apply,
        pairLoc_algebraMap, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk,
        one_smul, mul_one]
  glue_comp_inv r s m := by
    induction m using LocalizedModule.induction_on with
    | h x u =>
      rcases x with ⟨x1, x2⟩
      rcases Ideal.Quotient.mk_surjective x1 with ⟨p, rfl⟩
      rcases Ideal.Quotient.mk_surjective x2 with ⟨q, rfl⟩
      have hpair : LocalizedModule.mk
          (⟨Ideal.Quotient.mk (conormalIdeal I r) p, Ideal.Quotient.mk (conormalIdeal I r) q⟩ :
            TwistedSec n I a b r) u =
          IsLocalization.mk' (OverlapRing n r s) 1 u •
            pairLoc I a b r s (algebraMap _ _ p) (algebraMap _ _ q) := by
        rw [pairLoc_algebraMap, ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk,
          one_smul, mul_one]
      rw [hpair, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ,
        twistedGlueMap_pairLoc, twistedGlueMap_pairLoc]
      have hcomp := fun z =>
        congrFun (congrArg DFunLike.coe (overlapHom_comp_inv n r s)) z
      simp only [RingHom.comp_apply, RingHom.id_apply] at hcomp
      rw [hcomp, hcomp, hcomp]
  glue_cocycle r s t m m' m₁ m₂ e₁ e₂ e₃ h1 h2 h3 :=
    twistedSheaf_glue_cocycle hH a b r s t m m' m₁ m₂ e₁ e₂ e₃ h1 h2 h3

private noncomputable def twistedAlphaMap (n : ℕ) (I : Ideal (HomogPoly n))
    (a b r : Fin (n + 1)) :
    (ChartRing n r ⧸ conormalIdeal I r) →ₗ[ChartRing n r] TwistedSec n I a b r where
  toFun v := ⟨0, v⟩
  map_add' _ _ := TwistedSec.ext (zero_add 0).symm rfl
  map_smul' f v := by
    rcases Ideal.Quotient.mk_surjective v with ⟨p, rfl⟩
    refine TwistedSec.ext ?_ ?_
    · change 0 = Ideal.Quotient.mk (conormalIdeal I r) f * 0; rw [mul_zero]
    · change f • Ideal.Quotient.mk (conormalIdeal I r) p =
        Ideal.Quotient.mk (conormalIdeal I r) f * Ideal.Quotient.mk (conormalIdeal I r) p +
        Ideal.Quotient.mk (conormalIdeal I r) (cotLift n r a b f) * 0
      rw [mul_zero, add_zero, quot_smul_mk, map_mul]

private noncomputable def twistedBetaMap (n : ℕ) (I : Ideal (HomogPoly n))
    (a b r : Fin (n + 1)) :
    TwistedSec n I a b r →ₗ[ChartRing n r] (ChartRing n r ⧸ conormalIdeal I r) where
  toFun x := x.fst
  map_add' _ _ := rfl
  map_smul' f x := by
    rcases Ideal.Quotient.mk_surjective x.fst with ⟨p, hp⟩
    change Ideal.Quotient.mk (conormalIdeal I r) f * x.fst = f • x.fst
    rw [← hp, quot_smul_mk, map_mul]

private noncomputable def twistedAlpha (n : ℕ) (I : Ideal (HomogPoly n))
    (hH : IsHomogeneousIdeal I) (a b : Fin (n + 1)) :
    QCohHom (conormalSheaf n I hH) (twistedSheaf n I hH a b) where
  app r := twistedAlphaMap n I a b r
  comm r s m := by
    induction m using LocalizedModule.induction_on with
    | h x u =>
      rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
      change twistedGlueMap hH a b r s
          (LocalizedModule.map (Submonoid.powers (xCoord n s r)) (twistedAlphaMap n I a b s)
            (LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I s) p) u)) =
        LocalizedModule.map (Submonoid.powers (xCoord n r s)) (twistedAlphaMap n I a b r)
          (conormalGlueMap hH r s (LocalizedModule.mk (Ideal.Quotient.mk _ p) u))
      rw [LocalizedModule.map_mk, conormalGlueMap_mk_quot]
      have hLHS : twistedGlueMap hH a b r s
          (LocalizedModule.mk ⟨0, Ideal.Quotient.mk (conormalIdeal I s) p⟩ u) =
          overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) p u) • twistedE2 I a b r s := by
        change overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u) •
            twistedToLoc hH a b r s ⟨Ideal.Quotient.mk _ 0, Ideal.Quotient.mk _ p⟩ = _
        rw [twistedToLoc_mk, map_zero]
        unfold pairLoc
        rw [map_zero, sub_zero, zero_smul, zero_add, smul_smul, ← overlapHom_algebraMap, ← map_mul]
        congr 2
        rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n s r))
            (S := OverlapRing n s r) p, ← IsLocalization.mk'_mul, one_mul, mul_one]
      change twistedGlueMap hH a b r s
          (LocalizedModule.mk ⟨0, Ideal.Quotient.mk (conormalIdeal I s) p⟩ u) = _
      rw [hLHS, LinearMap.map_smul]
      congr 1
      rw [oneLoc, LocalizedModule.map_mk]
      rfl

private noncomputable def twistedBeta (n : ℕ) (I : Ideal (HomogPoly n))
    (hH : IsHomogeneousIdeal I) (a b : Fin (n + 1)) :
    QCohHom (twistedSheaf n I hH a b) (conormalSheaf n I hH) where
  app r := twistedBetaMap n I a b r
  comm r s m := by
    induction m using LocalizedModule.induction_on with
    | h x u =>
      rcases x with ⟨x1, x2⟩
      rcases Ideal.Quotient.mk_surjective x1 with ⟨p, rfl⟩
      rcases Ideal.Quotient.mk_surjective x2 with ⟨q, rfl⟩
      change conormalGlueMap hH r s
          (LocalizedModule.map (Submonoid.powers (xCoord n s r)) (twistedBetaMap n I a b s)
            (LocalizedModule.mk ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q⟩ u)) =
        LocalizedModule.map (Submonoid.powers (xCoord n r s)) (twistedBetaMap n I a b r)
          (twistedGlueMap hH a b r s
            (LocalizedModule.mk ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q⟩ u))
      rw [LocalizedModule.map_mk]
      change conormalGlueMap hH r s (LocalizedModule.mk (Ideal.Quotient.mk _ p) u) = _
      rw [conormalGlueMap_mk_quot]
      have hR : twistedGlueMap hH a b r s
          (LocalizedModule.mk ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q⟩ u) =
          overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u) •
            pairLoc I a b r s (chartToOverlap n r s p) (chartToOverlap n r s q) := by
        change overlapHom n r s (IsLocalization.mk' (OverlapRing n s r) 1 u) •
            twistedToLoc hH a b r s _ = _
        rw [twistedToLoc_mk]
      rw [hR, LinearMap.map_smul, pairLoc, map_add, LinearMap.map_smul, LinearMap.map_smul]
      have he1 : LocalizedModule.map (Submonoid.powers (xCoord n r s)) (twistedBetaMap n I a b r)
          (twistedE1 I a b r s) = oneLoc I r s := by
        rw [twistedE1, LocalizedModule.map_mk]; rfl
      have he2 : LocalizedModule.map (Submonoid.powers (xCoord n r s)) (twistedBetaMap n I a b r)
          (twistedE2 I a b r s) = 0 := by
        rw [twistedE2, LocalizedModule.map_mk]
        exact LocalizedModule.zero_mk 1
      rw [he1, he2, smul_zero, add_zero, smul_smul, ← overlapHom_algebraMap, ← map_mul]
      congr 2
      rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n s r))
          (S := OverlapRing n s r) p, ← IsLocalization.mk'_mul, one_mul, mul_one]

private lemma isShortExact_twisted (n : ℕ) (I : Ideal (HomogPoly n))
    (hH : IsHomogeneousIdeal I) (a b : Fin (n + 1)) :
    IsShortExact (twistedAlpha n I hH a b) (twistedBeta n I hH a b) := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · intro v₁ v₂ h
    exact congrArg TwistedSec.snd h
  · intro u
    exact ⟨⟨u, 0⟩, rfl⟩
  · ext ⟨u, v⟩
    change ((twistedBeta n I hH a b).app r ⟨u, v⟩ = 0) ↔
      ∃ w, (twistedAlpha n I hH a b).app r w = ⟨u, v⟩
    constructor
    · intro h
      refine ⟨v, TwistedSec.ext h.symm rfl⟩
    · rintro ⟨w, hw⟩
      exact (congrArg TwistedSec.fst hw).symm

/-- Transport `Ext1Vanishes` along an isomorphism `conormalSheaf ≃ ℱ`. -/
private lemma ext1Vanishes_iff_of_isConormal {n : ℕ} {I : Ideal (HomogPoly n)}
    (hH : IsHomogeneousIdeal I) {ℱ : QCohSheaf n} (hF : IsConormalStructureSheaf I ℱ) :
    Ext1Vanishes ℱ ↔ Ext1Vanishes (conormalSheaf n I hH) := by
  rcases hF with ⟨e, he⟩
  have hφ_comm : ∀ (r s : Fin (n + 1)) (m : OverlapMod n s r (ChartRing n s ⧸ conormalIdeal I s)),
      ℱ.glue r s (LocalizedModule.map (Submonoid.powers (xCoord n s r)) (e s).toLinearMap m) =
        LocalizedModule.map (Submonoid.powers (xCoord n r s)) (e r).toLinearMap
          (conormalGlueMap hH r s m) := by
    intro r s m
    induction m using LocalizedModule.induction_on with
    | h x u =>
      rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
      rcases exists_mk'_pow r s (chartToOverlap n r s p) with ⟨m₀, k, hm₀⟩
      have h1 : LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I s) p) u =
          IsLocalization.mk' (OverlapRing n s r) 1 u •
            LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal I s) p) 1 := by
        rw [← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, one_smul, mul_one]
      rw [h1, LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.map_smul]
      congr 1
      rw [LocalizedModule.map_mk, conormalGlueMap_mk_quot, IsLocalization.mk'_one,
        overlapHom_algebraMap, hm₀, mk'_smul_oneLoc, LocalizedModule.map_mk]
      exact he r s p m₀ k (by rw [overlapHom_algebraMap]; exact hm₀)
  let φ : QCohHom (conormalSheaf n I hH) ℱ :=
    { app := fun r => (e r).toLinearMap
      comm := hφ_comm }
  let ψ : QCohHom ℱ (conormalSheaf n I hH) :=
    { app := fun r => (e r).symm.toLinearMap
      comm := fun r s m => by
        have hcomp_s : LocalizedModule.map (Submonoid.powers (xCoord n s r)) (e s).toLinearMap
            (LocalizedModule.map (Submonoid.powers (xCoord n s r))
              (e s).symm.toLinearMap m) = m := by
          induction m using LocalizedModule.induction_on with
          | h x u => simp [LocalizedModule.map_mk]
        have hcomp_r : ∀ z : OverlapMod n r s (ChartRing n r ⧸ conormalIdeal I r),
            LocalizedModule.map (Submonoid.powers (xCoord n r s)) (e r).symm.toLinearMap
              (LocalizedModule.map (Submonoid.powers (xCoord n r s)) (e r).toLinearMap z) = z := by
          intro z
          induction z using LocalizedModule.induction_on with
          | h x u => simp [LocalizedModule.map_mk]
        have := congrArg
          (LocalizedModule.map (Submonoid.powers (xCoord n r s)) (e r).symm.toLinearMap)
          (hφ_comm r s (LocalizedModule.map (Submonoid.powers (xCoord n s r))
            (e s).symm.toLinearMap m))
        rw [hcomp_s, hcomp_r] at this
        exact this.symm }
  let compHom : ∀ {A B C : QCohSheaf n}, QCohHom B C → QCohHom A B → QCohHom A C :=
    fun g f =>
      { app := fun r => (g.app r).comp (f.app r)
        comm := fun r s m => by
          have hmap : ∀ {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
              {t₁ t₂ : Fin (n + 1)} [Module (ChartRing n t₁) X] [Module (ChartRing n t₁) Y]
              [Module (ChartRing n t₁) Z] (u : Y →ₗ[ChartRing n t₁] Z)
              (v : X →ₗ[ChartRing n t₁] Y) (z : OverlapMod n t₁ t₂ X),
              LocalizedModule.map (Submonoid.powers (xCoord n t₁ t₂)) (u.comp v) z =
                LocalizedModule.map (Submonoid.powers (xCoord n t₁ t₂)) u
                  (LocalizedModule.map (Submonoid.powers (xCoord n t₁ t₂)) v z) := by
            intro _ _ _ _ _ _ _ _ _ _ _ u v z
            induction z using LocalizedModule.induction_on with
            | h x w => simp [LocalizedModule.map_mk]
          rw [hmap, g.comm, f.comm, ← hmap] }
  constructor
  · intro hExt ℰ α β hEx
    have hEx' : IsShortExact (compHom α ψ) (compHom φ β) := by
      intro r
      rcases hEx r with ⟨hinj, hsurj, hker⟩
      refine ⟨hinj.comp (e r).symm.injective, (e r).surjective.comp hsurj, ?_⟩
      ext x
      change (e r (β.app r x) = 0) ↔ ∃ y, α.app r ((e r).symm y) = x
      constructor
      · intro hx
        have hbx : β.app r x = 0 := (e r).injective (hx.trans (map_zero (e r)).symm)
        have hmem : x ∈ LinearMap.range (α.app r) := hker ▸ LinearMap.mem_ker.mpr hbx
        rcases hmem with ⟨y, rfl⟩
        exact ⟨e r y, congrArg (α.app r) ((e r).symm_apply_apply y)⟩
      · rintro ⟨y, rfl⟩
        have hmem : α.app r ((e r).symm y) ∈ LinearMap.ker (β.app r) := hker.symm ▸ ⟨_, rfl⟩
        rw [LinearMap.mem_ker.mp hmem]
        exact map_zero (e r)
    rcases hExt ℰ (compHom α ψ) (compHom φ β) hEx' with ⟨σ, hσ⟩
    refine ⟨compHom σ φ, fun r x => ?_⟩
    exact (e r).injective (hσ r (e r x))
  · intro hExt ℰ α β hEx
    have hEx' : IsShortExact (compHom α φ) (compHom ψ β) := by
      intro r
      rcases hEx r with ⟨hinj, hsurj, hker⟩
      refine ⟨hinj.comp (e r).injective, (e r).symm.surjective.comp hsurj, ?_⟩
      ext x
      change ((e r).symm (β.app r x) = 0) ↔ ∃ y, α.app r (e r y) = x
      constructor
      · intro hx
        have hbx : β.app r x = 0 := (e r).symm.injective (hx.trans (map_zero (e r).symm).symm)
        have hmem : x ∈ LinearMap.range (α.app r) := hker ▸ LinearMap.mem_ker.mpr hbx
        rcases hmem with ⟨y, rfl⟩
        exact ⟨(e r).symm y, congrArg (α.app r) ((e r).apply_symm_apply y)⟩
      · rintro ⟨y, rfl⟩
        have hmem : α.app r (e r y) ∈ LinearMap.ker (β.app r) := hker.symm ▸ ⟨_, rfl⟩
        rw [LinearMap.mem_ker.mp hmem]
        exact map_zero (e r).symm
    rcases hExt ℰ (compHom α φ) (compHom ψ β) hEx' with ⟨σ, hσ⟩
    refine ⟨compHom σ ψ, fun r x => ?_⟩
    exact (e r).symm.injective (hσ r ((e r).symm x))

-- -------------------------------------------------------------------------
-- Dehomogenization, Jacobian minor, Nullstellensatz contradiction
-- -------------------------------------------------------------------------

/-- Dehomogenization `F(Z₀, …, Zₙ) ↦ F(x₀, …, xₙ)` on chart `r` (with `xᵣ = 1`). -/
private noncomputable def dehomog (n : ℕ) (r : Fin (n + 1)) : HomogPoly n →+* ChartRing n r :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => xCoord n r i)

private lemma homog_eval_smul {n d : ℕ} {F : HomogPoly n} (hF : F.IsHomogeneous d)
    (c : ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (fun i => c * z i) F = c ^ d * MvPolynomial.eval z F := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : Fin (n + 1), m i = d := by
    have h0 : coeff m F ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hF h0
  have hprod : ∏ i : Fin (n + 1), (c * z i) ^ m i =
      (∏ i : Fin (n + 1), c ^ m i) * (∏ i : Fin (n + 1), z i ^ m i) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib]
  have hcpow : ∏ i : Fin (n + 1), c ^ m i = c ^ d := by
    rw [Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod, hcpow]
  ring

private lemma evalChart_dehomog (n : ℕ) (r : Fin (n + 1)) (z w : Fin (n + 1) → ℂ)
    (hz : z r ≠ 0) {d : ℕ} {F : HomogPoly n} (hF : F.IsHomogeneous d) :
    evalChart n r z w (dehomog n r F) = (z r)⁻¹ ^ d * MvPolynomial.eval z F := by
  have hcomp : (evalChart n r z w).comp (dehomog n r) =
      MvPolynomial.eval (fun i => (z r)⁻¹ * z i) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [dehomog, evalChart]
    · simp only [RingHom.comp_apply, dehomog, MvPolynomial.eval₂Hom_X',
        evalChart_xCoord n r i z w hz, MvPolynomial.eval_X, div_eq_inv_mul]
  have hev := RingHom.congr_fun hcomp F
  simp only [RingHom.comp_apply] at hev
  rw [hev]
  exact homog_eval_smul hF (z r)⁻¹ z

private lemma cotLift_dehomog (n : ℕ) (r a b : Fin (n + 1)) (F : HomogPoly n) :
    cotLift n r a b (dehomog n r F) =
      ∑ i : Fin (n + 1), cotLift n r a b (xCoord n r i) * dehomog n r (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    have h1 : dehomog n r (C c) = algebraMap ℂ (ChartRing n r) c := by simp [dehomog]
    rw [h1, Derivation.map_algebraMap]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MvPolynomial.pderiv_C, map_zero, mul_zero]
  | add F G hF hG =>
    rw [map_add, map_add, hF, hG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, mul_add]
  | mul_X F j hF =>
    have hj : dehomog n r (X j) = xCoord n r j := by simp [dehomog]
    rw [map_mul, hj, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hF, Finset.mul_sum]
    have hsum : ∑ i : Fin (n + 1),
        cotLift n r a b (xCoord n r i) * dehomog n r (pderiv i (F * X j)) =
      ∑ i : Fin (n + 1),
        (xCoord n r j * (cotLift n r a b (xCoord n r i) * dehomog n r (pderiv i F)) +
          if i = j then cotLift n r a b (xCoord n r j) * dehomog n r F else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X,
        map_add, map_mul, map_mul, hj]
      by_cases hij : i = j
      · subst hij
        rw [Pi.single_eq_same, if_pos rfl, map_one, mul_one]; ring
      · rw [Pi.single_eq_of_ne (Ne.symm hij), if_neg hij, map_zero, mul_zero, add_zero]; ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
    simp [add_comm, mul_comm]

private lemma cotLift_dehomog_homog (n : ℕ) (r a b : Fin (n + 1)) {d : ℕ}
    {F : HomogPoly n} (hF : F.IsHomogeneous d) :
    cotLift n r a b (dehomog n r F) =
      xCoord n r b * dehomog n r (pderiv a F) -
        (if r = a then (d : ℂ) • (xCoord n r b * dehomog n r F) else 0) := by
  rw [cotLift_dehomog]
  simp_rw [cotLift_xCoord, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin (n + 1),
      (if i = a then xCoord n r b else 0) * dehomog n r (pderiv i F) =
      xCoord n r b * dehomog n r (pderiv a F) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia; simp [hia]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have h2 : ∑ i : Fin (n + 1),
      (if r = a then xCoord n r i * xCoord n r b else 0) * dehomog n r (pderiv i F) =
      if r = a then (d : ℂ) • (xCoord n r b * dehomog n r F) else 0 := by
    by_cases hra : r = a
    · simp only [hra, ite_true]
      have heul : ∑ i : Fin (n + 1), xCoord n r i * dehomog n r (pderiv i F) =
          C (d : ℂ) * dehomog n r F := by
        have h := congrArg (dehomog n r) (homog_sum_X_mul_pderiv hF)
        have hX : ∀ i : Fin (n + 1), dehomog n r (X i) = xCoord n r i := fun i => by
          unfold dehomog; exact MvPolynomial.eval₂Hom_X' _ _ i
        have hC : dehomog n r (C (d : ℂ)) = C (d : ℂ) := by
          unfold dehomog; exact MvPolynomial.eval₂Hom_C _ _ _
        simpa [map_sum, map_mul, hX, MvPolynomial.smul_eq_C_mul, hC] using h
      calc
        ∑ i : Fin (n + 1), xCoord n r i * xCoord n r b * dehomog n r (pderiv i F)
            = xCoord n r b * ∑ i : Fin (n + 1), xCoord n r i * dehomog n r (pderiv i F) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = xCoord n r b * (C (d : ℂ) * dehomog n r F) := by rw [heul]
        _ = (d : ℂ) • (xCoord n r b * dehomog n r F) := by
              rw [MvPolynomial.smul_eq_C_mul]; ring
    · simp [hra]
  rw [h1, h2]

private lemma mem_vanishingIdeal_iff {n : ℕ} (S : Set (Fin (n + 1) → ℂ)) (F : HomogPoly n) :
    F ∈ MvPolynomial.vanishingIdeal ℂ S ↔ ∀ z ∈ S, MvPolynomial.eval z F = 0 := by
  simp [MvPolynomial.vanishingIdeal, MvPolynomial.aeval_def]

private lemma exists_jacobian_minor {n : ℕ} {I : Ideal (HomogPoly n)}
    (hV : IsProjectiveVariety I) :
    ∃ M : HomogPoly n, M ∉ I ∧
      ∀ z ∈ coneZeroLocus I, MvPolynomial.eval z M ≠ 0 → z ∈ smoothLocus I := by
  rcases hV with ⟨hH, hPrime, r₀, hr₀⟩
  have hcone_ne : (coneZeroLocus I).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hvan : MvPolynomial.X r₀ ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) := by
      rw [mem_vanishingIdeal_iff]
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0; simp
      · have hmem : z ∈ coneZeroLocus I := ⟨hz0, fun F hF => by
          have := hz F hF; simpa [MvPolynomial.aeval_def] using this⟩
        rw [hempty] at hmem; exact False.elim hmem
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hPrime.radical] at hvan
    exact hr₀ hvan
  let S : Set ℕ := {k | ∃ z ∈ coneZeroLocus I, jacRank I z = k}
  have hS_ne : S.Nonempty := by
    rcases hcone_ne with ⟨z, hz⟩
    exact ⟨jacRank I z, z, hz, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨n + 1, ?_⟩
    rintro k ⟨z, _, rfl⟩
    calc
      Module.finrank ℂ (conormalFiber I z) ≤ Module.finrank ℂ (Fin (n + 1) → ℂ) :=
        Submodule.finrank_le _
      _ = n + 1 := by simp
  have hmax_mem : maxJacRank I ∈ S := Nat.sSup_mem hS_ne hS_bdd
  rcases hmax_mem with ⟨z₀, hz₀, hrank₀⟩
  set c := maxJacRank I
  let Gset : Set (Fin (n + 1) → ℂ) :=
    {v | ∃ F ∈ I, v = fun j => MvPolynomial.eval z₀ (pderiv j F)}
  rcases exists_linearIndependent ℂ Gset with ⟨T, hTsub, hTspan, hTli⟩
  have hTcard : Module.finrank ℂ (Submodule.span ℂ T) = c := by
    rw [hTspan]; exact hrank₀
  have hTfin : Finite T := hTli.finite
  let _ : Fintype T := Fintype.ofFinite T
  have hcard : Fintype.card T = c := by
    have h1 := finrank_span_eq_card hTli
    rw [Subtype.range_coe_subtype] at h1
    exact h1.symm.trans hTcard
  let eT : Fin c ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  have hH_ex : ∀ α : Fin c, ∃ F ∈ I, (eT α).1 = fun j => MvPolynomial.eval z₀ (pderiv j F) :=
    fun α => hTsub (eT α).2
  choose H hHI hHgrad using hH_ex
  let A : Matrix (Fin c) (Fin (n + 1)) ℂ := fun α j => MvPolynomial.eval z₀ (pderiv j (H α))
  have hA_rows_li : LinearIndependent ℂ A := by
    have hEq : A = (fun t : T => t.1) ∘ eT := by
      ext α j; exact (congrFun (hHgrad α) j).symm
    rw [hEq]
    exact hTli.comp eT eT.injective
  have hA_surj : Function.Surjective A.mulVecLin := by
    have hinj : Function.Injective A.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hlin : ∑ α : Fin c, v α • A α = 0 := by
        ext j
        have hj := congrFun hv j
        dsimp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose, A] at hj
        simpa [mul_comm, A] using hj
      have h0 := Fintype.linearIndependent_iff.mp hA_rows_li v hlin
      ext α; exact h0 α
    have hrankA : A.rank = c := by
      rw [← Matrix.rank_transpose, Matrix.rank]
      rw [LinearMap.finrank_range_of_inj hinj]
      simp
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using hrankA)
  let ColSet : Set (Fin c → ℂ) := Set.range (fun j : Fin (n + 1) => fun α : Fin c => A α j)
  have hColSpan : Submodule.span ℂ ColSet = ⊤ := by
    rw [eq_top_iff]
    intro w _
    rcases hA_surj w with ⟨u, rfl⟩
    have hw : A.mulVecLin u = ∑ j : Fin (n + 1), u j • (fun α : Fin c => A α j) := by
      ext α; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hw]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rcases exists_linearIndependent ℂ ColSet with ⟨U, hUsub, hUspan, hUli⟩
  have hUfin : Finite U := hUli.finite
  let _ : Fintype U := Fintype.ofFinite U
  have hUcard : Fintype.card U = c := by
    have h1 := finrank_span_eq_card hUli
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hUspan, hColSpan, finrank_top] at h1
    simpa using h1.symm
  let eU : Fin c ≃ U := (Fintype.equivFinOfCardEq hUcard).symm
  have hj_ex : ∀ β : Fin c, ∃ j : Fin (n + 1), (fun α => A α j) = (eU β).1 :=
    fun β => hUsub (eU β).2
  choose col hcol using hj_ex
  let Mmat : Matrix (Fin c) (Fin c) (HomogPoly n) := fun α β => pderiv (col β) (H α)
  let M : HomogPoly n := Mmat.det
  refine ⟨M, ?_, ?_⟩
  · intro hMI
    have hMz0 : MvPolynomial.eval z₀ M = 0 := hz₀.2 M hMI
    let B : Matrix (Fin c) (Fin c) ℂ := fun α β => A α (col β)
    have hB_det : B.det = 0 := by
      have hmap := RingHom.map_det (MvPolynomial.eval z₀) Mmat
      exact hmap.symm.trans hMz0
    have hB_cols_li : LinearIndependent ℂ (fun β : Fin c => fun α : Fin c => B α β) := by
      have hEq : (fun β : Fin c => fun α : Fin c => B α β) = (fun u : U => u.1) ∘ eU := by
        ext β α; exact congrFun (hcol β) α
      rw [hEq]
      exact hUli.comp eU eU.injective
    have hB_inj : Function.Injective B.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hlin : ∑ β : Fin c, v β • (fun α : Fin c => B α β) = 0 := by
        ext α
        have hα := congrFun hv α
        rw [Matrix.mulVecLin_apply] at hα
        dsimp only [Matrix.mulVec, dotProduct, B] at hα
        simpa [mul_comm, B] using hα
      ext β; exact Fintype.linearIndependent_iff.mp hB_cols_li v hlin β
    have hB_surj : Function.Surjective B.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hB_inj
    have hC_ex : ∀ β : Fin c, ∃ w : Fin c → ℂ, B.mulVecLin w = Pi.single β 1 :=
      fun β => hB_surj (Pi.single β 1)
    choose Ccols hCcols using hC_ex
    let Cmat : Matrix (Fin c) (Fin c) ℂ := fun α β => Ccols β α
    have hBC : B * Cmat = 1 := by
      ext α β
      have h1 := congrFun (hCcols β) α
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Matrix.mulVecLin_apply, Pi.single_apply] at h1
      dsimp only [Matrix.mulVec, dotProduct, Cmat] at h1 ⊢
      simpa [eq_comm] using h1
    have hdet1 : B.det * Cmat.det = 1 := by
      rw [← Matrix.det_mul, hBC, Matrix.det_one]
    rw [hB_det, zero_mul] at hdet1
    exact zero_ne_one hdet1
  · intro z hz hMz
    refine ⟨hz, le_antisymm (le_csSup hS_bdd ⟨z, hz, rfl⟩) ?_⟩
    let Bz : Matrix (Fin c) (Fin c) ℂ := fun α β => MvPolynomial.eval z (pderiv (col β) (H α))
    have hBz_det : Bz.det ≠ 0 := by
      have hmap := RingHom.map_det (MvPolynomial.eval z) Mmat
      intro h0
      exact hMz (hmap.trans h0)
    have hBz_rows_li : LinearIndependent ℂ (fun α : Fin c => fun j : Fin (n + 1) =>
        MvPolynomial.eval z (pderiv j (H α))) := by
      rw [Fintype.linearIndependent_iff]
      intro v hv
      have hBz_v : Bz.transpose.mulVec v = 0 := by
        ext β
        have hβ := congrFun hv (col β)
        dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose, Bz]
        simpa [mul_comm] using hβ
      have hdetT : Bz.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
      have hsmul0 : Bz.transpose.det • v = 0 := by
        calc
          Bz.transpose.det • v =
            ((Bz.transpose.det • (1 : Matrix (Fin c) (Fin c) ℂ))).mulVec v := by
            simp [Matrix.smul_mulVec]
          _ = (Bz.transpose.adjugate * Bz.transpose).mulVec v := by
            rw [Matrix.adjugate_mul]
          _ = Bz.transpose.adjugate.mulVec (Bz.transpose.mulVec v) := by
            rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hBz_v, Matrix.mulVec_zero]
      have hv0 : v = 0 := (smul_eq_zero.mp hsmul0).resolve_left hdetT
      intro α; exact congrFun hv0 α
    let liftGrad : Fin c → conormalFiber I z := fun α =>
      ⟨fun j => MvPolynomial.eval z (pderiv j (H α)),
       Submodule.subset_span ⟨H α, hHI α, rfl⟩⟩
    have hli_sub : LinearIndependent ℂ liftGrad :=
      LinearIndependent.of_comp (conormalFiber I z).subtype hBz_rows_li
    have hle := hli_sub.fintype_card_le_finrank
    simpa [jacRank] using hle

private theorem not_ext1Vanishes_of_ne_bot {n : ℕ} {I : Ideal (HomogPoly n)}
    (hV : IsProjectiveVariety I) (hne : I ≠ ⊥) :
    ¬ Ext1Vanishes (conormalSheaf n I hV.1) := by
  classical
  rcases hV with ⟨hH, hPrime, r, hr⟩
  have hEx_deg : ∃ d : ℕ, ∃ F ∈ I, F ≠ 0 ∧ F.IsHomogeneous d := by
    have hne_el : ∃ p ∈ I, p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne ((Submodule.eq_bot_iff I).mpr hall)
    rcases hne_el with ⟨p, hpI, hp0⟩
    have hex : ∃ d ∈ Finset.range (p.totalDegree + 1), homogeneousComponent d p ≠ 0 := by
      by_contra hall
      push Not at hall
      have hp_eq := MvPolynomial.sum_homogeneousComponent p
      rw [Finset.sum_eq_zero hall] at hp_eq
      exact hp0 hp_eq.symm
    rcases hex with ⟨d, _, hd0⟩
    exact ⟨d, homogeneousComponent d p, hH p hpI d, hd0,
      MvPolynomial.homogeneousComponent_isHomogeneous d p⟩
  set d := Nat.find hEx_deg with hd_def
  have hspec : ∃ F ∈ I, F ≠ 0 ∧ F.IsHomogeneous d := by
    simpa [← hd_def] using Nat.find_spec hEx_deg
  rcases hspec with ⟨F, hFI, hF0, hFhom⟩
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hdeq : d = 0 := by omega
    rw [hdeq] at hFhom
    have hFc : F = C (coeff 0 F) := by
      ext m
      rw [MvPolynomial.coeff_C]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [if_neg (Ne.symm hm)]
        by_contra hnz
        have hdeg := hFhom hnz
        rw [Finsupp.weight_apply] at hdeg
        have hm0 : m = 0 := by
          ext i
          change m i = 0
          have hle : m i ≤ ∑ j : Fin (n + 1), m j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have hsum0 : ∑ j : Fin (n + 1), m j = 0 := by
            simpa [Finsupp.sum_fintype] using hdeg
          omega
        exact hm hm0
    set c0 : ℂ := coeff 0 F
    have hc0 : c0 ≠ 0 := by
      intro h0; exact hF0 (by rw [hFc, h0, map_zero])
    have h1 : (1 : HomogPoly n) ∈ I := by
      have hmul : C c0⁻¹ * F ∈ I := I.mul_mem_left (C c0⁻¹) hFI
      rw [hFc, ← map_mul, inv_mul_cancel₀ hc0, map_one] at hmul
      exact hmul
    exact hPrime.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
  have ha_ex : ∃ a : Fin (n + 1), pderiv a F ≠ 0 := by
    by_contra hall
    push Not at hall
    have heul := homog_sum_X_mul_pderiv hFhom
    have hsum0 : ∑ i : Fin (n + 1), X i * pderiv i F = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
    rw [hsum0] at heul
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hF_zero : F = 0 := by
      have hsm := congrArg ((d : ℂ)⁻¹ • ·) heul.symm
      rw [smul_smul, inv_mul_cancel₀ hd_ne, one_smul, smul_zero] at hsm
      exact hsm
    exact hF0 hF_zero
  rcases ha_ex with ⟨a, ha0⟩
  let G := pderiv a F
  have hGhom : G.IsHomogeneous (d - 1) := by
    intro m hm
    have hcoeff : coeff m (pderiv a F) = coeff (m + Finsupp.single a 1) F * ((m a : ℂ) + 1) := by
      rw [MvPolynomial.coeff_pderiv]
    have hnz : coeff (m + Finsupp.single a 1) F ≠ 0 := by
      intro h0; apply hm; rw [hcoeff, h0, zero_mul]
    have hdeg := hFhom hnz
    have hwt : ∀ f : Fin (n + 1) →₀ ℕ,
        Finsupp.weight (1 : Fin (n + 1) → ℕ) f = ∑ i : Fin (n + 1), f i := by
      intro f
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp
    rw [hwt] at hdeg ⊢
    simp [Finsupp.coe_add, Finset.sum_add_distrib, Finsupp.single_apply] at hdeg
    omega
  have hG_not_mem : G ∉ I := by
    intro hGI
    have hlt : d - 1 < Nat.find hEx_deg := by omega
    exact Nat.find_min hEx_deg hlt ⟨G, hGI, ha0, hGhom⟩
  intro hExt
  rcases hExt (twistedSheaf n I hH a r) (twistedAlpha n I hH a r) (twistedBeta n I hH a r)
    (isShortExact_twisted n I hH a r) with ⟨σ, hσ⟩
  have hf_mem : dehomog n r F ∈ conormalIdeal I r := by
    rw [mem_conormalIdeal_iff]
    intro ⟨z, w⟩ hzw hzr
    rw [evalChart_dehomog n r z w hzr hFhom, hzw.1.1.2 F hFI, mul_zero]
  have hDf_mem : cotLift n r a r (dehomog n r F) ∈ conormalIdeal I r := by
    let oneQ : (conormalSheaf n I hH).sec r := Ideal.Quotient.mk (conormalIdeal I r) 1
    let s1 : TwistedSec n I a r r := σ.app r oneQ
    have hfst : s1.fst = 1 := hσ r oneQ
    have hsmul : dehomog n r F • s1 = 0 := by
      have h0 : dehomog n r F • oneQ = 0 := by
        change dehomog n r F • Ideal.Quotient.mk (conormalIdeal I r) 1 = 0
        rw [quot_smul_mk, mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact hf_mem
      change dehomog n r F • σ.app r oneQ = 0
      rw [← LinearMap.map_smul, h0, map_zero]
    have hsnd : (dehomog n r F • s1).snd = 0 := congrArg TwistedSec.snd hsmul
    change Ideal.Quotient.mk (conormalIdeal I r) (dehomog n r F) * s1.snd +
        Ideal.Quotient.mk (conormalIdeal I r) (cotLift n r a r (dehomog n r F)) * s1.fst = 0 at hsnd
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf_mem, zero_mul, zero_add, hfst, mul_one,
      Ideal.Quotient.eq_zero_iff_mem] at hsnd
    exact hsnd
  have hG_mem : dehomog n r G ∈ conormalIdeal I r := by
    rw [cotLift_dehomog_homog n r a r hFhom, xCoord_self, one_mul, one_mul] at hDf_mem
    by_cases hra : r = a
    · simp only [hra, ite_true] at hDf_mem
      have hterm : (d : ℂ) • dehomog n r F ∈ conormalIdeal I r := by
        rw [MvPolynomial.smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ hf_mem
      have := Ideal.add_mem _ hDf_mem hterm
      simpa [G, sub_add_cancel] using this
    · simpa [G, hra] using hDf_mem
  rcases exists_jacobian_minor ⟨hH, hPrime, r, hr⟩ with ⟨M, hM_not_mem, hM_smooth⟩
  have hprod_van : X r * M * G ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) := by
    rw [mem_vanishingIdeal_iff]
    intro z hz
    simp only [map_mul, eval_X]
    by_cases hzr : z r = 0
    · simp [hzr]
    · by_cases hMz : MvPolynomial.eval z M = 0
      · simp [hMz]
      · have hz0 : z ≠ 0 := fun h0 => hzr (by rw [h0]; rfl)
        have hcone : z ∈ coneZeroLocus I := ⟨hz0, fun P hP => by
          have := hz P hP; simpa [MvPolynomial.aeval_def] using this⟩
        have hsm : z ∈ smoothLocus I := hM_smooth z hcone hMz
        have hcs : (z, 0) ∈ conormalSet I := ⟨hsm, Submodule.zero_mem _⟩
        have hGz0 : evalChart n r z 0 (dehomog n r G) = 0 :=
          (mem_conormalIdeal_iff.mp hG_mem) (z, 0) hcs hzr
        rw [evalChart_dehomog n r z 0 hzr hGhom] at hGz0
        have hGev : MvPolynomial.eval z G = 0 :=
          (mul_eq_zero.mp hGz0).resolve_left (pow_ne_zero _ (inv_ne_zero hzr))
        simp [hGev]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hPrime.radical] at hprod_van
  rcases hPrime.mem_or_mem hprod_van with hXM | hGI
  · rcases hPrime.mem_or_mem hXM with hXr | hMI
    · exact hr hXr
    · exact hM_not_mem hMI
  · exact hG_not_mem hGI


-- =========================================================================
-- MODULE 4: I = ⊥ → Ext1Vanishes (conormalSheaf n ⊥ _)
-- =========================================================================

private abbrev BaseVar (n : ℕ) (r : Fin (n + 1)) := {i : Fin (n + 1) // i ≠ r}

private abbrev BaseRing (n : ℕ) (r : Fin (n + 1)) := MvPolynomial (BaseVar n r) ℂ

private noncomputable def xBase (n : ℕ) (r i : Fin (n + 1)) : BaseRing n r :=
  if h : i = r then 1 else MvPolynomial.X ⟨i, h⟩

private lemma xBase_self (n : ℕ) (r : Fin (n + 1)) : xBase n r r = 1 :=
  dif_pos rfl

private lemma xBase_ne (n : ℕ) (r i : Fin (n + 1)) (h : i ≠ r) :
    xBase n r i = MvPolynomial.X ⟨i, h⟩ :=
  dif_neg h

private lemma xBase_ne_zero (n : ℕ) (r i : Fin (n + 1)) : xBase n r i ≠ 0 := by
  by_cases h : i = r
  · subst h; rw [xBase_self]; exact one_ne_zero
  · rw [xBase_ne n r i h]; exact MvPolynomial.X_ne_zero _

private noncomputable def basePowMem (n : ℕ) (r s : Fin (n + 1)) (k : ℕ) :
    Submonoid.powers (xBase n r s) :=
  ⟨xBase n r s ^ k, ⟨k, rfl⟩⟩

private noncomputable def chartToBase (n : ℕ) (r : Fin (n + 1)) :
    ChartRing n r →+* BaseRing n r :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun v =>
    match v with
    | Sum.inl i => MvPolynomial.X i
    | Sum.inr _ => 0

private noncomputable def baseToChart (n : ℕ) (r : Fin (n + 1)) :
    BaseRing n r →+* ChartRing n r :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i => MvPolynomial.X (Sum.inl i)

private lemma chartToBase_comp_baseToChart (n : ℕ) (r : Fin (n + 1)) :
    (chartToBase n r).comp (baseToChart n r) = RingHom.id (BaseRing n r) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp [chartToBase, baseToChart]
  · simp [chartToBase, baseToChart]

private lemma chartToBase_baseToChart (n : ℕ) (r : Fin (n + 1)) (f : BaseRing n r) :
    chartToBase n r (baseToChart n r f) = f := by
  have := RingHom.congr_fun (chartToBase_comp_baseToChart n r) f
  simpa using this

private lemma chartToBase_xCoord (n : ℕ) (r i : Fin (n + 1)) :
    chartToBase n r (xCoord n r i) = xBase n r i := by
  by_cases h : i = r
  · subst h; rw [xCoord_self, xBase_self, map_one]
  · rw [xCoord_ne n r i h, xBase_ne n r i h]; simp [chartToBase]

private lemma chartToBase_xiCoord (n : ℕ) (r i : Fin (n + 1)) :
    chartToBase n r (xiCoord n r i) = 0 := by
  by_cases h : i = r
  · subst h
    rw [xiCoord_self, map_neg, map_sum]
    have h0 : ∀ j : {j : Fin (n + 1) // j ≠ i},
        chartToBase n i (X (Sum.inl j) * X (Sum.inr j)) = 0 := by
      intro j; simp [chartToBase]
    simp [h0]
  · rw [xiCoord_ne n r i h]; simp [chartToBase]

private lemma baseToChart_xBase (n : ℕ) (r i : Fin (n + 1)) :
    baseToChart n r (xBase n r i) = xCoord n r i := by
  by_cases h : i = r
  · subst h; rw [xBase_self, xCoord_self, map_one]
  · rw [xBase_ne n r i h, xCoord_ne n r i h]; simp [baseToChart]

private lemma isHomogeneousIdeal_bot (n : ℕ) :
    IsHomogeneousIdeal (⊥ : Ideal (HomogPoly n)) := by
  intro p hp d
  rw [Ideal.mem_bot] at hp
  rw [hp, map_zero]
  exact Submodule.zero_mem _

private lemma conormalSet_bot_eq (n : ℕ) :
    conormalSet (⊥ : Ideal (HomogPoly n)) = {p | p.1 ≠ 0 ∧ p.2 = 0} := by
  have hcone : coneZeroLocus (⊥ : Ideal (HomogPoly n)) = {z | z ≠ 0} := by
    ext z
    simp only [coneZeroLocus, Set.mem_ofPred_eq, Ideal.mem_bot, and_iff_left_iff_imp]
    intro _ F hF; subst hF; exact map_zero _
  have hfib : ∀ z : Fin (n + 1) → ℂ, conormalFiber (⊥ : Ideal (HomogPoly n)) z = ⊥ := by
    intro z
    rw [conormalFiber, Submodule.span_eq_bot]
    rintro v ⟨F, hF, rfl⟩
    rw [Ideal.mem_bot] at hF
    subst hF
    ext j; simp
  have hrank : ∀ z : Fin (n + 1) → ℂ, jacRank (⊥ : Ideal (HomogPoly n)) z = 0 := by
    intro z; simp [jacRank, hfib z]
  have hmax : maxJacRank (⊥ : Ideal (HomogPoly n)) = 0 := by
    unfold maxJacRank
    have hset : {k | ∃ z ∈ coneZeroLocus (⊥ : Ideal (HomogPoly n)),
        jacRank (⊥ : Ideal (HomogPoly n)) z = k} = {0} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hrank, hcone]
      constructor
      · rintro ⟨_, _, h⟩; exact h.symm
      · rintro rfl
        refine ⟨fun _ => 1, ?_, rfl⟩
        intro h0
        have := congrFun h0 0
        exact one_ne_zero this
    rw [hset, csSup_singleton]
  ext ⟨z, w⟩
  simp only [conormalSet, smoothLocus, Set.mem_ofPred_eq, hcone, hrank, hmax, hfib,
    Submodule.mem_bot, and_true]

private lemma evalChart_zero_eq (n : ℕ) (r : Fin (n + 1)) (z : Fin (n + 1) → ℂ) :
    evalChart n r z 0 =
      (MvPolynomial.eval (fun i : BaseVar n r => z i.1 / z r)).comp (chartToBase n r) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
  · simp [evalChart, chartToBase]
  · cases v with
    | inl i => simp [evalChart, chartToBase]
    | inr i => simp [evalChart, chartToBase]

private lemma mvpoly_eq_zero_of_eval_eq_zero {σ : Type*} [Fintype σ]
    {q : MvPolynomial σ ℂ} (hq : ∀ u : σ → ℂ, MvPolynomial.eval u q = 0) : q = 0 := by
  have hmem : q ∈ MvPolynomial.vanishingIdeal ℂ
      (MvPolynomial.zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ))) := by
    simp [MvPolynomial.vanishingIdeal, MvPolynomial.aeval_def, hq]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
    (Ideal.isPrime_bot (α := MvPolynomial σ ℂ)).radical, Ideal.mem_bot] at hmem
  exact hmem

private lemma mem_conormalIdeal_bot_iff (n : ℕ) (r : Fin (n + 1)) (p : ChartRing n r) :
    p ∈ conormalIdeal (⊥ : Ideal (HomogPoly n)) r ↔ chartToBase n r p = 0 := by
  rw [mem_conormalIdeal_iff, conormalSet_bot_eq]
  constructor
  · intro hp
    refine mvpoly_eq_zero_of_eval_eq_zero fun u => ?_
    let z : Fin (n + 1) → ℂ := fun i => if h : i = r then 1 else u ⟨i, h⟩
    have hzr : z r = 1 := dif_pos rfl
    have hz_ne : z ≠ 0 := fun h0 => one_ne_zero (hzr.symm.trans (congrFun h0 r))
    have hmem : (z, (0 : Fin (n + 1) → ℂ)) ∈ {q : (Fin (n + 1) → ℂ) × _ | q.1 ≠ 0 ∧ q.2 = 0} :=
      ⟨hz_ne, rfl⟩
    have hev := hp (z, 0) hmem (by change z r ≠ 0; rw [hzr]; exact one_ne_zero)
    rw [evalChart_zero_eq] at hev
    have hu : (fun i : BaseVar n r => z i.1 / z r) = u := by
      ext i
      simp only [z, dif_neg i.2, hzr, div_one]
    simpa [RingHom.comp_apply, hu] using hev
  · intro hp ⟨z, w⟩ ⟨_, hw⟩ _
    subst hw
    rw [evalChart_zero_eq, RingHom.comp_apply, hp, map_zero]

private lemma sub_baseToChart_chartToBase_mem_span_xi (n : ℕ) (r : Fin (n + 1))
    (p : ChartRing n r) :
    p - baseToChart n r (chartToBase n r p) ∈
      Ideal.span (Set.range fun j : BaseVar n r => (X (Sum.inr j) : ChartRing n r)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : baseToChart n r (chartToBase n r (C c)) = C c := by
      simp [chartToBase, baseToChart]
    rw [h, sub_self]; exact Submodule.zero_mem _
  | add p q hp hq =>
    have heq : (p + q) - baseToChart n r (chartToBase n r (p + q)) =
        (p - baseToChart n r (chartToBase n r p)) +
        (q - baseToChart n r (chartToBase n r q)) := by
      rw [map_add, map_add]; ring
    rw [heq]; exact Ideal.add_mem _ hp hq
  | mul_X p v hp =>
    cases v with
    | inl i =>
      have hv : baseToChart n r (chartToBase n r (X (Sum.inl i))) = X (Sum.inl i) := by
        simp [chartToBase, baseToChart]
      have heq : p * X (Sum.inl i) - baseToChart n r (chartToBase n r (p * X (Sum.inl i))) =
          X (Sum.inl i) * (p - baseToChart n r (chartToBase n r p)) := by
        rw [map_mul, map_mul, hv]; ring
      rw [heq]; exact Ideal.mul_mem_left _ _ hp
    | inr i =>
      have hv : chartToBase n r (X (Sum.inr i)) = 0 := by simp [chartToBase]
      rw [map_mul, hv, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span ⟨i, rfl⟩)

private lemma conormalIdeal_bot_eq_span_xi (n : ℕ) (r : Fin (n + 1)) :
    conormalIdeal (⊥ : Ideal (HomogPoly n)) r =
      Ideal.span (Set.range fun j : BaseVar n r => (X (Sum.inr j) : ChartRing n r)) := by
  apply le_antisymm
  · intro p hp
    rw [mem_conormalIdeal_bot_iff] at hp
    have h := sub_baseToChart_chartToBase_mem_span_xi n r p
    rw [hp, map_zero, sub_zero] at h
    exact h
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change X (Sum.inr j) ∈ conormalIdeal (⊥ : Ideal (HomogPoly n)) r
    rw [mem_conormalIdeal_bot_iff]
    simp [chartToBase]

-- -------------------------------------------------------------------------
-- Identification of ChartRing n r ⧸ conormalIdeal ⊥ r with BaseRing n r
-- -------------------------------------------------------------------------

private noncomputable def quotToBase (n : ℕ) (r : Fin (n + 1)) :
    (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r) →+* BaseRing n r :=
  Ideal.Quotient.lift (conormalIdeal (⊥ : Ideal (HomogPoly n)) r) (chartToBase n r)
    (fun p hp => (mem_conormalIdeal_bot_iff n r p).mp hp)

private noncomputable def baseToQuot (n : ℕ) (r : Fin (n + 1)) :
    BaseRing n r →+* (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r) :=
  (Ideal.Quotient.mk (conormalIdeal (⊥ : Ideal (HomogPoly n)) r)).comp (baseToChart n r)

private lemma quotToBase_mk (n : ℕ) (r : Fin (n + 1)) (p : ChartRing n r) :
    quotToBase n r (Ideal.Quotient.mk (conormalIdeal (⊥ : Ideal (HomogPoly n)) r) p) =
      chartToBase n r p := rfl

private lemma quotToBase_baseToQuot (n : ℕ) (r : Fin (n + 1)) (f : BaseRing n r) :
    quotToBase n r (baseToQuot n r f) = f := by
  change chartToBase n r (baseToChart n r f) = f
  exact chartToBase_baseToChart n r f

private lemma baseToQuot_quotToBase (n : ℕ) (r : Fin (n + 1))
    (x : ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r) :
    baseToQuot n r (quotToBase n r x) = x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  change Ideal.Quotient.mk (conormalIdeal (⊥ : Ideal (HomogPoly n)) r)
      (baseToChart n r (chartToBase n r p)) =
    Ideal.Quotient.mk (conormalIdeal (⊥ : Ideal (HomogPoly n)) r) p
  rw [eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    mem_conormalIdeal_bot_iff, map_sub, chartToBase_baseToChart, sub_self]

private lemma quotToBase_smul (n : ℕ) (r : Fin (n + 1)) (p : ChartRing n r)
    (x : ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r) :
    quotToBase n r (p • x) = chartToBase n r p * quotToBase n r x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨q, rfl⟩
  rw [quot_smul_mk, quotToBase_mk, quotToBase_mk, map_mul]

private lemma baseToQuot_mul_eq_smul (n : ℕ) (r : Fin (n + 1)) (f g : BaseRing n r) :
    baseToQuot n r (f * g) = baseToChart n r f • baseToQuot n r g := by
  change Ideal.Quotient.mk _ (baseToChart n r (f * g)) =
    baseToChart n r f • Ideal.Quotient.mk _ (baseToChart n r g)
  rw [quot_smul_mk, map_mul]

-- -------------------------------------------------------------------------
-- Base overlap & triple rings and transition isomorphisms
-- -------------------------------------------------------------------------

private abbrev BaseOverlap (n : ℕ) (r s : Fin (n + 1)) :=
  Localization.Away (xBase n r s)

private abbrev BaseTriple (n : ℕ) (r s t : Fin (n + 1)) :=
  Localization.Away (xBase n r s * xBase n r t)

private lemma algebraMap_baseOverlap_injective (n : ℕ) (r s : Fin (n + 1)) :
    Function.Injective (algebraMap (BaseRing n r) (BaseOverlap n r s)) := by
  refine IsLocalization.injective (M := Submonoid.powers (xBase n r s)) (BaseOverlap n r s) ?_
  rw [Submonoid.powers_le]
  exact mem_nonZeroDivisors_of_ne_zero (xBase_ne_zero n r s)

private lemma algebraMap_baseTriple_injective (n : ℕ) (r s t : Fin (n + 1)) :
    Function.Injective (algebraMap (BaseRing n r) (BaseTriple n r s t)) := by
  refine IsLocalization.injective
    (M := Submonoid.powers (xBase n r s * xBase n r t)) (BaseTriple n r s t) ?_
  rw [Submonoid.powers_le]
  exact mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (xBase_ne_zero n r s) (xBase_ne_zero n r t))

private lemma exists_base_mk'_pow (n : ℕ) (r s : Fin (n + 1)) (q : BaseOverlap n r s) :
    ∃ (f : BaseRing n r) (k : ℕ),
      q = IsLocalization.mk' (BaseOverlap n r s) f (basePowMem n r s k) := by
  rcases IsLocalization.mk'_surjective (Submonoid.powers (xBase n r s)) q with ⟨⟨f, u⟩, hq⟩
  rcases u with ⟨_, k, rfl⟩
  exact ⟨f, k, hq.symm⟩

private lemma base_mk'_add_same (n : ℕ) (r s : Fin (n + 1)) (a b : BaseRing n r) (k : ℕ) :
    IsLocalization.mk' (BaseOverlap n r s) (a + b) (basePowMem n r s k) =
      IsLocalization.mk' (BaseOverlap n r s) a (basePowMem n r s k) +
        IsLocalization.mk' (BaseOverlap n r s) b (basePowMem n r s k) := by
  symm
  rw [IsLocalization.eq_mk'_iff_mul_eq, add_mul,
    IsLocalization.mk'_spec (S := BaseOverlap n r s) a (basePowMem n r s k),
    IsLocalization.mk'_spec (S := BaseOverlap n r s) b (basePowMem n r s k),
    map_add]

private noncomputable def baseChartToOverlapVar (n : ℕ) (r s : Fin (n + 1)) :
    BaseVar n s → BaseOverlap n r s := fun i =>
  algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r i.1) *
    IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s)

private noncomputable def baseChartToOverlap (n : ℕ) (r s : Fin (n + 1)) :
    BaseRing n s →+* BaseOverlap n r s :=
  MvPolynomial.eval₂Hom
    ((algebraMap (BaseRing n r) (BaseOverlap n r s)).comp MvPolynomial.C)
    (baseChartToOverlapVar n r s)

private lemma baseChartToOverlap_C (n : ℕ) (r s : Fin (n + 1)) (c : ℂ) :
    baseChartToOverlap n r s (C c) = algebraMap (BaseRing n r) (BaseOverlap n r s) (C c) := by
  unfold baseChartToOverlap; exact MvPolynomial.eval₂Hom_C _ _ c

private lemma baseChartToOverlap_xBase (n : ℕ) (r s i : Fin (n + 1)) :
    baseChartToOverlap n r s (xBase n s i) =
      algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r i) *
        IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s) := by
  by_cases h : i = s
  · subst h
    rw [xBase_self, map_one, IsLocalization.Away.mul_invSelf]
  · rw [xBase_ne n s i h]
    unfold baseChartToOverlap
    exact MvPolynomial.eval₂Hom_X' _ (baseChartToOverlapVar n r s) ⟨i, h⟩

private lemma isUnit_baseChartToOverlap_xBase (n : ℕ) (r s : Fin (n + 1)) :
    IsUnit (baseChartToOverlap n r s (xBase n s r)) := by
  rw [baseChartToOverlap_xBase, xBase_self, map_one, one_mul]
  exact isUnit_iff_exists_inv.mpr
    ⟨algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s),
     (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf (S := BaseOverlap n r s) (xBase n r s))⟩

private noncomputable def baseOverlapHom (n : ℕ) (r s : Fin (n + 1)) :
    BaseOverlap n s r →+* BaseOverlap n r s :=
  IsLocalization.lift (M := Submonoid.powers (xBase n s r))
    (g := baseChartToOverlap n r s)
    (fun y => by
      rcases y.2 with ⟨k, hk⟩
      rw [← hk, map_pow]
      exact (isUnit_baseChartToOverlap_xBase n r s).pow k)

private lemma baseOverlapHom_algebraMap (n : ℕ) (r s : Fin (n + 1)) (f : BaseRing n s) :
    baseOverlapHom n r s (algebraMap (BaseRing n s) (BaseOverlap n s r) f) =
      baseChartToOverlap n r s f :=
  IsLocalization.lift_eq _ f

private lemma baseOverlapHom_invSelf (n : ℕ) (r s : Fin (n + 1)) :
    baseOverlapHom n r s (IsLocalization.Away.invSelf (S := BaseOverlap n s r) (xBase n s r)) =
      algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s) := by
  have hmul : baseOverlapHom n r s
        (algebraMap (BaseRing n s) (BaseOverlap n s r) (xBase n s r)) *
      baseOverlapHom n r s
        (IsLocalization.Away.invSelf (S := BaseOverlap n s r) (xBase n s r)) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [baseOverlapHom_algebraMap, baseChartToOverlap_xBase, xBase_self, map_one, one_mul] at hmul
  have h1 := IsLocalization.Away.mul_invSelf (S := BaseOverlap n r s) (xBase n r s)
  linear_combination
    algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s) * hmul -
    baseOverlapHom n r s
      (IsLocalization.Away.invSelf (S := BaseOverlap n s r) (xBase n s r)) * h1

private lemma baseOverlapHom_self (n : ℕ) (r : Fin (n + 1)) :
    baseOverlapHom n r r = RingHom.id (BaseOverlap n r r) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (xBase n r r)) ?_
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp [baseOverlapHom_algebraMap, baseChartToOverlap_C]
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply, baseOverlapHom_algebraMap,
      ← xBase_ne n r i.1 i.2, baseChartToOverlap_xBase]
    have hinv : IsLocalization.Away.invSelf (S := BaseOverlap n r r) (xBase n r r) = 1 := by
      have h := IsLocalization.Away.mul_invSelf (S := BaseOverlap n r r) (xBase n r r)
      have hx1 : algebraMap (BaseRing n r) (BaseOverlap n r r) (xBase n r r) = 1 :=
        (congrArg (algebraMap (BaseRing n r) (BaseOverlap n r r)) (xBase_self n r)).trans
          (map_one _)
      rw [hx1, one_mul] at h
      exact h
    rw [hinv, mul_one]

private lemma baseOverlapHom_comp_inv (n : ℕ) (r s : Fin (n + 1)) :
    (baseOverlapHom n r s).comp (baseOverlapHom n s r) = RingHom.id (BaseOverlap n r s) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (xBase n r s)) ?_
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp [baseOverlapHom_algebraMap, baseChartToOverlap_C]
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply,
      baseOverlapHom_algebraMap, ← xBase_ne n r i.1 i.2, baseChartToOverlap_xBase, map_mul,
      baseOverlapHom_algebraMap, baseOverlapHom_invSelf, baseChartToOverlap_xBase]
    have h1 := IsLocalization.Away.mul_invSelf (S := BaseOverlap n r s) (xBase n r s)
    linear_combination algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r i.1) * h1

private lemma isUnit_toBaseTriple_left (n : ℕ) (r s t : Fin (n + 1)) :
    IsUnit (algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r s)) :=
  isUnit_iff_exists_inv.mpr
    ⟨algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r t) *
      IsLocalization.Away.invSelf (S := BaseTriple n r s t) (xBase n r s * xBase n r t),
     by
       rw [← mul_assoc, ← map_mul]
       exact IsLocalization.Away.mul_invSelf (S := BaseTriple n r s t)
         (xBase n r s * xBase n r t)⟩

private lemma isUnit_toBaseTriple_right (n : ℕ) (r s t : Fin (n + 1)) :
    IsUnit (algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r t)) :=
  isUnit_iff_exists_inv.mpr
    ⟨algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r s) *
      IsLocalization.Away.invSelf (S := BaseTriple n r s t) (xBase n r s * xBase n r t),
     by
       rw [← mul_assoc, mul_comm (algebraMap _ _ (xBase n r t)), ← map_mul]
       exact IsLocalization.Away.mul_invSelf (S := BaseTriple n r s t)
         (xBase n r s * xBase n r t)⟩

private noncomputable def toBaseTripleL (n : ℕ) (r s t : Fin (n + 1)) :
    BaseOverlap n r s →+* BaseTriple n r s t :=
  IsLocalization.lift (M := Submonoid.powers (xBase n r s))
    (g := algebraMap (BaseRing n r) (BaseTriple n r s t))
    (fun y => by
      rcases y.2 with ⟨k, hk⟩
      rw [← hk, map_pow]
      exact (isUnit_toBaseTriple_left n r s t).pow k)

private noncomputable def toBaseTripleR (n : ℕ) (r s t : Fin (n + 1)) :
    BaseOverlap n r t →+* BaseTriple n r s t :=
  IsLocalization.lift (M := Submonoid.powers (xBase n r t))
    (g := algebraMap (BaseRing n r) (BaseTriple n r s t))
    (fun y => by
      rcases y.2 with ⟨k, hk⟩
      rw [← hk, map_pow]
      exact (isUnit_toBaseTriple_right n r s t).pow k)

private lemma toBaseTripleL_invSelf (n : ℕ) (r s t : Fin (n + 1)) :
    toBaseTripleL n r s t (IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s)) *
      algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r s) = 1 := by
  have h1 : toBaseTripleL n r s t
      (algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s)) =
      algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r s) :=
    IsLocalization.lift_eq _ _
  have h := congrArg (toBaseTripleL n r s t)
    (IsLocalization.Away.mul_invSelf (S := BaseOverlap n r s) (xBase n r s))
  rw [map_mul, map_one, h1, mul_comm] at h
  exact h

private lemma toBaseTripleR_invSelf (n : ℕ) (r s t : Fin (n + 1)) :
    toBaseTripleR n r s t (IsLocalization.Away.invSelf (S := BaseOverlap n r t) (xBase n r t)) *
      algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r t) = 1 := by
  have h1 : toBaseTripleR n r s t
      (algebraMap (BaseRing n r) (BaseOverlap n r t) (xBase n r t)) =
      algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r t) :=
    IsLocalization.lift_eq _ _
  have h := congrArg (toBaseTripleR n r s t)
    (IsLocalization.Away.mul_invSelf (S := BaseOverlap n r t) (xBase n r t))
  rw [map_mul, map_one, h1, mul_comm] at h
  exact h

private noncomputable def baseOverlapToTripleMid (n : ℕ) (r s t : Fin (n + 1)) :
    BaseOverlap n s t →+* BaseTriple n r s t :=
  IsLocalization.lift (M := Submonoid.powers (xBase n s t))
    (g := (toBaseTripleL n r s t).comp (baseChartToOverlap n r s))
    (fun y => by
      rcases y.2 with ⟨k, hk⟩
      rw [← hk, map_pow]
      refine IsUnit.pow k ?_
      rw [RingHom.comp_apply, baseChartToOverlap_xBase, map_mul]
      have hL1 : toBaseTripleL n r s t
          (algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r t)) =
          algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r t) :=
        IsLocalization.lift_eq _ _
      rw [hL1]
      exact (isUnit_toBaseTriple_right n r s t).mul
        (isUnit_iff_exists_inv.mpr ⟨_, toBaseTripleL_invSelf n r s t⟩))

private lemma baseOverlapHom_triple_comm (n : ℕ) (r s t : Fin (n + 1)) (f : BaseRing n t) :
    baseOverlapToTripleMid n r s t (baseChartToOverlap n s t f) =
      toBaseTripleR n r s t (baseChartToOverlap n r t f) := by
  have hEq : (baseOverlapToTripleMid n r s t).comp (baseChartToOverlap n s t) =
      (toBaseTripleR n r s t).comp (baseChartToOverlap n r t) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, baseChartToOverlap_C]
      have h1 : baseOverlapToTripleMid n r s t
          (algebraMap (BaseRing n s) (BaseOverlap n s t) (C c)) =
          toBaseTripleL n r s t (baseChartToOverlap n r s (C c)) := IsLocalization.lift_eq _ _
      rw [h1, baseChartToOverlap_C]
      have h2 : toBaseTripleL n r s t (algebraMap (BaseRing n r) (BaseOverlap n r s) (C c)) =
          algebraMap (BaseRing n r) (BaseTriple n r s t) (C c) := IsLocalization.lift_eq _ _
      have h3 : toBaseTripleR n r s t (algebraMap (BaseRing n r) (BaseOverlap n r t) (C c)) =
          algebraMap (BaseRing n r) (BaseTriple n r s t) (C c) := IsLocalization.lift_eq _ _
      rw [h2, h3]
    · simp only [RingHom.comp_apply, ← xBase_ne n t i.1 i.2, baseChartToOverlap_xBase, map_mul]
      have hM1 : baseOverlapToTripleMid n r s t
          (algebraMap (BaseRing n s) (BaseOverlap n s t) (xBase n s i.1)) =
          toBaseTripleL n r s t (baseChartToOverlap n r s (xBase n s i.1)) :=
        IsLocalization.lift_eq _ _
      have hL1 : ∀ j, toBaseTripleL n r s t
          (algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r j)) =
          algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r j) :=
        fun j => IsLocalization.lift_eq _ _
      have hR1 : toBaseTripleR n r s t
          (algebraMap (BaseRing n r) (BaseOverlap n r t) (xBase n r i.1)) =
          algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r i.1) :=
        IsLocalization.lift_eq _ _
      have hMinv : baseOverlapToTripleMid n r s t
            (IsLocalization.Away.invSelf (S := BaseOverlap n s t) (xBase n s t)) *
          (algebraMap (BaseRing n r) (BaseTriple n r s t) (xBase n r t) *
            toBaseTripleL n r s t
              (IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s))) = 1 := by
        have h := congrArg (baseOverlapToTripleMid n r s t)
          (IsLocalization.Away.mul_invSelf (S := BaseOverlap n s t) (xBase n s t))
        rw [map_mul, map_one] at h
        have hMt : baseOverlapToTripleMid n r s t
            (algebraMap (BaseRing n s) (BaseOverlap n s t) (xBase n s t)) =
            toBaseTripleL n r s t (baseChartToOverlap n r s (xBase n s t)) :=
          IsLocalization.lift_eq _ _
        rw [hMt, baseChartToOverlap_xBase, map_mul, hL1 t] at h
        rwa [mul_comm] at h
      rw [hM1, baseChartToOverlap_xBase, map_mul, hL1 i.1, hR1]
      have hRt := toBaseTripleR_invSelf n r s t
      set A := algebraMap (BaseRing n r) (BaseTriple n r s t)
      set invLs := toBaseTripleL n r s t
        (IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s))
      set invRt := toBaseTripleR n r s t
        (IsLocalization.Away.invSelf (S := BaseOverlap n r t) (xBase n r t))
      set invM := baseOverlapToTripleMid n r s t
        (IsLocalization.Away.invSelf (S := BaseOverlap n s t) (xBase n s t))
      have hrel : invLs * invM = invRt := by
        linear_combination invRt * hMinv - invLs * invM * hRt
      calc
        A (xBase n r i.1) * invLs * invM = A (xBase n r i.1) * (invLs * invM) := by ring
        _ = A (xBase n r i.1) * invRt := by rw [hrel]
  exact RingHom.congr_fun hEq f

private lemma baseOverlapToTripleMid_injective (n : ℕ) (r s t : Fin (n + 1)) :
    Function.Injective (baseOverlapToTripleMid n r s t) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  rcases exists_base_mk'_pow n s t q with ⟨f, k, rfl⟩
  have hsp : IsLocalization.mk' (BaseOverlap n s t) f (basePowMem n s t k) *
      algebraMap (BaseRing n s) (BaseOverlap n s t) (xBase n s t ^ k) =
      algebraMap (BaseRing n s) (BaseOverlap n s t) f :=
    IsLocalization.mk'_spec (S := BaseOverlap n s t) f (basePowMem n s t k)
  have hf0 : baseOverlapToTripleMid n r s t (algebraMap _ _ f) = 0 := by
    rw [← hsp, map_mul, hq, zero_mul]
  have hL0 : toBaseTripleL n r s t (baseChartToOverlap n r s f) = 0 := by
    have hl : baseOverlapToTripleMid n r s t (algebraMap _ _ f) =
        toBaseTripleL n r s t (baseChartToOverlap n r s f) := IsLocalization.lift_eq _ f
    rwa [hl] at hf0
  rcases exists_base_mk'_pow n r s (baseChartToOverlap n r s f) with ⟨h, d, hh⟩
  have hsp2 : IsLocalization.mk' (BaseOverlap n r s) h (basePowMem n r s d) *
      algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s ^ d) =
      algebraMap (BaseRing n r) (BaseOverlap n r s) h :=
    IsLocalization.mk'_spec (S := BaseOverlap n r s) h (basePowMem n r s d)
  have hh0 : algebraMap (BaseRing n r) (BaseTriple n r s t) h = 0 := by
    have hl : toBaseTripleL n r s t (algebraMap _ _ h) =
        algebraMap (BaseRing n r) (BaseTriple n r s t) h := IsLocalization.lift_eq _ h
    rw [← hl, ← hsp2, map_mul, ← hh, hL0, zero_mul]
  have hh_zero : h = 0 := algebraMap_baseTriple_injective n r s t (hh0.trans (map_zero _).symm)
  have hcf0 : baseChartToOverlap n r s f = 0 := by
    rw [hh, hh_zero, IsLocalization.mk'_zero]
  have halg0 : algebraMap (BaseRing n s) (BaseOverlap n s r) f = 0 := by
    have hc := congrFun (congrArg DFunLike.coe (baseOverlapHom_comp_inv n s r))
      (algebraMap (BaseRing n s) (BaseOverlap n s r) f)
    simp only [RingHom.comp_apply, RingHom.id_apply, baseOverlapHom_algebraMap, hcf0,
      map_zero] at hc
    exact hc.symm
  have hf_zero : f = 0 :=
    algebraMap_baseOverlap_injective n s r (halg0.trans (map_zero _).symm)
  rw [hf_zero, IsLocalization.mk'_zero]

-- -------------------------------------------------------------------------
-- Bridges between OverlapRing / OverlapMod (𝒪_{ℙⁿ}) and BaseOverlap
-- -------------------------------------------------------------------------

private noncomputable def overlapToBase (n : ℕ) (r s : Fin (n + 1)) :
    OverlapRing n r s →+* BaseOverlap n r s :=
  IsLocalization.lift (M := Submonoid.powers (xCoord n r s))
    (g := (algebraMap (BaseRing n r) (BaseOverlap n r s)).comp (chartToBase n r))
    (fun y => by
      rcases y.2 with ⟨k, hk⟩
      rw [← hk, map_pow, RingHom.comp_apply, chartToBase_xCoord]
      exact (IsLocalization.map_units (BaseOverlap n r s)
        ⟨xBase n r s, Submonoid.mem_powers _⟩).pow k)

private noncomputable def baseToOverlap (n : ℕ) (r s : Fin (n + 1)) :
    BaseOverlap n r s →+* OverlapRing n r s :=
  IsLocalization.lift (M := Submonoid.powers (xBase n r s))
    (g := (algebraMap (ChartRing n r) (OverlapRing n r s)).comp (baseToChart n r))
    (fun y => by
      rcases y.2 with ⟨k, hk⟩
      rw [← hk, map_pow, RingHom.comp_apply, baseToChart_xBase]
      exact (IsLocalization.map_units (OverlapRing n r s)
        ⟨xCoord n r s, Submonoid.mem_powers _⟩).pow k)

private lemma overlapToBase_algebraMap (n : ℕ) (r s : Fin (n + 1)) (p : ChartRing n r) :
    overlapToBase n r s (algebraMap (ChartRing n r) (OverlapRing n r s) p) =
      algebraMap (BaseRing n r) (BaseOverlap n r s) (chartToBase n r p) :=
  IsLocalization.lift_eq _ p

private lemma baseToOverlap_algebraMap (n : ℕ) (r s : Fin (n + 1)) (f : BaseRing n r) :
    baseToOverlap n r s (algebraMap (BaseRing n r) (BaseOverlap n r s) f) =
      algebraMap (ChartRing n r) (OverlapRing n r s) (baseToChart n r f) :=
  IsLocalization.lift_eq _ f

private lemma overlapToBase_baseToOverlap (n : ℕ) (r s : Fin (n + 1)) (b : BaseOverlap n r s) :
    overlapToBase n r s (baseToOverlap n r s b) = b := by
  have h : (overlapToBase n r s).comp (baseToOverlap n r s) = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (xBase n r s)) ?_
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [RingHom.comp_apply, baseToOverlap_algebraMap, overlapToBase_algebraMap,
        chartToBase_baseToChart]
    · simp [RingHom.comp_apply, baseToOverlap_algebraMap, overlapToBase_algebraMap,
        chartToBase_baseToChart]
  exact RingHom.congr_fun h b

private lemma overlapToBase_invSelf (n : ℕ) (r s : Fin (n + 1)) :
    overlapToBase n r s (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) =
      IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s) := by
  have h1 := congrArg (overlapToBase n r s)
    (IsLocalization.Away.mul_invSelf (S := OverlapRing n r s) (xCoord n r s))
  rw [map_mul, map_one, overlapToBase_algebraMap, chartToBase_xCoord] at h1
  have h2 := IsLocalization.Away.mul_invSelf (S := BaseOverlap n r s) (xBase n r s)
  linear_combination
    IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s) * h1 -
    overlapToBase n r s (IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s)) * h2

private lemma overlapToBase_overlapHom (n : ℕ) (r s : Fin (n + 1)) (q : OverlapRing n s r) :
    overlapToBase n r s (overlapHom n r s q) = baseOverlapHom n r s (overlapToBase n s r q) := by
  have h : (overlapToBase n r s).comp (overlapHom n r s) =
      (baseOverlapHom n r s).comp (overlapToBase n s r) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (xCoord n s r)) ?_
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, overlapHom_algebraMap, chartToOverlap_C,
        overlapToBase_algebraMap, baseOverlapHom_algebraMap]
      have hc1 : chartToBase n r (C c) = C c := by simp [chartToBase]
      have hc2 : chartToBase n s (C c) = C c := by simp [chartToBase]
      rw [hc1, hc2, baseChartToOverlap_C]
    · cases v with
      | inl i =>
        simp only [RingHom.comp_apply, overlapHom_algebraMap, chartToOverlap_X_inl, map_mul,
          overlapToBase_algebraMap, overlapToBase_invSelf, chartToBase_xCoord,
          baseOverlapHom_algebraMap]
        have hx : chartToBase n s (X (Sum.inl i)) = xBase n s i.1 := by
          rw [xBase_ne n s i.1 i.2]; simp [chartToBase]
        rw [hx, baseChartToOverlap_xBase]
      | inr i =>
        simp only [RingHom.comp_apply, overlapHom_algebraMap, chartToOverlap_X_inr,
          overlapToBase_algebraMap, map_mul, chartToBase_xiCoord, mul_zero, map_zero]
        have hx : chartToBase n s (X (Sum.inr i)) = 0 := by simp [chartToBase]
        rw [hx, map_zero, map_zero]
  exact RingHom.congr_fun h q

private noncomputable def baseToLocQuot (n : ℕ) (r s : Fin (n + 1)) (b : BaseOverlap n r s) :
    OverlapMod n r s (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r) :=
  baseToOverlap n r s b • oneLoc (⊥ : Ideal (HomogPoly n)) r s

private noncomputable def locQuotToBase (n : ℕ) (r s : Fin (n + 1))
    (m : OverlapMod n r s (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r)) :
    BaseOverlap n r s :=
  LocalizedModule.liftOn m
    (fun p => overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 p.2) *
      algebraMap (BaseRing n r) (BaseOverlap n r s) (quotToBase n r p.1))
    (fun ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ hrel => by
      rcases hrel with ⟨w, hw⟩
      have hw' : w.1 • u₂.1 • x₁ = w.1 • u₁.1 • x₂ := hw
      have hq := congrArg
        (fun z => algebraMap (BaseRing n r) (BaseOverlap n r s) (quotToBase n r z)) hw'
      simp only [quotToBase_smul, map_mul] at hq
      have hu : ∀ v : Submonoid.powers (xCoord n r s),
          overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 v) *
            algebraMap (BaseRing n r) (BaseOverlap n r s) (chartToBase n r v.1) = 1 := by
        intro v
        rw [← overlapToBase_algebraMap, ← map_mul,
          IsLocalization.mk'_spec (S := OverlapRing n r s) 1 v, map_one, map_one]
      let qw := overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 w)
      let q1 := overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 u₁)
      let q2 := overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 u₂)
      let cw := algebraMap (BaseRing n r) (BaseOverlap n r s) (chartToBase n r w.1)
      let c1 := algebraMap (BaseRing n r) (BaseOverlap n r s) (chartToBase n r u₁.1)
      let c2 := algebraMap (BaseRing n r) (BaseOverlap n r s) (chartToBase n r u₂.1)
      let z1 := algebraMap (BaseRing n r) (BaseOverlap n r s) (quotToBase n r x₁)
      let z2 := algebraMap (BaseRing n r) (BaseOverlap n r s) (quotToBase n r x₂)
      calc
        q1 * z1 = (qw * cw) * (q2 * c2) * (q1 * z1) := by rw [hu w, hu u₂, one_mul, one_mul]
        _ = (qw * q2 * q1) * (cw * (c2 * z1)) := by ring
        _ = (qw * q2 * q1) * (cw * (c1 * z2)) := by rw [hq]
        _ = (qw * cw) * (q1 * c1) * (q2 * z2) := by ring
        _ = q2 * z2 := by rw [hu w, hu u₁, one_mul, one_mul])

private lemma locQuotToBase_mk (n : ℕ) (r s : Fin (n + 1))
    (x : ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r)
    (u : Submonoid.powers (xCoord n r s)) :
    locQuotToBase n r s (LocalizedModule.mk x u) =
      overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 u) *
        algebraMap (BaseRing n r) (BaseOverlap n r s) (quotToBase n r x) := rfl

private lemma locQuotToBase_smul (n : ℕ) (r s : Fin (n + 1)) (q : OverlapRing n r s)
    (m : OverlapMod n r s (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r)) :
    locQuotToBase n r s (q • m) = overlapToBase n r s q * locQuotToBase n r s m := by
  induction q using Localization.induction_on with
  | H p =>
    rcases p with ⟨c, v⟩
    induction m using LocalizedModule.induction_on with
    | h x u =>
      change locQuotToBase n r s (Localization.mk c v • LocalizedModule.mk x u) =
        overlapToBase n r s (Localization.mk c v) * locQuotToBase n r s (LocalizedModule.mk x u)
      rw [LocalizedModule.mk_smul_mk, locQuotToBase_mk, locQuotToBase_mk, quotToBase_smul,
        map_mul, ← overlapToBase_algebraMap, away_mk_eq_mk' c v]
      have h1 : IsLocalization.mk' (OverlapRing n r s) 1 (v * u) *
          algebraMap (ChartRing n r) (OverlapRing n r s) c =
          IsLocalization.mk' (OverlapRing n r s) c v *
            IsLocalization.mk' (OverlapRing n r s) 1 u := by
        rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n r s))
            (S := OverlapRing n r s) c, ← IsLocalization.mk'_mul, ← IsLocalization.mk'_mul,
          one_mul, mul_one, mul_one]
      calc
        overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 (v * u)) *
            (overlapToBase n r s (algebraMap _ _ c) *
              algebraMap (BaseRing n r) (BaseOverlap n r s) (quotToBase n r x))
            = overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 (v * u) *
                algebraMap _ _ c) *
              algebraMap (BaseRing n r) (BaseOverlap n r s) (quotToBase n r x) := by
              rw [map_mul]; ring
        _ = overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) c v *
              IsLocalization.mk' (OverlapRing n r s) 1 u) *
            algebraMap (BaseRing n r) (BaseOverlap n r s) (quotToBase n r x) := by rw [h1]
        _ = overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) c v) *
            (overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 u) *
              algebraMap (BaseRing n r) (BaseOverlap n r s) (quotToBase n r x)) := by
              rw [map_mul]; ring

private lemma locQuotToBase_oneLoc (n : ℕ) (r s : Fin (n + 1)) :
    locQuotToBase n r s (oneLoc (⊥ : Ideal (HomogPoly n)) r s) = 1 := by
  unfold oneLoc
  rw [locQuotToBase_mk, IsLocalization.mk'_one, map_one, map_one, map_one, map_one, one_mul]

private lemma locQuotToBase_baseToLocQuot (n : ℕ) (r s : Fin (n + 1)) (b : BaseOverlap n r s) :
    locQuotToBase n r s (baseToLocQuot n r s b) = b := by
  unfold baseToLocQuot
  rw [locQuotToBase_smul, locQuotToBase_oneLoc, mul_one, overlapToBase_baseToOverlap]

private lemma baseToLocQuot_locQuotToBase (n : ℕ) (r s : Fin (n + 1))
    (m : OverlapMod n r s (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r)) :
    baseToLocQuot n r s (locQuotToBase n r s m) = m := by
  induction m using LocalizedModule.induction_on with
  | h x u =>
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    rcases u with ⟨_, k, rfl⟩
    unfold baseToLocQuot
    rw [locQuotToBase_mk, map_mul, baseToOverlap_algebraMap]
    have hpow : overlapToBase n r s
        (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s k)) =
        IsLocalization.mk' (BaseOverlap n r s) 1 (basePowMem n r s k) := by
      have h1 := congrArg (overlapToBase n r s)
        (IsLocalization.mk'_spec (S := OverlapRing n r s) 1 (powMem n r s k))
      rw [map_mul, map_one, map_one, overlapToBase_algebraMap] at h1
      have h2 : chartToBase n r (xCoord n r s ^ k) = xBase n r s ^ k := by
        rw [map_pow, chartToBase_xCoord]
      change overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s k)) *
          algebraMap (BaseRing n r) (BaseOverlap n r s) (chartToBase n r (xCoord n r s ^ k)) = 1
        at h1
      rw [h2] at h1
      have h3 := IsLocalization.mk'_spec (S := BaseOverlap n r s) 1 (basePowMem n r s k)
      rw [map_one] at h3
      change IsLocalization.mk' (BaseOverlap n r s) 1 (basePowMem n r s k) *
          algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s ^ k) = 1 at h3
      linear_combination
        IsLocalization.mk' (BaseOverlap n r s) 1 (basePowMem n r s k) * h1 -
        overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s k)) * h3
    have hpow2 : baseToOverlap n r s
        (IsLocalization.mk' (BaseOverlap n r s) 1 (basePowMem n r s k)) =
        IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s k) := by
      have h1 := congrArg (baseToOverlap n r s)
        (IsLocalization.mk'_spec (S := BaseOverlap n r s) 1 (basePowMem n r s k))
      rw [map_mul, map_one, map_one, baseToOverlap_algebraMap] at h1
      have h2 : baseToChart n r (xBase n r s ^ k) = xCoord n r s ^ k := by
        rw [map_pow, baseToChart_xBase]
      change baseToOverlap n r s (IsLocalization.mk' (BaseOverlap n r s) 1 (basePowMem n r s k)) *
          algebraMap (ChartRing n r) (OverlapRing n r s) (baseToChart n r (xBase n r s ^ k)) = 1
        at h1
      rw [h2] at h1
      have h3 := IsLocalization.mk'_spec (S := OverlapRing n r s) 1 (powMem n r s k)
      rw [map_one] at h3
      change IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s k) *
          algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s ^ k) = 1 at h3
      linear_combination
        IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s k) * h1 -
        baseToOverlap n r s (IsLocalization.mk' (BaseOverlap n r s) 1 (basePowMem n r s k)) * h3
    change (baseToOverlap n r s (overlapToBase n r s
        (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s k))) *
      algebraMap (ChartRing n r) (OverlapRing n r s) (baseToChart n r (chartToBase n r p))) •
        oneLoc (⊥ : Ideal (HomogPoly n)) r s =
      LocalizedModule.mk (Ideal.Quotient.mk _ p) (powMem n r s k)
    rw [hpow, hpow2]
    have hmk : IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s k) *
        algebraMap (ChartRing n r) (OverlapRing n r s) (baseToChart n r (chartToBase n r p)) =
        IsLocalization.mk' (OverlapRing n r s) (baseToChart n r (chartToBase n r p))
          (powMem n r s k) := by
      rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n r s))
          (S := OverlapRing n r s), ← IsLocalization.mk'_mul, one_mul, mul_one]
    rw [hmk, mk'_smul_oneLoc]
    congr 1
    exact baseToQuot_quotToBase n r (Ideal.Quotient.mk _ p)

private lemma baseToLocQuot_add (n : ℕ) (r s : Fin (n + 1)) (b₁ b₂ : BaseOverlap n r s) :
    baseToLocQuot n r s (b₁ + b₂) = baseToLocQuot n r s b₁ + baseToLocQuot n r s b₂ := by
  unfold baseToLocQuot; rw [map_add, add_smul]

private lemma baseToLocQuot_sub (n : ℕ) (r s : Fin (n + 1)) (b₁ b₂ : BaseOverlap n r s) :
    baseToLocQuot n r s (b₁ - b₂) = baseToLocQuot n r s b₁ - baseToLocQuot n r s b₂ := by
  unfold baseToLocQuot; rw [map_sub, sub_smul]

private lemma baseToLocQuot_zero (n : ℕ) (r s : Fin (n + 1)) :
    baseToLocQuot n r s 0 = 0 := by
  unfold baseToLocQuot; rw [map_zero, zero_smul]

private lemma baseToLocQuot_algebraMap (n : ℕ) (r s : Fin (n + 1)) (f : BaseRing n r) :
    baseToLocQuot n r s (algebraMap (BaseRing n r) (BaseOverlap n r s) f) =
      LocalizedModule.mk (baseToQuot n r f) 1 := by
  unfold baseToLocQuot
  rw [baseToOverlap_algebraMap,
    ← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n r s)) (S := OverlapRing n r s),
    mk'_smul_oneLoc]
  rfl

private lemma baseToLocQuot_mk'_pow (n : ℕ) (r s : Fin (n + 1)) (f : BaseRing n r) (k : ℕ) :
    baseToLocQuot n r s (IsLocalization.mk' (BaseOverlap n r s) f (basePowMem n r s k)) =
      LocalizedModule.mk (baseToQuot n r f) (powMem n r s k) := by
  rw [← baseToLocQuot_locQuotToBase n r s (LocalizedModule.mk (baseToQuot n r f) (powMem n r s k))]
  congr 1
  rw [locQuotToBase_mk, quotToBase_baseToQuot]
  have h1 := congrArg (overlapToBase n r s)
    (IsLocalization.mk'_spec (S := OverlapRing n r s) 1 (powMem n r s k))
  rw [map_mul, map_one, map_one, overlapToBase_algebraMap] at h1
  have h2 : chartToBase n r (xCoord n r s ^ k) = xBase n r s ^ k := by
    rw [map_pow, chartToBase_xCoord]
  change overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s k)) *
      algebraMap (BaseRing n r) (BaseOverlap n r s) (chartToBase n r (xCoord n r s ^ k)) = 1 at h1
  rw [h2] at h1
  have h4 := IsLocalization.mk'_spec (S := BaseOverlap n r s) 1 (basePowMem n r s k)
  rw [map_one] at h4
  change IsLocalization.mk' (BaseOverlap n r s) 1 (basePowMem n r s k) *
      algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s ^ k) = 1 at h4
  have hpow : overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s k)) =
      IsLocalization.mk' (BaseOverlap n r s) 1 (basePowMem n r s k) := by
    linear_combination
      IsLocalization.mk' (BaseOverlap n r s) 1 (basePowMem n r s k) * h1 -
      overlapToBase n r s (IsLocalization.mk' (OverlapRing n r s) 1 (powMem n r s k)) * h4
  rw [hpow, ← IsLocalization.mk'_one (M := Submonoid.powers (xBase n r s))
      (S := BaseOverlap n r s) f, ← IsLocalization.mk'_mul, one_mul, mul_one]

private lemma conormalGlueMap_baseToLocQuot (n : ℕ) (r s : Fin (n + 1)) (b : BaseOverlap n s r) :
    conormalGlueMap (isHomogeneousIdeal_bot n) r s (baseToLocQuot n s r b) =
      baseToLocQuot n r s (baseOverlapHom n r s b) := by
  rw [← baseToLocQuot_locQuotToBase n r s
    (conormalGlueMap (isHomogeneousIdeal_bot n) r s (baseToLocQuot n s r b))]
  congr 1
  unfold baseToLocQuot
  rw [LinearMap.map_smulₛₗ]
  have hone : conormalGlueMap (isHomogeneousIdeal_bot n) r s
      (oneLoc (⊥ : Ideal (HomogPoly n)) s r) = oneLoc (⊥ : Ideal (HomogPoly n)) r s := by
    change conormalGlueMap (isHomogeneousIdeal_bot n) r s
        (LocalizedModule.mk (Ideal.Quotient.mk (conormalIdeal (⊥ : Ideal (HomogPoly n)) s) 1) 1) =
      oneLoc (⊥ : Ideal (HomogPoly n)) r s
    rw [conormalGlueMap_mk_quot, IsLocalization.mk'_one, map_one, map_one, one_smul]
  rw [hone, locQuotToBase_smul, locQuotToBase_oneLoc, mul_one, overlapToBase_overlapHom,
    overlapToBase_baseToOverlap]

-- -------------------------------------------------------------------------
-- Elementary MvPolynomial monomial & degree lemmas
-- -------------------------------------------------------------------------

private lemma X_pow_eq_monomial' {σ : Type*} (v : σ) :
    ∀ k : ℕ, (X v : MvPolynomial σ ℂ) ^ k = monomial (Finsupp.single v k) (1 : ℂ)
  | 0 => by simp [MvPolynomial.monomial_zero']
  | k + 1 => by
    rw [pow_succ, X_pow_eq_monomial' v k, MvPolynomial.X, MvPolynomial.monomial_mul,
      one_mul, ← Finsupp.single_add]

private lemma coeff_monomial_one_mul {σ : Type*} [DecidableEq σ]
    (d μ : σ →₀ ℕ) (f : MvPolynomial σ ℂ) :
    coeff μ (monomial d (1 : ℂ) * f) = if d ≤ μ then coeff (μ - d) f else 0 := by
  conv_lhs => rw [MvPolynomial.as_sum f]
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
  by_cases hle : d ≤ μ
  · rw [if_pos hle]
    by_cases hmem : μ - d ∈ f.support
    · rw [Finset.sum_eq_single (μ - d)]
      · rw [add_tsub_cancel_of_le hle, if_pos rfl]
      · intro x _ hne
        refine if_neg fun h => hne ?_
        rw [← h, add_tsub_cancel_left]
      · intro h; exact False.elim (h hmem)
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun x hx => if_neg fun h => hmem ?_
      have hEq : μ - d = x := by rw [← h, add_tsub_cancel_left]
      rwa [hEq]
  · rw [if_neg hle]
    refine Finset.sum_eq_zero fun x _ => if_neg fun h => hle ?_
    rw [← h]; exact le_self_add

private lemma coeff_X_pow_mul {σ : Type*} [DecidableEq σ] (v : σ) (k : ℕ)
    (μ : σ →₀ ℕ) (f : MvPolynomial σ ℂ) :
    coeff μ (X v ^ k * f) = if k ≤ μ v then coeff (μ - Finsupp.single v k) f else 0 := by
  rw [X_pow_eq_monomial', coeff_monomial_one_mul]
  have hiff : Finsupp.single v k ≤ μ ↔ k ≤ μ v := by
    constructor
    · intro h; simpa using h v
    · intro h w
      by_cases hw : w = v
      · subst hw; simpa using h
      · rw [Finsupp.single_eq_of_ne hw]; exact Nat.zero_le _
  by_cases h : k ≤ μ v
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

private lemma sum_le_totalDegree {σ : Type*} [Fintype σ] {f : MvPolynomial σ ℂ}
    {μ : σ →₀ ℕ} (hμ : coeff μ f ≠ 0) :
    ∑ i : σ, μ i ≤ f.totalDegree := by
  have hmem : μ ∈ f.support := MvPolynomial.mem_support_iff.mpr hμ
  have hle : μ.sum (fun _ e => e) ≤ f.totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hmem
  rwa [Finsupp.sum_fintype μ (fun _ e => e) (fun _ => rfl)] at hle

/-- Clearing denominators of `baseChartToOverlap n r s f` by `x_s ^ f.totalDegree` yields a
polynomial `g : BaseRing n r` whose every monomial has `x_s`-exponent `≤ f.totalDegree` AND
total degree `≤ f.totalDegree`. -/
private lemma baseChartToOverlap_mul_pow (n : ℕ) (r s : Fin (n + 1)) (hsr : s ≠ r)
    (f : BaseRing n s) :
    ∃ g : BaseRing n r,
      algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s ^ f.totalDegree) *
          baseChartToOverlap n r s f =
        algebraMap (BaseRing n r) (BaseOverlap n r s) g ∧
      (∀ μ : BaseVar n r →₀ ℕ, coeff μ g ≠ 0 →
        μ ⟨s, hsr⟩ ≤ f.totalDegree ∧ ∑ i : BaseVar n r, μ i ≤ f.totalDegree) := by
  classical
  set D := f.totalDegree
  let mapExp : (BaseVar n s →₀ ℕ) → (BaseVar n r →₀ ℕ) := fun ν =>
    Finsupp.single ⟨s, hsr⟩ (D - ∑ j : BaseVar n s, ν j) +
      ∑ j : BaseVar n s,
        if hj : j.1 = r then 0 else Finsupp.single ⟨j.1, hj⟩ (ν j)
  let g : BaseRing n r := ∑ ν ∈ f.support, monomial (mapExp ν) (coeff ν f)
  have hmon : ∀ ν ∈ f.support,
      algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s ^ D) *
          baseChartToOverlap n r s (monomial ν (coeff ν f)) =
        algebraMap (BaseRing n r) (BaseOverlap n r s) (monomial (mapExp ν) (coeff ν f)) := by
    intro ν hν
    have hdeg : ∑ j : BaseVar n s, ν j ≤ D :=
      sum_le_totalDegree (MvPolynomial.mem_support_iff.mp hν)
    set degν := ∑ j : BaseVar n s, ν j
    have hmon_eq : monomial ν (coeff ν f) =
        C (coeff ν f) * ∏ j : BaseVar n s, (X j : BaseRing n s) ^ ν j := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod_to :
        baseChartToOverlap n r s (∏ j : BaseVar n s, (X j : BaseRing n s) ^ ν j) =
          algebraMap (BaseRing n r) (BaseOverlap n r s)
            (∏ j : BaseVar n s, xBase n r j.1 ^ ν j) *
          IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s) ^ degν := by
      rw [map_prod, map_prod]
      have hterm : ∀ j : BaseVar n s,
          baseChartToOverlap n r s ((X j : BaseRing n s) ^ ν j) =
            algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r j.1 ^ ν j) *
            IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s) ^ ν j := by
        intro j
        rw [map_pow, ← xBase_ne n s j.1 j.2, baseChartToOverlap_xBase, mul_pow, map_pow]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hmon_eq, map_mul, baseChartToOverlap_C, hprod_to]
    have hcancel :
        algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s ^ D) *
          IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s) ^ degν =
        algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s ^ (D - degν)) := by
      have hD : D = (D - degν) + degν := (Nat.sub_add_cancel hdeg).symm
      conv_lhs => rw [hD, pow_add, map_mul]
      rw [mul_assoc, map_pow (algebraMap (BaseRing n r) (BaseOverlap n r s)) (xBase n r s) degν,
        ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    have hLHS :
        algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s ^ D) *
          (algebraMap (BaseRing n r) (BaseOverlap n r s) (C (coeff ν f)) *
            (algebraMap (BaseRing n r) (BaseOverlap n r s)
                (∏ j : BaseVar n s, xBase n r j.1 ^ ν j) *
              IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s) ^ degν)) =
        algebraMap (BaseRing n r) (BaseOverlap n r s)
          (C (coeff ν f) * xBase n r s ^ (D - degν) *
            ∏ j : BaseVar n s, xBase n r j.1 ^ ν j) := by
      calc
        _ = algebraMap (BaseRing n r) (BaseOverlap n r s) (C (coeff ν f)) *
              (algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s ^ D) *
                IsLocalization.Away.invSelf (S := BaseOverlap n r s) (xBase n r s) ^ degν) *
              algebraMap (BaseRing n r) (BaseOverlap n r s)
                (∏ j : BaseVar n s, xBase n r j.1 ^ ν j) := by ring
        _ = algebraMap (BaseRing n r) (BaseOverlap n r s) (C (coeff ν f)) *
              algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s ^ (D - degν)) *
              algebraMap (BaseRing n r) (BaseOverlap n r s)
                (∏ j : BaseVar n s, xBase n r j.1 ^ ν j) := by rw [hcancel]
        _ = _ := by simp only [map_mul]
    rw [hLHS]
    congr 1
    have hprod_mon : ∀ (t : Finset (BaseVar n s)),
        ∏ j ∈ t, xBase n r j.1 ^ ν j =
          monomial (∑ j ∈ t, if hj : j.1 = r then 0 else Finsupp.single ⟨j.1, hj⟩ (ν j))
            (1 : ℂ) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert j t hjt ih =>
        rw [Finset.prod_insert hjt, Finset.sum_insert hjt, ih]
        by_cases hj : j.1 = r
        · rw [dif_pos hj, zero_add, hj, xBase_self, one_pow, one_mul]
        · rw [dif_neg hj, xBase_ne n r j.1 hj, X_pow_eq_monomial',
            MvPolynomial.monomial_mul, one_mul]
    rw [hprod_mon Finset.univ, xBase_ne n r s hsr, X_pow_eq_monomial',
      ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
      zero_add, mul_one, mul_one]
  refine ⟨g, ?_, ?_⟩
  · conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl hmon
  · intro μ hμ
    have hcoeff : coeff μ g = ∑ ν ∈ f.support, coeff μ (monomial (mapExp ν) (coeff ν f)) := by
      simp [g, MvPolynomial.coeff_sum]
    rw [hcoeff] at hμ
    obtain ⟨ν, hν, hν_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    rw [MvPolynomial.coeff_monomial] at hν_ne
    have heq : mapExp ν = μ := by
      by_contra hne; exact hν_ne (if_neg hne)
    subst heq
    have hdeg : ∑ j : BaseVar n s, ν j ≤ D :=
      sum_le_totalDegree (MvPolynomial.mem_support_iff.mp hν)
    have hterm_s : ∀ j : BaseVar n s,
        (if hj : j.1 = r then (0 : BaseVar n r →₀ ℕ) else Finsupp.single ⟨j.1, hj⟩ (ν j))
          ⟨s, hsr⟩ = 0 := by
      intro j
      by_cases hj : j.1 = r
      · simp [hj]
      · rw [dif_neg hj, Finsupp.single_eq_of_ne]
        intro hsub; exact j.2 (congrArg Subtype.val hsub).symm
    have hs_val : mapExp ν ⟨s, hsr⟩ = D - ∑ j : BaseVar n s, ν j := by
      simp only [mapExp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.finsetSum_apply, hterm_s, Finset.sum_const_zero, add_zero]
    have hsum_val : ∑ i : BaseVar n r, mapExp ν i ≤ D := by
      have hsplit : ∑ i : BaseVar n r, mapExp ν i =
          (D - ∑ j : BaseVar n s, ν j) +
          ∑ j : BaseVar n s,
            ∑ i : BaseVar n r,
              (if hj : j.1 = r then (0 : BaseVar n r →₀ ℕ)
                else Finsupp.single ⟨j.1, hj⟩ (ν j)) i := by
        simp only [mapExp, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
          Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finsupp.finsetSum_apply]
        congr 1
        exact Finset.sum_comm
      rw [hsplit]
      have hle_j : ∑ j : BaseVar n s,
            ∑ i : BaseVar n r,
              (if hj : j.1 = r then (0 : BaseVar n r →₀ ℕ)
                else Finsupp.single ⟨j.1, hj⟩ (ν j)) i ≤
          ∑ j : BaseVar n s, ν j := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j.1 = r
        · simp [hj]
        · simp [hj, Finsupp.single_apply]
      omega
    exact ⟨by rw [hs_val]; omega, hsum_val⟩

private noncomputable def mapBackExp (n : ℕ) (s : Fin (n + 1)) (hs : s ≠ 0) (k : ℕ)
    (μ : BaseVar n 0 →₀ ℕ) : BaseVar n s →₀ ℕ :=
  Finsupp.single ⟨0, hs.symm⟩ (k - ∑ i : BaseVar n 0, μ i) +
    ∑ i : BaseVar n 0,
      if hi : i.1 = s then 0 else Finsupp.single ⟨i.1, hi⟩ (μ i)

private lemma pullback_monomial (n : ℕ) (s : Fin (n + 1)) (hs : s ≠ 0) (k : ℕ)
    (μ : BaseVar n 0 →₀ ℕ) (c : ℂ) (hdeg : ∑ i : BaseVar n 0, μ i ≤ k) :
    algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (xBase n 0 s ^ k) *
        baseChartToOverlap n 0 s (monomial (mapBackExp n s hs k μ) c) =
      algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (monomial μ c) := by
  classical
  set degμ := ∑ i : BaseVar n 0, μ i
  have hmon_prod : ∀ (t : Finset (BaseVar n 0)),
      baseChartToOverlap n 0 s
        (monomial (∑ i ∈ t, if hi : i.1 = s then 0 else Finsupp.single ⟨i.1, hi⟩ (μ i))
          (1 : ℂ)) =
      algebraMap (BaseRing n 0) (BaseOverlap n 0 s)
        (∏ i ∈ t, if i.1 = s then (1 : BaseRing n 0) else X i ^ μ i) *
      IsLocalization.Away.invSelf (S := BaseOverlap n 0 s) (xBase n 0 s) ^
        (∑ i ∈ t, if i.1 = s then 0 else μ i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert i t hit ih =>
      rw [Finset.sum_insert hit, Finset.prod_insert hit, Finset.sum_insert hit]
      by_cases hi : i.1 = s
      · simp [hi, ih]
      · rw [dif_neg hi, if_neg hi, if_neg hi, ← mul_one (1 : ℂ), ← MvPolynomial.monomial_mul,
          map_mul, ih, ← X_pow_eq_monomial', map_pow, ← xBase_ne n s i.1 hi,
          baseChartToOverlap_xBase, mul_pow, xBase_ne n 0 i.1 i.2, map_mul, map_pow, pow_add]
        have hi_eta : (⟨i.1, i.2⟩ : BaseVar n 0) = i := rfl
        rw [hi_eta]
        ring
  have hmon_split : monomial (mapBackExp n s hs k μ) c =
      C c * (X ⟨0, hs.symm⟩ : BaseRing n s) ^ (k - degμ) *
      monomial (∑ i : BaseVar n 0, if hi : i.1 = s then 0 else Finsupp.single ⟨i.1, hi⟩ (μ i))
        (1 : ℂ) := by
    unfold mapBackExp
    rw [X_pow_eq_monomial', ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul,
      MvPolynomial.monomial_mul, zero_add, mul_one, mul_one]
  have hX0 : baseChartToOverlap n 0 s ((X ⟨0, hs.symm⟩ : BaseRing n s) ^ (k - degμ)) =
      IsLocalization.Away.invSelf (S := BaseOverlap n 0 s) (xBase n 0 s) ^ (k - degμ) := by
    rw [map_pow, ← xBase_ne n s 0 hs.symm, baseChartToOverlap_xBase, xBase_self, map_one, one_mul]
  rw [hmon_split, map_mul, map_mul, baseChartToOverlap_C, hX0, hmon_prod Finset.univ]
  have hsum_split : (k - degμ) + ∑ i : BaseVar n 0, (if i.1 = s then 0 else μ i) =
      k - μ ⟨s, hs⟩ := by
    have htot : degμ = μ ⟨s, hs⟩ + ∑ i : BaseVar n 0, (if i.1 = s then 0 else μ i) := by
      have h1 : ∀ i : BaseVar n 0,
          μ i = (if i = ⟨s, hs⟩ then μ ⟨s, hs⟩ else 0) + (if i.1 = s then 0 else μ i) := by
        intro i
        by_cases hi : i.1 = s
        · have hsub : i = ⟨s, hs⟩ := Subtype.ext hi
          subst hsub; simp
        · have hsub : i ≠ ⟨s, hs⟩ := fun h => hi (congrArg Subtype.val h)
          simp [hi, hsub]
      calc
        degμ = ∑ i : BaseVar n 0,
            ((if i = ⟨s, hs⟩ then μ ⟨s, hs⟩ else 0) + (if i.1 = s then 0 else μ i)) :=
          Finset.sum_congr rfl fun i _ => h1 i
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    omega
  have hμs_le : μ ⟨s, hs⟩ ≤ k := by
    have hle : μ ⟨s, hs⟩ ≤ degμ :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  have hcancel :
      algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (xBase n 0 s ^ k) *
        (IsLocalization.Away.invSelf (S := BaseOverlap n 0 s) (xBase n 0 s) ^ (k - degμ) *
          IsLocalization.Away.invSelf (S := BaseOverlap n 0 s) (xBase n 0 s) ^
            (∑ i : BaseVar n 0, if i.1 = s then 0 else μ i)) =
      algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (xBase n 0 s ^ μ ⟨s, hs⟩) := by
    rw [← pow_add, hsum_split]
    have hpow : algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (xBase n 0 s ^ k) =
        algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (xBase n 0 s ^ μ ⟨s, hs⟩) *
          algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (xBase n 0 s) ^ (k - μ ⟨s, hs⟩) := by
      rw [← map_pow, ← map_mul, ← pow_add, Nat.add_sub_cancel' hμs_le]
    rw [hpow, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  have hprod_eq :
      xBase n 0 s ^ μ ⟨s, hs⟩ *
        ∏ i : BaseVar n 0, (if i.1 = s then (1 : BaseRing n 0) else X i ^ μ i) =
      ∏ i : BaseVar n 0, (X i : BaseRing n 0) ^ μ i := by
    have hgen : ∀ (t : Finset (BaseVar n 0)),
        (if ⟨s, hs⟩ ∈ t then xBase n 0 s ^ μ ⟨s, hs⟩ else 1) *
          ∏ i ∈ t, (if i.1 = s then (1 : BaseRing n 0) else X i ^ μ i) =
        ∏ i ∈ t, (X i : BaseRing n 0) ^ μ i := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hit ih =>
        rw [Finset.prod_insert hit, Finset.prod_insert hit]
        by_cases hi : i.1 = s
        · have hsub : i = ⟨s, hs⟩ := Subtype.ext hi
          subst hsub
          rw [if_pos (Finset.mem_insert_self _ _), if_pos rfl, one_mul, xBase_ne n 0 s hs]
          rw [if_neg hit, one_mul] at ih
          rw [ih]
        · have hne : (⟨s, hs⟩ : BaseVar n 0) ≠ i :=
            fun h => hi (congrArg Subtype.val h).symm
          have hmem : (⟨s, hs⟩ ∈ insert i t) ↔ (⟨s, hs⟩ ∈ t) := by simp [hne]
          rw [if_neg hi, show (if ⟨s, hs⟩ ∈ insert i t then xBase n 0 s ^ μ ⟨s, hs⟩ else 1) =
            (if ⟨s, hs⟩ ∈ t then xBase n 0 s ^ μ ⟨s, hs⟩ else 1) by simp [hmem]]
          calc
            _ = (X i : BaseRing n 0) ^ μ i *
                  ((if ⟨s, hs⟩ ∈ t then xBase n 0 s ^ μ ⟨s, hs⟩ else 1) *
                    ∏ j ∈ t, if j.1 = s then (1 : BaseRing n 0) else X j ^ μ j) := by ring
            _ = (X i : BaseRing n 0) ^ μ i * ∏ j ∈ t, (X j : BaseRing n 0) ^ μ j := by rw [ih]
    simpa using hgen Finset.univ
  calc
    algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (xBase n 0 s ^ k) *
        (algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (C c) *
          IsLocalization.Away.invSelf (S := BaseOverlap n 0 s) (xBase n 0 s) ^ (k - degμ) *
          (algebraMap (BaseRing n 0) (BaseOverlap n 0 s)
              (∏ i : BaseVar n 0, if i.1 = s then (1 : BaseRing n 0) else X i ^ μ i) *
            IsLocalization.Away.invSelf (S := BaseOverlap n 0 s) (xBase n 0 s) ^
              (∑ i : BaseVar n 0, if i.1 = s then 0 else μ i)))
        = algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (C c) *
          (algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (xBase n 0 s ^ k) *
            (IsLocalization.Away.invSelf (S := BaseOverlap n 0 s) (xBase n 0 s) ^ (k - degμ) *
              IsLocalization.Away.invSelf (S := BaseOverlap n 0 s) (xBase n 0 s) ^
                (∑ i : BaseVar n 0, if i.1 = s then 0 else μ i))) *
          algebraMap (BaseRing n 0) (BaseOverlap n 0 s)
            (∏ i : BaseVar n 0, if i.1 = s then (1 : BaseRing n 0) else X i ^ μ i) := by ring
    _ = algebraMap (BaseRing n 0) (BaseOverlap n 0 s)
          (C c * (xBase n 0 s ^ μ ⟨s, hs⟩ *
            ∏ i : BaseVar n 0, if i.1 = s then (1 : BaseRing n 0) else X i ^ μ i)) := by
          rw [hcancel]; simp only [map_mul]; ring
    _ = algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (monomial μ c) := by
          rw [hprod_eq, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

/-- Pullback of a polynomial `H : BaseRing n 0` of total degree `≤ k` to `BaseRing n s` (`s ≠ 0`),
giving `baseChartToOverlap n 0 s g = mk' H (x_s ^ k)`. -/
private lemma pullback_of_deg_le (n : ℕ) (s : Fin (n + 1)) (hs : s ≠ 0) (k : ℕ)
    (H : BaseRing n 0) (hH : ∀ μ : BaseVar n 0 →₀ ℕ, coeff μ H ≠ 0 → ∑ i, μ i ≤ k) :
    ∃ g : BaseRing n s,
      baseChartToOverlap n 0 s g =
        IsLocalization.mk' (BaseOverlap n 0 s) H (basePowMem n 0 s k) := by
  classical
  let g : BaseRing n s := ∑ μ ∈ H.support, monomial (mapBackExp n s hs k μ) (coeff μ H)
  have hmul :
      algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (xBase n 0 s ^ k) *
          baseChartToOverlap n 0 s g =
        algebraMap (BaseRing n 0) (BaseOverlap n 0 s) H := by
    conv_rhs => rw [MvPolynomial.as_sum H]
    simp only [g, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ hμ =>
      pullback_monomial n s hs k μ (coeff μ H) (hH μ (MvPolynomial.mem_support_iff.mp hμ))
  refine ⟨g, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq]
  change baseChartToOverlap n 0 s g *
      algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (xBase n 0 s ^ k) =
    algebraMap (BaseRing n 0) (BaseOverlap n 0 s) H
  rw [mul_comm]
  exact hmul

-- -------------------------------------------------------------------------
-- Čech 1-cocycle vanishing H¹(ℙⁿ, 𝒪_{ℙⁿ}) = 0 (for n ≥ 1)
-- -------------------------------------------------------------------------

private lemma split_poly_by_var {σ : Type*} [DecidableEq σ] (v : σ) (k : ℕ)
    (A : MvPolynomial σ ℂ) :
    ∃ (P R : MvPolynomial σ ℂ),
      A = X v ^ k * P + R ∧ ∀ μ : σ →₀ ℕ, coeff μ R ≠ 0 → μ v < k := by
  classical
  let P : MvPolynomial σ ℂ :=
    ∑ μ ∈ A.support.filter (fun μ => k ≤ μ v), monomial (μ - Finsupp.single v k) (coeff μ A)
  let R : MvPolynomial σ ℂ :=
    ∑ μ ∈ A.support.filter (fun μ => ¬ k ≤ μ v), monomial μ (coeff μ A)
  refine ⟨P, R, ?_, ?_⟩
  · have hP : X v ^ k * P =
        ∑ μ ∈ A.support.filter (fun μ => k ≤ μ v), monomial μ (coeff μ A) := by
      simp only [P, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hk : k ≤ μ v := (Finset.mem_filter.mp hμ).2
      rw [X_pow_eq_monomial', MvPolynomial.monomial_mul, one_mul]
      refine congrArg (fun e => monomial e (coeff μ A)) ?_
      ext w
      by_cases hw : w = v
      · subst hw; simp [hk]
      · simp [hw]
    rw [hP, Finset.sum_filter_add_sum_filter_not]
    exact MvPolynomial.as_sum A
  · intro μ hμ
    simp only [R, MvPolynomial.coeff_sum] at hμ
    obtain ⟨ν, hν, hν_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    rw [MvPolynomial.coeff_monomial] at hν_ne
    have heq : ν = μ := by by_contra hne; exact hν_ne (if_neg hne)
    subst heq
    have hnot : ¬ k ≤ ν v := (Finset.mem_filter.mp hν).2
    omega

/-- Factored pairwise degree/coefficient analysis on `(0, r, s)` for distinct nonzero `r, s`. -/
private lemma cech_pair_bound {n : ℕ}
    (c : ∀ u v : Fin (n + 1), BaseOverlap n u v)
    (r s : {i : Fin (n + 1) // i ≠ 0}) (hrs : r ≠ s)
    (Pr Rr Ps Rs : BaseRing n 0) (kr ks : ℕ)
    (hcr : c 0 r.1 = algebraMap (BaseRing n 0) (BaseOverlap n 0 r.1) Pr +
      IsLocalization.mk' (BaseOverlap n 0 r.1) Rr (basePowMem n 0 r.1 kr))
    (hcs : c 0 s.1 = algebraMap (BaseRing n 0) (BaseOverlap n 0 s.1) Ps +
      IsLocalization.mk' (BaseOverlap n 0 s.1) Rs (basePowMem n 0 s.1 ks))
    (hRr : ∀ μ : BaseVar n 0 →₀ ℕ, coeff μ Rr ≠ 0 → μ r < kr)
    (hRs : ∀ μ : BaseVar n 0 →₀ ℕ, coeff μ Rs ≠ 0 → μ s < ks)
    (hcoc0 : toBaseTripleL n 0 r.1 s.1 (c 0 r.1) + baseOverlapToTripleMid n 0 r.1 s.1 (c r.1 s.1) =
      toBaseTripleR n 0 r.1 s.1 (c 0 s.1)) :
    (∀ ν : BaseVar n 0 →₀ ℕ, ν ≠ 0 → coeff ν Ps = coeff ν Pr) ∧
    (∀ ν : BaseVar n 0 →₀ ℕ, coeff ν Rs ≠ 0 → ∑ i : BaseVar n 0, ν i ≤ ks) := by
  classical
  rcases exists_base_mk'_pow n r.1 s.1 (c r.1 s.1) with ⟨B, m, hB⟩
  set M := B.totalDegree
  rcases baseChartToOverlap_mul_pow n 0 r.1 r.2 B with ⟨Q, hQeq, hQdeg⟩
  set Er := kr + M
  set Es := ks + m
  have hsp_r :
      toBaseTripleL n 0 r.1 s.1
          (IsLocalization.mk' (BaseOverlap n 0 r.1) Rr (basePowMem n 0 r.1 kr)) *
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) (xBase n 0 r.1 ^ kr) =
      algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) Rr := by
    have h := congrArg (toBaseTripleL n 0 r.1 s.1)
      (IsLocalization.mk'_spec (S := BaseOverlap n 0 r.1) Rr (basePowMem n 0 r.1 kr))
    have hl1 : toBaseTripleL n 0 r.1 s.1 (algebraMap _ _ (xBase n 0 r.1 ^ kr)) =
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) (xBase n 0 r.1 ^ kr) :=
      IsLocalization.lift_eq _ _
    have hl2 : toBaseTripleL n 0 r.1 s.1 (algebraMap _ _ Rr) =
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) Rr :=
      IsLocalization.lift_eq _ _
    rw [map_mul] at h
    change toBaseTripleL n 0 r.1 s.1 _ *
        toBaseTripleL n 0 r.1 s.1 (algebraMap _ _ (xBase n 0 r.1 ^ kr)) =
      toBaseTripleL n 0 r.1 s.1 (algebraMap _ _ Rr) at h
    rwa [hl1, hl2] at h
  have hsp_s :
      toBaseTripleR n 0 r.1 s.1
          (IsLocalization.mk' (BaseOverlap n 0 s.1) Rs (basePowMem n 0 s.1 ks)) *
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) (xBase n 0 s.1 ^ ks) =
      algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) Rs := by
    have h := congrArg (toBaseTripleR n 0 r.1 s.1)
      (IsLocalization.mk'_spec (S := BaseOverlap n 0 s.1) Rs (basePowMem n 0 s.1 ks))
    have hl1 : toBaseTripleR n 0 r.1 s.1 (algebraMap _ _ (xBase n 0 s.1 ^ ks)) =
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) (xBase n 0 s.1 ^ ks) :=
      IsLocalization.lift_eq _ _
    have hl2 : toBaseTripleR n 0 r.1 s.1 (algebraMap _ _ Rs) =
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) Rs :=
      IsLocalization.lift_eq _ _
    rw [map_mul] at h
    change toBaseTripleR n 0 r.1 s.1 _ *
        toBaseTripleR n 0 r.1 s.1 (algebraMap _ _ (xBase n 0 s.1 ^ ks)) =
      toBaseTripleR n 0 r.1 s.1 (algebraMap _ _ Rs) at h
    rwa [hl1, hl2] at h
  have hmid_clear :
      baseOverlapToTripleMid n 0 r.1 s.1 (c r.1 s.1) *
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1)
          (xBase n 0 r.1 ^ M * xBase n 0 s.1 ^ m) =
      algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) (xBase n 0 r.1 ^ m * Q) := by
    have hspB := congrArg (baseOverlapToTripleMid n 0 r.1 s.1)
      (IsLocalization.mk'_spec (S := BaseOverlap n r.1 s.1) B (basePowMem n r.1 s.1 m))
    rw [← hB, map_mul] at hspB
    have hM_alg : ∀ f : BaseRing n r.1,
        baseOverlapToTripleMid n 0 r.1 s.1 (algebraMap _ _ f) =
          toBaseTripleL n 0 r.1 s.1 (baseChartToOverlap n 0 r.1 f) :=
      fun f => IsLocalization.lift_eq _ f
    change baseOverlapToTripleMid n 0 r.1 s.1 (c r.1 s.1) *
        baseOverlapToTripleMid n 0 r.1 s.1 (algebraMap _ _ (xBase n r.1 s.1 ^ m)) =
      baseOverlapToTripleMid n 0 r.1 s.1 (algebraMap _ _ B) at hspB
    rw [hM_alg, hM_alg] at hspB
    have hden : toBaseTripleL n 0 r.1 s.1 (baseChartToOverlap n 0 r.1 (xBase n r.1 s.1 ^ m)) *
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) (xBase n 0 r.1 ^ m) =
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) (xBase n 0 s.1 ^ m) := by
      rw [map_pow, baseChartToOverlap_xBase, map_pow, map_mul, mul_pow]
      have hl : toBaseTripleL n 0 r.1 s.1 (algebraMap _ _ (xBase n 0 s.1)) =
          algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) (xBase n 0 s.1) :=
        IsLocalization.lift_eq _ _
      rw [hl, map_pow, map_pow, mul_assoc, ← mul_pow, toBaseTripleL_invSelf, one_pow, mul_one]
    have hnum : algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) (xBase n 0 r.1 ^ M) *
        toBaseTripleL n 0 r.1 s.1 (baseChartToOverlap n 0 r.1 B) =
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) Q := by
      have h := congrArg (toBaseTripleL n 0 r.1 s.1) hQeq
      rw [map_mul] at h
      have hl1 : toBaseTripleL n 0 r.1 s.1 (algebraMap _ _ (xBase n 0 r.1 ^ M)) =
          algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) (xBase n 0 r.1 ^ M) :=
        IsLocalization.lift_eq _ _
      have hl2 : toBaseTripleL n 0 r.1 s.1 (algebraMap _ _ Q) =
          algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) Q :=
        IsLocalization.lift_eq _ _
      rwa [hl1, hl2] at h
    have hmul := congrArg (algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1)
        (xBase n 0 r.1 ^ M * xBase n 0 r.1 ^ m) * ·) hspB
    simp only [map_mul] at hmul ⊢
    calc
      baseOverlapToTripleMid n 0 r.1 s.1 (c r.1 s.1) *
          (algebraMap _ _ (xBase n 0 r.1 ^ M) * algebraMap _ _ (xBase n 0 s.1 ^ m))
          = algebraMap _ _ (xBase n 0 r.1 ^ M) *
            (baseOverlapToTripleMid n 0 r.1 s.1 (c r.1 s.1) *
              (toBaseTripleL n 0 r.1 s.1 (baseChartToOverlap n 0 r.1 (xBase n r.1 s.1 ^ m)) *
                algebraMap _ _ (xBase n 0 r.1 ^ m))) := by rw [hden]; ring
      _ = (algebraMap _ _ (xBase n 0 r.1 ^ M) * algebraMap _ _ (xBase n 0 r.1 ^ m)) *
            (baseOverlapToTripleMid n 0 r.1 s.1 (c r.1 s.1) *
              toBaseTripleL n 0 r.1 s.1 (baseChartToOverlap n 0 r.1 (xBase n r.1 s.1 ^ m))) := by
            ring
      _ = (algebraMap _ _ (xBase n 0 r.1 ^ M) * algebraMap _ _ (xBase n 0 r.1 ^ m)) *
            toBaseTripleL n 0 r.1 s.1 (baseChartToOverlap n 0 r.1 B) := hmul
      _ = algebraMap _ _ (xBase n 0 r.1 ^ m) *
            (algebraMap _ _ (xBase n 0 r.1 ^ M) *
              toBaseTripleL n 0 r.1 s.1 (baseChartToOverlap n 0 r.1 B)) := by ring
      _ = algebraMap _ _ (xBase n 0 r.1 ^ m) * algebraMap _ _ Q := by rw [hnum]
  have hcoc := congrArg (· * algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1)
      (xBase n 0 r.1 ^ Er * xBase n 0 s.1 ^ Es)) hcoc0
  rw [hcr, hcs, map_add, map_add] at hcoc
  have hPr : toBaseTripleL n 0 r.1 s.1 (algebraMap _ _ Pr) =
      algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) Pr := IsLocalization.lift_eq _ _
  have hPs : toBaseTripleR n 0 r.1 s.1 (algebraMap _ _ Ps) =
      algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1) Ps := IsLocalization.lift_eq _ _
  rw [hPr, hPs] at hcoc
  have hpoly_alg :
      algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1)
        (X r ^ Er * X s ^ Es * (Ps - Pr) +
          X r ^ Er * X s ^ m * Rs -
          X r ^ M * X s ^ Es * Rr) =
      algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1)
        (X r ^ (kr + m) * X s ^ ks * Q) := by
    have hEr : xBase n 0 r.1 ^ Er = xBase n 0 r.1 ^ kr * xBase n 0 r.1 ^ M := pow_add _ _ _
    have hEs : xBase n 0 s.1 ^ Es = xBase n 0 s.1 ^ ks * xBase n 0 s.1 ^ m := pow_add _ _ _
    have hL1 : toBaseTripleL n 0 r.1 s.1
          (IsLocalization.mk' (BaseOverlap n 0 r.1) Rr (basePowMem n 0 r.1 kr)) *
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1)
          (xBase n 0 r.1 ^ Er * xBase n 0 s.1 ^ Es) =
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1)
          (xBase n 0 r.1 ^ M * xBase n 0 s.1 ^ Es * Rr) := by
      rw [hEr, map_mul, map_mul]
      calc
        _ = (toBaseTripleL n 0 r.1 s.1 _ * algebraMap _ _ (xBase n 0 r.1 ^ kr)) *
            (algebraMap _ _ (xBase n 0 r.1 ^ M) * algebraMap _ _ (xBase n 0 s.1 ^ Es)) := by ring
        _ = _ := by rw [hsp_r]; simp only [map_mul]; ring
    have hR1 : toBaseTripleR n 0 r.1 s.1
          (IsLocalization.mk' (BaseOverlap n 0 s.1) Rs (basePowMem n 0 s.1 ks)) *
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1)
          (xBase n 0 r.1 ^ Er * xBase n 0 s.1 ^ Es) =
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1)
          (xBase n 0 r.1 ^ Er * xBase n 0 s.1 ^ m * Rs) := by
      rw [hEs, map_mul, map_mul]
      calc
        _ = (toBaseTripleR n 0 r.1 s.1 _ * algebraMap _ _ (xBase n 0 s.1 ^ ks)) *
            (algebraMap _ _ (xBase n 0 r.1 ^ Er) * algebraMap _ _ (xBase n 0 s.1 ^ m)) := by ring
        _ = _ := by rw [hsp_s]; simp only [map_mul]; ring
    have hMid1 : baseOverlapToTripleMid n 0 r.1 s.1 (c r.1 s.1) *
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1)
          (xBase n 0 r.1 ^ Er * xBase n 0 s.1 ^ Es) =
        algebraMap (BaseRing n 0) (BaseTriple n 0 r.1 s.1)
          (xBase n 0 r.1 ^ (kr + m) * xBase n 0 s.1 ^ ks * Q) := by
      rw [hEr, hEs, map_mul, map_mul, map_mul]
      calc
        _ = (baseOverlapToTripleMid n 0 r.1 s.1 (c r.1 s.1) *
              algebraMap _ _ (xBase n 0 r.1 ^ M * xBase n 0 s.1 ^ m)) *
            (algebraMap _ _ (xBase n 0 r.1 ^ kr) * algebraMap _ _ (xBase n 0 s.1 ^ ks)) := by
            rw [map_mul]; ring
        _ = _ := by rw [hmid_clear, pow_add]; simp only [map_mul]; ring
    rw [add_mul, add_mul, add_mul, hL1, hR1, hMid1] at hcoc
    simp only [map_mul] at hcoc
    rw [← xBase_ne n 0 r.1 r.2, ← xBase_ne n 0 s.1 s.2]
    simp only [map_sub, map_add, map_mul]
    linear_combination -hcoc
  have hpoly :
      X r ^ Er * X s ^ Es * (Ps - Pr) +
        X r ^ Er * X s ^ m * Rs -
        X r ^ M * X s ^ Es * Rr =
      X r ^ (kr + m) * X s ^ ks * Q :=
    algebraMap_baseTriple_injective n 0 r.1 s.1 hpoly_alg
  have hsr : s ≠ r := hrs.symm
  have hRHS_deg : ∀ μ : BaseVar n 0 →₀ ℕ,
      coeff μ (X r ^ (kr + m) * X s ^ ks * Q) ≠ 0 →
      ∑ i : BaseVar n 0, μ i ≤ Er + Es := by
    intro μ hμ
    rw [mul_assoc, coeff_X_pow_mul] at hμ
    split_ifs at hμ with hr_le
    · rw [coeff_X_pow_mul] at hμ
      split_ifs at hμ with hs_le
      · have hQ := (hQdeg _ hμ).2
        have hsub :
            ∑ i : BaseVar n 0, (μ - Finsupp.single r (kr + m) - Finsupp.single s ks) i +
              (kr + m) + ks = ∑ i : BaseVar n 0, μ i := by
          have h1 : Finsupp.single r (kr + m) ≤ μ := by
            intro w; by_cases hw : w = r
            · subst hw; simpa using hr_le
            · rw [Finsupp.single_eq_of_ne hw]; exact Nat.zero_le _
          have h2 : Finsupp.single s ks ≤ μ - Finsupp.single r (kr + m) := by
            intro w; by_cases hw : w = s
            · subst hw; simpa using hs_le
            · rw [Finsupp.single_eq_of_ne hw]; exact Nat.zero_le _
          have hadd : (μ - Finsupp.single r (kr + m) - Finsupp.single s ks) +
              Finsupp.single r (kr + m) + Finsupp.single s ks = μ := by
            rw [add_right_comm, tsub_add_cancel_of_le h2, tsub_add_cancel_of_le h1]
          conv_rhs => rw [← hadd]
          simp [Finsupp.coe_add, Finset.sum_add_distrib, Finsupp.single_apply]
        omega
      · exact False.elim (hμ rfl)
    · exact False.elim (hμ rfl)
  have hT2_zero : ∀ μ : BaseVar n 0 →₀ ℕ, Es ≤ μ s →
      coeff μ (X r ^ Er * X s ^ m * Rs) = 0 := by
    intro μ hμs
    rw [mul_assoc, coeff_X_pow_mul]
    split_ifs with hr_le
    · rw [coeff_X_pow_mul]
      split_ifs with hs_le
      · by_contra hnz
        have hlt := hRs _ hnz
        have hval : (μ - Finsupp.single r Er - Finsupp.single s m) s = μ s - m := by
          simp [hrs]
        rw [hval] at hlt
        omega
      · rfl
    · rfl
  have hT3_zero : ∀ μ : BaseVar n 0 →₀ ℕ, Er ≤ μ r →
      coeff μ (X r ^ M * X s ^ Es * Rr) = 0 := by
    intro μ hμr
    rw [mul_assoc, coeff_X_pow_mul]
    split_ifs with hr_le
    · rw [coeff_X_pow_mul]
      split_ifs with hs_le
      · by_contra hnz
        have hlt := hRr _ hnz
        have hval : (μ - Finsupp.single r M - Finsupp.single s Es) r = μ r - M := by
          simp [hsr]
        rw [hval] at hlt
        omega
      · rfl
    · rfl
  have hT1_zero : ∀ μ : BaseVar n 0 →₀ ℕ, μ s < Es →
      coeff μ (X r ^ Er * X s ^ Es * (Ps - Pr)) = 0 := by
    intro μ hμs
    rw [mul_assoc, coeff_X_pow_mul]
    split_ifs with hr_le
    · rw [coeff_X_pow_mul]
      have hnot : ¬ Es ≤ (μ - Finsupp.single r Er) s := by
        simp [hrs]; omega
      rw [if_neg hnot]
    · rfl
  have hshift_sub : ∀ (ν : BaseVar n 0 →₀ ℕ) (a b : ℕ),
      (ν + Finsupp.single r a + Finsupp.single s b) - Finsupp.single r a - Finsupp.single s b =
        ν := by
    intro ν a b
    ext w
    simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      Finsupp.single_apply]
    by_cases hwr : r = w
    · subst hwr; simp [hsr]
    · by_cases hws : s = w
      · subst hws; simp [hwr]
      · simp [hwr, hws]
  constructor
  · intro ν hν0
    let μ : BaseVar n 0 →₀ ℕ := ν + Finsupp.single r Er + Finsupp.single s Es
    have hμr : Er ≤ μ r := by
      change Er ≤ ν r + Finsupp.single r Er r + Finsupp.single s Es r
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hrs]; omega
    have hμs : Es ≤ μ s := by
      change Es ≤ ν s + Finsupp.single r Er s + Finsupp.single s Es s
      rw [Finsupp.single_eq_of_ne hsr, Finsupp.single_eq_same]; omega
    have hν_pos : 1 ≤ ∑ i : BaseVar n 0, ν i := by
      have hex : ∃ i, ν i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hν0 (Finsupp.ext hall)
      rcases hex with ⟨i, hi⟩
      have hle := Finset.single_le_sum (f := fun j => ν j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    have hμ_sum : ∑ i : BaseVar n 0, μ i = (∑ i, ν i) + Er + Es := by
      simp [μ, Finsupp.coe_add, Finset.sum_add_distrib, Finsupp.single_apply]
    have hRHS0 : coeff μ (X r ^ (kr + m) * X s ^ ks * Q) = 0 := by
      by_contra hnz
      have hle := hRHS_deg μ hnz
      omega
    have hEq := congrArg (coeff μ) hpoly
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, hT2_zero μ hμs, hT3_zero μ hμr,
      hRHS0, add_zero, sub_zero] at hEq
    have hT1_val : coeff μ (X r ^ Er * X s ^ Es * (Ps - Pr)) = coeff ν (Ps - Pr) := by
      rw [mul_assoc, coeff_X_pow_mul, if_pos hμr, coeff_X_pow_mul]
      have hμs' : Es ≤ (μ - Finsupp.single r Er) s := by
        change Es ≤ (ν s + Finsupp.single r Er s + Finsupp.single s Es s) - Finsupp.single r Er s
        rw [Finsupp.single_eq_of_ne hsr, Finsupp.single_eq_same]; omega
      rw [if_pos hμs', hshift_sub]
    rw [hT1_val, MvPolynomial.coeff_sub, sub_eq_zero] at hEq
    exact hEq
  · intro ν hν
    have hνs : ν s < ks := hRs ν hν
    let μ : BaseVar n 0 →₀ ℕ := ν + Finsupp.single r Er + Finsupp.single s m
    have hμr : Er ≤ μ r := by
      change Er ≤ ν r + Finsupp.single r Er r + Finsupp.single s m r
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hrs]; omega
    have hμs : μ s < Es := by
      have : μ s = ν s + m := by
        change ν s + Finsupp.single r Er s + Finsupp.single s m s = ν s + m
        rw [Finsupp.single_eq_of_ne hsr, Finsupp.single_eq_same, add_zero]
      omega
    have hEq := congrArg (coeff μ) hpoly
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, hT1_zero μ hμs, hT3_zero μ hμr,
      zero_add, sub_zero] at hEq
    have hT2_val : coeff μ (X r ^ Er * X s ^ m * Rs) = coeff ν Rs := by
      rw [mul_assoc, coeff_X_pow_mul, if_pos hμr, coeff_X_pow_mul]
      have hμs' : m ≤ (μ - Finsupp.single r Er) s := by
        change m ≤ (ν s + Finsupp.single r Er s + Finsupp.single s m s) - Finsupp.single r Er s
        rw [Finsupp.single_eq_of_ne hsr, Finsupp.single_eq_same]; omega
      rw [if_pos hμs', hshift_sub]
    rw [hT2_val] at hEq
    have hRHS_ne : coeff μ (X r ^ (kr + m) * X s ^ ks * Q) ≠ 0 := by
      rw [← hEq]; exact hν
    have hle := hRHS_deg μ hRHS_ne
    have hμ_sum : ∑ i : BaseVar n 0, μ i = (∑ i, ν i) + Er + m := by
      simp [μ, Finsupp.coe_add, Finset.sum_add_distrib, Finsupp.single_apply]
    omega

private lemma cech_vanishing {n : ℕ} (hn : 1 ≤ n)
    (c : ∀ r s : Fin (n + 1), BaseOverlap n r s)
    (hc_self : ∀ r : Fin (n + 1), c r r = 0)
    (hc_cocycle : ∀ r s t : Fin (n + 1),
      toBaseTripleL n r s t (c r s) + baseOverlapToTripleMid n r s t (c s t) =
        toBaseTripleR n r s t (c r t)) :
    ∃ g : ∀ r : Fin (n + 1), BaseRing n r,
      ∀ r s : Fin (n + 1),
        c r s = baseChartToOverlap n r s (g s) -
          algebraMap (BaseRing n r) (BaseOverlap n r s) (g r) := by
  classical
  have hdec : ∀ s : {s : Fin (n + 1) // s ≠ 0},
      ∃ (P R : BaseRing n 0) (k : ℕ),
        c 0 s.1 = algebraMap (BaseRing n 0) (BaseOverlap n 0 s.1) P +
          IsLocalization.mk' (BaseOverlap n 0 s.1) R (basePowMem n 0 s.1 k) ∧
        ∀ μ : BaseVar n 0 →₀ ℕ, coeff μ R ≠ 0 → μ s < k := by
    intro s
    rcases exists_base_mk'_pow n 0 s.1 (c 0 s.1) with ⟨A, k, hA⟩
    rcases split_poly_by_var s k A with ⟨P, R, hPR, hRdeg⟩
    refine ⟨P, R, k, ?_, hRdeg⟩
    rw [hA, hPR, base_mk'_add_same]
    congr 1
    rw [eq_comm, IsLocalization.eq_mk'_iff_mul_eq]
    change algebraMap (BaseRing n 0) (BaseOverlap n 0 s.1) P *
        algebraMap (BaseRing n 0) (BaseOverlap n 0 s.1) (xBase n 0 s.1 ^ k) =
      algebraMap (BaseRing n 0) (BaseOverlap n 0 s.1) (X s ^ k * P)
    rw [← map_mul]
    apply congrArg (algebraMap (BaseRing n 0) (BaseOverlap n 0 s.1))
    rw [xBase_ne n 0 s.1 s.2, mul_comm]
  choose P R k hc0 hRdeg using hdec
  have hpair : ∀ (r s : {i : Fin (n + 1) // i ≠ 0}), r ≠ s →
      (∀ ν : BaseVar n 0 →₀ ℕ, ν ≠ 0 → coeff ν (P s) = coeff ν (P r)) ∧
      (∀ ν : BaseVar n 0 →₀ ℕ, coeff ν (R s) ≠ 0 → ∑ i : BaseVar n 0, ν i ≤ k s) :=
    fun r s hrs =>
      cech_pair_bound c r s hrs (P r) (R r) (P s) (R s) (k r) (k s)
        (hc0 r) (hc0 s) (hRdeg r) (hRdeg s) (hc_cocycle 0 r.1 s.1)
  have hR_tot : ∀ (s : {i : Fin (n + 1) // i ≠ 0}) (ν : BaseVar n 0 →₀ ℕ),
      coeff ν (R s) ≠ 0 → ∑ i : BaseVar n 0, ν i ≤ k s := by
    intro s ν hν
    by_cases hn1 : n = 1
    · have huniq : ∀ i : BaseVar n 0, i = s := by
        intro i; apply Subtype.ext; apply Fin.ext
        have hi0 : i.1.1 ≠ 0 := fun h => i.2 (Fin.ext h)
        have hs0 : s.1.1 ≠ 0 := fun h => s.2 (Fin.ext h)
        omega
      have hsum : ∑ i : BaseVar n 0, ν i = ν s := by
        rw [Finset.sum_eq_single s]
        · intro i _ his; exact False.elim (his (huniq i))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hsum]
      exact le_of_lt (hRdeg s ν hν)
    · have hn2 : 2 ≤ n := by omega
      let i1 : Fin (n + 1) := ⟨1, by omega⟩
      let i2 : Fin (n + 1) := ⟨2, by omega⟩
      have hi1 : i1 ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
      have hi2 : i2 ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp [i2] at this; omega
      have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      by_cases hs1 : s.1 = i1
      · refine (hpair ⟨i2, hi2⟩ s ?_).2 ν hν
        intro h; exact hi12 (hs1.symm.trans (congrArg Subtype.val h).symm)
      · refine (hpair ⟨i1, hi1⟩ s ?_).2 ν hν
        intro h; exact hs1 (congrArg Subtype.val h).symm
  let s1 : {i : Fin (n + 1) // i ≠ 0} :=
    ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  let P_pos : BaseRing n 0 := P s1 - C (coeff 0 (P s1))
  have hP_eq : ∀ s : {i : Fin (n + 1) // i ≠ 0}, P s - C (coeff 0 (P s)) = P_pos := by
    intro s
    ext ν
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    by_cases hν0 : ν = 0
    · subst hν0; simp
    · simp only [if_neg (Ne.symm hν0), sub_zero]
      by_cases hs : s = s1
      · rw [hs]
      · exact (hpair s1 s (Ne.symm hs)).1 ν hν0
  have hg_ex : ∀ s : {i : Fin (n + 1) // i ≠ 0},
      ∃ gs : BaseRing n s.1,
        baseChartToOverlap n 0 s.1 gs =
          algebraMap (BaseRing n 0) (BaseOverlap n 0 s.1) (C (coeff 0 (P s))) +
            IsLocalization.mk' (BaseOverlap n 0 s.1) (R s) (basePowMem n 0 s.1 (k s)) := by
    intro s
    let H : BaseRing n 0 := R s + X s ^ k s * C (coeff 0 (P s))
    have hH : ∀ μ : BaseVar n 0 →₀ ℕ, coeff μ H ≠ 0 → ∑ i : BaseVar n 0, μ i ≤ k s := by
      intro μ hμ
      rw [MvPolynomial.coeff_add] at hμ
      by_cases hR0 : coeff μ (R s) ≠ 0
      · exact hR_tot s μ hR0
      · push Not at hR0
        rw [hR0, zero_add, coeff_X_pow_mul] at hμ
        split_ifs at hμ with hks
        · rw [MvPolynomial.coeff_C] at hμ
          split_ifs at hμ with hzero
          · have hμ_eq : μ = Finsupp.single s (k s) := by
              ext w
              have hzw := congrFun (congrArg DFunLike.coe hzero) w
              change (0 : ℕ) = μ w - Finsupp.single s (k s) w at hzw
              by_cases hw : w = s
              · rw [hw, Finsupp.single_eq_same] at hzw ⊢
                omega
              · rw [Finsupp.single_eq_of_ne hw, tsub_zero] at hzw
                rw [Finsupp.single_eq_of_ne hw]
                exact hzw.symm
            rw [hμ_eq]
            simp [Finsupp.single_apply]
          · exact False.elim (hμ rfl)
        · exact False.elim (hμ rfl)
    rcases pullback_of_deg_le n s.1 s.2 (k s) H hH with ⟨gs, hgs⟩
    refine ⟨gs, ?_⟩
    rw [hgs]
    change IsLocalization.mk' (BaseOverlap n 0 s.1)
        (R s + X s ^ k s * C (coeff 0 (P s))) (basePowMem n 0 s.1 (k s)) = _
    rw [base_mk'_add_same,
      add_comm (IsLocalization.mk' (BaseOverlap n 0 s.1) (R s) (basePowMem n 0 s.1 (k s)))]
    congr 1
    rw [eq_comm, IsLocalization.eq_mk'_iff_mul_eq]
    change algebraMap (BaseRing n 0) (BaseOverlap n 0 s.1) (C (coeff 0 (P s))) *
        algebraMap (BaseRing n 0) (BaseOverlap n 0 s.1) (xBase n 0 s.1 ^ k s) =
      algebraMap (BaseRing n 0) (BaseOverlap n 0 s.1) (X s ^ k s * C (coeff 0 (P s)))
    rw [← map_mul]
    apply congrArg (algebraMap (BaseRing n 0) (BaseOverlap n 0 s.1))
    rw [xBase_ne n 0 s.1 s.2, mul_comm]
  choose gs hgs using hg_ex
  let g : ∀ r : Fin (n + 1), BaseRing n r := fun r =>
    if hr : r = 0 then hr ▸ (-P_pos) else gs ⟨r, hr⟩
  have hg0 : g 0 = -P_pos := dif_pos rfl
  have hc0_cob : ∀ s : Fin (n + 1),
      c 0 s = baseChartToOverlap n 0 s (g s) -
        algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (g 0) := by
    intro s
    by_cases hs : s = 0
    · subst hs
      rw [hc_self, ← baseOverlapHom_algebraMap, baseOverlapHom_self, RingHom.id_apply, sub_self]
    · have hgs_eq : g s = gs ⟨s, hs⟩ := by dsimp only [g]; rw [dif_neg hs]
      rw [hgs_eq, hg0, hgs ⟨s, hs⟩, hc0 ⟨s, hs⟩, map_neg, sub_neg_eq_add]
      have hP_alg :
          algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (P ⟨s, hs⟩) =
            algebraMap (BaseRing n 0) (BaseOverlap n 0 s) P_pos +
              algebraMap (BaseRing n 0) (BaseOverlap n 0 s) (C (coeff 0 (P ⟨s, hs⟩))) := by
        rw [← map_add]
        apply congrArg (algebraMap (BaseRing n 0) (BaseOverlap n 0 s))
        rw [← hP_eq ⟨s, hs⟩]; ring
      rw [hP_alg]
      ring
  refine ⟨g, fun r s => ?_⟩
  apply baseOverlapToTripleMid_injective n 0 r s
  have hcoc := hc_cocycle 0 r s
  rw [hc0_cob r, hc0_cob s, map_sub, map_sub] at hcoc
  have hL0 : toBaseTripleL n 0 r s (algebraMap _ _ (g 0)) =
      algebraMap (BaseRing n 0) (BaseTriple n 0 r s) (g 0) := IsLocalization.lift_eq _ _
  have hR0 : toBaseTripleR n 0 r s (algebraMap _ _ (g 0)) =
      algebraMap (BaseRing n 0) (BaseTriple n 0 r s) (g 0) := IsLocalization.lift_eq _ _
  have hMr : baseOverlapToTripleMid n 0 r s (algebraMap _ _ (g r)) =
      toBaseTripleL n 0 r s (baseChartToOverlap n 0 r (g r)) := IsLocalization.lift_eq _ _
  rw [hL0, hR0] at hcoc
  rw [map_sub, baseOverlapHom_triple_comm, hMr]
  linear_combination hcoc

-- -------------------------------------------------------------------------
-- Exactness of localized SES, Čech cocycle extraction, and global splitting
-- -------------------------------------------------------------------------

private lemma αLoc_injective {n : ℕ} {ℱ ℰ 𝒢 : QCohSheaf n}
    {α : QCohHom ℱ ℰ} {β : QCohHom ℰ 𝒢} (hEx : IsShortExact α β) (r s : Fin (n + 1)) :
    Function.Injective (LocalizedModule.map (Submonoid.powers (xCoord n r s)) (α.app r)) := by
  intro m₁ m₂ hm
  induction m₁ using LocalizedModule.induction_on with
  | h x₁ u₁ =>
    induction m₂ using LocalizedModule.induction_on with
    | h x₂ u₂ =>
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.mk_eq] at hm
      rcases hm with ⟨w, hw⟩
      have hw0 : w.1 • u₂.1 • α.app r x₁ = w.1 • u₁.1 • α.app r x₂ := hw
      have hw' : α.app r (w.1 • u₂.1 • x₁) = α.app r (w.1 • u₁.1 • x₂) := by
        simpa [LinearMap.map_smul] using hw0
      rw [LocalizedModule.mk_eq]
      exact ⟨w, (hEx r).1 hw'⟩

private lemma βLoc_eq_zero_iff {n : ℕ} {ℱ ℰ 𝒢 : QCohSheaf n}
    {α : QCohHom ℱ ℰ} {β : QCohHom ℰ 𝒢} (hEx : IsShortExact α β) (r s : Fin (n + 1))
    (m : OverlapMod n r s (ℰ.sec r)) :
    LocalizedModule.map (Submonoid.powers (xCoord n r s)) (β.app r) m = 0 ↔
      ∃ y : OverlapMod n r s (ℱ.sec r),
        LocalizedModule.map (Submonoid.powers (xCoord n r s)) (α.app r) y = m := by
  constructor
  · intro hm
    induction m using LocalizedModule.induction_on with
    | h e u =>
      rw [LocalizedModule.map_mk] at hm
      have hz : LocalizedModule.mk (S := Submonoid.powers (xCoord n r s))
          (β.app r e) u = LocalizedModule.mk 0 1 := hm.trans (LocalizedModule.zero_mk 1).symm
      rw [LocalizedModule.mk_eq] at hz
      rcases hz with ⟨w, hw⟩
      have hw0 : w.1 • (1 : ChartRing n r) • β.app r e = w.1 • u.1 • (0 : 𝒢.sec r) := hw
      have hbw : β.app r (w.1 • e) = 0 := by
        simpa [LinearMap.map_smul, one_smul, smul_zero] using hw0
      have hmem : w.1 • e ∈ LinearMap.range (α.app r) :=
        (hEx r).2.2 ▸ LinearMap.mem_ker.mpr hbw
      rcases hmem with ⟨z, hz⟩
      refine ⟨LocalizedModule.mk z (w * u), ?_⟩
      rw [LocalizedModule.map_mk, hz, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      change (1 : ChartRing n r) • u.1 • (w.1 • e) = (1 : ChartRing n r) • (w.1 * u.1) • e
      rw [one_smul, one_smul, ← mul_smul, mul_comm]
  · rintro ⟨y, rfl⟩
    induction y using LocalizedModule.induction_on with
    | h z u =>
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
      have h0 : β.app r (α.app r z) = 0 :=
        LinearMap.mem_ker.mp ((hEx r).2.2.symm ▸ ⟨z, rfl⟩)
      rw [h0]
      exact LocalizedModule.zero_mk u

/-- Factored Čech 1-cocycle extraction from `ℰ.glue_cocycle` for a self-extension of `𝒪_{ℙⁿ}`. -/
private lemma cech_cocycle_of_ext {n : ℕ} {ℰ : QCohSheaf n}
    (αr : ∀ r : Fin (n + 1),
      (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r) →ₗ[ChartRing n r] ℰ.sec r)
    (hα_inj : ∀ r, Function.Injective (αr r))
    (hα_comm : ∀ (r s : Fin (n + 1))
        (m : OverlapMod n s r (ChartRing n s ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) s)),
      ℰ.glue r s (LocalizedModule.map (Submonoid.powers (xCoord n s r)) (αr s) m) =
        LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r)
          (conormalGlueMap (isHomogeneousIdeal_bot n) r s m))
    (s_sec : ∀ r : Fin (n + 1), ℰ.sec r)
    (c : ∀ r s : Fin (n + 1), BaseOverlap n r s)
    (hc : ∀ r s : Fin (n + 1),
      LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r) (baseToLocQuot n r s (c r s)) =
        ℰ.glue r s (LocalizedModule.mk (s_sec s) 1) - LocalizedModule.mk (s_sec r) 1)
    (r s t : Fin (n + 1)) :
    toBaseTripleL n r s t (c r s) + baseOverlapToTripleMid n r s t (c s t) =
      toBaseTripleR n r s t (c r t) := by
  rcases exists_base_mk'_pow n s t (c s t) with ⟨P₁, e₁, hP₁⟩
  rcases exists_base_mk'_pow n r s (c r s) with ⟨P₂, e₂, hP₂⟩
  rcases exists_base_mk'_pow n r t (c r t) with ⟨P₃, e₃, hP₃⟩
  rcases exists_base_mk'_pow n r s (baseChartToOverlap n r s P₁) with ⟨Q₁, d₁, hQ₁⟩
  have hglue_eq : ∀ (u v : Fin (n + 1)) (P : BaseRing n u) (e : ℕ),
      c u v = IsLocalization.mk' (BaseOverlap n u v) P (basePowMem n u v e) →
      ℰ.glue u v (LocalizedModule.mk (s_sec v) 1) =
        LocalizedModule.mk (xCoord n u v ^ e • s_sec u + αr u (baseToQuot n u P))
          (powMem n u v e) := by
    intro u v P e hP
    have h1 := hc u v
    rw [hP, baseToLocQuot_mk'_pow, LocalizedModule.map_mk] at h1
    have h2 : ℰ.glue u v (LocalizedModule.mk (s_sec v) 1) =
        LocalizedModule.mk (s_sec u) 1 +
          LocalizedModule.mk (αr u (baseToQuot n u P)) (powMem n u v e) :=
      eq_add_of_sub_eq' h1.symm
    rw [h2, LocalizedModule.mk_add_mk, one_mul, one_smul]
    rfl
  let m' : ℰ.sec s := xCoord n s t ^ e₁ • s_sec s + αr s (baseToQuot n s P₁)
  let m₂ : ℰ.sec r := xCoord n r t ^ e₃ • s_sec r + αr r (baseToQuot n r P₃)
  have h1 : ℰ.glue s t (LocalizedModule.mk (s_sec t) 1) =
      LocalizedModule.mk m' (powMem n s t e₁) := hglue_eq s t P₁ e₁ hP₁
  have h3 : ℰ.glue r t (LocalizedModule.mk (s_sec t) 1) =
      LocalizedModule.mk m₂ (powMem n r t e₃) := hglue_eq r t P₃ e₃ hP₃
  have h2_raw := hglue_eq r s P₂ e₂ hP₂
  let b_exp := e₁ + e₂ + d₁
  let m₁ : ℰ.sec r :=
    xCoord n r s ^ d₁ • xCoord n r t ^ e₁ •
        (xCoord n r s ^ e₂ • s_sec r + αr r (baseToQuot n r P₂)) +
      xCoord n r s ^ (e₁ + e₂) • αr r (baseToQuot n r Q₁)
  have h2 : ℰ.glue r s (LocalizedModule.mk m' 1) =
      LocalizedModule.mk m₁ (powMem n r s b_exp) := by
    have hsplit : LocalizedModule.mk (S := Submonoid.powers (xCoord n s r)) m' 1 =
        algebraMap (ChartRing n s) (OverlapRing n s r) (xCoord n s t ^ e₁) •
          LocalizedModule.mk (s_sec s) 1 +
        LocalizedModule.map (Submonoid.powers (xCoord n s r)) (αr s)
          (baseToLocQuot n s r (algebraMap (BaseRing n s) (BaseOverlap n s r) P₁)) := by
      rw [baseToLocQuot_algebraMap, LocalizedModule.map_mk,
        ← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n s r)) (S := OverlapRing n s r),
        ← away_mk_eq_mk', LocalizedModule.mk_smul_mk, mul_one, LocalizedModule.mk_add_mk,
        mul_one, one_smul, one_smul]
    rw [hsplit, map_add, LinearMap.map_smulₛₗ, hα_comm, h2_raw]
    have hch : overlapHom n r s (algebraMap _ _ (xCoord n s t ^ e₁)) =
        IsLocalization.mk' (OverlapRing n r s) (xCoord n r t ^ e₁) (powMem n r s e₁) := by
      rw [overlapHom_algebraMap, map_pow, chartToOverlap_xCoord, mul_pow, ← map_pow]
      rw [IsLocalization.eq_mk'_iff_mul_eq]
      change algebraMap _ _ (xCoord n r t ^ e₁) *
          IsLocalization.Away.invSelf (S := OverlapRing n r s) (xCoord n r s) ^ e₁ *
          algebraMap _ _ (xCoord n r s ^ e₁) = algebraMap _ _ (xCoord n r t ^ e₁)
      rw [mul_assoc, map_pow (algebraMap (ChartRing n r) (OverlapRing n r s)) (xCoord n r s) e₁,
        ← mul_pow, mul_comm (IsLocalization.Away.invSelf (xCoord n r s)),
        IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    have hterm2 : LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r)
        (conormalGlueMap (isHomogeneousIdeal_bot n) r s
          (baseToLocQuot n s r (algebraMap _ _ P₁))) =
        LocalizedModule.mk (αr r (baseToQuot n r Q₁)) (powMem n r s d₁) := by
      rw [conormalGlueMap_baseToLocQuot, baseOverlapHom_algebraMap, hQ₁,
        baseToLocQuot_mk'_pow, LocalizedModule.map_mk]
    rw [hch, ← away_mk_eq_mk', LocalizedModule.mk_smul_mk, hterm2, LocalizedModule.mk_add_mk]
    have hden1 : powMem n r s e₁ * powMem n r s e₂ = powMem n r s (e₁ + e₂) := by
      apply Subtype.ext; change xCoord n r s ^ e₁ * xCoord n r s ^ e₂ = xCoord n r s ^ (e₁ + e₂)
      rw [← pow_add]
    have hden2 : powMem n r s (e₁ + e₂) * powMem n r s d₁ = powMem n r s b_exp := by
      apply Subtype.ext
      change xCoord n r s ^ (e₁ + e₂) * xCoord n r s ^ d₁ = xCoord n r s ^ (e₁ + e₂ + d₁)
      rw [← pow_add]
    rw [hden1, hden2]
    rfl
  rcases ℰ.glue_cocycle r s t (s_sec t) m' m₁ m₂ e₁ b_exp e₃ h1 h2 h3 with ⟨N, hN⟩
  have hL_split :
      (xCoord n r s * xCoord n r t) ^ N • xCoord n r t ^ e₃ • xCoord n r s ^ e₁ • m₁ =
      ((xCoord n r s * xCoord n r t) ^ N *
          (xCoord n r s ^ b_exp * xCoord n r t ^ (e₁ + e₃))) • s_sec r +
        αr r (baseToQuot n r
          ((xBase n r s * xBase n r t) ^ N *
            (xBase n r t ^ (e₁ + e₃) * xBase n r s ^ (e₁ + d₁) * P₂ +
              xBase n r t ^ e₃ * xBase n r s ^ (e₁ + (e₁ + e₂)) * Q₁))) := by
    have hc1 : (xCoord n r s * xCoord n r t) ^ N *
        (xCoord n r t ^ e₃ * (xCoord n r s ^ e₁ *
          (xCoord n r s ^ d₁ * (xCoord n r t ^ e₁ * xCoord n r s ^ e₂)))) =
        (xCoord n r s * xCoord n r t) ^ N *
          (xCoord n r s ^ b_exp * xCoord n r t ^ (e₁ + e₃)) := by
      dsimp only [b_exp]; rw [pow_add, pow_add, pow_add]; ring
    have hc2 : (xCoord n r s * xCoord n r t) ^ N *
        (xCoord n r t ^ e₃ * (xCoord n r s ^ e₁ * (xCoord n r s ^ d₁ * xCoord n r t ^ e₁))) =
        baseToChart n r ((xBase n r s * xBase n r t) ^ N *
          (xBase n r t ^ (e₁ + e₃) * xBase n r s ^ (e₁ + d₁))) := by
      simp only [map_mul, map_pow, baseToChart_xBase, pow_add]; ring
    have hc3 : (xCoord n r s * xCoord n r t) ^ N *
        (xCoord n r t ^ e₃ * (xCoord n r s ^ e₁ * xCoord n r s ^ (e₁ + e₂))) =
        baseToChart n r ((xBase n r s * xBase n r t) ^ N *
          (xBase n r t ^ e₃ * xBase n r s ^ (e₁ + (e₁ + e₂)))) := by
      simp only [map_mul, map_pow, baseToChart_xBase, pow_add]
    simp only [m₁, smul_add, ← mul_smul, add_assoc]
    rw [hc1, hc2, hc3, ← LinearMap.map_smul, ← LinearMap.map_smul, ← map_add,
      ← baseToQuot_mul_eq_smul, ← baseToQuot_mul_eq_smul, ← map_add]
    exact congrArg
      (fun z => ((xCoord n r s * xCoord n r t) ^ N *
          (xCoord n r s ^ b_exp * xCoord n r t ^ (e₁ + e₃))) • s_sec r +
        αr r (baseToQuot n r z))
      (by ring)
  have hR_split :
      (xCoord n r s * xCoord n r t) ^ N • xCoord n r s ^ b_exp • xCoord n r t ^ e₁ • m₂ =
      ((xCoord n r s * xCoord n r t) ^ N *
          (xCoord n r s ^ b_exp * xCoord n r t ^ (e₁ + e₃))) • s_sec r +
        αr r (baseToQuot n r
          ((xBase n r s * xBase n r t) ^ N *
            (xBase n r s ^ b_exp * xBase n r t ^ e₁ * P₃))) := by
    have hc1 : (xCoord n r s * xCoord n r t) ^ N *
        (xCoord n r s ^ b_exp * (xCoord n r t ^ e₁ * xCoord n r t ^ e₃)) =
        (xCoord n r s * xCoord n r t) ^ N *
          (xCoord n r s ^ b_exp * xCoord n r t ^ (e₁ + e₃)) := by
      rw [pow_add]; ring
    have hc2 : (xCoord n r s * xCoord n r t) ^ N *
        (xCoord n r s ^ b_exp * xCoord n r t ^ e₁) =
        baseToChart n r ((xBase n r s * xBase n r t) ^ N *
          (xBase n r s ^ b_exp * xBase n r t ^ e₁)) := by
      simp only [map_mul, map_pow, baseToChart_xBase]
    simp only [m₂, smul_add, ← mul_smul]
    rw [hc1, hc2, ← LinearMap.map_smul, ← baseToQuot_mul_eq_smul]
    exact congrArg
      (fun z => ((xCoord n r s * xCoord n r t) ^ N *
          (xCoord n r s ^ b_exp * xCoord n r t ^ (e₁ + e₃))) • s_sec r +
        αr r (baseToQuot n r z))
      (by ring)
  have hN' :
      (xCoord n r s * xCoord n r t) ^ N • xCoord n r t ^ e₃ • xCoord n r s ^ e₁ • m₁ =
        (xCoord n r s * xCoord n r t) ^ N • xCoord n r s ^ b_exp • xCoord n r t ^ e₁ • m₂ := hN
  rw [hL_split, hR_split] at hN'
  have hα_eq := add_left_cancel hN'
  have hq_eq := hα_inj r hα_eq
  have hbase_eq :
      (xBase n r s * xBase n r t) ^ N *
        (xBase n r t ^ (e₁ + e₃) * xBase n r s ^ (e₁ + d₁) * P₂ +
          xBase n r t ^ e₃ * xBase n r s ^ (e₁ + (e₁ + e₂)) * Q₁) =
      (xBase n r s * xBase n r t) ^ N *
        (xBase n r s ^ b_exp * xBase n r t ^ e₁ * P₃) := by
    have := congrArg (quotToBase n r) hq_eq
    simpa [quotToBase_baseToQuot] using this
  set A := algebraMap (BaseRing n r) (BaseTriple n r s t)
  have hT_eq :
      A ((xBase n r s * xBase n r t) ^ N * xBase n r s ^ b_exp * xBase n r t ^ (e₁ + e₃)) *
        (toBaseTripleL n r s t (c r s) + baseOverlapToTripleMid n r s t (c s t)) =
      A ((xBase n r s * xBase n r t) ^ N * xBase n r s ^ b_exp * xBase n r t ^ (e₁ + e₃)) *
        toBaseTripleR n r s t (c r t) := by
    have hsp2 : toBaseTripleL n r s t (c r s) * A (xBase n r s ^ e₂) = A P₂ := by
      have h := congrArg (toBaseTripleL n r s t)
        (IsLocalization.mk'_spec (S := BaseOverlap n r s) P₂ (basePowMem n r s e₂))
      rw [← hP₂, map_mul] at h
      have hl1 : toBaseTripleL n r s t (algebraMap _ _ (xBase n r s ^ e₂)) =
          A (xBase n r s ^ e₂) := IsLocalization.lift_eq _ _
      have hl2 : toBaseTripleL n r s t (algebraMap _ _ P₂) = A P₂ := IsLocalization.lift_eq _ _
      change toBaseTripleL n r s t (c r s) *
          toBaseTripleL n r s t (algebraMap _ _ (xBase n r s ^ e₂)) =
        toBaseTripleL n r s t (algebraMap _ _ P₂) at h
      rwa [hl1, hl2] at h
    have hsp3 : toBaseTripleR n r s t (c r t) * A (xBase n r t ^ e₃) = A P₃ := by
      have h := congrArg (toBaseTripleR n r s t)
        (IsLocalization.mk'_spec (S := BaseOverlap n r t) P₃ (basePowMem n r t e₃))
      rw [← hP₃, map_mul] at h
      have hl1 : toBaseTripleR n r s t (algebraMap _ _ (xBase n r t ^ e₃)) =
          A (xBase n r t ^ e₃) := IsLocalization.lift_eq _ _
      have hl2 : toBaseTripleR n r s t (algebraMap _ _ P₃) = A P₃ := IsLocalization.lift_eq _ _
      change toBaseTripleR n r s t (c r t) *
          toBaseTripleR n r s t (algebraMap _ _ (xBase n r t ^ e₃)) =
        toBaseTripleR n r s t (algebraMap _ _ P₃) at h
      rwa [hl1, hl2] at h
    have hspQ : toBaseTripleL n r s t (baseChartToOverlap n r s P₁) * A (xBase n r s ^ d₁) =
        A Q₁ := by
      have h := congrArg (toBaseTripleL n r s t)
        (IsLocalization.mk'_spec (S := BaseOverlap n r s) Q₁ (basePowMem n r s d₁))
      rw [← hQ₁, map_mul] at h
      have hl1 : toBaseTripleL n r s t (algebraMap _ _ (xBase n r s ^ d₁)) =
          A (xBase n r s ^ d₁) := IsLocalization.lift_eq _ _
      have hl2 : toBaseTripleL n r s t (algebraMap _ _ Q₁) = A Q₁ := IsLocalization.lift_eq _ _
      change toBaseTripleL n r s t (baseChartToOverlap n r s P₁) *
          toBaseTripleL n r s t (algebraMap _ _ (xBase n r s ^ d₁)) =
        toBaseTripleL n r s t (algebraMap _ _ Q₁) at h
      rwa [hl1, hl2] at h
    have hsp1 : baseOverlapToTripleMid n r s t (c s t) *
        (A (xBase n r t ^ e₁) * A (xBase n r s ^ d₁)) =
        A (xBase n r s ^ e₁) * A Q₁ := by
      have h := congrArg (baseOverlapToTripleMid n r s t)
        (IsLocalization.mk'_spec (S := BaseOverlap n s t) P₁ (basePowMem n s t e₁))
      rw [← hP₁, map_mul] at h
      have hMa : ∀ f : BaseRing n s,
          baseOverlapToTripleMid n r s t (algebraMap _ _ f) =
            toBaseTripleL n r s t (baseChartToOverlap n r s f) :=
        fun f => IsLocalization.lift_eq _ f
      change baseOverlapToTripleMid n r s t (c s t) *
          baseOverlapToTripleMid n r s t (algebraMap _ _ (xBase n s t ^ e₁)) =
        baseOverlapToTripleMid n r s t (algebraMap _ _ P₁) at h
      rw [hMa, hMa] at h
      have hden : toBaseTripleL n r s t (baseChartToOverlap n r s (xBase n s t ^ e₁)) *
          A (xBase n r s ^ e₁) = A (xBase n r t ^ e₁) := by
        rw [map_pow, baseChartToOverlap_xBase, map_pow, map_mul, mul_pow]
        have hl : toBaseTripleL n r s t (algebraMap _ _ (xBase n r t)) = A (xBase n r t) :=
          IsLocalization.lift_eq _ _
        rw [hl, map_pow, map_pow, mul_assoc, ← mul_pow, toBaseTripleL_invSelf, one_pow, mul_one]
      have hmul := congrArg (· * (A (xBase n r s ^ e₁) * A (xBase n r s ^ d₁))) h
      calc
        baseOverlapToTripleMid n r s t (c s t) * (A (xBase n r t ^ e₁) * A (xBase n r s ^ d₁))
            = baseOverlapToTripleMid n r s t (c s t) *
              toBaseTripleL n r s t (baseChartToOverlap n r s (xBase n s t ^ e₁)) *
              (A (xBase n r s ^ e₁) * A (xBase n r s ^ d₁)) := by rw [← hden]; ring
        _ = toBaseTripleL n r s t (baseChartToOverlap n r s P₁) *
              (A (xBase n r s ^ e₁) * A (xBase n r s ^ d₁)) := hmul
        _ = A (xBase n r s ^ e₁) *
              (toBaseTripleL n r s t (baseChartToOverlap n r s P₁) * A (xBase n r s ^ d₁)) := by
              ring
        _ = A (xBase n r s ^ e₁) * A Q₁ := by rw [hspQ]
    have hLHS_eq :
        A ((xBase n r s * xBase n r t) ^ N * xBase n r s ^ b_exp * xBase n r t ^ (e₁ + e₃)) *
          (toBaseTripleL n r s t (c r s) + baseOverlapToTripleMid n r s t (c s t)) =
        A ((xBase n r s * xBase n r t) ^ N *
          (xBase n r t ^ (e₁ + e₃) * xBase n r s ^ (e₁ + d₁) * P₂ +
            xBase n r t ^ e₃ * xBase n r s ^ (e₁ + (e₁ + e₂)) * Q₁)) := by
      have hb_pow : A (xBase n r s ^ b_exp) =
          A (xBase n r s ^ e₁) * A (xBase n r s ^ e₂) * A (xBase n r s ^ d₁) := by
        simp only [b_exp, pow_add, map_mul]
      rw [mul_add]
      have h1 : A ((xBase n r s * xBase n r t) ^ N * xBase n r s ^ b_exp *
            xBase n r t ^ (e₁ + e₃)) * toBaseTripleL n r s t (c r s) =
          A ((xBase n r s * xBase n r t) ^ N *
            (xBase n r t ^ (e₁ + e₃) * xBase n r s ^ (e₁ + d₁) * P₂)) := by
        simp only [map_mul, hb_pow, pow_add]
        calc
          _ = A ((xBase n r s * xBase n r t) ^ N) *
              (A (xBase n r t ^ e₁) * A (xBase n r t ^ e₃)) *
              (A (xBase n r s ^ e₁) * A (xBase n r s ^ d₁)) *
              (toBaseTripleL n r s t (c r s) * A (xBase n r s ^ e₂)) := by ring
          _ = _ := by rw [hsp2]; ring
      have h2 : A ((xBase n r s * xBase n r t) ^ N * xBase n r s ^ b_exp *
            xBase n r t ^ (e₁ + e₃)) * baseOverlapToTripleMid n r s t (c s t) =
          A ((xBase n r s * xBase n r t) ^ N *
            (xBase n r t ^ e₃ * xBase n r s ^ (e₁ + (e₁ + e₂)) * Q₁)) := by
        simp only [map_mul, hb_pow, pow_add]
        calc
          _ = A ((xBase n r s * xBase n r t) ^ N) * A (xBase n r t ^ e₃) *
              (A (xBase n r s ^ e₁) * A (xBase n r s ^ e₂)) *
              (baseOverlapToTripleMid n r s t (c s t) *
                (A (xBase n r t ^ e₁) * A (xBase n r s ^ d₁))) := by ring
          _ = _ := by rw [hsp1]; ring
      rw [h1, h2, ← map_add, ← mul_add]
    have hRHS_eq :
        A ((xBase n r s * xBase n r t) ^ N * xBase n r s ^ b_exp * xBase n r t ^ (e₁ + e₃)) *
          toBaseTripleR n r s t (c r t) =
        A ((xBase n r s * xBase n r t) ^ N *
          (xBase n r s ^ b_exp * xBase n r t ^ e₁ * P₃)) := by
      simp only [map_mul, pow_add]
      calc
        _ = A ((xBase n r s * xBase n r t) ^ N) * A (xBase n r s ^ b_exp) *
            A (xBase n r t ^ e₁) * (toBaseTripleR n r s t (c r t) * A (xBase n r t ^ e₃)) := by
            ring
        _ = _ := by rw [hsp3]; ring
    rw [hLHS_eq, hRHS_eq, hbase_eq]
  have hunit : IsUnit (A ((xBase n r s * xBase n r t) ^ N * xBase n r s ^ b_exp *
      xBase n r t ^ (e₁ + e₃))) := by
    simp only [map_mul, map_pow]
    exact (((isUnit_toBaseTriple_left n r s t).mul
        (isUnit_toBaseTriple_right n r s t)).pow N).mul
      ((isUnit_toBaseTriple_left n r s t).pow b_exp) |>.mul
      ((isUnit_toBaseTriple_right n r s t).pow (e₁ + e₃))
  rcases hunit.exists_left_inv with ⟨invU, hinvU⟩
  have hcancel := congrArg (invU * ·) hT_eq
  rw [← mul_assoc, ← mul_assoc, hinvU, one_mul, one_mul] at hcancel
  exact hcancel

private lemma ext1Vanishes_of_bot (n : ℕ) :
    Ext1Vanishes (conormalSheaf n (⊥ : Ideal (HomogPoly n)) (isHomogeneousIdeal_bot n)) := by
  intro ℰ α β hEx
  let αr : ∀ r : Fin (n + 1),
      (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r) →ₗ[ChartRing n r] ℰ.sec r :=
    fun r => α.app r
  let βr : ∀ r : Fin (n + 1),
      ℰ.sec r →ₗ[ChartRing n r] (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r) :=
    fun r => β.app r
  have hα_inj : ∀ r, Function.Injective (αr r) := fun r => (hEx r).1
  have hβ_surj : ∀ r, Function.Surjective (βr r) := fun r => (hEx r).2.1
  have hker : ∀ r, LinearMap.ker (βr r) = LinearMap.range (αr r) := fun r => (hEx r).2.2
  have hα_comm : ∀ (r s : Fin (n + 1))
      (m : OverlapMod n s r (ChartRing n s ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) s)),
      ℰ.glue r s (LocalizedModule.map (Submonoid.powers (xCoord n s r)) (αr s) m) =
        LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r)
          (conormalGlueMap (isHomogeneousIdeal_bot n) r s m) := α.comm
  have hβ_comm : ∀ (r s : Fin (n + 1)) (m : OverlapMod n s r (ℰ.sec s)),
      conormalGlueMap (isHomogeneousIdeal_bot n) r s
          (LocalizedModule.map (Submonoid.powers (xCoord n s r)) (βr s) m) =
        LocalizedModule.map (Submonoid.powers (xCoord n r s)) (βr r) (ℰ.glue r s m) := β.comm
  have hαLoc_inj : ∀ r s, Function.Injective
      (LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r)) :=
    fun r s => αLoc_injective hEx r s
  have hβLoc_zero : ∀ (r s : Fin (n + 1)) (m : OverlapMod n r s (ℰ.sec r)),
      LocalizedModule.map (Submonoid.powers (xCoord n r s)) (βr r) m = 0 ↔
        ∃ y : OverlapMod n r s (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r),
          LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r) y = m :=
    fun r s m => βLoc_eq_zero_iff hEx r s m
  have hpick : ∀ r : Fin (n + 1),
      ∃ e : ℰ.sec r, βr r e = Ideal.Quotient.mk (conormalIdeal (⊥ : Ideal (HomogPoly n)) r) 1 :=
    fun r => hβ_surj r (Ideal.Quotient.mk _ 1)
  choose s_sec hs_sec using hpick
  by_cases hn0 : n = 0
  · have hIbot : ∀ r : Fin (n + 1), conormalIdeal (⊥ : Ideal (HomogPoly n)) r = ⊥ := by
      intro r
      rw [conormalIdeal_bot_eq_span_xi, Submodule.eq_bot_iff]
      intro p hp
      have hemp : Set.range (fun j : BaseVar n r => (X (Sum.inr j) : ChartRing n r)) = ∅ := by
        ext q; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro j; exact False.elim (j.2 (Fin.ext (by omega)))
      rw [hemp, Ideal.span_empty, Ideal.mem_bot] at hp
      exact hp
    let appMap : ∀ r : Fin (n + 1),
        (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r) →ₗ[ChartRing n r] ℰ.sec r :=
      fun r =>
        { toFun := Quotient.lift (fun p => p • s_sec r) (fun p₁ p₂ hrel => by
            have hmem : p₁ - p₂ ∈ conormalIdeal (⊥ : Ideal (HomogPoly n)) r := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
              exact Quotient.sound hrel
            rw [hIbot r, Ideal.mem_bot, sub_eq_zero] at hmem
            rw [hmem])
          map_add' := fun x y => by
            rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
            rcases Ideal.Quotient.mk_surjective y with ⟨q, rfl⟩
            change (p + q) • s_sec r = p • s_sec r + q • s_sec r
            exact add_smul p q (s_sec r)
          map_smul' := fun f x => by
            rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
            change (f * p) • s_sec r = f • (p • s_sec r)
            exact mul_smul f p (s_sec r) }
    refine ⟨⟨appMap, fun r s m => ?_⟩, fun r x => ?_⟩
    · have hrs : r = s := Fin.ext (by omega)
      subst hrs
      rw [ℰ.glue_self, (conormalSheaf n ⊥ (isHomogeneousIdeal_bot n)).glue_self]
    · rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
      change βr r (p • s_sec r) = Ideal.Quotient.mk _ p
      rw [LinearMap.map_smul, hs_sec r, quot_smul_mk, mul_one]
  · have hn : 1 ≤ n := by omega
    -- Step 1: Extract cotangent obstruction a r i : BaseRing n r
    have ha_ex : ∀ (r i : Fin (n + 1)),
        ∃ f : BaseRing n r,
          αr r (baseToQuot n r f) = xiCoord n r i • s_sec r := by
      intro r i
      have h0 : βr r (xiCoord n r i • s_sec r) = 0 := by
        rw [LinearMap.map_smul, hs_sec r, quot_smul_mk, mul_one,
          Ideal.Quotient.eq_zero_iff_mem, mem_conormalIdeal_bot_iff, chartToBase_xiCoord]
      have hmem : xiCoord n r i • s_sec r ∈ LinearMap.range (αr r) :=
        hker r ▸ LinearMap.mem_ker.mpr h0
      rcases hmem with ⟨x, hx⟩
      refine ⟨quotToBase n r x, ?_⟩
      rw [baseToQuot_quotToBase, hx]
    choose a ha using ha_ex
    -- Step 2: Extract Čech 1-cochain c r s : BaseOverlap n r s
    have hc_ex : ∀ (r s : Fin (n + 1)),
        ∃ b : BaseOverlap n r s,
          LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r) (baseToLocQuot n r s b) =
            ℰ.glue r s (LocalizedModule.mk (s_sec s) 1) - LocalizedModule.mk (s_sec r) 1 := by
      intro r s
      have hβ0 : LocalizedModule.map (Submonoid.powers (xCoord n r s)) (βr r)
          (ℰ.glue r s (LocalizedModule.mk (s_sec s) 1) - LocalizedModule.mk (s_sec r) 1) = 0 := by
        rw [map_sub, ← hβ_comm, LocalizedModule.map_mk, LocalizedModule.map_mk, hs_sec s, hs_sec r]
        change conormalGlueMap (isHomogeneousIdeal_bot n) r s
            (LocalizedModule.mk
              (Ideal.Quotient.mk (conormalIdeal (⊥ : Ideal (HomogPoly n)) s) 1) 1) -
          oneLoc (⊥ : Ideal (HomogPoly n)) r s = 0
        rw [conormalGlueMap_mk_quot, IsLocalization.mk'_one, map_one, map_one, one_smul, sub_self]
      rcases (hβLoc_zero r s _).mp hβ0 with ⟨y, hy⟩
      refine ⟨locQuotToBase n r s y, ?_⟩
      rw [baseToLocQuot_locQuotToBase, hy]
    choose c hc using hc_ex
    -- Step 3: Show a r i = 0 for all r, i via x_s-exponent contradiction
    have ha_zero : ∀ (r i : Fin (n + 1)), a r i = 0 := by
      intro r i
      have hs_ex : ∃ s : Fin (n + 1), s ≠ r := by
        by_cases hr0 : r = 0
        · refine ⟨⟨1, by omega⟩, ?_⟩
          rw [hr0]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · exact ⟨0, Ne.symm hr0⟩
      rcases hs_ex with ⟨s, hsr⟩
      have hxi_kill : ∀ (q : OverlapMod n r s (ChartRing n r ⧸
            conormalIdeal (⊥ : Ideal (HomogPoly n)) r)),
          algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s * xiCoord n r i) • q =
            0 := by
        intro q
        induction q using LocalizedModule.induction_on with
        | h x u =>
          rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n r s))
              (S := OverlapRing n r s),
            ← away_mk_eq_mk', LocalizedModule.mk_smul_mk, one_mul]
          have hx0 : (xCoord n r s * xiCoord n r i) • x = 0 := by
            rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
            rw [quot_smul_mk, Ideal.Quotient.eq_zero_iff_mem, mem_conormalIdeal_bot_iff,
              map_mul, map_mul, chartToBase_xiCoord, mul_zero, zero_mul]
          rw [hx0]
          exact LocalizedModule.zero_mk u
      have hmul := congrArg (algebraMap (ChartRing n r) (OverlapRing n r s)
          (xCoord n r s * xiCoord n r i) • ·) (hc r s)
      rw [← LinearMap.map_smul, hxi_kill, map_zero, smul_sub] at hmul
      have hsmul_mk : ∀ (t₁ t₂ : Fin (n + 1)) (p : ChartRing n t₁) (e : ℰ.sec t₁),
          algebraMap (ChartRing n t₁) (OverlapRing n t₁ t₂) p •
            LocalizedModule.mk (S := Submonoid.powers (xCoord n t₁ t₂)) e 1 =
            LocalizedModule.mk (p • e) 1 := by
        intro t₁ t₂ p e
        rw [← IsLocalization.mk'_one (M := Submonoid.powers (xCoord n t₁ t₂))
            (S := OverlapRing n t₁ t₂) p,
          ← away_mk_eq_mk', LocalizedModule.mk_smul_mk, mul_one]
      have hT1 : algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s * xiCoord n r i) •
          ℰ.glue r s (LocalizedModule.mk (s_sec s) 1) =
          LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r)
            (baseToLocQuot n r s (baseChartToOverlap n r s (a s i))) := by
        have hch : algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s * xiCoord n r i) =
            overlapHom n r s (algebraMap (ChartRing n s) (OverlapRing n s r) (xiCoord n s i)) := by
          rw [overlapHom_algebraMap, chartToOverlap_xiCoord]
        rw [hch, ← LinearMap.map_smulₛₗ, hsmul_mk, ← ha s i,
          ← LocalizedModule.map_mk (Submonoid.powers (xCoord n s r)) (αr s),
          hα_comm, ← baseToLocQuot_algebraMap, conormalGlueMap_baseToLocQuot,
          baseOverlapHom_algebraMap]
      have hT2 : algebraMap (ChartRing n r) (OverlapRing n r s) (xCoord n r s * xiCoord n r i) •
          LocalizedModule.mk (s_sec r) 1 =
          LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r)
            (baseToLocQuot n r s (algebraMap (BaseRing n r) (BaseOverlap n r s)
              (xBase n r s * a r i))) := by
        have hxm : xCoord n r s • baseToQuot n r (a r i) =
            baseToQuot n r (xBase n r s * a r i) := by
          rw [baseToQuot_mul_eq_smul, baseToChart_xBase]
        rw [hsmul_mk, mul_smul, ← ha r i, ← LinearMap.map_smul, hxm,
          ← LocalizedModule.map_mk (Submonoid.powers (xCoord n r s)) (αr r),
          ← baseToLocQuot_algebraMap]
      rw [hT1, hT2, eq_comm, sub_eq_zero] at hmul
      have hloc_eq := hαLoc_inj r s hmul
      have hb_eq : baseChartToOverlap n r s (a s i) =
          algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s * a r i) := by
        have := congrArg (locQuotToBase n r s) hloc_eq
        simpa [locQuotToBase_baseToLocQuot] using this
      set D := (a s i).totalDegree
      rcases baseChartToOverlap_mul_pow n r s hsr (a s i) with ⟨g, hgeq, hgdeg⟩
      have halg_eq : algebraMap (BaseRing n r) (BaseOverlap n r s) g =
          algebraMap (BaseRing n r) (BaseOverlap n r s) (xBase n r s ^ (D + 1) * a r i) := by
        rw [← hgeq, hb_eq, ← map_mul, pow_succ, mul_assoc]
      have hpoly_eq : g = X ⟨s, hsr⟩ ^ (D + 1) * a r i := by
        rw [← xBase_ne n r s hsr]
        exact algebraMap_baseOverlap_injective n r s halg_eq
      by_contra hne
      have hex : ∃ ν, coeff ν (a r i) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (MvPolynomial.ext _ _ (fun ν => by simp [hall ν]))
      rcases hex with ⟨ν, hν⟩
      let μ : BaseVar n r →₀ ℕ := ν + Finsupp.single ⟨s, hsr⟩ (D + 1)
      have hμ_ne : coeff μ g ≠ 0 := by
        rw [hpoly_eq, coeff_X_pow_mul]
        have hle : D + 1 ≤ μ ⟨s, hsr⟩ := by simp [μ]
        rw [if_pos hle]
        have hsub : μ - Finsupp.single ⟨s, hsr⟩ (D + 1) = ν := by simp [μ]
        rwa [hsub]
      have hbound := (hgdeg μ hμ_ne).1
      have hge : D + 1 ≤ μ ⟨s, hsr⟩ := by simp [μ]
      omega
    have hxi_s_zero : ∀ (r i : Fin (n + 1)), xiCoord n r i • s_sec r = 0 := by
      intro r i
      rw [← ha r i, ha_zero r i, map_zero, map_zero]
    -- Step 4: Čech 1-cocycle identity for c
    have hc_self : ∀ r : Fin (n + 1), c r r = 0 := by
      intro r
      have h := hc r r
      rw [ℰ.glue_self, sub_self,
        ← map_zero (LocalizedModule.map (Submonoid.powers (xCoord n r r)) (αr r))] at h
      have h0 := hαLoc_inj r r h
      have := congrArg (locQuotToBase n r r) h0
      rw [locQuotToBase_baseToLocQuot, ← baseToLocQuot_zero n r r,
        locQuotToBase_baseToLocQuot] at this
      exact this
    have hc_cocycle : ∀ r s t : Fin (n + 1),
        toBaseTripleL n r s t (c r s) + baseOverlapToTripleMid n r s t (c s t) =
          toBaseTripleR n r s t (c r t) :=
      cech_cocycle_of_ext αr hα_inj hα_comm s_sec c hc
    -- Step 5: Apply Čech vanishing
    rcases cech_vanishing hn c hc_self hc_cocycle with ⟨g, hg⟩
    -- Step 6: Correct local lifts s' r := s_sec r - αr r (baseToQuot n r (g r)) and build σ
    let s' : ∀ r : Fin (n + 1), ℰ.sec r := fun r =>
      s_sec r - αr r (baseToQuot n r (g r))
    have hs'_beta : ∀ r : Fin (n + 1),
        βr r (s' r) = Ideal.Quotient.mk (conormalIdeal (⊥ : Ideal (HomogPoly n)) r) 1 := by
      intro r
      have h0 : βr r (αr r (baseToQuot n r (g r))) = 0 :=
        LinearMap.mem_ker.mp ((hker r).symm ▸ ⟨_, rfl⟩)
      simp [s', hs_sec r, h0]
    have hs'_ann : ∀ (r : Fin (n + 1)) (p : ChartRing n r),
        p ∈ conormalIdeal (⊥ : Ideal (HomogPoly n)) r → p • s' r = 0 := by
      intro r p hp
      let Ann : Ideal (ChartRing n r) :=
        { carrier := {q | q • s' r = 0}
          add_mem' := fun {u v} hu hv => by
            change (u + v) • s' r = 0; rw [add_smul, hu, hv, add_zero]
          zero_mem' := zero_smul _ _
          smul_mem' := fun d {u} hu => by
            change (d * u) • s' r = 0; rw [mul_smul, hu, smul_zero] }
      have hsub : conormalIdeal (⊥ : Ideal (HomogPoly n)) r ≤ Ann := by
        rw [conormalIdeal_bot_eq_span_xi, Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        change X (Sum.inr j) • s' r = 0
        rw [← xiCoord_ne n r j.1 j.2]
        simp only [s', smul_sub, hxi_s_zero r j.1, zero_sub, neg_eq_zero, ← LinearMap.map_smul]
        have hq0 : xiCoord n r j.1 • baseToQuot n r (g r) = 0 := by
          change xiCoord n r j.1 • Ideal.Quotient.mk _ (baseToChart n r (g r)) = 0
          rw [quot_smul_mk, Ideal.Quotient.eq_zero_iff_mem, mem_conormalIdeal_bot_iff,
            map_mul, chartToBase_xiCoord, zero_mul]
        rw [hq0, map_zero]
      exact hsub hp
    have hs'_glue : ∀ (r s : Fin (n + 1)),
        ℰ.glue r s (LocalizedModule.mk (s' s) 1) = LocalizedModule.mk (s' r) 1 := by
      intro r s
      have hsub : ℰ.glue r s (LocalizedModule.mk (s' s) 1) - LocalizedModule.mk (s' r) 1 = 0 := by
        have hmk : ∀ (u v : Fin (n + 1)),
            LocalizedModule.mk (S := Submonoid.powers (xCoord n u v)) (s' u) 1 =
              LocalizedModule.mk (s_sec u) 1 -
                LocalizedModule.map (Submonoid.powers (xCoord n u v)) (αr u)
                  (baseToLocQuot n u v (algebraMap _ _ (g u))) := by
          intro u v
          rw [baseToLocQuot_algebraMap, LocalizedModule.map_mk]
          symm
          rw [sub_eq_iff_eq_add, LocalizedModule.mk_add_mk, mul_one, one_smul, one_smul]
          congr 1; simp [s']
        rw [hmk s r, hmk r s, map_sub, hα_comm, conormalGlueMap_baseToLocQuot,
          baseOverlapHom_algebraMap]
        have hrearr :
            (ℰ.glue r s (LocalizedModule.mk (s_sec s) 1) -
              LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r)
                (baseToLocQuot n r s (baseChartToOverlap n r s (g s)))) -
            (LocalizedModule.mk (s_sec r) 1 -
              LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r)
                (baseToLocQuot n r s (algebraMap _ _ (g r)))) =
            (ℰ.glue r s (LocalizedModule.mk (s_sec s) 1) - LocalizedModule.mk (s_sec r) 1) -
              (LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r)
                  (baseToLocQuot n r s (baseChartToOverlap n r s (g s))) -
                LocalizedModule.map (Submonoid.powers (xCoord n r s)) (αr r)
                  (baseToLocQuot n r s (algebraMap _ _ (g r)))) := by abel
        rw [hrearr, ← hc r s, ← map_sub, ← baseToLocQuot_sub, ← hg r s, sub_self]
      exact sub_eq_zero.mp hsub
    let appMap : ∀ r : Fin (n + 1),
        (ChartRing n r ⧸ conormalIdeal (⊥ : Ideal (HomogPoly n)) r) →ₗ[ChartRing n r] ℰ.sec r :=
      fun r =>
        { toFun := Quotient.lift (fun p => p • s' r) (fun p₁ p₂ hrel => by
            have hmem : p₁ - p₂ ∈ conormalIdeal (⊥ : Ideal (HomogPoly n)) r := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
              exact Quotient.sound hrel
            have h0 := hs'_ann r (p₁ - p₂) hmem
            rw [sub_smul, sub_eq_zero] at h0
            exact h0)
          map_add' := fun x y => by
            rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
            rcases Ideal.Quotient.mk_surjective y with ⟨q, rfl⟩
            change (p + q) • s' r = p • s' r + q • s' r
            exact add_smul p q (s' r)
          map_smul' := fun f x => by
            rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
            change (f * p) • s' r = f • (p • s' r)
            exact mul_smul f p (s' r) }
    refine ⟨⟨appMap, fun r s m => ?_⟩, fun r x => ?_⟩
    · induction m using LocalizedModule.induction_on with
      | h x u =>
        rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
        change ℰ.glue r s (LocalizedModule.map (Submonoid.powers (xCoord n s r)) (appMap s)
            (LocalizedModule.mk (Ideal.Quotient.mk _ p) u)) =
          LocalizedModule.map (Submonoid.powers (xCoord n r s)) (appMap r)
            (conormalGlueMap (isHomogeneousIdeal_bot n) r s
              (LocalizedModule.mk (Ideal.Quotient.mk _ p) u))
        rw [LocalizedModule.map_mk, conormalGlueMap_mk_quot, LinearMap.map_smul]
        have hLHS : LocalizedModule.mk (S := Submonoid.powers (xCoord n s r))
            (appMap s (Ideal.Quotient.mk _ p)) u =
            IsLocalization.mk' (OverlapRing n s r) p u • LocalizedModule.mk (s' s) 1 := by
          change LocalizedModule.mk (p • s' s) u = _
          rw [← away_mk_eq_mk', LocalizedModule.mk_smul_mk, mul_one]
        have hRHS : LocalizedModule.map (Submonoid.powers (xCoord n r s)) (appMap r)
            (oneLoc (⊥ : Ideal (HomogPoly n)) r s) = LocalizedModule.mk (s' r) 1 := by
          rw [oneLoc, LocalizedModule.map_mk]
          congr 1
          change (1 : ChartRing n r) • s' r = s' r
          exact one_smul _ _
        rw [hLHS, LinearMap.map_smulₛₗ, hs'_glue r s, hRHS]
    · rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
      change βr r (p • s' r) = Ideal.Quotient.mk _ p
      rw [LinearMap.map_smul, hs'_beta r, quot_smul_mk, mul_one]

/-- Complete characterization of conormal sheaf Ext¹ vanishing on `T*ℙⁿ_ℂ`. -/
private theorem main_proof :
    ∀ (n : ℕ) (I : Ideal (HomogPoly n)),
      IsProjectiveVariety I →
      (∃ ℱ : QCohSheaf n, IsConormalStructureSheaf I ℱ) ∧
      (∀ ℱ : QCohSheaf n, IsConormalStructureSheaf I ℱ →
        (Ext1Vanishes ℱ ↔ I = ⊥)) := by
  intro n I hV
  refine ⟨exists_conormalSheaf n I hV.1, fun ℱ hF => ?_⟩
  rw [ext1Vanishes_iff_of_isConormal hV.1 hF]
  constructor
  · intro hExt
    by_contra hne
    exact not_ext1Vanishes_of_ne_bot hV hne hExt
  · rintro rfl
    exact ext1Vanishes_of_bot n

end OMA215746Proof

theorem OMA.solution : type_of% @OMA.S_mo_215746.main :=
  OMA215746Proof.main_proof
