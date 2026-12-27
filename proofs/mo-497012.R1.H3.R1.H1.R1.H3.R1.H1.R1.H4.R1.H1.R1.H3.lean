import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012
open LaurentPolynomial (T invert)
open scoped BigOperators

namespace OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.Uniqueness

private abbrev L := LaurentPolynomial ℤ

section
variable {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))

private noncomputable abbrev len := M.toCoxeterSystem.length
private abbrev prod := M.toCoxeterSystem.wordProd

private noncomputable def e (x : M.Group) : M.Group →₀ L := Finsupp.single x 1

private noncomputable def delta : L := T 1 - T (-1)

open Classical in
private noncomputable def stepBasis (s : Fin (r + 1)) (y : M.Group) : M.Group →₀ L :=
  let z := y * M.simple s
  if IsDominant M z then
    if len M y < len M z then e M z + delta • e M y else e M z
  else (-(T (-1) : L)) • e M y

private noncomputable def step (s : Fin (r + 1)) : (M.Group →₀ L) →ₗ[L] (M.Group →₀ L) :=
  Finsupp.linearCombination L (stepBasis M s)

private noncomputable abbrev antiBar := barOfWord M

open Classical in
private noncomputable def stepTerms (c : M.Group →₀ L) (s : Fin (r + 1)) : M.Group →₀ L :=
  c.sum fun y p =>
    let z := y * M.simple s
    let terms := inverseSimpleTerms y z (decide (IsDominant M z)) (decide (len M y < len M z))
    terms.foldl (fun acc (j, e, a) => acc + Finsupp.single j (p * LaurentPolynomial.C a * T e)) 0

private theorem step_eq (c : M.Group →₀ L) (s : Fin (r + 1)) :
    stepTerms M c s = step M s c := by
  classical
  rw [stepTerms, step, Finsupp.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro y hy
  change _ = c y • stepBasis M s y
  by_cases hd : IsDominant M (y * M.simple s)
  · by_cases hl : len M y < len M (y * M.simple s)
    · simp only [hd, hl, if_true, decide_true, inverseSimpleTerms, List.foldl_cons, List.foldl_nil,
        zero_add, map_one, mul_one, LaurentPolynomial.T_zero, stepBasis, e, delta,
        smul_add, smul_neg, Finsupp.smul_single, smul_eq_mul, map_neg,
        sub_eq_add_neg, add_assoc]
      rw [← Finsupp.single_add]
      congr 2
      ring
    · simp [hd, hl, inverseSimpleTerms, stepBasis, e, Finsupp.smul_single, smul_eq_mul]
      simp only [← Finsupp.single_mul, mul_one]
  · simp only [hd, decide_false, inverseSimpleTerms, Bool.false_eq_true, if_false,
      List.foldl_cons, List.foldl_nil, zero_add, map_neg, map_one, stepBasis, e,
      Finsupp.smul_single, smul_eq_mul, mul_one, mul_neg, neg_mul]


private theorem bar_append (w : List (Fin (r + 1))) (s : Fin (r + 1)) :
    antiBar M (w ++ [s]) = step M s (antiBar M w) := by
  classical
  rw [← step_eq]
  change (w ++ [s]).foldl (stepTerms M) (e M 1) =
    stepTerms M (w.foldl (stepTerms M) (e M 1)) s
  simp

private noncomputable def barColumn (x : M.Group) : M.Group →₀ L :=
  antiBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced x))

private theorem prod_append (w : List (Fin (r + 1))) (s : Fin (r + 1)) :
    prod M (w ++ [s]) = prod M w * M.simple s := by
  simp [prod, M.toCoxeterSystem.wordProd_append, M.toCoxeterSystem.wordProd_singleton]

private theorem right_twice (x : M.Group) (s : Fin (r + 1)) :
    x * M.simple s * M.simple s = x := by
  exact M.toCoxeterSystem.simple_mul_simple_cancel_right (w := x) s

private theorem dom_one : IsDominant M 1 := by
  intro s hs
  have h : len M (M.simple s) = 1 := M.toCoxeterSystem.length_simple s
  simpa only [mul_one, M.toCoxeterSystem.length_one, len] using (by rw [h]; exact Nat.zero_lt_one : 0 < len M (M.simple s))

private theorem reduced_prefix {w : List (Fin (r + 1))} {s : Fin (r + 1)}
    (hw : M.toCoxeterSystem.IsReduced (w ++ [s])) :
    M.toCoxeterSystem.IsReduced w ∧ len M (prod M w) + 1 = len M (prod M (w ++ [s])) := by
  have h := hw.take w.length
  have hpre : (w ++ [s]).take w.length = w := by simp
  rw [hpre] at h
  refine ⟨h, ?_⟩
  change len M (M.toCoxeterSystem.wordProd w) + 1 =
    len M (M.toCoxeterSystem.wordProd (w ++ [s]))
  simp only [len, h.eq, hw.eq, List.length_append, List.length_singleton]

private theorem dominant_prefix {w : List (Fin (r + 1))} {s : Fin (r + 1)}
    (hw : M.toCoxeterSystem.IsReduced (w ++ [s]))
    (hd : IsDominant M (prod M (w ++ [s]))) : IsDominant M (prod M w) := by
  intro i hi
  have h := hd i hi
  have hp := (reduced_prefix M hw).2
  rw [prod_append, ← mul_assoc] at h
  have hle := M.toCoxeterSystem.length_mul_le (M.simple i * prod M w) (M.simple s)
  have hs : len M (M.simple s) = 1 := M.toCoxeterSystem.length_simple s
  simp only [len] at hs
  rw [hs] at hle
  rw [prod_append] at hp
  simp only [len] at hp
  omega

private theorem step_hit {s : Fin (r + 1)} {c : M.Group →₀ L} {z : M.Group}
    (hz : step M s c z ≠ 0) :
    ∃ y, c y ≠ 0 ∧ (z = y ∨ z = y * M.simple s ∧ IsDominant M z) := by
  classical
  by_contra h
  apply hz
  simp only [step, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro y hy
  have hn := fun hrel => h ⟨y, Finsupp.mem_support_iff.mp hy, hrel⟩
  have hne : z ≠ y := fun he => hn (Or.inl he)
  by_cases hd : IsDominant M (y * M.simple s)
  · have hnr : z ≠ y * M.simple s := fun he => hn (Or.inr ⟨he, he.symm ▸ hd⟩)
    by_cases hl : len M y < len M (y * M.simple s) <;>
      simp [stepBasis, hd, hl, e, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hnr]
  · simp [stepBasis, hd, e, Finsupp.single_eq_of_ne hne]

private theorem bar_hit (w : List (Fin (r + 1))) {z : M.Group}
    (hz : antiBar M w z ≠ 0) :
    IsDominant M z ∧ ∃ u, u.Sublist w ∧ prod M u = z := by
  induction w using List.reverseRecOn generalizing z with
  | nil =>
    have he : z = 1 := by
      by_contra h
      exact hz (Finsupp.single_eq_of_ne h)
    subst z
    exact ⟨dom_one M, [], List.Sublist.refl _, rfl⟩
  | append_singleton w s ih =>
    rw [bar_append] at hz
    obtain ⟨y, hy, he | ⟨he, hd⟩⟩ := step_hit M hz
    · subst z
      obtain ⟨hd, u, hu, he⟩ := ih hy
      exact ⟨hd, u, hu.trans (List.sublist_append_left _ _), he⟩
    · obtain ⟨_, u, hu, hprod⟩ := ih hy
      exact ⟨hd, u ++ [s], hu.append (List.Sublist.refl _), by rw [prod_append, hprod, he]⟩

private theorem bar_top (w : List (Fin (r + 1))) {z : M.Group}
    (hz : antiBar M w z ≠ 0) :
    len M z ≤ w.length ∧ (len M z = w.length → z = prod M w) := by
  obtain ⟨_, u, hu, he⟩ := bar_hit M w hz
  have hlen : len M z ≤ u.length := he ▸ M.toCoxeterSystem.length_wordProd_le u
  refine ⟨hlen.trans hu.length_le, fun hl => ?_⟩
  have heq : u = w := hu.length_eq.mp (by have := hu.length_le; omega)
  simpa [heq] using he.symm

private theorem bar_diag (w : List (Fin (r + 1))) (hw : M.toCoxeterSystem.IsReduced w)
    (hd : IsDominant M (prod M w)) : antiBar M w (prod M w) = 1 := by
  classical
  induction w using List.reverseRecOn with
  | nil => simp [antiBar, barOfWord, prod]
  | append_singleton w s ih =>
    obtain ⟨hr, hl⟩ := reduced_prefix M hw
    have hwd := dominant_prefix M hw hd
    rw [bar_append, prod_append]
    let y := prod M w
    let z := y * M.simple s
    change step M s (antiBar M w) z = 1
    have hy : antiBar M w y = 1 := ih hr hwd
    have hdz : IsDominant M z := by simpa [z, y, prod_append] using hd
    have hincr : len M y < len M z := by
      rw [prod_append] at hl
      exact hl ▸ Nat.lt_succ_self _
    have hzy : z ≠ y := fun he => (lt_irrefl (len M y)) (he ▸ hincr)
    simp only [step, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem y (Finsupp.mem_support_iff.mpr (by rw [hy]; exact one_ne_zero))]
    · simp [hy, stepBasis, hdz, hincr, e, z, hzy]
    · intro j hj hne
      have hzj : z ≠ j := by
        intro he
        have hb := (bar_top M w (Finsupp.mem_support_iff.mp hj)).1
        have hylen := hr.eq
        change len M y = w.length at hylen
        rw [← he] at hb
        omega
      have hzr : z ≠ j * M.simple s := by
        intro he
        apply hne
        have hr' := congrArg (· * M.simple s) he
        change y * M.simple s * M.simple s = j * M.simple s * M.simple s at hr'
        simpa only [right_twice] using hr'.symm
      by_cases hjd : IsDominant M (j * M.simple s)
      · by_cases hjl : len M j < len M (j * M.simple s) <;>
          simp [stepBasis, hjd, hjl, e, Finsupp.single_eq_of_ne hzj, Finsupp.single_eq_of_ne hzr]
      · simp [stepBasis, hjd, e, Finsupp.single_eq_of_ne hzj]

end

section
variable {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))

private noncomputable def barMap : (M.Group →₀ L) →+ (M.Group →₀ L) where
  toFun c := c.sum fun y p => LaurentPolynomial.invert p • barColumn M y
  map_zero' := Finsupp.sum_zero_index
  map_add' c d := by
    apply Finsupp.sum_add_index'
    · intro y
      simp
    · intro y p q
      simp [add_smul]

private theorem bar_eval (c : M.Group →₀ L) (z : M.Group) :
    barMap M c z = ∑ y ∈ c.support, LaurentPolynomial.invert (c y) * barColumn M y z := by
  simp only [barMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]


end

private theorem positive_coeff {p : Polynomial ℤ} {n : ℤ}
    (hn : n ∈ (T 1 * p.toLaurent).coeff.support) : 0 < n := by
  classical
  obtain ⟨i, hi, j, hj, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hn)
  have hi' : i = 1 := by
    have hs := LaurentPolynomial.support_C_mul_T (1 : ℤ) 1
    rw [map_one, one_mul] at hs
    exact Finset.mem_singleton.mp (hs hi)
  rw [LaurentPolynomial.support_coeff_toLaurent] at hj
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
  rw [hi']
  change 0 < (1 : ℤ) + (j : ℤ)
  omega

private theorem barColumn_diag {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (y : M.Group) (hy : IsDominant M y) : barColumn M y y = 1 := by
  let h := M.toCoxeterSystem.exists_isReduced y
  have hw := Classical.choose_spec h
  have hdom : IsDominant M (prod M (Classical.choose h)) :=
    (congrArg (IsDominant M) hw.2).mp hy
  unfold barColumn
  change barOfWord M (Classical.choose h) y = 1
  exact (congrArg (fun t => barOfWord M (Classical.choose h) t) hw.2).trans
    (bar_diag M _ hw.1 hdom)

private theorem barColumn_above {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (y t : M.Group) (hne : t ≠ y) (hle : len M y ≤ len M t) : barColumn M y t = 0 := by
  by_contra hz
  let h := M.toCoxeterSystem.exists_isReduced y
  have hw := Classical.choose_spec h
  have hwlen := hw.1.eq
  rw [← hw.2] at hwlen
  obtain ⟨hbound, heq⟩ := bar_top M (Classical.choose h) hz
  exact hne ((heq (Nat.le_antisymm hbound (hwlen ▸ hle))).trans hw.2.symm)

theorem solution : H3 := by
  classical
  intro r M x hx c c' hc hc'
  let f := c - c'
  have hbar : barMap M f = f := by
    have he : barMap M c = c := hc.2.2.symm
    have he' : barMap M c' = c' := hc'.2.2.symm
    simp only [f, map_sub, he, he']
  by_contra hne
  have hfne : f ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image f.support (len M)
    (Finsupp.support_nonempty_iff.mpr hfne)
  have hfy : f y ≠ 0 := Finsupp.mem_support_iff.mp hy
  have hyx : y ≠ x := by
    rintro rfl
    exact hfy (by simp [f, hc.1, hc'.1])
  have hydom : IsDominant M y := by
    by_contra h
    have hcz : c y = 0 := by simpa [h] using hc.2.1 y hyx
    have hc'z : c' y = 0 := by simpa [h] using hc'.2.1 y hyx
    exact hfy (by simp [f, hcz, hc'z])
  have hpos : ∃ p : Polynomial ℤ, f y = T 1 * p.toLaurent := by
    by_cases hb : bruhatLE M y x
    · obtain ⟨p, hp⟩ : ∃ p : Polynomial ℤ, c y = T 1 * p.toLaurent := by
        simpa [hydom, hb] using hc.2.1 y hyx
      obtain ⟨q, hq⟩ : ∃ q : Polynomial ℤ, c' y = T 1 * q.toLaurent := by
        simpa [hydom, hb] using hc'.2.1 y hyx
      exact ⟨p - q, by simp [f, hp, hq, mul_sub]⟩
    · have hcz : c y = 0 := by simpa [hb] using hc.2.1 y hyx
      have hc'z : c' y = 0 := by simpa [hb] using hc'.2.1 y hyx
      exact ⟨0, by simp [f, hcz, hc'z]⟩
  have hinv : invert (f y) = f y := by
    have he : barMap M f y = f y := DFunLike.congr_fun hbar y
    rw [bar_eval, Finset.sum_eq_single_of_mem y hy] at he
    · simpa [barColumn_diag M y hydom] using he
    · intro t ht hty
      simp [barColumn_above M t y hty.symm (hmax t ht)]
  have hnz : (f y).coeff ≠ 0 := by
    intro h
    apply hfy
    exact AddMonoidAlgebra.ext h
  obtain ⟨n, hn⟩ := Finsupp.support_nonempty_iff.mpr hnz
  have hcne := Finsupp.mem_support_iff.mp hn
  have hsym := congrArg (fun p : L => p.coeff n) hinv
  change (invert (f y)).coeff n = (f y).coeff n at hsym
  rw [LaurentPolynomial.invert_apply] at hsym
  have hn' : -n ∈ (f y).coeff.support :=
    Finsupp.mem_support_iff.mpr (fun h => hcne (hsym.symm.trans h))
  obtain ⟨p, hp⟩ := hpos
  rw [hp] at hn hn'
  have hp₀ := positive_coeff hn
  have hp₁ := positive_coeff hn'
  omega

end OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.Uniqueness

theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 :=
  OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.Uniqueness.solution
