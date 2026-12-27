import OMAReductions.R_Green36_green_36_R1_H2_R1
import Mathlib

/-!
# Fixed letter counts and weighted separation for simultaneous sumsets

A finite example can allow intersections of diagonal and mixed sumsets.
The two integer labels give a nonnegative cost to each intersection, with
positive cost when the mixed indices differ. In a Cartesian power, restrict
the indices to words of a common composition. Total cost is then zero,
so every coordinate of a mixed pair must agree.

H1 asks for just one weighted example per precision. The size condition
uses a geometric mean, allowing different sizes at different letters.
H2 is a separate multinomial estimate. For total weight L and denominator
D the exponential growth factor of the type class is L^L / D. Strict
slack on the ambient order absorbs the polynomial loss in that count.
-/

namespace OMA.R_Green36_green_36_R1_H2_R1_H2_R1

open scoped Pointwise Classical

/-- A finite construction with two integer labels on the alphabet. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ (m : ℕ) (w : Fin m → ℕ) (G : Type) (_ : AddCommGroup G) (_ : Finite G)
      (A B : Fin m → Finset G) (a b : Fin m → ℤ),
      let L := ∑ i, w i
      let D := ∏ i, w i ^ w i
      D < L ^ L ∧
      (Nat.card G ^ L) ^ d * D ^ (2*d+1) < (L ^ L) ^ (2*d+1) ∧
      (L ^ L) ^ (2*d-1) ≤ (∏ i, ((A i).card * (B i).card) ^ w i) ^ d * D ^ (2*d-1) ∧
      (∀ i, (A i + B i).card = (A i).card * (B i).card) ∧
      ∀ i j k, ∀ x ∈ A i + B i, x ∈ A j + B k →
        a i + b i ≤ a j + b k ∧ (j ≠ k → a i + b i < a j + b k)

/-- The number of words of composition t w beats any strictly smaller
exponential rate and is bounded above by the entropy bound. -/
def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℕ) (u p N : ℕ),
    let L := ∑ i, w i
    let D := ∏ i, w i ^ w i
    D < L ^ L → 0 < p → u * D ^ p < (L ^ L) ^ p →
    ∃ t : ℕ, 0 < t ∧
      let n := Nat.card {v : Fin (L*t) → Fin m //
        ∀ i, (Finset.univ.filter fun r => v r = i).card = w i * t}
      N ≤ n ∧ u ^ t ≤ n ^ p ∧ n * D ^ t ≤ (L ^ L) ^ t

noncomputable section Words

variable {m l t : ℕ} {w : Fin m → ℕ}

private lemma score (v : Fin l → Fin m)
    (hv : ∀ i, (Finset.univ.filter fun r => v r = i).card = w i * t)
    (a : Fin m → ℤ) :
    ∑ r, a (v r) = ∑ i, (↑(w i * t) : ℤ) * a i := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ)
    (g := v) (fun _ _ => Finset.mem_univ _) a]
  simp only [Finset.sum_const, hv, nsmul_eq_mul]

private lemma volume (v : Fin l → Fin m)
    (hv : ∀ i, (Finset.univ.filter fun r => v r = i).card = w i * t)
    (f : Fin m → ℕ) :
    ∏ r, f (v r) = (∏ i, f i ^ w i) ^ t := by
  rw [← Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ)
    (g := v) (fun _ _ => Finset.mem_univ _) f]
  simp only [Finset.prod_const, hv, pow_mul, Finset.prod_pow]

variable {G : Type} [AddCommGroup G]

private def box (A : Fin m → Finset G) (v : Fin l → Fin m) : Finset (Fin l → G) :=
  Fintype.piFinset (fun r => A (v r))

local instance (priority := high) : DecidableEq (Fin l → G) :=
  fun _ _ => Classical.propDecidable _

private lemma project {A B : Fin m → Finset G} {v z : Fin l → Fin m}
    {x : Fin l → G} (hx : x ∈ box A v + box B z) (r : Fin l) :
    x r ∈ A (v r) + B (z r) := by
  obtain ⟨y, hy, s, hs, rfl⟩ := Finset.mem_add.mp hx
  exact Finset.mem_add.mpr ⟨y r, Fintype.mem_piFinset.mp hy r,
    s r, Fintype.mem_piFinset.mp hs r, rfl⟩

set_option maxHeartbeats 800000 in
private lemma tensor {n : ℕ} (A B : Fin m → Finset G) (a b : Fin m → ℤ)
    (hdiag : ∀ i, (A i + B i).card = (A i).card * (B i).card)
    (hsep : ∀ i j k, ∀ x ∈ A i + B i, x ∈ A j + B k →
      a i + b i ≤ a j + b k ∧ (j ≠ k → a i + b i < a j + b k))
    (v : Fin n → Fin l → Fin m) (hinj : Function.Injective v)
    (hv : ∀ j i, (Finset.univ.filter fun r => v j r = i).card = w i * t) :
    Green36.Green36Property (fun j => box A (v j)) (fun j => box B (v j)) := by
  constructor
  · intro i
    apply Finset.card_add_iff.mpr
    rintro ⟨y, z⟩ ⟨hy, hz⟩ ⟨s, u⟩ ⟨hs, hu⟩ he
    have hp (r : Fin l) : (y r, z r) = (s r, u r) :=
      (Finset.card_add_iff.mp (hdiag (v i r)))
        ⟨Fintype.mem_piFinset.mp hy r, Fintype.mem_piFinset.mp hz r⟩
        ⟨Fintype.mem_piFinset.mp hs r, Fintype.mem_piFinset.mp hu r⟩
        (congrFun (show y + z = s + u from he) r)
    exact Prod.ext (funext fun r => congrArg Prod.fst (hp r))
      (funext fun r => congrArg Prod.snd (hp r))
  · intro i j k hjk
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h r := hsep (v i r) (v j r) (v k r) (x r) (project hx r) (project hy r)
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (hinj.ne hjk)
    have hlt : (∑ r, (a (v i r) + b (v i r))) < ∑ r, (a (v j r) + b (v k r)) :=
      Finset.sum_lt_sum (fun s _ => (h s).1) ⟨r, Finset.mem_univ _, (h r).2 hr⟩
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, score _ (hv i) a,
      score _ (hv i) b, score _ (hv j) a, score _ (hv k) b] at hlt
    exact lt_irrefl _ hlt

end Words

private lemma lower {n D W t q V d : ℕ} (hD : 0 < D)
    (hn : n * D ^ t ≤ W ^ t) (hv : W ^ q ≤ V ^ d * D ^ q) :
    n ^ q ≤ (V ^ t) ^ d := by
  apply Nat.le_of_mul_le_mul_right (c := (D ^ t) ^ q) _ (by positivity)
  calc
    _ = (n * D ^ t) ^ q := (mul_pow _ _ _).symm
    _ ≤ (W ^ t) ^ q := Nat.pow_le_pow_left hn _
    _ = (W ^ q) ^ t := by rw [← pow_mul, ← pow_mul, Nat.mul_comm t q]
    _ ≤ (V ^ d * D ^ q) ^ t := Nat.pow_le_pow_left hv _
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm d t, Nat.mul_comm q t]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Green36_green_36_R1_H2_R1.H2 := by
  intro seed count d N hd
  obtain ⟨m, w, G, gG, fG, A, B, a, b, hrate, hamb, hvol, hdiag, hsep⟩ := seed d hd
  let L := ∑ i, w i
  let D := ∏ i, w i ^ w i
  have hD : 0 < D := by
    apply Finset.prod_pos
    intro i _
    by_cases h : w i = 0
    · simp [h]
    · exact Nat.pow_pos (Nat.pos_of_ne_zero h)
  obtain ⟨t, _, hN, hupper, hcap⟩ :=
    count m w ((Nat.card G ^ L) ^ d) (2*d+1) (max N 1) hrate (by omega) hamb
  let T := {v : Fin (L*t) → Fin m //
    ∀ i, (Finset.univ.filter fun r => v r = i).card = w i * t}
  let n := Nat.card T
  let e : Fin n ≃ T := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := T)).symm).symm
  let v (j : Fin n) := (e j).val
  have hinj : Function.Injective v := Subtype.val_injective.comp e.injective
  have hv (j : Fin n) : ∀ i, (Finset.univ.filter fun r => v j r = i).card = w i * t :=
    (e j).property
  refine ⟨n, (le_max_left _ _).trans hN, (le_max_right _ _).trans hN,
    Fin (L*t) → G, inferInstance, inferInstance, fun j => box A (v j),
    fun j => box B (v j), ?_, ?_, tensor A B a b hdiag hsep v hinj hv⟩
  · rw [Nat.card_fun, Nat.card_fin, pow_mul, ← pow_mul, Nat.mul_comm t d, pow_mul]
    exact hupper
  · intro j
    simp only [box, Fintype.card_piFinset]
    rw [← Finset.prod_mul_distrib,
      volume (v j) (hv j) (fun i => (A i).card * (B i).card)]
    exact lower hD hcap hvol

end OMA.R_Green36_green_36_R1_H2_R1_H2_R1
