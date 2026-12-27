import OMAReductions.R_mo_514128_R1

/-!
# Bockstein reduction of the mixed square pairing

The spin Wu identity on a d², expanded by Cartan, relates a² d² to a (Sq¹ d)².
The latter involves the reduction of an integral degree-three class killed by 2.
Only classes without a half in integral cohomology need a new divisibility argument.
All operations below use the actual simplex maps of the statement.
-/

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-514128.R1.lean
-- Credit: @bigdegenenergy

namespace OMA.R_mo_514128_R1_H2_R2

open scoped Manifold ContDiff
open OMA.S_mo_514128 (V IsProjective TrivialCanonical Simplex Cochain face δ cup)

/-- The spin Wu and Cartan calculation, with Sq¹ d expressed by lifting d
to an integral cochain D and halving its coboundary. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X],
    IsProjective X → TrivialCanonical X →
    (∃ a : Cochain X 2, δ a = 0 ∧ ¬ ∃ t : Cochain X 3, cup a a = δ t) →
    let dz := fun (n : ℕ) (u : Simplex X n → ℤ) (σ : Simplex X (n+1)) =>
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val * u (face σ i.succAbove)
    ∀ a d : Cochain X 2, δ a = 0 → δ d = 0 →
    ∀ (D : Simplex X 2 → ℤ) (u : Simplex X 3 → ℤ),
      (∀ σ, (D σ : ZMod 2) = d σ) → (∀ σ, dz 2 D σ = 2 * u σ) →
      let v : Cochain X 3 := fun σ => (u σ : ZMod 2)
      ∃ t : Cochain X 7, cup (cup a a) (cup d d) - cup a (cup v v) = δ t

/-- Integral square divisibility on order-two classes outside 2H³.
Both the hypothesis excluding halves and the conclusion are expressed modulo
integral coboundaries. No arbitrary degree-two test class appears here. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X],
    IsProjective X → TrivialCanonical X →
    (∃ a : Cochain X 2, δ a = 0 ∧ ¬ ∃ t : Cochain X 3, cup a a = δ t) →
    let dz := fun (n : ℕ) (u : Simplex X n → ℤ) (σ : Simplex X (n+1)) =>
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val * u (face σ i.succAbove)
    ∀ u : Simplex X 3 → ℤ, dz 3 u = 0 →
      (∃ D : Simplex X 2 → ℤ, ∀ σ, dz 2 D σ = 2 * u σ) →
      (¬ ∃ (w : Simplex X 3 → ℤ) (r : Simplex X 2 → ℤ), dz 3 w = 0 ∧
        ∀ σ, u σ = 2 * w σ + dz 2 r σ) →
      ∃ (w : Simplex X 6 → ℤ) (r : Simplex X 5 → ℤ), ∀ σ : Simplex X 6,
        u (face σ (Fin.castLE (by decide))) * u (face σ (Fin.natAdd 3)) =
          2 * w σ + dz 5 r σ

theorem reduce_boundary {X : Type} [TopologicalSpace X] {n : ℕ}
    (u : Simplex X n → ℤ) (σ : Simplex X (n+1)) :
    ((∑ i : Fin (n+2), (-1 : ℤ)^i.val * u (face σ i.succAbove) : ℤ) : ZMod 2) =
      δ (fun τ => (u τ : ZMod 2)) σ := by
  simp [δ, ZMod.neg_eq_self_mod_two]

private lemma face_face {X : Type} [TopologicalSpace X] {p q r : ℕ}
    (σ : Simplex X r) (f : Fin (q + 1) → Fin (r + 1)) (g : Fin (p + 1) → Fin (q + 1)) :
    face (face σ f) g = face σ (f ∘ g) := by
  apply ContinuousMap.ext
  intro x
  change σ (stdSimplex.map f (stdSimplex.map g x)) = σ (stdSimplex.map (f ∘ g) x)
  rw [stdSimplex.map_comp_apply]

/-- Pair the two orders in which a pair of vertices can be deleted. -/
theorem signed_boundary_twice {X : Type} [TopologicalSpace X] (D : Simplex X 2 → ℤ) :
    let dz := fun (n : ℕ) (u : Simplex X n → ℤ) (σ : Simplex X (n+1)) =>
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val * u (face σ i.succAbove)
    dz 3 (dz 2 D) = 0 := by
  intro dz
  funext σ
  let swap := fun z : Fin 5 × Fin 4 =>
    if z.1.val ≤ z.2.val then (z.2.succ, (⟨z.1.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))
    else (z.2.castSucc, (⟨(z.1.val - 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))
  let sign := fun z : Fin 5 × Fin 4 => (-1 : ℤ)^z.1.val * (-1 : ℤ)^z.2.val
  let skipPair := fun z : Fin 5 × Fin 4 => z.1.succAbove ∘ z.2.succAbove
  have inv : ∀ z, swap (swap z) = z := by decide +revert
  have ne : ∀ z, swap z ≠ z := by decide +revert
  have opp : ∀ z, sign (swap z) = - sign z := by decide +revert
  have eq : ∀ z, ∀ i, skipPair (swap z) i = skipPair z i := by decide +revert
  have cancel : ∑ z : Fin 5 × Fin 4, sign z * D (face σ (skipPair z)) = 0 := by
    refine Finset.sum_involution (fun z _ => swap z) ?_ (fun z _ _ => ne z)
      (fun z _ => Finset.mem_univ _) (fun z _ => inv z)
    intro z _
    rw [opp, show skipPair (swap z) = skipPair z from funext (eq z), neg_mul, add_neg_cancel]
  rw [Fintype.sum_prod_type] at cancel
  simpa only [dz, Finset.mul_sum, face_face, ← mul_assoc, Pi.zero_apply, skipPair, sign] using cancel

-- The two extra terms use the same overlapping face and cancel mod two.
private lemma glue {m n : ℕ} (f f' : Fin m → ZMod 2) (g g' : Fin n → ZMod 2)
    (s t : ZMod 2) (hf : ∀ i, f i = f' i) (hg : ∀ i, g i = g' i) (hst : s = t) :
    (∑ i, f i) + (∑ i, g i) = ((∑ i, f' i) + s) + (t + (∑ i, g' i)) := by
  simp only [hf, hg, hst]
  have ht : t + t = 0 :=
    (congrArg (t + ·) (ZMod.neg_eq_self_mod_two t)).symm.trans (add_neg_cancel t)
  symm
  calc
    _ = (∑ i, f' i) + (t + t) + (∑ i, g' i) := by ac_rfl
    _ = _ := by rw [ht, add_zero]

private lemma leibniz_fixed (X : Type) [TopologicalSpace X] :
    (∀ (u : Cochain X 2) (v : Cochain X 3), δ (cup u v) = cup (δ u) v + cup u (δ v)) ∧
    (∀ (u : Cochain X 2) (v : Cochain X 5), δ (cup u v) = cup (δ u) v + cup u (δ v)) := by
  constructor <;> intro u v <;> funext σ <;> simp only [δ, cup, Pi.add_apply, face_face]
  all_goals
    first
    | rw [Fin.sum_univ_add (a := 3) (b := 6)]
    | rw [Fin.sum_univ_add (a := 3) (b := 4)]
    conv_rhs =>
      congr
      · congr
        · rw [Fin.sum_univ_castSucc]
        · skip
      · congr
        · skip
        · rw [Fin.sum_univ_succ]
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    apply glue
    · intro i
      apply congrArg₂ (· * ·)
      · apply congrArg u
        apply congrArg (face σ)
        funext j
        fin_cases i <;> fin_cases j <;> decide
      · apply congrArg v
        apply congrArg (face σ)
        funext j
        fin_cases i <;> fin_cases j <;> decide
    · intro i
      apply congrArg₂ (· * ·)
      · apply congrArg u
        apply congrArg (face σ)
        funext j
        fin_cases i <;> fin_cases j <;> decide
      · apply congrArg v
        apply congrArg (face σ)
        funext j
        fin_cases i <;> fin_cases j <;> decide
    · apply congrArg₂ (· * ·)
      · apply congrArg u
        apply congrArg (face σ)
        funext j
        fin_cases j <;> decide
      · apply congrArg v
        apply congrArg (face σ)
        funext j
        fin_cases j <;> decide

/-- Construct the integral connecting cocycle without assuming an integral
lift in cohomology. This includes the case of nonzero 2-torsion. -/
theorem bockstein {X : Type} [TopologicalSpace X] (d : Cochain X 2) (hd : δ d = 0) :
    let dz := fun (n : ℕ) (u : Simplex X n → ℤ) (σ : Simplex X (n+1)) =>
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val * u (face σ i.succAbove)
    ∃ (D : Simplex X 2 → ℤ) (u : Simplex X 3 → ℤ),
      (∀ σ, (D σ : ZMod 2) = d σ) ∧ (∀ σ, dz 2 D σ = 2 * u σ) ∧ dz 3 u = 0 := by
  intro dz
  let D := fun σ => ((d σ).val : ℤ)
  have liftD : (fun σ => (D σ : ZMod 2)) = d := by
    funext σ
    simp [D]
  have even : ∀ σ, 2 ∣ dz 2 D σ := by
    intro σ
    have h : (dz 2 D σ : ZMod 2) = 0 :=
      (reduce_boundary D σ).trans (by rw [liftD, hd]; rfl)
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  choose u hu using even
  refine ⟨D, u, congrFun liftD, hu, ?_⟩
  funext σ
  have hc : dz 3 (dz 2 D) σ = 0 := congrFun (signed_boundary_twice D) σ
  have dbl : dz 3 (dz 2 D) σ = 2 * dz 3 u σ := by
    change (∑ i : Fin 5, (-1 : ℤ)^i.val * dz 2 D (face σ i.succAbove)) =
      2 * ∑ i : Fin 5, (-1 : ℤ)^i.val * u (face σ i.succAbove)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hu]; ring
  exact (mul_eq_zero.mp (dbl.symm.trans hc)).resolve_left (by norm_num)

private theorem even_boundary {X : Type} [TopologicalSpace X] {n : ℕ}
    (z w : Simplex X (n+1) → ℤ) (r : Simplex X n → ℤ)
    (h : ∀ σ, z σ = 2 * w σ + ∑ i : Fin (n+2), (-1 : ℤ)^i.val * r (face σ i.succAbove)) :
    (fun σ => (z σ : ZMod 2)) = δ (fun τ => (r τ : ZMod 2)) := by
  funext σ
  rw [h, Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide,
    zero_mul, zero_add, reduce_boundary]

private theorem square_of_boundary {X : Type} [TopologicalSpace X]
    (v : Cochain X 3) (hv : δ v = 0) (r : Cochain X 2) (hr : v = δ r) :
    ∃ s : Cochain X 5, cup v v = δ s := by
  refine ⟨cup r v, ?_⟩
  rw [(leibniz_fixed X).1 r v, ← hr, hv]
  funext σ
  simp [cup]

/-- The two applications of the Leibniz rule use different bidegrees. -/
private theorem multiply_boundary {X : Type} [TopologicalSpace X]
    (a : Cochain X 2) (ha : δ a = 0) (s : Cochain X 5) :
    cup a (δ s) = δ (cup a s) := by
  rw [(leibniz_fixed X).2 a s, ha]
  funext σ
  simp [cup]

theorem main : H1 → H2 → OMA.R_mo_514128_R1.H2 := by
  intro hwu htor X _ _ _ _ _ _ _ hp hk hex a d ha hd
  let dz := fun (n : ℕ) (u : Simplex X n → ℤ) (σ : Simplex X (n+1)) =>
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val * u (face σ i.succAbove)
  obtain ⟨D, u, hD, hu, hc⟩ := bockstein d hd
  let v : Cochain X 3 := fun σ => (u σ : ZMod 2)
  have hv : δ v = 0 := by
    funext σ
    have h : dz 3 u σ = 0 := congrFun hc σ
    exact (reduce_boundary u σ).symm.trans (by change (dz 3 u σ : ZMod 2) = 0; rw [h]; simp)
  obtain ⟨t, ht⟩ := hwu X hp hk hex a d ha hd D u hD hu
  have hs : ∃ s : Cochain X 5, cup v v = δ s := by
    by_cases half : ∃ (w : Simplex X 3 → ℤ) (r : Simplex X 2 → ℤ), dz 3 w = 0 ∧
        ∀ σ, u σ = 2 * w σ + dz 2 r σ
    · obtain ⟨w, r, _, hr⟩ := half
      exact square_of_boundary v hv _ (even_boundary u w r hr)
    · obtain ⟨w, r, hr⟩ := htor X hp hk hex u hc ⟨D, hu⟩ half
      let z := fun σ : Simplex X 6 =>
        u (face σ (Fin.castLE (by decide))) * u (face σ (Fin.natAdd 3))
      refine ⟨fun σ => (r σ : ZMod 2), ?_⟩
      rw [← even_boundary z w r hr]
      funext σ
      simp [z, v, cup]
  obtain ⟨s, hs⟩ := hs
  change cup (cup a a) (cup d d) - cup a (cup v v) = δ t at ht
  rw [hs, multiply_boundary a ha] at ht
  refine ⟨t + cup a s, ?_⟩
  rw [sub_eq_iff_eq_add.mp ht]
  funext σ
  simp [δ, Finset.sum_add_distrib]

end OMA.R_mo_514128_R1_H2_R2
