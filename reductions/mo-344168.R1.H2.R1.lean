import OMAReductions.R_mo_344168_R1

-- Reduction mo-344168.R1.H2.R1 of step mo-344168.R1.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_344168_R1_H2_R1

open OMA.S_mo_344168
open Matrix.GeneralLinearGroup

/-- Local problem: over each local ring of a regular ring the normalized
polynomial path itself should factor into elementary matrices. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [IsRegularRing A] (n : ℕ), 3 ≤ n →
    ∀ α : InvertibleMatrices (Polynomial A) n,
      Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom (1 : A)) α = 1 →
      ∀ (M : Ideal A) [M.IsMaximal],
        Matrix.GeneralLinearGroup.map
          (Polynomial.mapRingHom (algebraMap A (Localization.AtPrime M))) α ∈
          elementary (Polynomial (Localization.AtPrime M)) n

/-- Dilation problem: clear the denominators in a local elementary
factorization uniformly for all starting points and all increments.
This part requires neither regularity nor normalization at an endpoint. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] (n : ℕ), 3 ≤ n →
    ∀ (α : InvertibleMatrices (Polynomial A) n) (M : Ideal A) [M.IsMaximal],
      Matrix.GeneralLinearGroup.map
        (Polynomial.mapRingHom (algebraMap A (Localization.AtPrime M))) α ∈
        elementary (Polynomial (Localization.AtPrime M)) n →
      ∃ s : A, s ∉ M ∧ ∀ x y : A,
        Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom (x + s * y)) α *
          (Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom x) α)⁻¹ ∈ elementary A n

/-- Patching only uses subgroup multiplication, even for a non-normal subgroup. -/
private theorem patch {A G : Type} [CommRing A] [Group G] (E : Subgroup G) (F : A → G)
    (h : ∀ (M : Ideal A) [M.IsMaximal], ∃ s : A, s ∉ M ∧
      ∀ x y : A, F (x + s * y) * (F x)⁻¹ ∈ E) :
    F 1 * (F 0)⁻¹ ∈ E := by
  let I : Ideal A :=
    { carrier := {s | ∀ x y : A, F (x + s * y) * (F x)⁻¹ ∈ E}
      zero_mem' := by
        intro x y
        simpa using E.one_mem
      add_mem' := by
        intro s t hs ht x y
        have hh := E.mul_mem (ht (x + s * y) y) (hs x y)
        rw [mul_assoc, inv_mul_cancel_left] at hh
        rw [add_mul, ← add_assoc]
        exact hh
      smul_mem' := by
        intro a s hs x y
        change F (x + a * s * y) * (F x)⁻¹ ∈ E
        rw [mul_comm a s, mul_assoc]
        exact hs x (a * y) }
  have htop : I = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨s, hs, hgood⟩ := h M
    exact hs (hIM (show s ∈ I from hgood))
  have hone : (1 : A) ∈ I := by rw [htop]; exact Submodule.mem_top
  change ∀ x y : A, F (x + 1 * y) * (F x)⁻¹ ∈ E at hone
  simpa using hone 0 1

theorem main : H1 → H2 → OMA.R_mo_344168_R1.H2 := by
  intro localPath dilate A _ _ n hn γ _ _ h
  obtain ⟨α, h0, h1⟩ := h
  have hp := patch (elementary A n)
    (fun x : A => Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom x) α)
    (fun M _ => dilate A n hn α M (localPath A n hn α h1 M))
  simpa only [h1, h0, one_mul, inv_inv] using (elementary A n).inv_mem hp

end OMA.R_mo_344168_R1_H2_R1
