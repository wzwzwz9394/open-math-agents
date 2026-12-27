import OMAReductions.R_mo_105865_R1

/-!
# Reduction of mo-105865.R1.H2 to `K = ZMod 2` with the first basis vector as strict identity

Specializing the residue field `K` to `ZMod 2` eliminates the higher-universe field quantifier,
and choosing `u = fun m => if m = 0 then 1 else 0` (`1 ≤ n`) reduces the bilinear unit equation
`∑ m, c i m j * u m = δ_{ij}` to `c i 0 j = δ_{ij}`.
-/

namespace OMA.R_mo_105865_R1_H2_R1

/-- Prime-field `ZMod 2` instances and collapse of the unit sum along the first basis element. -/
def H1 : Prop :=
  CharP (ZMod 2) 2 ∧
  ∀ {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin n → ZMod 2),
    (∀ i j : Fin n, c i ⟨0, hn⟩ j = if i = j then 1 else 0) →
    ∀ i j : Fin n,
      (∑ m : Fin n, c i m j * (if m = ⟨0, hn⟩ then (1 : ZMod 2) else 0)) =
        if i = j then 1 else 0

/-- Existence of a non-liftable commutative associative multiplication table over `ZMod 2` with identity `e₀`. -/
def H2 : Prop :=
  ∃ (n : ℕ) (hn : 0 < n) (c : Fin n → Fin n → Fin n → ZMod 2),
    (∀ i j k, c i j k = c j i k) ∧
    (∀ i j k l, ∑ m, c i j m * c k m l = ∑ m, c i k m * c j m l) ∧
    (∀ i j, c i ⟨0, hn⟩ j = if i = j then 1 else 0) ∧
    ∀ (A : Type) [CommRing A] [IsLocalRing A] (h : A →+* ZMod 2)
      (v : Fin n → A) (d : Fin n → Fin n → Fin n → A),
      (∀ i, h (v i) = if i = ⟨0, hn⟩ then 1 else 0) →
      (∀ i j k, h (d i j k) = c i j k) →
      (∀ i j k, d i j k = d j i k) →
      (∀ i j k l, ∑ m, d i j m * d k m l = ∑ m, d i k m * d j m l) →
      (∀ i j, ∑ m, d i m j * v m = if i = j then 1 else 0) →
      (2 : A) = 0

theorem main : H1 → H2 → OMA.R_mo_105865_R1.H2 := by
  rintro ⟨hchar, hunit_sum⟩ ⟨n, hn, c, hcomm, hassoc, he0, hblock⟩
  exact ⟨n, ZMod 2, inferInstance, inferInstance, hchar,
    (fun m => if m = ⟨0, hn⟩ then 1 else 0), c,
    hcomm, hassoc, hunit_sum hn c he0, hblock⟩

end OMA.R_mo_105865_R1_H2_R1
