import OMAReductions.R_mo_217638_R1_H2_R1

/-!
# Generic splitting and finite towers

H1 asks for the fraction field of the affine coordinate ring of
each requested irreducible form. Its generic point has precisely
the prescribed equation ideal, and every field element must be a
quotient of evaluations. This excludes arbitrary further extensions,
which could introduce unrelated zeros. The coordinate ring is a
domain by irreducibility in a polynomial UFD. The variables cannot
all vanish modulo a form of degree at least two.

H2 asks for an initial form which stays anisotropic at the ends
of all finite towers of just these generic extensions, including
the empty tower. One can try ruling out rational points on its
projective hypersurface over these iterated function fields.
This geometric obstruction is conjectural and can be stronger
than choosing some splitting extension at each stage.

Reachability supplies the stable predicate. Appending one generic
step needs no compatibility between witnesses at different bounds D.
Both child statements remain open here.

Credit: @TheBeems
-/

namespace OMA.R_mo_217638_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ (K : Type) [Field K] [Countable K], ∀ d : ℕ, 2 ≤ d →
  ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
    f.IsHomogeneous d → Irreducible f →
    (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) →
    ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
      (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
        x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0 ∧
        (∀ g : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
          MvPolynomial.eval x (MvPolynomial.map φ g) = 0 ↔ f ∣ g) ∧
        (∀ z : L, ∃ a b : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
          MvPolynomial.eval x (MvPolynomial.map φ b) ≠ 0 ∧
          z * MvPolynomial.eval x (MvPolynomial.map φ b) =
            MvPolynomial.eval x (MvPolynomial.map φ a)))

def H2 : Prop :=
  ∃ d0 n0 : ℕ, 1 ≤ d0 ∧ d0 < n0 ∧ ∀ D : ℕ,
  let State := Σ K : Type, Σ hK : Field K,
      letI : Field K := hK
      MvPolynomial (Fin n0) K
  let Step : State → State → Prop := fun s t =>
    letI : Field s.1 := s.2.1
    letI : Field t.1 := t.2.1
    let K := s.1
    let L := t.1
    ∃ (φ : K →+* L), t.2.2 = MvPolynomial.map φ s.2.2 ∧
      Countable L ∧ ∃ d : ℕ, 2 ≤ d ∧ d ≤ D ∧
      ∃ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
        f.IsHomogeneous d ∧ Irreducible f ∧
        (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) ∧
        (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
        x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0 ∧
        (∀ g : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
          MvPolynomial.eval x (MvPolynomial.map φ g) = 0 ↔ f ∣ g) ∧
        (∀ z : L, ∃ a b : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
          MvPolynomial.eval x (MvPolynomial.map φ b) ≠ 0 ∧
          z * MvPolynomial.eval x (MvPolynomial.map φ b) =
            MvPolynomial.eval x (MvPolynomial.map φ a)))
  ∃ (K0 : Type) (k0 : Field K0) (_ : Countable K0) (F0 : MvPolynomial (Fin n0) K0),
    F0.IsHomogeneous d0 ∧
    ∀ (K : Type) [k : Field K] (F : MvPolynomial (Fin n0) K),
      Relation.ReflTransGen Step ⟨K0, k0, F0⟩ ⟨K, k, F⟩ →
      ∀ x : Fin n0 → K, x ≠ 0 → MvPolynomial.eval x F ≠ 0

theorem main : H1 → H2 → OMA.R_mo_217638_R1_H2_R1.H2 := by
  intro splitForm towers
  obtain ⟨d0, n0, hpos, hlt, ht⟩ := towers
  refine ⟨d0, n0, hpos, hlt, ?_⟩
  intro D
  let State := Σ K : Type, Σ hK : Field K,
      letI : Field K := hK
      MvPolynomial (Fin n0) K
  let Step : State → State → Prop := fun s t =>
    letI : Field s.1 := s.2.1
    letI : Field t.1 := t.2.1
    let K := s.1
    let L := t.1
    ∃ (φ : K →+* L), t.2.2 = MvPolynomial.map φ s.2.2 ∧
      Countable L ∧ ∃ d : ℕ, 2 ≤ d ∧ d ≤ D ∧
      ∃ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
        f.IsHomogeneous d ∧ Irreducible f ∧
        (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) ∧
        (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
        x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0 ∧
        (∀ g : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
          MvPolynomial.eval x (MvPolynomial.map φ g) = 0 ↔ f ∣ g) ∧
        (∀ z : L, ∃ a b : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
          MvPolynomial.eval x (MvPolynomial.map φ b) ≠ 0 ∧
          z * MvPolynomial.eval x (MvPolynomial.map φ b) =
            MvPolynomial.eval x (MvPolynomial.map φ a)))
  obtain ⟨K0, k0, c0, F0, hom, safe⟩ := ht D
  letI : Field K0 := k0
  let seed : State := ⟨K0, k0, F0⟩
  let Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop :=
    fun (K : Type) [k : Field K] F =>
      Relation.ReflTransGen Step seed ⟨K, k, F⟩
  refine ⟨Good, ⟨K0, k0, c0, F0, hom, Relation.ReflTransGen.refl⟩, ?_, ?_⟩
  · intro K k F path
    exact safe K F path
  · intro K k c F _ path d hd hD f hf hirr hno
    obtain ⟨L, l, cl, φ, x, hx, zero, ker, frac⟩ := splitForm K d hd f hf hirr hno
    letI : Field L := l
    refine ⟨L, l, cl, φ, ⟨x, hx, zero⟩, ?_⟩
    apply Relation.ReflTransGen.tail path
    exact ⟨φ, rfl, cl, d, hd, hD, f, hf, hirr, hno, x, hx, zero, ker, frac⟩

end OMA.R_mo_217638_R1_H2_R1_H2_R2
