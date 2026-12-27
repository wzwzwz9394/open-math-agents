import OMAReductions.R_mo_217638_R1_H2_R1_H2_R2

-- Step mo-217638.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction mo-217638.R1.H2.R1.H2.R2
-- Credit: @amp2600
-- H1 := ∀ (K : Type) [Field K] [Countable K], ∀ d : ℕ, 2 ≤ d →   ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,     f.IsHomogeneous d → Irreducible f →     (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) →     ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),       (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,         x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0 ∧         (∀ g : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,           MvPolynomial.eval x (MvPolynomial.map φ g) = 0 ↔ f ∣ g) ∧         (∀ z : L, ∃ a b : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,           MvPolynomial.eval x (MvPolynomial.map φ b) ≠ 0 ∧           z * MvPolynomial.eval x (MvPolynomial.map φ b) =             MvPolynomial.eval x (MvPolynomial.map φ a)))

open Finset
open MvPolynomial

private lemma countFrac (A : Type) [CommRing A] [IsDomain A] [Countable A] :
    Countable (FractionRing A) := by
  let ι := algebraMap A (FractionRing A)
  have h : Function.Surjective (fun p : A × A => ι p.1 / ι p.2) := by
    intro z
    obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective A z
    exact ⟨(a,b),h⟩
  exact h.countable

theorem OMA.solution : OMA.R_mo_217638_R1_H2_R1_H2_R2.H1 := by
  intro K _ _ d hd f hom irr _
  let V := Fin (Nat.sqrt (d^3)+1)
  let R := MvPolynomial V K
  let I : Ideal R := Ideal.span {f}
  let : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let A := R ⧸ I
  let L := FractionRing A
  let π : R →+* A := Ideal.Quotient.mk I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let : Countable R := by
    change Countable (AddMonoidAlgebra K (V →₀ ℕ))
    exact AddMonoidAlgebra.coeff_injective.countable
  let : Countable A := hπ.countable
  let ι : A →+* L := algebraMap A L
  have inj : Function.Injective ι := IsFractionRing.injective A L
  let e : R →+* L := ι.comp π
  let φ : K →+* L := e.comp C
  let x : V → L := fun i => e (X i)
  have he : (eval x).comp (MvPolynomial.map φ) = e := by
    ext <;> simp [φ,x]
  have ev (g : R) : eval x (MvPolynomial.map φ g) = ι (π g) := RingHom.congr_fun he g
  have ker (g : R) : eval x (MvPolynomial.map φ g) = 0 ↔ f ∣ g := by
    rw [ev, ← map_zero ι, inj.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  refine ⟨L,inferInstance,countFrac A,φ,x,?_,(ker f).mpr dvd_rfl,ker,?_⟩
  · intro h
    let i : V := 0
    have hi : f ∣ X i := (ker _).mp (by rw [ev]; exact congrFun h i)
    obtain ⟨g,hg⟩ := hi
    have hn : g ≠ 0 := by
      intro h0
      rw [h0,mul_zero] at hg
      exact X_ne_zero i hg
    have de := congrArg totalDegree hg
    rw [totalDegree_X,totalDegree_mul_of_isDomain irr.ne_zero hn,hom.totalDegree irr.ne_zero] at de
    omega
  · intro z
    obtain ⟨u,v,hv,h⟩ := IsFractionRing.div_surjective A z
    obtain ⟨a,ha⟩ := hπ u
    obtain ⟨b,hb⟩ := hπ v
    refine ⟨a,b,?_⟩
    rw [ev,ev,hb,ha]
    have nz : ι v ≠ 0 := by
      rw [← map_zero ι, ne_eq, inj.eq_iff]
      exact nonZeroDivisors.ne_zero hv
    exact ⟨nz,(eq_div_iff nz).mp h.symm⟩
