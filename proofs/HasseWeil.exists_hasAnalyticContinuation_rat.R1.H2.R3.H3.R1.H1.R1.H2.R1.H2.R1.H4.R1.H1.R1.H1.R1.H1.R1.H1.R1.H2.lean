import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @benfavre
-- H2 := ∀ (g m : ℕ) (Q : Fin g → ℕ), 0 < m →     (∀ i, (Q i).Prime ∧ m ∣ Q i - 1) →     let U := (i : Fin g) → (ZMod (Q i))ˣ     let D := U ⧸ (powMonoidHom m : U →* U).range     Nonempty (D ≃* (Fin g → Multiplicative (ZMod m)))

/- (ZMod p)ˣ is cyclic of order p - 1. Reducing the discrete logarithm modulo m
(m divides p - 1) gives a surjective character onto ZMod m whose kernel is the
group of m-th powers. The product of these characters over the coordinates is
surjective with kernel the m-th powers of the product, and the first isomorphism
theorem finishes. -/

/-- For a prime `p` with `m ∣ p - 1`, reduction of the discrete logarithm modulo `m`
is a surjective character of `(ZMod p)ˣ` whose kernel is the group of `m`-th powers. -/
lemma OMA.unit_char (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (hd : m ∣ p - 1) :
    ∃ c : (ZMod p)ˣ →* Multiplicative (ZMod m), Function.Surjective c ∧
      ∀ u, c u = 1 ↔ ∃ v, v ^ m = u := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero m := ⟨hm.ne'⟩
  set N := Nat.card (ZMod p)ˣ with hN
  have hNp : N = p - 1 := by
    rw [hN, Nat.card_eq_fintype_card, ZMod.card_units p]
  have hmN : m ∣ N := hNp ▸ hd
  have hN0 : NeZero N := ⟨by rw [hNp]; have := hp.two_le; omega⟩
  let e : Multiplicative (ZMod N) ≃* (ZMod p)ˣ := zmodCyclicMulEquiv inferInstance
  let r : ZMod N →+* ZMod m := ZMod.castHom hmN (ZMod m)
  let c : (ZMod p)ˣ →* Multiplicative (ZMod m) :=
    (AddMonoidHom.toMultiplicative r.toAddMonoidHom).comp e.symm.toMonoidHom
  have hc : ∀ u, c u = Multiplicative.ofAdd (r (Multiplicative.toAdd (e.symm u))) := fun u => rfl
  have hr : ∀ k : ℕ, r (k : ZMod N) = (k : ZMod m) := fun k => by
    simp [r]
  refine ⟨c, ?_, ?_⟩
  · intro y
    refine ⟨e (Multiplicative.ofAdd ((Multiplicative.toAdd y).val : ZMod N)), ?_⟩
    rw [hc, MulEquiv.symm_apply_apply, toAdd_ofAdd, hr, ZMod.natCast_zmod_val]
    rfl
  · intro u
    constructor
    · intro h1
      rw [hc] at h1
      set a := Multiplicative.toAdd (e.symm u) with ha
      have h0 : r a = 0 := by
        have := congrArg Multiplicative.toAdd h1
        simpa using this
      have hav : a = (a.val : ZMod N) := (ZMod.natCast_zmod_val a).symm
      rw [hav, hr, ZMod.natCast_eq_zero_iff] at h0
      obtain ⟨t, ht⟩ := h0
      refine ⟨e (Multiplicative.ofAdd (t : ZMod N)), ?_⟩
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
      have : ((m : ZMod N) * (t : ZMod N)) = a := by
        rw [hav, ht]
        push_cast
        ring
      rw [this, ha, ofAdd_toAdd, MulEquiv.apply_symm_apply]
    · rintro ⟨v, rfl⟩
      rw [map_pow]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
  intro g m Q hm hQ
  choose c hsurj hker using fun i => OMA.unit_char (Q i) m (hQ i).1 hm (hQ i).2
  let U := (i : Fin g) → (ZMod (Q i))ˣ
  let φ : U →* (Fin g → Multiplicative (ZMod m)) :=
    MonoidHom.pi fun i => (c i).comp (Pi.evalMonoidHom (fun i => (ZMod (Q i))ˣ) i)
  have hφ : Function.Surjective φ := by
    intro y
    choose u hu using fun i => hsurj i (y i)
    exact ⟨u, funext hu⟩
  have hk : (powMonoidHom m : U →* U).range = φ.ker := by
    ext u
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      funext i
      exact (hker i _).2 ⟨v i, rfl⟩
    · intro h
      have h' : ∀ i, ∃ v, v ^ m = u i := fun i => (hker i (u i)).1 (congrFun h i)
      choose v hv using h'
      exact ⟨v, funext hv⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ)⟩
