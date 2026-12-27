import OMAReductions.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1

/-!
# Reduction of `wp-can-a-discrete-logarithm-be-computed-in-polynomial-time.R1.H2`

Proves unconditionally that for any odd prime `p` and generator `g` satisfying the Lucas criterion:
1. `h = 1` has discrete logarithm `0` (`ofBits [] = 0`),
2. `h = g` has discrete logarithm `1` (`ofBits [true] = 1`), and
3. `h = p - 1` has discrete logarithm `(p - 1) / 2` (`ofBits (Nat.bits ((p - 1) / 2)) = (p - 1) / 2`),
   proved via Fermat's little theorem in the field `ZMod p` and the `q = 2` Lucas hypothesis.
Together these discharge `p = 3` completely (`5 ≤ p`) and restrict the core DLOG decider (`H2`) to
`5 ≤ p`, `2 ≤ h`, `h < p - 1`, and `h ≠ g`, coupled with a polynomial-time wrapper (`H1`).
-/

namespace OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1_H2_R1

open OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time

private lemma ofBits_bits : ∀ k : ℕ, ofBits (Nat.bits k) = k := by
  intro k
  induction k using Nat.binaryRec with
  | zero => simp [ofBits]
  | bit b m ih =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩
      simp [ofBits]
    · have hbits : Nat.bits (Nat.bit b m) = b :: Nat.bits m :=
        Nat.bits_append_bit m b (fun hm => by cases b <;> simp_all)
      rw [hbits]
      simp only [ofBits, List.foldr_cons]
      change 2 * ofBits (Nat.bits m) + b.toNat = Nat.bit b m
      rw [ih]
      cases b <;> simp [Nat.bit]

private lemma gen_half_modEq_pred {p g : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hg2 : 2 ≤ g) (hgp : g < p)
    (hlucas : ∀ q : ℕ, q.Prime → q ∣ (p - 1) → ¬ g ^ ((p - 1) / q) ≡ 1 [MOD p]) :
    g ^ ((p - 1) / 2) ≡ p - 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have h2dvd : 2 ∣ p - 1 := by
    rcases hodd with ⟨m, rfl⟩
    exact ⟨m, by omega⟩
  have hg_ne0 : (g : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp hz
    have hle : p ≤ g := Nat.le_of_dvd (by omega) hdvd
    omega
  have hfermat : (g : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hg_ne0
  have hsq : ((g : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have hexp : (p - 1) / 2 * 2 = p - 1 := Nat.div_mul_cancel h2dvd
    rw [hexp]
    exact hfermat
  have hnot1 : (g : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
    intro h1
    apply hlucas 2 Nat.prime_two h2dvd
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_pow, Nat.cast_one] using h1
  have hneg1 : (g : ZMod p) ^ ((p - 1) / 2) = -1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact absurd h1 hnot1
    · exact hm1
  have hpred : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have hp1 : 1 ≤ p := hp.one_le
    have hsum : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      have h' : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hp1, ZMod.natCast_self]
      simpa only [Nat.cast_one] using h'
    exact eq_neg_of_add_eq_zero_left hsum
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_pow, hneg1, hpred]

/-- Polynomial-time wrapper that handles the trivial targets `h = 1` (output `[]`),
`h = g` (output `[true]`), and `h = p - 1` (output `Nat.bits ((p - 1) / 2)`), and delegates
all other `(p, g, h)` instances to a given polynomial-time machine `f`. -/
def H1 : Prop :=
  ∀ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f) →
    ∃ F : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (id : List Bool → List Bool) F) ∧
      ∀ p g h : ℕ,
        F (encNat p ++ encNat g ++ encNat h) =
          if h = 1 then []
          else if h = g then [true]
          else if h = p - 1 then Nat.bits ((p - 1) / 2)
          else f (encNat p ++ encNat g ++ encNat h)

/-- Polynomial-time discrete logarithm restricted to odd primes `p ≥ 5` and non-trivial targets
`2 ≤ h < p - 1` with `h ≠ g`. -/
def H2 : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f) ∧
    ∀ p g h : ℕ, p.Prime → Odd p → 5 ≤ p → 2 ≤ g → g < p →
      2 ≤ h → h < p - 1 → h ≠ g →
      (∀ q : ℕ, q.Prime → q ∣ (p - 1) → ¬ g ^ ((p - 1) / q) ≡ 1 [MOD p]) →
        g ^ ofBits (f (encNat p ++ encNat g ++ encNat h)) ≡ h [MOD p]

theorem main :
    H1 → H2 → OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1.H2 := by
  intro hwrap hcore
  obtain ⟨f, hfpoly, hfspec⟩ := hcore
  obtain ⟨F, hFpoly, hFspec⟩ := hwrap f hfpoly
  refine ⟨F, hFpoly, ?_⟩
  intro p g h hp hodd hg2 hgp hh1 hhp hlucas
  rw [hFspec p g h]
  by_cases h1 : h = 1
  · rw [if_pos h1, h1]
    simp [ofBits]
    exact Nat.ModEq.refl 1
  · rw [if_neg h1]
    by_cases hg : h = g
    · rw [if_pos hg, hg]
      simp [ofBits]
      exact Nat.ModEq.refl g
    · rw [if_neg hg]
      by_cases hpred : h = p - 1
      · rw [if_pos hpred, hpred, ofBits_bits]
        exact gen_half_modEq_pred hp hodd hg2 hgp hlucas
      · rw [if_neg hpred]
        have hp5 : 5 ≤ p := by
          have hp2 : 2 ≤ p := hp.two_le
          have hpne2 : p ≠ 2 := by
            rcases hodd with ⟨m, hm⟩
            omega
          have hpne3 : p ≠ 3 := by
            intro hp3
            subst hp3
            omega
          have hpne4 : p ≠ 4 := by
            intro hp4
            subst hp4
            norm_num at hp
          omega
        exact hfspec p g h hp hodd hp5 hg2 hgp (by omega) (by omega) hg hlucas

end OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1_H2_R1
