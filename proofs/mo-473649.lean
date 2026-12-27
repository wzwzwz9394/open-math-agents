import OMAStatements.S_mo_473649
import Mathlib

/-!
# Disproof of Constructive Tarski–Seidenberg and co-Tarski–Seidenberg (MO 473649)

We refute both the constructive Tarski–Seidenberg and co-Tarski–Seidenberg theorems using the
compact totally disconnected metric space
`StoneSeq = {0} ∪ {1 / (n + 1) | n ∈ ℕ} ⊂ ℝ`.
- For Tarski–Seidenberg, we take the parameter-free formula `x * y = c` (encoded purely in
  `(+, ·, <)` as `¬(x * y < c) ∧ ¬(c < x * y)`).
- For co-Tarski–Seidenberg, we take the parameter-free formula `(x * y = c) → (z < z + z)`
  (with `z` the inclusion `StoneSeq → ℝ`, so `⟦z < z + z⟧_V = V \ {0}`).

Given any open neighborhood `U` of `0`, any quantifier-free formula `ψ`, and any finite tuple of
local continuous parameters `d : Fin k → C(U, ℝ)`, we expand each atomic difference `t₂ - t₁` as
a polynomial in `(s, λ)` under `(x, c) = (s, λ * s)` via `Polynomial (Polynomial ℝ)`. At each
isolated point `1 / (n + 1) ∈ U`, the nonzero trailing coefficients in `λ` have uniformly bounded
total root count `S`, so by the pigeonhole principle and intermediate value theorem some interval
`[idx + 1, idx + 3/2]` avoids all roots, giving a small positive `s` at which `λ = idx + 1` and
`λ = idx + 3/2` produce identical strict signs for all atoms of `ψ`. A second pigeonhole step
extracts an infinite set `A` with constant `idx = kStar`, yielding global continuous functions
`x, c₁, c₂ : C(StoneSeq, ℝ)` that agree on every atom of `ψ` over `U`, while `c₁ / x ≡ kStar + 1`
extends continuously to `0` and `c₂ / x` alternates between `kStar + 1` and `kStar + 3/2` along
`A`, preventing any local continuous quotient at `0`.
-/

namespace OMA.P_mo_473649

open OMA.S_mo_473649 Polynomial TopologicalSpace

/-! ### Section 1: The Stone space `StoneSeq` -/

/-- The convergent sequence space `{0} ∪ {1 / (n + 1) | n ∈ ℕ}` as a subspace of `ℝ`. -/
abbrev StoneSeq : Type :=
  {r : ℝ // r = 0 ∨ ∃ n : ℕ, r = 1 / ((n : ℝ) + 1)}

/-- The limit point `0 ∈ StoneSeq`. -/
def stoneZero : StoneSeq :=
  ⟨0, Or.inl rfl⟩

/-- The `n`-th isolated point `1 / (n + 1) ∈ StoneSeq`. -/
noncomputable def stonePt (n : ℕ) : StoneSeq :=
  ⟨1 / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩

lemma stonePt_val (n : ℕ) : (stonePt n : ℝ) = 1 / ((n : ℝ) + 1) := rfl

lemma stoneZero_val : (stoneZero : ℝ) = 0 := rfl

lemma stonePt_pos (n : ℕ) : (0 : ℝ) < (stonePt n : ℝ) := by
  rw [stonePt_val]
  positivity

lemma stoneSeq_nonneg (p : StoneSeq) : (0 : ℝ) ≤ (p : ℝ) := by
  rcases p.2 with h0 | ⟨n, hn⟩
  · rw [h0]
  · rw [hn]; positivity

lemma stonePt_injective : Function.Injective stonePt := by
  intro a b hab
  have hval : (1 : ℝ) / ((a : ℝ) + 1) = 1 / ((b : ℝ) + 1) := congrArg Subtype.val hab
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have heq : (a : ℝ) + 1 = (b : ℝ) + 1 := by
    have h1 := (div_eq_div_iff ha.ne' hb.ne').mp hval
    linarith
  exact Nat.cast_injective (R := ℝ) (by linarith)

lemma stonePt_ne_zero (n : ℕ) : stonePt n ≠ stoneZero := by
  intro h
  have := congrArg Subtype.val h
  exact (stonePt_pos n).ne' this

lemma tendsto_stonePt : Filter.Tendsto stonePt Filter.atTop (nhds stoneZero) := by
  refine tendsto_subtype_rng.mpr ?_
  simpa [stonePt_val, stoneZero_val] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma isCompact_stoneSeqSet :
    IsCompact {r : ℝ | r = 0 ∨ ∃ n : ℕ, r = 1 / ((n : ℝ) + 1)} := by
  have hset :
      {r : ℝ | r = 0 ∨ ∃ n : ℕ, r = 1 / ((n : ℝ) + 1)} =
        insert (0 : ℝ) (Set.range (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))) := by
    ext r
    simp [eq_comm]
  rw [hset]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range

instance : CompactSpace StoneSeq :=
  isCompact_iff_compactSpace.mp isCompact_stoneSeqSet

lemma stoneSeq_not_preconnected_of_lt {s : Set StoneSeq} (hs : IsPreconnected s)
    {a b : StoneSeq} (ha : a ∈ s) (hb : b ∈ s) (hlt : (a : ℝ) < (b : ℝ)) : False := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (stoneSeq_nonneg a) hlt
  rcases b.2 with hb0 | ⟨n, hbn⟩
  · linarith
  · let lo : ℝ := max (a : ℝ) (1 / ((n : ℝ) + 2))
    have hlo_lt : lo < 1 / ((n : ℝ) + 1) := by
      refine max_lt (hbn ▸ hlt) ?_
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
      exact one_div_lt_one_div_of_lt h1 h2
    let mid : ℝ := (lo + 1 / ((n : ℝ) + 1)) / 2
    have hlo_mid : lo < mid := by dsimp [mid]; linarith
    have hmid_hi : mid < 1 / ((n : ℝ) + 1) := by dsimp [mid]; linarith
    have ha_mid : (a : ℝ) < mid := lt_of_le_of_lt (le_max_left _ _) hlo_mid
    have hmid_b : mid < (b : ℝ) := by rw [hbn]; exact hmid_hi
    have hmid_mem : ∀ p : StoneSeq, (p : ℝ) ≠ mid := by
      intro p hp
      have hlo_ge : 1 / ((n : ℝ) + 2) ≤ lo := le_max_right _ _
      rcases p.2 with hp0 | ⟨k, hpk⟩
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      · by_cases hkn : k ≤ n
        · have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkn
          have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le hpos hk1
          linarith
        · have hnk : n + 2 ≤ k + 1 := by omega
          have hk2 : (n : ℝ) + 2 ≤ (k : ℝ) + 1 := by exact_mod_cast hnk
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
            one_div_le_one_div_of_le hpos hk2
          linarith
    let U₁ : Set StoneSeq := {p | (p : ℝ) < mid}
    let U₂ : Set StoneSeq := {p | mid < (p : ℝ)}
    have hU₁ : IsOpen U₁ := isOpen_lt continuous_subtype_val continuous_const
    have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_subtype_val
    have hcov : s ⊆ U₁ ∪ U₂ := by
      intro p _
      rcases lt_or_gt_of_ne (hmid_mem p) with h | h
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨p, _, hp1, hp2⟩ := hs U₁ U₂ hU₁ hU₂ hcov ⟨a, ha, ha_mid⟩ ⟨b, hb, hmid_b⟩
    change (p : ℝ) < mid at hp1
    change mid < (p : ℝ) at hp2
    exact lt_asymm hp1 hp2

lemma stoneSeq_totallyDisconnected :
    ∀ s : Set StoneSeq, IsPreconnected s → s.Subsingleton := by
  intro s hs a ha b hb
  by_contra hab
  have hval : (a : ℝ) ≠ (b : ℝ) := fun h => hab (Subtype.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact stoneSeq_not_preconnected_of_lt hs ha hb hlt
  · exact stoneSeq_not_preconnected_of_lt hs hb ha hgt

instance : TotallyDisconnectedSpace StoneSeq :=
  ⟨fun s _ hs => stoneSeq_totallyDisconnected s hs⟩

lemma isOpen_singleton_stonePt (n : ℕ) : IsOpen ({stonePt n} : Set StoneSeq) := by
  let hi : ℝ := if n = 0 then 2 else 1 / (n : ℝ)
  have heq :
      ({stonePt n} : Set StoneSeq) =
        {p : StoneSeq | 1 / ((n : ℝ) + 2) < (p : ℝ)} ∩ {p : StoneSeq | (p : ℝ) < hi} := by
    ext p
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [stonePt_val]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      · rw [stonePt_val]
        dsimp [hi]
        split_ifs with hn0
        · subst hn0; norm_num
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          exact one_div_lt_one_div_of_lt hn_pos (by linarith)
    · rintro ⟨hlo, hhi⟩
      rcases p.2 with hp0 | ⟨k, hpk⟩
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      · have hkn : k ≤ n := by
          by_contra hlt
          have hge : n + 2 ≤ k + 1 := by omega
          have hk2 : (n : ℝ) + 2 ≤ (k : ℝ) + 1 := by exact_mod_cast hge
          have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
            one_div_le_one_div_of_le (by positivity) hk2
          linarith
        have hnk : n ≤ k := by
          by_contra hlt
          have hklt : k < n := by omega
          have hn0 : n ≠ 0 := by omega
          have hk1 : k + 1 ≤ n := by omega
          have hk1r : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk1
          have hle : 1 / (n : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) hk1r
          dsimp [hi] at hhi
          rw [if_neg hn0] at hhi
          linarith
        have hkeq : k = n := le_antisymm hkn hnk
        exact Subtype.ext (by rw [hpk, hkeq, stonePt_val])
  rw [heq]
  exact (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

lemma continuous_of_bound_stoneSeq {f : StoneSeq → ℝ} (h0 : f stoneZero = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p : StoneSeq, |f p| ≤ C * (p : ℝ)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  rcases p.2 with hp0 | ⟨n, hpn⟩
  · have hpz : p = stoneZero := Subtype.ext hp0
    subst hpz
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    refine ⟨ε / (C + 1), by positivity, fun q hq => ?_⟩
    rw [Real.dist_eq, h0, sub_zero]
    have hq_val : (q : ℝ) < ε / (C + 1) := by
      have hd : dist q stoneZero = |(q : ℝ) - 0| := rfl
      rw [hd, sub_zero, abs_of_nonneg (stoneSeq_nonneg q)] at hq
      exact hq
    have h1 : |f q| ≤ C * (q : ℝ) := hb q
    have h2 : C * (q : ℝ) ≤ C * (ε / (C + 1)) :=
      mul_le_mul_of_nonneg_left hq_val.le hC
    have h3 : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    exact lt_of_le_of_lt (le_trans h1 h2) h3
  · have hpn' : p = stonePt n := Subtype.ext hpn
    subst hpn'
    have hmem : ({stonePt n} : Set StoneSeq) ∈ nhds (stonePt n) :=
      (isOpen_singleton_stonePt n).mem_nhds rfl
    have hev : f =ᶠ[nhds (stonePt n)] fun _ => f (stonePt n) := by
      refine Filter.mem_of_superset hmem ?_
      intro q hq
      simp only [Set.mem_singleton_iff] at hq
      simp [hq]
    exact continuousAt_const.congr hev.symm

/-! ### Section 2: Polynomial expansion and trailing-coefficient sign invariance -/

/-- Pure pointwise term evaluation on real vectors. -/
def evalTermPt {n k : ℕ} (xv : Fin n → ℝ) (dv : Fin k → ℝ) : Term n k → ℝ
  | .var i => xv i
  | .param j => dv j
  | .add t₁ t₂ => evalTermPt xv dv t₁ + evalTermPt xv dv t₂
  | .mul t₁ t₂ => evalTermPt xv dv t₁ * evalTermPt xv dv t₂

lemma evalTerm_eq_evalTermPt {X : Type*} [TopologicalSpace X] {U : Opens X} {n k : ℕ}
    (x : Fin n → C(U, ℝ)) (d : Fin k → C(U, ℝ)) (t : Term n k) (u : U) :
    evalTerm x d t u = evalTermPt (fun i => x i u) (fun j => d j u) t := by
  induction t with
  | var i => rfl
  | param j => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [evalTerm, evalTermPt, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [evalTerm, evalTermPt, ih₁, ih₂]

/-- Replace coordinates `0` and `1` of `g : Fin n → ℝ` with `s` and `lam * s`. -/
def set01 {n : ℕ} (g : Fin n → ℝ) (s lam : ℝ) : Fin n → ℝ :=
  fun i => if i.val = 0 then s else if i.val = 1 then lam * s else g i

/-- Expand a term as a polynomial in `s` whose coefficients are polynomials in `λ`,
under the substitution `x₀ = s`, `x₁ = λ * s`, `x_i = g i` (`i ≥ 2`), `d_j = dv j`. -/
noncomputable def termToPoly {n k : ℕ} (g : Fin n → ℝ) (dv : Fin k → ℝ) :
    Term n k → Polynomial (Polynomial ℝ)
  | .var i =>
      if i.val = 0 then Polynomial.X
      else if i.val = 1 then Polynomial.C Polynomial.X * Polynomial.X
      else Polynomial.C (Polynomial.C (g i))
  | .param j => Polynomial.C (Polynomial.C (dv j))
  | .add t₁ t₂ => termToPoly g dv t₁ + termToPoly g dv t₂
  | .mul t₁ t₂ => termToPoly g dv t₁ * termToPoly g dv t₂

lemma eval_map_termToPoly {n k : ℕ} (g : Fin n → ℝ) (dv : Fin k → ℝ)
    (t : Term n k) (s lam : ℝ) :
    ((termToPoly g dv t).map (Polynomial.evalRingHom lam)).eval s =
      evalTermPt (set01 g s lam) dv t := by
  induction t with
  | var i =>
      simp only [termToPoly, evalTermPt, set01]
      split_ifs <;> simp
  | param j =>
      simp [termToPoly, evalTermPt]
  | add t₁ t₂ ih₁ ih₂ =>
      simp [termToPoly, evalTermPt, Polynomial.map_add, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
      simp [termToPoly, evalTermPt, Polynomial.map_mul, ih₁, ih₂]

/-- Upper bound on the total degree of a term in `(x₀, x₁)`. -/
def termDeg {n k : ℕ} : Term n k → ℕ
  | .var i => if i.val = 0 ∨ i.val = 1 then 1 else 0
  | .param _ => 0
  | .add t₁ t₂ => max (termDeg t₁) (termDeg t₂)
  | .mul t₁ t₂ => termDeg t₁ + termDeg t₂

lemma termToPoly_coeff_eq_zero {n k : ℕ} (g : Fin n → ℝ) (dv : Fin k → ℝ)
    (t : Term n k) : ∀ m, termDeg t < m → (termToPoly g dv t).coeff m = 0 := by
  induction t with
  | var i =>
      intro m hm
      simp only [termToPoly, termDeg] at hm ⊢
      by_cases h0 : i.val = 0
      · simp only [h0, true_or, ↓reduceIte] at hm ⊢
        rw [Polynomial.coeff_X, if_neg (by omega)]
      · by_cases h1 : i.val = 1
        · rw [if_neg h0, if_pos h1]
          simp only [h1, or_true, ↓reduceIte] at hm
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by omega), mul_zero]
        · simp only [h0, h1, or_self, ↓reduceIte] at hm ⊢
          rw [Polynomial.coeff_C, if_neg (by omega)]
  | param j =>
      intro m hm
      simp only [termToPoly, termDeg] at hm ⊢
      rw [Polynomial.coeff_C, if_neg (by omega)]
  | add t₁ t₂ ih₁ ih₂ =>
      intro m hm
      simp only [termToPoly, termDeg] at hm ⊢
      rw [Polynomial.coeff_add, ih₁ m (lt_of_le_of_lt (le_max_left _ _) hm),
        ih₂ m (lt_of_le_of_lt (le_max_right _ _) hm), add_zero]
  | mul t₁ t₂ ih₁ ih₂ =>
      intro m hm
      simp only [termToPoly, termDeg] at hm ⊢
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : x.1 + x.2 = m := by simpa using hx
      by_cases h1 : termDeg t₁ < x.1
      · rw [ih₁ x.1 h1, zero_mul]
      · have h2 : termDeg t₂ < x.2 := by omega
        rw [ih₂ x.2 h2, mul_zero]

lemma termToPoly_coeff_natDegree_le {n k : ℕ} (g : Fin n → ℝ) (dv : Fin k → ℝ)
    (t : Term n k) : ∀ m, ((termToPoly g dv t).coeff m).natDegree ≤ m := by
  induction t with
  | var i =>
      intro m
      simp only [termToPoly]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte]
        rw [Polynomial.coeff_X]
        split_ifs <;> simp
      · by_cases h1 : i.val = 1
        · rw [if_neg h0, if_pos h1, Polynomial.coeff_C_mul, Polynomial.coeff_X]
          split_ifs with hm
          · subst hm; simp
          · simp
        · simp only [h0, h1, ↓reduceIte]
          rw [Polynomial.coeff_C]
          split_ifs <;> simp
  | param j =>
      intro m
      simp only [termToPoly, Polynomial.coeff_C]
      split_ifs <;> simp
  | add t₁ t₂ ih₁ ih₂ =>
      intro m
      simp only [termToPoly, Polynomial.coeff_add]
      exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (ih₁ m) (ih₂ m))
  | mul t₁ t₂ ih₁ ih₂ =>
      intro m
      simp only [termToPoly, Polynomial.coeff_mul]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
      have hsum : x.1 + x.2 = m := by simpa using hx
      calc
        ((termToPoly g dv t₁).coeff x.1 * (termToPoly g dv t₂).coeff x.2).natDegree
            ≤ ((termToPoly g dv t₁).coeff x.1).natDegree +
              ((termToPoly g dv t₂).coeff x.2).natDegree := Polynomial.natDegree_mul_le
        _ ≤ x.1 + x.2 := add_le_add (ih₁ x.1) (ih₂ x.2)
        _ = m := hsum

lemma diff_trailingCoeff_natDegree_le {n k : ℕ} (g : Fin n → ℝ) (dv : Fin k → ℝ)
    (t₁ t₂ : Term n k) :
    ((termToPoly g dv t₂ - termToPoly g dv t₁).trailingCoeff).natDegree ≤
      max (termDeg t₁) (termDeg t₂) := by
  set P := termToPoly g dv t₂ - termToPoly g dv t₁
  by_cases hP : P = 0
  · simp [hP]
  · have htd : P.natTrailingDegree ≤ max (termDeg t₁) (termDeg t₂) := by
      by_contra hlt
      push Not at hlt
      have h0 : P.coeff P.natTrailingDegree = 0 := by
        simp only [P, Polynomial.coeff_sub]
        rw [termToPoly_coeff_eq_zero g dv t₂ _ (lt_of_le_of_lt (le_max_right _ _) hlt),
          termToPoly_coeff_eq_zero g dv t₁ _ (lt_of_le_of_lt (le_max_left _ _) hlt), sub_self]
      have hne : P.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_eq_zero.not.mpr hP
      exact hne h0
    have hcoeff : (P.coeff P.natTrailingDegree).natDegree ≤ P.natTrailingDegree := by
      simp only [P, Polynomial.coeff_sub]
      exact le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (termToPoly_coeff_natDegree_le g dv t₂ _)
          (termToPoly_coeff_natDegree_le g dv t₁ _))
    exact le_trans hcoeff htd

/-- All atomic `<` pairs occurring in a quantifier-free formula. -/
def atomsOfQFForm {n k : ℕ} : QFForm n k → List (Term n k × Term n k)
  | .lt t₁ t₂ => [(t₁, t₂)]
  | .top => []
  | .bot => []
  | .and φ ψ => atomsOfQFForm φ ++ atomsOfQFForm ψ
  | .or φ ψ => atomsOfQFForm φ ++ atomsOfQFForm ψ
  | .imp φ ψ => atomsOfQFForm φ ++ atomsOfQFForm ψ

/-- Maximum total degree among all terms appearing in a list of atomic pairs. -/
def maxAtomDeg {n k : ℕ} : List (Term n k × Term n k) → ℕ
  | [] => 0
  | (t₁, t₂) :: rest => max (max (termDeg t₁) (termDeg t₂)) (maxAtomDeg rest)

lemma le_maxAtomDeg {n k : ℕ} {L : List (Term n k × Term n k)} {t₁ t₂ : Term n k}
    (h : (t₁, t₂) ∈ L) : max (termDeg t₁) (termDeg t₂) ≤ maxAtomDeg L := by
  induction L with
  | nil => cases h
  | cons hd tl ih =>
      rcases List.mem_cons.mp h with heq | hmem
      · subst heq; exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)

lemma exists_good_interval (bad : Finset ℝ) (S : ℕ) (hcard : bad.card ≤ S) :
    ∃ idx : Fin (S + 1),
      ∀ r ∈ bad, ¬ (((idx : ℕ) : ℝ) + 1 ≤ r ∧ r ≤ ((idx : ℕ) : ℝ) + 3 / 2) := by
  by_contra hall
  push Not at hall
  choose f hf_mem hf_lo hf_hi using hall
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have h1 := hf_hi a
      have h2 := hf_lo b
      linarith
    · have hle : ((b : ℕ) : ℝ) + 1 ≤ ((a : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      have h1 := hf_hi b
      have h2 := hf_lo a
      linarith
  have hsub : Finset.univ.image f ⊆ bad := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨a, _, rfl⟩
    exact hf_mem a
  have hle_card : S + 1 ≤ bad.card := by
    calc
      S + 1 = (Finset.univ : Finset (Fin (S + 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ bad.card := Finset.card_le_card hsub
  omega

lemma poly_same_sign_of_no_root_Icc (h : Polynomial ℝ) {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ r ∈ Set.Icc a b, h.eval r ≠ 0) :
    (0 < h.eval a ∧ 0 < h.eval b) ∨ (h.eval a < 0 ∧ h.eval b < 0) := by
  have ha : h.eval a ≠ 0 := hno a (Set.left_mem_Icc.mpr hab)
  have hb : h.eval b ≠ 0 := hno b (Set.right_mem_Icc.mpr hab)
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · exact Or.inr ⟨ha_neg, hb_neg⟩
    · have hmem : (0 : ℝ) ∈ Set.Icc (h.eval a) (h.eval b) := ⟨ha_neg.le, hb_pos.le⟩
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Icc hab h.continuous.continuousOn hmem
      exact (hno r hr_mem hr_eq).elim
  · rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · have hmem : (0 : ℝ) ∈ Set.Icc (h.eval b) (h.eval a) := ⟨hb_neg.le, ha_pos.le⟩
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Icc' hab h.continuous.continuousOn hmem
      exact (hno r hr_mem hr_eq).elim
    · exact Or.inl ⟨ha_pos, hb_pos⟩

lemma poly_sign_near_zero (q : Polynomial ℝ) (m₀ : ℕ)
    (hlow : ∀ j < m₀, q.coeff j = 0) (hcoeff : q.coeff m₀ ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ s : ℝ, 0 < s → s < ε →
      (0 < q.coeff m₀ → 0 < q.eval s) ∧ (q.coeff m₀ < 0 → q.eval s < 0) := by
  let B : ℝ := ∑ j ∈ Finset.range (q.natDegree + 1), |q.coeff j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc_pos : 0 < |q.coeff m₀| := abs_pos.mpr hcoeff
  refine ⟨min 1 (|q.coeff m₀| / (B + 1)), by positivity, fun s hs_pos hs_lt => ?_⟩
  have hs1 : s ≤ 1 := (lt_of_lt_of_le hs_lt (min_le_left _ _)).le
  have hsB : s < |q.coeff m₀| / (B + 1) := lt_of_lt_of_le hs_lt (min_le_right _ _)
  have hm₀_mem : m₀ ∈ Finset.range (q.natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hcoeff))
  have heval :
      q.eval s - q.coeff m₀ * s ^ m₀ =
        ∑ j ∈ (Finset.range (q.natDegree + 1)).erase m₀, q.coeff j * s ^ j := by
    rw [Polynomial.eval_eq_sum_range, ← Finset.add_sum_erase _ _ hm₀_mem]
    ring
  have htail :
      |q.eval s - q.coeff m₀ * s ^ m₀| ≤ s ^ m₀ * s * B := by
    rw [heval]
    calc
      |∑ j ∈ (Finset.range (q.natDegree + 1)).erase m₀, q.coeff j * s ^ j|
          ≤ ∑ j ∈ (Finset.range (q.natDegree + 1)).erase m₀, |q.coeff j * s ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ (Finset.range (q.natDegree + 1)).erase m₀, s ^ m₀ * s * |q.coeff j| := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_ne : j ≠ m₀ := (Finset.mem_erase.mp hj).1
            by_cases hjlt : j < m₀
            · rw [hlow j hjlt, zero_mul, abs_zero]
              positivity
            · have hjge : m₀ + 1 ≤ j := by omega
              have hpow : s ^ j ≤ s ^ (m₀ + 1) :=
                pow_le_pow_of_le_one hs_pos.le hs1 hjge
              rw [pow_succ] at hpow
              rw [abs_mul, abs_of_pos (pow_pos hs_pos j)]
              calc
                |q.coeff j| * s ^ j ≤ |q.coeff j| * (s ^ m₀ * s) :=
                  mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
                _ = s ^ m₀ * s * |q.coeff j| := by ring
      _ ≤ ∑ j ∈ Finset.range (q.natDegree + 1), s ^ m₀ * s * |q.coeff j| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by
              positivity
      _ = s ^ m₀ * s * B := by rw [← Finset.mul_sum]
  have hstrict : |q.eval s - q.coeff m₀ * s ^ m₀| < s ^ m₀ * |q.coeff m₀| := by
    have hsm : 0 < s ^ m₀ := pow_pos hs_pos m₀
    have h1 : s * B < |q.coeff m₀| := by
      have h2 : s * (B + 1) < |q.coeff m₀| := (lt_div_iff₀ (by linarith)).mp hsB
      nlinarith
    calc
      |q.eval s - q.coeff m₀ * s ^ m₀| ≤ s ^ m₀ * s * B := htail
      _ = s ^ m₀ * (s * B) := by ring
      _ < s ^ m₀ * |q.coeff m₀| := mul_lt_mul_of_pos_left h1 hsm
  have habs := abs_sub_lt_iff.mp hstrict
  have hsm : 0 < s ^ m₀ := pow_pos hs_pos m₀
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · rw [abs_of_pos hpos] at habs
    linarith
  · rw [abs_of_neg hneg] at habs
    linarith

lemma exists_small_pos_forall {α : Type*} (L : List α) (P : α → ℝ → Prop)
    (hP : ∀ a ∈ L, ∃ ε > (0 : ℝ), ∀ s, 0 < s → s < ε → P a s) (b : ℝ) (hb : 0 < b) :
    ∃ s : ℝ, 0 < s ∧ s ≤ b ∧ ∀ a ∈ L, P a s := by
  have hmin : ∃ ε > (0 : ℝ), ∀ a ∈ L, ∀ s, 0 < s → s < ε → P a s := by
    induction L with
    | nil => exact ⟨1, one_pos, fun _ h => by cases h⟩
    | cons hd tl ih =>
        obtain ⟨ε₁, hε₁, h1⟩ := hP hd List.mem_cons_self
        obtain ⟨ε₂, hε₂, h2⟩ := ih (fun a ha => hP a (List.mem_cons_of_mem _ ha))
        refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun a ha s hs hs_lt => ?_⟩
        rcases List.mem_cons.mp ha with rfl | htl
        · exact h1 s hs (lt_of_lt_of_le hs_lt (min_le_left _ _))
        · exact h2 a htl s hs (lt_of_lt_of_le hs_lt (min_le_right _ _))
  obtain ⟨ε, hε, hall⟩ := hmin
  refine ⟨min b (ε / 2), lt_min hb (half_pos hε), min_le_left _ _, fun a ha => ?_⟩
  exact hall a ha _ (lt_min hb (half_pos hε))
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))

lemma exists_point_choice {n k : ℕ} (L : List (Term n k × Term n k))
    (g : Fin n → ℝ) (dv : Fin k → ℝ) (b : ℝ) (hb : 0 < b) :
    ∃ (idx : Fin (L.length * maxAtomDeg L + 1)) (s : ℝ),
      0 < s ∧ s ≤ b ∧
        ∀ p ∈ L,
          (evalTermPt (set01 g s (((idx : ℕ) : ℝ) + 1)) dv p.1 <
            evalTermPt (set01 g s (((idx : ℕ) : ℝ) + 1)) dv p.2 ↔
           evalTermPt (set01 g s (((idx : ℕ) : ℝ) + 3 / 2)) dv p.1 <
            evalTermPt (set01 g s (((idx : ℕ) : ℝ) + 3 / 2)) dv p.2) := by
  classical
  let D : ℕ := maxAtomDeg L
  let S : ℕ := L.length * D
  let polyOf : Term n k × Term n k → Polynomial (Polynomial ℝ) :=
    fun p => termToPoly g dv p.2 - termToPoly g dv p.1
  let bad : Finset ℝ :=
    L.toFinset.biUnion fun p => (polyOf p).trailingCoeff.roots.toFinset
  have hbad : bad.card ≤ S := by
    calc
      bad.card ≤ ∑ p ∈ L.toFinset, ((polyOf p).trailingCoeff.roots.toFinset).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ L.toFinset, D := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpL : p ∈ L := List.mem_toFinset.mp hp
            calc
              ((polyOf p).trailingCoeff.roots.toFinset).card
                  ≤ (polyOf p).trailingCoeff.roots.card := Multiset.toFinset_card_le _
              _ ≤ (polyOf p).trailingCoeff.natDegree := Polynomial.card_roots' _
              _ ≤ max (termDeg p.1) (termDeg p.2) :=
                    diff_trailingCoeff_natDegree_le g dv p.1 p.2
              _ ≤ D := le_maxAtomDeg hpL
      _ = L.toFinset.card * D := by simp
      _ ≤ L.length * D := Nat.mul_le_mul_right D (List.toFinset_card_le L)
  obtain ⟨idx, hidx⟩ := exists_good_interval bad S hbad
  let lam₁ : ℝ := ((idx : ℕ) : ℝ) + 1
  let lam₂ : ℝ := ((idx : ℕ) : ℝ) + 3 / 2
  have hper :
      ∀ p ∈ L, ∃ ε > (0 : ℝ), ∀ s, 0 < s → s < ε →
        (evalTermPt (set01 g s lam₁) dv p.1 < evalTermPt (set01 g s lam₁) dv p.2 ↔
         evalTermPt (set01 g s lam₂) dv p.1 < evalTermPt (set01 g s lam₂) dv p.2) := by
    intro p hpL
    let P := polyOf p
    have hdiff : ∀ (lam s : ℝ),
        (P.map (Polynomial.evalRingHom lam)).eval s =
          evalTermPt (set01 g s lam) dv p.2 - evalTermPt (set01 g s lam) dv p.1 := by
      intro lam s
      simp only [P, polyOf, Polynomial.map_sub, Polynomial.eval_sub, eval_map_termToPoly]
    by_cases hP : P = 0
    · refine ⟨1, one_pos, fun s _ _ => ?_⟩
      have h1 : evalTermPt (set01 g s lam₁) dv p.2 - evalTermPt (set01 g s lam₁) dv p.1 = 0 := by
        rw [← hdiff lam₁ s, hP, Polynomial.map_zero, Polynomial.eval_zero]
      have h2 : evalTermPt (set01 g s lam₂) dv p.2 - evalTermPt (set01 g s lam₂) dv p.1 = 0 := by
        rw [← hdiff lam₂ s, hP, Polynomial.map_zero, Polynomial.eval_zero]
      constructor <;> intro h <;> linarith
    · let h : Polynomial ℝ := P.trailingCoeff
      have hh_ne : h ≠ 0 := Polynomial.trailingCoeff_eq_zero.not.mpr hP
      have hno : ∀ r ∈ Set.Icc lam₁ lam₂, h.eval r ≠ 0 := by
        intro r hr hzero
        have hr_root : r ∈ h.roots := (Polynomial.mem_roots hh_ne).mpr hzero
        have hr_bad : r ∈ bad :=
          Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hpL,
            Multiset.mem_toFinset.mpr hr_root⟩
        exact hidx r hr_bad hr
      have hsign := poly_same_sign_of_no_root_Icc h (by dsimp [lam₁, lam₂]; linarith) hno
      let m₀ : ℕ := P.natTrailingDegree
      let q₁ : Polynomial ℝ := P.map (Polynomial.evalRingHom lam₁)
      let q₂ : Polynomial ℝ := P.map (Polynomial.evalRingHom lam₂)
      have hq_low : ∀ lam j, j < m₀ → (P.map (Polynomial.evalRingHom lam)).coeff j = 0 := by
        intro lam j hj
        rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero]
      have hq_coeff : ∀ lam, (P.map (Polynomial.evalRingHom lam)).coeff m₀ = h.eval lam := by
        intro lam
        rw [Polynomial.coeff_map]
        rfl
      have hc1_ne : q₁.coeff m₀ ≠ 0 := by
        rw [hq_coeff]
        rcases hsign with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hc2_ne : q₂.coeff m₀ ≠ 0 := by
        rw [hq_coeff]
        rcases hsign with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      obtain ⟨ε₁, hε₁, hs1⟩ := poly_sign_near_zero q₁ m₀ (hq_low lam₁) hc1_ne
      obtain ⟨ε₂, hε₂, hs2⟩ := poly_sign_near_zero q₂ m₀ (hq_low lam₂) hc2_ne
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs_pos hs_lt => ?_⟩
      have hq1_s := hs1 s hs_pos (lt_of_lt_of_le hs_lt (min_le_left _ _))
      have hq2_s := hs2 s hs_pos (lt_of_lt_of_le hs_lt (min_le_right _ _))
      rw [hq_coeff] at hq1_s hq2_s
      have he1 : q₁.eval s =
          evalTermPt (set01 g s lam₁) dv p.2 - evalTermPt (set01 g s lam₁) dv p.1 :=
        hdiff lam₁ s
      have he2 : q₂.eval s =
          evalTermPt (set01 g s lam₂) dv p.2 - evalTermPt (set01 g s lam₂) dv p.1 :=
        hdiff lam₂ s
      rcases hsign with ⟨hp1, hp2⟩ | ⟨hn1, hn2⟩
      · have hpos1 : 0 < q₁.eval s := hq1_s.1 hp1
        have hpos2 : 0 < q₂.eval s := hq2_s.1 hp2
        rw [he1] at hpos1; rw [he2] at hpos2
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · have hneg1 : q₁.eval s < 0 := hq1_s.2 hn1
        have hneg2 : q₂.eval s < 0 := hq2_s.2 hn2
        rw [he1] at hneg1; rw [he2] at hneg2
        exact ⟨fun hlt => by linarith, fun hlt => by linarith⟩
  obtain ⟨s, hs_pos, hs_le, hall⟩ := exists_small_pos_forall L _ hper b hb
  exact ⟨idx, s, hs_pos, hs_le, hall⟩

/-! ### Section 3: Master indistinguishability lemma and non-existence of local quotients -/

lemma evalQFForm_eq_of_atoms_iff {X : Type*} [TopologicalSpace X] {U : Opens X} {n k : ℕ}
    (x₁ x₂ : Fin n → C(U, ℝ)) (d : Fin k → C(U, ℝ)) (ψ : QFForm n k)
    (hatoms : ∀ p ∈ atomsOfQFForm ψ, ∀ u : U,
      evalTerm x₁ d p.1 u < evalTerm x₁ d p.2 u ↔
        evalTerm x₂ d p.1 u < evalTerm x₂ d p.2 u) :
    evalQFForm x₁ d ψ = evalQFForm x₂ d ψ := by
  induction ψ with
  | lt t₁ t₂ =>
      ext u
      exact hatoms (t₁, t₂) List.mem_cons_self u
  | top => rfl
  | bot => rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
      simp only [evalQFForm]
      rw [ih₁ fun p hp => hatoms p (List.mem_append_left _ hp),
        ih₂ fun p hp => hatoms p (List.mem_append_right _ hp)]
  | or φ₁ φ₂ ih₁ ih₂ =>
      simp only [evalQFForm]
      rw [ih₁ fun p hp => hatoms p (List.mem_append_left _ hp),
        ih₂ fun p hp => hatoms p (List.mem_append_right _ hp)]
  | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [evalQFForm]
      rw [ih₁ fun p hp => hatoms p (List.mem_append_left _ hp),
        ih₂ fun p hp => hatoms p (List.mem_append_right _ hp)]

lemma restrictCont_le_rfl {X : Type*} [TopologicalSpace X] {U : Opens X} (f : C(U, ℝ)) :
    restrictCont (le_rfl : U ≤ U) f = f := by
  ext u
  rfl

lemma exists_indistinguishable_pair {n k : ℕ} (ψ : QFForm n k)
    (U : Opens StoneSeq) (h0U : stoneZero ∈ U) (d : Fin k → C(U, ℝ))
    (extra : Fin n → C(U, ℝ)) :
    ∃ (N₀ : ℕ) (kStar : ℕ) (seq : ℕ → ℕ) (x c₁ c₂ : C(StoneSeq, ℝ)),
      (∀ m : ℕ, stonePt (N₀ + m) ∈ U) ∧
      StrictMono seq ∧
      (∀ p : StoneSeq, c₁ p = ((kStar : ℝ) + 1) * x p) ∧
      (∀ i : ℕ, 0 < x (stonePt (N₀ + seq i))) ∧
      (∀ i : ℕ,
        c₂ (stonePt (N₀ + seq i)) =
          (if Even i then (kStar : ℝ) + 1 else (kStar : ℝ) + 3 / 2) *
            x (stonePt (N₀ + seq i))) ∧
      evalQFForm
        (fun i => if i.val = 0 then restrictTop U x
          else if i.val = 1 then restrictTop U c₁ else extra i) d ψ =
      evalQFForm
        (fun i => if i.val = 0 then restrictTop U x
          else if i.val = 1 then restrictTop U c₂ else extra i) d ψ := by
  classical
  have hev : ∀ᶠ r in Filter.atTop, stonePt r ∈ (U : Set StoneSeq) :=
    tendsto_stonePt (U.isOpen.mem_nhds h0U)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hU_mem : ∀ m : ℕ, stonePt (N₀ + m) ∈ U := fun m => hN₀ (N₀ + m) (Nat.le_add_right N₀ m)
  let L := atomsOfQFForm ψ
  have hchoice :
      ∀ m : ℕ, ∃ (idx : Fin (L.length * maxAtomDeg L + 1)) (s : ℝ),
        0 < s ∧ s ≤ (stonePt (N₀ + m) : ℝ) ∧
          ∀ p ∈ L,
            (evalTermPt (set01 (fun i => extra i ⟨stonePt (N₀ + m), hU_mem m⟩) s
                (((idx : ℕ) : ℝ) + 1))
                (fun j => d j ⟨stonePt (N₀ + m), hU_mem m⟩) p.1 <
              evalTermPt (set01 (fun i => extra i ⟨stonePt (N₀ + m), hU_mem m⟩) s
                (((idx : ℕ) : ℝ) + 1))
                (fun j => d j ⟨stonePt (N₀ + m), hU_mem m⟩) p.2 ↔
             evalTermPt (set01 (fun i => extra i ⟨stonePt (N₀ + m), hU_mem m⟩) s
                (((idx : ℕ) : ℝ) + 3 / 2))
                (fun j => d j ⟨stonePt (N₀ + m), hU_mem m⟩) p.1 <
              evalTermPt (set01 (fun i => extra i ⟨stonePt (N₀ + m), hU_mem m⟩) s
                (((idx : ℕ) : ℝ) + 3 / 2))
                (fun j => d j ⟨stonePt (N₀ + m), hU_mem m⟩) p.2) :=
    fun m =>
      exists_point_choice L
        (fun i => extra i ⟨stonePt (N₀ + m), hU_mem m⟩)
        (fun j => d j ⟨stonePt (N₀ + m), hU_mem m⟩)
        (stonePt (N₀ + m) : ℝ) (stonePt_pos (N₀ + m))
  choose idx s hs_pos hs_le hatom using hchoice
  obtain ⟨kFin, hkInf⟩ := Finite.exists_infinite_fiber idx
  let kStar : ℕ := kFin.val
  let A : Set ℕ := {m : ℕ | idx m = kFin}
  have hA_inf : A.Infinite := Set.infinite_coe_iff.mp hkInf
  let xFun : StoneSeq → ℝ := fun p =>
    if h : ∃ m : ℕ, p = stonePt (N₀ + m) then
      if Classical.choose h ∈ A then s (Classical.choose h) else 0
    else 0
  let c₁Fun : StoneSeq → ℝ := fun p => ((kStar : ℝ) + 1) * xFun p
  let c₂Fun : StoneSeq → ℝ := fun p =>
    if h : ∃ m : ℕ, p = stonePt (N₀ + m) then
      if Classical.choose h ∈ A then
        (if Even (Nat.count (· ∈ A) (Classical.choose h)) then
          (kStar : ℝ) + 1 else (kStar : ℝ) + 3 / 2) * s (Classical.choose h)
      else 0
    else 0
  have hx_pt : ∀ m : ℕ, xFun (stonePt (N₀ + m)) = if m ∈ A then s m else 0 := by
    intro m
    have hex : ∃ m' : ℕ, stonePt (N₀ + m) = stonePt (N₀ + m') := ⟨m, rfl⟩
    have hch : Classical.choose hex = m := by
      have := stonePt_injective (Classical.choose_spec hex)
      omega
    dsimp [xFun]
    rw [dif_pos hex, hch]
  have hc₂_pt : ∀ m : ℕ,
      c₂Fun (stonePt (N₀ + m)) =
        if m ∈ A then
          (if Even (Nat.count (· ∈ A) m) then (kStar : ℝ) + 1 else (kStar : ℝ) + 3 / 2) * s m
        else 0 := by
    intro m
    have hex : ∃ m' : ℕ, stonePt (N₀ + m) = stonePt (N₀ + m') := ⟨m, rfl⟩
    have hch : Classical.choose hex = m := by
      have := stonePt_injective (Classical.choose_spec hex)
      omega
    dsimp [c₂Fun]
    rw [dif_pos hex, hch]
  have hx_zero : xFun stoneZero = 0 := by
    dsimp [xFun]
    rw [dif_neg]
    rintro ⟨m, hm⟩
    exact stonePt_ne_zero (N₀ + m) hm.symm
  have hc₂_zero : c₂Fun stoneZero = 0 := by
    dsimp [c₂Fun]
    rw [dif_neg]
    rintro ⟨m, hm⟩
    exact stonePt_ne_zero (N₀ + m) hm.symm
  have hx_bound : ∀ p : StoneSeq, |xFun p| ≤ 1 * (p : ℝ) := by
    intro p
    dsimp [xFun]
    split_ifs with h hA
    · have hp : (stonePt (N₀ + Classical.choose h) : ℝ) = (p : ℝ) :=
        congrArg Subtype.val (Classical.choose_spec h).symm
      rw [abs_of_pos (hs_pos _), one_mul, ← hp]
      exact hs_le _
    · rw [abs_zero, one_mul]; exact stoneSeq_nonneg p
    · rw [abs_zero, one_mul]; exact stoneSeq_nonneg p
  have hc₂_bound : ∀ p : StoneSeq, |c₂Fun p| ≤ ((kStar : ℝ) + 2) * (p : ℝ) := by
    intro p
    dsimp [c₂Fun]
    split_ifs with h hA hEv
    · have hp : (stonePt (N₀ + Classical.choose h) : ℝ) = (p : ℝ) :=
        congrArg Subtype.val (Classical.choose_spec h).symm
      rw [abs_mul, abs_of_pos (by positivity), abs_of_pos (hs_pos _), ← hp]
      have h1 : (kStar : ℝ) + 1 ≤ (kStar : ℝ) + 2 := by linarith
      exact mul_le_mul h1 (hs_le _) (hs_pos _).le (by positivity)
    · have hp : (stonePt (N₀ + Classical.choose h) : ℝ) = (p : ℝ) :=
        congrArg Subtype.val (Classical.choose_spec h).symm
      rw [abs_mul, abs_of_pos (by positivity), abs_of_pos (hs_pos _), ← hp]
      have h1 : (kStar : ℝ) + 3 / 2 ≤ (kStar : ℝ) + 2 := by linarith
      exact mul_le_mul h1 (hs_le _) (hs_pos _).le (by positivity)
    · rw [abs_zero]; exact mul_nonneg (by positivity) (stoneSeq_nonneg p)
    · rw [abs_zero]; exact mul_nonneg (by positivity) (stoneSeq_nonneg p)
  have hx_cont : Continuous xFun :=
    continuous_of_bound_stoneSeq hx_zero zero_le_one hx_bound
  have hc₁_cont : Continuous c₁Fun := continuous_const.mul hx_cont
  have hc₂_cont : Continuous c₂Fun :=
    continuous_of_bound_stoneSeq hc₂_zero (by positivity) hc₂_bound
  let x : C(StoneSeq, ℝ) := ⟨xFun, hx_cont⟩
  let c₁ : C(StoneSeq, ℝ) := ⟨c₁Fun, hc₁_cont⟩
  let c₂ : C(StoneSeq, ℝ) := ⟨c₂Fun, hc₂_cont⟩
  refine ⟨N₀, kStar, Nat.nth (· ∈ A), x, c₁, c₂, hU_mem, Nat.nth_strictMono hA_inf,
    fun p => rfl, ?_, ?_, ?_⟩
  · intro i
    have hm : Nat.nth (· ∈ A) i ∈ A := Nat.nth_mem_of_infinite hA_inf i
    change xFun (stonePt (N₀ + Nat.nth (· ∈ A) i)) > 0
    rw [hx_pt, if_pos hm]
    exact hs_pos _
  · intro i
    have hm : Nat.nth (· ∈ A) i ∈ A := Nat.nth_mem_of_infinite hA_inf i
    have hcnt : Nat.count (· ∈ A) (Nat.nth (· ∈ A) i) = i := Nat.count_nth_of_infinite hA_inf i
    change c₂Fun (stonePt (N₀ + Nat.nth (· ∈ A) i)) =
      _ * xFun (stonePt (N₀ + Nat.nth (· ∈ A) i))
    rw [hc₂_pt, hx_pt, if_pos hm, if_pos hm, hcnt]
  · refine evalQFForm_eq_of_atoms_iff _ _ d ψ fun p hp u => ?_
    rw [evalTerm_eq_evalTermPt, evalTerm_eq_evalTermPt,
      evalTerm_eq_evalTermPt, evalTerm_eq_evalTermPt]
    by_cases hex : ∃ m : ℕ, (u : StoneSeq) = stonePt (N₀ + m)
    · rcases hex with ⟨m, hm⟩
      have hu_eq : u = ⟨stonePt (N₀ + m), hU_mem m⟩ := Subtype.ext hm
      subst hu_eq
      by_cases hmA : m ∈ A
      · have hidx_m : ((idx m : ℕ) : ℝ) = (kStar : ℝ) := by
          have : idx m = kFin := hmA
          simp [this, kStar]
        have hx_val : x (stonePt (N₀ + m)) = s m := by
          change xFun (stonePt (N₀ + m)) = s m
          rw [hx_pt m, if_pos hmA]
        have hc₁_val : c₁ (stonePt (N₀ + m)) = ((kStar : ℝ) + 1) * s m := by
          change ((kStar : ℝ) + 1) * xFun (stonePt (N₀ + m)) = _
          rw [hx_pt m, if_pos hmA]
        have hc₂_val : c₂ (stonePt (N₀ + m)) =
            (if Even (Nat.count (· ∈ A) m) then (kStar : ℝ) + 1 else (kStar : ℝ) + 3 / 2) *
              s m := by
          change c₂Fun (stonePt (N₀ + m)) = _
          rw [hc₂_pt m, if_pos hmA]
        have hvec1 :
            (fun i : Fin n =>
              (if i.val = 0 then restrictTop U x
                else if i.val = 1 then restrictTop U c₁ else extra i)
                ⟨stonePt (N₀ + m), hU_mem m⟩) =
              set01 (fun i => extra i ⟨stonePt (N₀ + m), hU_mem m⟩) (s m) ((kStar : ℝ) + 1) := by
          funext i
          dsimp [set01, restrictTop]
          split_ifs with h0 h1
          · exact hx_val
          · exact hc₁_val
          · rfl
        by_cases hEv : Even (Nat.count (· ∈ A) m)
        · have hvec2 :
              (fun i : Fin n =>
                (if i.val = 0 then restrictTop U x
                  else if i.val = 1 then restrictTop U c₂ else extra i)
                  ⟨stonePt (N₀ + m), hU_mem m⟩) =
                set01 (fun i => extra i ⟨stonePt (N₀ + m), hU_mem m⟩) (s m) ((kStar : ℝ) + 1) := by
            funext i
            dsimp [set01, restrictTop]
            split_ifs with h0 h1
            · exact hx_val
            · change c₂ (stonePt (N₀ + m)) = _
              rw [hc₂_val, if_pos hEv]
            · rfl
          rw [hvec1, hvec2]
        · have hvec2 :
              (fun i : Fin n =>
                (if i.val = 0 then restrictTop U x
                  else if i.val = 1 then restrictTop U c₂ else extra i)
                  ⟨stonePt (N₀ + m), hU_mem m⟩) =
                set01 (fun i => extra i ⟨stonePt (N₀ + m), hU_mem m⟩) (s m)
                  ((kStar : ℝ) + 3 / 2) := by
            funext i
            dsimp [set01, restrictTop]
            split_ifs with h0 h1
            · exact hx_val
            · change c₂ (stonePt (N₀ + m)) = _
              rw [hc₂_val, if_neg hEv]
            · rfl
          rw [hvec1, hvec2]
          have h := hatom m p hp
          simpa only [hidx_m] using h
      · have hsame : c₁ (stonePt (N₀ + m)) = c₂ (stonePt (N₀ + m)) := by
          change ((kStar : ℝ) + 1) * xFun (stonePt (N₀ + m)) = c₂Fun (stonePt (N₀ + m))
          rw [hx_pt m, hc₂_pt m, if_neg hmA, if_neg hmA, mul_zero]
        have hvec :
            (fun i : Fin n =>
              (if i.val = 0 then restrictTop U x
                else if i.val = 1 then restrictTop U c₁ else extra i)
                ⟨stonePt (N₀ + m), hU_mem m⟩) =
            (fun i : Fin n =>
              (if i.val = 0 then restrictTop U x
                else if i.val = 1 then restrictTop U c₂ else extra i)
                ⟨stonePt (N₀ + m), hU_mem m⟩) := by
          funext i
          dsimp [restrictTop]
          split_ifs <;> simp [hsame]
        rw [hvec]
    · have hsame : c₁ (u : StoneSeq) = c₂ (u : StoneSeq) := by
        change ((kStar : ℝ) + 1) * xFun (u : StoneSeq) = c₂Fun (u : StoneSeq)
        dsimp [xFun, c₂Fun]
        rw [dif_neg hex, dif_neg hex, mul_zero]
      have hvec :
          (fun i : Fin n =>
            (if i.val = 0 then restrictTop U x
              else if i.val = 1 then restrictTop U c₁ else extra i) u) =
          (fun i : Fin n =>
            (if i.val = 0 then restrictTop U x
              else if i.val = 1 then restrictTop U c₂ else extra i) u) := by
        funext i
        dsimp [restrictTop]
        split_ifs <;> simp [hsame]
      rw [hvec]

/-- No continuous section `y : C(V, ℝ)` on any open neighborhood `V` of `0` can satisfy
`x * y = c₂` on a neighborhood of `0`, because `c₂ / x` alternates between `kStar + 1` and
`kStar + 3/2` along the infinite sequence `N₀ + A`. -/
lemma not_mem_interior_mul_eq_c₂ {N₀ kStar : ℕ} {seq : ℕ → ℕ} (hseq : StrictMono seq)
    {x c₂ : C(StoneSeq, ℝ)}
    (hx_pos : ∀ i : ℕ, 0 < x (stonePt (N₀ + seq i)))
    (hc₂_eq : ∀ i : ℕ,
      c₂ (stonePt (N₀ + seq i)) =
        (if Even i then (kStar : ℝ) + 1 else (kStar : ℝ) + 3 / 2) *
          x (stonePt (N₀ + seq i)))
    {V : Opens StoneSeq} (h0V : stoneZero ∈ V) (y : C(V, ℝ)) :
    (⟨stoneZero, h0V⟩ : V) ∉ interior {v : V | x v * y v = c₂ v} := by
  intro hmem
  have hnhds : {v : V | x v * y v = c₂ v} ∈ nhds (⟨stoneZero, h0V⟩ : V) :=
    mem_interior_iff_mem_nhds.mp hmem
  have hval_nhds : {p : StoneSeq | ∃ hp : p ∈ V, x p * y ⟨p, hp⟩ = c₂ p} ∈ nhds stoneZero := by
    rw [nhds_subtype_eq_comap] at hnhds
    rcases Filter.mem_comap.mp hnhds with ⟨t, ht_nhds, ht_sub⟩
    refine Filter.mem_of_superset (Filter.inter_mem ht_nhds (V.isOpen.mem_nhds h0V)) ?_
    rintro p ⟨hpt, hpV⟩
    exact ⟨hpV, ht_sub (a := ⟨p, hpV⟩) hpt⟩
  have hcont : Filter.Tendsto (fun v : V => y v) (nhds ⟨stoneZero, h0V⟩)
      (nhds (y ⟨stoneZero, h0V⟩)) := y.continuous.continuousAt
  have hball :
      {v : V | |y v - y ⟨stoneZero, h0V⟩| < (1 : ℝ) / 4} ∈ nhds (⟨stoneZero, h0V⟩ : V) := by
    have hopen : IsOpen {r : ℝ | |r - y ⟨stoneZero, h0V⟩| < (1 : ℝ) / 4} :=
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    exact hcont (hopen.mem_nhds (by norm_num))
  have hball_stone :
      {p : StoneSeq | ∃ hp : p ∈ V, |y ⟨p, hp⟩ - y ⟨stoneZero, h0V⟩| < (1 : ℝ) / 4} ∈
        nhds stoneZero := by
    rw [nhds_subtype_eq_comap] at hball
    rcases Filter.mem_comap.mp hball with ⟨t, ht_nhds, ht_sub⟩
    refine Filter.mem_of_superset (Filter.inter_mem ht_nhds (V.isOpen.mem_nhds h0V)) ?_
    rintro p ⟨hpt, hpV⟩
    exact ⟨hpV, ht_sub (a := ⟨p, hpV⟩) hpt⟩
  have hcomb := Filter.inter_mem hval_nhds hball_stone
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (tendsto_stonePt hcomb)
  have hm₀_ge : M ≤ N₀ + seq (2 * M) := by
    have hle : 2 * M ≤ seq (2 * M) := hseq.id_le (2 * M)
    omega
  have hm₁_ge : M ≤ N₀ + seq (2 * M + 1) := by
    have hle : 2 * M + 1 ≤ seq (2 * M + 1) := hseq.id_le (2 * M + 1)
    omega
  obtain ⟨⟨hV₀, heq₀⟩, ⟨_, hdist₀⟩⟩ := hM (N₀ + seq (2 * M)) hm₀_ge
  obtain ⟨⟨hV₁, heq₁⟩, ⟨_, hdist₁⟩⟩ := hM (N₀ + seq (2 * M + 1)) hm₁_ge
  have hy₀ : y ⟨stonePt (N₀ + seq (2 * M)), hV₀⟩ = (kStar : ℝ) + 1 := by
    have hc := hc₂_eq (2 * M)
    rw [if_pos (even_two_mul M)] at hc
    have hmul : x (stonePt (N₀ + seq (2 * M))) * y ⟨stonePt (N₀ + seq (2 * M)), hV₀⟩ =
        x (stonePt (N₀ + seq (2 * M))) * ((kStar : ℝ) + 1) := by linarith
    exact mul_left_cancel₀ (hx_pos (2 * M)).ne' hmul
  have hy₁ : y ⟨stonePt (N₀ + seq (2 * M + 1)), hV₁⟩ = (kStar : ℝ) + 3 / 2 := by
    have hc := hc₂_eq (2 * M + 1)
    rw [if_neg (by simp)] at hc
    have hmul :
        x (stonePt (N₀ + seq (2 * M + 1))) * y ⟨stonePt (N₀ + seq (2 * M + 1)), hV₁⟩ =
          x (stonePt (N₀ + seq (2 * M + 1))) * ((kStar : ℝ) + 3 / 2) := by linarith
    exact mul_left_cancel₀ (hx_pos (2 * M + 1)).ne' hmul
  rw [hy₀] at hdist₀
  rw [hy₁] at hdist₁
  have h0 := abs_lt.mp hdist₀
  have h1 := abs_lt.mp hdist₁
  linarith

/-! ### Section 4: Disproofs of Tarski–Seidenberg and co-Tarski–Seidenberg in `Sh(StoneSeq)` -/

/-- Parameter-free formula `¬(x * y < c) ∧ ¬(c < x * y)` (i.e. `x * y = c`) in `QFForm 3 0`. -/
def phiTS : QFForm 3 0 :=
  .and
    (.imp (.lt (.mul (.var 0) (.var 2)) (.var 1)) .bot)
    (.imp (.lt (.var 1) (.mul (.var 0) (.var 2))) .bot)

lemma evalQFForm_phiTS {X : Type*} [TopologicalSpace X] {V : Opens X}
    (x c y : C(V, ℝ)) :
    evalQFForm (snocCont (fun i : Fin 2 => if i.val = 0 then x else c) y) Fin.elim0 phiTS =
      interior {v : V | x v * y v = c v} := by
  have hs0 : (snocCont (fun i : Fin 2 => if i.val = 0 then x else c) y) 0 = x := by
    dsimp [snocCont]
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]
    rfl
  have hs1 : (snocCont (fun i : Fin 2 => if i.val = 0 then x else c) y) 1 = c := by
    dsimp [snocCont]
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]
    rfl
  have hs2 : (snocCont (fun i : Fin 2 => if i.val = 0 then x else c) y) 2 = y := by
    dsimp [snocCont]
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  simp only [phiTS, evalQFForm, evalTerm, hs0, hs1, hs2, Set.union_empty, ← interior_inter]
  congr 1
  ext v
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩

lemma not_tarskiSeidenberg_stoneSeq : ¬ TarskiSeidenbergInSh StoneSeq := by
  intro hTS
  obtain ⟨U, h0U, k, ψ, d, heq⟩ := hTS 2 0 phiTS Fin.elim0 stoneZero
  obtain ⟨N₀, kStar, A, x, c₁, c₂, _, hA_inf, hc₁_eq, hx_pos, hc₂_eq, hpsi_eq⟩ :=
    exists_indistinguishable_pair ψ U h0U d (fun _ => ContinuousMap.const U 0)
  let vec₁ : Fin 2 → C(U, ℝ) :=
    fun i => if i.val = 0 then restrictTop U x else restrictTop U c₁
  let vec₂ : Fin 2 → C(U, ℝ) :=
    fun i => if i.val = 0 then restrictTop U x else restrictTop U c₂
  have hvec1_eq :
      (fun i : Fin 2 => if i.val = 0 then restrictTop U x
        else if i.val = 1 then restrictTop U c₁ else ContinuousMap.const U 0) = vec₁ := by
    funext i; fin_cases i <;> rfl
  have hvec2_eq :
      (fun i : Fin 2 => if i.val = 0 then restrictTop U x
        else if i.val = 1 then restrictTop U c₂ else ContinuousMap.const U 0) = vec₂ := by
    funext i; fin_cases i <;> rfl
  rw [hvec1_eq, hvec2_eq] at hpsi_eq
  have hd_rfl : (fun j : Fin k => restrictCont (le_rfl : U ≤ U) (d j)) = d := by
    funext j; exact restrictCont_le_rfl (d j)
  have hproj_eq :
      evalProj vec₁ (fun j => restrictTop U (Fin.elim0 j)) phiTS =
        evalProj vec₂ (fun j => restrictTop U (Fin.elim0 j)) phiTS := by
    rw [heq U le_rfl vec₁, heq U le_rfl vec₂, hd_rfl, hpsi_eq]
  have hmem1 : (⟨stoneZero, h0U⟩ : U) ∈
      evalProj vec₁ (fun j => restrictTop U (Fin.elim0 j)) phiTS := by
    refine ⟨U, le_rfl, h0U, ContinuousMap.const U ((kStar : ℝ) + 1), ?_⟩
    have hr : (fun i : Fin 2 => restrictCont (le_rfl : U ≤ U) (vec₁ i)) =
        (fun i : Fin 2 => if i.val = 0 then restrictTop U x else restrictTop U c₁) := by
      funext i; exact restrictCont_le_rfl (vec₁ i)
    have h0f : (fun j : Fin 0 => restrictCont (le_rfl : U ≤ U)
        (restrictTop U (Fin.elim0 j))) = Fin.elim0 := funext fun j => Fin.elim0 j
    rw [hr, h0f, evalQFForm_phiTS]
    have huniv : {v : U | (restrictTop U x) v * (ContinuousMap.const U ((kStar : ℝ) + 1)) v =
        (restrictTop U c₁) v} = Set.univ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, restrictTop, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, ContinuousMap.const_apply]
      rw [hc₁_eq (v : StoneSeq), mul_comm]
    rw [huniv, interior_univ]
    trivial
  have hmem2 : (⟨stoneZero, h0U⟩ : U) ∈
      evalProj vec₂ (fun j => restrictTop U (Fin.elim0 j)) phiTS := hproj_eq ▸ hmem1
  rcases hmem2 with ⟨V, hVU, h0V, y, hy⟩
  have hr : (fun i : Fin 2 => restrictCont hVU (vec₂ i)) =
      (fun i : Fin 2 => if i.val = 0 then restrictTop V x else restrictTop V c₂) := by
    funext i
    fin_cases i <;> (ext v; rfl)
  have h0f : (fun j : Fin 0 => restrictCont hVU (restrictTop U (Fin.elim0 j))) = Fin.elim0 :=
    funext fun j => Fin.elim0 j
  rw [hr, h0f, evalQFForm_phiTS] at hy
  exact not_mem_interior_mul_eq_c₂ hA_inf hx_pos hc₂_eq h0V y hy

/-- Parameter-free formula `(x * y = c) → (z < z + z)` in `QFForm 4 0`. -/
def phiCoTS : QFForm 4 0 :=
  .imp
    (.and
      (.imp (.lt (.mul (.var 0) (.var 3)) (.var 1)) .bot)
      (.imp (.lt (.var 1) (.mul (.var 0) (.var 3))) .bot))
    (.lt (.var 2) (.add (.var 2) (.var 2)))

lemma evalQFForm_phiCoTS {X : Type*} [TopologicalSpace X] {V : Opens X}
    (x c z y : C(V, ℝ)) :
    evalQFForm
        (snocCont (fun i : Fin 3 => if i.val = 0 then x else if i.val = 1 then c else z) y)
        Fin.elim0 phiCoTS =
      interior ((interior {v : V | x v * y v = c v})ᶜ ∪ {v : V | 0 < z v}) := by
  let vec : Fin 3 → C(V, ℝ) :=
    fun i => if i.val = 0 then x else if i.val = 1 then c else z
  have hs0 : (snocCont vec y) 0 = x := by
    dsimp [snocCont]
    rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]
    rfl
  have hs1 : (snocCont vec y) 1 = c := by
    dsimp [snocCont]
    rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]
    rfl
  have hs2 : (snocCont vec y) 2 = z := by
    dsimp [snocCont]
    rw [show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]
    rfl
  have hs3 : (snocCont vec y) 3 = y := by
    dsimp [snocCont]
    rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  change evalQFForm (snocCont vec y) Fin.elim0 phiCoTS = _
  simp only [phiCoTS, evalQFForm, evalTerm, hs0, hs1, hs2, hs3, Set.union_empty, ← interior_inter]
  congr 1
  congr 1
  · congr 1
    congr 1
    ext v
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
  · ext v
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith

lemma not_coTarskiSeidenberg_stoneSeq : ¬ CoTarskiSeidenbergInSh StoneSeq := by
  intro hCoTS
  obtain ⟨U, h0U, k, ψ, d, heq⟩ := hCoTS 3 0 phiCoTS Fin.elim0 stoneZero
  let zGlobal : C(StoneSeq, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let zU : C(U, ℝ) := restrictTop U zGlobal
  obtain ⟨N₀, kStar, A, x, c₁, c₂, _, hA_inf, hc₁_eq, hx_pos, hc₂_eq, hpsi_eq⟩ :=
    exists_indistinguishable_pair ψ U h0U d (fun _ => zU)
  let vec₁ : Fin 3 → C(U, ℝ) :=
    fun i => if i.val = 0 then restrictTop U x else if i.val = 1 then restrictTop U c₁ else zU
  let vec₂ : Fin 3 → C(U, ℝ) :=
    fun i => if i.val = 0 then restrictTop U x else if i.val = 1 then restrictTop U c₂ else zU
  have hd_rfl : (fun j : Fin k => restrictCont (le_rfl : U ≤ U) (d j)) = d := by
    funext j; exact restrictCont_le_rfl (d j)
  have hcoproj_eq :
      evalCoProj vec₁ (fun j => restrictTop U (Fin.elim0 j)) phiCoTS =
        evalCoProj vec₂ (fun j => restrictTop U (Fin.elim0 j)) phiCoTS := by
    rw [heq U le_rfl vec₁, heq U le_rfl vec₂, hd_rfl, hpsi_eq]
  have hmem2 : (⟨stoneZero, h0U⟩ : U) ∈
      evalCoProj vec₂ (fun j => restrictTop U (Fin.elim0 j)) phiCoTS := by
    refine ⟨U, le_rfl, h0U, fun V hVU y => ?_⟩
    have hr : (fun i : Fin 3 => restrictCont (hVU.trans le_rfl) (vec₂ i)) =
        (fun i : Fin 3 => if i.val = 0 then restrictTop V x
          else if i.val = 1 then restrictTop V c₂ else restrictTop V zGlobal) := by
      funext i; fin_cases i <;> (ext v; rfl)
    have h0f : (fun j : Fin 0 => restrictCont (hVU.trans le_rfl)
        (restrictTop U (Fin.elim0 j))) = Fin.elim0 := funext fun j => Fin.elim0 j
    rw [hr, h0f, evalQFForm_phiCoTS]
    have huniv :
        (interior {v : V | (restrictTop V x) v * y v = (restrictTop V c₂) v})ᶜ ∪
          {v : V | 0 < (restrictTop V zGlobal) v} = Set.univ := by
      ext v
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases hv0 : (v : StoneSeq) = stoneZero
      · left
        have h0V : stoneZero ∈ V := hv0 ▸ v.2
        have hv_eq : v = ⟨stoneZero, h0V⟩ := Subtype.ext hv0
        rw [hv_eq]
        exact not_mem_interior_mul_eq_c₂ hA_inf hx_pos hc₂_eq h0V y
      · right
        have hpos : (0 : ℝ) < v.1.1 :=
          lt_of_le_of_ne (stoneSeq_nonneg v.1) (fun h => hv0 (Subtype.ext h.symm))
        exact hpos
    rw [huniv, interior_univ]
  have hmem1 : (⟨stoneZero, h0U⟩ : U) ∈
      evalCoProj vec₁ (fun j => restrictTop U (Fin.elim0 j)) phiCoTS := hcoproj_eq.symm ▸ hmem2
  rcases hmem1 with ⟨W, hWU, h0W, hall⟩
  have hW := hall W le_rfl (ContinuousMap.const W ((kStar : ℝ) + 1))
  have hr : (fun i : Fin 3 => restrictCont (le_rfl.trans hWU) (vec₁ i)) =
      (fun i : Fin 3 => if i.val = 0 then restrictTop W x
        else if i.val = 1 then restrictTop W c₁ else restrictTop W zGlobal) := by
    funext i; fin_cases i <;> (ext v; rfl)
  have h0f : (fun j : Fin 0 => restrictCont (le_rfl.trans hWU)
      (restrictTop U (Fin.elim0 j))) = Fin.elim0 := funext fun j => Fin.elim0 j
  rw [hr, h0f, evalQFForm_phiCoTS] at hW
  have hmul_univ :
      {v : W | (restrictTop W x) v * (ContinuousMap.const W ((kStar : ℝ) + 1)) v =
        (restrictTop W c₁) v} = Set.univ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, restrictTop, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.const_apply]
    rw [hc₁_eq (v : StoneSeq), mul_comm]
  rw [hmul_univ, interior_univ, Set.compl_univ, Set.empty_union] at hW
  have h0_in : (⟨stoneZero, h0W⟩ : W) ∈ interior {v : W | 0 < (restrictTop W zGlobal) v} := by
    rw [hW]; trivial
  have h0_mem : (⟨stoneZero, h0W⟩ : W) ∈ {v : W | 0 < (restrictTop W zGlobal) v} :=
    interior_subset h0_in
  exact lt_irrefl (0 : ℝ) h0_mem

end OMA.P_mo_473649

/-- Simultaneous disproof of constructive Tarski–Seidenberg and co-Tarski–Seidenberg (MO 473649). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473649.main) := by
  rintro (hTS | hCoTS)
  · exact OMA.P_mo_473649.not_tarskiSeidenberg_stoneSeq (hTS OMA.P_mo_473649.StoneSeq)
  · exact OMA.P_mo_473649.not_coTarskiSeidenberg_stoneSeq (hCoTS OMA.P_mo_473649.StoneSeq)
