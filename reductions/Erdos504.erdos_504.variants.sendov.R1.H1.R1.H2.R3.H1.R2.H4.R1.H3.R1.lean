import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1

/-
# Splitting off the small cases (n = 5, n = 6) of the remaining Sendov leaf

Both the n = 5 (K = 9, bound 20) and n = 6 (K = 11, bound 40) cases are
already proved on `main` in the sibling `H4.R2` branch:
- `H1`: proved directly by `proofs/Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3.H1.R2.H4.R2.H1.lean`
- `H2`: proved by combining `proofs/...R2.H4.R2.H2.R1.H1.lean` (unweighted K = 11 bound N ≤ 40)
  and `proofs/...R2.H4.R2.H2.R1.H2.lean` (binary cloning)
- `H3`: isolates the remaining open core `n ≥ 7`, preserving all hypotheses
  (`5 ≤ P.card`, primality, no 3-gap, `r v ≤ n - 2`, and at most one maximum weight).
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1_H3_R1

/-- The nine-class weighted inequality (n = 5, K = 9, bound 20). -/
def H1 : Prop :=
  ∀ {N : ℕ}, ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 2 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * 9) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + 9 = d x y ∨ d x y + 9 = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * 9 - d x y) % (2 * 9); let b := (d z x + 2 * 9 - d y z) % (2 * 9); let c := (d x y + 2 * 9 - d z x) % (2 * 9);
  (2 ≤ a ∧ a ≤ 9 ∧ 2 ≤ b ∧ b ≤ 9 ∧ 2 ≤ c ∧ c ≤ 9) ∨
  (9 ≤ a ∧ a + 2 ≤ 2 * 9 ∧ 9 ≤ b ∧ b + 2 ≤ 2 * 9 ∧ 9 ≤ c ∧ c + 2 ≤ 2 * 9)) →
  (∑ v ∈ P, 2 ^ ((((Finset.range 9).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + 9 - d v w % 9) % 9) ((d v w % 9 + 9 - i) % 9))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + 9 - j) % 9) ((j + 9 - i) % 9))).sup
  Finset.card)) ≤ 20

/-- The eleven-class weighted inequality (n = 6, K = 11, bound 40). -/
def H2 : Prop :=
  ∀ {N : ℕ}, ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 2 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * 11) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + 11 = d x y ∨ d x y + 11 = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * 11 - d x y) % (2 * 11); let b := (d z x + 2 * 11 - d y z) % (2 * 11); let c := (d x y + 2 * 11 - d z x) % (2 * 11);
  (2 ≤ a ∧ a ≤ 11 ∧ 2 ≤ b ∧ b ≤ 11 ∧ 2 ≤ c ∧ c ≤ 11) ∨
  (11 ≤ a ∧ a + 2 ≤ 2 * 11 ∧ 11 ≤ b ∧ b + 2 ≤ 2 * 11 ∧ 11 ≤ c ∧ c + 2 ≤ 2 * 11)) →
  (∑ v ∈ P, 2 ^ ((((Finset.range 11).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + 11 - d v w % 11) % 11) ((d v w % 11 + 11 - i) % 11))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + 11 - j) % 11) ((j + 11 - i) % 11))).sup
  Finset.card)) ≤ 40

/-- The remaining open core: n ≥ 7, five or more centres, prime, no 3-gap, at most one maximum weight. -/
def H3 : Prop :=
  ∀ {n N K : ℕ}, K = 2 * n - 1 → 7 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 5 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * K - d x y) % (2 * K); let b := (d z x + 2 * K - d y z) % (2 * K); let c := (d x y + 2 * K - d z x) % (2 * K);
  (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
  (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) →
  (∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
  ∃ z ∈ P, z ∉ T ∧ ∃ t ∈ T, ∃ t' ∈ T, d t z ≠ d t' z) →
  ¬ (∃ c < K, ∀ v ∈ P, ∀ w ∈ P, v ≠ w →
  d v w % K ≠ c ∧ d v w % K ≠ (c + 1) % K ∧ d v w % K ≠ (c + 2) % K) →
  let r (v : Fin N) := ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card)
  (∀ v ∈ P, r v ≤ n-2) →
  (P.filter (fun v => n-2 ≤ r v)).card ≤ 1 →
  (∑ v ∈ P, 2 ^ r v) ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

theorem main : H1 → H2 → H3 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1.H3 := by
  intro h5 h6 h7 n N K hk hn d P hcard bd opp tri prime gap r bound one
  by_cases hn5 : n = 5
  · have hK9 : K = 9 := by omega
    subst hn5 hK9
    exact h5 d P (by omega) bd opp tri
  · by_cases hn6 : n = 6
    · have hK11 : K = 11 := by omega
      subst hn6 hK11
      exact h6 d P (by omega) bd opp tri
    · exact h7 hk (by omega) d P hcard bd opp tri prime gap bound one

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1_H3_R1
