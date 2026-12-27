import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1
-- Credit: @pokemonlover1234
--
-- Mathematical overview:
-- Splits the genus-0 r = 2 triple-1 stratum H3.R1.H1.R1.H1 (10 <= d, 4 <= |a| <= |b| <= |c|,
-- r(a) >= 4, min(r(b), r(c)) = 2 with 2 not in the r = 2 partition, and 1 in all three
-- partitions) cleanly into two disjoint, finite-depth leaf strata matching the two
-- disjoint proof engines (keeping each child proof well under the 512 KiB / 300-decl cap):
-- - H1: At least one partition is supported on {1, 2} (w = 2 or v = 2 on the two non-r2
--   partitions; proved by the HasC2Leaves + hasC2_caseA_exact / hasC2_of_CPQ_wt engine).
-- - H2: All three partitions contain an element >= 3 (w >= 3 and v >= 3 on the two non-r2
--   partitions; proved by the Dual-Orientation 3-Interval Helly + digon conjugation
--   HasTwoFaceBC + w = v = 3 multi-tree edge/face gluing engine).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Genus-0 r = 2 triple-1 covers where at least one partition is supported on {1, 2}. -/
def H1 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    4 ≤ (a.filter (2 ≤ ·)).card →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    ((b.filter (2 ≤ ·)).card = 2 ∨ (c.filter (2 ≤ ·)).card = 2) →
    ((b.filter (2 ≤ ·)).card = 2 → 2 ∉ b) →
    ((c.filter (2 ≤ ·)).card = 2 → 2 ∉ c) →
    1 ∈ a → 1 ∈ b → 1 ∈ c →
    ((∀ x ∈ a, x ≤ 2) ∨ (∀ x ∈ b, x ≤ 2) ∨ (∀ x ∈ c, x ≤ 2)) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Genus-0 r = 2 triple-1 covers where all three partitions contain a part >= 3. -/
def H2 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    4 ≤ (a.filter (2 ≤ ·)).card →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    ((b.filter (2 ≤ ·)).card = 2 ∨ (c.filter (2 ≤ ·)).card = 2) →
    ((b.filter (2 ≤ ·)).card = 2 → 2 ∉ b) →
    ((c.filter (2 ≤ ·)).card = 2 → 2 ∉ c) →
    1 ∈ a → 1 ∈ b → 1 ∈ c →
    (∃ x ∈ a, 3 ≤ x) → (∃ x ∈ b, 3 ≤ x) → (∃ x ∈ c, 3 ≤ x) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hra4 hrb2 hrc2 hmin2 h2nb h2nc
    h1a h1b h1c hal hbl hcl hlcm
  by_cases hle2 : (∀ x ∈ a, x ≤ 2) ∨ (∀ x ∈ b, x ≤ 2) ∨ (∀ x ∈ c, x ≤ 2)
  · exact h1 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hra4 hrb2 hrc2 hmin2 h2nb h2nc
      h1a h1b h1c hle2 hal hbl hcl hlcm
  · push Not at hle2
    rcases hle2 with ⟨⟨xa, hxa, hxa3⟩, ⟨xb, hxb, hxb3⟩, ⟨xc, hxc, hxc3⟩⟩
    exact h2 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hra4 hrb2 hrc2 hmin2 h2nb h2nc
      h1a h1b h1c ⟨xa, hxa, hxa3⟩ ⟨xb, hxb, hxb3⟩ ⟨xc, hxc, hxc3⟩ hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
