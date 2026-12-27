import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private def goodExponent (t : ℕ) : Prop := t % 3 = 1 ∨ t % 9 = 2

private def hasResidue (t : ℕ) (d e : ℤ) (r j : ℕ) : Prop :=
  ∃ x : Fin r,
    (4 : ZMod r) + (x.val : ZMod r) ^ 2 ≠ 0 ∧
    (4 + (x.val : ZMod r) ^ 2) * (d : ZMod r) =
      2 * 2 ^ (t % j) + (x.val : ZMod r) + 2 * (e : ZMod r)

private instance (t : ℕ) (d e : ℤ) (r j : ℕ) : Decidable (hasResidue t d e r j) :=
  inferInstanceAs (Decidable (∃ x : Fin r,
    (4 : ZMod r) + (x.val : ZMod r) ^ 2 ≠ 0 ∧
    (4 + (x.val : ZMod r) ^ 2) * (d : ZMod r) =
      2 * 2 ^ (t % j) + (x.val : ZMod r) + 2 * (e : ZMod r)))

private def excludedQuotients : List (ℤ × ℤ) := [(3, -1), (3, 1), (5, -1), (7, -1), (9, 1), (11, -1), (11, 1), (13, -1), (13, 1), (17, -1), (17, 1), (19, -1), (19, 1), (21, -1), (21, 1), (23, -1), (23, 1), (25, -1), (27, -1), (27, 1), (29, -1), (29, 1), (31, -1), (31, 1)]

private instance (t : ℕ) : Decidable (goodExponent t) :=
  inferInstanceAs (Decidable (t % 3 = 1 ∨ t % 9 = 2))

private def validTests (L : ℕ) (tests : List (ℕ × ℕ)) : Prop :=
  ∀ test ∈ tests, test.1.Prime ∧ test.1 ≤ 433 ∧ test.2 ∣ L ∧
    (2 : ZMod test.1) ^ test.2 = 1

private def cert (L : ℕ) (d e : ℤ) (tests : List (ℕ × ℕ)) : Prop :=
  ∀ t : Fin L, goodExponent t.val →
    tests.any (fun u => decide (¬ hasResidue t.val d e u.1 u.2)) = true

private theorem excluded {L : ℕ} {d e : ℤ} {tests : List (ℕ × ℕ)}
    (h3 : 3 ∣ L) (h9 : 9 ∣ L) (hL : 0 < L)
    (hTests : validTests L tests) (hcert : cert L d e tests)
    (t : ℕ) (ht : goodExponent t)
    (hResidues : ∀ r j : ℕ, r.Prime → r ≤ 433 → (2 : ZMod r) ^ j = 1 → hasResidue t d e r j) :
    False := by
  let z : Fin L := ⟨t % L, Nat.mod_lt t hL⟩
  have hz : goodExponent z.val := by
    unfold goodExponent at *
    dsimp [z]
    rwa [Nat.mod_mod_of_dvd _ h3, Nat.mod_mod_of_dvd _ h9]
  obtain ⟨u, hu, hb⟩ := List.any_eq_true.mp (hcert z hz)
  obtain ⟨hp, hle, hdvd, hperiod⟩ := hTests u hu
  have hr := hResidues u.1 u.2 hp hle hperiod
  have hno := of_decide_eq_true hb
  apply hno
  unfold hasResidue at *
  dsimp [z]
  rwa [Nat.mod_mod_of_dvd _ hdvd]

private def tests0 : List (ℕ × ℕ) := [(19, 18), (13, 12), (5, 4)]

private theorem valid0 : validTests 36 tests0 := by
  intro x hx
  simp only [tests0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem certificate0 : cert 36 3 (-1) tests0 := by
  unfold cert
  decide +kernel

private def tests1 : List (ℕ × ℕ) := [(7, 3)]

private theorem valid1 : validTests 9 tests1 := by
  intro x hx
  simp only [tests1, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  decide +kernel

private theorem certificate1 : cert 9 3 (1) tests1 := by
  unfold cert
  decide +kernel

private def tests2 : List (ℕ × ℕ) := [(7, 3), (73, 9)]

private theorem valid2 : validTests 9 tests2 := by
  intro x hx
  simp only [tests2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> decide +kernel

private theorem certificate2 : cert 9 5 (-1) tests2 := by
  unfold cert
  decide +kernel

private def tests3 : List (ℕ × ℕ) := [(73, 9), (19, 18), (5, 4)]

private theorem valid3 : validTests 36 tests3 := by
  intro x hx
  simp only [tests3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem certificate3 : cert 36 7 (-1) tests3 := by
  unfold cert
  decide +kernel

private def tests4 : List (ℕ × ℕ) := [(7, 3)]

private theorem valid4 : validTests 9 tests4 := by
  intro x hx
  simp only [tests4, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  decide +kernel

private theorem certificate4 : cert 9 9 (1) tests4 := by
  unfold cert
  decide +kernel

private def tests5 : List (ℕ × ℕ) := [(17, 8)]

private theorem valid5 : validTests 72 tests5 := by
  intro x hx
  simp only [tests5, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  decide +kernel

private theorem certificate5 : cert 72 11 (-1) tests5 := by
  unfold cert
  decide +kernel

private def tests6 : List (ℕ × ℕ) := [(7, 3), (19, 18), (433, 72), (3, 2)]

private theorem valid6 : validTests 72 tests6 := by
  intro x hx
  simp only [tests6, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem certificate6 : cert 72 11 (1) tests6 := by
  unfold cert
  decide +kernel

private def tests7 : List (ℕ × ℕ) := [(7, 3)]

private theorem valid7 : validTests 9 tests7 := by
  intro x hx
  simp only [tests7, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  decide +kernel

private theorem certificate7 : cert 9 13 (-1) tests7 := by
  unfold cert
  decide +kernel

private def tests8 : List (ℕ × ℕ) := [(7, 3), (73, 9)]

private theorem valid8 : validTests 9 tests8 := by
  intro x hx
  simp only [tests8, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> decide +kernel

private theorem certificate8 : cert 9 13 (1) tests8 := by
  unfold cert
  decide +kernel

private def tests9 : List (ℕ × ℕ) := [(73, 9), (7, 3)]

private theorem valid9 : validTests 9 tests9 := by
  intro x hx
  simp only [tests9, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> decide +kernel

private theorem certificate9 : cert 9 17 (-1) tests9 := by
  unfold cert
  decide +kernel

private def tests10 : List (ℕ × ℕ) := [(7, 3)]

private theorem valid10 : validTests 9 tests10 := by
  intro x hx
  simp only [tests10, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  decide +kernel

private theorem certificate10 : cert 9 17 (1) tests10 := by
  unfold cert
  decide +kernel

private def tests11 : List (ℕ × ℕ) := [(7, 3), (73, 9)]

private theorem valid11 : validTests 9 tests11 := by
  intro x hx
  simp only [tests11, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> decide +kernel

private theorem certificate11 : cert 9 19 (-1) tests11 := by
  unfold cert
  decide +kernel

private def tests12 : List (ℕ × ℕ) := [(73, 9), (151, 15), (31, 5)]

private theorem valid12 : validTests 45 tests12 := by
  intro x hx
  simp only [tests12, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem certificate12 : cert 45 19 (1) tests12 := by
  unfold cert
  decide +kernel

private def tests13 : List (ℕ × ℕ) := [(31, 5)]

private theorem valid13 : validTests 45 tests13 := by
  intro x hx
  simp only [tests13, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  decide +kernel

private theorem certificate13 : cert 45 21 (-1) tests13 := by
  unfold cert
  decide +kernel

private def tests14 : List (ℕ × ℕ) := [(97, 48)]

private theorem valid14 : validTests 144 tests14 := by
  intro x hx
  simp only [tests14, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  decide +kernel

private theorem certificate14 : cert 144 21 (1) tests14 := by
  unfold cert
  decide +kernel

private def tests15 : List (ℕ × ℕ) := [(73, 9), (19, 18), (151, 15)]

private theorem valid15 : validTests 90 tests15 := by
  intro x hx
  simp only [tests15, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem certificate15 : cert 90 23 (-1) tests15 := by
  unfold cert
  decide +kernel

private def tests16 : List (ℕ × ℕ) := [(7, 3)]

private theorem valid16 : validTests 9 tests16 := by
  intro x hx
  simp only [tests16, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  decide +kernel

private theorem certificate16 : cert 9 23 (1) tests16 := by
  unfold cert
  decide +kernel

private def tests17 : List (ℕ × ℕ) := [(73, 9), (3, 2), (19, 18), (5, 4), (17, 8)]

private theorem valid17 : validTests 72 tests17 := by
  intro x hx
  simp only [tests17, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem certificate17 : cert 72 25 (-1) tests17 := by
  unfold cert
  decide +kernel

private def tests18 : List (ℕ × ℕ) := [(7, 3)]

private theorem valid18 : validTests 9 tests18 := by
  intro x hx
  simp only [tests18, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  decide +kernel

private theorem certificate18 : cert 9 27 (-1) tests18 := by
  unfold cert
  decide +kernel

private def tests19 : List (ℕ × ℕ) := [(7, 3), (109, 36), (5, 4)]

private theorem valid19 : validTests 36 tests19 := by
  intro x hx
  simp only [tests19, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem certificate19 : cert 36 27 (1) tests19 := by
  unfold cert
  decide +kernel

private def tests20 : List (ℕ × ℕ) := [(73, 9), (109, 36), (241, 24)]

private theorem valid20 : validTests 72 tests20 := by
  intro x hx
  simp only [tests20, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem certificate20 : cert 72 29 (-1) tests20 := by
  unfold cert
  decide +kernel

private def tests21 : List (ℕ × ℕ) := [(73, 9), (109, 36), (13, 12)]

private theorem valid21 : validTests 36 tests21 := by
  intro x hx
  simp only [tests21, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> decide +kernel

private theorem certificate21 : cert 36 29 (1) tests21 := by
  unfold cert
  decide +kernel

private def tests22 : List (ℕ × ℕ) := [(17, 8)]

private theorem valid22 : validTests 72 tests22 := by
  intro x hx
  simp only [tests22, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  decide +kernel

private theorem certificate22 : cert 72 31 (-1) tests22 := by
  unfold cert
  decide +kernel

private def tests23 : List (ℕ × ℕ) := [(7, 3)]

private theorem valid23 : validTests 9 tests23 := by
  intro x hx
  simp only [tests23, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst x
  decide +kernel

private theorem certificate23 : cert 9 31 (1) tests23 := by
  unfold cert
  decide +kernel

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro t d e ht hr hx
  change (d, e) ∈ excludedQuotients at hx
  simp only [excludedQuotients, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid0 certificate0 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid1 certificate1 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid2 certificate2 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid3 certificate3 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid4 certificate4 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid5 certificate5 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid6 certificate6 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h7
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid7 certificate7 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h8
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid8 certificate8 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h9
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid9 certificate9 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid10 certificate10 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h11
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid11 certificate11 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid12 certificate12 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h13
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid13 certificate13 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h14
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid14 certificate14 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h15
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid15 certificate15 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h16
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid16 certificate16 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h17
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid17 certificate17 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h18
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid18 certificate18 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h19
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid19 certificate19 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h20
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid20 certificate20 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h21
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid21 certificate21 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h22
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid22 certificate22 t ht hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    exact excluded (by decide +kernel) (by decide +kernel) (by decide +kernel)
      valid23 certificate23 t ht hr
