import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/806c69e844c4d5f0c2e182a9371090c08b7cf150/proofs/mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H1.lean

/-!
A discharging proof for the `m = 10`, `b = 1062` envelope step of `mo-514705`.
Let `M` be a member of size `10` that contains more than half of the members of `F`.
Members outside `M` with a small trace on `M` send their deficit to their unions with members
inside `M`, weighted by `u = [0, 0, 0, 0, 0, 20, 20, 0, 12, 7, 0]` with `(a, c) = (11, 51)`.
The local bounds control the load at each union, so the traces outside `M` have average size
at least `51 / 11`. Together with the size lower bound on `F` inside `M`, some element of `M`
belongs to at least half of `F`.
-/

namespace OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

open Finset

/-- The number of members of size `b` inside `Z`. -/
def N {n : ℕ} (F : Finset (Finset (Fin n))) (b : ℕ) (Z : Finset (Fin n)) : ℕ :=
  (F.filter (fun A => A ⊆ Z ∧ A.card = b)).card

/-- The weight of a member of size `b`, read from the table `k`. -/
def u (k : List ℕ) (b : ℕ) : ℕ := k.getD b 0

/-- Total deficit of the sets `A` with `A ∪ B = Y`, for `B` of size `b` and `Y` of size `s`. -/
def G (c a b s : ℕ) : ℕ := ∑ j ∈ range (b + 1), b.choose j * (c - a * (s - b + j))

lemma N_le_choose {n : ℕ} (F : Finset (Finset (Fin n))) (b : ℕ) (Z : Finset (Fin n)) :
    N F b Z ≤ Z.card.choose b := by
  rw [N, ← card_powersetCard]
  exact card_le_card fun A hA => mem_powersetCard.mpr (mem_filter.mp hA).2

lemma sum_sizes {n : ℕ} (F : Finset (Finset (Fin n))) (Z : Finset (Fin n)) (m : ℕ)
    (hZ : Z.card ≤ m) (g : ℕ → ℕ) :
    ∑ A ∈ F.filter (· ⊆ Z), g A.card = ∑ b ∈ range (m + 1), N F b Z * g b := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (m + 1))]
  · refine sum_congr rfl fun b _ => ?_
    rw [N, ← smul_eq_mul, ← sum_const, filter_filter]
    exact sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2.2]
  · intro A hA
    have := card_le_card (mem_filter.mp hA).2
    exact mem_range.mpr (by omega)

/-- Averaging a local bound over the sets with one point removed. -/
lemma avg {n : ℕ} (F : Finset (Finset (Fin n))) (b r c : ℕ)
    (h : ∀ Z : Finset (Fin n), Z.card = r → N F b Z ≤ c) (Z : Finset (Fin n))
    (hZ : Z.card = r + 1) : (r + 1 - b) * N F b Z ≤ (r + 1) * c := by
  have e : ∑ x ∈ Z, N F b (Z.erase x) = (r + 1 - b) * N F b Z := by
    have h1 : ∀ x ∈ Z, N F b (Z.erase x) =
        ∑ A ∈ F.filter (fun A => A ⊆ Z ∧ A.card = b), if x ∉ A then 1 else 0 := by
      intro x _
      rw [← card_filter, filter_filter, N]
      congr 1
      ext A
      simp only [mem_filter, subset_erase]
      tauto
    rw [sum_congr rfl h1, sum_comm, N, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨-, hAZ, hAb⟩ := mem_filter.mp hA
    rw [← card_filter, filter_notMem_eq_sdiff, card_sdiff_of_subset hAZ, hZ, hAb]
  rw [← e, ← hZ, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => h _ (by rw [card_erase_of_mem hx, hZ]; rfl)

lemma fibre {n : ℕ} (R : Finset (Finset (Fin n))) (M B Y : Finset (Fin n)) (hBM : B ⊆ M)
    (c a : ℕ) : ∑ A ∈ R.filter (fun A => A ∪ B = Y), (c - a * (A ∩ M).card) ≤
      G c a B.card (Y ∩ M).card := by
  have e1 : ∀ A ∈ R.filter (fun A => A ∪ B = Y),
      c - a * (A ∩ M).card = c - a * ((Y ∩ M).card - B.card + (A ∩ B).card) := by
    intro A hA
    have hY := (mem_filter.mp hA).2
    have h1 : (Y ∩ M) \ B = (A ∩ M) \ B := by
      ext x
      simp only [← hY, mem_sdiff, mem_inter, mem_union]
      tauto
    have hBY : B ⊆ Y ∩ M := subset_inter (hY ▸ subset_union_right) hBM
    have h2 := card_sdiff_of_subset hBY
    have h3 := card_sdiff_add_card_inter (A ∩ M) B
    have h4 : A ∩ M ∩ B = A ∩ B := by
      ext x
      simp only [mem_inter]
      constructor
      · tauto
      · exact fun h => ⟨⟨h.1, hBM h.2⟩, h.2⟩
    rw [h4, ← h1, h2] at h3
    rw [h3]
  have e2 : G c a B.card (Y ∩ M).card =
      ∑ Z ∈ B.powerset, (c - a * ((Y ∩ M).card - B.card + Z.card)) := by
    rw [sum_powerset_apply_card (fun j => c - a * ((Y ∩ M).card - B.card + j))]
    simp [G]
  rw [sum_congr rfl e1, e2]
  have inj : Set.InjOn (fun A => A ∩ B) (R.filter (fun A => A ∪ B = Y) : Set (Finset (Fin n))) := by
    intro A hA A' hA' h
    have hY := (mem_filter.mp (mem_coe.mp hA)).2
    have hY' := (mem_filter.mp (mem_coe.mp hA')).2
    ext x
    have h1 := Finset.ext_iff.mp h x
    have h2 := Finset.ext_iff.mp (hY.trans hY'.symm) x
    simp only [mem_inter, mem_union] at h1 h2
    tauto
  rw [← sum_image (f := fun Z : Finset (Fin n) => c - a * ((Y ∩ M).card - B.card + Z.card)) inj]
  refine sum_le_sum_of_subset fun Z hZ => ?_
  obtain ⟨A, -, rfl⟩ := mem_image.mp hZ
  exact mem_powerset.mpr inter_subset_right

/-- Discharging: small traces on `M` send their deficit to unions with the members inside `M`. -/
lemma transport {n : ℕ} (F : Finset (Finset (Fin n))) (M : Finset (Fin n)) (a c m : ℕ) (k : List ℕ)
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hM : M.card = m)
    (hU : 0 < ∑ b ∈ range (m + 1), N F b M * u k b)
    (hload : ∀ Z ⊆ M, ∑ b ∈ range (m + 1), N F b Z * (u k b * G c a b Z.card) ≤
      (∑ b ∈ range (m + 1), N F b M * u k b) * (a * Z.card - c)) :
    c * (F.filter (¬ · ⊆ M)).card ≤ a * ∑ A ∈ F.filter (¬ · ⊆ M), (A ∩ M).card := by
  set R := F.filter (¬ · ⊆ M) with hR
  set D := F.filter (· ⊆ M) with hD
  rw [← sum_sizes F M m hM.le (u k)] at hU hload
  have key : (∑ B ∈ D, u k B.card) * ∑ A ∈ R, (c - a * (A ∩ M).card) ≤
      (∑ B ∈ D, u k B.card) * ∑ A ∈ R, (a * (A ∩ M).card - c) := by
    have maps : ∀ B ∈ D, ∀ A ∈ R, A ∪ B ∈ R := by
      intro B hB A hA
      obtain ⟨hAF, hAM⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨huc A hAF B (mem_filter.mp hB).1,
        fun h => hAM (subset_union_left.trans h)⟩
    calc (∑ B ∈ D, u k B.card) * ∑ A ∈ R, (c - a * (A ∩ M).card)
        = ∑ B ∈ D, ∑ Y ∈ R, u k B.card *
            ∑ A ∈ R.filter (fun A => A ∪ B = Y), (c - a * (A ∩ M).card) := by
          rw [sum_mul]
          refine sum_congr rfl fun B hB => ?_
          rw [← mul_sum, sum_fiberwise_of_maps_to (maps B hB)]
      _ = ∑ Y ∈ R, ∑ B ∈ D, u k B.card *
            ∑ A ∈ R.filter (fun A => A ∪ B = Y), (c - a * (A ∩ M).card) := sum_comm
      _ ≤ ∑ Y ∈ R, (∑ B ∈ D, u k B.card) * (a * (Y ∩ M).card - c) := by
          refine sum_le_sum fun Y _ => ?_
          refine le_trans ?_ (hload (Y ∩ M) inter_subset_right)
          rw [← sum_sizes F (Y ∩ M) m (hM ▸ card_le_card inter_subset_right)
            (fun b => u k b * G c a b (Y ∩ M).card)]
          have hsub : F.filter (· ⊆ Y ∩ M) ⊆ D := fun B hB =>
            mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_filter.mp hB).2.trans inter_subset_right⟩
          rw [← sum_subset hsub]
          · exact sum_le_sum fun B hB => Nat.mul_le_mul_left _
              (fibre R M B Y ((mem_filter.mp hB).2.trans inter_subset_right) c a)
          · intro B hB hB'
            obtain ⟨hBF, hBM⟩ := mem_filter.mp hB
            have : R.filter (fun A => A ∪ B = Y) = ∅ := by
              refine filter_eq_empty_iff.mpr fun A _ h => hB' ?_
              exact mem_filter.mpr ⟨hBF, subset_inter (h ▸ subset_union_right) hBM⟩
            rw [this, sum_empty, mul_zero]
      _ = _ := by rw [mul_sum]
  have h1 := Nat.le_of_mul_le_mul_left key hU
  have h2 : ∑ A ∈ R, (c - a * (A ∩ M).card) + ∑ A ∈ R, a * (A ∩ M).card =
      ∑ A ∈ R, (a * (A ∩ M).card - c) + ∑ _A ∈ R, c := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun A _ => by omega
  rw [← mul_sum, sum_const, smul_eq_mul, mul_comm R.card c] at h2
  omega

/-- If no point is abundant, the traces on `M` are small on average. -/
lemma traces {n : ℕ} (F : Finset (Finset (Fin n))) (M : Finset (Fin n)) (m : ℕ) (hM : M.card = m)
    (hno : ∀ k, 2 * (F.filter (k ∈ ·)).card < F.card) :
    2 * (∑ A ∈ F.filter (¬ · ⊆ M), (A ∩ M).card + ∑ b ∈ range (m + 1), N F b M * b) + m ≤
      m * F.card := by
  have e1 : ∑ b ∈ range (m + 1), N F b M * b = ∑ A ∈ F.filter (· ⊆ M), (A ∩ M).card := by
    rw [← sum_sizes F M m hM.le (fun b => b)]
    exact sum_congr rfl fun A hA => by rw [inter_eq_left.mpr (mem_filter.mp hA).2]
  have e2 : ∑ A ∈ F, (A ∩ M).card = ∑ x ∈ M, (F.filter (x ∈ ·)).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [← card_filter, inter_comm, filter_mem_eq_inter]
  have e3 := sum_filter_add_sum_filter_not F (· ⊆ M) (fun A => (A ∩ M).card)
  have e4 : ∑ x ∈ M, (2 * (F.filter (x ∈ ·)).card + 1) ≤ ∑ _x ∈ M, F.card :=
    sum_le_sum fun x _ => hno x
  rw [sum_add_distrib, ← mul_sum, ← e2, sum_const, sum_const, hM] at e4
  simp only [smul_eq_mul, mul_one] at e4
  rw [e1]
  omega

lemma env10 :
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (M : Finset (Fin n)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → M ∈ F → M.card = 10 →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ U : Finset (Fin n), U.card = 7 → (F.filter (fun A => A ⊆ U ∧ A.card = 3)).card ≤ 3) →
    (∀ U : Finset (Fin n), U.card = 5 → (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 4) →
    (∀ U : Finset (Fin n), U.card = 6 → (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 6) →
    (∀ U : Finset (Fin n), U.card = 7 → (F.filter (fun A => A ⊆ U ∧ A.card = 5)).card ≤ 16) →
    F.card < 2 * (F.filter (· ⊆ M)).card → 1062 ≤ F.card →
    ∃ k, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  intro n F M huc hMF hM hmin c3 c45 c46 c57 hhalf hbig
  by_contra! hno
  have t3 : ∀ Z : Finset (Fin n), Z.card = 7 → N F 3 Z ≤ 3 := c3
  have t46 : ∀ Z : Finset (Fin n), Z.card = 6 → N F 4 Z ≤ 6 := c46
  have t57 : ∀ Z : Finset (Fin n), Z.card = 7 → N F 5 Z ≤ 16 := c57
  have t47 : ∀ Z : Finset (Fin n), Z.card = 7 → N F 4 Z ≤ 14 := by
    intro Z hZ
    have := avg F 4 6 6 t46 Z hZ
    omega
  have t38 : ∀ Z : Finset (Fin n), Z.card = 8 → N F 3 Z ≤ 4 := by
    intro Z hZ
    have := avg F 3 7 3 t3 Z hZ
    omega
  have t48 : ∀ Z : Finset (Fin n), Z.card = 8 → N F 4 Z ≤ 28 := by
    intro Z hZ
    have := avg F 4 7 14 t47 Z hZ
    omega
  have t58 : ∀ Z : Finset (Fin n), Z.card = 8 → N F 5 Z ≤ 42 := by
    intro Z hZ
    have := avg F 5 7 16 t57 Z hZ
    omega
  have t39 : ∀ Z : Finset (Fin n), Z.card = 9 → N F 3 Z ≤ 6 := by
    intro Z hZ
    have := avg F 3 8 4 t38 Z hZ
    omega
  have t49 : ∀ Z : Finset (Fin n), Z.card = 9 → N F 4 Z ≤ 50 := by
    intro Z hZ
    have := avg F 4 8 28 t48 Z hZ
    omega
  have t59 : ∀ Z : Finset (Fin n), Z.card = 9 → N F 5 Z ≤ 94 := by
    intro Z hZ
    have := avg F 5 8 42 t58 Z hZ
    omega
  have t310 : ∀ Z : Finset (Fin n), Z.card = 10 → N F 3 Z ≤ 8 := by
    intro Z hZ
    have := avg F 3 9 6 t39 Z hZ
    omega
  have t410 : ∀ Z : Finset (Fin n), Z.card = 10 → N F 4 Z ≤ 83 := by
    intro Z hZ
    have := avg F 4 9 50 t49 Z hZ
    omega
  have t510 : ∀ Z : Finset (Fin n), Z.card = 10 → N F 5 Z ≤ 188 := by
    intro Z hZ
    have := avg F 5 9 94 t59 Z hZ
    omega
  have small (b : ℕ) (h1 : 1 ≤ b) (h2 : b ≤ 2) : N F b M = 0 := by
    rw [N, card_eq_zero, filter_eq_empty_iff]
    rintro A hA ⟨-, hAb⟩
    have := hmin A hA (card_pos.mp (by omega))
    omega
  have n1 := small 1 (by decide) (by decide)
  have n2 := small 2 (by decide) (by decide)
  have top : 1 ≤ N F 10 M := card_pos.mpr ⟨M, mem_filter.mpr ⟨hMF, Subset.rfl, hM⟩⟩
  have ch (b : ℕ) (Z : Finset (Fin n)) (s d : ℕ) (hZ : Z.card = s) (hd : s.choose b = d) :
      N F b Z ≤ d := hd ▸ hZ ▸ N_le_choose F b Z
  have n0 := ch 0 M 10 1 hM (by decide)
  have n3 := t310 M hM
  have n4 := t410 M hM
  have n5 := t510 M hM
  have n6 := ch 6 M 10 210 hM (by decide)
  have n7 := ch 7 M 10 120 hM (by decide)
  have n8 := ch 8 M 10 45 hM (by decide)
  have n9 := ch 9 M 10 10 hM (by decide)
  have n10 := ch 10 M 10 1 hM (by decide)
  have hD := sum_sizes F M 10 hM.le (fun _ => 1)
  have htr := traces F M 10 hM hno
  have hpart := card_filter_add_card_filter_not (s := F) (p := (· ⊆ M))
  have hUe : ∑ b ∈ range (10 + 1), N F b M * u [0, 0, 0, 0, 0, 20, 20, 0, 12, 7, 0] b =
      N F 5 M * 20 + N F 6 M * 20 + N F 8 M * 12 + N F 9 M * 7 := by
    simp [sum_range_succ, u]
  simp only [sum_const, smul_eq_mul, mul_one, sum_range_succ, range_zero, sum_empty, zero_add,
    mul_zero] at hD htr
  have ht := transport F M 11 51 10 [0, 0, 0, 0, 0, 20, 20, 0, 12, 7, 0] huc hM
    (by rw [hUe]; omega) (by
    intro Z hZM
    rw [hUe]
    have hle : Z.card ≤ 10 := hM ▸ card_le_card hZM
    generalize hs : Z.card = s at hle ⊢
    have big (b : ℕ) (h : s < b) : N F b Z = 0 := by
      have := N_le_choose F b Z
      rw [hs, Nat.choose_eq_zero_of_lt h] at this
      omega
    interval_cases s
    · have z5 := big 5 (by decide)
      have z6 := big 6 (by decide)
      have z8 := big 8 (by decide)
      have z9 := big 9 (by decide)
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, z5, z6, z8, z9]
      norm_num [u]
    · have z5 := big 5 (by decide)
      have z6 := big 6 (by decide)
      have z8 := big 8 (by decide)
      have z9 := big 9 (by decide)
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, z5, z6, z8, z9]
      norm_num [u]
    · have z5 := big 5 (by decide)
      have z6 := big 6 (by decide)
      have z8 := big 8 (by decide)
      have z9 := big 9 (by decide)
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, z5, z6, z8, z9]
      norm_num [u]
    · have z5 := big 5 (by decide)
      have z6 := big 6 (by decide)
      have z8 := big 8 (by decide)
      have z9 := big 9 (by decide)
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, z5, z6, z8, z9]
      norm_num [u]
    · have z5 := big 5 (by decide)
      have z6 := big 6 (by decide)
      have z8 := big 8 (by decide)
      have z9 := big 9 (by decide)
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, z5, z6, z8, z9]
      norm_num [u]
    · have z6 := big 6 (by decide)
      have z8 := big 8 (by decide)
      have z9 := big 9 (by decide)
      have l5 := ch 5 Z 5 1 hs (by decide)
      have g5 : G 51 11 5 5 = 756 := by decide +kernel
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, g5, z6, z8, z9]
      norm_num [u]
      omega
    · have z8 := big 8 (by decide)
      have z9 := big 9 (by decide)
      have l5 := ch 5 Z 6 6 hs (by decide)
      have l6 := ch 6 Z 6 1 hs (by decide)
      have g5 : G 51 11 5 6 = 435 := by decide +kernel
      have g6 : G 51 11 6 6 = 1191 := by decide +kernel
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, g5, g6, z8, z9]
      norm_num [u]
      omega
    · have z8 := big 8 (by decide)
      have z9 := big 9 (by decide)
      have l5 := t57 Z hs
      have l6 := ch 6 Z 7 7 hs (by decide)
      have g5 : G 51 11 5 7 = 189 := by decide +kernel
      have g6 : G 51 11 6 7 = 624 := by decide +kernel
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, g5, g6, z8, z9]
      norm_num [u]
      omega
    · have z9 := big 9 (by decide)
      have l5 := t58 Z hs
      have l6 := ch 6 Z 8 28 hs (by decide)
      have l8 := ch 8 Z 8 1 hs (by decide)
      have g5 : G 51 11 5 8 = 53 := by decide +kernel
      have g6 : G 51 11 6 8 = 242 := by decide +kernel
      have g8 : G 51 11 8 8 = 2681 := by decide +kernel
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, g5, g6, g8, z9]
      norm_num [u]
      omega
    · have l5 := t59 Z hs
      have l6 := ch 6 Z 9 84 hs (by decide)
      have l8 := ch 8 Z 9 9 hs (by decide)
      have l9 := ch 9 Z 9 1 hs (by decide)
      have g5 : G 51 11 5 9 = 7 := by decide +kernel
      have g6 : G 51 11 6 9 = 60 := by decide +kernel
      have g8 : G 51 11 8 9 = 1168 := by decide +kernel
      have g9 : G 51 11 9 9 = 3849 := by decide +kernel
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, g5, g6, g8, g9]
      norm_num [u]
      omega
    · obtain rfl : Z = M := eq_of_subset_of_card_le hZM (by omega)
      have g5 : G 51 11 5 10 = 0 := by decide +kernel
      have g6 : G 51 11 6 10 = 7 := by decide +kernel
      have g8 : G 51 11 8 10 = 369 := by decide +kernel
      have g9 : G 51 11 9 10 = 1537 := by decide +kernel
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, g5, g6, g8, g9]
      norm_num [u]
      omega)
  omega

end OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

open OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  rintro m b _ ⟨rfl, rfl⟩
  exact env10
