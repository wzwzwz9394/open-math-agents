import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1

open Finset Filter
open scoped Topology

/-- Shifts hit by a prime square with prime greater than one eighth of the run length. -/
private def largeShifts (v L : ℕ) : Finset ℕ :=
  (Icc 1 L).filter fun j => ∃ p ∈ Ioc (L / 8) (v + L), p.Prime ∧ p ^ 2 ∣ v + j

/-- Product of the full prime powers whose exponents are at least two. -/
private def squarePart (a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors with 2 ≤ a.factorization p, p ^ a.factorization p

private lemma squarePart_pos (a : ℕ) : 0 < squarePart a := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

private lemma le_squarePart {a p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hd : p ^ 2 ∣ a) : p ^ 2 ≤ squarePart a := by
  have he := (hp.pow_dvd_iff_le_factorization ha.ne').mp hd
  have hm : p ∈ a.primeFactors := (Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd, ha.ne'⟩)
  refine (Nat.pow_le_pow_right hp.pos he).trans ?_
  unfold squarePart
  apply Finset.single_le_prod' _ (mem_filter.mpr ⟨hm, he⟩)
  intro q hq
  exact Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).ne_zero)

private lemma largeShift_square {D L v j : ℕ} (hD : 256 ≤ D)
    (hDL : D ≤ 2*L+2) (h : j ∈ largeShifts v L) :
    D ≤ squarePart (v+j) := by
  have hj := (mem_Icc.mp (mem_filter.mp h).1).1
  obtain ⟨p, hp, hprime, hd⟩ := (mem_filter.mp h).2
  have hpbig := (mem_Ioc.mp hp).1
  have hDp : D ≤ 16*p := by omega
  have hp16 : 16 ≤ p := by omega
  exact hDp.trans ((Nat.mul_le_mul_right p hp16).trans
    (by simpa only [pow_two] using le_squarePart (by omega : 0 < v+j) hprime hd))

/-- Split the shifts into blocks of length 16*r. The product bound caps each block at r-1 hits. -/
private lemma count_blocks {D v L r B C : ℕ}
    (hD : 256 ≤ D) (hDL : D ≤ 2*L+2) (hr : 0 < r)
    (hB : B = 16*r) (hL : B ≤ L)
    (hv : 1 ≤ v)
    (hbound : ∀ z : ℕ, 1 ≤ z → (∏ j ∈ Icc 1 B, squarePart (z+j)) ≤ C * (z+1)^3)
    (hsize : C * (v+L+1)^3 < D^r) :
    8 * (largeShifts v L).card < L := by
  classical
  let S := largeShifts v L
  let F (i : ℕ) := (Icc 1 B).filter fun j => B*i+j ∈ S
  have hposB : 0 < B := by omega
  have hfib : ∀ i ∈ range (L/B+1), (F i).card < r := by
    intro i hi
    have hiL : B*i ≤ L := by
      have hdiv : i ≤ L/B := by simpa using (mem_range.mp hi)
      exact (Nat.mul_le_mul_left B hdiv).trans
        (by simpa only [mul_comm] using Nat.div_mul_le_self L B)
    have hprod : D ^ (F i).card ≤ ∏ j ∈ Icc 1 B, squarePart (v+B*i+j) := by
      rw [← Finset.prod_const]
      calc
        _ ≤ ∏ j ∈ F i, squarePart (v+B*i+j) := by
          apply Finset.prod_le_prod'
          intro j hj
          have h := largeShift_square hD hDL (mem_filter.mp hj).2
          simpa only [add_assoc] using h
        _ ≤ _ := by
          apply Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
          intro j _ _
          exact squarePart_pos _
    by_contra! h
    have hp := (Nat.pow_le_pow_right (by omega : 0 < D) h).trans hprod
    have hc : C * (v+B*i+1)^3 ≤ C * (v+L+1)^3 :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) _)
    have := hp.trans ((hbound (v+B*i) (by omega)).trans hc)
    omega
  have hcover : S ⊆ (range (L/B+1)).biUnion
      (fun i => (F i).image fun j => B*i+j) := by
    intro j hj
    have hj' := mem_Icc.mp (mem_filter.mp hj).1
    let i := (j-1)/B
    let u := (j-1)%B+1
    have hu : u ≤ B := Nat.succ_le_of_lt (Nat.mod_lt _ hposB)
    have he : B*i+u = j := by
      have hh := Nat.mod_add_div (j-1) B
      dsimp [i, u]
      omega
    apply mem_biUnion.mpr
    refine ⟨i, mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))), ?_⟩
    exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [u]; omega, hu⟩,
      by simpa only [he] using hj⟩, he⟩
  have hc : S.card ≤ (L/B+1)*(r-1) := by
    calc
      _ ≤ ∑ i ∈ range (L/B+1), ((F i).image fun j => B*i+j).card :=
        (card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ i ∈ range (L/B+1), (r-1) :=
        sum_le_sum fun i hi => (card_image_le).trans (Nat.le_pred_of_lt (hfib i hi))
      _ = _ := by simp
  have hdiv : 1 ≤ L/B := (Nat.le_div_iff_mul_le hposB).mpr (by simpa using hL)
  have hfloor := Nat.div_mul_le_self L B
  rw [hB] at hfloor
  calc
    8*S.card ≤ 8*((L/B+1)*(r-1)) := Nat.mul_le_mul_left _ hc
    _ < (L/B)*(16*r) := by
      have h := Nat.mul_le_mul_left (r-1) (show L/B+1 ≤ 2*(L/B) by omega)
      have h' := Nat.mul_lt_mul_of_pos_left (show r-1 < r by omega)
        (show 0 < (L/B)*16 by positivity)
      nlinarith
    _ ≤ L := by
      have h := Nat.div_mul_le_self L B
      simpa only [hB] using h

private def runLength (k : ℕ) : ℕ := 2 ^ k / 2 - 1
private lemma dyadic_length {k D : ℕ} (hD : D = 2^k) (hk : 1 ≤ k) :
    D = 2 * runLength k + 2 := by
  cases k with
  | zero => omega
  | succ a =>
    rw [pow_succ] at hD
    simp only [runLength, pow_succ]
    have ht : 0 < (2:ℕ)^a := by positivity
    omega


/-- A squarefree-free interval has at least an eighth of its shifts hit by large prime squares. -/
def H1 : Prop :=
  let large (v L : ℕ) := (Icc 1 L).filter fun j =>
    ∃ p ∈ Ioc (L / 8) (v + L), p.Prime ∧ p ^ 2 ∣ v + j
  ∀ v L : ℕ, (∀ j ∈ Icc 1 L, ¬ Squarefree (v+j)) →
    L ≤ 8 * (large v L).card

/-- Fixed-length products of powerful parts satisfy a cubic bound.
This is the j = 0 case of ExplicitAbcConsequences.IocCondition. -/
def H2 : Prop :=
  let part (a : ℕ) := ∏ p ∈ a.primeFactors with 2 ≤ a.factorization p, p ^ a.factorization p
  ∀ B : ℕ, 0 < B → ∃ C : ℕ, 0 < C ∧ ∀ z : ℕ, 1 ≤ z →
    (∏ a ∈ Ioc z (z+B), part a) ≤ C * z^3

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
  classical
  intro hsieve hblocks n hn
  let r : ℕ := 10*n+5
  let B : ℕ := 16*r
  have hr : 0 < r := by dsimp [r]; omega
  have hB : 0 < B := by dsimp [B]; omega
  obtain ⟨C, _, hpowers⟩ := hblocks B hB
  have hC (z : ℕ) (hz : 1 ≤ z) :
      (∏ j ∈ Icc 1 B, squarePart (z+j)) ≤ C * (z+1)^3 := by
    have he : (∏ j ∈ Icc 1 B, squarePart (z+j)) = ∏ a ∈ Ioc z (z+B), squarePart a := by
      apply Finset.prod_nbij (z + ·)
      · intro j hj
        have hj' := mem_Icc.mp hj
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab
        exact Nat.add_left_cancel hab
      · intro a ha
        have ha' := mem_Ioc.mp ha
        exact ⟨a-z, mem_Icc.mpr ⟨by omega, by omega⟩, by change z + (a-z) = a; omega⟩
      · intros
        rfl
    rw [he]
    exact (hpowers z hz).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_succ _) 3))
  let K := max 8 (max (2*B+2) C)
  refine ⟨K, 1, by norm_num, Filter.Eventually.of_forall ?_⟩
  intro x k hk hlo hhi
  let D : ℕ := 2^k
  let L := runLength k
  have hk8 : 8 ≤ k := (le_max_left _ _).trans hk
  have hD : 256 ≤ D := by
    change (2:ℕ)^8 ≤ 2^k
    exact Nat.pow_le_pow_right (by decide) hk8
  have hKD : K ≤ D := hk.trans (Nat.lt_two_pow_self (n := k)).le
  have hCD : C ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans hKD
  have hBL : B ≤ L := by
    have hBD : 2*B+2 ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hKD
    have he : D = 2*L+2 := dyadic_length rfl (by omega)
    omega
  have hDL : D ≤ 2*L+2 := (dyadic_length rfl (by omega : 1 ≤ k)).le
  have hcast : ((D : ℝ)^n) = ((2:ℝ)^n)^k := by
    dsimp [D]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul, mul_comm]
  rw [← hcast] at hlo hhi
  have hDr : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hDx : (D : ℝ) ≤ x := (le_self_pow₀ hDr (by omega : n ≠ 0)).trans hlo
  have hx0 : 0 ≤ x := (show (0 : ℝ) ≤ D by positivity).trans hDx
  have hxup : x ≤ (D:ℝ)^(3*n) := by
    rw [mul_comm, pow_mul]
    apply (pow_le_pow_iff_left₀ hx0 (by positivity) (by decide : 2 ≠ 0)).mp
    refine hhi.le.trans ?_
    calc
      _ ≤ ((D:ℝ)^n)^(3 * 2) := pow_le_pow_right₀ (one_le_pow₀ hDr) (by decide)
      _ = _ := pow_mul _ _ _
  have hnone : ((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvrange, hvbad⟩ := mem_filter.mp hv
    have hbad : ∀ j ∈ Icc 1 L, ¬ Squarefree (v+j) := by
      intro j hj
      have hj' := mem_Icc.mp hj
      apply hvbad j
      apply mem_Ioo.mpr
      dsimp [L, runLength] at hj'
      omega
    have hvpos : 1 ≤ v := by
      by_contra! h
      have hv0 : v = 0 := by omega
      have hbadone := hbad 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
      simp [hv0] at hbadone
    have hv : v < 2 * ⌊x⌋₊ + 5 := mem_range.mp hvrange
    have hvR : (v:ℝ) < 2 * x + 5 := by
      have hv' : (v:ℝ) < 2 * (⌊x⌋₊ : ℝ) + 5 := by exact_mod_cast hv
      linarith [Nat.floor_le hx0]
    have hLD : L ≤ D := by
      have he : D = 2*L+2 := dyadic_length rfl (by omega)
      omega
    have hLr : (L:ℝ) ≤ D := by exact_mod_cast hLD
    have hpos : (1:ℝ) ≤ (D:ℝ)^(3*n) := one_le_pow₀ hDr
    have hDge : (8:ℝ) ≤ D := by exact_mod_cast (show 8 ≤ D by omega)
    have hsizeR : (v:ℝ)+L+1 ≤ (D:ℝ)^(3*n+1) := by
      rw [pow_succ]
      calc
        _ ≤ 8*(D:ℝ)^(3*n) := by linarith
        _ ≤ _ := by
          rw [mul_comm 8]
          exact mul_le_mul_of_nonneg_left hDge (by positivity)
    have hsize : v+L+1 ≤ D^(3*n+1) := by exact_mod_cast hsizeR
    have hp : C*(v+L+1)^3 < D^r := by
      calc
        _ ≤ D*(D^(3*n+1))^3 :=
          Nat.mul_le_mul hCD (Nat.pow_le_pow_left hsize _)
        _ = D^(9*n+4) := by
          rw [← pow_mul, ← pow_succ']
          congr 1
          omega
        _ < _ := Nat.pow_lt_pow_right (by omega) (by dsimp [r]; omega)
    exact (not_lt_of_ge (hsieve v L hbad)) (count_blocks hD hDL hr rfl hBL hvpos hC hp)
  dsimp only
  rw [hnone]
  simpa using hx0

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
