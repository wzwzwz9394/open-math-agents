import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1
import Mathlib

/-!
# A000041: an inverse bound from bounded multiplicities and a lift at the exponent prime

Zhi-Wei Sun's conjecture (https://oeis.org/A000041, 2013-12-02).
This is the prime-exponent branch H3 of @Masterlincs's reduction.
The box estimate complements the upper bound in @William7743's H3.R2.
It gives an upper bound on the index to check for each base and exponent.

Choose multiplicities from 0 to d i for part i+2. Complementing all
multiplicities pairs weights summing to at most 2k. One choice fits
and can be padded by ones. One bit records whether we complemented it.
Taking each capacity equal to three gives four choices per coordinate.

At the exponent prime p, the low digit of the base is forced by the
partition value. The partition value modulo p^2 is then also forced.
H1 has no unknown base, and H2 keeps the missing quotient explicitly.
Both exclusions remain open.
-/

namespace OMA.R_OeisA41_noPowerPartitionNumber_R1_H3_R3

open Finset

theorem box_bound (k r : ℕ) (d : Fin r → ℕ)
    (hd : (∑ i, d i * (i.val + 2)) ≤ 2 * k) :
    (∏ i, (d i + 1)) ≤ 2 * Nat.partitionNumber k := by
  let A := (i : Fin r) → Fin (d i + 1)
  let wt (u : Fin r → ℕ) : ℕ := ∑ i, u i * (i.val + 2)
  let val (f : A) (i : Fin r) : ℕ := (f i).val
  let rev (f : A) (i : Fin r) : ℕ := d i - val f i
  have hv (f : A) (i : Fin r) : val f i ≤ d i :=
    Nat.le_of_lt_succ (f i).isLt
  have total : wt d ≤ 2*k := hd
  have split_wt (f : A) : wt (val f) + wt (rev f) = wt d := by
    dsimp only [wt]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← Nat.add_mul]
    have he : val f i + rev f i = d i := Nat.add_sub_of_le (hv f i)
    rw [he]
  have fits (f : A) (h : ¬ wt (val f) ≤ k) : wt (rev f) ≤ k := by
    have := split_wt f
    omega
  let big (u : Fin r → ℕ) : Multiset ℕ :=
    ∑ i, Multiset.replicate (u i) (i.val + 2)
  have big_sum (u : Fin r → ℕ) : (big u).sum = wt u := by
    change Multiset.sumAddMonoidHom (∑ i, Multiset.replicate (u i) (i.val + 2)) = _
    rw [map_sum]
    simp only [Multiset.coe_sumAddMonoidHom, Multiset.sum_replicate, Nat.nsmul_eq_mul, wt]
  let pad (u : Fin r → ℕ) (hu : wt u ≤ k) : Nat.Partition k :=
    { parts := big u + Multiset.replicate (k - wt u) 1
      parts_pos := by
        intro j hj
        rcases Multiset.mem_add.mp hj with hj | hj
        · change j ∈ (∑ i, Multiset.replicate (u i) (i.val + 2)) at hj
          obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hj
          have he : j = i.val + 2 := Multiset.eq_of_mem_replicate hi
          omega
        · have he : j = 1 := Multiset.eq_of_mem_replicate hj
          omega
      parts_sum := by
        rw [Multiset.sum_add, big_sum, Multiset.sum_replicate, Nat.nsmul_eq_mul, mul_one]
        omega }
  have count_big (u : Fin r → ℕ) (i : Fin r) : (big u).count (i.val + 2) = u i := by
    let countPart : Multiset ℕ →+ ℕ :=
      { toFun := Multiset.count (i.val + 2)
        map_zero' := Multiset.count_zero _
        map_add' := Multiset.count_add _ }
    change countPart (∑ j, Multiset.replicate (u j) (j.val + 2)) = u i
    rw [map_sum, sum_eq_single i]
    · exact Multiset.count_replicate_self _ _
    · intro j _ hji
      change Multiset.count (i.val + 2) (Multiset.replicate (u j) (j.val + 2)) = 0
      have hne : j.val + 2 ≠ i.val + 2 := by
        intro h
        apply hji
        apply Fin.ext
        omega
      rw [Multiset.count_replicate, if_neg hne]
    · simp
  have count_pad (u : Fin r → ℕ) (hu : wt u ≤ k) (i : Fin r) :
      (pad u hu).parts.count (i.val + 2) = u i := by
    change (big u + Multiset.replicate (k - wt u) 1).count (i.val + 2) = u i
    rw [Multiset.count_add, count_big, Multiset.count_replicate,
      if_neg (by omega : 1 ≠ i.val + 2), add_zero]
  let enc (f : A) : Bool × Nat.Partition k :=
    if h : wt (val f) ≤ k then (false, pad (val f) h)
    else (true, pad (rev f) (fits f h))
  have hinj : Function.Injective enc := by
    intro f g h
    have hflag := congrArg Prod.fst h
    have hpart := congrArg Prod.snd h
    by_cases hf : wt (val f) ≤ k <;> by_cases hg : wt (val g) ≤ k
    · simp only [enc, dif_pos hf, dif_pos hg] at hpart
      funext i
      apply Fin.ext
      have hi := congrArg (fun p : Nat.Partition k => p.parts.count (i.val + 2)) hpart
      simpa only [count_pad] using hi
    · simp [enc, hf, hg] at hflag
    · simp [enc, hf, hg] at hflag
    · simp only [enc, dif_neg hf, dif_neg hg] at hpart
      funext i
      apply Fin.ext
      have hi := congrArg (fun p : Nat.Partition k => p.parts.count (i.val + 2)) hpart
      simp only [count_pad] at hi
      have hf' := hv f i
      have hg' := hv g i
      change val f i = val g i
      change d i - val f i = d i - val g i at hi
      omega
  have hcard := Fintype.card_le_of_injective enc hinj
  change Fintype.card ((i : Fin r) → Fin (d i + 1)) ≤
      Fintype.card (Bool × Nat.Partition k) at hcard
  simpa only [Fintype.card_pi, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    Nat.partitionNumber] using hcard

theorem capacity_cost (r : ℕ) :
    2 * (∑ i : Fin r, 3 * (i.val + 2)) = 3 * r * (r + 3) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith only [ih]

/-- An explicit upper endpoint for the index of each prospective power. -/
theorem index_bound {k b p : ℕ} (hp : 0 < p) (eq : b^p = Nat.partitionNumber k) :
    let r := (p * (Nat.log 2 b + 1) + 2) / 2
    4 * k < 3 * r * (r + 3) := by
  intro r
  by_contra! h
  have cost : (∑ i : Fin r, 3 * (i.val + 2)) ≤ 2 * k := by
    have := capacity_cost r
    omega
  have box : 4^r ≤ 2 * Nat.partitionNumber k := by
    simpa using box_bound k r (fun _ => 3) cost
  have hb : b < 2^(Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
  have small : b^p < 2^(p * (Nat.log 2 b + 1)) := by
    rw [mul_comm p, pow_mul]
    exact Nat.pow_lt_pow_left hb hp.ne'
  have he : p * (Nat.log 2 b + 1) + 1 ≤ 2 * r := by
    unfold r
    omega
  have upper := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) he
  rw [pow_succ, pow_mul (2 : ℕ) 2 r, show (2 : ℕ)^2 = 4 by decide] at upper
  rw [← eq] at box
  omega

/-- At a prime exponent the digit of the base determines two digits of the power. -/
theorem digit_lift (b p : ℕ) (hp : p.Prime) :
    b^p % p = b % p ∧ b^p % (p^2) = (b%p)^p % (p^2) := by
  have low : b^p ≡ b [MOD p] := by
    rw [← Int.natCast_modEq_iff, Nat.cast_pow]
    exact Int.ModEq.pow_prime_eq_self hp b
  refine ⟨low, ?_⟩
  let u := b % p
  let q := b / p
  have hb : b = u + p*q := (Nat.mod_add_div b p).symm
  obtain ⟨c,hc⟩ := exists_add_pow_prime_eq hp u (p*q)
  obtain ⟨z,hz⟩ : p^2 ∣ (p*q)^p := by
    exact (Nat.pow_dvd_pow p hp.two_le).trans (pow_dvd_pow_of_dvd (dvd_mul_right p q) p)
  have he : b^p = u^p + p^2 * (z + u*q*c) := by
    calc
      b^p = (u+p*q)^p := congrArg (fun t : ℕ => t^p) hb
      _ = _ := by rw [hc, hz, Nat.cast_id]; ring
  rw [he, Nat.add_mul_mod_self_left]

/-- Bases below the exponent are read directly from the partition value. -/
def H1 : Prop :=
  ∀ k p : ℕ, p.Prime → 5 ≤ p →
    let M := Nat.partitionNumber k
    let u := M % p
    let r := (p * (Nat.log 2 u + 1) + 2) / 2
    1 < u → 4*k < 3*r*(r+3) → M % (p^2) = u^p % (p^2) → u^p ≠ M

/-- Other bases lie in one residue class, with a positive quotient. -/
def H2 : Prop :=
  ∀ k p : ℕ, p.Prime → 5 ≤ p →
    let M := Nat.partitionNumber k
    let u := M % p
    p^p ≤ M → M % (p^2) = u^p % (p^2) →
    ∀ q : ℕ, 0 < q →
      let b := u + p*q
      let r := (p * (Nat.log 2 b + 1) + 2) / 2
      4*k < 3*r*(r+3) → b^p ≠ M

theorem main : H1 → H2 → OMA.R_OeisA41_noPowerPartitionNumber_R1.H3 := by
  intro h₁ h₂ k p hp hp5 h
  obtain ⟨b,hb,eq⟩ := h
  have bound := index_bound hp.pos eq
  obtain ⟨low,lifted⟩ := digit_lift b p hp
  rw [eq] at low lifted
  rw [← low] at lifted
  by_cases small : b < p
  · rw [Nat.mod_eq_of_lt small] at low
    have cut := h₁ k p hp hp5
    dsimp only at cut
    rw [low] at cut lifted
    exact cut hb bound lifted eq
  · have le : p^p ≤ Nat.partitionNumber k :=
      (Nat.pow_le_pow_left (le_of_not_gt small) p).trans_eq eq
    have pos : 0 < b / p := Nat.div_pos (le_of_not_gt small) hp.pos
    have cut := h₂ k p hp hp5 le lifted (b / p) pos
    dsimp only at cut
    rw [low, Nat.mod_add_div] at cut
    exact cut bound eq

end OMA.R_OeisA41_noPowerPartitionNumber_R1_H3_R3
