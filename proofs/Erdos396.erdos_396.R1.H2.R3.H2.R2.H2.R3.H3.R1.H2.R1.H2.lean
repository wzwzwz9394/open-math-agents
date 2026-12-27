import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R1.H2.R1.H2
-- Shorter proof of the identical statement: port of the merged proof of Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2 on main.

import Mathlib

open Finset
namespace SquareDensity
theorem congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M*(t+1) ≡ i [MOD q])).card ≤ T/q + 1 := by
  classical
  rw [← card_range (T/q + 1)]
  apply card_le_card_of_injOn (fun t => t/q)
  · exact fun t ht => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 (mem_filter.1 ht).1).le))
  · exact fun t ht u hu heq => Nat.ext_div_modEq heq (Nat.ModEq.add_right_cancel' 1
      (((mem_filter.1 ht).2.trans (mem_filter.1 hu).2.symm).cancel_left_of_coprime hq))

theorem telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + T/(B+L) ≤ T/B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    have := Nat.div_mul_le_self T (B+L+1)
    have h : T/(B+L+1)^2*(B+L+1) ≤ T/(B+L+1) := by
      rw [sq, ← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self _ _
    have := (Nat.le_div_iff_mul_le (by omega : 0 < B+L)).2
      (by linarith [Nat.zero_le (T/(B+L+1)^2)] : (T/(B+L+1)^2 + T/(B+L+1))*(B+L) ≤ T)
    change _ + (T/(B+L+1)^2 + 1) + T/(B+L+1) ≤ _
    omega

/-- Finite union bound over the large prime square divisors of the window. -/
theorem square_sieve {M T B k : ℕ} (hk : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, bad.card ≤ (k+1)*(T/B + Nat.sqrt (M*T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p^2 ∣ M*(t+1)-1-i → t ∈ bad := by
  classical
  let L := Nat.sqrt (M*T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B+j+1).Prime then
      (range T).filter (fun t => M*(t+1) ≡ i+1 [MOD (B+j+1)^2])
    else ∅
  let bad := (range (k+1)).biUnion (fun i => (range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have bound (i j : ℕ) : (hit i j).card ≤ T/(B+j+1)^2 + 1 := by
      dsimp [hit]; split
      · rename_i hp
        apply congruence_count
        apply Nat.Coprime.pow_left
        apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
        intro hd
        have := hsm _ hp hd
        omega
      · simp
    have bnd (i : ℕ) : ((range L).biUnion (hit i)).card ≤ T/B + L := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => bound i j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_count T B L (by omega))
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => bnd i)).trans (by simp [L, Nat.add_assoc])
  · intro t ht i hi p hp hpB hsq
    have hm : M ≤ M*(t+1) := Nat.le_mul_of_pos_right M (by omega)
    have htM : M*(t+1) ≤ M*T := Nat.mul_le_mul_left M ht
    have hterm : 0 < M*(t+1)-1-i := by omega
    have hcut : p ≤ Nat.sqrt (M*T) := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
    let j := p-(B+1)
    have hj : B+j+1 = p := by dsimp [j]; omega
    have hjL : j < L := by dsimp [j,L]; omega
    apply mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    apply mem_biUnion.mpr ⟨j, mem_range.mpr hjL, ?_⟩
    dsimp [hit]; rw [hj, if_pos hp]
    apply mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    convert hsq using 1; omega
end SquareDensity

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R1.H2 := by
  classical
  intro k hk C hC
  let D := C * (k + 1)
  refine ⟨3 * D, ?_⟩
  intro B hB
  have hDB : 3 * D ≤ B := (le_max_left _ _).trans hB
  have hkB : 2 * k ≤ B := (le_max_right _ _).trans hB
  let M := B.factorial ^ (k + 1)
  have hM : k + 1 < M := calc
    k + 1 < B := by omega
    _ ≤ B.factorial := Nat.self_le_factorial _
    _ ≤ M := Nat.le_self_pow (by omega : k + 1 ≠ 0) _
  have hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := by
    intro p hp h
    exact hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h)
  refine ⟨max ((3 * D)^2 * M) (3 * D), ?_⟩
  intro T hT
  obtain ⟨S, hS, hm⟩ := SquareDensity.square_sieve (T:=T) (by omega : k < B) hM hsm
  apply le_trans (Nat.mul_le_mul_left C (card_le_card (t := S) ?_))
  · apply le_trans (Nat.mul_le_mul_left C hS)
    have ha : 3 * D * (T/B) ≤ T := calc
      _ ≤ B * (T/B) := Nat.mul_le_mul_right _ hDB
      _ ≤ T := Nat.mul_div_le T B
    have hb : 3 * D * Nat.sqrt (M*T) ≤ T := by
      apply Nat.mul_self_le_mul_self_iff.mp
      calc
        _ = (3 * D)^2 * ((Nat.sqrt (M*T))^2) := by ring
        _ ≤ (3 * D)^2 * (M*T) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
        _ = ((3 * D)^2 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right T ((le_max_left _ _).trans hT)
    have hc : 3 * D ≤ T := (le_max_right _ _).trans hT
    calc
      _ = D * (T / B) + D * Nat.sqrt (M*T) + D := by dsimp [D]; ring
      _ ≤ T := by rw [Nat.mul_assoc] at ha hb; omega
  · intro u hu
    obtain ⟨hu, i, hi, p, hp, hbp, hd⟩ := mem_filter.mp hu
    exact hm u (mem_range.mp hu) i hi p hp hbp hd
