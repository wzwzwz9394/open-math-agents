import OMAReductions.R_oeis_a079321_R1_H2_R1

-- Credit: @maymeridian

open Finset

namespace Hyperfactorial

/-- Reduce after each factor to keep the finite computation small. -/
def residue (n : ℕ) : ℕ :=
  Nat.rec 1 (fun k r => r * (k + 1) ^ (k + 1) % 4513) n

lemma residue_eq (n : ℕ) :
    (∏ k ∈ Icc 1 n, k ^ k) % 4513 = residue n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    change (_ * _) % 4513 = (residue n * _) % 4513
    rw [← ih, Nat.mod_mul_mod]

set_option maxRecDepth 4000 in
lemma value : residue 1001 = 4512 := by decide +kernel

end Hyperfactorial

open Hyperfactorial

theorem OMA.solution : OMA.R_oeis_a079321_R1_H2_R1.H1 := by
  rintro n _ rfl hp
  let P := ∏ k ∈ Icc 1 1001, k ^ k
  have pos : 0 < P := by
    apply Finset.prod_pos
    intro i hi
    exact pow_pos (Finset.mem_Icc.mp hi).1 _
  have big : 4513 ≤ P := by
    have h : 6 ^ 6 ∣ P := Finset.dvd_prod_of_mem (fun k : ℕ => k ^ k)
      (by simp : 6 ∈ Icc (1 : ℕ) 1001)
    exact le_trans (by norm_num : 4513 ≤ 6 ^ 6) (Nat.le_of_dvd pos h)
  have hd : 4513 ∣ P + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, show P % 4513 = 4512 from (residue_eq 1001).trans value]
  have eq := (hp.eq_one_or_self_of_dvd 4513 hd).resolve_left (by decide)
  exact (Nat.ne_of_lt (Nat.lt_succ_of_le big)) eq
