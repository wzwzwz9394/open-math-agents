import OMAReductions.R_Erdos710_erdos_710_variants_lower_bound_R1
import Mathlib

open Finset Filter Real Erdos710

theorem OMA.solution : OMA.R_Erdos710_erdos_710_variants_lower_bound_R1.H3 := by
  intro n m k hm hk hkm
  obtain ⟨a, hi, ha⟩ : Erdos711.HasDivisibleDistinctTuple n n (f n) :=
    Nat.sInf_mem (s := Erdos711.HasDivisibleDistinctTuple n n) ⟨_,hasDivisibleDistinctTuple_sq n⟩
  have h2 : ∀ j : Fin m, 1 ≤ k * (j.1 + 1) := fun j => Nat.mul_pos hk j.1.succ_pos
  have h3 : ∀ j : Fin m, k * (j.1 + 1) ≤ k * m := fun j => Nat.mul_le_mul_left k j.2
  let g : Fin m → Fin n := fun j => ⟨k * (j.1 + 1) - 1, by have := h2 j; have := h3 j; omega⟩
  have hd : ∀ j, k * (j.1 + 1) ∣ a (g j) := fun j => by
    have := (ha (g j)).2.2
    rwa [show (g j).val + 1 = k * (j.1 + 1) by have := h2 j; simp only [g]; omega] at this
  have hL := Nat.lt_mul_div_succ (f n + 2 * n) hk
  have hf := f_le (L := (f n + 2 * n) / k) ⟨fun j => a (g j) / k, fun x y h => ?_, fun j => ⟨?_, ?_, Nat.dvd_div_of_mul_dvd (hd j)⟩⟩
  · exact (Nat.mul_le_mul_left k hf).trans (Nat.mul_div_le _ k)
  · have := hi ((Nat.div_left_inj ((Dvd.intro _ rfl).trans (hd x)) ((Dvd.intro _ rfl).trans (hd y))).1 h)
    simp only [g, Fin.mk.injEq] at this
    exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_left hk (show k * (x.1 + 1) = k * (y.1 + 1) by have := h2 x; have := h2 y; omega); omega)
  · exact (Nat.lt_div_iff_mul_lt' ((Dvd.intro _ rfl).trans (hd j)) m).2 (by have := (ha (g j)).1; omega)
  · exact (Nat.div_lt_iff_lt_mul hk).2 (by nlinarith [(ha (g j)).2.1, Nat.le_mul_of_pos_right k hm])
