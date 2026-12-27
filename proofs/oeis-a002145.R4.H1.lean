import OMAReductions.R_oeis_a002145_R4
import Mathlib

/-!
# Step `oeis-a002145.R4.H1`: the finite range 66 ≤ e ≤ 2400

Every `e ≡ 2 (mod 4)` in the range is a sum of two primes `≡ 1 (mod 4)`, one of them below
`200`, found by a kernel search with a trial-division primality test proved equal to
`Nat.Prime`.
-/

namespace A002145R4H1

def sp (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 2400) && (List.range 50).all (fun d => decide (d < 2 ∨ p ≤ d ∨ p % d ≠ 0))

lemma sp_sound {p : ℕ} (h : sp p = true) : p.Prime := by
  simp only [sp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro d hd hsq hdiv
  have hchk := h.2 d (List.mem_range.mpr (by have := Nat.sqrt_lt.mpr (by omega : p < 50 * 50); omega))
  have hdlt : d < p := by
    have : d ^ 2 ≤ p := Nat.le_sqrt'.mp hsq
    nlinarith
  rcases hchk with h1 | h2 | h3 <;> omega

def ok (e : ℕ) : Bool :=
  (List.range 200).any fun r => decide (r ≤ e) && sp r && sp (e - r) &&
    r % 4 == 1 && (e - r) % 4 == 1

def allok : Bool := (List.range 2401).all fun e => decide (e < 66) || e % 4 != 2 || ok e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allok_true : allok = true := by decide +kernel

lemma ok_sound (e : ℕ) (h : ok e = true) :
    ∃ r ∈ Finset.range (e + 1), ∃ s ∈ Finset.range (e + 1),
      r.Prime ∧ s.Prime ∧ r % 4 = 1 ∧ s % 4 = 1 ∧ e = r + s := by
  simp only [ok, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨r, -, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩ := h
  exact ⟨r, Finset.mem_range.mpr (by omega), e - r, Finset.mem_range.mpr (by omega),
    sp_sound h2, sp_sound h3, h4, h5, by omega⟩

end A002145R4H1

theorem OMA.solution : OMA.R_oeis_a002145_R4.H1 := by
  intro e h1 h2 h3
  have h := A002145R4H1.allok_true
  simp only [A002145R4H1.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h e (by omega) with (h4 | h4) | h4
  · omega
  · omega
  · exact A002145R4H1.ok_sound e h4
