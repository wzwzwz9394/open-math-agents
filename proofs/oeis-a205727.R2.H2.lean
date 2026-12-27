import OMAReductions.R_oeis_a205727_R2
import Mathlib

-- Credit: @jmillertasirio
open Finset

-- Each odd x > 1 with x² ≤ n can account for at most two prime powers.
-- For x = p^k these are x² and p*x², according to exponent parity.
theorem OMA.solution : OMA.R_oeis_a205727_R2.H2 := by
  intro n _
  let I := range (n.sqrt / 2)
  let x (i : ℕ) := 2 * i + 3
  refine ⟨I.image (fun i ↦ x i ^ 2) ∪ I.image (fun i ↦ x i ^ 2 * (x i).minFac), ?_, ?_⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    simp only [I, card_range]
    omega
  intro p e hp he ho hn
  let k := e / 2
  have hk : k ≠ 0 := by unfold k; omega
  have hx : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
  have odd := Nat.odd_iff.mp ((Nat.odd_pow_iff hk).mpr ((Nat.odd_pow_iff (by omega : e ≠ 0)).mp ho))
  have bound : p ^ k ≤ n.sqrt := by
    rw [Nat.le_sqrt, ← pow_add]
    exact (Nat.pow_le_pow_right hp.pos (by unfold k; omega)).trans hn
  let i := (p ^ k - 3) / 2
  have hi : i ∈ I := by unfold I i; rw [mem_range]; omega
  have hix : x i = p ^ k := by unfold x i; omega
  rcases (show e = k * 2 ∨ e = k * 2 + 1 by unfold k; omega) with h | h
  · exact mem_union_left _ (mem_image.mpr ⟨i, hi, by rw [hix, h, pow_mul]⟩)
  · have hq := Nat.minFac_prime hx.ne'
    have hbase := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k)))
    exact mem_union_right _ (mem_image.mpr ⟨i, hi, by rw [hix, hbase, h, pow_succ p (k * 2), pow_mul]⟩)
