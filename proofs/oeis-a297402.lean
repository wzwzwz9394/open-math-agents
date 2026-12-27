import OMAStatements.S_oeis_a297402
import Mathlib

open OMA.S_oeis_a297402 Nat Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a297402.main := by
  intro n z p P o
  let q := nth Nat.Prime
  have H {g q} (h : Odd q) : g ∣ term n q ↔ _ := dvd_div_iff_mul_dvd (Nat.Odd.sub_odd h.pow odd_one).two_dvd
  have M : StrictMono q := nth_strictMono infinite_setOfPred_prime
  have O i : Odd (q (i + 1)) := (prime_nth_prime _).odd_of_ne_two (nth_prime_zero_eq_two ▸ (M i.succ_pos).ne')
  have h i (l : i < n) : 2 * initialGcd n ∣ _ := (H (O i)).1 (Finset.gcd_dvd (by simpa))
  have o := P.odd_of_ne_two o
  obtain ⟨j, e⟩ | ⟨l, L, d, o⟩ := eq_two_pow_or_exists_odd_prime_and_dvd (initialGcd n)
  · have := h 0 z
    obtain m | m := n.even_or_odd
    · have := padicValNat.pow_two_sub_one (x := 3) (by simp) (by simp) z.ne' m
      have := padicValNat.pow_two_sub_one_ge P.one_lt (by grind) z.ne' m
      have := @padicValNat.prime_pow 2 _ 2
      simp [q, H o, e, ← Nat.pow_succ', padicValNat_dvd_iff, z.ne', Nat.sub_eq_zero_iff_le] at *
      omega
    · have := m.nat_add_dvd_pow_add_pow 3 1
      cases j <;> simp [q, e, Nat.pow_succ', ← mul_assoc] at *
      grind [dvd_of_mul_right_dvd ‹4 * _ ∣ 3 ^ n - 1›]
  · have := Fact.mk L
    obtain ⟨_ | k, rfl⟩ : ∃ k, q k = l := ⟨_, nth_count L⟩
    · simp [q, odd_iff] at o
    have h i l := (ZMod.natCast_eq_zero_iff _ _).2 (d.trans (dvd_of_mul_left_dvd (h i l)))
    simp [(O _).pos] at h
    have := h k
    simp [z.ne'] at this
    have L i (l : i ≤ n) : q i < q (k + 1) := M (by omega)
    have P i := (prime_nth_prime i).one_lt
    cases X_pow_sub_C_ne_zero z 1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (n + 1) => ((if i.1 = 0 then 1 else q i : ℕ) : ZMod (q (k + 1)))) (by
      intro a b h
      grind [M.injective.eq_iff, CharP.natCast_injOn_Iio _ _ (by grind) (by grind) h]) (by rintro ⟨_ | i, _⟩ <;> simp; grind) (by rw [natDegree_X_pow_sub_C]; simp))
