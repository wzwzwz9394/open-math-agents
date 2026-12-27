import OMAStatements.S_oeis_a358820
import Mathlib

open OMA.S_oeis_a358820

open Classical in
theorem sm (n : ℕ) (hn : 0 < n) : eligible n (fun j _ => a j) (a n) ∧
    ∀ k, eligible n (fun j _ => a j) k → a n ≤ k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ex : ∃ k, eligible (m + 1) (fun j _ => a j) k := by
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes ((Finset.range (m + 1)).sup a + 1)
    refine ⟨p ^ m, pow_pos hp.pos _, by simp [d, Nat.divisors_prime_pow hp], fun j hj hjn h => ?_⟩
    have := Finset.le_sup (f := a) (Finset.mem_range.2 hjn)
    have := Nat.le_self_pow (show m ≠ 0 by omega) p
    simp only at h
    omega
  rw [a, leastEligible, dif_pos ex]
  exact ⟨Nat.find_spec ex, fun k => Nat.find_min' ex⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a358820.main := by
  have inj : ∀ i j, 0 < i → i < j → a i ≠ a j := fun i j hi hij => (sm j (by omega)).1.2.2 i hi hij
  have inj' : Set.InjOn a (Set.Ioi 0) := fun i hi j hj h => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with c | c
    exacts [inj i j hi c h, inj j i hj c h.symm]
  refine ⟨fun n hn => (sm n hn).1.1, inj', fun m (hm : 0 < m) => ?_⟩
  by_contra hne
  have hne' : ∀ n, 0 < n → a n ≠ m := fun n hn h => hne ⟨n, hn, h⟩
  have hd : 0 < d m := Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩
  have hlt : ∀ t ∈ Finset.Icc 1 m, a (d m * t) ∈ Finset.Icc 1 (m - 1) := fun t ht => by
    have hpos := Nat.mul_pos hd (Finset.mem_Icc.1 ht).1
    have hle := (sm _ hpos).2 m ⟨hm, Dvd.intro t rfl, fun j hj _ h => hne' j hj h⟩
    have := lt_of_le_of_ne hle (hne' _ hpos)
    have := (sm _ hpos).1.1
    simp only [Finset.mem_Icc]
    omega
  have := Finset.card_le_card_of_injOn _ hlt fun s hs t ht h =>
    Nat.eq_of_mul_eq_mul_left hd (inj' (Nat.mul_pos hd (Finset.mem_Icc.1 hs).1) (Nat.mul_pos hd (Finset.mem_Icc.1 ht).1) h)
  simp only [Nat.card_Icc] at this
  omega
