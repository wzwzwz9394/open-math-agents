import OMAReductions.R_oeis_a238577_R2

/-!
# The four exceptional partition products

For both ordinary and distinct partitions, split at the largest allowed part.
Removing one copy either keeps the bound or decreases it by one. This gives
a single small recurrence that avoids enumerating compositions of 20.
-/

-- Credit: @qwe75983 with OpenAI Codex

open Finset Nat.Partition OMA.S_oeis_a238577

namespace OMA.P_oeis_a238577_R2_H2

private def pool (d : Bool) (n b : ℕ) : Finset (Nat.Partition n) :=
  univ.filter (fun p => (∀ x ∈ p.parts, x ≤ b) ∧ (d = true → p.parts.Nodup))

private lemma absent (d : Bool) (n b : ℕ) :
    (pool d n (b+1)).filter (fun p => b+1 ∉ p.parts) = pool d n b := by
  ext p
  simp only [pool, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hle, hd⟩, hnot⟩
    refine ⟨fun x hx => ?_, hd⟩
    have h := hle x hx
    have : x ≠ b+1 := by rintro rfl; contradiction
    omega
  · rintro ⟨hle, hd⟩
    exact ⟨⟨fun x hx => (hle x hx).trans (by omega), hd⟩, fun h => by
      have := hle _ h
      omega⟩

private lemma present (d : Bool) {n b : ℕ} (h : b+1 ≤ n) :
    (pool d (n-(b+1)) (if d then b else b+1)).card =
      ((pool d n (b+1)).filter (fun p => b+1 ∈ p.parts)).card := by
  let e := partitionWithPartEquiv (by omega : 1 ≤ b+1) h
  have key (q : Nat.Partition (n-(b+1))) :
      q ∈ pool d (n-(b+1)) (if d then b else b+1) ↔
      (e.symm q).val ∈ (pool d n (b+1)).filter (fun p => b+1 ∈ p.parts) := by
    cases d
    · simp [pool, e]
    · simp [pool, e, Multiset.nodup_cons]
      constructor
      · rintro ⟨hle, hn⟩
        exact ⟨fun x hx => (hle x hx).trans (by omega), fun hv => by
          have := hle _ hv
          omega, hn⟩
      · rintro ⟨hle, hnot, hn⟩
        refine ⟨fun x hx => ?_, hn⟩
        have := hle _ hx
        have : x ≠ b+1 := by rintro rfl; contradiction
        omega
  apply card_bij (fun q _ => (e.symm q).val)
  · exact fun q hq => (key q).mp hq
  · exact fun _ _ _ _ he => e.symm.injective (Subtype.ext he)
  · intro p hp
    let p' : {p : Nat.Partition n // b+1 ∈ p.parts} := ⟨p, (mem_filter.mp hp).2⟩
    have he : (e.symm (e p')).val = p := by rw [e.symm_apply_apply]
    exact ⟨e p', (key _).mpr (he.symm ▸ hp), he⟩

private lemma zero_bound (d : Bool) (n : ℕ) :
    (pool d n 0).card = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    have he : pool d 0 0 = univ := by ext p; simp [pool]
    simp [he]
  | succ n =>
    have he : pool d (n+1) 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      have hz : p.parts = 0 := by
        refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
        exact (p.parts_pos hx).not_ge ((mem_filter.mp hp).2.1 x hx)
      have ht := p.parts_sum
      rw [hz, Multiset.sum_zero] at ht
      omega
    simp [he]

private def dp (d : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => if n = 0 then 1 else 0
  | _+1, n, 0 => if n = 0 then 1 else 0
  | t+1, n, b+1 =>
    (if b+1 ≤ n then dp d t (n-(b+1)) (if d then b else b+1) else 0) + dp d t n b

private lemma correct (d : Bool) (t n b : ℕ) (h : n+b ≤ t) :
    (pool d n b).card = dp d t n b := by
  induction t generalizing n b with
  | zero =>
    have : b = 0 := by omega
    subst b
    exact zero_bound d n
  | succ t ih =>
    cases b with
    | zero => exact zero_bound d n
    | succ b =>
      rw [dp, ← card_filter_add_card_filter_not (s := pool d n (b+1))
        (fun p => b+1 ∈ p.parts), absent, ih n b (by omega)]
      by_cases hle : b+1 ≤ n
      · rw [if_pos hle, ← present d hle, ih _ _ (by split <;> omega)]
      · have he : (pool d n (b+1)).filter (fun p => b+1 ∈ p.parts) = ∅ := by
          apply eq_empty_of_forall_notMem
          exact fun p hp => hle (le_of_mem_parts (mem_filter.mp hp).2)
        rw [if_neg hle, he, card_empty]

private lemma count_pt (n : ℕ) : pt n = dp false (n+n) n n := by
  have he : pool false n n = univ := by
    ext p
    simp [pool]
    exact fun _ hx => le_of_mem_parts hx
  rw [← correct false _ _ _ le_rfl, he, card_univ]
  rfl

private lemma count_q (n : ℕ) : q n = dp true (n+n) n n := by
  have he : pool true n n = distincts n := by
    ext p
    simp [pool, distincts]
    exact fun _ _ hx => le_of_mem_parts hx
  rw [← correct true _ _ _ le_rfl, he]
  rfl

private lemma witness {n k : ℕ} (hk : k ∈ Icc 1 n)
    (hp : Nat.Prime (dp false (n+n) n n * dp true (k+k) k k *
      (dp false (k+k) k k - dp true (k+k) k k) + 1)) : 0 < a n := by
  apply card_pos.mpr
  refine ⟨k, mem_filter.mpr ⟨hk, ?_⟩⟩
  rwa [r, count_pt, count_q, count_pt]

theorem main : OMA.R_oeis_a238577_R2.H2 := by
  refine ⟨witness (k := 2) (by decide) ?_, witness (k := 3) (by decide) ?_,
    witness (k := 4) (by decide) ?_, witness (k := 13) (by decide) ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have h : dp false (20+20) 20 20 = 627 := by decide +kernel
    rw [h, show dp true (13+13) 13 13 = 18 by decide +kernel,
      show dp false (13+13) 13 13 = 101 by decide +kernel]
    norm_num

end OMA.P_oeis_a238577_R2_H2

theorem OMA.solution : OMA.R_oeis_a238577_R2.H2 := OMA.P_oeis_a238577_R2_H2.main
