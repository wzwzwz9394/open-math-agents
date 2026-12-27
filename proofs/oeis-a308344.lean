import OMAStatements.S_oeis_a308344

-- A308344. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a308344.lean#L7-L19 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a308344.lean#L21-L31 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a308344.lean#L33-L68 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a308344.lean#L72-L88 (via LTS Wiki)
open OMA.S_oeis_a308344

-- The exceptional first pair (3,5) is followed by the image of the twin ranks.
private lemma key (n : ℕ) :
    Nat.nth IsLesserTwinPrime (n + 1) = 6 * Nat.nth IsTwinRank n - 1 := by
  have first : Nat.nth IsLesserTwinPrime 0 = 3 := by
    rw [Nat.nth_zero]
    refine IsLeast.csInf_eq ⟨⟨by decide, by decide⟩, ?_⟩
    rintro x ⟨a, b⟩
    have := a.two_le
    have := b.eq_two_or_odd
    omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [Nat.nth_eq_sInf IsLesserTwinPrime, Nat.nth_eq_sInf IsTwinRank]
  have hs : {x | IsLesserTwinPrime x ∧ ∀ k < n + 1, Nat.nth IsLesserTwinPrime k < x} =
      (fun m => 6 * m - 1) '' {m | IsTwinRank m ∧ ∀ k < n, Nat.nth IsTwinRank k < m} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      have h₀ := h 0 (by omega)
      rw [first] at h₀
      -- Neither prime is divisible by 3. Oddness then forces x ≡ 5 mod 6.
      have h₆ : x % 6 = 5 := by
        have := a.eq_two_or_odd
        have := a.dvd_iff_eq (by decide : 3 ≠ 1)
        have := b.dvd_iff_eq (by decide : 3 ≠ 1)
        have : x % 3 = 2 := by omega
        omega
      refine ⟨(x + 1) / 6, ⟨⟨by omega, ?_, ?_⟩, fun k hk => ?_⟩, by omega⟩
      · rwa [show 6 * ((x + 1) / 6) - 1 = x by omega]
      · rwa [show 6 * ((x + 1) / 6) + 1 = x + 2 by omega]
      · have := h (k + 1) (by omega)
        rw [ih k hk] at this
        omega
    · rintro ⟨m, ⟨⟨hm, a, b⟩, h⟩, rfl⟩
      refine ⟨⟨a, ?_⟩, fun k hk => ?_⟩
      · rwa [show 6 * m - 1 + 2 = 6 * m + 1 by omega]
      · cases k with
        | zero =>
          rw [first]
          omega
        | succ k =>
          rw [ih k (by omega)]
          have := h k (by omega)
          omega
  rw [hs]
  -- An empty tail gives zero on both sides. No infinitude assumption is needed.
  rcases Set.eq_empty_or_nonempty {m | IsTwinRank m ∧ ∀ k < n, Nat.nth IsTwinRank k < m} with h | h
  · simp [h]
  · rw [← Monotone.map_csInf (fun a b hab => by omega) h]

theorem OMA.solution : type_of% @OMA.S_oeis_a308344.main := by
  rintro (_ | n) hn
  · omega
  simp only [A001359, A002822, A000326, Nat.add_sub_cancel, key]
  cases Nat.nth IsTwinRank n with
  | zero => rfl
  | succ k =>
    rw [show 6 * (k + 1) - 1 = 6 * k + 5 by omega, show 3 * (k + 1) - 1 = 3 * k + 2 by omega,
      show (6 * k + 5) ^ 2 = 12 * ((k + 1) * (3 * k + 2)) + 1 by ring]
    omega
