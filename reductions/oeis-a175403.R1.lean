import OMAStatements.S_oeis_a175403

/-!
# Reduction oeis-a175403.R1 (finiteness of A175403)

One step of the map is a left-folded power tower of the decimal digits, so
`step r = D₁ ^ (D₂ * D₃ * ⋯ * D_k)` with `D₁` the leading digit (`foldl_pow`). In particular, if a
non-leading digit is `0`, the next value is `1`.

The hypotheses are the zeroless-power conjectures for the bases 2, 3, 5, 6 and 7: every power `b ^ e`
with `e ≥ 87` has a decimal digit `0`. The last zeroless powers are `2 ^ 86`, `3 ^ 68`, `5 ^ 58`,
`6 ^ 44` and `7 ^ 35` (checked for all `e < 6000`). The bases 4, 8 and 9 follow from 2 and 3.

Under them, every `m ≥ 10` has `step m = D ^ P` with `D ≤ 9`:
* If `P ≥ 87`, then `D ^ P` has a digit `0`, so the value after it is `1` (`bounded_big`).
* If `P < 87`, a kernel computation over `b ≤ 9, e < 87` shows that `b ^ e` needs at most 3 more
  steps (`chk_sound` and the table in `main`). The checker never evaluates a power with exponent
  `≥ 87`.

So every iteration count is at most 4, as the OEIS entry expects (a(4) is the last term).

Reduction files allow no `def` besides the hypotheses. So the digit helper `lp` (leading digit,
product of the other digits) and the checker `chk` are arguments with their defining equations, and
`main` builds them from `Nat.rec`.
-/

namespace OMA.R_oeis_a175403_R1

open OMA.S_oeis_a175403

/-- Every power `2 ^ e` with `e ≥ 87` has a decimal digit `0` (`2 ^ 86` is the last zeroless power
of 2). -/
def H1 : Prop := ∀ e : ℕ, 87 ≤ e → 0 ∈ Nat.digits 10 (2 ^ e)

/-- Every power `3 ^ e` with `e ≥ 87` has a decimal digit `0` (the last zeroless power of 3 is
`3 ^ 68`). -/
def H2 : Prop := ∀ e : ℕ, 87 ≤ e → 0 ∈ Nat.digits 10 (3 ^ e)

/-- Every power `5 ^ e` with `e ≥ 87` has a decimal digit `0` (the last zeroless power of 5 is
`5 ^ 58`). -/
def H3 : Prop := ∀ e : ℕ, 87 ≤ e → 0 ∈ Nat.digits 10 (5 ^ e)

/-- Every power `6 ^ e` and `7 ^ e` with `e ≥ 87` has a decimal digit `0` (the last zeroless powers
are `6 ^ 44` and `7 ^ 35`). -/
def H4 : Prop := ∀ e : ℕ, 87 ≤ e → 0 ∈ Nat.digits 10 (6 ^ e) ∧ 0 ∈ Nat.digits 10 (7 ^ e)

lemma bounded_mono {r k k' : ℕ} (h : ∀ n, Needs r n → n ≤ k) (hk : k ≤ k') :
    ∀ n, Needs r n → n ≤ k' :=
  fun n hn => (h n hn).trans hk

lemma bounded_of_lt {r : ℕ} (h : r < 10) (k : ℕ) : ∀ n, Needs r n → n ≤ k := by
  intro n hn
  rcases n with _ | n
  · exact Nat.zero_le _
  · have := hn.2 0 (Nat.succ_pos n)
    simp only [Function.iterate_zero, id_eq] at this
    omega

lemma bounded_step {r k : ℕ} (h : ∀ n, Needs (step r) n → n ≤ k) :
    ∀ n, Needs r n → n ≤ k + 1 := by
  intro n hn
  rcases n with _ | n
  · exact Nat.zero_le _
  · have hn' : Needs (step r) n := by
      refine ⟨?_, fun j hj => ?_⟩
      · have := hn.1
        rwa [Function.iterate_succ_apply] at this
      · have := hn.2 (j + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this
    exact Nat.succ_le_succ (h n hn')

lemma foldl_pow (l : List ℕ) (d : ℕ) : l.foldl (fun acc x => acc ^ x) d = d ^ l.prod := by
  induction l generalizing d with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih, pow_mul]

lemma lp_spec (lp : ℕ → ℕ → ℕ × ℕ) (hlp0 : ∀ n, lp 0 n = (n, 1))
    (hlpS : ∀ f n, lp (f + 1) n =
      if n < 10 then (n, 1) else ((lp f (n / 10)).1, (lp f (n / 10)).2 * (n % 10))) :
    ∀ (f n : ℕ), 0 < n → n < 10 ^ f →
      ∃ ds : List ℕ, (Nat.digits 10 n).reverse = (lp f n).1 :: ds ∧ ds.prod = (lp f n).2 ∧
        0 < (lp f n).1 ∧ (lp f n).1 < 10
  | 0, n, h0, hf => by simp at hf; omega
  | f + 1, n, h0, hf => by
    by_cases h10 : n < 10
    · refine ⟨[], ?_, ?_, ?_, ?_⟩
      · simp [hlpS, h10, Nat.digits_of_lt 10 n (by omega) h10]
      · simp [hlpS, h10]
      · simp only [hlpS, h10, if_true]; omega
      · simp [hlpS, h10]
    · have h1 : 0 < n / 10 := by omega
      have h2 : n / 10 < 10 ^ f := by
        rw [pow_succ] at hf
        omega
      obtain ⟨ds, hds, hp, hpos, hlt⟩ := lp_spec lp hlp0 hlpS f (n / 10) h1 h2
      refine ⟨ds ++ [n % 10], ?_, ?_, ?_, ?_⟩
      · rw [Nat.digits_def' (by norm_num) h0]
        simp [hlpS, h10, hds]
      · simp [hlpS, h10, hp]
      · simpa [hlpS, h10] using hpos
      · simpa [hlpS, h10] using hlt

lemma step_eq (lp : ℕ → ℕ → ℕ × ℕ) (hlp0 : ∀ n, lp 0 n = (n, 1))
    (hlpS : ∀ f n, lp (f + 1) n =
      if n < 10 then (n, 1) else ((lp f (n / 10)).1, (lp f (n / 10)).2 * (n % 10)))
    {f n : ℕ} (h0 : 0 < n) (hf : n < 10 ^ f) : step n = (lp f n).1 ^ (lp f n).2 := by
  obtain ⟨ds, hds, hp, -, -⟩ := lp_spec lp hlp0 hlpS f n h0 hf
  simp only [step, hds, foldPow, foldl_pow, hp]

lemma lt_ten_pow_succ (n : ℕ) : n < 10 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

lemma step_eq_one_of_zero (lp : ℕ → ℕ → ℕ × ℕ) (hlp0 : ∀ n, lp 0 n = (n, 1))
    (hlpS : ∀ f n, lp (f + 1) n =
      if n < 10 then (n, 1) else ((lp f (n / 10)).1, (lp f (n / 10)).2 * (n % 10)))
    {n : ℕ} (h10 : 10 ≤ n) (hz : 0 ∈ Nat.digits 10 n) : step n = 1 := by
  obtain ⟨ds, hds, hp, hpos, -⟩ := lp_spec lp hlp0 hlpS (n + 1) n (by omega) (lt_ten_pow_succ n)
  have hz' : 0 ∈ (lp (n + 1) n).1 :: ds := by
    rw [← hds]
    exact List.mem_reverse.2 hz
  have hds0 : 0 ∈ ds := by
    rcases List.mem_cons.1 hz' with h | h
    · omega
    · exact h
  rw [step_eq lp hlp0 hlpS (f := n + 1) (by omega) (lt_ten_pow_succ n), ← hp,
    List.prod_eq_zero hds0, pow_zero]

lemma zero_digit (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) {b e : ℕ} (hb2 : 2 ≤ b) (hb9 : b ≤ 9)
    (he : 87 ≤ e) : 0 ∈ Nat.digits 10 (b ^ e) := by
  interval_cases b
  · exact h1 e he
  · exact h2 e he
  · rw [show (4 : ℕ) ^ e = 2 ^ (2 * e) by rw [pow_mul]; norm_num]
    exact h1 _ (by omega)
  · exact h3 e he
  · exact (h4 e he).1
  · exact (h4 e he).2
  · rw [show (8 : ℕ) ^ e = 2 ^ (3 * e) by rw [pow_mul]; norm_num]
    exact h1 _ (by omega)
  · rw [show (9 : ℕ) ^ e = 3 ^ (2 * e) by rw [pow_mul]; norm_num]
    exact h2 _ (by omega)

lemma bounded_big (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (lp : ℕ → ℕ → ℕ × ℕ)
    (hlp0 : ∀ n, lp 0 n = (n, 1))
    (hlpS : ∀ f n, lp (f + 1) n =
      if n < 10 then (n, 1) else ((lp f (n / 10)).1, (lp f (n / 10)).2 * (n % 10)))
    {b e : ℕ} (hb : b ≤ 9) (he : 87 ≤ e) : ∀ n, Needs (b ^ e) n → n ≤ 1 := by
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · apply bounded_of_lt
    calc b ^ e ≤ 1 ^ e := Nat.pow_le_pow_left (by omega) e
      _ < 10 := by norm_num
  · have hge : 10 ≤ b ^ e :=
      calc 10 ≤ 2 ^ 87 := by norm_num
        _ ≤ b ^ 87 := Nat.pow_le_pow_left hb2 87
        _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
    apply bounded_step
    rw [step_eq_one_of_zero lp hlp0 hlpS hge (zero_digit h1 h2 h3 h4 hb2 hb he)]
    exact bounded_of_lt (by norm_num) 0

/-- Soundness of the checker: `chk k b e = true` certifies, under H1-H4, that `b ^ e` needs at most
`k` steps. The recursive call is made only for exponents below 87. -/
lemma chk_sound (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (lp : ℕ → ℕ → ℕ × ℕ)
    (hlp0 : ∀ n, lp 0 n = (n, 1))
    (hlpS : ∀ f n, lp (f + 1) n =
      if n < 10 then (n, 1) else ((lp f (n / 10)).1, (lp f (n / 10)).2 * (n % 10)))
    (chk : ℕ → ℕ → ℕ → Bool) (hchk0 : ∀ b e, chk 0 b e = decide (b ^ e < 10))
    (hchkS : ∀ k b e, chk (k + 1) b e =
      (decide (b ^ e < 10) ||
        (decide (0 < b ^ e) && decide (b ^ e < 10 ^ 100) &&
          (decide ((lp 100 (b ^ e)).1 ≤ 1) || decide ((lp 100 (b ^ e)).2 = 0) ||
            (decide (87 ≤ (lp 100 (b ^ e)).2) && decide (1 ≤ k) &&
              decide ((lp 100 (b ^ e)).1 ≤ 9)) ||
            (decide ((lp 100 (b ^ e)).2 < 87) &&
              chk k (lp 100 (b ^ e)).1 (lp 100 (b ^ e)).2))))) :
    ∀ (k b e : ℕ), chk k b e = true → ∀ n, Needs (b ^ e) n → n ≤ k
  | 0, b, e, h => by
    rw [hchk0, decide_eq_true_eq] at h
    exact bounded_of_lt h 0
  | k + 1, b, e, h => by
    rw [hchkS] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨hpos, hf⟩, h⟩
    · exact bounded_of_lt h _
    · apply bounded_step
      rw [step_eq lp hlp0 hlpS hpos hf]
      rcases h with ((h | h) | ⟨⟨h87, hk⟩, h9⟩) | ⟨-, hc⟩
      · apply bounded_of_lt
        calc (lp 100 (b ^ e)).1 ^ (lp 100 (b ^ e)).2 ≤ 1 ^ (lp 100 (b ^ e)).2 :=
              Nat.pow_le_pow_left h _
          _ < 10 := by norm_num
      · rw [h, pow_zero]
        exact bounded_of_lt (by norm_num) _
      · exact bounded_mono (bounded_big h1 h2 h3 h4 lp hlp0 hlpS h9 h87) hk
      · exact chk_sound h1 h2 h3 h4 lp hlp0 hlpS chk hchk0 hchkS k _ _ hc

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a175403.main := by
  intro h1 h2 h3 h4
  obtain ⟨lp, hlp⟩ : ∃ lp : ℕ → ℕ → ℕ × ℕ, lp = fun f => Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
      (fun n => (n, 1))
      (fun _ ih n => if n < 10 then (n, 1) else ((ih (n / 10)).1, (ih (n / 10)).2 * (n % 10))) f :=
    ⟨_, rfl⟩
  have hlp0 : ∀ n, lp 0 n = (n, 1) := by
    subst hlp
    intro n
    rfl
  have hlpS : ∀ f n, lp (f + 1) n =
      if n < 10 then (n, 1) else ((lp f (n / 10)).1, (lp f (n / 10)).2 * (n % 10)) := by
    subst hlp
    intro f n
    rfl
  obtain ⟨chk, hchk⟩ : ∃ chk : ℕ → ℕ → ℕ → Bool, chk = fun k =>
      Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun b e => decide (b ^ e < 10))
        (fun k ih b e =>
          (decide (b ^ e < 10) ||
            (decide (0 < b ^ e) && decide (b ^ e < 10 ^ 100) &&
              (decide ((lp 100 (b ^ e)).1 ≤ 1) || decide ((lp 100 (b ^ e)).2 = 0) ||
                (decide (87 ≤ (lp 100 (b ^ e)).2) && decide (1 ≤ k) &&
                  decide ((lp 100 (b ^ e)).1 ≤ 9)) ||
                (decide ((lp 100 (b ^ e)).2 < 87) &&
                  ih (lp 100 (b ^ e)).1 (lp 100 (b ^ e)).2))))) k :=
    ⟨_, rfl⟩
  have hchk0 : ∀ b e, chk 0 b e = decide (b ^ e < 10) := by
    subst hchk
    intro b e
    rfl
  have hchkS : ∀ k b e, chk (k + 1) b e =
      (decide (b ^ e < 10) ||
        (decide (0 < b ^ e) && decide (b ^ e < 10 ^ 100) &&
          (decide ((lp 100 (b ^ e)).1 ≤ 1) || decide ((lp 100 (b ^ e)).2 = 0) ||
            (decide (87 ≤ (lp 100 (b ^ e)).2) && decide (1 ≤ k) &&
              decide ((lp 100 (b ^ e)).1 ≤ 9)) ||
            (decide ((lp 100 (b ^ e)).2 < 87) &&
              chk k (lp 100 (b ^ e)).1 (lp 100 (b ^ e)).2)))) := by
    subst hchk
    intro k b e
    rfl
  have htab : (List.range 10).all (fun b => (List.range 87).all (fun e => chk 3 b e)) = true := by
    clear hchk0 hchkS hlp0 hlpS
    subst hchk
    subst hlp
    decide +kernel
  have hpow : ∀ b e : ℕ, b ≤ 9 → ∀ n, Needs (b ^ e) n → n ≤ 3 := by
    intro b e hb
    rcases Nat.lt_or_ge e 87 with he | he
    · have hc : chk 3 b e = true := by
        simp only [List.all_eq_true, List.mem_range] at htab
        exact htab b (by omega) e he
      exact chk_sound h1 h2 h3 h4 lp hlp0 hlpS chk hchk0 hchkS 3 b e hc
    · exact bounded_mono (bounded_big h1 h2 h3 h4 lp hlp0 hlpS hb he) (by norm_num)
  have hall : ∀ m n, Needs m n → n ≤ 4 := by
    intro m
    rcases Nat.lt_or_ge m 10 with hm | hm
    · exact bounded_of_lt hm 4
    · apply bounded_step
      obtain ⟨ds, -, -, -, hlt⟩ :=
        lp_spec lp hlp0 hlpS (m + 1) m (by omega) (lt_ten_pow_succ m)
      rw [step_eq lp hlp0 hlpS (by omega) (lt_ten_pow_succ m)]
      exact hpow _ _ (by omega)
  refine (Set.finite_le_nat 4).subset ?_
  rintro n ⟨m, hm⟩
  exact hall m n hm

end OMA.R_oeis_a175403_R1
