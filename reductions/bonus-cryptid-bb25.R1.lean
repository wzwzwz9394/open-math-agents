import OMAStatements.S_bonus_cryptid_bb25

/-!
# Reduction `bonus-cryptid-bb25.R1`

We reduce the halting question for the biased 4/3-Collatz walk `advanceWalk` from its initial
configuration `(1287547464911049659, 10)` to a pure Option-free total map `walkStep` starting from
the mod-4 aligned checkpoint `(22863915909948835951, 16)`:

* `H1` (Unconditional 10-step prefix evaluation and Option-elimination criterion):
  (1) Ten iterations of `advanceWalk` advance `(1287547464911049659, 10)` without halting to the
      mod-4 aligned state `(22863915909948835951, 16)` (where `b = 16` is divisible by `4`).
  (2) For any starting pair `s : ℕ × ℕ` and any step `t : ℕ`, if the total map `walkStep^[t] s`
      reaches `b = 0` with `a % 3 ≠ 1`, then the partial absorbing walk `advanceWalk^[t + 1]`
      from `some s` equals `none` (either it already stopped earlier and stayed absorbed at `none`,
      or it tracked `walkStep` through step `t` and stops at step `t + 1`).
* `H2` (Option-free mod-4 stopping condition from the aligned checkpoint):
  Starting from `(22863915909948835951, 16)`, every non-halting step changes `b` by `+3` or `-1`
  (both congruent to `-1 mod 4`), so `(b + t) % 4 = 0` is invariant up to the first stop and `b`
  decreases by at most `1` per step; hence any first halt occurs at a step `4 * k` with `4 ≤ k`.
  `H2` asserts that such a `k ≥ 4` exists with `(walkStep^[4 * k] s10).2 = 0` and
  `(walkStep^[4 * k] s10).1 % 3 ≠ 1`.
-/

namespace OMA.R_bonus_cryptid_bb25_R1

/-- Unconditional 10-step prefix evaluation to the mod-4 aligned state `(22863915909948835951, 16)`
and universal Option-elimination stopping criterion for `advanceWalk` via the total map `walkStep`. -/
def H1 : Prop :=
  let walkStep : ℕ × ℕ → ℕ × ℕ := fun p =>
    let q := p.1 / 3
    if p.1 % 3 = 1 then (4 * q + 3, p.2 + 3)
    else if p.1 % 3 = 0 then (4 * q + 3, p.2 - 1)
    else (4 * q + 5, p.2 - 1)
  (OMA.S_bonus_cryptid_bb25.advanceWalk^[10]) (some (1287547464911049659, 10)) =
      some (22863915909948835951, 16) ∧
  (∀ s : ℕ × ℕ, ∀ t : ℕ,
    ((walkStep^[t]) s).2 = 0 → ((walkStep^[t]) s).1 % 3 ≠ 1 →
    (OMA.S_bonus_cryptid_bb25.advanceWalk^[t + 1]) (some s) = none)

/-- Option-free mod-4 stopping problem from the aligned checkpoint `(22863915909948835951, 16)`:
there exists `k ≥ 4` such that after `4 * k` iterations of the total map `walkStep`, the height
coordinate hits `0` with `a % 3 ≠ 1`. -/
def H2 : Prop :=
  let walkStep : ℕ × ℕ → ℕ × ℕ := fun p =>
    let q := p.1 / 3
    if p.1 % 3 = 1 then (4 * q + 3, p.2 + 3)
    else if p.1 % 3 = 0 then (4 * q + 3, p.2 - 1)
    else (4 * q + 5, p.2 - 1)
  ∃ k : ℕ, 4 ≤ k ∧
    ((walkStep^[4 * k]) (22863915909948835951, 16)).2 = 0 ∧
    ((walkStep^[4 * k]) (22863915909948835951, 16)).1 % 3 ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_bonus_cryptid_bb25.main := by
  rintro ⟨h10, hstop⟩ ⟨k, _, hb, ha⟩
  refine ⟨4 * k + 1 + 10, ?_⟩
  rw [Function.iterate_add_apply, h10]
  exact hstop (22863915909948835951, 16) (4 * k) hb ha

end OMA.R_bonus_cryptid_bb25_R1
