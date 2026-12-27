import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/343100
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380152

/-!
# Diagonal collision-wedge induction two generations before a dyadic instant

Shows that for every `n > 5`, the filtered newborn set at `2^n - 2` contains at most the two
forced leading-diagonal points `(6*k - 2, 6*k - 4)` and `(6*k, 6*k - 6)` (`2^n = 4*k`), by proving
that no newborn in the triangle satisfies `x + y < 3 * 2^n - 6`:
1. `H1`: Single-tip sector comparison across the full cone `0 ≤ x + 2*y`, `y ≤ 2*x` up to `t ≤ 2^n`,
   excluding only the two collision apices at `t = 2^n` (shared verbatim with the horizontal branch).
2. `H2`: Base-scale check at `n = 6` (`t = 62`).
3. `H3`: Three-quarter-time occupancy agreement ahead of the diagonal collision apex (`3*2^m` vs `7*2^m`,
   shifted by `(6*2^m, 6*2^m)`).
4. `H4`: Absence of births at `8*2^m - 2` in the trailing diagonal region `x + y < 22*2^m - 6`.

From `H1` and diagonal reflection `gen_sw`, a five-step symmetry-conjugated cone chain bridges
both outer walls `2*x - y > 6*2^m` and `2*y - x > 6*2^m`, propagating `H3` forward across
`u ≤ 2^m - 2` to dyadic scale invariance on `22*2^m - 6 ≤ x + y`. Combining with `H2`, `H4`,
and the alternating leading-diagonal parity toggle yields `card ≤ 2`.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs mem_nbrs' mem_gen_succ knight_mem gen_sw)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1 (penultimate fastest speed)

/-- Single-tip sector copy across the full cone up to the dyadic instant, excluding the two collision apices at the endpoint. -/
def H1 : Prop :=
  ∀ n t : ℕ, 5 ≤ n → t ≤ 2^n → ∀ x y : ℤ,
    0 ≤ x + 2*y → y ≤ 2*x →
    (t < 2^n ∨ ((x, y) ≠ (2*(2:ℤ)^n, -(2:ℤ)^n) ∧ (x, y) ≠ ((2:ℤ)^n, 2*(2:ℤ)^n))) →
    ((x, y) ∈ gen t ↔ (x + 2*(2:ℤ)^n, y + (2:ℤ)^n) ∈ gen (2^n + t))

/-- Base-scale absence of non-leading births in the diagonal triangle at time 62. -/
def H2 : Prop :=
  ∀ x y : ℤ, 0 < y → y < x → x ≤ 2*y + 9 → 4*x - 2*y ≤ 212 → x + y < 186 →
    (x, y) ∉ gen 62 \ gen 61

/-- Three-quarter-time occupancy agreement ahead of the diagonal collision apex. -/
def H3 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ x y : ℤ, 7 * (2:ℤ)^m ≤ x + y →
    2*x - y ≤ 6 * (2:ℤ)^m + 10 → 2*y - x ≤ 6 * (2:ℤ)^m + 10 →
    ((x, y) ∈ gen (3 * 2^m) ↔ (x + 6 * (2:ℤ)^m, y + 6 * (2:ℤ)^m) ∈ gen (7 * 2^m))

/-- Absence of births two steps before the dyadic instant in the trailing diagonal region. -/
def H4 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ x y : ℤ, 0 < y → y < x → x ≤ 2*y + 9 →
    4*x - 2*y ≤ 24 * (2:ℤ)^m + 20 → x + y < 22 * (2:ℤ)^m - 6 →
    (x, y) ∉ gen (8 * 2^m - 2) \ gen (8 * 2^m - 3)

lemma birth_iff (t : ℕ) (p : ℤ × ℤ) :
    p ∈ gen (t + 1) ↔ p ∈ gen t ∨ ((nbrs p).filter (fun c => c ∈ gen t)).card = 1 := by
  rw [mem_gen_succ]
  constructor
  · exact fun h => h.imp_right fun g => g.2.2
  rintro (h | h)
  · exact Or.inl h
  by_cases old : p ∈ gen t
  · exact Or.inl old
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < ((nbrs p).filter (fun c => c ∈ gen t)).card by omega)
  obtain ⟨hn, hm⟩ := mem_filter.mp ha
  refine Or.inr ⟨⟨a, hm, ?_⟩, old, h⟩
  rw [mem_nbrs] at hn ⊢
  rw [← neg_sub a p]
  rcases (knight_mem _).mp hn with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

lemma shift_nbr (p q a : ℤ × ℤ) : q + a ∈ nbrs (p + a) ↔ q ∈ nbrs p := by
  simp only [mem_nbrs, add_sub_add_right_eq_sub]

lemma step_agree {a b : ℕ} {v p : ℤ × ℤ}
    (hp : p ∈ gen a ↔ p + v ∈ gen b)
    (hq : ∀ q ∈ nbrs p, (q ∈ gen a ↔ q + v ∈ gen b)) :
    p ∈ gen (a + 1) ↔ p + v ∈ gen (b + 1) := by
  rw [birth_iff, birth_iff, hp]
  apply or_congr_right
  have he : ((nbrs p).filter (fun q => q ∈ gen a)).card =
      ((nbrs (p + v)).filter (fun q => q ∈ gen b)).card := by
    apply Finset.card_bij' (fun q _ => q + v) (fun q _ => q - v)
    · intro q hmem
      obtain ⟨hn, hl⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr ⟨(shift_nbr p q v).mpr hn, (hq q hn).mp hl⟩
    · intro q hmem
      obtain ⟨hn, hl⟩ := Finset.mem_filter.mp hmem
      have hq' : q - v ∈ nbrs p := (shift_nbr p (q - v) v).mp (by simpa using hn)
      exact Finset.mem_filter.mpr ⟨hq', (hq (q - v) hq').mpr (by simpa using hl)⟩
    · intros; simp
    · intros; simp
  rw [he]

lemma diag_bridge_right (copy : H1) (m u : ℕ) (hm : 4 ≤ m) (hu : u < 2^m)
    (x y : ℤ) (hsum : 7 * (2:ℤ)^m ≤ x + y)
    (hlo : 6 * (2:ℤ)^m ≤ 2*x - y) (hhi : 2*x - y ≤ 6 * (2:ℤ)^m + 15) :
    (x, y) ∈ gen (3 * 2^m + u) ↔ (x + 6 * (2:ℤ)^m, y + 6 * (2:ℤ)^m) ∈ gen (7 * 2^m + u) := by
  have hm1 : 5 ≤ m + 1 := by omega
  have hm2 : 5 ≤ m + 2 := by omega
  have hpow : 16 ≤ (2:ℤ)^m :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hm
  have hp1 : (2:ℤ)^(m+1) = 2 * (2:ℤ)^m := by rw [pow_succ]; ring
  have hp2 : (2:ℤ)^(m+2) = 4 * (2:ℤ)^m := by rw [pow_succ, pow_succ]; ring
  have hn1 : 2^(m+1) = 2 * 2^m := by rw [pow_succ]; ring
  have hn2 : 2^(m+2) = 4 * 2^m := by rw [pow_succ, pow_succ]; ring
  have a1 := copy (m+1) (2^m + u) hm1 (by omega) (x - 4 * (2:ℤ)^m) (y - 2 * (2:ℤ)^m)
    (by omega) (by omega) (Or.inl (by omega))
  have a2 := gen_sw (2^m + u) (x - 4 * (2:ℤ)^m) (y - 2 * (2:ℤ)^m)
  have a3 := copy (m+1) (2^m + u) hm1 (by omega) (y - 2 * (2:ℤ)^m) (x - 4 * (2:ℤ)^m)
    (by omega) (by omega) (Or.inl (by omega))
  have a4 := gen_sw (3 * 2^m + u) (y + 2 * (2:ℤ)^m) (x - 2 * (2:ℤ)^m)
  have a5 := copy (m+2) (3 * 2^m + u) hm2 (by omega) (x - 2 * (2:ℤ)^m) (y + 2 * (2:ℤ)^m)
    (by omega) (by omega) (Or.inl (by omega))
  rw [show (x - 4 * (2:ℤ)^m + 2 * (2:ℤ)^(m+1), y - 2 * (2:ℤ)^m + (2:ℤ)^(m+1)) = (x, y) by
        apply Prod.ext <;> simp only [hp1] <;> ring,
      show 2^(m+1) + (2^m + u) = 3 * 2^m + u by omega] at a1
  rw [show (y - 2 * (2:ℤ)^m + 2 * (2:ℤ)^(m+1), x - 4 * (2:ℤ)^m + (2:ℤ)^(m+1)) =
        (y + 2 * (2:ℤ)^m, x - 2 * (2:ℤ)^m) by apply Prod.ext <;> simp only [hp1] <;> ring,
      show 2^(m+1) + (2^m + u) = 3 * 2^m + u by omega] at a3
  rw [show (x - 2 * (2:ℤ)^m + 2 * (2:ℤ)^(m+2), y + 2 * (2:ℤ)^m + (2:ℤ)^(m+2)) =
        (x + 6 * (2:ℤ)^m, y + 6 * (2:ℤ)^m) by apply Prod.ext <;> simp only [hp2] <;> ring,
      show 2^(m+2) + (3 * 2^m + u) = 7 * 2^m + u by omega] at a5
  exact a1.symm.trans (a2.symm.trans (a3.trans (a4.symm.trans a5)))

lemma diag_cone (copy : H1) (init : H3) (m u : ℕ) (hm : 4 ≤ m) (hu : u ≤ 2^m)
    (x y : ℤ) (hsum : 7 * (2:ℤ)^m + 3 * (u:ℤ) ≤ x + y)
    (hw1 : 2*x - y ≤ 6 * (2:ℤ)^m + 10) (hw2 : 2*y - x ≤ 6 * (2:ℤ)^m + 10) :
    (x, y) ∈ gen (3 * 2^m + u) ↔ (x + 6 * (2:ℤ)^m, y + 6 * (2:ℤ)^m) ∈ gen (7 * 2^m + u) := by
  induction u generalizing x y with
  | zero =>
    simpa using init m hm x y (by simpa using hsum) hw1 hw2
  | succ u ih =>
    push_cast at hsum
    have hstep := step_agree (a := 3 * 2^m + u) (b := 7 * 2^m + u)
      (v := (6 * (2:ℤ)^m, 6 * (2:ℤ)^m)) (p := (x, y))
      (by simpa [Prod.mk_add_mk] using ih (by omega) x y (by omega) hw1 hw2)
      (by
        rintro ⟨qx, qy⟩ hq
        have hd : x + y - 3 ≤ qx + qy ∧ 2*qx - qy ≤ 2*x - y + 5 ∧ 2*qy - qx ≤ 2*y - x + 5 := by
          rw [mem_nbrs'] at hq
          dsimp only at hq
          rcases hq with h | h | h | h | h | h | h | h <;> omega
        by_cases h1 : 6 * (2:ℤ)^m + 10 < 2*qx - qy
        · simpa [Prod.mk_add_mk] using diag_bridge_right copy m u hm (by omega) qx qy
            (by omega) (by omega) (by omega)
        · by_cases h2 : 6 * (2:ℤ)^m + 10 < 2*qy - qx
          · have hsw := diag_bridge_right copy m u hm (by omega) qy qx
              (by omega) (by omega) (by omega)
            rw [gen_sw (3 * 2^m + u) qx qy,
                gen_sw (7 * 2^m + u) (qx + 6 * (2:ℤ)^m) (qy + 6 * (2:ℤ)^m)] at hsw
            simpa [Prod.mk_add_mk] using hsw
          · simpa [Prod.mk_add_mk] using ih (by omega) qx qy (by omega) (by omega) (by omega))
    simpa [Prod.mk_add_mk, Nat.add_assoc] using hstep

lemma nonleading_empty (copy : H1) (base62 : H2) (init : H3) (trail : H4)
    (n : ℕ) (hn : 6 ≤ n) (x y : ℤ) (hy : 0 < y) (hxy : y < x)
    (hw1 : x ≤ 2*y + 9) (hw2 : 4*x - 2*y ≤ 3 * (2:ℤ)^n + 20)
    (hbehind : x + y < 3 * (2:ℤ)^n - 6) :
    (x, y) ∉ gen (2^n - 2) \ gen (2^n - 3) := by
  induction n, hn using Nat.le_induction generalizing x y with
  | base =>
    exact base62 x y hy hxy hw1 (by norm_num at hw2; omega)
      (by norm_num at hbehind; omega)
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm : 4 ≤ m := by omega
    have hpow : 16 ≤ (2:ℤ)^m :=
      pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hm
    have hpos : 4 ≤ (2:ℕ)^m :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m)
    have hp2 : (2:ℤ)^(m+2) = 4 * (2:ℤ)^m := by rw [pow_succ, pow_succ]; ring
    have hp3 : (2:ℤ)^(m+2+1) = 8 * (2:ℤ)^m := by rw [pow_succ, pow_succ, pow_succ]; ring
    have hn2 : 2^(m+2) = 4 * 2^m := by rw [pow_succ, pow_succ]; ring
    have hn3 : 2^(m+2+1) = 8 * 2^m := by rw [pow_succ, pow_succ, pow_succ]; ring
    rw [hp3] at hw2 hbehind
    by_cases htrail : x + y < 22 * (2:ℤ)^m - 6
    · rw [hn3]
      exact trail m hm x y hy hxy hw1 (by omega) htrail
    · have hcast2 : ((2^m - 2 : ℕ) : ℤ) = (2:ℤ)^m - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hcast3 : ((2^m - 3 : ℕ) : ℤ) = (2:ℤ)^m - 3 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have ha := diag_cone copy init m (2^m - 2) hm (by omega)
        (x - 6 * (2:ℤ)^m) (y - 6 * (2:ℤ)^m)
        (by rw [hcast2]; omega) (by omega) (by omega)
      have hb := diag_cone copy init m (2^m - 3) hm (by omega)
        (x - 6 * (2:ℤ)^m) (y - 6 * (2:ℤ)^m)
        (by rw [hcast3]; omega) (by omega) (by omega)
      rw [show (x - 6 * (2:ℤ)^m + 6 * (2:ℤ)^m, y - 6 * (2:ℤ)^m + 6 * (2:ℤ)^m) = (x, y) by
            apply Prod.ext <;> ring,
          show 3 * 2^m + (2^m - 2) = 2^(m+2) - 2 by omega,
          show 7 * 2^m + (2^m - 2) = 2^(m+2+1) - 2 by omega] at ha
      rw [show (x - 6 * (2:ℤ)^m + 6 * (2:ℤ)^m, y - 6 * (2:ℤ)^m + 6 * (2:ℤ)^m) = (x, y) by
            apply Prod.ext <;> ring,
          show 3 * 2^m + (2^m - 3) = 2^(m+2) - 3 by omega,
          show 7 * 2^m + (2^m - 3) = 2^(m+2+1) - 3 by omega] at hb
      intro hit
      rw [mem_sdiff, ← ha, ← hb, ← mem_sdiff] at hit
      exact ih (x - 6 * (2:ℤ)^m) (y - 6 * (2:ℤ)^m)
        (by omega) (by omega) (by omega)
        (by rw [hp2]; omega) (by rw [hp2]; omega) hit

lemma odd_leading_off (n k i : ℕ) (hk : 2^n = 4 * k) (hbig : 8 ≤ k) (hi : i ≤ k + 1) :
    let m := 2^n - 2
    ((m:ℤ) + 2*(i:ℤ) + 1, 2*(m:ℤ) - 2*(i:ℤ) - 1) ∉ gen m := by
  dsimp only
  let m := 2^n - 2
  have hm : m + 2 = 2^n := by unfold m; omega
  have hm1 : (m + 1) + 1 = 2^n := by omega
  have hmZ : (m : ℤ) = 4 * (k : ℤ) - 2 := by unfold m; omega
  have hm1Z : ((m + 1 : ℕ) : ℤ) = 4 * (k : ℤ) - 1 := by push_cast; omega
  have ha := OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.alternating
    n m hm i (by omega)
  have hp := penultimate n (m + 1) hm1 ((m:ℤ) + 2*(i:ℤ) + 2)
    (by omega) (by omega)
  have hf := (fastest m ((m:ℤ) + 2*(i:ℤ) + 2)).mp hp
  rw [show (m:ℤ) + 2*(i:ℤ) + 2 - 1 = (m:ℤ) + 2*(i:ℤ) + 1 by ring,
      show (m:ℤ) + 2*(i:ℤ) + 2 - 2 = (m:ℤ) + 2*(i:ℤ) by ring,
      show 3*(m:ℤ) - ((m:ℤ) + 2*(i:ℤ) + 1) = 2*(m:ℤ) - 2*(i:ℤ) - 1 by ring,
      show 3*(m:ℤ) - ((m:ℤ) + 2*(i:ℤ)) = 2*(m:ℤ) - 2*(i:ℤ) by ring] at hf
  exact fun h => hf (iff_of_true h ha)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  let k := 2^(n - 2)
  have hk : 2^n = 4 * k := by
    rw [show 4 * k = 2^2 * 2^(n - 2) from rfl, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hbig : 8 ≤ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ n - 2)
  have hkZ : (2:ℤ)^n = 4 * (k:ℤ) := by exact_mod_cast hk
  let A : ℤ × ℤ := (6*(k:ℤ) - 2, 6*(k:ℤ) - 4)
  let B : ℤ × ℤ := (6*(k:ℤ), 6*(k:ℤ) - 6)
  have hsub : ((gen (2^n - 2) \ gen (2^n - 3)).filter (fun p =>
      0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 2*p.2 + 9 ∧ 4*p.1 - 2*p.2 ≤ 3*(2:ℤ)^n + 20)) ⊆
      ({A, B} : Finset (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ hmem
    obtain ⟨hb, hy, hxy, hw1, hw2⟩ := mem_filter.mp hmem
    dsimp only at hy hxy hw1 hw2
    by_cases hlt : x + y < 3 * (2:ℤ)^n - 6
    · exact (nonleading_empty h1 h2 h3 h4 n (by omega) x y hy hxy hw1 hw2 hlt hb).elim
    have hsp := (speed (2^n - 2) (x, y) (mem_sdiff.mp hb).1).2.1
    dsimp only at hsp
    have hcast : ((2^n - 2 : ℕ) : ℤ) = (2:ℤ)^n - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hcast] at hsp
    have hsum : x + y = 12 * (k:ℤ) - 6 := by omega
    have hxr : 6*(k:ℤ) - 2 ≤ x ∧ x ≤ 6*(k:ℤ) + 1 := by omega
    have hmZ : ((2^n - 2 : ℕ) : ℤ) = 4*(k:ℤ) - 2 := by omega
    by_cases hx1 : x = 6*(k:ℤ) - 2
    · have hy1 : y = 6*(k:ℤ) - 4 := by omega
      rw [mem_insert, mem_singleton]
      exact Or.inl (Prod.ext hx1 hy1)
    by_cases hx2 : x = 6*(k:ℤ) - 1
    · exfalso
      have hy2 : y = 6*(k:ℤ) - 5 := by omega
      have hoff := odd_leading_off n k k hk hbig (by omega)
      dsimp only at hoff
      rw [show (↑(2^n - 2 : ℕ) : ℤ) + 2*(k:ℤ) + 1 = x by omega,
          show 2*(↑(2^n - 2 : ℕ) : ℤ) - 2*(k:ℤ) - 1 = y by omega] at hoff
      exact hoff (mem_sdiff.mp hb).1
    by_cases hx3 : x = 6*(k:ℤ)
    · have hy3 : y = 6*(k:ℤ) - 6 := by omega
      rw [mem_insert, mem_singleton]
      exact Or.inr (Prod.ext hx3 hy3)
    · exfalso
      have hx4 : x = 6*(k:ℤ) + 1 := by omega
      have hy4 : y = 6*(k:ℤ) - 7 := by omega
      have hoff := odd_leading_off n k (k + 1) hk hbig le_rfl
      dsimp only at hoff
      push_cast at hoff
      rw [show (↑(2^n - 2 : ℕ) : ℤ) + 2*((k:ℤ) + 1) + 1 = x by omega,
          show 2*(↑(2^n - 2 : ℕ) : ℤ) - 2*((k:ℤ) + 1) - 1 = y by omega] at hoff
      exact hoff (mem_sdiff.mp hb).1
  calc ((gen (2^n - 2) \ gen (2^n - 3)).filter (fun p =>
      0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 2*p.2 + 9 ∧ 4*p.1 - 2*p.2 ≤ 3*(2:ℤ)^n + 20)).card
    _ ≤ ({A, B} : Finset (ℤ × ℤ)).card := card_le_card hsub
    _ ≤ ({B} : Finset (ℤ × ℤ)).card + 1 := card_insert_le A {B}
    _ = 2 := by simp

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
