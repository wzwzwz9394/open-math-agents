import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/343100
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379611

/-!
# Dyadic collision-wedge induction and removal of the low-height guard

Decomposes the remaining horizontal sector hypothesis into four self-contained statements:
1. `H1`: Single-tip sector comparison across the full cone `0 ≤ x + 2*y`, `y ≤ 2*x` up to `t ≤ 2^n`,
   excluding only the two head-on collision apices `(2*2^n, -2^n)` and `(2^n, 2*2^n)` at `t = 2^n`.
2. `H2`: Finite dyadic frontier checks at `t = 32` and `t = 64`.
3. `H3`: Three-quarter-time occupancy agreement ahead of the horizontal collision apex (`3*2^m` vs `7*2^m`).
4. `H4`: Absence of dyadic-instant births in the trailing half `d > 2^m` of the horizontal collision wedge.

From `H1` and `H2.1`, low heights `y ≤ 10` with `d ≤ 2*y` fold across the horizontal axis into the
upper sector and descend to `t = 32`. From `H1`, a five-step symmetry-conjugated cone chain bridges
both outer collision walls `x ± 2*y = 8*2^m`, allowing `H3` to propagate forward across `u ≤ 2^m`
to dyadic scale invariance on `8 ≤ d ≤ 2^m`. Combining with `H2.2` and `H4` closes the target by
induction on `n ≥ 6`.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs mem_nbrs' mem_gen_succ knight_mem gen_ny)

/-- Single-tip sector copy across the full cone up to the dyadic instant, excluding the two collision apices at the endpoint. -/
def H1 : Prop :=
  ∀ n t : ℕ, 5 ≤ n → t ≤ 2^n → ∀ x y : ℤ,
    0 ≤ x + 2*y → y ≤ 2*x →
    (t < 2^n ∨ ((x, y) ≠ (2*(2:ℤ)^n, -(2:ℤ)^n) ∧ (x, y) ≠ ((2:ℤ)^n, 2*(2:ℤ)^n))) →
    ((x, y) ∈ gen t ↔ (x + 2*(2:ℤ)^n, y + (2:ℤ)^n) ∈ gen (2^n + t))

/-- Finite dyadic frontier checks at times 32 and 64. -/
def H2 : Prop :=
  (∀ x y : ℤ, 0 < y → 2*y ≤ x → x ≤ 56 → (x, y) ∉ gen 32 \ gen 31) ∧
  (∀ d y : ℤ, 8 ≤ d → 0 < y → 2*y < d → 2*y + d ≤ 128 →
    (128 - d, y) ∉ gen 64 \ gen 63)

/-- Three-quarter-time occupancy agreement ahead of the horizontal collision apex. -/
def H3 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ x y : ℤ, 5 * (2:ℤ)^m ≤ x → x + 2 * |y| ≤ 8 * (2:ℤ)^m →
    ((x, y) ∈ gen (3 * 2^m) ↔ (x + 8 * (2:ℤ)^m, y) ∈ gen (7 * 2^m))

/-- Absence of dyadic-instant births in the trailing half of the horizontal collision wedge. -/
def H4 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ d y : ℤ, (2:ℤ)^m < d → 0 < y → 2*y < d →
    2*y + d ≤ 16 * (2:ℤ)^m → (d + y) % 2 = 0 →
    (16 * (2:ℤ)^m - d, y) ∉ gen (8 * 2^m) \ gen (8 * 2^m - 1)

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

lemma upper_strip (copy : H1)
    (base32 : ∀ x y : ℤ, 0 < y → 2*y ≤ x → x ≤ 56 → (x, y) ∉ gen 32 \ gen 31)
    (k : ℕ) (hk : 5 ≤ k) (d y : ℤ) (hd : 8 ≤ d) (hy : 0 < y) (hy10 : y ≤ 10) (hdy : d ≤ 2*y) :
    (2 * (2:ℤ)^k - d, (2:ℤ)^k - y) ∉ gen (2^k) \ gen (2^k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact base32 (2 * (2:ℤ)^5 - d) ((2:ℤ)^5 - y) (by norm_num; omega)
      (by norm_num; omega) (by norm_num; omega)
  | succ k hk ih =>
    have hpow : 32 ≤ (2:ℤ)^k :=
      pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hk
    have hpos : 0 < (2:ℕ)^k := by positivity
    have ha := copy k (2^k) hk le_rfl (2 * (2:ℤ)^k - d) ((2:ℤ)^k - y)
      (by omega) (by omega)
      (Or.inr ⟨fun h => by have := congrArg Prod.fst h; dsimp at this; omega,
               fun h => by have := congrArg Prod.snd h; dsimp at this; omega⟩)
    have hb := copy k (2^k - 1) hk (by omega) (2 * (2:ℤ)^k - d) ((2:ℤ)^k - y)
      (by omega) (by omega) (Or.inl (by omega))
    have hpt : (2 * (2:ℤ)^k - d + 2 * (2:ℤ)^k, (2:ℤ)^k - y + (2:ℤ)^k) =
        (2 * (2:ℤ)^(k+1) - d, (2:ℤ)^(k+1) - y) := by
      apply Prod.ext <;> simp only [pow_succ] <;> ring
    have ht1 : 2^k + 2^k = 2^(k+1) := by rw [pow_succ]; omega
    have ht2 : 2^k + (2^k - 1) = 2^(k+1) - 1 := by rw [pow_succ]; omega
    rw [hpt, ht1] at ha
    rw [hpt, ht2] at hb
    intro hit
    rw [mem_sdiff, ← ha, ← hb, ← mem_sdiff] at hit
    exact ih hit

lemma low_heights (copy : H1)
    (base32 : ∀ x y : ℤ, 0 < y → 2*y ≤ x → x ≤ 56 → (x, y) ∉ gen 32 \ gen 31)
    (n : ℕ) (hn : 5 < n) (d y : ℤ) (hd : 8 ≤ d) (hy : 0 < y) (hy10 : y ≤ 10) (hdy : d ≤ 2*y) :
    (2 * (2:ℤ)^n - d, y) ∉ gen (2^n) \ gen (2^n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 5 ≤ k := by omega
  have hpow : 32 ≤ (2:ℤ)^k :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hk
  have hpos : 0 < (2:ℕ)^k := by positivity
  have ha := copy k (2^k) hk le_rfl (2 * (2:ℤ)^k - d) (y - (2:ℤ)^k)
    (by omega) (by omega)
    (Or.inr ⟨fun h => by have := congrArg Prod.fst h; dsimp at this; omega,
             fun h => by have := congrArg Prod.snd h; dsimp at this; omega⟩)
  have hb := copy k (2^k - 1) hk (by omega) (2 * (2:ℤ)^k - d) (y - (2:ℤ)^k)
    (by omega) (by omega) (Or.inl (by omega))
  have hpt : (2 * (2:ℤ)^k - d + 2 * (2:ℤ)^k, y - (2:ℤ)^k + (2:ℤ)^k) =
      (2 * (2:ℤ)^(k+1) - d, y) := by
    apply Prod.ext <;> simp only [pow_succ] <;> ring
  have ht1 : 2^k + 2^k = 2^(k+1) := by rw [pow_succ]; omega
  have ht2 : 2^k + (2^k - 1) = 2^(k+1) - 1 := by rw [pow_succ]; omega
  rw [hpt, ht1] at ha
  rw [hpt, ht2] at hb
  intro hit
  rw [mem_sdiff, ← ha, ← hb,
      show y - (2:ℤ)^k = -((2:ℤ)^k - y) by ring,
      gen_ny (2^k), gen_ny (2^k - 1), ← mem_sdiff] at hit
  exact upper_strip copy base32 k hk d y hd hy hy10 hdy hit

lemma ray_bridge_pos (copy : H1) (m u : ℕ) (hm : 4 ≤ m) (hu : u < 2^m)
    (x y : ℤ) (hx : 5 * (2:ℤ)^m ≤ x) (hy : 0 ≤ y)
    (hlo : 8 * (2:ℤ)^m ≤ x + 2*y) (hhi : x + 2*y ≤ 8 * (2:ℤ)^m + 5) :
    (x, y) ∈ gen (3 * 2^m + u) ↔ (x + 8 * (2:ℤ)^m, y) ∈ gen (7 * 2^m + u) := by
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
  have a2 := gen_ny (2^m + u) (x - 4 * (2:ℤ)^m) (2 * (2:ℤ)^m - y)
  have a3 := copy (m+1) (2^m + u) hm1 (by omega) (x - 4 * (2:ℤ)^m) (2 * (2:ℤ)^m - y)
    (by omega) (by omega) (Or.inl (by omega))
  have a4 := gen_ny (3 * 2^m + u) x (4 * (2:ℤ)^m - y)
  have a5 := copy (m+2) (3 * 2^m + u) hm2 (by omega) x (y - 4 * (2:ℤ)^m)
    (by omega) (by omega) (Or.inl (by omega))
  rw [show (x - 4 * (2:ℤ)^m + 2 * (2:ℤ)^(m+1), y - 2 * (2:ℤ)^m + (2:ℤ)^(m+1)) = (x, y) by
        apply Prod.ext <;> simp only [hp1] <;> ring,
      show 2^(m+1) + (2^m + u) = 3 * 2^m + u by omega] at a1
  rw [show -(2 * (2:ℤ)^m - y) = y - 2 * (2:ℤ)^m by ring] at a2
  rw [show (x - 4 * (2:ℤ)^m + 2 * (2:ℤ)^(m+1), 2 * (2:ℤ)^m - y + (2:ℤ)^(m+1)) =
        (x, 4 * (2:ℤ)^m - y) by apply Prod.ext <;> simp only [hp1] <;> ring,
      show 2^(m+1) + (2^m + u) = 3 * 2^m + u by omega] at a3
  rw [show -(4 * (2:ℤ)^m - y) = y - 4 * (2:ℤ)^m by ring] at a4
  rw [show (x + 2 * (2:ℤ)^(m+2), y - 4 * (2:ℤ)^m + (2:ℤ)^(m+2)) =
        (x + 8 * (2:ℤ)^m, y) by apply Prod.ext <;> simp only [hp2] <;> ring,
      show 2^(m+2) + (3 * 2^m + u) = 7 * 2^m + u by omega] at a5
  exact a1.symm.trans (a2.trans (a3.trans (a4.symm.trans a5)))

lemma ray_bridge (copy : H1) (m u : ℕ) (hm : 4 ≤ m) (hu : u < 2^m)
    (x y : ℤ) (hx : 5 * (2:ℤ)^m ≤ x)
    (hlo : 8 * (2:ℤ)^m ≤ x + 2 * |y|) (hhi : x + 2 * |y| ≤ 8 * (2:ℤ)^m + 5) :
    (x, y) ∈ gen (3 * 2^m + u) ↔ (x + 8 * (2:ℤ)^m, y) ∈ gen (7 * 2^m + u) := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at hlo hhi
    exact ray_bridge_pos copy m u hm hu x y hx hy hlo hhi
  · rw [abs_of_nonpos hy] at hlo hhi
    rw [← gen_ny (3 * 2^m + u) x y, ← gen_ny (7 * 2^m + u) (x + 8 * (2:ℤ)^m) y]
    exact ray_bridge_pos copy m u hm hu x (-y) hx (by omega) hlo hhi

lemma horiz_cone (copy : H1) (init : H3) (m u : ℕ) (hm : 4 ≤ m) (hu : u ≤ 2^m)
    (x y : ℤ) (hx : 5 * (2:ℤ)^m + 2 * (u:ℤ) ≤ x) (hxy : x + 2 * |y| ≤ 8 * (2:ℤ)^m) :
    (x, y) ∈ gen (3 * 2^m + u) ↔ (x + 8 * (2:ℤ)^m, y) ∈ gen (7 * 2^m + u) := by
  induction u generalizing x y with
  | zero =>
    simpa using init m hm x y (by simpa using hx) hxy
  | succ u ih =>
    push_cast at hx
    have hstep := step_agree (a := 3 * 2^m + u) (b := 7 * 2^m + u)
      (v := (8 * (2:ℤ)^m, 0)) (p := (x, y))
      (by simpa [Prod.mk_add_mk] using ih (by omega) x y (by omega) hxy)
      (by
        rintro ⟨qx, qy⟩ hq
        have hd : qx - x + 2 * |qy| ≤ 2 * |y| + 5 ∧ x - qx ≤ 2 := by
          have h1 : |qy| - |y| ≤ |qy - y| := abs_sub_abs_le_abs_sub qy y
          rw [mem_nbrs'] at hq
          dsimp only at hq
          rcases hq with h | h | h | h | h | h | h | h <;>
            (rw [h.2] at h1; norm_num at h1; omega)
        have hqx : 5 * (2:ℤ)^m + 2 * (u:ℤ) ≤ qx := by omega
        have hqhi : qx + 2 * |qy| ≤ 8 * (2:ℤ)^m + 5 := by omega
        by_cases hin : qx + 2 * |qy| ≤ 8 * (2:ℤ)^m
        · simpa [Prod.mk_add_mk] using ih (by omega) qx qy hqx hin
        · simpa [Prod.mk_add_mk] using ray_bridge copy m u hm (by omega) qx qy
            (by omega) (by omega) hqhi)
    simpa [Prod.mk_add_mk, Nat.add_assoc] using hstep

lemma wedge_no_birth (copy : H1)
    (base64 : ∀ d y : ℤ, 8 ≤ d → 0 < y → 2*y < d → 2*y + d ≤ 128 →
      (128 - d, y) ∉ gen 64 \ gen 63)
    (init : H3) (trail : H4)
    (n : ℕ) (hn : 6 ≤ n) (d y : ℤ) (hd : 8 ≤ d) (hy : 0 < y)
    (h2yd : 2*y < d) (hs : 2*y + d ≤ 2 * (2:ℤ)^n) (hpar : (d + y) % 2 = 0) :
    (2 * (2:ℤ)^n - d, y) ∉ gen (2^n) \ gen (2^n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact base64 d y hd hy h2yd (by norm_num at hs; exact hs)
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm : 4 ≤ m := by omega
    have hpow : 16 ≤ (2:ℤ)^m :=
      pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hm
    have hpos : 0 < (2:ℕ)^m := by positivity
    have hp2 : 2 * (2:ℤ)^(m+2) = 8 * (2:ℤ)^m := by
      rw [pow_succ, pow_succ]; ring
    have hp3 : 2 * (2:ℤ)^(m+2+1) = 16 * (2:ℤ)^m := by
      rw [pow_succ, pow_succ, pow_succ]; ring
    have hn2 : 2^(m+2) = 4 * 2^m := by
      rw [pow_succ, pow_succ]; ring
    have hn3 : 2^(m+2+1) = 8 * 2^m := by
      rw [pow_succ, pow_succ, pow_succ]; ring
    by_cases hlarge : (2:ℤ)^m < d
    · rw [hp3, hn3]
      exact trail m hm d y hlarge hy h2yd (by rwa [← hp3]) hpar
    · have hcast : ((2^m : ℕ) : ℤ) = (2:ℤ)^m := by push_cast; rfl
      have hcast1 : ((2^m - 1 : ℕ) : ℤ) = (2:ℤ)^m - 1 := by
        rw [Nat.cast_sub hpos]; push_cast; rfl
      have ha := horiz_cone copy init m (2^m) hm le_rfl (8 * (2:ℤ)^m - d) y
        (by rw [hcast]; omega) (by rw [abs_of_pos hy]; omega)
      have hb := horiz_cone copy init m (2^m - 1) hm (by omega) (8 * (2:ℤ)^m - d) y
        (by rw [hcast1]; omega) (by rw [abs_of_pos hy]; omega)
      rw [show 8 * (2:ℤ)^m - d + 8 * (2:ℤ)^m = 2 * (2:ℤ)^(m+2+1) - d by rw [hp3]; ring,
          show 8 * (2:ℤ)^m - d = 2 * (2:ℤ)^(m+2) - d by rw [hp2],
          show 3 * 2^m + 2^m = 2^(m+2) by omega,
          show 7 * 2^m + 2^m = 2^(m+2+1) by omega] at ha
      rw [show 8 * (2:ℤ)^m - d + 8 * (2:ℤ)^m = 2 * (2:ℤ)^(m+2+1) - d by rw [hp3]; ring,
          show 8 * (2:ℤ)^m - d = 2 * (2:ℤ)^(m+2) - d by rw [hp2],
          show 3 * 2^m + (2^m - 1) = 2^(m+2) - 1 by omega,
          show 7 * 2^m + (2^m - 1) = 2^(m+2+1) - 1 by omega] at hb
      intro hit
      rw [mem_sdiff, ← ha, ← hb, ← mem_sdiff] at hit
      exact ih (by rw [hp2]; omega) hit

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 n hn d y hd hy hs hstop hpar
  by_cases h2yd : 2*y < d
  · exact wedge_no_birth h1 h2.2 h3 h4 n (by omega) d y hd hy h2yd hs hpar
  · exact low_heights h1 h2.1 n hn d y hd hy (hstop.resolve_right h2yd) (by omega)

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1
