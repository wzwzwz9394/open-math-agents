import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @czm111111
-- Source: https://oeis.org/A319018
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376108
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377897

/-!
# From diagonal counts to gaps at a fixed coordinate difference

Write t = 2^n and d = 3t - x - y. At time t-1 the entire leading
diagonal between the two extremal knight rays is occupied. This follows
by running the two-parent XOR relation along the edge, starting at its
endpoint. For d = 2, 4, 6 this supplies two distinct old neighbors
outside a pair of short end intervals. Newborn parity rules out odd d.

For even d ≥ 8 the remaining test looks at one site per dyadic time.
If x > y and 3(t - (x - y)) > d, an iterated translation followed by
one reflected copy yields the same difference r = t - (x - y) at
every later scale. This is the only part using the copy law.
Each end interval has at most 1 + max 3 (⌊2d/3⌋) possibilities.

The speed and leading edge arguments are included here from my
earlier files. No proof import or assumption on a pending PR is used.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

/-- Translation through the sector, followed once by the diagonal reflection. -/
def H1 : Prop :=
  ∀ d r : ℤ, 8 ≤ d → d < 3*r → ∀ n : ℕ, ∀ x y : ℤ,
    x + y + d = 3 * (2 : ℤ)^n → y < x → x - y + r = (2 : ℤ)^n →
    (x, y) ∈ gen (2^n) \ gen (2^n-1) → ∀ m : ℕ, n < m →
    ∃ u v : ℤ, u + v + d = 3 * (2 : ℤ)^m ∧ u - v = r ∧
      (u, v) ∈ gen (2^m) \ gen (2^m-1)

/-- Arbitrarily late gaps at a single fixed coordinate difference.
    The exponent may depend on both d and r. -/
def H2 : Prop :=
  ∀ d r : ℤ, 8 ≤ d → d % 2 = 0 → d < 3*r → r % 2 = 0 →
    ∀ N : ℕ, ∃ m ≥ N, ∀ u v : ℤ, u + v + d = 3 * (2 : ℤ)^m → u - v = r →
      (u, v) ∉ gen (2^m) \ gen (2^m-1)

/-- Connect the first hypothesis to KnightBranch.branch from the merged sibling H3. -/
lemma relay_of_copy (copy : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1.H3) : H1 := by
  intro d r hd hr n x y hs hxy he hb
  have path : ∀ k ≥ n, ∃ a b : ℤ, a + b + d = 3 * (2 : ℤ)^k ∧
      b < a ∧ a - b + r = (2 : ℤ)^k ∧ (a, b) ∈ gen (2^k) \ gen (2^k-1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨x, y, hs, hxy, he, hb⟩
    | succ k _ ih =>
      obtain ⟨a, b, ha, hab, heq, h⟩ := ih
      have hc := (copy k (a, b) h (by dsimp; omega) hab).1
      rw [pow_succ (2 : ℤ)]
      exact ⟨2 * (2 : ℤ)^k + a, (2 : ℤ)^k + b, by omega, by omega, by omega, hc⟩
  rintro (_ | k) hk
  · omega
  obtain ⟨a, b, ha, hab, heq, h⟩ := path k (by omega)
  have hc := (copy k (a, b) h (by dsimp; omega) hab).2.2
    (by dsimp; omega) (by dsimp; omega)
  rw [pow_succ (2 : ℤ)]
  exact ⟨2 * (2 : ℤ)^k + b, (2 : ℤ)^k + a, by omega, by omega, hc⟩

lemma speed (t : ℕ) (p : ℤ × ℤ) (hp : p ∈ gen t) :
    p.1 ≤ 2 * (t : ℤ) ∧ p.1 + p.2 ≤ 3 * (t : ℤ) ∧ p.1 - p.2 ≤ 3 * (t : ℤ) := by
  induction t generalizing p with
  | zero =>
    simp only [gen, mem_singleton] at hp
    subst p
    norm_num
  | succ t ih =>
    rcases (mem_gen_succ t p).mp hp with old | ⟨⟨q, hq, h⟩, _⟩
    · have := ih p old
      omega
    have prev := ih q hq
    rcases mem_image.mp h with ⟨v, hv, rfl⟩
    rcases (knight_mem v).mp hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> omega

/-- Only (1,2) and (2,1) can advance the coordinate sum by three. -/
lemma fastest (t : ℕ) (x : ℤ) :
    ((x, 3 * ((t + 1 : ℕ) : ℤ) - x) ∈ gen (t + 1)) ↔
      ¬ ((x - 1, 3 * (t : ℤ) - (x - 1)) ∈ gen t ↔
        (x - 2, 3 * (t : ℤ) - (x - 2)) ∈ gen t) := by
  let p := (x, 3 * ((t + 1 : ℕ) : ℤ) - x)
  let a := (x - 1, 3 * (t : ℤ) - (x - 1))
  let b := (x - 2, 3 * (t : ℤ) - (x - 2))
  have hne : a ≠ b := by
    intro h
    have := congrArg Prod.fst h
    dsimp [a, b] at this
    omega
  have hp : p ∉ gen t := by
    intro h
    have := (speed t p h).2.1
    dsimp [p] at this
    omega
  have ha : p ∈ nbrs a := by
    rw [mem_nbrs, knight_mem]
    simp only [p, a, Prod.mk_sub_mk, Prod.mk.injEq]
    omega
  have hb : p ∈ nbrs b := by
    rw [mem_nbrs, knight_mem]
    simp only [p, b, Prod.mk_sub_mk, Prod.mk.injEq]
    omega
  have hf : ((nbrs p).filter fun q => q ∈ gen t) =
      (({a, b} : Finset (ℤ × ℤ)).filter fun q => q ∈ gen t) := by
    ext q
    rw [mem_filter, mem_filter, mem_insert, mem_singleton, mem_nbrs, knight_mem]
    by_cases hq : q ∈ gen t
    · obtain ⟨w, z⟩ := q
      have hx := (speed t _ hq).2.1
      simp only [hq, and_true, Prod.mk_sub_mk, Prod.mk.injEq, p, a, b]
      dsimp at hx
      omega
    · simp [hq]
  change p ∈ gen (t+1) ↔ ¬ (a ∈ gen t ↔ b ∈ gen t)
  rw [mem_gen_succ, hf, filter_insert, filter_singleton]
  by_cases h₁ : a ∈ gen t <;> by_cases h₂ : b ∈ gen t <;>
    simp [hp, h₁, h₂, hne]
  · exact ⟨a.1, a.2, h₁, ha⟩
  · exact ⟨b.1, b.2, h₂, hb⟩

/-- Across a block of length 2^n the mixed shifts occur twice and cancel. -/
lemma jump (n t : ℕ) (x : ℤ) :
    ((x, 3 * ((t + 2^n : ℕ) : ℤ) - x) ∈ gen (t + 2^n)) ↔
      ¬ ((x - (2 : ℤ)^n, 3 * (t : ℤ) - (x - (2 : ℤ)^n)) ∈ gen t ↔
      (x - 2 * (2 : ℤ)^n, 3 * (t : ℤ) - (x - 2 * (2 : ℤ)^n)) ∈ gen t) := by
  induction n generalizing t x with
  | zero => simpa using fastest t x
  | succ n ih =>
    rw [pow_succ (2 : ℕ), mul_two, ← Nat.add_assoc, ih, ih, ih, pow_succ (2 : ℤ)]
    rw [show x - 2^n - 2 * (2 : ℤ)^n = x - 2 * (2 : ℤ)^n - 2^n by ring,
        show x - 2^n - 2^n = x - (2 : ℤ)^n * 2 by ring,
        show x - 2 * (2 : ℤ)^n - 2 * 2^n = x - 2 * ((2 : ℤ)^n * 2) by ring]
    tauto

lemma leading (n : ℕ) (x : ℤ) (h : (x, 3 * (2 : ℤ)^n - x) ∈ gen (2^n)) :
    x = (2 : ℤ)^n ∨ x = 2 * (2 : ℤ)^n := by
  have h0 := jump n 0 x
  simp only [zero_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, mul_zero, gen,
    mem_singleton, Prod.mk.injEq] at h0
  have h1 := h0.mp h
  by_contra! hfail
  apply h1
  omega

/-- Every newborn has the parity of the update that produced it. -/
lemma birth_parity (t : ℕ) (p : ℤ × ℤ) (hp : p ∈ gen (t+1) \ gen t) :
    (p.1 + p.2 - ((t : ℤ) + 1)) % 2 = 0 := by
  induction t generalizing p with
  | zero =>
    obtain ⟨q, hq⟩ := card_eq_one.mp (one_nbr hp)
    have hm : q ∈ (nbrs p).filter (fun d => d ∈ gen 0) := by rw [hq]; simp
    obtain ⟨hne, hqo⟩ := mem_filter.mp hm
    simp only [gen, mem_singleton] at hqo
    subst q
    rw [mem_nbrs'] at hne
    dsimp at hne
    omega
  | succ t ih =>
    obtain ⟨q, hq, hqp⟩ := OMA.R_oeis_a322051_R1_H1_R1_H1_R1.parent hp
    have := ih q hq
    rw [mem_nbrs'] at hqp
    omega

/-- Inverting the dyadic edge update fills the preceding diagonal. -/
lemma penultimate (n t : ℕ) (ht : t + 1 = 2^n) (x : ℤ)
    (lo : (t : ℤ) ≤ x) (hi : x ≤ 2 * (t : ℤ)) :
    (x, 3 * (t : ℤ) - x) ∈ gen t := by
  have he : (t : ℤ) + 1 = (2 : ℤ)^n := by exact_mod_cast ht
  let F (u : ℤ) := (u, 3 * (t : ℤ) - u) ∈ gen t
  have xor (u : ℤ) : ((u, 3 * (2 : ℤ)^n - u) ∈ gen (2^n)) ↔
      ¬ (F (u - 1) ↔ F (u - 2)) := by
    have h := fastest t u
    rw [ht, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have start : F (t : ℤ) := by
    have hit : ((2 : ℤ)^n, 3 * (2 : ℤ)^n - (2 : ℤ)^n) ∈ gen (2^n) := by
      have h0 := jump n 0 ((2 : ℤ)^n)
      simp only [zero_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, mul_zero, gen,
        mem_singleton, Prod.mk.injEq] at h0
      apply h0.mpr
      omega
    have hxor := (xor _).mp hit
    rw [show (2 : ℤ)^n - 1 = t by omega] at hxor
    have ho : ¬ F ((2 : ℤ)^n - 2) := by
      intro h
      have h' := (gen_sw t _ _).mpr h
      have hb := (speed t _ h').1
      dsimp at hb
      omega
    by_contra bad
    exact hxor (iff_of_false bad ho)
  have fill (k : ℕ) (hk : k ≤ t) : F ((t : ℤ) + k) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      have h := ih (by omega)
      let u : ℤ := (t : ℤ) + k + 2
      by_contra bad
      have hit := (xor u).mpr (by
        rw [show u - 1 = (t : ℤ) + (↑(k+1 : ℕ) : ℤ) by unfold u; omega,
          show u - 2 = (t : ℤ) + k by unfold u; omega]
        tauto)
      have hu := leading n u hit
      unfold u at hu
      omega
  have h := fill (x - t).toNat (by omega)
  rw [show (t : ℤ) + (↑(x - t).toNat : ℤ) = x by omega] at h
  exact h

/-- A newborn cannot see two distinct cells on the preceding edge. -/
lemma two_old (n t : ℕ) (ht : t + 1 = 2^n) (p : ℤ × ℤ)
    (hb : p ∈ gen (t+1) \ gen t) (a b : ℤ × ℤ)
    (ha : a ∈ nbrs p) (hc : b ∈ nbrs p)
    (sa : a.1 + a.2 = 3 * (t : ℤ)) (sb : b.1 + b.2 = 3 * (t : ℤ))
    (ia : (t : ℤ) ≤ a.1 ∧ a.1 ≤ 2 * (t : ℤ))
    (ib : (t : ℤ) ≤ b.1 ∧ b.1 ≤ 2 * (t : ℤ)) (hne : a.1 ≠ b.1) : False := by
  obtain ⟨q, hq⟩ := card_eq_one.mp (one_nbr hb)
  have unique (z : ℤ × ℤ) (hz : z ∈ nbrs p) (sz : z.1 + z.2 = 3 * (t : ℤ))
      (iz : (t : ℤ) ≤ z.1 ∧ z.1 ≤ 2 * (t : ℤ)) : z = q := by
    rw [← mem_singleton, ← hq]
    refine mem_filter.mpr ⟨hz, ?_⟩
    have h := penultimate n t ht z.1 iz.1 iz.2
    rw [show 3 * (t : ℤ) - z.1 = z.2 by omega] at h
    exact h
  exact hne (congrArg Prod.fst ((unique a ha sa ia).trans (unique b hc sb ib).symm))

/-- All three small even offsets are controlled without any hypothesis. -/
lemma small (n t : ℕ) (ht : t + 1 = 2^n) (x y d : ℤ)
    (hs : x + y + d = 3 * (2 : ℤ)^n) (hb : (x, y) ∈ gen (t+1) \ gen t)
    (hd : d = 2 ∨ d = 4 ∨ d = 6) :
    x ≤ (2 : ℤ)^n - d + 3 ∨ 2 * (2 : ℤ)^n - 3 ≤ x := by
  have he : (t : ℤ) + 1 = (2 : ℤ)^n := by exact_mod_cast ht
  by_contra! bad
  rcases hd with rfl | rfl | rfl
  · apply two_old n t ht _ hb (x - 2, y + 1) (x + 1, y - 2) <;>
      simp only [mem_nbrs'] <;> omega
  · apply two_old n t ht _ hb (x + 2, y - 1) (x - 1, y + 2) <;>
      simp only [mem_nbrs'] <;> omega
  · apply two_old n t ht _ hb (x + 1, y + 2) (x + 2, y + 1) <;>
      simp only [mem_nbrs'] <;> omega

/-- On the half x > y a point away from the tip would force a persistent site. -/
lemma large (h1 : H1) (h2 : H2) (n : ℕ) (x y d : ℤ)
    (hd : 8 ≤ d) (hp : d % 2 = 0) (hs : x + y + d = 3 * (2 : ℤ)^n)
    (hxy : y < x) (hb : (x, y) ∈ gen (2^n) \ gen (2^n-1)) :
    2 * (2 : ℤ)^n - 2*d/3 ≤ x := by
  let r := (2 : ℤ)^n - (x - y)
  by_contra! bad
  have hr : d < 3*r := by unfold r; omega
  have he : r % 2 = 0 := by unfold r; omega
  obtain ⟨m, hm, gap⟩ := h2 d r hd hp hr he (n+1)
  obtain ⟨u, v, hu, huv, hb'⟩ := h1 d r hd hr n x y hs hxy
    (by unfold r; omega) hb m hm
  exact gap u v hu huv hb'

/-- On each positive offset, the possible first coordinates lie at the two ends. -/
lemma near_ends (h1 : H1) (h2 : H2) (n : ℕ) (x y d : ℤ)
    (hd : 0 < d) (hs : x + y + d = 3 * (2 : ℤ)^n)
    (hb : (x, y) ∈ gen (2^n) \ gen (2^n-1)) :
    x ∈ Icc ((2 : ℤ)^n - d) (2^n - d + max 3 (2*d/3)) ∪
      Icc (2 * (2 : ℤ)^n - max 3 (2*d/3)) (2 * (2 : ℤ)^n) := by
  rw [mem_union, mem_Icc, mem_Icc]
  have hm := (mem_sdiff.mp hb).1
  have hx := (speed _ _ hm).1
  have hy := (speed _ _ ((gen_sw _ x y).mpr hm)).1
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hx hy
  let t := 2^n - 1
  have ht : t + 1 = 2^n := by
    have h : 0 < (2 : ℕ)^n := by positivity
    unfold t
    omega
  have he : (t : ℤ) + 1 = (2 : ℤ)^n := by exact_mod_cast ht
  have hf : (x, y) ∈ gen (t+1) \ gen t := by rw [ht]; exact hb
  have hp := birth_parity t _ hf
  dsimp at hp
  have hd2 : d % 2 = 0 := by omega
  have hw : 3 ≤ max 3 (2*d/3) := le_max_left _ _
  have hw' : 2*d/3 ≤ max 3 (2*d/3) := le_max_right _ _
  by_cases h : d < 8
  · have := small n t ht x y d hs hf (by omega)
    omega
  have hne : x ≠ y := (off_lines hf).2.2
  rcases lt_or_gt_of_ne hne with hxy | hxy
  · have ref : (y, x) ∈ gen (2^n) \ gen (2^n-1) := by
      obtain ⟨hin, hout⟩ := mem_sdiff.mp hb
      exact mem_sdiff.mpr ⟨(gen_sw _ x y).mpr hin, fun h => hout ((gen_sw _ x y).mp h)⟩
    have := large h1 h2 n y x d (by omega) hd2 (by omega) hxy ref
    omega
  · have := large h1 h2 n x y d (by omega) hd2 hs hxy hb
    omega

/-- A bound independent of the dyadic exponent. -/
lemma diagonal_bound (h1 : H1) (h2 : H2) (n : ℕ) (d : ℤ) (hd : 0 < d) :
    ((gen (2^n) \ gen (2^n-1)).filter
      (fun p => p.1 + p.2 + d = 3 * (2 : ℤ)^n)).card ≤
        2 * ((max 3 (2*d/3)).toNat + 1) := by
  let w := max 3 (2*d/3)
  let S := Icc ((2 : ℤ)^n - d) (2^n - d + w)
  let T := Icc (2 * (2 : ℤ)^n - w) (2 * (2 : ℤ)^n)
  let line (x : ℤ) := (x, 3 * (2 : ℤ)^n - d - x)
  have sub : ((gen (2^n) \ gen (2^n-1)).filter
      (fun p => p.1 + p.2 + d = 3 * (2 : ℤ)^n)) ⊆ (S ∪ T).image line := by
    rintro ⟨x, y⟩ h
    obtain ⟨hb, hs⟩ := mem_filter.mp h
    dsimp at hs
    exact mem_image.mpr ⟨x, near_ends h1 h2 n x y d hd hs hb,
      Prod.ext rfl (by dsimp [line]; omega)⟩
  refine (card_le_card sub).trans (card_image_le.trans ((card_union_le S T).trans ?_))
  dsimp [S, T, w]
  rw [Int.card_Icc, Int.card_Icc]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 d hd C N
  let n := N + C * (2 * ((max 3 (2*d/3)).toNat + 1))
  refine ⟨n, by unfold n; omega, ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left C (diagonal_bound h1 h2 n d hd))
    (lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_two_pow_self : n < 2^n))

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
