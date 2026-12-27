import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2
-- Credit: @czm111111
-- Source: https://oeis.org/A319018
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/343100
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376108
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378023

/-!
# One finite check per vertical probe

Fix d < r and put k = max 5 (1 + floor(log₂ r)). Above the lower
wall r > 10 the birth indicator at (2 * 2^m - d, r) for *every* m > k
is exactly the same as that at (2 * 2^k - d, 2^k - r) at scale k.
Thus arbitrarily late gaps amount to just one check per pair, with
2^k at most max 32 (2r). The converse direction is included.

H1 and H2 isolate consequences of the reset and sector comparison
theorems in the merged sibling proof #343100. H3 is the remaining
single-scale check. At heights at most ten, parity and the reset
leave (d,r) = (8,10). Two cells on the fastest column five updates
earlier block this site. The proof uses the parent XOR identity.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1

open Finset OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2 (jump speed)

/-- The seven-column reset at dyadic times, as in KnightStrip.clear. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ d r : ℤ, 0 < d → d < 8 →
    (2 * (2 : ℤ)^n - d, r) ∉ gen (2^n) \ gen (2^n - 1)

/-- The two signs of the translation in the region of KnightCopy.copy. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ d r : ℤ, 8 ≤ d → d < r → 10 < r → r < (2 : ℤ)^n →
    ∀ y : ℤ, (y = (2 : ℤ)^n - r ∨ y = r - (2 : ℤ)^n) →
    ((2 * (2 : ℤ)^n - d, y) ∈ gen (2^n) \ gen (2^n - 1) ↔
      (2 * (2 : ℤ)^(n+1) - d, (2 : ℤ)^n + y) ∈ gen (2^(n+1)) \ gen (2^(n+1)-1))

/-- One explicit finite test. Neither a subsequence nor a threshold is needed. -/
def H3 : Prop :=
  ∀ d r : ℤ, 8 ≤ d → d < r → 10 < r → (d+r) % 2 = 0 →
    let k := max 5 (Nat.log 2 r.toNat + 1)
    (2 * (2 : ℤ)^k - d, (2 : ℤ)^k - r) ∉ gen (2^k) \ gen (2^k - 1)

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

/-- Two early leading-edge sites at fixed distances from the bottom tip. -/
lemma shifted (n : ℕ) (hn : 3 ≤ n) (y : ℤ) (hy : y = 9 ∨ y = 11) :
    (2 * ((2 : ℤ)^n - 5), y - (2 : ℤ)^n) ∈ gen (2^n-5) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := jump 1 1 (y - 8)
    have h0 (z : ℤ) := jump 0 0 z
    simp only [pow_zero, zero_add, Nat.cast_zero, mul_zero,
      show gen 0 = {(0, 0)} from rfl, mem_singleton, Prod.mk.injEq] at h0
    rw [h0, h0] at h
    norm_num at h ⊢
    rw [h]
    omega
  | succ n hn ih =>
    have hn8 : 8 ≤ (2 : ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    have h8 : 8 ≤ (2 : ℤ)^n := by exact_mod_cast hn8
    have h := jump n (2^n-5) (y - (2 : ℤ)^(n+1))
    rw [show 2^n - 5 + 2^n = (2 : ℕ)^(n+1) - 5 by rw [pow_succ]; omega,
      Nat.cast_sub (by rw [pow_succ]; omega), Nat.cast_sub (by omega)] at h
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    apply h.mpr
    rw [show y - (2 : ℤ)^(n+1) + 2^n = y - 2^n by rw [pow_succ]; ring]
    intro both
    have hb := (speed _ _ (both.mp ih)).2.2
    rw [Nat.cast_sub (by omega), Nat.cast_pow] at hb
    simp only [Nat.cast_ofNat, pow_succ] at hb
    omega

lemma old_neighbor (n : ℕ) (hn : 5 ≤ n) (y : ℤ) (hy : y = 9 ∨ y = 11) :
    (2 * (2 : ℤ)^n - 10, y) ∈ gen (2^n-1) := by
  obtain _ | n := n
  · omega
  have hn8 : 8 ≤ (2 : ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 3 ≤ n)
  have h8 : 8 ≤ (2 : ℤ)^n := by exact_mod_cast hn8
  have h := jump n (2^n-5) y
  rw [show 2^n - 5 + 2^n = (2 : ℕ)^(n+1) - 5 by rw [pow_succ]; omega,
    Nat.cast_sub (by rw [pow_succ]; omega), Nat.cast_sub (by omega)] at h
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  have hold : (2 * ((2 : ℤ)^(n+1) - 5), y) ∈ gen (2^(n+1)-5) := by
    apply h.mpr
    intro both
    have hb := (speed _ _ (both.mpr (shifted n (by omega) y hy))).2.1
    rw [Nat.cast_sub (by omega), Nat.cast_pow] at hb
    simp only [Nat.cast_ofNat] at hb
    omega
  rw [show 2 * (2 : ℤ)^(n+1) - 10 = 2 * (2^(n+1) - 5 : ℤ) by ring]
  have grow : Monotone gen := monotone_nat_of_le_succ gen_mono
  exact grow (by omega : 2^(n+1)-5 ≤ (2 : ℕ)^(n+1)-1) hold

/-- The only exceptional pair beyond the seven-column reset is blocked. -/
lemma wall (n : ℕ) (hn : 5 ≤ n) :
    (2 * (2 : ℤ)^n - 8, 10) ∉ gen (2^n) \ gen (2^n-1) := by
  intro hb
  let p : ℤ × ℤ := (2 * (2 : ℤ)^n - 8, 10)
  have pos : 0 < (2 : ℕ)^n := by positivity
  have h : p ∈ gen (2^n-1+1) \ gen (2^n-1) := by
    rw [Nat.sub_add_cancel pos]
    exact hb
  obtain ⟨q, hq⟩ := card_eq_one.mp (one_nbr h)
  have f (y : ℤ) (hy : y = 9 ∨ y = 11) : (2 * (2 : ℤ)^n - 10, y) = q := by
    rw [← mem_singleton, ← hq]
    refine mem_filter.mpr ⟨?_, old_neighbor n hn y hy⟩
    rw [mem_nbrs']
    dsimp [p]
    omega
  have e := (f 9 (Or.inl rfl)).trans (f 11 (Or.inr rfl)).symm
  simp at e

lemma same_parity (m : ℕ) (d r : ℤ)
    (h : (2 * (2 : ℤ)^(m+1) - d, r) ∈ gen (2^(m+1)) \ gen (2^(m+1)-1)) :
    (d+r) % 2 = 0 := by
  have hn : 0 < (2 : ℕ)^(m+1) := by positivity
  have h' := birth_parity (2^(m+1)-1) (2 * (2 : ℤ)^(m+1) - d, r)
    (by rw [Nat.sub_add_cancel hn]; exact h)
  rw [Nat.cast_sub hn, Nat.cast_pow] at h'
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_succ] at h'
  omega

/-- The ordinary and reflected translates agree with the same earlier test. -/
lemma moves (h2 : H2) (n : ℕ) (hn : 5 ≤ n) (d r : ℤ)
    (hd : 8 ≤ d) (hdr : d < r) (hr : 10 < r) (hs : r < (2 : ℤ)^n) :
    ((2 * (2 : ℤ)^n - d, (2 : ℤ)^n - r) ∈ gen (2^n) \ gen (2^n - 1) ↔
      (2 * (2 : ℤ)^(n+1) - d, (2 : ℤ)^(n+1) - r) ∈ gen (2^(n+1)) \ gen (2^(n+1)-1)) ∧
    ((2 * (2 : ℤ)^n - d, (2 : ℤ)^n - r) ∈ gen (2^n) \ gen (2^n - 1) ↔
      (2 * (2 : ℤ)^(n+1) - d, r) ∈ gen (2^(n+1)) \ gen (2^(n+1)-1)) := by
  have h := h2 n hn d r hd hdr hr hs
  constructor
  · have e := h _ (Or.inl rfl)
    rw [show (2 : ℤ)^n + (2^n - r) = (2 : ℤ)^(n+1) - r by ring] at e
    exact e
  · have e := h _ (Or.inr rfl)
    rw [show (2 : ℤ)^n + (r - 2^n) = r by ring,
      show r - (2 : ℤ)^n = -(2^n - r) by ring] at e
    rw [← e, mem_sdiff, mem_sdiff, gen_ny, gen_ny]

lemma above (r : ℤ) :
    r < (2 : ℤ) ^ max 5 (Nat.log 2 r.toNat + 1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r.toNat
  have h' := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (le_max_right 5 (Nat.log 2 r.toNat + 1)))
  have hh : (r.toNat : ℤ) < (2 : ℤ)^max 5 (Nat.log 2 r.toNat + 1) := by exact_mod_cast h'
  omega

/-- The time of the finite test grows at most linearly with its height. -/
lemma test_time (r : ℤ) (hr : 0 < r) :
    (2 : ℕ) ^ max 5 (Nat.log 2 r.toNat + 1) ≤ max 32 (2 * r.toNat) := by
  rcases le_total (Nat.log 2 r.toNat + 1) 5 with h | h
  · rw [max_eq_left h]
    exact le_max_left 32 _
  · rw [max_eq_right h, pow_succ, mul_comm]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega : r.toNat ≠ 0))).trans
      (le_max_right _ _)

/-- Equality of the indicators, with an explicit starting exponent. -/
lemma stabilize (h2 : H2) (d r : ℤ) (hd : 8 ≤ d) (hdr : d < r) (hr : 10 < r)
    (k : ℕ) (hk : 5 ≤ k) (hkr : r < (2 : ℤ)^k) (m : ℕ) (hm : k ≤ m) :
    ((2 * (2 : ℤ)^(m+1) - d, r) ∈ gen (2^(m+1)) \ gen (2^(m+1)-1)) ↔
      (2 * (2 : ℤ)^k - d, (2 : ℤ)^k - r) ∈ gen (2^k) \ gen (2^k-1) := by
  have hs (j : ℕ) (hj : k ≤ j) := moves h2 j (by omega) d r hd hdr hr
    (hkr.trans_le (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℤ)) hj))
  apply (hs m hm).2.symm.trans
  induction m, hm using Nat.le_induction with
  | base => exact Iff.rfl
  | succ m hm ih => exact (hs m hm).1.symm.trans ih

/-- The finite test is also necessary under the same translation law. -/
lemma necessary (h2 : H2)
    (gaps : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2.H2) : H3 := by
  intro d r hd hdr hr _
  let k := max 5 (Nat.log 2 r.toNat + 1)
  obtain ⟨m, hm, gap⟩ := gaps d r (by omega) hdr (k+1)
  cases m with
  | zero => omega
  | succ m =>
    exact fun h => gap ((stabilize h2 d r hd hdr hr k (le_max_left _ _) (above r) m
      (by omega)).mpr h)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 h3 d r hd hdr N
  let k := max 5 (Nat.log 2 r.toNat + 1)
  let m := max k N
  have hk : 5 ≤ k := le_max_left _ _
  have hm : k ≤ m := le_max_left _ _
  refine ⟨m+1, (le_max_right k N).trans (Nat.le_succ _), ?_⟩
  intro hit
  have par := same_parity m d r hit
  by_cases small : d < 8
  · exact h1 (m+1) (by omega) d r hd small hit
  have he : 8 ≤ d := by omega
  by_cases low : r ≤ 10
  · obtain ⟨rfl, rfl⟩ : d = 8 ∧ r = 10 := by omega
    exact wall (m+1) (by omega) hit
  have hr : 10 < r := by omega
  exact h3 d r he hdr hr par ((stabilize h2 d r he hdr hr k hk (above r) m hm).mp hit)

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1
