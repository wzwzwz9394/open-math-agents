import OMAReductions.R_Erdos979_erdos_979_R2_H2_R1

-- Reduction Erdos979.erdos_979.R2.H2.R1.H2.R1 of step Erdos979.erdos_979.R2.H2.R1.H2
-- Credit: @kumagi
-- Source: https://www.erdosproblems.com/979
/-!
# A tagged finite circle method for large exponents

For row i, choose one prime in (2^i X, 2^(i+1) X] and the other k-1
primes in (2^M X, 2^(M+1) X]. Distinct rows then give distinct multisets,
even with repeated primes within a row. We transform on a cyclic group
larger than every possible integer sum. The Fourier sums are unnormalized.

We isolate two analytic inputs. The all-major correlation should be positive
at the scale predicted by prime density. Each mixed term with one or more
minor factors needs only a one-sided error estimate at that same scale.
The latter requires cancellation across frequencies, especially when all
factors are minor. Neither estimate is asserted unconditionally.
-/
namespace OMA.R_Erdos979_erdos_979_R2_H2_R1_H2_R1

open Finset Filter
open scoped Classical

lemma char_prod {q k : ℕ} [NeZero q] (r : ZMod q) (x : Fin k → ℕ) (s : Finset (Fin k)) :
    (∏ j ∈ s, ZMod.stdAddChar (r * (↑(x j ^ k) : ZMod q))) =
      ZMod.stdAddChar (r * (↑(∑ j ∈ s, x j ^ k) : ZMod q)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Nat.cast_add, mul_add, AddChar.map_add_eq_mul, ih]

/-- A nonzero inverse transform supplies an actual tuple, with integer sum n.val. -/
lemma extract_row {k q : ℕ} [NeZero q] (P : Fin k → Finset ℕ) (n : ZMod q)
    (bound : ∀ x ∈ Fintype.piFinset P, (∑ j, x j ^ k) < q)
    (nz : (∑ r : ZMod q, ZMod.stdAddChar (r * (-n)) *
      ∏ j, ∑ p ∈ P j, ZMod.stdAddChar (r * (↑(p ^ k) : ZMod q))) ≠ 0) :
    ∃ x ∈ Fintype.piFinset P, (∑ j, x j ^ k) = n.val := by
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum, char_prod, ← AddChar.map_add_eq_mul,
    ← mul_add] at nz
  rw [Finset.sum_comm] at nz
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero nz
  refine ⟨x,hx,?_⟩
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)] at hn
  have eq : -n + (↑(∑ j, x j ^ k) : ZMod q) = 0 := by
    by_contra h
    rw [if_neg h, Nat.cast_zero] at hn
    exact hn rfl
  have h : (↑(∑ j, x j ^ k) : ZMod q) = n := by linear_combination eq
  rw [← h, ZMod.val_natCast_of_lt (bound x hx)]

/-- The least entry of each row determines its label. No quotient by k! is needed. -/
lemma tagged_rows {k M X n : ℕ} (hk : 0 < k) (hM : 0 < M) (x : Fin M → Fin k → ℕ)
    (prime : ∀ i j, (x i j).Prime)
    (low : ∀ i j, 2 ^ i.val * X < x i j)
    (tag : ∀ i, x i ⟨0,hk⟩ ≤ 2 ^ (i.val + 1) * X)
    (tot : ∀ i, ∑ j, x i j ^ k = n) :
    X ≤ n ∧ ∃ S : Finset (Multiset ℕ), S.card = M ∧ ∀ P ∈ S, P ∈ Erdos979.solutionSet n k := by
  let A (i : Fin M) := (univ : Finset (Fin k)).val.map (x i)
  have diff (i l : Fin M) (h : i < l) : A i ≠ A l := by
    intro e
    have mem : x i ⟨0,hk⟩ ∈ A l := by
      rw [← e]
      exact Multiset.mem_map.mpr ⟨⟨0,hk⟩,by simp,rfl⟩
    obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp mem
    have up := (tag i).trans (Nat.mul_le_mul_right X
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show i.val + 1 ≤ l.val from h)))
    rw [← hj] at up
    exact (low l j).not_ge up
  have inj : Function.Injective A := by
    intro i l e
    exact le_antisymm (le_of_not_gt fun h => diff l i h e.symm) (le_of_not_gt fun h => diff i l h e)
  constructor
  · let a : Fin M := ⟨0,hM⟩
    let b : Fin k := ⟨0,hk⟩
    have l : X < x a b := by simpa [a] using low a b
    rw [← tot a]
    exact l.le.trans ((Nat.le_self_pow hk.ne' _).trans
      (Finset.single_le_sum (f := fun j => x a j ^ k) (fun _ _ => Nat.zero_le _) (mem_univ b)))
  refine ⟨univ.image A, by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
  intro P hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  refine ⟨by simp [A],?_,?_⟩
  · intro p hp
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hp
    exact prime i j
  · rw [← tot i]
    simp only [A,Multiset.map_map,Finset.sum_map_val,Function.comp_def]

lemma from_frequency {k M X q : ℕ} [NeZero q] (hk : 0 < k) (hM : 0 < M)
    (hq : k * (2 ^ (M+1) * X) ^ k < q) (n : ZMod q)
    (P : Fin M → Fin k → Finset ℕ)
    (hp : ∀ i j p, p ∈ P i j → p.Prime ∧ 2 ^ i.val * X < p ∧
      p ≤ 2 ^ (M+1) * X ∧ (j.val = 0 → p ≤ 2 ^ (i.val+1) * X))
    (nz : ∀ i, (∑ r : ZMod q, ZMod.stdAddChar (r * (-n)) *
      ∏ j, ∑ p ∈ P i j, ZMod.stdAddChar (r * (↑(p ^ k) : ZMod q))) ≠ 0) :
    X ≤ n.val ∧ ∃ S : Finset (Multiset ℕ), S.card = M ∧
      ∀ P ∈ S, P ∈ Erdos979.solutionSet n.val k := by
  have bound (i : Fin M) (x : Fin k → ℕ) (hx : x ∈ Fintype.piFinset (P i)) :
      (∑ j, x j ^ k) < q := by
    apply lt_of_le_of_lt _ hq
    calc
      _ ≤ ∑ _j : Fin k, (2 ^ (M+1) * X) ^ k :=
        Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left
          (hp i j _ (Fintype.mem_piFinset.mp hx j)).2.2.1 _
      _ = _ := by simp
  choose x hx tot using fun i => extract_row (P i) n (bound i) (nz i)
  have h i j := hp i j _ (Fintype.mem_piFinset.mp (hx i) j)
  exact tagged_rows hk hM x (fun i j => (h i j).1) (fun i j => (h i j).2.1)
    (fun i => (h i ⟨0,hk⟩).2.2.2 rfl) tot

/-- Expand in the set of rows carrying a minor frequency, then absorb all
nonempty terms in the positive contribution of the empty set. -/
lemma mixed {M q : ℕ} [NeZero q] (A B : Fin M → ZMod q → ℂ)
    (s c ε : ℝ) (hs : 0 < s)
    (budget : (((univ : Finset (Fin M)).powerset.erase ∅).card : ℝ) * ε < c)
    (major : c * s ≤ (∑ n, ∏ i, A i n).re)
    (minor : ∀ I : Finset (Fin M), I ≠ ∅ →
      -(ε * s) ≤ (∑ n, (∏ i ∈ I, B i n) * ∏ i ∈ univ \ I, A i n).re) :
    ∃ n, ∀ i, B i n + A i n ≠ 0 := by
  let D := (univ : Finset (Fin M)).powerset
  let F (I : Finset (Fin M)) : ℂ := ∑ n, (∏ i ∈ I, B i n) * ∏ i ∈ univ \ I, A i n
  have decomp : (∑ n, ∏ i, (B i n + A i n)) = ∑ I ∈ D, F I := by
    simp_rw [Finset.prod_add]
    rw [Finset.sum_comm]
  have low : c * s ≤ (F ∅).re := by simpa [F] using major
  have err : ((D.erase ∅).card : ℝ) * -(ε * s) ≤ ∑ I ∈ D.erase ∅, (F I).re := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := D.erase ∅) (f := fun _ => -(ε * s)) (g := fun I => (F I).re)
        (fun I hi => minor I (Finset.mem_erase.mp hi).1))
  have pos : 0 < (∑ n, ∏ i, (B i n + A i n)).re := by
    rw [decomp, Complex.re_sum, ← Finset.add_sum_erase D _ (show ∅ ∈ D by simp [D])]
    change ((D.erase ∅).card : ℝ) * ε < c at budget
    linarith only [err,low,mul_lt_mul_of_pos_right budget hs]
  obtain ⟨n,_,hn⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ n, ∏ i, (B i n + A i n)) ≠ 0 from fun e => by simp [e] at pos)
  exact ⟨n,fun i => Finset.prod_ne_zero_iff.mp hn i (mem_univ i)⟩

/-- Major frequencies lie within X/(bq) of a rational with denominator b ≤ X.
The scale contains q^M since no inverse transform has been divided by q. -/
def H1 : Prop :=
  ∀ k M : ℕ, 302 < k → 0 < M → ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    let q := k * (2 ^ (M+1) * X) ^ k + 1
    let P (i : Fin M) (j : Fin k) :=
      let d := if j.val = 0 then i.val else M
      (Ioc (2 ^ d * X) (2 ^ (d+1) * X)).filter Nat.Prime
    let major := univ.filter fun r : ZMod q =>
      ∃ b ∈ Icc 1 X, (r * b).val ≤ X ∨ (-(r * b)).val ≤ X
    let W (i : Fin M) (n r : ZMod q) := ZMod.stdAddChar (r * (-n)) *
      ∏ j, ∑ p ∈ P i j, ZMod.stdAddChar (r * (↑(p ^ k) : ZMod q))
    let A (i : Fin M) (n : ZMod q) := ∑ r ∈ major, W i n r
    let s := (q : ℝ) ^ M * (X : ℝ) ^ k / (Real.log X) ^ (k*M)
    c * s ≤ (∑ n, ∏ i, A i n).re

/-- For each fixed number of rows, every mixed correlation has negative part
little-o of the predicted scale. This includes the all-minor correlation. -/
def H2 : Prop :=
  ∀ k M : ℕ, 302 < k → 0 < M → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let q := k * (2 ^ (M+1) * X) ^ k + 1
    let P (i : Fin M) (j : Fin k) :=
      let d := if j.val = 0 then i.val else M
      (Ioc (2 ^ d * X) (2 ^ (d+1) * X)).filter Nat.Prime
    let major := univ.filter fun r : ZMod q =>
      ∃ b ∈ Icc 1 X, (r * b).val ≤ X ∨ (-(r * b)).val ≤ X
    let W (i : Fin M) (n r : ZMod q) := ZMod.stdAddChar (r * (-n)) *
      ∏ j, ∑ p ∈ P i j, ZMod.stdAddChar (r * (↑(p ^ k) : ZMod q))
    let A (i : Fin M) (n : ZMod q) := ∑ r ∈ major, W i n r
    let B (i : Fin M) (n : ZMod q) := ∑ r ∈ univ \ major, W i n r
    let s := (q : ℝ) ^ M * (X : ℝ) ^ k / (Real.log X) ^ (k*M)
    ∀ I : Finset (Fin M), I ≠ ∅ →
      -(ε * s) ≤ (∑ n, (∏ i ∈ I, B i n) * ∏ i ∈ univ \ I, A i n).re

theorem main : H1 → H2 → OMA.R_Erdos979_erdos_979_R2_H2_R1.H2 := by
  intro h1 h2 k hk M N
  by_cases hM : M = 0
  · exact ⟨N,le_rfl,∅,by simp [hM],by simp⟩
  have hm := Nat.pos_of_ne_zero hM
  obtain ⟨c,hc,hmaj⟩ := h1 k M hk hm
  let d : ℝ := ((univ : Finset (Fin M)).powerset.erase ∅).card
  have hd : 0 ≤ d := by unfold d; positivity
  let ε := c / (d + 1)
  have he : 0 < ε := by unfold ε; positivity
  have budget : d * ε < c := by
    have eq : (d+1) * ε = c := mul_div_cancel₀ c (by positivity)
    linarith
  have hmin := h2 k M hk hm ε he
  obtain ⟨X,⟨hx,hN⟩,ha,hb⟩ :=
    (((eventually_gt_atTop (1 : ℕ)).and (eventually_ge_atTop N)).and (hmaj.and hmin)).exists
  let q := k * (2 ^ (M+1) * X) ^ k + 1
  let P (i : Fin M) (j : Fin k) :=
    let d := if j.val = 0 then i.val else M
    (Ioc (2 ^ d * X) (2 ^ (d+1) * X)).filter Nat.Prime
  let major := univ.filter fun r : ZMod q =>
    ∃ b ∈ Icc 1 X, (r * b).val ≤ X ∨ (-(r * b)).val ≤ X
  let W (i : Fin M) (n r : ZMod q) := ZMod.stdAddChar (r * (-n)) *
    ∏ j, ∑ p ∈ P i j, ZMod.stdAddChar (r * (↑(p ^ k) : ZMod q))
  let A (i : Fin M) (n : ZMod q) := ∑ r ∈ major, W i n r
  let B (i : Fin M) (n : ZMod q) := ∑ r ∈ univ \ major, W i n r
  let s := (q : ℝ) ^ M * (X : ℝ) ^ k / (Real.log X) ^ (k*M)
  have hs : 0 < s := by
    have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
    have hX : 0 < X := by omega
    unfold s q
    positivity
  obtain ⟨n,hn⟩ := mixed A B s c ε hs budget ha hb
  have nz (i : Fin M) : (∑ r, W i n r) ≠ 0 := by
    have h := hn i
    unfold A B at h
    rw [Finset.sum_sdiff (Finset.subset_univ major)] at h
    exact h
  have hp (i : Fin M) (j : Fin k) (p : ℕ) (h : p ∈ P i j) :
      p.Prime ∧ 2 ^ i.val * X < p ∧ p ≤ 2 ^ (M+1) * X ∧
        (j.val = 0 → p ≤ 2 ^ (i.val+1) * X) := by
    obtain ⟨hp,pr⟩ := Finset.mem_filter.mp h
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hp
    have mono {a b : ℕ} (lt : a ≤ b) : 2 ^ a * X ≤ 2 ^ b * X :=
      Nat.mul_le_mul_right X (Nat.pow_le_pow_right (by decide) lt)
    by_cases e : j.val = 0
    · simp only [if_pos e] at l u
      exact ⟨pr,l,u.trans (mono (Nat.add_le_add_right i.isLt.le _)),fun _ => u⟩
    · simp only [if_neg e] at l u
      exact ⟨pr,(mono i.isLt.le).trans_lt l,u,fun heq => (e heq).elim⟩
  obtain ⟨le,S,hS,sol⟩ := from_frequency (by omega : 0 < k) hm (Nat.lt_succ_self _) n P hp nz
  exact ⟨n.val,hN.trans le,S,hS,sol⟩

end OMA.R_Erdos979_erdos_979_R2_H2_R1_H2_R1
