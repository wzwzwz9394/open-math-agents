import OMAReductions.R_oeis_a254617_R2_H2_R1
import Mathlib

/-! # Two Fourier estimates for even multiplicities of A254574 -/

-- Reduction oeis-a254617.R2.H2.R1.H1.R1 of step oeis-a254617.R2.H2.R1.H1
-- Credit: @kumagi

-- Source: https://oeis.org/A254617 and https://oeis.org/A254574
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/360950

namespace OMA.R_oeis_a254617_R2_H2_R1_H1_R1

open Finset

/-
Use the nonconstant Fourier modes modulo 2n on the values of the
representation function in [1,n²]. A lower bound for the unweighted
sum detects the class n. An upper bound for the weighted sum limits
the total contribution of the higher odd multiples. We supply the zero modes by
counting a pair of boxes containing the ternary lattice points.

If C is the number of indices in this class and W their total weight,
H1 yields 6C > n. The box bound and H2 yield 32W ≤ 15n². Comparing
W with 3nC gives more than n/64 indices of weight exactly n. Neither
nonconstant Fourier estimate is proved here.
-/

/-- Unweighted lower discrepancy estimate. -/
def H1 : Prop :=
  ∀ n : ℕ, 2056 < n → Even n →
    let R : ℕ → ℕ := fun m => {q : ℕ × ℤ × ℤ |
      0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 % 6 = 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 % 6 = 5 ∧
      3 * (q.1 : ℤ)^2 + q.2.1^2 + q.2.2^2 = 24 * (m : ℤ) + 5}.ncard
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * (n : ℂ)))
    (-2) * (n : ℝ)^2 < 3 *
      (∑ j ∈ Ico 1 (2*n), ∑ m ∈ Icc 1 (n^2),
        (ζ ^ ((R m + n)*j)).re)

/-- Upper discrepancy estimate weighted by the number of representations. -/
def H2 : Prop :=
  ∀ n : ℕ, 2056 < n → Even n →
    let R : ℕ → ℕ := fun m => {q : ℕ × ℤ × ℤ |
      0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 % 6 = 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 % 6 = 5 ∧
      3 * (q.1 : ℤ)^2 + q.2.1^2 + q.2.2^2 = 24 * (m : ℤ) + 5}.ncard
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * (n : ℂ)))
    16 *
      (∑ j ∈ Ico 1 (2*n), ∑ m ∈ Icc 1 (n^2),
        (R m : ℝ) * (ζ ^ ((R m + n)*j)).re) ≤ (n : ℝ)^3

theorem box_card (n : ℕ) :
    8 * (((range n ×ˢ range (5*n/6) ×ˢ range (5*n/6)) ∪
      (Ico n (3*n/2) ×ˢ range (3*n/5) ×ˢ range (3*n/5))).card) ≤ 7*n^3 := by
  refine (Nat.mul_le_mul_left 8 (Finset.card_union_le _ _)).trans ?_
  simp only [card_product, card_range, Nat.card_Ico]
  have a : 36*((5*n/6)*(5*n/6)) ≤ 25*n^2 := by
    nlinarith [Nat.pow_le_pow_left (show 6*(5*n/6) ≤ 5*n by omega) 2]
  have b : 25*((3*n/5)*(3*n/5)) ≤ 9*n^2 := by
    nlinarith [Nat.pow_le_pow_left (show 5*(3*n/5) ≤ 3*n by omega) 2]
  have c : 2*(3*n/2-n) ≤ n := by omega
  nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n b,
    Nat.mul_le_mul_right ((3*n/5)*(3*n/5)) c]

theorem coordinates {n m : ℕ} {u : ℕ} {a b : ℤ}
    (hn : 2056 < n) (he : Even n) (hm : m ≤ n^2)
    (ha : 0 < a) (ha' : a % 6 = 1) (hb : -1 ≤ b) (hb' : b % 6 = 5)
    (eq : 3*(u : ℤ)^2+a^2+b^2 = 24*(m : ℤ)+5) :
    let x := u/2
    let y := a.toNat/6
    let z := (b+1).toNat/6
    (x,y,z) ∈ ((range n ×ˢ range (5*n/6) ×ˢ range (5*n/6)) ∪
      (Ico n (3*n/2) ×ˢ range (3*n/5) ×ˢ range (3*n/5))) ∧
    3*(2*(x : ℤ)+1)^2+(6*(y : ℤ)+1)^2+(6*(z : ℤ)-1)^2 = 24*(m : ℤ)+5 := by
  dsimp only
  have odd : (u : ℤ) % 2 = 1 := by
    have h := congrArg (fun w : ℤ => w % 2) eq
    have e : a % 2 = 1 := by omega
    have f : b % 2 = 1 := by omega
    by_contra h'
    have g : (u : ℤ) % 2 = 0 := by omega
    norm_num [Int.add_emod, Int.mul_emod, sq, e, f, g] at h
  refine ⟨?_, ?_⟩
  · have cap : 3*(u : ℤ)^2+a^2+b^2 ≤ 24*(n : ℤ)^2+5 := by
      have h : (m : ℤ) ≤ (n : ℤ)^2 := by exact_mod_cast hm
      linarith
    have big : (2056 : ℤ) < n := by omega
    simp only [mem_union, mem_product, mem_range, mem_Ico]
    by_cases hu : u/2 < n
    · have bound (v : ℤ) (hv : v^2 ≤ 24*(n : ℤ)^2+5) : v+7 < 5*(n : ℤ) := by
        by_contra! h
        nlinarith [sq_nonneg ((n : ℤ)-2056)]
      have l := bound a (by nlinarith [sq_nonneg (u : ℤ),sq_nonneg b])
      have r := bound b (by nlinarith [sq_nonneg (u : ℤ),sq_nonneg a])
      exact Or.inl ⟨hu,by omega,by omega⟩
    · have us : (u : ℤ) < 3*(n : ℤ) := by
        by_contra! h
        nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg ((n : ℤ)-2056)]
      have hu' : 2*(n : ℤ) ≤ u := by omega
      have bound (v : ℤ) (hv : v^2 ≤ 12*(n : ℤ)^2+5) : 5*(v+7) < 18*(n : ℤ) := by
        by_contra! h
        nlinarith [sq_nonneg ((n : ℤ)-2056)]
      have l := bound a (by nlinarith [sq_nonneg b])
      have r := bound b (by nlinarith [sq_nonneg a])
      rw [Nat.even_iff] at he
      exact Or.inr ⟨⟨by omega,by omega⟩,by omega,by omega⟩
  · rw [show 2*((u/2 : ℕ) : ℤ)+1=u by omega,
        show 6*((a.toNat/6 : ℕ) : ℤ)+1=a by omega,
        show 6*(((b+1).toNat/6 : ℕ) : ℤ)-1=b by omega]
    exact eq

/-- Each point determines its level m. The total count is at most the
sum of the two box volumes, bounded by 7n³/8. -/
theorem total_mass {n : ℕ} (hn : 2056 < n) (he : Even n) :
    8 * (∑ m ∈ Icc 1 (n^2), {q : ℕ × ℤ × ℤ |
      0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 % 6 = 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 % 6 = 5 ∧
      3 * (q.1 : ℤ)^2 + q.2.1^2 + q.2.2^2 = 24 * (m : ℤ) + 5}.ncard) ≤ 7*n^3 := by
  let B := ((range n ×ˢ range (5*n/6) ×ˢ range (5*n/6)) ∪
      (Ico n (3*n/2) ×ˢ range (3*n/5) ×ˢ range (3*n/5)))
  let Q (q : ℕ × ℕ × ℕ) : ℤ :=
    3*(2*(q.1 : ℤ)+1)^2+(6*(q.2.1 : ℤ)+1)^2+(6*(q.2.2 : ℤ)-1)^2
  let F (m : ℕ) := B.filter (fun q => Q q = 24*(m : ℤ)+5)
  have dis : (↑(Icc 1 (n^2)) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro q hi hj
    have h := (Finset.mem_filter.mp hi).2
    have g := (Finset.mem_filter.mp hj).2
    exact ne (by omega)
  have sub : (Icc 1 (n^2)).biUnion F ⊆ B := by
    intro q h
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hm).1
  have cnt : ∑ m ∈ Icc 1 (n^2), (F m).card ≤ B.card := by
    rw [← card_biUnion dis]
    exact card_le_card sub
  refine le_trans (Nat.mul_le_mul_left 8 (le_trans ?_ cnt)) (box_card n)
  apply sum_le_sum
  intro m hm
  rw [← Set.ncard_coe_finset]
  let f : ℕ × ℤ × ℤ → ℕ × ℕ × ℕ :=
    fun q => (q.1/2,q.2.1.toNat/6,(q.2.2+1).toNat/6)
  apply Set.ncard_le_ncard_of_injOn f
  · rintro ⟨u,a,b⟩ ⟨_,ha,ha',hb,hb',eq⟩
    exact mem_filter.mpr (coordinates hn he (mem_Icc.mp hm).2 ha ha' hb hb' eq)
  · rintro ⟨u,a,b⟩ ⟨_,ha,ha',hb,hb',eq⟩ ⟨v,c,d⟩ ⟨_,hc,hc',hd,hd',eq'⟩ h
    dsimp only at ha ha' hb hb' hc hc' hd hd' eq eq'
    simp only [f, Prod.mk.injEq] at h ⊢
    have ac : a=c := by omega
    have bd : b=d := by omega
    subst c d
    have uv : u=v := by
      have sqeq : (u : ℤ)^2 = (v : ℤ)^2 := by linarith
      have hv := (sq_eq_sq_iff_eq_or_eq_neg.mp sqeq)
      omega
    exact ⟨uv,rfl,rfl⟩

theorem modes {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*n)) (r : ℕ) :
    1 + (∑ j ∈ Ico 1 (2*n), (ζ ^ ((r+n)*j)).re) =
      if 2*n ∣ r+n then (2 : ℝ)*n else 0 := by
  have split := sum_range_add_sum_Ico (fun j => (ζ ^ ((r+n)*j)).re)
    (show 1 ≤ 2*n by omega)
  simp only [sum_range_one, mul_zero, pow_zero, Complex.one_re] at split
  rw [split]
  simp only [pow_mul, ← Complex.re_sum]
  split_ifs with h
  · rw [(hz.pow_eq_one_iff_dvd _).mpr h]
    simp
  · have nz : ζ^(r+n)-1 ≠ 0 :=
      sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd _).mp h)
    have eq := geom_sum_mul (ζ^(r+n)) (2*n)
    rw [← pow_mul, mul_comm (r+n), pow_mul, hz.pow_eq_one, one_pow, sub_self] at eq
    rw [(mul_eq_zero.mp eq).resolve_right nz, Complex.zero_re]

theorem detect {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*n)) (r : ℕ) :
    (3*(n : ℝ)-r) * (1 + ∑ j ∈ Ico 1 (2*n), (ζ ^ ((r+n)*j)).re) ≤
      4*(n : ℝ)^2 * (if r = n then 1 else 0) := by
  rw [modes hn hz]
  by_cases e : r=n
  · subst r
    rw [if_pos (by rw [two_mul] : 2*n ∣ n+n), if_pos rfl]
    exact le_of_eq (by ring)
  rw [if_neg e, mul_zero]
  split_ifs with h
  · obtain ⟨k,hk⟩ := h
    have lk : 2 ≤ k := by
      by_contra! h'
      interval_cases k <;> simp at hk <;> omega
    have big : 3*n ≤ r := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by exact_mod_cast big)) (by positivity)
  · simp

/-- A lower bound for the number of exact hits, valid for any histogram.
The negative contributions of the higher odd multiples need no cutoff. -/
theorem sieve {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*n))
    (R : ℕ → ℕ) (S : Finset ℕ) :
    3*(n : ℝ) * ((S.card : ℝ) +
      ∑ j ∈ Ico 1 (2*n), ∑ m ∈ S, (ζ ^ ((R m+n)*j)).re) -
      ((∑ m ∈ S, (R m : ℝ)) +
        ∑ j ∈ Ico 1 (2*n), ∑ m ∈ S, (R m : ℝ) * (ζ ^ ((R m+n)*j)).re) ≤
      4*(n : ℝ)^2 * ((S.filter fun m => R m = n).card : ℝ) := by
  let f (m j : ℕ) := (ζ ^ ((R m+n)*j)).re
  let J := Ico 1 (2*n)
  calc
    _ = ∑ m ∈ S, (3*(n : ℝ) - R m) * (1 + ∑ j ∈ J, f m j) := by
      rw [sum_comm (s:=Ico 1 (2*n)) (t:=S), sum_comm (s:=Ico 1 (2*n)) (t:=S)]
      simp only [sub_mul, mul_add, mul_one, sum_sub_distrib, sum_add_distrib,
        sum_const, nsmul_eq_mul, ← mul_sum, f, J]
      ring
    _ ≤ ∑ m ∈ S, 4*(n : ℝ)^2 * (if R m = n then 1 else 0) :=
      sum_le_sum fun m _ => detect hn hz (R m)
    _ = _ := by rw [← mul_sum, sum_boole]

/-- Conditional positive multiplicity in the initial quadratic interval. -/
theorem many_hits (low : H1) (high : H2) {n : ℕ} (hn : 2056 < n) (he : Even n) :
    let R : ℕ → ℕ := fun m => {q : ℕ × ℤ × ℤ |
      0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 % 6 = 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 % 6 = 5 ∧
      3 * (q.1 : ℤ)^2 + q.2.1^2 + q.2.2^2 = 24 * (m : ℤ) + 5}.ncard
    n < 64 * ((Icc 1 (n^2)).filter fun m => R m = n).card := by
  let R : ℕ → ℕ := fun m => {q : ℕ × ℤ × ℤ |
      0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 % 6 = 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 % 6 = 5 ∧
      3 * (q.1 : ℤ)^2 + q.2.1^2 + q.2.2^2 = 24 * (m : ℤ) + 5}.ncard
  let S := Icc 1 (n^2)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * (n : ℂ)))
  have hz : IsPrimitiveRoot ζ (2*n) := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp (2*n) (by omega)
  have hk := sieve (by omega : 0 < n) hz R S
  have card : (S.card : ℝ) = (n : ℝ)^2 := by simp [S, Nat.card_Icc]
  rw [card] at hk
  have mass : 8 * (∑ m ∈ S, (R m : ℝ)) ≤ 7*(n : ℝ)^3 := by
    exact_mod_cast total_mass hn he
  have l : -2*(n : ℝ)^2 < 3 * (∑ j ∈ Ico 1 (2*n), ∑ m ∈ S,
      (ζ ^ ((R m+n)*j)).re) := low n hn he
  have h : 16 * (∑ j ∈ Ico 1 (2*n), ∑ m ∈ S,
      (R m : ℝ) * (ζ ^ ((R m+n)*j)).re) ≤ (n : ℝ)^3 := high n hn he
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have out : (n : ℝ) < 64 * ((S.filter fun m => R m = n).card : ℝ) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (n : ℝ))
    linarith [mul_lt_mul_of_pos_left l np]
  exact_mod_cast out

theorem main : H1 → H2 → OMA.R_oeis_a254617_R2_H2_R1.H1 := by
  intro low high n hn he
  have h := many_hits low high hn he
  dsimp only at h
  have pos := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  obtain ⟨m,hm⟩ := card_pos.mp pos
  obtain ⟨hi,eq⟩ := mem_filter.mp hm
  exact ⟨m,(mem_Icc.mp hi).1,eq⟩

end OMA.R_oeis_a254617_R2_H2_R1_H1_R1
