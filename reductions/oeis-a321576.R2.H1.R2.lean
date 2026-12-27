import OMAReductions.R_oeis_a321576_R2

-- Reduction oeis-a321576.R2.H1.R2 of step oeis-a321576.R2.H1
-- Credit: @winsid96

/-!
# A bounded determinant test for the prime-square case of A321576

Write M = 2^p - 1. At a prime r dividing M, being one modulo p²
is equivalent to a representation by two short fractions.

Start with a p-th root of 2 modulo r. Thue's lemma gives a short pair
(a,b) representing a root as a/b. Minimize |b| over all roots. Doubling
preserves the root equation, so b is odd and we can take |2a| ≥ √r.
Now take a short pair (c,d) for twice that root. The determinant
2ad - bc is divisible by r and has absolute value strictly between 0
and 3r. If its magnitude is 2r, then c is even. Halve the second
column when d is even. Otherwise add or subtract the first column
before halving, choosing the sign to keep the numerator short.
This always gives |2ad-bc| = r with all four squares less than r.

A prime factor below 6p²+1 already supplies the desired divisor.
In the remaining composite case only factors up to √M need testing,
so the four entries have fourth powers smaller than M.

The first-layer argument follows @JinhyeokYun's reduction of the
prime-power case. The cyclic group argument is from @mkieffer1107.
The short pair lemma is adapted from @luciusacarr.
-/

namespace OMA.R_oeis_a321576_R2_H1_R2

open Nat

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/oeis-a286885.R1.H1.lean#L36-L67 (via LTS Wiki)
-- Credit: @luciusacarr
lemma thue (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 < p ∧ y ^ 2 < p ∧ ((x : ZMod p) = a * y) := by
  set s := Nat.sqrt p with hs
  have hs1 : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have hs2 : s * s ≤ p := Nat.sqrt_le p
  have hsq : s * s ≠ p := by
    intro h
    have := hp.out
    rw [← h] at this
    have hs1' : s ≠ 1 := by intro h1; rw [h1,one_mul] at this; exact Nat.not_prime_one this
    exact Nat.not_prime_mul hs1' hs1' this
  let f : Fin (s + 1) × Fin (s + 1) → ZMod p := fun uv => (uv.1 : ZMod p) - a * (uv.2 : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]; exact hs1
  obtain ⟨⟨u, v⟩, ⟨u', v'⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have key : ∀ m n : Fin (s + 1), ((m : ℤ) - n) ^ 2 < p := fun m n => by
    have hm := m.isLt; have hn := n.isLt
    have : |(m : ℤ) - n| ≤ s := by rw [abs_le]; constructor <;> omega
    have : ((m : ℤ) - n) ^ 2 ≤ (s : ℤ) * s := by
      rw [← sq_abs, sq]; exact mul_le_mul this this (abs_nonneg _) (by positivity)
    have : (s : ℤ) * s < p := by exact_mod_cast lt_of_le_of_ne hs2 hsq
    linarith
  refine ⟨(u : ℤ) - u', (v : ℤ) - v', ?_, key _ _, key _ _, ?_⟩
  · by_contra hc
    push Not at hc
    apply hne
    have h1 : (u : ℕ) = u' := by omega
    have h2 : (v : ℕ) = v' := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · have : (u : ZMod p) - a * v = u' - a * v' := heq
    push_cast
    linear_combination this

end

section

variable {p r : ℕ} [Fact r.Prime]

lemma short_nonzero {b : ℤ} (hb : b ≠ 0) (hs : b^2 < (r : ℤ)) : (b : ZMod r) ≠ 0 := by
  intro hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd b r).mp hz
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [← Int.natAbs_sq] at hs
  have : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have h' : (r : ℤ) ≤ (b.natAbs : ℤ) := by omega
  nlinarith

lemma short_pair (x : ZMod r) (hx : x ≠ 0) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a^2 < (r : ℤ) ∧ b^2 < (r : ℤ) ∧
      (a : ZMod r) = x * b := by
  obtain ⟨a,b,e,ha,hb,h⟩ := thue r x
  have bn : b ≠ 0 := by
    rintro rfl
    exact short_nonzero (r := r) (e.resolve_right (not_not.mpr rfl)) ha (by simpa using h)
  have an : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hx (short_nonzero bn hb) (by simpa using h.symm)
  exact ⟨a,b,an,bn,ha,hb,h⟩

/-- Rotations can move the numerator into the top half of the box
without changing the denominator. -/
lemma enlarge (h2 : (2 : ZMod r)^p = 1) (a b : ℤ) (x : ZMod r) (hx : x^p = 2)
    (ha : a ≠ 0) (small : a^2 < (r : ℤ)) (eq : (a : ZMod r) = x*b) :
    ∃ (y : ZMod r) (u : ℤ), y^p = 2 ∧ u ≠ 0 ∧ u^2 < (r : ℤ) ∧
      (r : ℤ) ≤ (2*u)^2 ∧ (u : ZMod r) = y*b := by
  by_cases h : (r : ℤ) ≤ (2*a)^2
  · exact ⟨x,a,hx,ha,small,h,eq⟩
  · exact enlarge h2 (2*a) b (2*x) (by rw [mul_pow,h2,one_mul,hx])
      (mul_ne_zero (by decide) ha) (lt_of_not_ge h) (by push_cast; rw [eq,mul_assoc])
termination_by r - a.natAbs
decreasing_by
  have hpos := Int.natAbs_pos.mpr ha
  rw [← Int.natAbs_sq] at small
  have hlt : (a.natAbs : ℤ) < (r : ℤ) := by nlinarith
  rw [Int.natAbs_mul]
  norm_num
  omega

end

section

variable {p r : ℕ} [Fact r.Prime]

/-- Minimise the denominator over all roots. It must be odd since
halving an even denominator just doubles the root. -/
theorem canonical_pair (hp : p ≠ 0) (h2 : (2 : ZMod r)^p = 1) (hn : (2 : ZMod r) ≠ 0)
    (root : ∃ x : ZMod r, x^p = 2) :
    ∃ (x : ZMod r) (a b : ℤ), x^p = 2 ∧ (a : ZMod r) = x*b ∧
      a^2 < (r : ℤ) ∧ b^2 < (r : ℤ) ∧ b ≠ 0 ∧ ¬ (2 : ℤ) ∣ b ∧ (r : ℤ) ≤ (2*a)^2 ∧
      ∀ (y : ZMod r) (c d : ℤ), y^p = 2 → (c : ZMod r) = y*d →
        c^2 < (r : ℤ) → d^2 < (r : ℤ) → d ≠ 0 → b.natAbs ≤ d.natAbs := by
  classical
  let P (n : ℕ) := ∃ (x : ZMod r) (a b : ℤ),
    x^p = 2 ∧ (a : ZMod r) = x*b ∧ a^2 < (r : ℤ) ∧ b^2 < (r : ℤ) ∧ b ≠ 0 ∧ b.natAbs = n
  have witness : ∃ n, P n := by
    obtain ⟨x,hx⟩ := root
    have xp : x ≠ 0 := by
      intro e
      rw [e,zero_pow hp] at hx
      exact hn hx.symm
    obtain ⟨a,b,_,bn,ha,hb,h⟩ := short_pair x xp
    exact ⟨_,x,a,b,hx,h,ha,hb,bn,rfl⟩
  obtain ⟨x,a,b,hx,eq,ha,hb,bn,hm⟩ := Nat.find_spec witness
  have least : ∀ (y : ZMod r) (c d : ℤ), y^p = 2 → (c : ZMod r) = y*d →
      c^2 < (r : ℤ) → d^2 < (r : ℤ) → d ≠ 0 → b.natAbs ≤ d.natAbs := by
    intro y c d hy he hc hd dn
    rw [hm]
    exact Nat.find_min' witness ⟨y,c,d,hy,he,hc,hd,dn,rfl⟩
  have odd : ¬ (2 : ℤ) ∣ b := by
    rintro ⟨k,hk⟩
    have h := least (2*x) a k (by rw [mul_pow,h2,one_mul,hx]) (by
      rw [eq,hk]; push_cast; ring) ha (by rw [hk] at hb; nlinarith) (by omega)
    omega
  have an : a ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at eq
    have xn : x ≠ 0 := by
      intro h
      rw [h,zero_pow hp] at hx
      exact hn hx.symm
    exact mul_ne_zero xn (short_nonzero bn hb) eq.symm
  obtain ⟨y,u,hy,_,hu,large,e⟩ := enlarge h2 a b x hx an ha eq
  exact ⟨y,u,b,hy,e,hu,hb,bn,odd,large,least⟩

end

section

lemma determinant_size {r a b c d : ℤ} (hr : 0 < r) (hb : b ≠ 0)
    (ha : a^2 < r) (hc : c^2 < r) (hd : d^2 < r)
    (large : r ≤ (2*a)^2) (bd : b^2 ≤ d^2) (div : r ∣ 2*a*d - b*c) :
    |2*a*d - b*c| = r ∨ |2*a*d - b*c| = 2*r := by
  have nz : 2*a*d - b*c ≠ 0 := by
    intro zero
    have lt : (b*c)^2 < (2*a*d)^2 := by
      rw [mul_pow,mul_pow (2*a)]
      have hb' := sq_pos_of_ne_zero hb
      calc
        _ < b^2 * (2*a)^2 := mul_lt_mul_of_pos_left (hc.trans_le large) hb'
        _ ≤ d^2 * (2*a)^2 := mul_le_mul_of_nonneg_right bd (sq_nonneg _)
        _ = _ := mul_comm _ _
    rw [sub_eq_zero.mp zero] at lt
    exact lt_irrefl _ lt
  have upper : |2*a*d - b*c| < 3*r := by
    rw [abs_lt]
    constructor
    · nlinarith [sq_nonneg (a+d),sq_nonneg (b-c)]
    · nlinarith [sq_nonneg (a-d),sq_nonneg (b+c)]
  have hdvd : r ∣ |2*a*d - b*c| := by
    rw [← Int.natCast_natAbs]
    exact Int.dvd_natAbs.mpr div
  obtain ⟨k,hk⟩ := hdvd
  have pos := abs_pos.mpr nz
  have lo : 0 < k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hr.le h
    linarith
  have hi : k < 3 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hr.le
    linarith
  rcases (show k = 1 ∨ k = 2 by omega) with h|h
  · left; rw [hk,h,mul_one]
  · right; rw [hk,h,mul_comm]

end

section

/-- If the initial determinant has a factor two, replace the second
column by a half-integral combination which has integral coefficients
in both coordinates. Choose its sign so the numerator stays short. -/
lemma halve_column {a b k d r : ℤ} (ha : a^2 < r) (hb : b^2 < r)
    (hk : (2*k)^2 < r) (hd : d^2 < r) (odd : ¬ (2 : ℤ) ∣ b) :
    ∃ j c e : ℤ, c = k+j*a ∧ 2*e = d+j*b ∧ c^2 < r ∧ e^2 < r := by
  by_cases even : (2 : ℤ) ∣ d
  · obtain ⟨e,he⟩ := even
    exact ⟨0,k,e,by ring,by omega,by nlinarith,by rw [he] at hd; nlinarith⟩
  have sm : (k+a)^2 < r ∨ (k-a)^2 < r := by
    by_contra! h
    have pos : 0 < r := by nlinarith
    have lo : 0 < r-(k^2-a^2) := by nlinarith
    have hi : 0 < r+(k^2-a^2) := by nlinarith
    have prod := mul_le_mul h.1 h.2 pos.le (sq_nonneg _)
    nlinarith only [prod,mul_pos lo hi]
  rcases sm with h|h
  · have he : 2*((d+b)/2) = d+b := by omega
    refine ⟨1,k+a,(d+b)/2,by ring,by simpa using he,h,?_⟩
    nlinarith [sq_nonneg (d-b),congrArg (fun z : ℤ => z^2) he]
  · have he : 2*((d-b)/2) = d-b := by omega
    refine ⟨-1,k-a,(d-b)/2,by ring,by simpa [sub_eq_add_neg] using he,h,?_⟩
    nlinarith [sq_nonneg (d+b),congrArg (fun z : ℤ => z^2) he]

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/oeis-a321576.R1.H1.R1.lean#L36-L45 (via LTS Wiki)
-- Credit: @JinhyeokYun
theorem product_neutral {m n : ℕ} (hn : n ≠ 0)
    (h : ∀ r, r.Prime → r ∣ n → r ≡ 1 [MOD m]) : n ≡ 1 [MOD m] := by
  induction n using induction_on_primes with
  | zero => contradiction
  | one => rfl
  | prime_mul r a hr ih =>
    have h₁ := h r hr (dvd_mul_right r a)
    have h₂ := ih (by rintro rfl; simp at hn)
      (fun t ht ht' => h t ht (ht'.trans (dvd_mul_left a r)))
    simpa using h₁.mul h₂

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/oeis-a321576.R1.H1.R1.lean#L47-L57 (via LTS Wiki)
-- Credit: @JinhyeokYun
theorem pow_sub_one_dvd_iff {r m : ℕ} :
    r ∣ 2^m-1 ↔ (2 : ZMod r)^m=1 := by
  have he : 2^m-1+1 = 2^m := Nat.sub_add_cancel Nat.one_le_two_pow
  have hmz : ((2^m-1 : ℕ) : ZMod r)+1 = (2 : ZMod r)^m := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t : ZMod r)) he
  rw [← ZMod.natCast_eq_zero_iff]
  constructor <;> intro h
  · rw [← hmz,h,zero_add]
  · rw [h] at hmz
    exact add_right_cancel (show ((2^m-1 : ℕ) : ZMod r)+1=0+1 by simpa using hmz)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/oeis-a321576.R1.H1.R1.lean#L61-L81 (via LTS Wiki)
-- Credit: @JinhyeokYun
theorem square_layer {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hdiv : r ∣ 2^(p^2)-1) : r ∣ 2^p-1 ∨ r ≡ 1 [MOD p^2] := by
  let _ : Fact r.Prime := ⟨hr⟩
  have powpos : 0 < p^2 := pow_pos hp.pos _
  have hall := pow_sub_one_dvd_iff.mp hdiv
  have hnz : (2 : ZMod r) ≠ 0 := by
    intro hz
    rw [hz,zero_pow powpos.ne'] at hall
    exact zero_ne_one hall
  obtain ⟨i,hi,ho⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hall)
  by_cases small : i ≤ 1
  · left
    apply pow_sub_one_dvd_iff.mpr
    apply (orderOf_dvd_iff_pow_eq_one).mp
    rw [ho]
    simpa only [pow_one] using Nat.pow_dvd_pow p small
  · right
    have htwo : i=2 := by omega
    have horder := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)
    rw [ho,htwo] at horder
    exact ((Nat.modEq_iff_dvd' hr.one_lt.le).mpr horder).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/oeis-a321576.R1.H1.R1.lean#L110-L134 (via LTS Wiki)
-- Credit: @JinhyeokYun
theorem small_factor {n m : ℕ} (hn : 0 < n) (whole : n ≡ 1 [MOD m])
    (exists_bad : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬ (r ≡ 1 [MOD m])) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r^2 ≤ n ∧ ¬ (r ≡ 1 [MOD m]) := by
  obtain ⟨r,hr,hd,hbad⟩ := exists_bad
  by_cases small : r^2 ≤ n
  · exact ⟨r,hr,hd,small,hbad⟩
  obtain ⟨a,ha⟩ := hd
  have ha0 : 0 < a := by
    by_contra! hz
    have az : a = 0 := by omega
    rw [ha,az,mul_zero] at hn
    exact (Nat.lt_irrefl 0) hn
  have alt : a < r := by
    by_contra! h
    exact small (by rw [ha,pow_two]; exact Nat.mul_le_mul_left _ h)
  have comp : ∃ t : ℕ, t.Prime ∧ t ∣ a ∧ ¬ (t ≡ 1 [MOD m]) := by
    by_contra! all
    have ha1 := product_neutral ha0.ne' all
    have hprod : n ≡ r [MOD m] := by simpa [ha] using ha1.mul_left r
    exact hbad (hprod.symm.trans whole)
  obtain ⟨t,ht,htd,hnt⟩ := comp
  have ht' := Nat.le_of_dvd ha0 htd
  refine ⟨t,ht,htd.trans (ha ▸ dvd_mul_left a r),?_,hnt⟩
  rw [ha,pow_two]
  exact Nat.mul_le_mul (ht'.trans alt.le) ht'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/oeis-a321576.R3.lean#L118-L127 (via LTS Wiki)
-- Credit: @mkieffer1107
theorem root_in_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p : ℕ} (hp : 0 < p) (hcard : p * p ∣ Nat.card G) (u : G) (hu : u ^ p = 1) :
    ∃ v : G, v ^ p = u := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨k, hk⟩ := show u ∈ Submonoid.powers g from mem_powers_iff_mem_zpowers.2 (hg u)
  change g ^ k = u at hk
  have hd : orderOf g ∣ k * p := orderOf_dvd_of_pow_eq_one (by rwa [pow_mul, hk])
  rw [orderOf_eq_card_of_forall_mem_zpowers hg] at hd
  obtain ⟨e, he⟩ := Nat.dvd_of_mul_dvd_mul_right hp (hcard.trans hd)
  exact ⟨g ^ e, by rw [← pow_mul, mul_comm e p, ← he, hk]⟩

end

section

variable {p r : ℕ} [Fact r.Prime]

lemma cast_eq {a b : ℤ} {x : ZMod r} (hx : x^p = 2) (h : (a : ZMod r) = x*b) :
    (r : ℤ) ∣ a^p - 2*b^p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h,mul_pow,hx,sub_self]

/-- An integral basis with determinant exactly the prime modulus.
The two columns represent a root and its double. -/
theorem basis_of_root (hp : p ≠ 0) (h2 : (2 : ZMod r)^p = 1)
    (hn : (2 : ZMod r) ≠ 0) (root : ∃ x : ZMod r, x^p = 2) :
    ∃ a b c d : ℤ, a^2 < (r : ℤ) ∧ (r : ℤ) ≤ (2*a)^2 ∧
      ¬ (2 : ℤ) ∣ b ∧ b^2 ≤ d^2 ∧ d^2 < (r : ℤ) ∧ c^2 < (r : ℤ) ∧
      |2*a*d - b*c| = (r : ℤ) ∧
      (r : ℤ) ∣ a^p - 2*b^p ∧ (r : ℤ) ∣ c^p - 2*d^p := by
  obtain ⟨x,a,b,hx,eq,ha,hb,bn,odd,large,least⟩ := canonical_pair hp h2 hn root
  have hy : (2*x)^p = 2 := by rw [mul_pow,h2,one_mul,hx]
  have yn : 2*x ≠ 0 := by
    intro e
    rw [e,zero_pow hp] at hy
    exact hn hy.symm
  obtain ⟨c,d,_,dn,hc,hd,eq'⟩ := short_pair (2*x) yn
  have bd : b^2 ≤ d^2 := by
    rw [← Int.natAbs_sq,← Int.natAbs_sq d]
    have le := least _ _ _ hy eq' hc hd dn
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) 2
  have div : (r : ℤ) ∣ 2*a*d - b*c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [eq,eq']
    ring
  have hr : 0 < (r : ℤ) := by exact_mod_cast (Fact.out : r.Prime).pos
  rcases determinant_size hr bn ha hc hd large bd div with h|h
  · exact ⟨a,b,c,d,ha,large,odd,bd,hd,hc,h,cast_eq hx eq,cast_eq hy eq'⟩
  · have even : (2 : ℤ) ∣ b*c := by
      have twice : (2 : ℤ) ∣ 2*a*d := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have e : (2 : ℤ) ∣ 2*a*d-b*c := by
        apply Int.dvd_natAbs.mp
        rw [Int.natCast_natAbs,h]
        exact dvd_mul_right _ _
      exact (dvd_sub_right twice).mp e
    obtain ⟨k,hk⟩ := (Int.prime_two.dvd_mul.mp even).resolve_left odd
    rw [hk] at h hc eq'
    have newEq : (k : ZMod r) = x*d := by
      apply mul_left_cancel₀ hn
      push_cast at eq'
      rw [eq',mul_assoc]
    obtain ⟨j,u,v,hu,hv,su,sv⟩ := halve_column ha hb hc hd odd
    have eqv : (u : ZMod r) = (2*x)*v := by
      have rel : 2*(v : ZMod r) = d+(j : ZMod r)*b := by
        simpa using congrArg (fun z : ℤ => (z : ZMod r)) hv
      rw [hu]
      push_cast
      rw [newEq,eq,show (2*x)*v = x*(2*(v : ZMod r)) by ring,rel]
      ring
    have size : |2*a*v - b*u| = (r : ℤ) := by
      have det : 2*a*d-b*(2*k) = 2*(2*a*v-b*u) := by
        rw [hu]
        linear_combination -2*a*hv
      rw [det,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at h
      omega
    have vn : v ≠ 0 := by
      rintro rfl
      have un : u = 0 := by
        by_contra ne
        exact short_nonzero ne su (by simpa using eqv)
      rw [un] at size
      simp at size
      omega
    have bv : b^2 ≤ v^2 := by
      rw [← Int.natAbs_sq,← Int.natAbs_sq v]
      have le := least _ _ _ hy eqv su sv vn
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) 2
    exact ⟨a,b,u,v,ha,large,odd,bv,sv,su,size,cast_eq hx eq,cast_eq hy eqv⟩

end

section

variable {p r : ℕ}

/-- At a prime divisor of the first layer, a local root exists exactly
when the prime is one modulo the square of the exponent. -/
theorem residue_iff (hp : p.Prime) (hr : r.Prime) (hd : r ∣ 2^p-1) :
    (r ≡ 1 [MOD p^2]) ↔ ∃ x : ZMod r, x^p = 2 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 := pow_sub_one_dvd_iff.mp hd
  have hn : (2 : ZMod r) ≠ 0 := by
    intro e
    rw [e,zero_pow hp.ne_zero] at h2
    exact zero_ne_one h2
  have h1 : (2 : ZMod r) ≠ 1 := by
    intro e
    have : (1 : ZMod r) + 1 = 1 + 0 := by simpa [one_add_one_eq_two] using e
    exact one_ne_zero (add_left_cancel this)
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' hr.one_le]
  constructor
  · intro good
    let u := Units.ofPowEqOne (2 : ZMod r) p h2 hp.ne_zero
    have card : p*p ∣ Nat.card (ZMod r)ˣ := by
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hr,← sq]
      exact good
    obtain ⟨v,hv⟩ := root_in_cyclic hp.pos card u (Units.pow_ofPowEqOne h2 hp.ne_zero)
    exact ⟨v,by simpa [u] using congrArg Units.val hv⟩
  · rintro ⟨x,hx⟩
    have xn : x ≠ 0 := by
      intro e
      rw [e,zero_pow hp.ne_zero] at hx
      exact hn hx.symm
    obtain ⟨i,le,eq⟩ := (Nat.dvd_prime_pow hp).mp
      (orderOf_dvd_of_pow_eq_one (show x^(p^2) = 1 by rw [sq,pow_mul,hx,h2]))
    by_cases small : i ≤ 1
    · have div : orderOf x ∣ p := by rw [eq]; simpa using Nat.pow_dvd_pow p small
      exact False.elim (h1 (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp div)))
    · rw [show i = 2 by omega] at eq
      rw [← eq]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one xn)

end

section

variable {p r : ℕ}

theorem basis_iff (hp : p.Prime) (hr : r.Prime) (hd : r ∣ 2^p-1) :
    (r ≡ 1 [MOD p^2]) ↔
    ∃ a b c d : ℤ, a^2 < (r : ℤ) ∧ (r : ℤ) ≤ (2*a)^2 ∧
      ¬ (2 : ℤ) ∣ b ∧ b^2 ≤ d^2 ∧ d^2 < (r : ℤ) ∧ c^2 < (r : ℤ) ∧
      |2*a*d - b*c| = (r : ℤ) ∧
      (r : ℤ) ∣ a^p - 2*b^p ∧ (r : ℤ) ∣ c^p - 2*d^p := by
  let _ : Fact r.Prime := ⟨hr⟩
  rw [residue_iff hp hr hd]
  constructor
  · have h2 := pow_sub_one_dvd_iff.mp hd
    apply basis_of_root hp.ne_zero h2
    intro e
    rw [e,zero_pow hp.ne_zero] at h2
    exact zero_ne_one h2
  · rintro ⟨a,b,c,d,_,_,odd,bd,hs,_,_,eq,_⟩
    have bn : b ≠ 0 := by intro e; exact odd (e ▸ dvd_zero _)
    have unit : (b : ZMod r) ≠ 0 := short_nonzero bn (bd.trans_lt hs)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at eq
    push_cast at eq
    refine ⟨(a : ZMod r) / b,?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ unit)]
    exact sub_eq_zero.mp eq

/-- A nontrivial divisor at the second layer forces a small prime obstruction
at the first layer, provided the entire first layer is one modulo p². -/
theorem small_obstruction (hp : p.Prime) (whole : 2^p-1 ≡ 1 [MOD p*p])
    (witness : ∃ d : ℕ, d ∣ 2^(p*p)-1 ∧ ¬ (d ≡ 1 [MOD p*p])) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 2^p-1 ∧ r^2 ≤ 2^p-1 ∧ ¬ (r ≡ 1 [MOD p^2]) := by
  have pos (k : ℕ) (hk : k ≠ 0) : 0 < 2^k-1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hk)
  rw [← sq] at whole witness
  apply small_factor (pos p hp.ne_zero) whole
  by_contra! all
  obtain ⟨d,hd,bad⟩ := witness
  apply bad
  have dn : 0 < d := Nat.pos_of_dvd_of_pos hd (pos _ (pow_ne_zero _ hp.ne_zero))
  apply product_neutral dn.ne'
  intro r hr hrd
  exact (square_layer hp hr (hrd.trans hd)).elim (all r hr) id

end

section

variable {p r : ℕ}

/-- Any prime divisor of the first layer which is one modulo p² has
coefficient 0 or 6 modulo 8 when written as 1 + k p². -/
theorem factor_gap (hp : p.Prime) (hr : r.Prime) (hd : r ∣ 2^p-1)
    (good : r ≡ 1 [MOD p^2]) :
    ∃ k : ℕ, 6 ≤ k ∧ (k % 8 = 0 ∨ k % 8 = 6) ∧ r = 1 + p^2*k := by
  let _ : Fact r.Prime := ⟨hr⟩
  have h2 := pow_sub_one_dvd_iff.mp hd
  have rn : r ≠ 2 := by
    rintro rfl
    have hz : (2 : ZMod 2) = 0 := by simpa using ZMod.natCast_self 2
    rw [hz,zero_pow hp.ne_zero] at h2
    exact zero_ne_one h2
  have pn : p ≠ 2 := by
    rintro rfl
    have : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp hd
    subst r
    exact (by decide : ¬ (3 ≡ 1 [MOD 2^2])) good
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two pn
  have mod8 := (ZMod.exists_sq_eq_two_iff rn).mp (by
    refine ⟨(2 : ZMod r)^(j+1),?_⟩
    rw [← pow_add,show j+1+(j+1) = p+1 by omega,pow_succ,h2,one_mul])
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hr.one_le).mp good.symm
  have eq : r = 1 + p^2*k := by have := hr.one_lt; omega
  have odd : p^2 % 8 = 1 := by
    rw [sq,Nat.mul_mod]
    have : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
    rcases this with e|e|e|e <;> rw [e]
  have rem : k%8 = 0 ∨ k%8 = 6 := by
    rw [eq,Nat.add_mod,Nat.mul_mod,odd,one_mul] at mod8
    omega
  have kn : k ≠ 0 := by
    rintro rfl
    simp at eq
    exact hr.ne_one eq
  exact ⟨k,by omega,rem,eq⟩

theorem small_prime (hp : p.Prime) (hr : r.Prime) (hd : r ∣ 2^p-1)
    (lt : r < 6*p^2+1) : ¬ (r ≡ 1 [MOD p^2]) := by
  intro good
  obtain ⟨k,hk,_,eq⟩ := factor_gap hp hr hd good
  nlinarith

end

/-- A determinant representation at the full Mersenne number forces it
to be composite. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
    let r : ℕ := 2^p-1
    (∃ a b c d : ℤ, a^2 < (r : ℤ) ∧ (r : ℤ) ≤ (2*a)^2 ∧
      ¬ (2 : ℤ) ∣ b ∧ b^2 ≤ d^2 ∧ d^2 < (r : ℤ) ∧ c^2 < (r : ℤ) ∧
      |2*a*d - b*c| = (r : ℤ) ∧
      (r : ℤ) ∣ a^p - 2*b^p ∧ (r : ℤ) ∣ c^p - 2*d^p) → ¬ r.Prime

/-- In the remaining composite case some small prime factor admits
no such representation. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → (2^p-1 ≡ 1 [MOD p*p]) → ¬ (2^p-1).Prime →
    (∀ q : ℕ, q.Prime → q ∣ 2^p-1 → 6*p^2+1 ≤ q) →
    ∃ r : ℕ, r.Prime ∧ r ∣ 2^p-1 ∧ r^2 ≤ 2^p-1 ∧
    ¬ (∃ a b c d : ℤ, a^2 < (r : ℤ) ∧ (r : ℤ) ≤ (2*a)^2 ∧
      ¬ (2 : ℤ) ∣ b ∧ b^2 ≤ d^2 ∧ d^2 < (r : ℤ) ∧ c^2 < (r : ℤ) ∧
      |2*a*d - b*c| = (r : ℤ) ∧
      (r : ℤ) ∣ a^p - 2*b^p ∧ (r : ℤ) ∣ c^p - 2*d^p)

/-- The two determinant statements together are necessary. -/
theorem converse (h : OMA.R_oeis_a321576_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro p hp r basis hr
    have whole := (basis_iff hp hr (dvd_refl r)).mpr basis
    rw [sq] at whole
    obtain ⟨s,hs,hd,_,bad⟩ := small_obstruction hp whole (h p hp whole)
    have e := (Nat.prime_dvd_prime_iff_eq hs hr).mp hd
    exact bad (by rw [e,sq]; exact whole)
  · intro p hp whole _ _
    obtain ⟨r,hr,hd,small,bad⟩ := small_obstruction hp whole (h p hp whole)
    exact ⟨r,hr,hd,small,fun basis => bad ((basis_iff hp hr hd).mpr basis)⟩

theorem main : H1 → H2 → OMA.R_oeis_a321576_R2.H1 := by
  intro full short p hp whole
  have transfer (r : ℕ) (hd : r ∣ 2^p-1) (bad : ¬ (r ≡ 1 [MOD p^2])) :
      ∃ d : ℕ, d ∣ 2^(p*p)-1 ∧ ¬ (d ≡ 1 [MOD p*p]) := by
    rw [sq] at bad
    exact ⟨r,hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p p)),bad⟩
  by_cases rough : ∀ q : ℕ, q.Prime → q ∣ 2^p-1 → 6*p^2+1 ≤ q
  · have comp : ¬ (2^p-1).Prime := by
      intro hr
      exact full p hp ((basis_iff hp hr (dvd_refl _)).mp (by rw [sq]; exact whole)) hr
    obtain ⟨r,hr,hd,_,absent⟩ := short p hp whole comp rough
    exact transfer r hd (fun good => absent ((basis_iff hp hr hd).mp good))
  · push Not at rough
    obtain ⟨r,hr,hd,lt⟩ := rough
    exact transfer r hd (small_prime hp hr hd lt)

end OMA.R_oeis_a321576_R2_H1_R2
