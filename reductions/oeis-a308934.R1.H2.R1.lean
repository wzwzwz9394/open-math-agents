import OMAReductions.R_oeis_a308934_R1

/-!
# Square scaling and a quadratic norm sieve for A308934

Credit: @ihor-sokoliuk

It suffices to find a smooth-square shift passing an arithmetic sieve on
the tail with 4 ∤ n and 9 ∤ n. For a nonzero remainder write it as 2^e t
with t odd. Require t ≡ 1 or 3 modulo 8 and check only primes p ≤ √t
congruent to 5 or 7 modulo 8, requiring even valuation. The proof below
uses reduction of binary quadratic forms of determinant 2.

Multiplication by 4 or 9 preserves the desired representation. Descending
until neither applies above the original cutoff leaves one additional
finite transition case H2. The finite-range sibling of the original
reduction would suffice for H2. Divide by 4 if possible, otherwise by 9.
The quotient is between 2 and 2,000,000,000, so scale its witnesses back.
No result about the finite range is used in this reduction.
-/

namespace OMA.R_oeis_a308934_R1_H2_R1

/-- On the tail primitive with respect to 4 and 9, find a smooth-square
shift whose remainder is zero or passes the short inert-prime sieve. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000000000 < n → ¬ 4 ∣ n → ¬ 9 ∣ n →
    ∃ a b c d z : ℕ, (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 3 ^ d) ^ 2 + z = n ∧
      (z = 0 ∨ ∃ e t : ℕ, z = 2 ^ e * t ∧ (t % 8 = 1 ∨ t % 8 = 3) ∧
        ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → p ^ 2 ≤ t → Even (t.factorization p))

/-- Transition targets with a smooth square divisor, all of whose
available descents by 4 and 9 leave the original open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000000000 < n → (4 ∣ n ∨ 9 ∣ n) →
    (4 ∣ n → n ≤ 8000000000) → (9 ∣ n → n ≤ 18000000000) →
    ∃ a b c d x y : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 3 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n

private lemma center (b h : ℤ) (hh : 0 < h) :
    ∃ q : ℤ, -h ≤ 2 * (b - h * q) ∧ 2 * (b - h * q) ≤ h := by
  refine ⟨(2*b+h) / (2*h),?_⟩
  have hp : 0 < 2*h := by omega
  have he := Int.emod_add_mul_ediv (2*b+h) (2*h)
  have lo := Int.emod_nonneg (2*b+h) hp.ne'
  have hi := Int.emod_lt_of_pos (2*b+h) hp
  constructor <;> linarith

/-- Center the middle coefficient and interchange the variables. The
determinant stays 2, and the leading coefficient strictly decreases. -/
theorem reduce_form (h : ℕ) (hh : 0 < h) (b c : ℤ) (hd : (h : ℤ) * c = b^2 + 2)
    (x y : ℤ) : ∃ u v : ℤ, h * x^2 + 2*b*x*y + c*y^2 = u^2 + 2*v^2 := by
  induction h using Nat.strong_induction_on generalizing b c x y with
  | h h ih =>
    by_cases he : h = 1
    · subst h
      simp only [Nat.cast_one,one_mul] at hd ⊢
      exact ⟨x+b*y,y,by rw [hd]; ring⟩
    have hp : 2 ≤ (h : ℤ) := by omega
    obtain ⟨q,hq1,hq2⟩ := center b h (by omega)
    let r : ℤ := b - h*q
    let k : ℤ := c - 2*b*q + h*q^2
    have hdet : (h : ℤ) * k = r^2 + 2 := by
      unfold k r
      linear_combination hd
    have hsmall : r^2 + 2 < (h : ℤ)^2 := by
      have h1 : 0 ≤ (h : ℤ) + 2*r := by unfold r; omega
      have h2 : 0 ≤ (h : ℤ) - 2*r := by unfold r; omega
      nlinarith [mul_nonneg h1 h2]
    have hk : 0 < k := pos_of_mul_pos_right (by rw [hdet]; positivity) (by omega)
    have hlt : k.toNat < h := by
      have hki : k < (h : ℤ) :=
        lt_of_mul_lt_mul_left (by rw [hdet,← sq]; exact hsmall) (by omega)
      omega
    obtain ⟨u,v,hv⟩ := ih k.toNat hlt (by omega) r h
      (by rw [Int.toNat_of_nonneg hk.le,mul_comm]; exact hdet) y (x + q*y)
    rw [Int.toNat_of_nonneg hk.le] at hv
    refine ⟨u,v,?_⟩
    rw [← hv]
    unfold k r
    ring

private lemma of_int {n : ℕ} {x y : ℤ} (h : (n : ℤ) = x^2 + 2*y^2) : ∃ x y : ℕ, n = x^2 + 2*y^2 := by
  refine ⟨x.natAbs,y.natAbs,?_⟩
  zify
  simpa only [Int.natCast_natAbs,sq_abs] using h

theorem norm_of_square {n : ℕ} (hn : 0 < n) (hs : IsSquare (-2 : ZMod n)) :
    ∃ x y : ℕ, n = x^2 + 2*y^2 := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective r
  have hd : (n : ℤ) ∣ b^2 + 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [sq,← hr,neg_add_cancel]
  obtain ⟨c,hc⟩ := hd
  obtain ⟨x,y,hxy⟩ := reduce_form n hn b c hc.symm 1 0
  exact of_int (x := x) (y := y) (by simpa using hxy)

theorem norm_prime {p : ℕ} (hp : p.Prime) (hm : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ x y : ℕ, p = x^2 + 2*y^2 := by
  let : Fact p.Prime := ⟨hp⟩
  exact norm_of_square hp.pos ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr hm)

theorem norm_mul {a b : ℕ} (ha : ∃ x y : ℕ, a = x^2 + 2*y^2)
    (hb : ∃ x y : ℕ, b = x^2 + 2*y^2) : ∃ x y : ℕ, a*b = x^2 + 2*y^2 := by
  obtain ⟨x,y,rfl⟩ := ha
  obtain ⟨u,v,rfl⟩ := hb
  refine of_int (x := (x : ℤ)*u - 2*y*v) (y := (x : ℤ)*v + y*u) ?_
  push_cast
  ring

private lemma split_right {a b : ℕ} (ha : a % 8 = 1 ∨ a % 8 = 3)
    (hab : (a*b) % 8 = 1 ∨ (a*b) % 8 = 3) : b % 8 = 1 ∨ b % 8 = 3 := by
  rw [Nat.mul_mod] at hab
  rcases ha with h|h <;> rw [h] at hab <;> omega

private lemma inert_sq {p : ℕ} (hp : (p % 8 = 5 ∨ p % 8 = 7)) : ((p^2) % 8 = 1 ∨ (p^2) % 8 = 3) := by
  left
  rw [sq,Nat.mul_mod]
  rcases hp with h|h <;> rw [h]

private lemma sift_factor {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 3)
    (hs : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → p^2 ≤ n → Even (n.factorization p))
    (h1 : n ≠ 1)
    (hc : ¬ n.Prime) :
    ∃ d : ℕ, 1 < d ∧ d ∣ n ∧ (∃ x y : ℕ, d = x^2 + 2*y^2) ∧ (d % 8 = 1 ∨ d % 8 = 3) ∧
      ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (d.factorization q) := by
  have hn0 : 0 < n := by omega
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime h1
  have hd : p ∣ n := n.minFac_dvd
  have h2 : p^2 ≤ n := Nat.minFac_sq_le_self hn0 hc
  by_cases h : (p % 8 = 1 ∨ p % 8 = 3)
  · refine ⟨p,hp.one_lt,hd,norm_prime hp h,h,fun q hq hi => ?_⟩
    have hne : q ≠ p := by omega
    rw [Nat.factorization_eq_zero_of_not_dvd ((Nat.prime_dvd_prime_iff_eq hq hp).not.mpr hne)]
    exact Even.zero
  have hi : (p % 8 = 5 ∨ p % 8 = 7) := by
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with e|e
      · rw [e] at hd
        omega
      exact e
    omega
  have hpos := hp.factorization_pos_of_dvd hn0.ne' hd
  obtain ⟨k,hk⟩ := hs p hp hi h2
  have hd2 : p^2 ∣ n := (hp.pow_dvd_iff_le_factorization hn0.ne').mpr (by omega)
  refine ⟨p^2,one_lt_pow₀ hp.one_lt (by decide),hd2,⟨p,0,by simp⟩,inert_sq hi,
    fun q _ _ => ?_⟩
  rw [Nat.factorization_pow,Finsupp.smul_apply,two_smul]
  exact Even.add_self _

/-- Sieve criterion. An inert prime above the square-root cutoff would
be the lone remaining factor after stripping off split primes and squares.
The residue condition rules this out. -/
theorem norm_sift (n : ℕ) (hn : n % 8 = 1 ∨ n % 8 = 3)
    (hs : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → p^2 ≤ n → Even (n.factorization p)) :
    ∃ x y : ℕ, n = x^2 + 2*y^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨1,0,by simp [h1]⟩
    by_cases hp : n.Prime
    · exact norm_prime hp hn
    obtain ⟨d,hd,hdn,hN,hD,hq⟩ := sift_factor hn hs h1 hp
    obtain ⟨b,rfl⟩ := hdn
    have hb := split_right hD hn
    have hb0 : 0 < b := by omega
    have hb' : b < d*b := by nlinarith
    refine norm_mul hN (ih b hb' hb ?_)
    intro q hprime hbad hsmall
    have e := hs q hprime hbad (hsmall.trans hb'.le)
    rw [Nat.factorization_mul (by omega) hb0.ne',Finsupp.add_apply] at e
    obtain ⟨z,hz⟩ := e
    obtain ⟨w,hw⟩ := hq q hprime hbad
    exact ⟨z-w,by omega⟩

private theorem norm_two_pow (e : ℕ) : ∃ x y : ℕ, 2^e = x^2 + 2*y^2 := by
  induction e with
  | zero => exact ⟨1,0,by simp⟩
  | succ e ih =>
    rw [pow_succ]
    exact norm_mul ih ⟨0,1,by norm_num⟩

theorem scale_four {n : ℕ}
    (h : ∃ a b c d x y : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 3 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n) :
    ∃ a b c d x y : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 3 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 4*n := by
  obtain ⟨a,b,c,d,x,y,rfl⟩ := h
  refine ⟨a+1,b,c+1,d,2*x,2*y,?_⟩
  rw [pow_succ,pow_succ (2 : ℕ) c]
  ring

theorem scale_nine {n : ℕ}
    (h : ∃ a b c d x y : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 3 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = n) :
    ∃ a b c d x y : ℕ,
      (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 3 ^ d) ^ 2 + x ^ 2 + 2 * y ^ 2 = 9*n := by
  obtain ⟨a,b,c,d,x,y,rfl⟩ := h
  refine ⟨a,b+1,c,d+1,3*x,3*y,?_⟩
  rw [pow_succ (3 : ℕ) b,pow_succ (3 : ℕ) d]
  ring

theorem main : H1 → H2 → OMA.R_oeis_a308934_R1.H2 := by
  intro h1 h2 n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : 4 ∣ n ∧ 8000000000 < n
    · obtain ⟨⟨k,rfl⟩,hk⟩ := h4
      exact scale_four (ih k (by omega) (by omega))
    by_cases h9 : 9 ∣ n ∧ 18000000000 < n
    · obtain ⟨⟨k,rfl⟩,hk⟩ := h9
      exact scale_nine (ih k (by omega) (by omega))
    by_cases h : 4 ∣ n ∨ 9 ∣ n
    · exact h2 n hn h (by omega) (by omega)
    obtain ⟨a,b,c,d,z,hz,hs⟩ := h1 n hn (by omega) (by omega)
    have hN : ∃ x y : ℕ, z = x^2 + 2*y^2 := by
      rcases hs with h0|⟨e,t,rfl,ht,hp⟩
      · exact ⟨0,0,by simp [h0]⟩
      exact norm_mul (norm_two_pow e) (norm_sift t ht hp)
    obtain ⟨x,y,hxy⟩ := hN
    exact ⟨a,b,c,d,x,y,by rw [← hz,hxy,add_assoc]⟩

end OMA.R_oeis_a308934_R1_H2_R1
