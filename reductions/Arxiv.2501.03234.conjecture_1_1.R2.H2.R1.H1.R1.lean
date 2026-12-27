import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Reduction target: https://lefttosolve.com/p/Arxiv.2501.03234.conjecture_1_1.R2.H2.R1.H1

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 59 ≤ p → p % 4 = 1 →
    let n := (p - 1) / 3
    let w := fun d : ℕ => (n / d + d % 4) / 4
    let C := fun d : ℕ =>
      2 * ∑ u ∈ (Ico 1 d).filter (fun u => 2 * u < d ∧ Nat.Coprime u d),
        (-1 : ℤ) ^ (p * u / d + u)
    let B := (∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ)) +
      5 * ((w 3 : ℤ) * C 3 + (w 5 : ℤ) * C 5)
    5 * (∑ d ∈ (Ico 7 (n + 1)).filter Odd, (w d : ℤ) * (-C d)) ≤ B

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 59 ≤ p → p % 4 = 3 →
    let n := (p - 1) / 3
    let w := fun d : ℕ => (n / d + 4 - d % 4) / 4
    let C := fun d : ℕ =>
      2 * ∑ u ∈ (Ico 1 d).filter (fun u => 2 * u < d ∧ Nat.Coprime u d),
        (-1 : ℤ) ^ (p * u / d + u)
    let B := (∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ)) +
      5 * ((w 3 : ℤ) * C 3 + (w 5 : ℤ) * C 5)
    5 * (∑ d ∈ (Ico 7 (n + 1)).filter Odd, (w d : ℤ) * (-C d)) ≤ B

section Helpers

open OMA.R_Arxiv_2501_03234_conjecture_1_1_R2

private def N (p : ℕ) := (p - 1) / 3
private def res (p d : ℕ) := ((p + 2) * d) % 4
private def w (p d : ℕ) := (N p / d + 4 - res p d) / 4
private def A (p : ℕ) := ((Ico 3 p).filter (fun a => Odd a ∧ 2*a < p)).filter
  (fun a => p/a = 2)
private def T (p : ℕ) : ℤ :=
  ∑ a ∈ A p, ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a*j/(p % a))
private def M (p : ℕ) : ℤ := ∑ a ∈ (Ico 1 p).filter Odd, ((p/a : ℕ) : ℤ)
private def R (p : ℕ) := (Ico 1 (N p + 1)).filter (fun b => b % 4 = (p+2)%4)
private def I (b : ℕ) := (Ico 1 b).filter (fun i => 2*i < b)
private def D (p : ℕ) := (Ico 3 (N p + 1)).filter Odd
private def U (d : ℕ) := (Ico 1 d).filter (fun u => 2*u < d ∧ Nat.Coprime u d)
private def K (p d : ℕ) := (Ico 1 (N p / d + 1)).filter (fun k => k%4 = res p d)
private def signTerm (p d u : ℕ) : ℤ := (-1 : ℤ) ^ (p*u/d + u)
private def C (p d : ℕ) : ℤ := 2 * ∑ u ∈ U d, signTerm p d u

private lemma oddP {p : ℕ} (hp : p.Prime) (h : 2 < p) : p%2 = 1 :=
  Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))

private lemma reflectSum (p a b : ℕ) (e : p = 2*a+b) (ha : Odd a)
    (hb : b%2 = 1) (hc : Nat.Coprime a b) :
    (∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a*j/b)) = 2 * ∑ i ∈ I b, signTerm p b i := by
  let f := fun j => (-1 : ℤ) ^ (a*j/b)
  let S := Ico 1 b
  have hpair : (∑ j ∈ S.filter (fun j => j%2 = 0), f j) =
      ∑ j ∈ S.filter (fun j => ¬ j%2 = 0), f j := by
    apply sum_bij (fun j _ => b-j)
    · simp only [S, mem_filter, mem_Ico]
      intros
      omega
    · simp only [S, mem_filter, mem_Ico]
      intros
      omega
    · intro j hj
      simp only [S, mem_filter, mem_Ico] at hj
      exact ⟨b-j, by simp only [S, mem_filter, mem_Ico]; omega, by omega⟩
    · intro j hj
      simp only [S, mem_filter, mem_Ico] at hj
      have hnd : ¬ b ∣ j*a := by
        intro hd
        have hd' : b ∣ j := hc.symm.dvd_of_dvd_mul_right hd
        have := Nat.le_of_dvd (by omega : 0 < j) hd'
        omega
      have eq := refl_gen b j a (by omega) hnd (by omega)
      rw [mul_comm (b-j) a, mul_comm j a] at eq
      have := Nat.odd_iff.mp ha
      dsimp [f]
      rw [neg_one_pow_eq_pow_mod_two (n := a*j/b),
        neg_one_pow_eq_pow_mod_two (n := a*(b-j)/b)]
      congr 1
      omega
  have heven : (∑ i ∈ I b, signTerm p b i) =
      ∑ j ∈ S.filter (fun j => j%2 = 0), f j := by
    apply sum_bij (fun i _ => 2*i)
    · simp only [S, I, mem_filter, mem_Ico]
      intros
      omega
    · intros
      omega
    · intro j hj
      simp only [S, mem_filter, mem_Ico] at hj
      exact ⟨j/2, by simp only [I, mem_filter, mem_Ico]; omega, by omega⟩
    · intro i _
      have eq : p*i = a*(2*i)+b*i := by rw [e]; ring
      dsimp [signTerm, f]
      rw [eq, Nat.add_mul_div_left _ _ (by omega : 0 < b),
        neg_one_pow_eq_pow_mod_two (n := a*(2*i)/b+i+i),
        neg_one_pow_eq_pow_mod_two (n := a*(2*i)/b)]
      congr 1
      omega
  change (∑ j ∈ S, f j) = _
  rw [← sum_filter_add_sum_filter_not S (fun j => j%2 = 0) f, heven, hpair, two_mul]

private lemma remInfo {p a : ℕ} (ha : a ∈ A p) :
    p = 2*a+p%a ∧ p%a ∈ R p := by
  simp only [A, mem_filter, mem_Ico, Nat.odd_iff] at ha
  have h := Nat.div_add_mod p a
  rw [ha.2, mul_comm a 2] at h
  have := Nat.mod_lt p (by omega : 0 < a)
  simp only [R, N, mem_filter, mem_Ico]
  omega

private lemma firstFold (p : ℕ) (hp : p.Prime) (hlt : 2 < p) :
    T p = 2 * ∑ b ∈ R p, ∑ i ∈ I b, signTerm p b i := by
  have ho := oddP hp hlt
  unfold T
  rw [mul_sum]
  apply sum_bij (fun a _ => p%a)
  · exact fun _ ha => (remInfo ha).2
  · intro a ha c hc eq
    have := (remInfo ha).1
    have := (remInfo hc).1
    omega
  · intro b hb
    simp only [R, N, mem_filter, mem_Ico] at hb
    let a := (p-b)/2
    have ha : a = (p-b)/2 := rfl
    have hq : p/a = 2 := by
      have hpos : 0 < a := by omega
      have h₁ := (Nat.le_div_iff_mul_le hpos).2 (by omega : 2*a ≤ p)
      have h₂ := (Nat.div_lt_iff_lt_mul hpos).2 (by omega : p < 3*a)
      omega
    refine ⟨a, by simp only [A, mem_filter, mem_Ico, Nat.odd_iff]; omega, ?_⟩
    have h := Nat.div_add_mod p a
    rw [hq] at h
    omega
  · intro a ha
    have e := (remInfo ha).1
    simp only [A, mem_filter, mem_Ico] at ha
    exact reflectSum p a (p%a) e ha.1.2.1 (by omega)
      (coprime_mod p a hp (by omega) (by omega)).1

private lemma resEq {p d : ℕ} (hp : p%2 = 1) (hd : d%2 = 1) :
    res p d = if p%4 = 1 then 4-d%4 else d%4 := by
  unfold res
  rw [Nat.mul_mod]
  split
  · rw [show (p+2)%4 = 3 by omega]
    omega
  · rw [show (p+2)%4 = 1 by omega]
    omega

private lemma residue {p d k : ℕ} (hp : p%2 = 1) (hd : d%2 = 1) :
    (k*d)%4 = (p+2)%4 ↔ k%4 = res p d := by
  rw [Nat.mul_mod, resEq hp hd]
  rcases (show d%4 = 1 ∨ d%4 = 3 by omega) with h | h <;>
    rw [h] <;> split <;> omega

private lemma countK {p d : ℕ} (hp : p%2 = 1) (hd : Odd d) :
    (K p d).card = w p d := by
  have h := resEq hp (Nat.odd_iff.mp hd)
  have := Nat.odd_iff.mp hd
  have hr : res p d = 1 ∨ res p d = 3 := by split at h <;> omega
  symm
  conv_lhs => rw [← card_range (w p d)]
  apply card_bij (fun t _ => res p d + 4*t)
  · simp only [mem_range, K, mem_filter, mem_Ico, w]
    intros
    omega
  · intros
    omega
  · intro k hk
    simp only [K, mem_filter, mem_Ico] at hk
    exact ⟨k/4, by simp only [mem_range, w]; omega, by omega⟩

private lemma scaleGcd {u d : ℕ} (k : ℕ) (hc : Nat.Coprime u d) :
    Nat.gcd (k*u) (k*d) = k := by
  rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

private lemma scaledMem {p d k u : ℕ} (hp : p%2 = 1) (hd : d ∈ D p)
    (hk : k ∈ K p d) (hu : u ∈ U d) :
    k*d ∈ R p ∧ k*u ∈ I (k*d) := by
  simp only [D, K, U, mem_filter, mem_Ico, Nat.odd_iff] at hd hk hu
  have hpos : 0 < k := by omega
  have hl := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp
    (show k ≤ N p / d by omega)
  have ht : 2*(k*u) < k*d := by
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hu.2.1 hpos
  have hu' : 0 < u := by omega
  have := Nat.mul_pos hpos hu'
  simp only [R, I, mem_filter, mem_Ico]
  exact ⟨⟨⟨by omega, by omega⟩, (residue hp hd.2).mpr hk.2⟩, by omega⟩

private lemma unscale {p b i : ℕ} (hp : p%2 = 1) (hb : b ∈ R p) (hi : i ∈ I b) :
    ∃ d k u, d ∈ D p ∧ k ∈ K p d ∧ u ∈ U d ∧ k*d = b ∧ k*u = i := by
  simp only [R, I, mem_filter, mem_Ico] at hb hi
  let k := Nat.gcd i b
  have hk : 0 < k := Nat.gcd_pos_of_pos_left b (by omega : 0 < i)
  obtain ⟨d, ed⟩ := (show k ∣ b from Nat.gcd_dvd_right i b)
  obtain ⟨u, eu⟩ := (show k ∣ i from Nat.gcd_dvd_left i b)
  have du : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at eu; omega)
  have ht : 2*u < d := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    rw [← mul_left_comm, ← eu, ← ed]
    exact hi.2
  have hd : d%2 = 1 := by
    have h : (k*d)%2 = 1 := by rw [← ed]; omega
    rw [Nat.mul_mod] at h
    by_contra hn
    rw [show d%2 = 0 by omega, mul_zero] at h
    omega
  have hc : Nat.Coprime u d := by
    have e : Nat.gcd (k*u) (k*d) = k := by
      change Nat.gcd (k*u) (k*d) = Nat.gcd i b
      rw [← eu, ← ed]
    rw [Nat.gcd_mul_left] at e
    exact Nat.eq_of_mul_eq_mul_left hk (e.trans (mul_one k).symm)
  have hkd : d ≤ b := Nat.le_of_dvd (by omega) ⟨k, by rw [mul_comm d k]; exact ed⟩
  have hq := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
    (show k*d ≤ N p by omega)
  have hres := (residue (k := k) hp hd).mp (by rw [← ed]; exact hb.2)
  refine ⟨d, k, u, ?_, ?_, ?_, ed.symm, eu.symm⟩
  · simp only [D, mem_filter, mem_Ico, Nat.odd_iff]
    omega
  · simp only [K, mem_filter, mem_Ico]
    omega
  · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨du, by omega⟩, ht, hc⟩

private lemma scaleSign {p d k u : ℕ} (hp : p%2 = 1) (hd : d ∈ D p)
    (hk : k ∈ K p d) :
    signTerm p d u = signTerm p (k*d) (k*u) := by
  simp only [D, K, mem_filter, mem_Ico, Nat.odd_iff] at hd hk
  have h := resEq hp hd.2
  have ho : k%2 = 1 := by split at h <;> omega
  have hmod : (k*u)%2 = u%2 := by rw [Nat.mul_mod, ho, one_mul, Nat.mod_mod]
  unfold signTerm
  rw [mul_left_comm p k u, Nat.mul_div_mul_left _ _ (by omega : 0 < k),
    neg_one_pow_eq_pow_mod_two (n := p*u/d+u),
    neg_one_pow_eq_pow_mod_two (n := p*u/d+k*u)]
  congr 1
  omega

private lemma regroup (p : ℕ) (hp : p%2 = 1) :
    (∑ d ∈ D p, ∑ _k ∈ K p d, ∑ u ∈ U d, signTerm p d u) =
      ∑ b ∈ R p, ∑ i ∈ I b, signTerm p b i := by
  suffices h :
      (∑ x ∈ (D p).sigma (fun d => (K p d).sigma (fun _ => U d)),
        signTerm p x.1 x.2.2) =
      ∑ y ∈ (R p).sigma I, signTerm p y.1 y.2 by
    simpa only [Finset.sum_sigma] using h
  apply sum_bij (fun (x : Σ _ : ℕ, Σ _ : ℕ, ℕ) _ => (⟨x.2.1*x.1, x.2.1*x.2.2⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨d,k,u⟩ hx
    simp only [mem_sigma] at hx ⊢
    exact scaledMem hp hx.1 hx.2.1 hx.2.2
  · rintro ⟨d,k,u⟩ hx ⟨e,l,v⟩ hy eq
    simp only [mem_sigma] at hx hy
    have ed : k*d = l*e := congrArg Sigma.fst eq
    have eu : k*u = l*v := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) eq
    have ek : k = l := by
      rw [← scaleGcd k (mem_filter.mp hx.2.2).2.2, eu, ed]
      exact scaleGcd l (mem_filter.mp hy.2.2).2.2
    subst l
    have hk : 0 < k := (mem_Ico.mp (mem_filter.mp hx.2.1).1).1
    have hdEq := Nat.eq_of_mul_eq_mul_left hk ed
    have huEq := Nat.eq_of_mul_eq_mul_left hk eu
    subst e
    subst v
    rfl
  · rintro ⟨b,i⟩ hy
    simp only [mem_sigma] at hy
    obtain ⟨d,k,u,hd,hk,hu,ed,eu⟩ := unscale hp hy.1 hy.2
    refine ⟨⟨d,k,u⟩, mem_sigma.mpr ⟨hd, mem_sigma.mpr ⟨hk,hu⟩⟩, ?_⟩
    subst b
    subst i
    rfl
  · rintro ⟨d,k,u⟩ hx
    simp only [mem_sigma] at hx
    exact scaleSign hp hx.1 hx.2.1

private theorem denominator_fold (p : ℕ) (hp : p.Prime) (hlt : 2 < p) :
    T p = ∑ d ∈ D p, (w p d : ℤ) * C p d := by
  have ho := oddP hp hlt
  rw [firstFold p hp hlt, ← regroup p ho, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_const, nsmul_eq_mul, countK ho (mem_filter.mp hd).2]
  unfold C
  ring

private def prefixSum (p : ℕ) : ℤ :=
  (w p 3 : ℤ)*C p 3 + (w p 5 : ℤ)*C p 5

private def B (p : ℕ) : ℤ := M p + 5*prefixSum p

private lemma absSign (p d u : ℕ) : |signTerm p d u| = 1 := by
  simp [signTerm, abs_pow]

private lemma C3 (p : ℕ) : |C p 3| ≤ 2 := by
  have e : U 3 = {1} := by decide
  rw [C, e, sum_singleton, abs_mul, absSign]
  norm_num

private lemma C5 (p : ℕ) : |C p 5| ≤ 4 := by
  have e : U 5 = {1,2} := by decide
  rw [C, e, sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton, abs_mul]
  have h := abs_add_le (signTerm p 5 1) (signTerm p 5 2)
  rw [absSign, absSign] at h
  norm_num
  omega

private lemma prefix_bound (p : ℕ) (hp : p.Prime) (hl : 59 ≤ p) :
    5 * |prefixSum p| ≤ (p : ℤ) := by
  have ho := oddP hp (by omega)
  have h3 := resEq (d := 3) ho (by decide)
  have h5 := resEq (d := 5) ho (by decide)
  have hw : 10*w p 3 + 20*w p 5 ≤ p := by
    unfold w N
    split at h3 <;> split at h5 <;> omega
  unfold prefixSum
  have h := abs_add_le ((w p 3 : ℤ)*C p 3) ((w p 5 : ℤ)*C p 5)
  rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg (w p 3)),
    abs_of_nonneg (Int.natCast_nonneg (w p 5))] at h
  have ha := mul_le_mul_of_nonneg_left (C3 p) (Int.natCast_nonneg (w p 3))
  have hb := mul_le_mul_of_nonneg_left (C5 p) (Int.natCast_nonneg (w p 5))
  omega

private theorem B_nonneg (p : ℕ) (hp : p.Prime) (hl : 59 ≤ p) : 0 ≤ B p := by
  have hm : (p : ℤ) ≤ M p := by
    have hmem : 1 ∈ (Ico 1 p).filter Odd :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, odd_one⟩
    have h := single_le_sum (f := fun a => ((p/a : ℕ) : ℤ)) (fun a _ => by positivity) hmem
    simpa only [Nat.div_one, M] using h
  have h := prefix_bound p hp hl
  have := neg_le_abs (prefixSum p)
  unfold B
  omega

private def tailD (p : ℕ) := (Ico 7 (N p + 1)).filter Odd

private lemma splitPrefix (p : ℕ) (hp : p.Prime) (hl : 59 ≤ p) :
    T p = prefixSum p + ∑ d ∈ tailD p, (w p d : ℤ)*C p d := by
  rw [denominator_fold p hp (by omega)]
  have e : D p = insert 3 (insert 5 (tailD p)) := by
    ext d
    simp only [D, tailD, N, mem_insert, mem_filter, mem_Ico, Nat.odd_iff]
    omega
  have h₃ : 3 ∉ insert 5 (tailD p) := by
    simp only [tailD, mem_insert, mem_filter, mem_Ico]
    omega
  have h₅ : 5 ∉ tailD p := by
    simp only [tailD, mem_filter, mem_Ico]
    omega
  rw [e, sum_insert h₃, sum_insert h₅, prefixSum, add_assoc]

private def bound (p : ℕ) (v : ℕ → ℕ) : Prop :=
  5 * (∑ d ∈ tailD p, (v d : ℤ)*(-C p d)) ≤
    M p + 5 * ((v 3 : ℤ)*C p 3 + (v 5 : ℤ)*C p 5)

private lemma translate (p : ℕ) (hp : p.Prime) (hl : 59 ≤ p) (v : ℕ → ℕ)
    (hv : ∀ d, Odd d → w p d = v d) :
    0 ≤ 5*T p + M p ↔ bound p v := by
  have e : (∑ d ∈ tailD p, (v d : ℤ)*(-C p d)) =
      -(∑ d ∈ tailD p, (w p d : ℤ)*C p d) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [hv d (mem_filter.mp hd).2, mul_neg]
  rw [splitPrefix p hp hl, bound, e, prefixSum,
    hv 3 (by decide), hv 5 (by decide)]
  omega

private lemma caseOne (p : ℕ) (hp : p.Prime) (hl : 59 ≤ p) (h : p%4 = 1) :
    0 ≤ 5*T p + M p ↔ bound p (fun d => (N p / d + d%4)/4) := by
  apply translate p hp hl
  intro d hd
  have e := resEq (oddP hp (by omega)) (Nat.odd_iff.mp hd)
  rw [if_pos h] at e
  unfold w
  rw [e]
  congr 1
  generalize N p / d = q
  omega

private lemma caseThree (p : ℕ) (hp : p.Prime) (hl : 59 ≤ p) (h : p%4 = 3) :
    0 ≤ 5*T p + M p ↔ bound p (fun d => (N p / d + 4 - d%4)/4) := by
  apply translate p hp hl
  intro d hd
  have e := resEq (oddP hp (by omega)) (Nat.odd_iff.mp hd)
  rw [if_neg (by omega : ¬ p%4 = 1)] at e
  unfold w
  rw [e]

-- Evaluate intervals by primitive recursion on the exclusive upper endpoint.
private def evalSum (l : ℕ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => evalSum l f n + if l ≤ n then f n else 0

private lemma eval_eq (l : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    evalSum l f n = ∑ i ∈ Ico l n, f i := by
  have e : Ico l n = (range n).filter (fun i => l ≤ i) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico, and_comm]
  rw [e, sum_filter]
  clear e
  induction n with
  | zero => simp [evalSum]
  | succ n ih => rw [evalSum, sum_range_succ, ih]

private def fastMargin (p : ℕ) : ℤ :=
  5 * evalSum 3 (fun a =>
    if a%2 = 1 ∧ 2*a < p then
      if p/a = 2 then evalSum 1 (fun j => (-1 : ℤ) ^ (a*j/(p%a))) (p%a)
      else 0
    else 0) p +
  evalSum 1 (fun a => if a%2 = 1 then ((p/a : ℕ) : ℤ) else 0) p

private lemma bridge (p : ℕ) : fastMargin p = 5*T p + M p := by
  simp only [fastMargin, eval_eq, T, A, M, sum_filter, Nat.odd_iff]

private lemma check3 : 0 ≤ fastMargin 3 := by decide
private lemma check5 : 0 ≤ fastMargin 5 := by decide
private lemma check7 : 0 ≤ fastMargin 7 := by decide
private lemma check11 : 0 ≤ fastMargin 11 := by decide
private lemma check13 : 0 ≤ fastMargin 13 := by decide
private lemma check17 : 0 ≤ fastMargin 17 := by decide
private lemma check19 : 0 ≤ fastMargin 19 := by decide
private lemma check23 : 0 ≤ fastMargin 23 := by decide
private lemma check29 : 0 ≤ fastMargin 29 := by decide
private lemma check31 : 0 ≤ fastMargin 31 := by decide
private lemma check37 : 0 ≤ fastMargin 37 := by decide
private lemma check41 : 0 ≤ fastMargin 41 := by decide
private lemma check43 : 0 ≤ fastMargin 43 := by decide
private lemma check47 : 0 ≤ fastMargin 47 := by decide
private lemma check53 : 0 ≤ fastMargin 53 := by decide

private lemma small (p : ℕ) (hp : p.Prime) (hlt : 2 < p) (hl : p < 59) :
    0 ≤ 5*T p + M p := by
  rw [← bridge]
  have ho := oddP hp hlt
  have hn9 : p ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hp)
  have hn15 : p ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ hp)
  have hn21 : p ≠ 21 := fun e => (by decide : ¬ Nat.Prime 21) (e ▸ hp)
  have hn25 : p ≠ 25 := fun e => (by decide : ¬ Nat.Prime 25) (e ▸ hp)
  have hn27 : p ≠ 27 := fun e => (by decide : ¬ Nat.Prime 27) (e ▸ hp)
  have hn33 : p ≠ 33 := fun e => (by decide : ¬ Nat.Prime 33) (e ▸ hp)
  have hn35 : p ≠ 35 := fun e => (by decide : ¬ Nat.Prime 35) (e ▸ hp)
  have hn39 : p ≠ 39 := fun e => (by decide : ¬ Nat.Prime 39) (e ▸ hp)
  have hn45 : p ≠ 45 := fun e => (by decide : ¬ Nat.Prime 45) (e ▸ hp)
  have hn49 : p ≠ 49 := fun e => (by decide : ¬ Nat.Prime 49) (e ▸ hp)
  have hn51 : p ≠ 51 := fun e => (by decide : ¬ Nat.Prime 51) (e ▸ hp)
  have hn55 : p ≠ 55 := fun e => (by decide : ¬ Nat.Prime 55) (e ▸ hp)
  have hn57 : p ≠ 57 := fun e => (by decide : ¬ Nat.Prime 57) (e ▸ hp)
  have casesP : p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 23 ∨
      p = 29 ∨
      p = 31 ∨
      p = 37 ∨
      p = 41 ∨
      p = 43 ∨
      p = 47 ∨
      p = 53 := by omega
  rcases casesP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check3
  · exact check5
  · exact check7
  · exact check11
  · exact check13
  · exact check17
  · exact check19
  · exact check23
  · exact check29
  · exact check31
  · exact check37
  · exact check41
  · exact check43
  · exact check47
  · exact check53

private theorem parent_iff_children :
    OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1.H1 ↔ (H1 ∧ H2) := by
  constructor
  · intro h
    constructor
    · intro p hp hl hr
      exact (caseOne p hp hl hr).mp (h p hp (by omega))
    · intro p hp hl hr
      exact (caseThree p hp hl hr).mp (h p hp (by omega))
  · rintro ⟨h₁,h₂⟩ p hp hlt
    by_cases hl : 59 ≤ p
    · have ho := oddP hp hlt
      rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with h | h
      · exact (caseOne p hp hl h).mpr (h₁ p hp hl h)
      · exact (caseThree p hp hl h).mpr (h₂ p hp hl h)
    · exact small p hp hlt (by omega)

end Helpers

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1.H1 :=
  fun h₁ h₂ => parent_iff_children.mpr ⟨h₁,h₂⟩

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1_H1_R1
