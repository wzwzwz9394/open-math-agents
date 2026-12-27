import OMAStatements.S_oeis_a241927

/-!
For n equal to 1 modulo 3, any exceptional Fermi–Dirac Goldbach
representation, with a summand which is not an ordinary prime, uses a
power of 3. The exceptional integers form a set of natural density zero.
-/

namespace FDThreeSparse

open OMA.S_oeis_a241927
open Filter
open scoped Topology

private def threePower (k : ℕ) := 3^(2^k)

private theorem fd_prime {p : ℕ} (hp : p.Prime) : IsFermiDiracPrime p :=
  ⟨p,0,hp,by simp⟩

private theorem prime_or_sq {x : ℕ} (hx : IsFermiDiracPrime x) :
    x.Prime ∨ ∃ t : ℕ, x = t^2 := by
  rcases hx with ⟨p,i,hp,rfl⟩
  cases i with
  | zero => exact Or.inl (by simpa using hp)
  | succ i => exact Or.inr ⟨_,by rw [pow_succ 2 i,pow_mul]⟩

private theorem fd_three {x : ℕ} (hx : IsFermiDiracPrime x) (h3 : 3 ∣ x) :
    ∃ i, x = threePower i := by
  obtain ⟨p,i,hp,rfl⟩ := hx
  have h := Nat.prime_three.dvd_of_dvd_pow h3
  have e := (Nat.dvd_prime hp).mp h
  rcases e with h|h
  · omega
  · exact ⟨i,by simp [threePower,h]⟩

private theorem square_mod_three (t : ℕ) : t^2%3 = 0 ∨ t^2%3 = 1 := by
  rw [Nat.pow_mod t]
  have := Nat.mod_lt t (by decide : 0 < 3)
  interval_cases h : t%3 <;> decide

/-- A sum in residue class one with a composite FD summand must contain a
power of three. The other summand remains a Fermi–Dirac prime. -/
theorem exceptional_representation {a b : ℕ} (ha : IsFermiDiracPrime a)
    (hb : IsFermiDiracPrime b) (hn : (a+b)%3 = 1) (hc : ¬ (a.Prime ∧ b.Prime)) :
    (∃ i, a = threePower i) ∨ (∃ i, b = threePower i) := by
  suffices split : ∀ x y : ℕ, (x+y)%3=1 → ¬ x.Prime → IsFermiDiracPrime x →
      IsFermiDiracPrime y → (∃ i, x=threePower i) ∨ (∃ i, y=threePower i) by
    by_cases h : a.Prime
    · exact (split b a (by simpa [Nat.add_comm] using hn) (by tauto) hb ha).symm
    · exact split a b hn h ha hb
  intro x y h ns hx hy
  obtain hp | ⟨t,rfl⟩ := prime_or_sq hx
  · contradiction
  rcases square_mod_three t with ht|ht
  · exact Or.inl (fd_three hx (Nat.dvd_of_mod_eq_zero ht))
  · rw [Nat.add_mod] at h
    exact Or.inr (fd_three hy (Nat.dvd_of_mod_eq_zero (by omega)))

/-- Integers represented using a power of the distinguished prime 3. -/
private def ThreeShift (n : ℕ) : Prop :=
  ∃ k t : ℕ, IsFermiDiracPrime t ∧ n = threePower k + t

private theorem power_index_sq (k : ℕ) : k^2 ≤ 4*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases le_or_gt 3 k with h|h
    · rw [pow_succ 2]; nlinarith [Nat.mul_le_mul (show 2 ≤ k by omega) (show 2 ≤ k by omega)]
    · interval_cases k <;> decide

private theorem power_index_bound {k N : ℕ} (h : threePower k ≤ N) :
    k ≤ ⌊3 * Real.sqrt (Real.log N)⌋₊ := by
  have hlo := Real.log_le_log (show 0 < (3:ℝ)^(2^k:ℕ) by positivity)
      (show (3:ℝ)^(2^k:ℕ) ≤ N by exact_mod_cast h)
  rw [Real.log_pow] at hlo
  push_cast at hlo
  have ht := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3 by norm_num)
  have he : (0:ℝ) ≤ 2^k := by positivity
  have hb : (k:ℝ)^2 ≤ 4*(2:ℝ)^k := by exact_mod_cast power_index_sq k
  have hlog : 0 ≤ Real.log N := le_trans (by positivity : 0 ≤ (2:ℝ)^k * Real.log 3) hlo
  apply Nat.le_floor
  nlinarith [Real.sq_sqrt hlog, Real.sqrt_nonneg (Real.log N),
    mul_nonneg he (show 0 ≤ Real.log 3 - 1/2 by norm_num at ht ⊢; linarith)]

private noncomputable def degrees (N : ℕ) := Finset.range (⌊3 * Real.sqrt (Real.log N)⌋₊+1)
private def terms (N : ℕ) := N.primesLE ∪
    (Finset.range (N.sqrt+1)).image (fun t : ℕ => t^2)

private theorem mem_terms {x N : ℕ} (hx : IsFermiDiracPrime x) (hle : x ≤ N) :
    x ∈ terms N := by
  rcases prime_or_sq hx with h|⟨t,rfl⟩
  · exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨hle,h⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨t,Finset.mem_range.mpr (by have := Nat.le_sqrt.mpr (by simpa [pow_two] using hle); omega),rfl⟩

/-- Number of integers in ThreeShift at most N. -/
private noncomputable def exceptionCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N+1)).filter ThreeShift).card

/-- Uniform, fully explicit bound. -/
theorem exceptionCount_le (N : ℕ) : exceptionCount N ≤
    (⌊3 * Real.sqrt (Real.log N)⌋₊+1) * (N.primeCounting+N.sqrt+1) := by
  classical
  let S := (degrees N ×ˢ terms N).image (fun z : ℕ × ℕ => threePower z.1 + z.2)
  have hs : (Finset.range (N+1)).filter ThreeShift ⊆ S := by
    intro n hn
    obtain ⟨hm,k,t,ht,h⟩ := Finset.mem_filter.mp hn
    have hnN : n ≤ N := by have := Finset.mem_range.mp hm; omega
    apply Finset.mem_image.mpr
    refine ⟨(k,t),Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,mem_terms ht (by omega)⟩,h.symm⟩
    have := power_index_bound (show threePower k ≤ N by omega)
    omega
  have ht : (terms N).card ≤ N.primeCounting+N.sqrt+1 := calc
    _ ≤ N.primesLE.card + ((Finset.range (N.sqrt+1)).image (fun t : ℕ => t^2)).card :=
      Finset.card_union_le ..
    _ ≤ N.primesLE.card + (Finset.range (N.sqrt+1)).card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by simp [Nat.primesLE_card_eq_primeCounting,Nat.add_assoc]
  calc
    _ ≤ S.card := Finset.card_le_card hs
    _ ≤ (degrees N ×ˢ terms N).card := Finset.card_image_le
    _ ≤ _ := by simpa [degrees,Finset.card_product] using Nat.mul_le_mul_left (degrees N).card ht

private theorem bound_fraction (x L s t C E A B P : ℝ)
    (hx : 0 < x) (hs : 1 ≤ s) (ht : 1 ≤ t) (hsq : s^2=L) (htq : t^2=x)
    (hE : E ≤ A*B) (hA : A ≤ 4*s) (hB : B ≤ P+2*t)
    (hB0 : 0 ≤ B) (hP : P ≤ C*x/L) :
    E/x ≤ 4*C*s⁻¹ + 8*(s/t) := by
  have hprod := mul_le_mul hA (hB.trans (show P+2*t ≤ C*x/L+2*t by linarith)) hB0 (by linarith)
  calc
    E/x ≤ (4*s*(C*x/L + 2*t))/x := (div_le_div_iff_of_pos_right hx).mpr (hE.trans hprod)
    _ = _ := by
      rw [←hsq,←htq]
      field_simp [show s ≠ 0 by linarith,show t ≠ 0 by linarith]
      ring

/-- The upper bound above implies ordinary natural density zero. -/
theorem exception_density :
    Tendsto (fun n : ℕ => (exceptionCount n : ℝ)/n) atTop (𝓝 0) := by
  let C : ℝ := Real.log 4 + 1
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hcast
  have hsTop : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hfirst : Tendsto (fun n : ℕ => 4*C*(Real.sqrt (Real.log n))⁻¹) atTop (𝓝 0) := by
    simpa using hsTop.inv_tendsto_atTop.const_mul (4*C)
  have hr : Tendsto (fun n : ℕ => Real.log n/(n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp hcast
  have hsecond : Tendsto (fun n : ℕ => 8 * Real.sqrt (Real.log n/(n:ℝ))) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hr).const_mul 8
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => by positivity)) ?_
      (by simpa using hfirst.add hsecond)
  have hcheb := hcast.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hcheb,hsTop.eventually_ge_atTop 1,hcast.eventually_ge_atTop 1,hlog.eventually_ge_atTop 0]
      with n hp hs hx hl
  rw [Nat.floor_natCast] at hp
  have hsq := Real.sq_sqrt hl
  have htn : 1 ≤ Real.sqrt (n:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hx)
  have htq := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  have hn : (n.sqrt : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hnr : (n.sqrt : ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by positivity) (by positivity)).mpr hn
  have hfl := Nat.floor_le (show 0 ≤ 3 * Real.sqrt (Real.log n) by positivity)
  have hE := (show (exceptionCount n:ℝ) ≤ (⌊3*Real.sqrt (Real.log n)⌋₊+1:ℕ) *
      ((n.primeCounting+n.sqrt+1:ℕ):ℝ) by exact_mod_cast exceptionCount_le n)
  apply bound_fraction _ _ _ _ _ _ _ _ (n.primeCounting : ℝ) (by linarith) hs htn hsq htq hE
  · push_cast; linarith
  · push_cast; linarith
  · positivity
  · exact hp

private theorem ordinary_of_two {t : ℕ} (h : IsFermiDiracPrime t) (hr : t%3=2) : t.Prime := by
  obtain hp | ⟨a,rfl⟩ := prime_or_sq h
  · exact hp
  · have := square_mod_three a
    omega

private theorem off_shift {a b : ℕ} (ha : IsFermiDiracPrime a)
    (hs : ¬ ThreeShift (a+b)) (hb : IsFermiDiracPrime b) : a%3 ≠ 0 ∧ b%3 ≠ 0 := by
  constructor
  · intro hz
    obtain ⟨i,h⟩ := fd_three ha (Nat.dvd_of_mod_eq_zero hz)
    exact hs ⟨i,b,hb,by omega⟩
  · intro hz
    obtain ⟨i,h⟩ := fd_three hb (Nat.dvd_of_mod_eq_zero hz)
    exact hs ⟨i,a,ha,by omega⟩

open scoped Classical in
/-- The explicit set discarded from each of the three open subproblems has
natural density zero, over all natural numbers. -/
theorem shifted_set_density :
    Tendsto (fun N : ℕ => (((Finset.range (N+1)).filter (fun n =>
      ∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t)).card : ℝ)/N)
      atTop (𝓝 0) := exception_density

end FDThreeSparse

namespace OMA.R_oeis_a241927_R2
open OMA.S_oeis_a241927 FDThreeSparse

/-- Outside a zero-density set, an even n in residue class 1 modulo 3 must
have an ordinary Goldbach representation, with both primes equal to 2 modulo 3. -/
def H1 : Prop := ∀ n : ℕ, Even n → 4 ≤ n → n%3=1 →
  (¬ ∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) →
  ∃ p q : ℕ, p.Prime ∧ p%3=2 ∧ q.Prime ∧ q%3=2 ∧ n=p+q

/-- In residue class 0 the required ordinary prime is 2 modulo 3. -/
def H2 : Prop := ∀ n : ℕ, Even n → 4 ≤ n → n%3=0 →
  (¬ ∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) →
  ∃ p b : ℕ, p.Prime ∧ p%3=2 ∧ IsFermiDiracPrime b ∧ b%3=1 ∧ n=p+b

/-- In residue class 2 the two remaining FD primes must both be 1 modulo 3. -/
def H3 : Prop := ∀ n : ℕ, Even n → 4 ≤ n → n%3=2 →
  (¬ ∃ k t : ℕ, IsFermiDiracPrime t ∧ n=3^(2^k)+t) →
  ∃ a b : ℕ, IsFermiDiracPrime a ∧ a%3=1 ∧ IsFermiDiracPrime b ∧ b%3=1 ∧ n=a+b

theorem necessary (sol : type_of% @OMA.S_oeis_a241927.main) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩ <;> intro n he hn hmod hs <;>
    obtain ⟨a,b,ha,hb,rfl⟩ := sol n he hn <;>
    obtain ⟨haz,hbz⟩ := off_shift ha hs hb <;> rw [Nat.add_mod] at hmod
  · have h1 : a%3=2 := by omega
    have h2 : b%3=2 := by omega
    exact ⟨a,b,ordinary_of_two ha h1,h1,ordinary_of_two hb h2,h2,rfl⟩
  · rcases (show (a%3=2 ∧ b%3=1) ∨ (b%3=2 ∧ a%3=1) by omega) with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨a,b,ordinary_of_two ha h1,h1,hb,h2,rfl⟩
    · exact ⟨b,a,ordinary_of_two hb h1,h1,ha,h2,Nat.add_comm ..⟩
  · exact ⟨a,b,ha,by omega,hb,by omega,rfl⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a241927.main := by
  intro h1 h2 h3 n he hn
  by_cases hs : ThreeShift n
  · obtain ⟨k,t,ht,e⟩ := hs
    exact ⟨_,t,⟨3,k,Nat.prime_three,rfl⟩,ht,e⟩
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with hm|hm|hm
  · obtain ⟨p,b,hp,_,hb,_,e⟩ := h2 n he hn hm hs
    exact ⟨p,b,fd_prime hp,hb,e⟩
  · obtain ⟨p,q,hp,_,hq,_,e⟩ := h1 n he hn hm hs
    exact ⟨p,q,fd_prime hp,fd_prime hq,e⟩
  · obtain ⟨a,b,ha,_,hb,_,e⟩ := h3 n he hn hm hs
    exact ⟨a,b,ha,hb,e⟩

end OMA.R_oeis_a241927_R2

