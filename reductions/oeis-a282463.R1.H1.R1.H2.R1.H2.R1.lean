import OMAReductions.R_oeis_a282463_R1_H1_R1_H2_R1

-- Reduction oeis-a282463.R1.H1.R1.H2.R1.H2.R1 of step oeis-a282463.R1.H1.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
The finite part isolates thirteen exceptions to three fixed fourth-power
families. The witnesses for those exceptions are given below.

For larger inputs use a signed count with no unknown prime pool. For each
t and ordered divisor pair r,s, remove the power of two from the positive
remainder. Count its divisors d up to the square root with sign +1 or -1
according to their residue modulo four. Count a central divisor once and
all smaller divisors twice. H2 is the general cancellation lemma. H3 is
the remaining lower bound on the total over the explicit finite ranges.
-/
namespace OMA.R_oeis_a282463_R1_H1_R1_H2_R1_H2_R1

/-- A finite classification independent of the fourth-power-free condition. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 262144 → (n % 4 = 3 ∨ n % 32 = 28) →
    (∀ u z w : ℕ, 0 < u → n ≠ 2*u^4 + z^2 + w^2) →
    (∀ u z w : ℕ, 0 < u → n ≠ 10*u^4 + z^2 + w^2) →
    (∀ u z w : ℕ, 0 < u → n ≠ 50*u^4 + z^2 + w^2) →
    n ∈ ([143,715,1151,3571,3911,5843,7707,12476,14951,17783,19751,82587,134747] : List ℕ)

/-- A positive signed count rules out an odd exponent at an inert prime. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 4 = 1 →
    0 < (∑ d ∈ m.divisors,
      (if d < m/d then (2 : ℤ) else if d = m/d then 1 else 0) *
      (if d % 4 = 1 then 1 else -1)) →
    ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)

/-- The unbounded estimate. The summation uses only the given input. -/
def H3 : Prop :=
  ∀ n : ℕ, 262144 ≤ n → (n % 4 = 3 ∨ n % 32 = 28) →
    (∀ k : ℕ, 2 ≤ k → ¬ k^4 ∣ n) →
    (∀ u z w : ℕ, 0 < u → n ≠ 2*u^4 + z^2 + w^2) →
    (∀ u z w : ℕ, 0 < u → n ≠ 10*u^4 + z^2 + w^2) →
    (∀ u z w : ℕ, 0 < u → n ≠ 50*u^4 + z^2 + w^2) →
    0 < ∑ t ∈ Finset.range (n.sqrt.sqrt + 1), ∑ r ∈ (60*t^4).divisors,
      let s := 60*t^4 / r
      let y := 2*(r+s) - 31*t^2
      let v := n - (t^4 + y^2)
      let m := v / 2^(padicValNat 2 v)
      if 0 < t ∧ r ≤ s ∧ 31*t^2 ≤ 2*(r+s) ∧ m % 4 = 1 then
        ∑ d ∈ m.divisors,
          (if d < m/d then (2 : ℤ) else if d = m/d then 1 else 0) *
          (if d % 4 = 1 then 1 else -1)
      else 0

lemma exceptions (n : ℕ)
    (h : n ∈ ([143,715,1151,3571,3911,5843,7707,12476,14951,17783,19751,82587,134747] : List ℕ)) :
    ∃ t r s y k z w : ℕ, 0 < t ∧ r ≤ s ∧ r*s = 60*t^4 ∧ 2*(r+s) = 31*t^2+y ∧
      n = t^4+y^2 + 2^k*(z^2+w^2) ∧ (z^2+w^2)%4 = 1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,60,81,3,0,2,7,by decide⟩
  · exact ⟨3,60,81,3,0,0,25,by decide⟩
  · exact ⟨3,60,81,3,0,10,31,by decide⟩
  · exact ⟨3,60,81,3,0,0,59,by decide⟩
  · exact ⟨3,60,81,3,0,10,61,by decide⟩
  · exact ⟨1,3,20,15,0,24,71,by decide⟩
  · exact ⟨1,3,20,15,0,16,85,by decide⟩
  · exact ⟨1,3,20,15,1,35,70,by decide⟩
  · exact ⟨3,30,162,105,0,1,62,by decide⟩
  · exact ⟨3,60,81,3,0,2,133,by decide⟩
  · exact ⟨3,60,81,3,0,50,131,by decide⟩
  · exact ⟨1,3,20,15,0,100,269,by decide⟩
  · exact ⟨3,60,81,3,0,76,359,by decide⟩

lemma positiveTerm {S : Finset ℕ} {f : ℕ → ℤ} (h : 0 < ∑ i ∈ S, f i) :
    ∃ i ∈ S, 0 < f i := by
  by_contra! none
  exact h.not_ge (Finset.sum_nonpos none)

lemma positiveIf {P : Prop} [Decidable P] {v : ℤ} (h : 0 < if P then v else 0) :
    P ∧ 0 < v := by
  split at h
  · exact ⟨by assumption,h⟩
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a282463_R1_H1_R1_H2_R1.H2 := by
  classical
  intro finitePart balance largePart n hn free h2 h10 h50
  have row : ∃ t r s y k m : ℕ, 0 < t ∧ r ≤ s ∧ r*s = 60*t^4 ∧
      2*(r+s) = 31*t^2+y ∧ n = t^4+y^2+2^k*m ∧ m%4 = 1 ∧
      ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m) := by
    by_cases small : n < 262144
    · obtain ⟨t,r,s,y,k,z,w,pt,le,prod,slope,e,one⟩ :=
        exceptions n (finitePart n small hn h2 h10 h50)
      exact ⟨t,r,s,y,k,z^2+w^2,pt,le,prod,slope,e,one,
        Nat.eq_sq_add_sq_iff.mp ⟨z,w,rfl⟩⟩
    obtain ⟨t,_,pos⟩ := positiveTerm (largePart n (by omega) hn free h2 h10 h50)
    obtain ⟨r,hr,term⟩ := positiveTerm pos
    let s := 60*t^4 / r
    let y := 2*(r+s) - 31*t^2
    let v := n - (t^4 + y^2)
    let k := padicValNat 2 v
    let m := v / 2^k
    obtain ⟨⟨pt,le,cut,one⟩,signed⟩ := positiveIf term
    have prod : r*s = 60*t^4 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)
    have slope : 2*(r+s) = 31*t^2+y := by
      change 31*t^2 ≤ 2*(r+s) at cut
      unfold y
      omega
    change m%4 = 1 at one
    have part : 2^k*m = v := Nat.mul_div_cancel' (pow_padicValNat_dvd (p := 2) (n := v))
    have pm : 0 < m := by
      have le : m%4 ≤ m := Nat.mod_le m 4
      rw [one] at le
      exact le
    have pv : 0 < v := part ▸ Nat.mul_pos (by positivity : 0 < 2^k) pm
    have eq : n = t^4+y^2+2^k*m := by
      rw [part]
      unfold v at pv ⊢
      omega
    exact ⟨t,r,s,y,k,m,pt,le,prod,slope,eq,one,balance m one signed⟩
  obtain ⟨t,r,s,y,k,m,pt,le,prod,slope,eq,one,good⟩ := row
  have ex : ∃ b : ℕ, n < b^4 :=
    ⟨n+1,Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by decide) _)⟩
  let B := Nat.find ex
  have hi : n < B^4 := Nat.find_spec ex
  have hb : 1 < B := by
    by_contra! h
    have up := Nat.pow_le_pow_left h 4
    omega
  have lo : (B-1)^4 ≤ n := le_of_not_gt (Nat.find_min ex (show B-1 < B by omega))
  refine ⟨t,r,s,y,B,{1},∅,fun _ => m,fun _ => k,pt,le,prod,slope,lo,hi,?_,?_,?_,?_⟩
  · intro u hu
    obtain rfl := Finset.mem_singleton.mp hu
    exact ⟨hb,rfl,by simpa using eq,one⟩
  · simp
  · intro u _ p hp h3 bad
    exact (bad (good p hp h3)).elim
  · simp

end OMA.R_oeis_a282463_R1_H1_R1_H2_R1_H2_R1
