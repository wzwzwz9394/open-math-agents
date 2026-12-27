import OMAReductions.R_oeis_a262536_R1

/-!
# Sun's prime between a sum of powers and a power

For fixed z and n, C(B) counts the lattice points 1 ≤ x ≤ y < z
with x^n + y^n ≤ B. The tests require only two comparisons of sums
of integer roots, one on each side of z^n. Using p-1 on the lower side
and p on the upper side enforces strict prime inequalities.

The lower test for central base y and the pair (1,z) also handles
every larger summand y > z. Bertrand and elementary power growth
cut off large exponents. The case n = 5, z = 17 on the upper side
is proved directly, retaining the exact unordered exception.

Both count identities are open. The final theorem gives the converse.
-/

-- Reduction oeis-a262536.R1.H2.R1 of step oeis-a262536.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a262536_R1_H2_R1

open OMA.S_oeis_a262536 Finset

/-- No increase from just below a prime to the central power. -/
def H1 : Prop := ∀ z n : ℕ, 2 ≤ z → 3 < n → n < 2*(z-1) →
    (n = 4 ∨ n = 6 ∨ n = 9 ∨ n.Prime) →
    let C (B : ℕ) := ∑ y ∈ Ico 1 z, min y (Nat.nthRoot n (B-y^n))
    ∃ p : ℕ, p.Prime ∧ p < z^n ∧ C (p-1) = C (z^n)

/-- No increase from the central power to a prime above it.
The exceptional central power is dealt with separately. -/
def H2 : Prop := ∀ z n : ℕ, 2 ≤ z → 3 < n → n < z-1 →
    (n = 4 ∨ n = 6 ∨ n = 9 ∨ n.Prime) → ¬ (n = 5 ∧ z = 17) →
    let C (B : ℕ) := ∑ y ∈ Ico 1 z, min y (Nat.nthRoot n (B-y^n))
    ∃ p : ℕ, p.Prime ∧ z^n < p ∧ p ≤ 2*z^n ∧ C (z^n) = C p

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375803
-- Credit: @kumagi

theorem exponent (m : ℕ) (hm : 3 < m) :
    ∃ n : ℕ, 3 < n ∧ (n = 4 ∨ n = 6 ∨ n = 9 ∨ n.Prime) ∧ n ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases pr : m.Prime
    · exact ⟨m,hm,Or.inr (Or.inr (Or.inr pr)),dvd_refl _⟩
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ m)).mp pr
    by_cases h : 3 < a
    · obtain ⟨n,hn,hn',hd⟩ := ih a ha h
      exact ⟨n,hn,hn',hd.trans ⟨b,hab.symm⟩⟩
    by_cases h' : 3 < b
    · obtain ⟨n,hn,hn',hd⟩ := ih b hb h'
      exact ⟨n,hn,hn',hd.trans ⟨a,by rw [mul_comm,hab]⟩⟩
    refine ⟨m,hm,?_,dvd_refl _⟩
    interval_cases a <;> interval_cases b <;> norm_num at hab <;> omega

private lemma increment (a n : ℕ) (hn : 2 ≤ n) :
    a^n + n*a^(n-1) < (a+1)^n := by
  induction n, hn using Nat.le_induction with
  | base => simp only [show 2-1 = 1 by decide, pow_one]; nlinarith
  | succ n hn ih =>
    have h : a^(n-1)*a = a^n := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have aux := Nat.mul_lt_mul_of_pos_right ih (by omega : 0 < a+1)
    rw [pow_succ a n, pow_succ (a+1) n, Nat.add_sub_cancel]
    linarith only [aux,congrArg (fun v => n*v) h, Nat.zero_le (n*a^(n-1))]


/-- A horizontal step of the count is equivalent to an empty interval
for every row of the triangle. Positivity prevents truncation at zero
from adding spurious solutions. -/
theorem flat {z n L U : ℕ} (hn : 0 < n) (lu : L ≤ U) :
    (∑ y ∈ Ico 1 z, min y (Nat.nthRoot n (L-y^n))) =
      (∑ y ∈ Ico 1 z, min y (Nat.nthRoot n (U-y^n))) ↔
    ∀ x y : ℕ, 0 < x → x ≤ y → y < z → x^n+y^n ≤ U → x^n+y^n ≤ L := by
  let row (B y : ℕ) := min y (Nat.nthRoot n (B-y^n))
  have test (B x y : ℕ) (hx : 0 < x) :
      x ≤ row B y ↔ x ≤ y ∧ x^n+y^n ≤ B := by
    have pos : 0 < x^n := by positivity
    unfold row
    rw [le_min_iff,Nat.le_nthRoot_iff hn.ne']
    omega
  have mono (y : ℕ) : row L y ≤ row U y := by
    by_cases h : 0 < row L y
    · obtain ⟨a,b⟩ := (test L _ y h).mp le_rfl
      exact (test U _ y h).mpr ⟨a,b.trans lu⟩
    omega
  change (∑ y ∈ Ico 1 z, row L y) = (∑ y ∈ Ico 1 z, row U y) ↔ _
  constructor
  · intro eqn x y hx hxy hy hsum
    have bound := (test U x y hx).mpr ⟨hxy,hsum⟩
    have rev : row U y ≤ row L y := by
      by_contra! bad
      exact eqn.not_lt (sum_lt_sum (fun a _ => mono a)
        ⟨y,mem_Ico.mpr ⟨hx.trans_le hxy,hy⟩,bad⟩)
    exact ((test L x y hx).mp (bound.trans rev)).2
  · intro empty
    refine sum_congr rfl fun y hy => le_antisymm (mono y) ?_
    by_cases h : 0 < row U y
    · obtain ⟨a,b⟩ := (test U _ y h).mp le_rfl
      exact (test L _ y h).mpr ⟨a,empty _ y h a (mem_Ico.mp hy).2 b⟩
    omega

private lemma twice (a n : ℕ) (hn : 2 ≤ n) (ha : a ≤ n) :
    2*a^n < (a+1)^n := by
  have gain := increment a n hn
  have le := Nat.mul_le_mul_right (a^(n-1)) ha
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)] at le
  omega

private lemma four (a n : ℕ) (hn : 3 < n) (ha : 2*a ≤ n) :
    4*a^n < (a+1)^n := by
  have l := twice a (n/2) (by omega) (by omega)
  have r := twice a (n-n/2) (by omega) (by omega)
  have h := Nat.mul_lt_mul_of_lt_of_lt l r
  rw [← pow_add,Nat.add_sub_of_le (by omega : n/2 ≤ n)] at h
  rw [show 4*a^n = (2*a^(n/2))*(2*a^(n-n/2)) by
    rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (by omega : n/2 ≤ n)]
    rfl]
  exact h

private lemma exceptional_upper {x y : ℕ} (hxy : x ≤ y) (hy : y < 17)
    (ne : ¬ Exception 5 x y 17) (gt : 17^5 < x^5+y^5) :
    PrimeBetween (x^5+y^5) (17^5) := by
  refine ⟨1419877,by norm_num,Or.inr ⟨by decide,?_⟩⟩
  by_cases h : y = 16
  · subst y
    have nx : x ≠ 13 := by
      rintro rfl
      exact ne ⟨rfl,rfl,rfl⟩
    by_cases low : x ≤ 12
    · have l := Nat.pow_le_pow_left low 5
      norm_num at l gt
      omega
    have l := Nat.pow_le_pow_left (show 14 ≤ x by omega) 5
    norm_num at l ⊢
    omega
  · by_cases low : x ≤ 14
    · have u := Nat.pow_le_pow_left low 5
      have v := Nat.pow_le_pow_left (show y ≤ 15 by omega) 5
      norm_num at u v gt
      omega
    have a : x = 15 := by omega
    have b : y = 15 := by omega
    rw [a,b]
    decide

private lemma lift_exception {n x y z k : ℕ} (hk : 0 < k)
    (ne : ¬ Exception (k*n) x y z) : ¬ Exception n (x^k) (y^k) (z^k) := by
  intro h
  have eq := h.2.2
  have dz : z ∣ 17 := eq ▸ dvd_pow_self z hk.ne'
  have pr : Nat.Prime 17 := by decide
  rcases pr.eq_one_or_self_of_dvd z dz with one | same
  · simp [one] at eq
  have k1 : k = 1 := by
    by_contra! nk
    have e := Nat.pow_le_pow_right (show 0 < z by omega) (show 2 ≤ k by omega)
    rw [eq,same] at e
    norm_num at e
  apply ne
  simpa [k1] using h

private lemma below (lower : H1) {n x y z : ℕ} (hn : 3 < n)
    (kind : n = 4 ∨ n = 6 ∨ n = 9 ∨ n.Prime)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y < z) (le : x^n+y^n ≤ z^n) :
    ∃ p : ℕ, p.Prime ∧ x^n+y^n < p ∧ p < z^n := by
  by_cases small : n < 2*(z-1)
  · obtain ⟨p,pr,hp,eqn⟩ := lower z n (by omega) hn small kind
    have a := (flat (n := n) (z := z) (L := p-1) (U := z^n)
      (by omega) (by omega)).mp eqn x y hx hxy hy le
    exact ⟨p,pr,by have := pr.pos; omega,hp⟩
  · have g := four (z-1) n hn (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z)] at g
    have a := Nat.pow_le_pow_left (show x ≤ z-1 by omega) n
    have b := Nat.pow_le_pow_left (show y ≤ z-1 by omega) n
    obtain ⟨p,pr,hp,cap⟩ := Nat.exists_prime_lt_and_le_two_mul (x^n+y^n) (by positivity)
    exact ⟨p,pr,hp,by omega⟩

private lemma ordered (lower : H1) (upper : H2) {n x y z : ℕ} (hn : 3 < n)
    (kind : n = 4 ∨ n = 6 ∨ n = 9 ∨ n.Prime) (hx : 0 < x) (hxy : x ≤ y)
    (hz : 0 < z) (hyz : y ≠ z) (ne : ¬ Exception n x y z) :
    PrimeBetween (x^n+y^n) (z^n) := by
  rcases lt_or_gt_of_ne hyz with hy | hy
  · rcases le_or_gt (x^n+y^n) (z^n) with le | gt
    · obtain ⟨p,pr,a,b⟩ := below lower hn kind hx hxy hy le
      exact ⟨p,pr,Or.inl ⟨a,b⟩⟩
    by_cases special : n = 5 ∧ z = 17
    · obtain ⟨rfl,rfl⟩ := special
      exact exceptional_upper hxy hy ne gt
    have small : n < z-1 := by
      by_contra! h
      have g := twice (z-1) n (by omega) h
      rw [Nat.sub_add_cancel (by omega : 1 ≤ z)] at g
      have a := Nat.pow_le_pow_left (show x ≤ z-1 by omega) n
      have b := Nat.pow_le_pow_left (show y ≤ z-1 by omega) n
      omega
    obtain ⟨p,pr,hp,_,eqn⟩ := upper z n (by omega) hn small kind special
    refine ⟨p,pr,Or.inr ⟨hp,?_⟩⟩
    by_contra! bad
    exact gt.not_ge ((flat (n := n) (z := z) (L := z^n) (U := p)
      (by omega) hp.le).mp eqn x y hx hxy hy bad)
  · have gap := Nat.pow_lt_pow_left hy (show n ≠ 0 by omega)
    have le : 1^n + z^n ≤ y^n := by rw [one_pow]; omega
    obtain ⟨p,pr,a,b⟩ := below lower hn kind (by decide : 0 < 1) hz hy le
    rw [one_pow] at a
    exact ⟨p,pr,Or.inr ⟨by omega,by omega⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a262536_R1.H2 := by
  intro lower upper m x y z hm hx hy hz nx ny ne
  obtain ⟨n,hn,kind,k,hk⟩ := exponent m hm
  have kp : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk; omega
  rw [hk,mul_comm n k] at ne ⊢
  rw [pow_mul,pow_mul,pow_mul]
  have exc := lift_exception kp ne
  rcases le_total x y with h | h
  · exact ordered lower upper hn kind (by positivity) (Nat.pow_le_pow_left h k)
      (by positivity) (fun e => ny (Nat.pow_left_injective kp.ne' e)) exc
  · rw [add_comm]
    apply ordered lower upper hn kind (by positivity) (Nat.pow_le_pow_left h k)
      (by positivity) (fun e => nx (Nat.pow_left_injective kp.ne' e))
    unfold Exception at *
    rwa [Sym2.eq_swap (a := y^k) (b := x^k)]

/-- The tests are necessary as well. Use the largest prime below z^n
and the least prime above z^n. -/
theorem necessary (sol : OMA.R_oeis_a262536_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro z n hz hn _ _
    let S := (range (z^n)).filter Nat.Prime
    have cap : 2 < z^n := by
      have a := Nat.pow_le_pow_left hz 4
      have b := Nat.pow_le_pow_right (by omega : 0 < z) (show 4 ≤ n by omega)
      omega
    have ne : S.Nonempty := ⟨2,mem_filter.mpr ⟨mem_range.mpr cap,Nat.prime_two⟩⟩
    let p := S.max' ne
    have mp : p ∈ S := max'_mem S ne
    obtain ⟨bp,pp⟩ := mem_filter.mp mp
    have lt := mem_range.mp bp
    refine ⟨p,pp,lt,(flat (by omega : 0 < n) (by omega : p-1 ≤ z^n)).mpr ?_⟩
    intro x y hx hxy hy le
    have exc : ¬ Exception n x y z := by
      rintro ⟨rfl,e,rfl⟩
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at le
    obtain ⟨q,pq,hq⟩ := sol n x y z hn hx (by omega) (by omega)
      (by omega) (by omega) exc
    have mq : q ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),pq⟩
    have qp : q ≤ p := le_max' S q mq
    omega
  · intro z n hz hn _ _ special
    have pos : 0 < z^n := Nat.pow_pos (by omega)
    obtain ⟨a,pa,ha,cap⟩ := Nat.exists_prime_lt_and_le_two_mul (z^n) pos.ne'
    have ex : ∃ q : ℕ, q.Prime ∧ z^n < q := ⟨a,pa,ha⟩
    have hp := Nat.find_spec ex
    refine ⟨Nat.find ex,hp.1,hp.2,(Nat.find_min' ex ⟨pa,ha⟩).trans cap,
      (flat (by omega : 0 < n) hp.2.le).mpr ?_⟩
    intro x y hx hxy hy le
    by_contra! gt
    have exc : ¬ Exception n x y z := fun e => special ⟨e.1,e.2.2⟩
    obtain ⟨q,pq,hq⟩ := sol n x y z hn hx (by omega) (by omega)
      (by omega) (by omega) exc
    have bound : Nat.find ex ≤ q := Nat.find_min' ex ⟨pq,by omega⟩
    omega


end OMA.R_oeis_a262536_R1_H2_R1
