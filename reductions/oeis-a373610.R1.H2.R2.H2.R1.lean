import OMAReductions.R_oeis_a373610_R1_H2_R2

/-!
# A373610, the no-smooth-witness branch

Use the parent reduction's ternary root for the modulus 2d, where d is a power
of three. For n divisible by 8 or congruent to 1 modulo 4, the same index
works modulo 4d. A larger quotient can be handled by lifting to 8d.
The bound 9/4 on the quotient relative to 4d closes the gap between these choices.

The resulting family covers three of the eight residue classes. In the remaining
classes, parity-matched octagonal differences are either twice an odd integer
or four times an odd integer. The two hypotheses distinguish these cases.
-/

open OMA.S_oeis_a373610 Finset
namespace OctagonalTernary

lemma digits {t : ℕ} (hp : IsPractical t) (m : ℕ) (hm : m < 2*t) :
    ∃ s ⊆ t.divisors, ∑ d ∈ s, d = m := by
  by_cases h : m < t
  · exact hp.2 m h
  obtain ⟨s,hs,e⟩ := hp.2 (m-t) (by omega)
  have ht : t ∉ s := by
    intro ht
    have hle : t ≤ ∑ d ∈ s, d := single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _) ht
    omega
  exact ⟨insert t s,insert_subset (Nat.mem_divisors_self t hp.1.ne') hs,
    by rw [sum_insert ht,e]; omega⟩

/-- The four large divisors fill the part of the range above twice the modulus.
A remainder smaller than every one of them is disjoint from them. -/
lemma extra_digits {t h : ℕ} (hp : IsPractical t) (ht : t = 12*h) (m : ℕ)
    (hm : m < 27*h) : ∃ s ⊆ t.divisors, ∑ d ∈ s, d = m := by
  by_cases hlow : m < 2*t
  · exact digits hp m hlow
  have hpos := hp.1
  have hchoice : ∃ w : ℕ, w ∣ t ∧ 2*h ≤ w ∧ w ≤ 3*h ∧
      22*h+w ≤ m ∧ m < 24*h+w := by
    by_cases mb : m < 26*h
    · exact ⟨2*h,⟨6,by omega⟩,by omega,by omega,by omega,by omega⟩
    · exact ⟨3*h,⟨4,by omega⟩,by omega,by omega,by omega,by omega⟩
  obtain ⟨w,hw,wlo,whi,mlo,mhi⟩ := hchoice
  obtain ⟨s,hs,e⟩ := hp.2 (m-(22*h+w)) (by omega)
  have small (d : ℕ) (hd : d ∈ s) : d < 2*h := by
    have hsum : d ≤ ∑ j ∈ s,j := single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hd
    omega
  have sep (d : ℕ) (hd : 2*h ≤ d) : d ∉ s := fun hh => (small d hh).not_ge hd
  refine ⟨insert t (insert (6*h) (insert (4*h) (insert w s))),?_,?_⟩
  · exact insert_subset (Nat.mem_divisors_self t hpos.ne')
      (insert_subset (Nat.mem_divisors.mpr ⟨⟨2,by omega⟩,hpos.ne'⟩)
      (insert_subset (Nat.mem_divisors.mpr ⟨⟨3,by omega⟩,hpos.ne'⟩)
      (insert_subset (Nat.mem_divisors.mpr ⟨hw,hpos.ne'⟩) hs)))
  · have ht' : t ∉ insert (6*h) (insert (4*h) (insert w s)) := by
      simp only [mem_insert,not_or]
      exact ⟨by omega,by omega,by omega,sep t (by omega)⟩
    have h6 : 6*h ∉ insert (4*h) (insert w s) := by
      simp only [mem_insert,not_or]
      exact ⟨by omega,by omega,sep _ (by omega)⟩
    have h4 : 4*h ∉ insert w s := by
      simp only [mem_insert,not_or]
      exact ⟨by omega,sep _ (by omega)⟩
    rw [sum_insert ht',sum_insert h6,sum_insert h4,sum_insert (sep w wlo),e]
    omega

/-- Use the multiples of c for the quotient and divisors below c for the remainder. -/
lemma mul_digits {t c : ℕ} (hp : IsPractical t) (hc : 0 < c)
    (hd : ∀ m < c, ∃ s ⊆ t.divisors, ∑ d ∈ s, d = m) :
    IsPractical (t*c) := by
  refine ⟨Nat.mul_pos hp.1 hc,?_⟩
  intro m hm
  obtain ⟨s,hs,es⟩ := hp.2 (m/c) ((Nat.div_lt_iff_lt_mul hc).mpr hm)
  have hr := Nat.mod_lt m hc
  obtain ⟨r,hr',er⟩ := hd (m%c) hr
  have hi : Function.Injective fun i : ℕ => c*i := fun _ _ h => Nat.eq_of_mul_eq_mul_left hc h
  have hdis : Disjoint r (s.image fun i => c*i) := by
    rw [disjoint_left]
    intro d hd h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have he' := Nat.pos_of_mem_divisors (hs he)
    have hsum : c*e ≤ ∑ j ∈ r,j := single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    have := Nat.le_mul_of_pos_right c he'
    omega
  refine ⟨r ∪ (s.image fun i => c*i),?_,?_⟩
  · intro d hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,(Nat.mul_pos hp.1 hc).ne'⟩
    rcases mem_union.mp hd with h | h
    · exact dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hr' h)).1 _
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      rw [mul_comm t c]
      exact Nat.mul_dvd_mul_left c (Nat.mem_divisors.mp (hs he)).1
  · rw [sum_union hdis,sum_image hi.injOn,er,← Finset.mul_sum,es,Nat.mod_add_div]

lemma mul_small {t c : ℕ} (hp : IsPractical t) (hc : 0 < c) (hle : c ≤ 2*t) :
    IsPractical (t*c) :=
  mul_digits hp hc (fun m hm => digits hp m (lt_of_lt_of_le hm hle))

lemma practical_dyadic (a : ℕ) : IsPractical (2^a) := by
  induction a with
  | zero =>
    rw [pow_zero]
    exact ⟨one_pos,fun m hm => ⟨∅,empty_subset _,by simp; omega⟩⟩
  | succ a ih =>
    rw [pow_succ]
    exact mul_small ih (by decide) (by have := ih.1; omega)

lemma practical_modulus (a : ℕ) : IsPractical (4*3^a) := by
  induction a with
  | zero => simpa using practical_dyadic 2
  | succ a ih =>
    rw [pow_succ,← mul_assoc]
    have hp : 0 < 3^a := by positivity
    exact mul_small ih (by decide) (by omega)

lemma oct_plus (k : ℕ) : k*(3*k-2) + 2*k = 3*k^2 := by
  by_cases h : k = 0
  · simp [h]
  rw [Nat.mul_sub]
  have hle : k*2 ≤ k*(3*k) := Nat.mul_le_mul_left k (by omega)
  rw [show 2*k = k*2 by ring,Nat.sub_add_cancel hle]
  ring

lemma parity (k : ℕ) : (k%2=0 ∧ k*(3*k-2)%8=0) ∨ (k%2=1 ∧ k*(3*k-2)%4=1) := by
  have tab : ∀ x : Fin 8, (x.val%2=0 ∧ (3*x.val^2+6*x.val)%8=0) ∨
      (x.val%2=1 ∧ (3*x.val^2+6*x.val)%4=1) := by decide
  have h := tab ⟨k%8,Nat.mod_lt _ (by decide)⟩
  have hk : 3*(k%8)^2 + 6*(k%8) ≡ 3*k^2+6*k [MOD 8] :=
    (((Nat.mod_modEq k 8).pow 2).mul_left 3).add ((Nat.mod_modEq k 8).mul_left 6)
  rw [← oct_plus k] at hk
  rw [Nat.ModEq] at hk
  simp only at h
  omega

/-- The first index j is below 2d. If the difference is too large for 4d,
the next lift costs strictly less than 36d². -/
lemma lift {n j d : ℕ} (hd : d % 2 = 1) (hj : j < 2*d)
    (hh : j*(3*j-2) ≡ n [MOD 2*d]) (hn : n % 8 = 0 ∨ n % 4 = 1)
    (hlo : j*(3*j-2) + 36*d^2 < n) :
    ∃ k : ℕ, k*(3*k-2) < n ∧ k*(3*k-2) ≡ n [MOD 8*d] := by
  have hd8 : Nat.Coprime 8 d := by
    have hc : Nat.Coprime 2 d := Nat.coprime_two_left.mpr (by exact Nat.odd_iff.mpr hd)
    exact hc.pow_left 3
  have hd' := hh.of_dvd (dvd_mul_left d 2)
  have h2 := hh.of_dvd (dvd_mul_right 2 d)
  rw [Nat.ModEq] at h2
  by_cases h : j*(3*j-2)%8 = n%8
  · exact ⟨j,by omega,(Nat.modEq_and_modEq_iff_modEq_mul hd8).mp ⟨h,hd'⟩⟩
  have hj1 : j%2=1 ∧ j*(3*j-2)%4=1 ∧ n%4=1 := by have := parity j; omega
  let k := j+2*d
  have hdiff : k*(3*k-2) + 4*d = j*(3*j-2) + 4*d*(3*(j+d)) := by
    have ha := oct_plus k
    have hb := oct_plus j
    dsimp [k] at ha ⊢
    linear_combination ha - hb
  have hlt : k*(3*k-2) < n := by
    nlinarith [Nat.mul_lt_mul_of_pos_left hj (show 0 < d by omega)]
  have hd'' : k*(3*k-2) ≡ j*(3*j-2) [MOD d] := by
    apply Nat.ModEq.add_right_cancel' (4*d)
    rw [hdiff]
    apply Nat.ModEq.add_left
    have hh' : d ∣ 4*d := dvd_mul_left d 4
    rw [Nat.ModEq,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hh' _),
      Nat.mod_eq_zero_of_dvd hh']
  have hx : 8 ∣ 4*d*(3*(j+d)) := by
    obtain ⟨l,hl⟩ := Nat.dvd_of_mod_eq_zero (show (j+d)%2=0 by omega)
    rw [hl]
    exact ⟨d*3*l,by ring⟩
  have hy := Nat.mod_eq_zero_of_dvd hx
  refine ⟨k,hlt,(Nat.modEq_and_modEq_iff_modEq_mul hd8).mp ⟨?_,hd''.trans hd'⟩⟩
  rw [Nat.ModEq]
  omega

/-- Lift from 2d to 4d if the quotient is small enough. When it is too large,
the second index gives a quotient suitable for 8d. -/
theorem ternary_window {n a : ℕ} (hn : n%8=0 ∨ n%4=1)
    (hlo : 12*(3^(a+1))^2 ≤ n) (hhi : n < 108*(3^(a+1))^2) : n ∉ S := by
  let d := 3^(a+1)
  have hd : d%2=1 := by
    dsimp [d]
    rw [Nat.pow_mod]
    simp
  obtain ⟨j,⟨hj,hh⟩,_⟩ :=
    OMA.R_oeis_a373610_R1_H2_R2.unique_ternary_root n (a+1)
  change j < 2*d*1 at hj
  change j*(3*j-2) ≡ n [MOD 2*d*1] at hh
  rw [mul_one] at hj hh
  change 12*d^2 ≤ n at hlo
  change n < 108*d^2 at hhi
  have hp : IsPractical (4*d) := practical_modulus (a+1)
  have hl : j*(3*j-2) < n := by
    nlinarith [oct_plus j, Nat.pow_lt_pow_left hj (by decide : 2 ≠ 0)]
  by_cases small : n ≤ j*(3*j-2) + 36*d^2
  · have hd4 : Nat.Coprime 4 d :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd)).pow_left 2
    have h4 : j*(3*j-2) ≡ n [MOD 4] := by
      have h2 := hh.of_dvd (dvd_mul_right 2 d)
      have := parity j
      rw [Nat.ModEq] at h2 ⊢
      omega
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hd4).mp
      ⟨h4,hh.of_dvd (dvd_mul_left d 2)⟩
    obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' hl.le).mp hm
    have hpos : 0 < c := by by_contra! h; rw [show c = 0 by omega,mul_zero] at hc; omega
    have he : 4*d = 12*3^a := by dsimp [d]; rw [pow_succ]; ring
    have hle : c ≤ 27*3^a := by
      have he' : 4*d*(27*3^a) = 36*d^2 := by dsimp [d]; rw [pow_succ]; ring
      apply le_of_mul_le_mul_left _ hp.1
      rw [he']
      omega
    have hq := mul_digits hp hpos (fun m hm => extra_digits hp he m (hm.trans_le hle))
    exact fun hS => hS.2 ⟨4*d*c,j,hq,by omega⟩
  · obtain ⟨k,hlt,hk⟩ := lift hd hj hh hn (by omega)
    obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hk
    have hp' : IsPractical (8*d) := by
      rw [show 8*d = 4*d*2 by ring]
      exact mul_small hp (by decide) (by omega)
    have hpos : 0 < c := by by_contra! h; rw [show c = 0 by omega,mul_zero] at hc; omega
    have hle : c ≤ 2*(8*d) := by
      apply le_of_mul_le_mul_left _ hp'.1
      nlinarith [Nat.sub_add_cancel hlt.le]
    exact fun hS => hS.2 ⟨8*d*c,k,mul_small hp' hpos hle,by omega⟩

/-- No restriction on the residues at any odd prime is needed. -/
theorem ternary_family {n : ℕ} (hl : 108 ≤ n) (hn : n%8=0 ∨ n%4=1) : n ∉ S := by
  let a := Nat.log 9 (n/108)
  have hlo := Nat.pow_log_le_self 9 (show n/108 ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 9) (n/108)
  change 9^a ≤ n/108 at hlo
  change n/108 < 9^(a+1) at hhi
  rw [pow_succ] at hhi
  have he : (3^(a+1))^2 = 9^a*9 := by
    rw [← pow_mul,mul_comm (a+1),pow_mul]
    exact pow_succ 9 a
  apply ternary_window (a:=a) hn <;> rw [he] <;> omega


end OctagonalTernary
namespace OMA.R_oeis_a373610_R1_H2_R2_H2_R1

open OMA.S_oeis_a373610

-- HasSmoothWitness is a private abbreviation in the parent module.
-- The negated existential in each hypothesis is its exact expansion.

/-- For matching parity, n minus the octagonal number is 2 modulo 4. -/
def H1 : Prop :=
  ∀ n ∈ S, (n%4=2 ∨ n%4=3) →
    (¬ ∃ k a b : ℕ, (0 < a ∨ b=0) ∧ k*(3*k-2) ≡ n [MOD 2*3^a*5^b] ∧
      k*(3*k-2) < n ∧ n ≤ k*(3*k-2)+2*(2*3^a*5^b)^2) → n ≤ 4005819

/-- For matching parity, n minus the octagonal number is 4 modulo 8. -/
def H2 : Prop :=
  ∀ n ∈ S, n%8=4 →
    (¬ ∃ k a b : ℕ, (0 < a ∨ b=0) ∧ k*(3*k-2) ≡ n [MOD 2*3^a*5^b] ∧
      k*(3*k-2) < n ∧ n ≤ k*(3*k-2)+2*(2*3^a*5^b)^2) → n ≤ 4005819

theorem main : H1 → H2 → OMA.R_oeis_a373610_R1_H2_R2.H2 := by
  intro h1 h2 n hn hw
  by_cases lo : n < 108
  · omega
  by_cases good : n%8=0 ∨ n%4=1
  · exact (OctagonalTernary.ternary_family (by omega) good hn).elim
  by_cases h : n%8=4
  · exact h2 n hn h hw
  · exact h1 n hn (by omega) hw

end OMA.R_oeis_a373610_R1_H2_R2_H2_R1
