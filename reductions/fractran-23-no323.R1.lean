import OMAStatements.S_fractran_23_no323
import Mathlib

/-!
# From a six-fraction program to growth of a sequence of odd integers

Credit: @Antimony67. The statement is by @thatoneguy006.
Sources: https://wiki.bbchallenge.org/wiki/Fractran#Size_23:_11_Hydra-like_Cryptids
and https://wiki.bbchallenge.org/wiki/CounterScript#Cryptids

H1 is the exact transfer law with costs measured in single program
instructions. At the return state 5^x 11^e, the pair (x+1,e) is a
ceiling-walk state. It starts after the first step of that walk.
The theorem ceiling_iff gives the equivalence, including absorption.

H2 considers only the successive odd entries of the unabsorbed ceiling
sequence. The gap v is determined by the power of two in 3z+1.
We prove that nonhalting is equivalent, given H1, to the growth bound
8^n z_n < 2*27^n for every n. This is a single subsequence condition
without a height counter. The growth assertion remains open.

The ceiling-sequence lemmas are adapted from my PR 376945 for
ceil-hydra-walk, whose statement was formalized by @drdedge.
-/

namespace OMA.R_fractran_23_no323_R1
open OMA.S_fractran_23_no323

/-- Exact transfers of the six instructions between consecutive returns. -/
def H1 : Prop :=
  ∀ t c e : ℕ, run t = some (5^c * 11^e) →
    (e = 0 → run (t+1) = none) ∧
    (∀ k u : ℕ, c = 2*k → e = u+1 →
        run (t+(9*k+4)) = some (5^(3*k+1)*11^(u+3))) ∧
    (∀ k u : ℕ, c = 2*k+1 → e = u+1 →
        run (t+(9*k+7)) = some (5^(3*k+2)*11^u))

/-- A geometric upper bound on the sequence of odd return values. -/
def H2 : Prop :=
  ∀ z v : ℕ → ℕ, z 0=1 → (∀ n, z n%2=1) →
    (∀ n, 0<v n ∧ 2^(v n)*z (n+1) = 3^(v n-1)*(3*z n+1)) →
    ∀ n, 8^n*z n < 2*27^n

theorem orbit_exists : ∃ a c : ℕ → ℕ, a 0=1 ∧ c 0=0 ∧
    (∀ n, 2*a (n+1)=3*a n+a n%2) ∧
    (∀ n, c (n+1)=c n+a n%2) := by
  let a := Nat.rec (motive:=fun _ => ℕ) 1 (fun _ u => (3*u+1)/2)
  let c := Nat.rec (motive:=fun _ => ℕ) 0 (fun i v => v+a i%2)
  refine ⟨a,c,rfl,rfl,?_,fun _ => rfl⟩
  intro n
  change 2*((3*a n+1)/2)=3*a n+a n%2
  omega

theorem stays {n m : ℕ} (hn : run n = none) (h : n ≤ m) : run m = none := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact hn
  | succ k ih => rw [← Nat.add_assoc, run, ih (by omega)]; rfl

section Visits
variable (a c : ℕ → ℕ) (az : a 0=1) (cz : c 0=0)
variable (asuc : ∀ n, 2*a (n+1) = 3*a n+a n%2)
variable (csuc : ∀ n, c (n+1) = c n+a n%2)
include az cz asuc csuc

/-- The n-th return to powers of 5 and 11 represents position n+1 of the
ceiling walk. The final equation counts individual multiplications. -/
theorem visit (raw : H1) (n : ℕ) (safe : ∀ i ≤ n, i ≤ 3*c i) :
    ∃ x e t : ℕ, a (n+1)=x+1 ∧ e+(n+1)=3*c (n+1)+1 ∧
      run t = some (5^x*11^e) ∧ n ≤ t ∧ t+3*n+e+3=9*x := by
  induction n with
  | zero =>
    have h₁ := asuc 0
    have h₂ := csuc 0
    exact ⟨1,3,3,by omega,by omega,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨x,e,t,ha,he,hr,ht,hk⟩ := ih (fun i hi => safe i (by omega))
    have hb := safe (n+1) le_rfl
    have h₁ := asuc (n+1)
    have h₂ := csuc (n+1)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    let k := x/2
    have hq : x=2*k ∨ x=2*k+1 := by dsimp [k]; omega
    rcases hq with g|g
    · exact ⟨3*k+1,u+3,t+(9*k+4),by omega,by omega,
        (raw t x (u+1) hr).2.1 k u g rfl,by omega,by omega⟩
    · exact ⟨3*k+2,u,t+(9*k+7),by omega,by omega,
        (raw t x (u+1) hr).2.2 k u g rfl,by omega,by omega⟩

theorem criterion (raw : H1) :
    (∀ t, run t ≠ none) ↔ ∀ n, n ≤ 3*c n := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨x,e,t,_,he,hr,_⟩ := visit a c az cz asuc csuc raw n (fun i hi => ih i (by omega))
        have hn : e ≠ 0 := fun he => h (t+1) ((raw t x e hr).1 he)
        omega
  · intro h t ht
    obtain ⟨x,e,r,_,_,he,hr,_⟩ := visit a c az cz asuc csuc raw t (fun n _ => h n)
    have hu := stays ht hr
    rw [he] at hu
    cases hu

theorem clock (raw : H1) (t : ℕ) (h : run t=none) (hp : ∀ k<t, run k ≠ none) :
    ∃ x m : ℕ, run (t-1)=some (5^x) ∧ t+2+9*m=9*x := by
  have hbad : ¬ ∀ n, n ≤ 3*c n := fun hw =>
    (criterion a c az cz asuc csuc raw).mpr hw t h
  push Not at hbad
  have hv := Nat.find_spec hbad
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hbad ≠ 0 by omega)
  have hs (i : ℕ) (hi : i ≤ j) : i ≤ 3*c i :=
    le_of_not_gt (Nat.find_min hbad (show i < Nat.find hbad by omega))
  obtain ⟨x,e,s,_,he,hr,_,ht⟩ := visit a c az cz asuc csuc raw j hs
  rw [hj, Nat.succ_eq_add_one] at hv
  have hz : e=0 := by omega
  have hf := (raw s x e hr).1 hz
  have heq : t=s+1 := by
    rcases lt_trichotomy t (s+1) with ha|ha|ha
    · have hu := stays h (show t ≤ s by omega)
      rw [hr] at hu
      cases hu
    · exact ha
    · exact False.elim (hp _ ha hf)
  refine ⟨x,c (j+1),?_,by omega⟩
  rw [heq,Nat.add_sub_cancel,hr,hz,pow_zero,mul_one]

end Visits

section Ceiling
variable (T : ℕ × ℕ → ℕ × ℕ)
variable (hT : ∀ s : ℕ × ℕ, T s =
    if s.2=0 then s else if s.1%2=0 then (3*s.1/2,s.2-1)
    else ((3*s.1+1)/2,s.2+2))
include hT
variable (a c : ℕ → ℕ) (az : a 0=1) (cz : c 0=0)
variable (asuc : ∀ n, 2*a (n+1)=3*a n+a n%2)
variable (csuc : ∀ n, c (n+1)=c n+a n%2)
include az cz asuc csuc

/-- Continue the integer driving sequence independently, but use it to
describe the given walk only up to the first visit to height zero. -/
theorem before_zero (n : ℕ) (hp : ∀ i < n, i ≤ 3*c i) :
    T^[n] (1,1) = (a n, 3*c n+1-n) := by
  induction n with
  | zero => simp [az,cz]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => hp i (by omega))]
    have h := hp n (by omega)
    have h₁ := asuc n
    have h₂ := csuc n
    simp only [hT, if_neg (show 3*c n+1-n ≠ 0 by omega)]
    split <;> congr 1 <;> omega

theorem height_iff :
    (∀ n : ℕ, (T^[n] (1,1)).2 ≠ 0) ↔ ∀ n, n ≤ 3*c n := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have he := h n
      rw [before_zero T hT a c az cz asuc csuc n ih] at he
      change 3*c n+1-n ≠ 0 at he
      omega
  · intro h n
    rw [before_zero T hT a c az cz asuc csuc n (fun i _ => h i)]
    change 3*c n+1-n ≠ 0
    have := h n
    omega

end Ceiling

/-- The local T is precisely the step on the published CounterScript page. -/
theorem ceiling_iff (raw : H1) :
    let T (s : ℕ × ℕ) := if s.2=0 then s else if s.1%2=0 then (3*s.1/2,s.2-1)
      else ((3*s.1+1)/2,s.2+2)
    (∀ n, run n ≠ none) ↔ ∀ n : ℕ, (T^[n] (1,1)).2 ≠ 0 := by
  intro T
  obtain ⟨a,c,az,cz,asuc,csuc⟩ := orbit_exists
  exact (criterion a c az cz asuc csuc raw).trans
    (height_iff T (fun _ => rfl) a c az cz asuc csuc).symm


section Separation
variable (a : ℕ → ℕ) (az : a 0=1) (asuc : ∀ n, 2*a (n+1)=3*a n+a n%2)
include az asuc

lemma growing : StrictMono a := by
  have pos (n : ℕ) : 0 < a n := by
    induction n with
    | zero => omega
    | succ n ih => have := asuc n; omega
  exact strictMono_nat_of_lt_succ fun n => by
    have := pos n
    have h := asuc n
    omega

/-- Matching a length-k word at two sites forces a gap of at least 2^k. -/
theorem separated (i j k : ℕ) (hij : i < j)
    (he : ∀ r < k, a (i+r)%2 = a (j+r)%2) : 2^k ≤ a j - a i := by
  have hs := growing a az asuc
  have hd (u v l : ℕ) (huv : u < v)
      (hw : ∀ r < l, a (u+r)%2 = a (v+r)%2) : 2^l ∣ a v-a u := by
    induction l generalizing u v with
    | zero => simp
    | succ l ih =>
      have h0 := hw 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hh := asuc u
      have hg := asuc v
      have hu := hs huv
      have hv := hs (show u+1 < v+1 by omega)
      have hx : 2*(a (v+1)-a (u+1))=3*(a v-a u) := by omega
      have hc : Nat.Coprime (2^(l+1)) 3 := Nat.Coprime.pow_left _ (by decide)
      apply hc.dvd_of_dvd_mul_left
      rw [← hx,pow_succ']
      apply Nat.mul_dvd_mul_left
      apply ih (u+1) (v+1) (by omega)
      intro r hr
      rw [show u+1+r=u+(r+1) by omega,show v+1+r=v+(r+1) by omega]
      exact hw _ (by omega)
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt (hs hij)) (hd i j k hij he)

theorem no_period (i p : ℕ) (hp : 0 < p) :
    ¬ ∀ j ≥ i, a j%2 = a (j+p)%2 := by
  intro h
  have hu := separated a az asuc i (i+p) (a (i+p)) (by omega) (by
    intro r _
    rw [show i+p+r = i+r+p by omega]
    exact h (i+r) (by omega))
  have ht (n : ℕ) : n < 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hh := ht (a (i+p))
  omega

end Separation
section OddVisits
variable (a : ℕ → ℕ) (az : a 0=1) (asuc : ∀ n, 2*a (n+1)=3*a n+a n%2)
include az asuc

theorem next_odd (p : ℕ) :
    ∃ v : ℕ, 0<v ∧ a (p+v)%2=1 ∧ ∀ r : ℕ, 0<r → r<v → a (p+r)%2=0 := by
  have hx : ∃ l : ℕ, 0<l ∧ a (p+l)%2=1 := by
    by_contra! h
    apply no_period a az asuc (p+1) 1 (by decide)
    intro j hj
    have h0 := h (j-p) (by omega)
    have h1 := h (j+1-p) (by omega)
    rw [show p+(j-p)=j by omega] at h0
    rw [show p+(j+1-p)=j+1 by omega] at h1
    omega
  obtain ⟨h0,h1⟩ := Nat.find_spec hx
  refine ⟨Nat.find hx,h0,h1,?_⟩
  intro r hr hd
  have hu := Nat.find_min hx hd
  omega

variable (c : ℕ → ℕ) (cz : c 0=0) (csuc : ∀ n, c (n+1)=c n+a n%2)
include csuc

omit az in
theorem gap (p v : ℕ) (hp : a p%2=1) (hv : 0<v)
    (he : ∀ r : ℕ, 0<r → r<v → a (p+r)%2=0) :
    2^v*a (p+v)=3^(v-1)*(3*a p+1) ∧ c (p+v)=c p+1 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  clear hv
  induction u with
  | zero =>
    have h₁ := asuc p
    have h₂ := csuc p
    norm_num
    omega
  | succ u ih =>
    obtain ⟨hx,hy⟩ := ih (fun r hr hl => he r hr (by omega))
    have step := asuc (p+(u+1))
    have hstep := csuc (p+(u+1))
    have h₀ := he (u+1) (by omega) (by omega)
    rw [h₀, add_zero] at step hstep
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hx hy ⊢
    constructor
    · rw [show p+(u+1+1) = p+(u+1)+1 by omega,pow_succ 2 (u+1),mul_assoc,step,
        mul_left_comm _ 3, hx,pow_succ]
      ring
    · rw [show p+(u+1+1)=p+(u+1)+1 by omega,hstep,hy]

include cz

/-- I enumerates the positions of the odd entries of the ceiling sequence.
The gap v is determined by the exact power of two in 3*a+1. -/
theorem sampled :
    ∃ I v : ℕ → ℕ, I 0=0 ∧ (∀ n, I (n+1)=I n+v n) ∧
      (∀ n, 0<v n) ∧ (∀ n, a (I n)%2=1) ∧ (∀ n, c (I n)=n) ∧
      ∀ n, 2^(v n)*a (I (n+1))=3^(v n-1)*(3*a (I n)+1) := by
  choose g hg using next_odd a az asuc
  let I := Nat.rec (motive:=fun _ => ℕ) 0 (fun _ i => i+g i)
  have he (n : ℕ) : I (n+1) = I n + g (I n) := rfl
  have ho (n : ℕ) : a (I n)%2=1 := by
    cases n with
    | zero => change a 0%2=1; rw [az]
    | succ n => rw [he]; exact (hg _).2.1
  have hh (n : ℕ) := gap a asuc c csuc (I n) (g (I n)) (ho n) (hg _).1 (hg _).2.2
  refine ⟨I,fun n => g (I n),rfl,he,fun n => (hg _).1,ho,?_,?_⟩
  · intro n
    induction n with
    | zero => exact cz
    | succ n ih => rw [he,(hh n).2,ih]
  · intro n
    rw [he]
    exact (hh n).1

omit csuc cz in
theorem window_power (m i : ℕ) : i ≤ 3*m ↔ 8^m*a i < 2*27^m := by
  have hl (n : ℕ) : 2*3^n ≤ 2^n*a (n+1) := by
    induction n with
    | zero => have h := asuc 0; norm_num [az] at h ⊢; omega
    | succ n ih =>
      have e := asuc (n+1)
      rw [pow_succ,pow_succ 2 n,mul_assoc (2^n)]
      nlinarith only [ih, Nat.mul_le_mul_left (2^n)
        (show 3*a (n+1) ≤ 2*a (n+1+1) by omega)]
  have hu (n : ℕ) : 2^n*(a n+1) ≤ 2*3^n := by
    induction n with
    | zero => norm_num [az]
    | succ n ih =>
      have e := asuc n
      rw [pow_succ 2 n, mul_assoc (2^n),pow_succ 3 n]
      nlinarith only [ih,Nat.mul_le_mul_left (2^n)
        (show 2*(a (n+1)+1) ≤ 3*(a n+1) by omega)]
  have he : 8^m=(2:ℕ)^(3*m) := by norm_num [pow_mul]
  have hf : 27^m=(3:ℕ)^(3*m) := by norm_num [pow_mul]
  rw [he,hf]
  have hm := (growing a az asuc).monotone
  constructor
  · intro h
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (hm h))
      (by positivity)) (hu _)
  · intro h
    by_contra! hb
    exact (not_le_of_gt h) ((hl (3*m)).trans
      (Nat.mul_le_mul_left _ (hm (Nat.succ_le_of_lt hb))))

end OddVisits
theorem coverage (a c I v : ℕ → ℕ)
    (csuc : ∀ n, c (n+1)=c n+a n%2)
    (stepI : ∀ n, I (n+1)=I n+v n)
    (pos : ∀ n, 0<v n) (odd : ∀ n, a (I n)%2=1)
    (bound : ∀ n, I n ≤ 3*n) :
    ∀ n, n ≤ 3*c n := by
  have cover (n : ℕ) : ∃ m, n ≤ I m ∧ m ≤ c n := by
    induction n with
    | zero => exact ⟨0, Nat.zero_le _, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨m,hm,hc⟩ := ih
      rw [csuc]
      by_cases h : n=I m
      · have hv := pos m
        have ho : a n%2 = 1 := h.symm ▸ odd m
        exact ⟨m+1, by rw [stepI]; omega,by omega⟩
      · exact ⟨m,by omega,by omega⟩
  intro n
  obtain ⟨m,hm,hc⟩ := cover n
  exact hm.trans ((bound m).trans (Nat.mul_le_mul_left _ hc))

/-- An odd quotient determines the exponent uniquely. -/
lemma gap_le (a b c u v : ℕ) (hb : b%2=1)
    (hu : 2^u*b=3^(u-1)*(3*a+1)) (hv : 2^v*c=3^(v-1)*(3*a+1)) : v ≤ u := by
  by_contra! h
  have hc : Nat.Coprime (2^v) (3^(v-1)) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
  have hd : 2^v ∣ 3*a+1 := hc.dvd_of_dvd_mul_left ⟨c,hv.symm⟩
  have hm : 2^(u+1) ∣ 2^u*b := hu.symm ▸
    (dvd_mul_of_dvd_right ((pow_dvd_pow 2 (Nat.succ_le_of_lt h)).trans hd) (3^(u-1)))
  rw [pow_succ] at hm
  have he : 2 ∣ b := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^u) hm
  omega

/-- There is exactly one possible sequence of odd values. -/
theorem same_odd (b c u v : ℕ → ℕ) (h0 : b 0 = c 0)
    (hb : ∀ m, b m%2=1) (hc : ∀ m, c m%2=1)
    (hu : ∀ m, 2^(u m)*b (m+1) = 3^(u m-1)*(3*b m+1))
    (hv : ∀ m, 2^(v m)*c (m+1) = 3^(v m-1)*(3*c m+1)) :
    ∀ m, b m = c m := by
  intro m
  induction m with
  | zero => exact h0
  | succ m ih =>
    have h₁ := hu m
    have h₂ := hv m
    rw [ih] at h₁
    have he : u m = v m := le_antisymm
      (gap_le _ _ _ _ _ (hc _) h₂ h₁) (gap_le _ _ _ _ _ (hb _) h₁ h₂)
    rw [he] at h₁
    exact Nat.eq_of_mul_eq_mul_left (show 0 < 2^(v m) by positivity) (h₁.trans h₂.symm)

theorem main : H1 → H2 → type_of% @OMA.S_fractran_23_no323.main := by
  intro raw bound
  obtain ⟨a,c,az,cz,asuc,csuc⟩ := orbit_exists
  obtain ⟨I,v,h0,hi,hp,ho,_,hg⟩ := sampled a az asuc c cz csuc
  have hb := bound (fun n => a (I n)) v (by rw [h0,az]) ho (fun n => ⟨hp n,hg n⟩)
  exact (criterion a c az cz asuc csuc raw).mpr
    (coverage a c I v csuc hi hp ho (fun n => (window_power a az asuc n _).mpr (hb n)))

theorem necessary (raw : H1) (hn : ∀ t, run t ≠ none) : H2 := by
  intro z w hz ho hw m
  obtain ⟨a,c,az,cz,asuc,csuc⟩ := orbit_exists
  obtain ⟨I,v,h0,_,_,hodd,hcnt,hg⟩ := sampled a az asuc c cz csuc
  have hsame := same_odd z (fun n => a (I n)) w v (by rw [h0,az,hz]) ho hodd
    (fun n => (hw n).2) hg m
  have h := (criterion a c az cz asuc csuc raw).mp hn (I m)
  rw [hcnt] at h
  rw [hsame]
  exact (window_power a az asuc m (I m)).mp h

theorem firstFailure (raw : H1) (t : ℕ) (h : run t=none)
    (hp : ∀ k<t, run k ≠ none) : t % 9 = 7 ∧ ∃ x : ℕ, run (t-1)=some (5^x) := by
  obtain ⟨a,c,az,cz,asuc,csuc⟩ := orbit_exists
  obtain ⟨x,m,hlast,ht⟩ := clock a c az cz asuc csuc raw t h hp
  exact ⟨by omega,⟨x,hlast⟩⟩

end OMA.R_fractran_23_no323_R1
