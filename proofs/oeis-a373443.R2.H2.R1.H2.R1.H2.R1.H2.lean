import OMAReductions.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1

-- Step oeis-a373443.R2.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a373443.R2.H2.R1.H2.R1.H2.R1
-- Credit: @MonMothma1ABY

/-!
A373443. Counting small moduli with a square discriminant

This proves H2 of #382600, following #362135, #364121 and #366634.
Somu and Tran posed the conjecture at https://oeis.org/A373443.
Thanks to darealpandaboi for the formalization, ddanila for the
discriminant tests and Ali Romman for the divisor argument.
Source: https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons

Write G = 8FD. For factors x in the band 9F ≤ x² ≤ 18F, consider all
pairwise products M = xy. Failure of a representation confines both signs
of each root of 8n+1 modulo M to a short interval after rescaling.
The resulting constraint on the product of two inverse residues modulo
16D gives a weighted character sum with a large real part. Orthogonality
then bounds the square of the band size by 16D. A dyadic induction
combines these estimates with an elementary count modulo 30.
-/

namespace A373443Count
open Finset OMA.S_oeis_a373443
open OMA.R_oeis_a373443_R2_H2_R1_H2_R1.HexSieve (hex_poly hex_mono hex_congr lift_cover)
open OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1 (hex_at_sign merge_roots)

/-- The number of sums, counting zero, supplied by adjoining m to D. -/
def capacity (m : ℕ) : ℕ := if m=3 then 8 else if m=5 then 12 else 48

def loss (m : ℕ) : ℕ := capacity m / 2 - 1

lemma coverage {m D : ℕ} (key : m=3 ∨ m=5 ∨ m=15)
    (hd : ∃ e : ℕ, D=2^e) (hD : 16 ≤ D) :
    m*D ≤ capacity m * D - loss m ∧
    ∀ j : ℕ, j < capacity m * D - loss m →
      ∃ s ⊆ (m*D).divisors, ∑ d ∈ s, d = j := by
  exact OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1.coverage key hd hD

/-- The factorization lets us extend a divisor cover in two stages. -/
def Grows (A M : ℕ) : Prop :=
  ∃ d e : ℕ, M=d*e ∧ 0<d ∧ 0<e ∧ d≤A ∧ e≤A*d

lemma Grows.mono {A C M : ℕ} (h : Grows A M) (le : A ≤ C) : Grows C M := by
  obtain ⟨d,e,r,p,q,b,c⟩ := h
  exact ⟨d,e,r,p,q,b.trans le,c.trans (Nat.mul_le_mul_right _ le)⟩

lemma Grows.extend {B A M : ℕ} (pb : 0<B) (h : Grows A M)
    (cov : ∀ m : ℕ, m < A → ∃ s ⊆ B.divisors, ∑ d ∈ s, d = m) :
    ∀ m : ℕ, m < A*M → ∃ s ⊆ (B*M).divisors, ∑ d ∈ s, d = m := by
  obtain ⟨d,e,rfl,p,q,b,c⟩ := h
  rw [← mul_assoc,← mul_assoc]
  exact lift_cover (Nat.mul_pos pb p) q c (lift_cover pb p b cov)

/-- Shift the index back by a multiple of B. The residual quotient fits the extended cover. -/
theorem inside_step {a y x n D F B b M A C r : ℕ}
    (ey : y+D*x ≡ a [MOD M]) (lo : 44*F*D ≤ a) (hi : a ≤ 48*F*D)
    (small : ∀ j : ℕ, j+3*F*D ≤ a → j*(2*j-1) < n) (large : n ≤ a*(2*a-1))
    (eB : B=b*D) (pos : 0 < B) (hm : 0 < M) (cop : Nat.Coprime B M)
    (ha : a*(2*a-1) ≡ n [MOD B]) (hy : y*(2*y-1) ≡ n [MOD M])
    (base : B ≤ A) (um : Grows A M) (ca : C*D ≤ A)
    (cov : ∀ m : ℕ, m < A → ∃ s ⊆ B.divisors, ∑ d ∈ s, d = m)
    (low : 3*F ≤ b*r) (inv : b*r ≡ x [MOD M]) (len : b*r ≤ 44*F)
    (bound : 2*r*(96*F-b*r) ≤ C*M^2) :
    ∃ v j : ℕ, IsPractical v ∧ n=v+j*(2*j-1) := by
  have dd : B*r=D*(b*r) := by rw [eB]; ring
  have dd' : 3*F*D ≤ B*r := by rw [dd,mul_comm D]; exact Nat.mul_le_mul_right D low
  have nd : B*r ≤ a := by rw [dd,mul_comm D]; exact (Nat.mul_le_mul_right D len).trans lo
  let j := a-B*r
  have ej : j+B*r=a := Nat.sub_add_cancel nd
  have lt := small j (by omega)
  have jb : j ≡ a [MOD B] := by rw [←ej]; simp [Nat.ModEq]
  have jm : j ≡ y [MOD M] := by
    have er : B*r ≡ D*x [MOD M] := by rw [dd]; exact inv.mul_left D
    exact Nat.ModEq.add_right_cancel er (by rw [ej]; exact ey.symm)
  have he := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨(hex_congr jb).trans ha,(hex_congr jm).trans hy⟩
  have k : 2*(96*F-b*r)*D + 2*(B*r) = 192*F*D := by
    have eq : 96*F-b*r+b*r=96*F := by omega
    rw [dd]
    nlinarith only [congrArg (fun x : ℕ => 2*x*D) eq]
  have top : 2*(a+j) ≤ 2*(96*F-b*r)*D := by
    rw [show 192*F*D=4*(48*F*D) by ring] at k
    omega
  have bottom : 2*(96*F-b*r)*D*(B*r) ≤ B*M*(A*M) := by
    have rel := (Nat.mul_le_mul_right D bound).trans
      (show C*M^2*D ≤ A*M^2 by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ ca)
    nlinarith only [Nat.mul_le_mul_left B rel]
  have hh : n ≤ j*(2*j-1)+B*M*(A*M) := by
    have l := (Nat.mul_le_mul_right (B*r) top).trans bottom
    nlinarith only [hex_poly j,hex_poly a,large,l,ej,
      congrArg (fun x : ℕ => 2*(a+j)*x) ej, Nat.zero_le (B*r)]
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' lt.le).mp he
  have pt : 0 < t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt lt)
  have pm := Nat.mul_pos pos hm
  have bound : t ≤ A*M := Nat.le_of_mul_le_mul_left (by rw [← et]; exact Nat.sub_le_iff_le_add.mpr (by omega)) pm
  have lim := Nat.mul_le_mul_right t (Nat.mul_le_mul_right M base)
  refine ⟨B*M*t,j,⟨Nat.mul_pos pm pt,?_⟩,by omega⟩
  exact fun i h => lift_cover pm pt bound (um.extend pos cov) i (h.trans_le lim)

def SeedRoute (b C : ℕ) : Prop :=
  ∃ m ∈ [3,5,15], ∃ h ∈ [0,1,2,3], b=m*2^h ∧ b ∣ 120 ∧ C+1=capacity m*2^h ∧ 47≤C

private instance (b C : ℕ) : Decidable (SeedRoute b C) := by
  unfold SeedRoute
  infer_instance

/-- If there is no representation, every admissible shift must miss this interval. -/
def Outside (F M t : ℕ) : Prop :=
  ∀ b C r : ℕ, SeedRoute b C → 640*F ≤ C*M → 24*F ≤ b*r → b*r ≡ 120*t [MOD M] →
    b*r ≤ 352*F → 2*r*(768*F-b*r) ≤ C*M^2 → False

theorem outside {a y n D F M t : ℕ} (hd : ∃ e : ℕ, D=2^e) (dp : 32≤D)
    (hm : 0<M) (cop : M.Coprime 30) (um : M^2 ≤ 640*F*D ∨ Grows (47*D) M)
    (lo : 44*(8*F)*D ≤ a) (hi : a ≤ 48*(8*F)*D)
    (small : ∀ j : ℕ, j+3*(8*F)*D ≤ a → j*(2*j-1) < n) (large : n ≤ a*(2*a-1))
    (ha : a*(2*a-1) ≡ n [MOD 120*D]) (hy : y*(2*y-1) ≡ n [MOD M])
    (ey : y+D*(120*t) ≡ a [MOD M])
    (fail : ¬∃ v j : ℕ, IsPractical v ∧ n=v+j*(2*j-1)) : Outside F M t := by
  intro b C r ok enough low inv len bound
  obtain ⟨m,key,h,_,eb,dv,ec,lc⟩ := ok
  have key' : m=3 ∨ m=5 ∨ m=15 := by simpa using key
  have dh : ∃ i : ℕ, 2^h*D=2^i := by
    obtain ⟨e,rfl⟩ := hd
    exact ⟨h+e,(pow_add (2:ℕ) h e).symm⟩
  obtain ⟨base,cov⟩ := coverage key' dh (by have := Nat.le_mul_of_pos_left D (by positivity : 0 < (2:ℕ)^h); omega)
  rw [← mul_assoc m,← eb] at base cov
  have loss_le : loss m ≤ D := by rcases key' with rfl|rfl|rfl <;> norm_num [loss,capacity] <;> omega
  have ca : C*D ≤ capacity m*(2^h*D)-loss m := by
    rw [← mul_assoc,←ec,add_mul,one_mul]
    omega
  have limit : Grows (capacity m*(2^h*D)-loss m) M := by
    apply Grows.mono _ ca
    rcases um with um|um
    · have smallM : M ≤ C*D := by
        apply Nat.le_of_mul_le_mul_left _ hm
        nlinarith only [um,Nat.mul_le_mul_right D enough]
      exact ⟨M,1,(mul_one _).symm,hm,by decide,smallM,
        Nat.mul_pos (hm.trans_le smallM) hm⟩
    · exact um.mono (Nat.mul_le_mul_right D lc)
  have cp : (b*D).Coprime M := by
    obtain ⟨e,rfl⟩ := hd
    have c2 := cop.symm.of_dvd_left (show 2∣30 by decide)
    exact ((cop.symm.mul_left (c2.pow_left 2)).of_dvd_left (show b ∣ 30*2^2 from dv)).mul_left (c2.pow_left e)
  have pb : 0<b*D := by
    have bp := Nat.pos_of_dvd_of_pos dv (by decide)
    positivity
  exact fail (inside_step (F:=8*F) ey lo hi small large rfl pb hm cp
    (ha.of_dvd (Nat.mul_dvd_mul dv (dvd_refl D))) hy base limit ca cov
    (by omega) inv (by omega) (by rw [show 96*(8*F)=768*F by ring]; exact bound))

/-- A linear sufficient condition for the quadratic bound on the shift. -/
lemma tangent {b C F M r z w : ℕ} (pb : 0<b) (len : b*r ≤ 352*F) (wl : 2*w≤768)
    (line : 2*(768-2*w)*(b*r)+(2*w*w+b*C*z*z)*F ≤ 2*b*C*z*M) :
    2*r*(768*F-b*r) ≤ C*M^2 := by
  have sq1 : 2*(b*r)*(w*F) ≤ (b*r)^2+(w*F)^2 := two_mul_le_add_sq _ _
  have sq2 : 2*M*(z*F) ≤ M^2+(z*F)^2 := two_mul_le_add_sq _ _
  have wa : 768-2*w+2*w=768 := Nat.sub_add_cancel wl
  have ra : 768*F-b*r+b*r=768*F := Nat.sub_add_cancel (by omega)
  apply Nat.le_of_mul_le_mul_left _ pb
  nlinarith only [Nat.mul_le_mul_right F line, sq1, Nat.mul_le_mul_left (b*C) sq2,
    congrArg (fun v : ℕ => v*(b*r)*F) wa,congrArg (fun v : ℕ => v*(b*r)) ra]

lemma advance {F M t : ℕ} (avoid : Outside F M t) (b C d z w : ℕ)
    (route : SeedRoute b C) (dv : b ∣ 120) (wl : 2*w≤768)
    (enough : 640*F ≤ C*M) (low : b*d*M+24*F ≤ 120*t)
    (len : 120*t ≤ b*d*M+352*F)
    (line : 2*(768-2*w)*(120*t-b*d*M)+(2*w*w+b*C*z*z)*F ≤ 2*b*C*z*M) : False := by
  have pb := Nat.pos_of_dvd_of_pos dv (by decide)
  obtain ⟨r,er⟩ := Nat.dvd_sub (dvd_mul_of_dvd_left dv t) (dvd_mul_of_dvd_left (dvd_mul_right b d) M)
  have inv : b*r ≡ 120*t [MOD M] := by
    have e : 120*t=b*r+b*d*M := by omega
    rw [e]
    simp [Nat.ModEq]
  rw [er] at line
  exact avoid b C r route enough (by omega) inv (by omega) (tangent pb (by omega) wl line)

private lemma reach0 {F M t : ℕ} (avoid : Outside F M t) (lo : 72*F ≤ 8*M) (hi : 8*M ≤ 82*F)
    (start : 24*F ≤ 120*t) (finish : 120*t+60*F ≤ 120*M) : False := by
  have step0 : 30*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 120 383 0 9 294 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step1 : 40*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 30 95 1 9 114 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step2 : 60*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 40 95 1 9 204 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step3 : 80*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 60 191 1 9 204 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  exact advance avoid 40 95 2 9 300 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)

private lemma reach1 {F M t : ℕ} (avoid : Outside F M t) (lo : 82*F ≤ 8*M) (hi : 8*M ≤ 109*F)
    (start : 24*F ≤ 120*t) (finish : 120*t+60*F ≤ 120*M) : False := by
  have step0 : 24*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 120 383 0 10 270 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step1 : 30*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 24 63 1 10 85 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step2 : 40*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 30 95 1 10 126 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step3 : 60*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 40 95 1 10 229 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step4 : 80*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 60 191 1 10 229 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step5 : 90*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 40 95 2 10 126 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  exact advance avoid 30 95 3 10 247 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)

private lemma reach2 {F M t : ℕ} (avoid : Outside F M t) (lo : 109*F ≤ 8*M) (hi : 8*M ≤ 137*F)
    (start : 24*F ≤ 120*t) (finish : 120*t+60*F ≤ 120*M) : False := by
  have step0 : 15*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 120 383 0 14 228 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step1 : 20*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 15 47 1 14 92 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step2 : 24*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 20 47 1 14 78 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step3 : 40*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 24 63 1 14 242 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step4 : 48*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 40 95 1 14 133 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step5 : 60*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 24 63 2 14 187 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step6 : 75*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 60 191 1 14 228 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step7 : 80*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 15 47 5 14 92 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step8 : 96*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 40 95 2 14 242 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  exact advance avoid 24 63 4 14 267 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)

private lemma reach3 {F M t : ℕ} (avoid : Outside F M t) (lo : 137*F ≤ 8*M) (hi : 8*M ≤ 144*F)
    (start : 24*F ≤ 120*t) (finish : 120*t+60*F ≤ 120*M) : False := by
  have step0 : 15*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 120 383 0 17 281 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step1 : 20*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 15 47 1 17 110 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step2 : 30*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 20 47 1 17 195 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step3 : 48*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 30 95 1 17 332 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step4 : 60*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 24 63 2 17 229 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step5 : 72*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 60 191 1 17 229 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step6 : 90*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 24 63 3 17 332 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have step7 : 100*M+24*F ≤ 120*t := by
    by_contra! top
    exact advance avoid 30 95 3 17 195 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  exact advance avoid 20 47 5 17 282 (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
/-- The four overlapping ranges leave only two short intervals at the ends. -/
theorem concentration {F M t : ℕ} (avoid : Outside F M t) (lo : 9*F≤M) (hi : M≤18*F) :
    5*t<F ∨ 2*M<2*t+F := by
  by_contra! s
  have start : 24*F ≤ 120*t := by omega
  have finish : 120*t+60*F ≤ 120*M := by omega
  by_cases h : 8*M ≤ 82*F
  · exact reach0 avoid (by omega) h start finish
  by_cases k : 8*M ≤ 109*F
  · exact reach1 avoid (by omega) k start finish
  by_cases g : 8*M ≤ 137*F
  · exact reach2 avoid (by omega) g start finish
  exact reach3 avoid (by omega) (by omega) start finish

/-- Translate the two end intervals into one interval of length less than 7F/10. -/
def ShortRoots (a n M D F : ℕ) : Prop := ∀ z : ZMod M, 8*(n : ZMod M)+1=z*z →
  ∃ u : ℕ, 10*u<7*F ∧ z+480*(D : ZMod M)*u=4*(a : ZMod M)-1+480*D*((F/2 : ℕ) : ZMod M)

theorem short_roots {a n D F M : ℕ} (hd : ∃ e : ℕ, D=2^e) (dp : 32≤D)
    (hm : 0<M) (cop : M.Coprime 30) (um : M^2 ≤ 640*F*D ∨ Grows (47*D) M)
    (ml : 9*F≤M) (mh : M≤18*F)
    (lo : 44*(8*F)*D ≤ a) (hi : a ≤ 48*(8*F)*D)
    (small : ∀ j : ℕ, j+3*(8*F)*D ≤ a → j*(2*j-1) < n) (large : n ≤ a*(2*a-1))
    (ha : a*(2*a-1) ≡ n [MOD 120*D])
    (fail : ¬∃ v j : ℕ, IsPractical v ∧ n=v+j*(2*j-1)) : ShortRoots a n M D F := by
  intro z hz
  let _ : NeZero M := ⟨hm.ne'⟩
  have c2 := cop.symm.of_dvd_left (show 2∣30 by decide)
  obtain ⟨y,ez,hy⟩ := hex_at_sign (Nat.coprime_two_left.mp c2) z hz
  have cd : Nat.Coprime (D*120) M := by
    obtain ⟨e,rfl⟩ := hd
    exact (c2.pow_left e).mul_left (cop.symm.mul_left (c2.pow_left 2))
  let v := ZMod.unitOfCoprime (D*120) cd
  let t := ((↑v⁻¹ : ZMod M)*(a-y)).val
  have ey : y+D*(120*t) ≡ a [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [←mul_assoc,Nat.cast_add,Nat.cast_mul]
    unfold t
    rw [ZMod.natCast_zmod_val,show ((D*120 : ℕ) : ZMod M)=↑v by simp [v],←mul_assoc,Units.mul_inv,one_mul]
    ring
  have tm : t<M := ZMod.val_lt _
  have narrow := concentration (outside hd dp hm cop um lo hi small large ha hy ey fail) ml mh
  obtain ⟨u,smallu,eu⟩ : ∃ u : ℕ, 10*u<7*F ∧ u ≡ t+F/2 [MOD M] := by
    rcases narrow with left|right
    · exact ⟨t+F/2,by omega,Nat.ModEq.refl _⟩
    · refine ⟨t+F/2-M,by omega,?_⟩
      have eq : t+F/2-M+M=t+F/2 := by omega
      exact (show (t+F/2-M) ≡ t+F/2-M+M [MOD M] by simp [Nat.ModEq]).trans (by rw [eq])
  refine ⟨u,smallu,?_⟩
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ M).mpr ey
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ M).mpr eu
  rw [Nat.cast_add] at h2
  push_cast at h1
  rw [h2,←ez]
  linear_combination 4*h1

def UniformRoots (G n a : ℕ) : Prop :=
  ∀ F D M : ℕ, G=8*F*D → (∃ e : ℕ, D=2^e) → 32≤D → 0<M → M.Coprime 30 →
    9*F≤M → M≤18*F → Grows (47*D) M → ShortRoots a n M D F

theorem uniform_roots {G n k p : ℕ} (big : 65536 ≤ G)
    (en : n=k*(2*k-1)+32*G*p)
    (lk : 28*G ≤ k) (uk : k < 32*G) (lp : 64*G < p)
    (up : 2*p < 4*k+32*G-1) (rk : (k+G)%15=4) (rp : (p+G)%15=0)
    (fail : ¬∃ v j : ℕ, IsPractical v ∧ n=v+j*(2*j-1)) :
    UniformRoots G n (k+16*G) := by
  intro F D M eg hd dp lm co ml mu um
  let a := k+16*G
  have l : ∃ L : ℕ, 4*k+32*G=2*p+1+15*L := by
    refine ⟨(4*k+32*G-1-2*p)/15,?_⟩
    clear * - rk rp up
    omega
  obtain ⟨L,hL⟩ := l
  have diff : a*(2*a-1)=n+240*G*L := by
    unfold a
    nlinarith only [en,hex_poly k,hex_poly (k+16*G),congrArg (fun x : ℕ => 16*G*x) hL]
  have cap : (k+13*G)*(2*(k+13*G)-1)<n := by
    nlinarith only [hex_poly (k+13*G),hex_poly k,en,
      Nat.mul_lt_mul_of_pos_right uk (by omega : 0 < 52*G),
      Nat.mul_lt_mul_of_pos_left lp (by omega : 0 < 32*G), Nat.zero_le (G^2), big]
  have h : ShortRoots a n M D F := by
    apply short_roots hd dp (by omega) co (Or.inr um) ml mu _ _ _ (by rw [diff]; omega) _ fail
    · unfold a; nlinarith only [lk,eg]
    · unfold a; nlinarith only [uk,eg]
    · intro j hj
      have s : j ≤ k+13*G := by unfold a at hj; nlinarith only [eg,hj]
      exact (hex_mono s).trans_lt cap
    · rw [diff,eg,show 240*(8*F*D)*L=120*D*(16*F*L) by ring]
      simp [Nat.ModEq]
  exact h

/-- Applying the preceding restriction to both signs removes the root from the estimate. -/
def Focus (B F D M : ℕ) : Prop :=
  ∃ r : ℕ, r < 16*D ∧ M*r ≡ B [MOD 16*D] ∧
    5*(B+4*F*D) ≤ 5*(M*r)+52*F*D ∧ M*r ≤ B+16*F*D

lemma focus_of_roots {n a B F D M : ℕ}
    (_pf : 0<F) (pd : 0<D) (fe : F=2*(F/2))
    (cp : M.Coprime 30) (be : 15*B+1=4*a)
    (la : 352*F*D ≤ a) (ua : a < 384*F*D)
    (lm : 9*F≤M)
    (roots : ShortRoots a n M D F)
    (square : IsSquare (8*(n : ZMod M)+1)) : Focus B F D M := by
  obtain ⟨z,e⟩ := square
  obtain ⟨u,su,eu⟩ := roots _ e
  obtain ⟨v,sv,ev⟩ := roots (-z) (by rwa [neg_mul_neg])
  have base : 2*(F/2)=F := fe.symm
  have congr : 16*D*(u+v) ≡ B+16*D*F [MOD M] := by
    have unit : IsUnit (30 : ZMod M) := by
      simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using (ZMod.unitOfCoprime 30 cp.symm).isUnit
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    apply unit.mul_right_inj.mp
    have h := congrArg (Nat.cast : ℕ → ZMod M) be
    have ht := congrArg (Nat.cast : ℕ → ZMod M) base
    push_cast at h ht ⊢
    linear_combination eu + ev - 2*h + 480*D*ht

  have low : 16*D*(u+v) ≤ B+16*D*F := by
    nlinarith only [be,la,Nat.mul_lt_mul_of_pos_left su pd,
      Nat.mul_lt_mul_of_pos_left sv pd,Nat.mul_pos _pf pd]
  obtain ⟨r,er⟩ := (Nat.modEq_iff_dvd' low).mp congr
  have et : M*r+16*D*(u+v)=B+16*D*F := by omega
  refine ⟨r, Nat.lt_of_mul_lt_mul_left (show M*r < M*(16*D) from ?_),?_,?_,?_⟩
  · show M*r < M*(16*D)
    nlinarith only [et,be,ua,Nat.mul_le_mul_right D lm,Nat.zero_le (16*D*(u+v)),Nat.mul_pos _pf pd]
  · calc
      M*r ≡ M*r+16*D*(u+v) [MOD 16*D] := by simp [Nat.ModEq]
      _ = B+16*D*F := et
      _ ≡ B [MOD 16*D] := by simp [Nat.ModEq]
  · nlinarith only [et,Nat.mul_lt_mul_of_pos_left su pd,Nat.mul_lt_mul_of_pos_left sv pd]
  · nlinarith only [et,Nat.zero_le (16*D*(u+v))]

lemma ratio {x y F : ℕ} (lx : 9*F ≤ x^2) (ux : x^2 ≤ 18*F)
    (ly : 9*F ≤ y^2) (uy : y^2 ≤ 18*F) : 8*(x^2+y^2) ≤ 17*(x*y) := by
  have q : 2*x^4+2*y^4 ≤ 5*x^2*y^2 := by
    have h := Nat.mul_le_mul_left (2*x^2-y^2) (by omega : x^2≤2*y^2)
    rw [Nat.sub_mul,Nat.sub_mul] at h
    have l := Nat.mul_le_mul_right (x^2) (by omega : y^2≤2*x^2)
    have r := Nat.mul_le_mul_right (2*y^2) (by omega : y^2≤2*x^2)
    nlinarith only [h,l,r,Nat.sub_add_cancel l,Nat.sub_add_cancel r]
  have e : (8*(x^2+y^2))^2 ≤ (17*(x*y))^2 := by
    nlinarith only [q,Nat.zero_le (x^2*y^2)]
  by_contra! bad
  exact e.not_gt (Nat.pow_lt_pow_left bad (by decide))

lemma focus_close {D F B x y r : ℕ} (lm : 9*F ≤ x*y) (ub : B ≤ 103*F*D)
    (rat : 8*(x^2+y^2) ≤ 17*(x*y))
    (lo : 5*(B+4*F*D) ≤ 5*(x*y*r)+52*F*D) (hi : x*y*r ≤ B+16*F*D) :
    (B+4*F*D)*(x^2+y^2) ≤ 2*x^2*y^2*r+4*D*x^2*y^2 ∧
    2*x^2*y^2*r ≤ (B+4*F*D)*(x^2+y^2)+4*D*x^2*y^2 := by
  have e := Nat.mul_le_mul_right (D*(x*y)) lm
  constructor
  · nlinarith only [Nat.mul_le_mul_left (B+4*F*D) rat,Nat.mul_le_mul_right (x*y) ub,
      Nat.mul_le_mul_right (x*y) lo,e,Nat.zero_le (F*D*x*y)]
  · have z : 2*x*y ≤ x^2+y^2 := by
      have h : (2:ℝ)*x*y ≤ (x:ℝ)^2+(y:ℝ)^2 := by nlinarith only [sq_nonneg ((x:ℝ)-y)]
      exact_mod_cast h
    nlinarith only [Nat.mul_le_mul_left (B+4*F*D) z,Nat.mul_le_mul_right (x*y) hi,e,
      Nat.zero_le (F*D*x*y)]

namespace MidArc
open ZMod Finset AddChar ComplexConjugate

noncomputable def turn (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

lemma turn_size (t : ℝ) : Complex.normSq (turn t)=1 := by
  rw [Complex.normSq_eq_norm_sq,turn,Complex.norm_exp_ofReal_mul_I,one_pow]

/-- Rotate each factor separately so that the products point into a common arc. -/
noncomputable def direction (N C x : ℕ) : ℂ :=
  turn (-(2 * Real.pi / N) * (C / (2*(x:ℝ)^2)))

lemma direction_focus {D C x y : ℕ} (dp : 0<D) (xp : 0<x) (yp : 0<y)
    [NeZero (16*D)] (v : ZMod (16*D))
    (lo : C*(x^2+y^2) ≤ 2*x^2*y^2*v.val+4*D*x^2*y^2)
    (hi : 2*x^2*y^2*v.val ≤ C*(x^2+y^2)+4*D*x^2*y^2) :
    Real.sqrt 2 ≤ 2 * (direction (16*D) C x *
      (direction (16*D) C y * stdAddChar v)).re := by
  have low : (C:ℝ)*(x^2+(y:ℝ)^2) ≤ 2*(x:ℝ)^2*y^2*v.val+4*D*(x:ℝ)^2*y^2 := by
    exact_mod_cast lo
  have high : (2:ℝ)*x^2*y^2*v.val ≤ (C:ℝ)*(x^2+(y:ℝ)^2)+4*D*(x:ℝ)^2*y^2 := by
    exact_mod_cast hi
  let u : ℝ := v.val - C/(2*(x:ℝ)^2) - C/(2*(y:ℝ)^2)
  have bounds : |u| ≤ 2*(D:ℝ) := by
    apply abs_le.mpr
    unfold u
    constructor
    · field_simp
      linarith only [low]
    · field_simp
      linarith only [high]
  let t := (2 * Real.pi / (16*(D:ℝ))) * u
  have pp := Real.pi_pos
  have ht : |t| ≤ Real.pi / 4 := by
    unfold t
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi / (16*(D:ℝ)))]
    calc
      _ ≤ (2 * Real.pi / (16*(D:ℝ)))*(2*D) := by gcongr
      _ = _ := by field_simp; ring
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ht
  rw [Real.cos_abs,Real.cos_pi_div_four] at hc
  have he : direction (16*D) C x * (direction (16*D) C y * stdAddChar v) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    have h := stdAddChar_coe (N:=16*D) (v.val : ℤ)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_natCast] at h
    unfold direction turn
    rw [h,←Complex.exp_add,←Complex.exp_add]
    unfold t u
    push_cast
    congr 1
    ring
  rw [he,Complex.exp_ofReal_mul_I_re]
  linarith only [hc]
end MidArc
namespace MidArc
open ZMod Finset AddChar ComplexConjugate
variable {N : ℕ} [NeZero N]
private lemma orth (a b : ZMod N) :
    (∑ x : ZMod N, stdAddChar (x*a) * conj (stdAddChar (x*b))) =
      if a = b then (N : ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  by_cases e : a = b
  · simp [e, ZMod.card]
  · rw [if_neg e]
    simp_rw [mul_comm _ (a-b)]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (sub_ne_zero.mpr e))

lemma half_turn {h : ZMod N} (nz : h ≠ 0) (eq : h+h=0) :
    stdAddChar h = -1 := by
  have sq : (stdAddChar h)^2=1 := by
    rw [pow_two, ← AddChar.map_add_eq_mul, eq, AddChar.map_zero_eq_one]
  have ne : stdAddChar h ≠ 1 := by
    intro e
    have bad := sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N nz)
    change ∑ i : ZMod N, stdAddChar (h*i)=0 at bad
    have all (i : ZMod N) : stdAddChar (h*i)=1 := by
      rw [← ZMod.natCast_zmod_val i, mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, e, one_pow]
    simp [all, ZMod.card, NeZero.ne N] at bad
  exact (sq_eq_one_iff.mp sq).resolve_left ne

noncomputable def W (S : Finset ℕ) (R : ℕ → ZMod N) (w : ℕ → ℂ) (x : ZMod N) : ℂ :=
  ∑ b ∈ S, w b * stdAddChar (x*R b)

/-- Orthogonality computes the total squared mass of the weighted sum. -/
theorem weighted (S : Finset ℕ) (R : ℕ → ZMod N) (w : ℕ → ℂ)
    (inj : Set.InjOn R ↑S) (unit : ∀ a, Complex.normSq (w a)=1) :
    ∑ x : ZMod N, Complex.normSq (W S R w x) = S.card * (N : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← Complex.mul_conj, W, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  have inner (a : ℕ) (ha : a ∈ S) :
      ∑ x : ZMod N, ∑ b ∈ S, (w b * stdAddChar (x*R b)) * conj (w a * stdAddChar (x*R a)) = N := by
    rw [sum_comm]
    have part (b : ℕ) :
        ∑ x : ZMod N, (w b * stdAddChar (x*R b)) * conj (w a * stdAddChar (x*R a)) =
          (w b * conj (w a)) * (if R b=R a then (N : ℂ) else 0) := by
      rw [← orth, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [map_mul (starRingEnd ℂ),mul_mul_mul_comm]
    rw [sum_eq_single_of_mem a ha]
    · rw [part,if_pos rfl,Complex.mul_conj,unit]
      simp
    · intro b hb ne
      rw [part,if_neg (fun h => ne (inj hb ha h)),mul_zero]
  rw [sum_congr rfl inner]
  simp

/-- The translate by the half-period supplies a disjoint copy of the mass. -/
theorem spread {h : ZMod N} (nz : h≠0) (eq : h+h=0)
    (S : Finset ℕ) (L R : ℕ → ZMod N) (w : ℕ → ℂ)
    (il : Set.InjOn L ↑S) (ir : Set.InjOn R ↑S) (unit : ∀ a, Complex.normSq (w a)=1)
    (odd : ∀ a ∈ S, h*R a=h) (sep : ∀ a ∈ S, ∀ b ∈ S, L a+h ≠ L b)
    (pr : ∀ a ∈ S, ∀ b ∈ S,
      Real.sqrt 2 ≤ 2 * (w a * (w b * stdAddChar (L a*R b))).re) :
    S.card^2 ≤ N := by
  by_cases hs : S.card = 0
  · simp [hs]
  let A := S.image L
  have point (x) (hx : x ∈ A) :
      (S.card : ℝ)^2 ≤ 2 * Complex.normSq (W S R w x) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have le : (S.card : ℝ)*Real.sqrt 2 ≤ 2*(w a * W S R w (L a)).re := by
      unfold W
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      simpa using (sum_le_sum (s := S) (f := fun _ => Real.sqrt 2)
        (g := fun b => 2*(w a * (w b * stdAddChar (L a*R b))).re)
        (fun b hb => pr a ha b hb))
    have q := pow_le_pow_left₀ (by positivity) le 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at q
    have norm := Complex.normSq_apply (w a * W S R w (L a))
    rw [map_mul, unit, one_mul] at norm
    nlinarith only [q,norm,sq_nonneg (w a * W S R w (L a)).im]
  have rev (x : ZMod N) : W S R w (x+h) = -W S R w x := by
    unfold W
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    rw [add_mul,odd y hy,AddChar.map_add_eq_mul,half_turn nz eq,mul_neg_one,mul_neg]
  let C := A.image (· + h)
  have same : C.card=A.card := card_image_of_injective _ (add_left_injective h)
  have dis : Disjoint A C := by
    rw [disjoint_left]
    intro x hx hC
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hC
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,hb'⟩ := mem_image.mp hx
    exact sep a ha b hb hb'.symm
  have ac : A.card=S.card := card_image_of_injOn il
  have Both (x) (hx : x ∈ A ∪ C) :
      (S.card : ℝ)^2 ≤ 2 * Complex.normSq (W S R w x) := by
    rcases mem_union.mp hx with ha|hc
    · exact point x ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    rw [rev,Complex.normSq_neg]
    exact point y hy
  have hh : ((A ∪ C).card : ℝ) * (S.card : ℝ)^2 ≤ 2 * ((S.card : ℝ)*N) := calc
    _ = ∑ _x ∈ A ∪ C, (S.card : ℝ)^2 := by simp
    _ ≤ ∑ x ∈ A ∪ C, 2 * Complex.normSq (W S R w x) := sum_le_sum Both
    _ ≤ ∑ x : ZMod N, 2 * Complex.normSq (W S R w x) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => by
        rw [Complex.normSq_eq_norm_sq]; positivity)
    _ = _ := by rw [← Finset.mul_sum, weighted S R w ir unit]
  rw [card_union_of_disjoint dis,same,ac,Nat.cast_add] at hh
  have he : (S.card : ℝ) * S.card ≤ N := by
    have hp : 0 < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
    apply le_of_mul_le_mul_right _ hp
    linarith only [hh]
  rw [sq]
  exact_mod_cast he
end MidArc
namespace MidArc
variable {D : ℕ}

lemma is_unit (hd : ∃ j : ℕ, D=2^j) {a : ℕ} (ha : Odd a) :
    IsUnit (a : ZMod (16*D)) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  obtain ⟨e,rfl⟩ := hd
  rw [show 16*2^e=2^(4+e) by rw [pow_add]; rfl]
  exact (Nat.coprime_two_right.mpr ha).pow_right _

lemma by_odd {a : ℕ} (odd : Odd a) (h : ZMod (16*D)) (eq : h+h=0) :
    h*(a : ZMod (16*D))=h := by
  obtain ⟨t,e⟩ := odd
  rw [e]
  push_cast
  linear_combination (t : ZMod (16*D))*eq

lemma interval_inj {D a b : ℕ} (ab : a < b+8*D) (ba : b < a+8*D)
    (e : (a : ZMod (16*D)) = (b : ZMod (16*D))) : a=b := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ (16*D)).mp e
  have q := h.of_dvd (show 8*D ∣ 16*D from ⟨2,by omega⟩)
  rcases lt_trichotomy a b with l|l|l
  · exact False.elim ((show ¬8*D ∣ b-a from Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      ((Nat.modEq_iff_dvd' l.le).mp q))
  · exact l
  · exact False.elim ((show ¬8*D ∣ a-b from Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      ((Nat.modEq_iff_dvd' l.le).mp q.symm))

lemma label_sep {a b B : ℕ} (ab : a < b+8*D) (ba : b < a+8*D)
    (h : ZMod (16*D)) (eq : h+h=0) (nz : h ≠ 0) (val : h=↑(8*D : ℕ))
    (hd : ∃ j : ℕ, D=2^j) (bo : Odd B) (ao : Odd a) (ob : Odd b) :
    (B : ZMod (16*D))*(a : ZMod (16*D))⁻¹+h ≠ (B : ZMod (16*D))*(b : ZMod (16*D))⁻¹ := by
  intro bad
  have e : (b : ZMod (16*D))+h=(a : ZMod (16*D)) := by
    apply (is_unit hd bo).mul_right_inj.mp
    have k := congrArg (fun t : ZMod (16*D) => t * a * b) bad
    rw [add_mul,add_mul,by_odd ao h eq,by_odd ob h eq,mul_assoc _ _ (a : ZMod (16*D)),
      ZMod.inv_mul_of_unit _ (is_unit hd ao),mul_one,
      mul_right_comm ((B : ZMod (16*D))*(b : ZMod (16*D))⁻¹) (a : ZMod (16*D)) (b : ZMod (16*D)),
      mul_assoc _ _ (b : ZMod (16*D)),ZMod.inv_mul_of_unit _ (is_unit hd ob),mul_one] at k
    rw [mul_add,mul_comm _ h,by_odd bo h eq]
    exact k
  have e' := e
  rw [val,←Nat.cast_add] at e'
  have t := ((ZMod.natCast_eq_natCast_iff _ _ _).mp e').of_dvd
    (show 8*D ∣ 16*D from ⟨2,by omega⟩)
  have f : b ≡ a [MOD 8*D] := by simpa [Nat.ModEq] using t
  have same : a=b := by
    rcases lt_trichotomy a b with l|l|l
    · exact False.elim ((show ¬8*D ∣ b-a from Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
        ((Nat.modEq_iff_dvd' l.le).mp f.symm))
    · exact l
    · exact False.elim ((show ¬8*D ∣ a-b from Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
        ((Nat.modEq_iff_dvd' l.le).mp f))
  rw [same] at e
  exact nz (add_left_cancel (e.trans (add_zero _).symm))
end MidArc

namespace MidArc
lemma interval_R {D : ℕ} (hd : ∃ j : ℕ, D=2^j)
    (S : Finset ℕ) (odd : ∀ a ∈ S, Odd a) (span : ∀ a∈S, ∀ b∈S, a<b+8*D) :
    Set.InjOn (fun a : ℕ => (a : ZMod (16*D))⁻¹) ↑S := by
  intro x hx y hy eq
  have h1 := is_unit hd (odd x hx)
  have h2 := is_unit hd (odd y hy)
  have ex := ZMod.mul_inv_of_unit _ h1
  change (x : ZMod (16*D))⁻¹ = (y : ZMod (16*D))⁻¹ at eq
  rw [eq] at ex
  apply interval_inj (span x hx y hy) (span y hy x hx)
  calc
    _ = x * ((y : ZMod (16*D))⁻¹ * y) := by rw [ZMod.inv_mul_of_unit _ h2, mul_one]
    _ = _ := by rw [← mul_assoc, ex, one_mul]

lemma half_odd {D a : ℕ} (odd : Odd a) (h : ZMod (16*D)) (eq : h+h=0)
    (unit : IsUnit (a : ZMod (16*D))) : h*(a : ZMod (16*D))⁻¹=h := by
  have prod : h*(a : ZMod (16*D))=h := by
    obtain ⟨t,e⟩ := odd
    rw [e]
    push_cast
    linear_combination (t : ZMod (16*D))*eq
  calc
    _ = h*a*(a : ZMod (16*D))⁻¹ := by rw [prod]
    _ = h := by rw [mul_assoc,ZMod.mul_inv_of_unit _ unit,mul_one]
end MidArc

namespace MidArc
open Finset
lemma array_count {D F B : ℕ} (hd : ∃ e : ℕ, D=2^e) (dp : 32≤D) (bo : Odd B)
    (ub : B ≤ 103*F*D) (S : Finset ℕ) (odd : ∀ a ∈ S, Odd a)
    (span : ∀ a∈S, ∀ b∈S, a<b+8*D)
    (size : ∀ a∈S, 9*F≤a^2 ∧ a^2≤18*F)
    (cs : ∀ a ∈ S, ∀ b ∈ S, 9*F≤a*b ∧ Focus B F D (a*b)) : S.card^2 ≤ 16*D := by
  let _ : NeZero (16*D) := ⟨by omega⟩
  let h : ZMod (16*D) := ↑(8*D : ℕ)
  have nz : h≠0 := by
    intro bad
    have v : h.val=8*D := ZMod.val_natCast_of_lt (by omega)
    rw [bad,ZMod.val_zero] at v
    omega
  have eq : h+h=0 := by
    unfold h
    rw [← Nat.cast_add,show 8*D+8*D=16*D by omega,ZMod.natCast_self]
  let C : ZMod (16*D) := B
  have hu : IsUnit C := is_unit hd bo
  let R (a : ℕ) := (a : ZMod (16*D))⁻¹
  let L (a : ℕ) := C*R a
  have hR : Set.InjOn R ↑S := interval_R hd S odd span
  have hL : Set.InjOn L ↑S := by
    intro a ha b hb he
    exact hR ha hb (hu.mul_right_inj.mp he)

  let w := direction (16*D) (B+4*F*D)
  apply spread nz eq S L R w hL hR
  · intro a
    exact turn_size _
  · intro a ha
    exact half_odd (odd a ha) h eq (is_unit hd (odd a ha))
  · intro a ha b hb
    exact label_sep (span a ha b hb) (span b hb a ha) h eq nz rfl hd bo (odd a ha) (odd b hb)
  · intro a ha b hb
    obtain ⟨lm,r,lr,con,rl,ru⟩ := cs a ha b hb
    have ce := (ZMod.natCast_eq_natCast_iff _ _ (16*D)).mpr con
    rw [Nat.cast_mul] at ce
    have hi : ((a*b : ℕ) : ZMod (16*D))*(R a*R b)=1 := by
      unfold R
      rw [Nat.cast_mul,mul_mul_mul_comm,ZMod.mul_inv_of_unit _ (is_unit hd (odd a ha)),
        ZMod.mul_inv_of_unit _ (is_unit hd (odd b hb)),one_mul]
    have er : L a * R b = (r : ZMod (16*D)) := by
      unfold L C
      rw [mul_assoc,← ce,mul_right_comm _ (r : ZMod (16*D)),hi,one_mul]

    obtain ⟨lx,ux⟩ := size a ha
    obtain ⟨ly,uy⟩ := size b hb
    have out := focus_close lm ub (ratio lx ux ly uy) rl ru
    unfold w
    rw [er]
    apply direction_focus (by omega) (odd a ha).pos (odd b hb).pos
    · rw [ZMod.val_natCast_of_lt lr]
      exact out.1
    · rw [ZMod.val_natCast_of_lt lr]
      exact out.2
end MidArc

def SplitInterval (n F x : ℕ) : Prop :=
  x.Coprime 30 ∧ 9*F ≤ x^2 ∧ x^2 ≤ 18*F ∧ IsSquare (8*(n : ZMod (x^2))+1)

/-- The square moduli allow us to combine roots even when x and y share factors. -/
theorem interval_factors {G F D n a B : ℕ} (hu : UniformRoots G n a)
    (eg : G=8*F*D) (hd : ∃ e : ℕ, D=2^e) (dp : 32≤D)
    (pf : 0<F) (fe : F=2*(F/2)) (be : 15*B+1=4*a)
    (la : 44*G ≤ a) (ua : a < 48*G)
    (S : Finset ℕ) (span : ∀ a∈S, ∀ b∈S, a<b+8*D) (small : ∀ x∈S, x≤47*D) (hs : ∀ x∈S, SplitInterval n F x) :
    S.card^2 ≤ 16*D := by
  have hbo : Odd B := by refine ⟨B/2,?_⟩; omega
  have hodd (x : ℕ) (hx : x ∈ S) : Odd x :=
    Nat.coprime_two_right.mp ((hs x hx).1.of_dvd_right (by decide : 2 ∣ 30))
  have ua' : a < 384*F*D := by nlinarith only [ua,eg]
  have ub : B ≤ 103*F*D := by nlinarith only [be,ua',Nat.zero_le (F*D)]
  apply MidArc.array_count hd dp hbo ub S hodd span (fun x hx => ⟨(hs x hx).2.1,(hs x hx).2.2.1⟩)
  intro x hx y hy
  obtain ⟨cx,lx,ux,sx⟩ := hs x hx
  obtain ⟨cy,ly,uy,sy⟩ := hs y hy
  have px := (hodd x hx).pos
  have py := (hodd y hy).pos
  have cp := cx.mul_left cy
  have ⟨lm,um⟩ : 9*F≤x*y ∧ x*y≤18*F := by
    rcases le_total x y with h|h
    · constructor <;> nlinarith only [lx,uy,Nat.mul_le_mul_left x h,Nat.mul_le_mul_right y h]
    · constructor <;> nlinarith only [ly,ux,Nat.mul_le_mul_right x h,Nat.mul_le_mul_left y h]
  have growth : Grows (47*D) (x*y) := by
    refine ⟨x,y,rfl,px,py,small x hx,?_⟩
    exact (small y hy).trans (by simpa only [mul_one] using Nat.mul_le_mul_left (47*D) (show 1 ≤ x from px))
  have roots := hu F D (x*y) eg hd dp (Nat.mul_pos px py) cp (by omega) (by omega) growth
  exact ⟨lm,focus_of_roots pf (by omega) fe cp be (by nlinarith only [la,eg])
    ua' lm roots (merge_roots px py sx sy)⟩

def GoodFactor (n x : ℕ) := x.Coprime 30 ∧ IsSquare (8*(n : ZMod (x^2))+1)

def PrefixBand (n F : ℕ) (S : Finset ℕ) :=
  ∀ x∈S, GoodFactor n x ∧ x^2 ≤ 18*F

def BandLimit (n F D : ℕ) :=
  ∀ S : Finset ℕ, PrefixBand n F S → (∀ x∈S, 9*F≤x^2) → S.card^2 ≤ 16*D

theorem cover_band {G F D n a B : ℕ} (hu : UniformRoots G n a)
    (eg : G=8*F*D) (hd : ∃ e : ℕ, D=2^e) (dp : 32≤D)
    (pf : 0<F) (fe : F=2*(F/2)) (be : 15*B+1=4*a)
    (la : 44*G ≤ a) (ua : a < 48*G) (bound : F≤8*D^2) : BandLimit n F D := by
  intro S cap low
  have small (x) (hx : x ∈ S) : x≤12*D := by
    have top := (cap x hx).2
    by_contra! r
    have bad := Nat.pow_lt_pow_left r (by decide : 2≠0)
    nlinarith only [bad,top,bound]
  have span (x) (hx : x ∈ S) (y) (hy : y ∈ S) : x<y+8*D := by
    have sq : x^2≤2*y^2 := by have := (cap x hx).2; have := low y hy; omega
    have t := small x hx
    by_contra! r
    have bad := Nat.pow_le_pow_left (by omega : 3*y≤x) 2
    nlinarith only [sq,bad,low y hy,pf]
  apply interval_factors hu eg hd dp pf fe be la ua S span (fun x hx => by have := small x hx; omega)
  intro x hx
  exact ⟨(cap x hx).1.1,low x hx,(cap x hx).2,(cap x hx).1.2⟩

/-- Index the eight invertible residue classes modulo 30 for the smallest band. -/
def slot (x : ℕ) : ℕ :=
  if x=1 then 0 else if x=7 then 1 else if x=11 then 2 else if x=13 then 3 else
  if x=17 then 4 else if x=19 then 5 else if x=23 then 6 else 7

def ix (x : ℕ) : ℕ := 8*(x/30)+slot (x%30)

lemma slot_aux (x : ℕ) (hx : x.Coprime 30) :
    slot (x%30)<8 ∧ 15*slot (x%30) ≤ 4*(x%30) ∧
    (∀ y ∈ Finset.range 30, Nat.Coprime y 30 → slot (x%30) = slot y → x%30=y) := by
  have h : (x%30).Coprime 30 := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec 30 x, Nat.gcd_comm]
    exact hx
  have table : ∀ z ∈ Finset.range 30, Nat.Coprime z 30 →
      slot z < 8 ∧ 15*slot z ≤ 4*z ∧
      ∀ y ∈ Finset.range 30, Nat.Coprime y 30 → slot z=slot y → z=y := by decide
  exact table _ (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) h

lemma wheel_card {n F : ℕ} (S : Finset ℕ) (hs : PrefixBand n F S) :
    15*S.card ≤ 4*Nat.sqrt (18*F) + 15 := by
  have ix_inj : Set.InjOn ix ↑S := by
    intro x hx y hy e
    obtain ⟨lx,_,f⟩ := slot_aux x (hs x hx).1.1
    obtain ⟨ly,_,_⟩ := slot_aux y (hs y hy).1.1
    have cy : (y%30).Coprime 30 := by
      unfold Nat.Coprime
      rw [← Nat.gcd_rec 30 y, Nat.gcd_comm]
      exact (hs y hy).1.1
    change ix x=ix y at e
    unfold ix at e
    have r := f (y%30) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) cy (by omega)
    omega
  have sub : S.image ix ⊆ Finset.range (4*Nat.sqrt (18*F)/15+1) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have l := (slot_aux x (hs x hx).1.1).2.1
    have m : x ≤ Nat.sqrt (18*F) := Nat.le_sqrt.mpr (by rw [←sq]; exact (hs x hx).2)
    rw [Finset.mem_range]
    unfold ix
    omega
  have sz := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn ix_inj,Finset.card_range] at sz
  omega

open Real
lemma wheel_real {n F : ℕ} (hf : 1024≤F) (S : Finset ℕ) (hs : PrefixBand n F S) :
    5*(S.card : ℝ) ≤ 6*Real.sqrt F := by
  have l := wheel_card S hs
  have a : 15*(S.card : ℝ) ≤ 4*(Nat.sqrt (18*F) : ℝ)+15 := by exact_mod_cast l
  have b : (Nat.sqrt (18*F) : ℝ)^2 ≤ 18*(F:ℝ) := by
    rw [sq]
    exact_mod_cast Nat.le_sqrt.mp (le_refl (Nat.sqrt (18*F)))
  have c : 1024 ≤ (F:ℝ) := by exact_mod_cast hf
  have q := Real.sq_sqrt (Nat.cast_nonneg F)
  have d := Real.sqrt_nonneg (F:ℝ)
  have big : 32 ≤ Real.sqrt F := by nlinarith only [q,d,c]
  have t : 4*(Nat.sqrt (18*F) : ℝ) ≤ 17*Real.sqrt F := by
    nlinarith only [b,q,d,c,Nat.cast_nonneg (α:=ℝ) (Nat.sqrt (18*F))]
  linarith only [a,big,t]

/-- The slack term absorbs the contribution of one more band when F doubles. -/
def Budget (F D k : ℕ) : Prop :=
  ((k:ℝ)+10*Real.sqrt D)^2 ≤ 50*Real.sqrt ((F:ℝ)*D)

lemma budget_base {F D k : ℕ} (lo : 32*D ≤ F) (hi : F ≤ 128*D)
    (cap : 5*(k:ℝ) ≤ 6*Real.sqrt F) : Budget F D k := by
  have l : 32*(D:ℝ) ≤ F := by exact_mod_cast lo
  have u : (F:ℝ) ≤ 128*D := by exact_mod_cast hi
  have p : 36*(F:ℝ)+2500*D ≤ 650*Real.sqrt ((F:ℝ)*D) := by
    have t := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)
    have s := Real.sq_sqrt (by positivity : 0 ≤ (F:ℝ)*D)
    have rel : (36*(F:ℝ)+2500*D)^2 ≤ (650*Real.sqrt ((F:ℝ)*D))^2 := by
      nlinarith only [t,s,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg D),sq_nonneg (D:ℝ)]
    exact le_of_sq_le_sq rel (by positivity)
  have j : (k:ℝ)+10*Real.sqrt D ≤ 6/5*Real.sqrt F+10*Real.sqrt D := by linarith only [cap]
  unfold Budget
  apply (pow_le_pow_left₀ (by positivity) j 2).trans
  have kf := Real.sq_sqrt (Nat.cast_nonneg F)
  have kd := Real.sq_sqrt (Nat.cast_nonneg D)
  rw [Real.sqrt_mul (Nat.cast_nonneg F)] at p ⊢
  nlinarith only [p,kf,kd]

lemma budget_step {F D m k : ℕ} (old : Budget F (2*D) m) (small : k^2 ≤ 16*D) :
    Budget (2*F) D (m+k) := by
  have b : (k:ℝ)^2 ≤ 16*D := by exact_mod_cast small
  have c : (k:ℝ) ≤ 4*Real.sqrt D := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [b,Real.sq_sqrt (Nat.cast_nonneg D)]
  have p : 14*Real.sqrt D ≤ 10*Real.sqrt (2*(D:ℝ)) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg D),Nat.cast_nonneg (α:=ℝ) D,
      Real.sq_sqrt (by positivity : 0 ≤ 2*(D:ℝ))]
  unfold Budget at *
  push_cast at old ⊢
  rw [show 2*(F:ℝ)*D=F*(2*(D:ℝ)) by ring]
  exact (pow_le_pow_left₀ (by positivity) (by linarith only [p,c] :
    (m:ℝ)+k+10*Real.sqrt D ≤ (m:ℝ)+10*Real.sqrt (2*(D:ℝ))) 2).trans old

def IntervalLimits (G n : ℕ) : Prop :=
  ∀ F D : ℕ, G=8*F*D → (∃ j : ℕ, D=2^j) → 32≤D → 0<F → F=2*(F/2) → F≤8*D^2 → BandLimit n F D

lemma budget_all {G n : ℕ} (lim : IntervalLimits G n)
    (i D : ℕ) (eg : G=8*2^i*D) (hd : ∃ j : ℕ, D=2^j) (dp : 32≤D)
    (lo : 32*D≤2^i) (hi : 2^i≤8*D^2)
    (S : Finset ℕ) (hs : PrefixBand n (2^i) S) : Budget (2^i) D S.card := by
  induction i generalizing D S with
  | zero =>
    rw [pow_zero] at lo
    omega
  | succ i ih =>
    rw [pow_succ'] at eg lo hi hs ⊢
    by_cases small : 2*2^i≤128*D
    · exact budget_base lo small (wheel_real (by omega) S hs)
    let A := S.filter (fun x => x^2 ≤ 18*2^i)
    let B := S.filter (fun x => ¬x^2 ≤ 18*2^i)
    have hA : PrefixBand n (2^i) A := by
      intro x hx
      obtain ⟨t,r⟩ := Finset.mem_filter.mp hx
      exact ⟨(hs x t).1,r⟩
    have hd' : ∃ j : ℕ, 2*D=2^j := by
      obtain ⟨j,e⟩ := hd
      exact ⟨j+1,by rw [pow_succ',e]⟩
    have now := ih (2*D) (by rw [eg];ring) hd' (by omega) (by omega)
      (by nlinarith only [hi,Nat.zero_le (D^2)]) A hA
    have band := lim (2*2^i) D eg hd dp (by positivity) (by omega) hi
    have add : B.card^2 ≤ 16*D := by
      apply band
      · intro x hx
        exact hs x (Finset.mem_filter.mp hx).1
      · intro x hx
        have l := (Finset.mem_filter.mp hx).2
        omega
    have sizes : A.card+B.card=S.card :=
      Finset.card_filter_add_card_filter_not (s:=S) (fun x => x^2≤18*2^i)
    rw [←sizes]
    exact budget_step now add

lemma budget_four {G F D k : ℕ} (eg : G=8*F*D) (b : Budget F D k) :
    2*k^4 ≤ 625*G := by
  have h : (k:ℝ)^2 ≤ 50*Real.sqrt ((F:ℝ)*D) :=
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2).trans b
  have q := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at q
  have w : 2*(k:ℝ)^4 ≤ 625*(8*(F:ℝ)*D) := by nlinarith only [q]
  rw [eg]
  exact_mod_cast w

def Shape (F D : ℕ) := F=2*D^2 ∨ F=4*D^2 ∨ F=8*D^2

/-- Choose a dyadic factorization adapted to the cube-root cutoff. -/
lemma find_shape {G : ℕ} (big : 524288≤G) (hg : ∃ e : ℕ, G=2^e) :
    ∃ F D : ℕ, G=8*F*D ∧ (∃ e : ℕ, D=2^e) ∧ 32≤D ∧ Shape F D := by
  obtain ⟨e,rfl⟩ := hg
  have he : 19≤e := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp big
  let d := (e-4)/3
  let D : ℕ := 2^d
  have dp : 32≤D := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mpr
    (show 5 ≤ d by unfold d; omega)
  have eq : e=4+3*d ∨ e=5+3*d ∨ e=6+3*d := by unfold d; omega
  rcases eq with h|h|h
  · refine ⟨2*D^2,D,?_,⟨d,rfl⟩,dp,Or.inl rfl⟩
    rw [h,pow_add,Nat.mul_comm 3 d,pow_mul]
    change 2^4 * D^3 = _
    ring
  · refine ⟨4*D^2,D,?_,⟨d,rfl⟩,dp,Or.inr (Or.inl rfl)⟩
    rw [h,pow_add,Nat.mul_comm 3 d,pow_mul]
    change 2^5 * D^3 = _
    ring
  · refine ⟨8*D^2,D,?_,⟨d,rfl⟩,dp,Or.inr (Or.inr rfl)⟩
    rw [h,pow_add,Nat.mul_comm 3 d,pow_mul]
    change 2^6 * D^3 = _
    ring

def Thin (G n : ℕ) : Prop :=
  ∀ S : Finset ℕ, (∀ x∈S, GoodFactor n x ∧ 2*x^3≤27*G) → 2*S.card^4 ≤ 625*G

theorem thin {G n : ℕ} (big : 524288≤G) (hg : ∃ e : ℕ, G=2^e)
    (lim : IntervalLimits G n) : Thin G n := by
  obtain ⟨F,D,eg,hd,dp,sh⟩ := find_shape big hg
  have ⟨fl,fh⟩ : 2*D^2≤F ∧ F≤8*D^2 := by rcases sh with h|h|h <;> omega
  have lf : 32*D≤F := by nlinarith only [fl,dp]
  have hf : ∃ i : ℕ, F=2^i := by
    obtain ⟨j,h⟩ := hd
    rcases sh with e|e|e
    · exact ⟨1+j*2,by rw [e,h,pow_add,pow_mul,pow_one]⟩
    · exact ⟨2+j*2,by rw [e,h,pow_add,pow_mul];rfl⟩
    · exact ⟨3+j*2,by rw [e,h,pow_add,pow_mul];rfl⟩
  intro S hs
  have hS : PrefixBand n F S := by
    intro x hx
    obtain ⟨factor,sz⟩ := hs x hx
    refine ⟨factor,?_⟩
    by_contra! bad
    have mx : 6*D < x := by
      by_contra! r
      nlinarith only [bad,fl,Nat.pow_le_pow_left r 2]
    nlinarith only [eg,sz,Nat.mul_lt_mul_of_lt_of_lt bad mx]
  obtain ⟨i,rfl⟩ := hf
  exact budget_four eg (budget_all lim i D eg hd dp lf fh S hS)

end A373443Count

open A373443Count

theorem OMA.solution : OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1.H2
  intro G k p hg big lk uk lp up rk rp n fail
  have en : n = k*(2*k-1)+32*G*p := rfl
  have ur := uniform_roots (by omega) en lk uk lp up rk rp fail
  have be : 15*((4*(k+16*G)-1)/15)+1=4*(k+16*G) := by omega
  have lim : IntervalLimits G n := by
    intro F D eg hd dp pf fe b
    exact cover_band ur eg hd dp pf fe be (by omega) (by omega) b
  exact thin (by omega) hg lim
