import OMAReductions.R_oeis_a373443_R2_H2_R1_H2_R1

-- Reduction oeis-a373443.R2.H2.R1.H2.R1.H1.R1 of step oeis-a373443.R2.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

/-!
# A373443. A squarefree discriminant and a simultaneous prime sieve

Source: https://oeis.org/A373443
Somu and Tran's conjecture, formalized by @darealpandaboi. This continues
the reductions in #362135, #364121 and #366634. Credit to ddanila for the
discriminant tests, Ali Romman for the divisor argument and ordinarybob
for the small-scale work in note 3139996. The shift tables adapt the
method in #382600 to the branch where the discriminant is nonsquare mod 5.
Source: https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons

Write P(y) = y(2y−1), n = P(k)+32Gp and A = k+16G. The excess P(A)−n
is 48GL. For a failed representation we deduce four prime constraints
from P(k+10G), P(k−2G), P(k−14G) and, when defined, P(k−26G).
At odd shifts P(A−3Gi) the quotient by 3G must also be prime, with the
only possible composite cases i = 7, 11, 13. In those cases i divides L
and the quotient divided by i must be prime.

A separate argument with both signs of a square root restricts the
discriminant Δ = 8n+1. If W² divides Δ and W > 1, we prove W is prime,
52G < W², and the complementary factor R is squarefree with R ≤ 709G.
Hence the case with a repeated prime factor reduces to a one-variable question about
splitting moduli for R. The eight bands come from the integer part of
the square root of n/2 divided by G, capped at 47.

The three hypotheses below address a bounded congruence calculation,
the one-variable estimate and the large squarefree case respectively.
All three remain obligations.
-/

namespace OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a373443
open OMA.R_oeis_a373443_R2 (binary_cover)
open OMA.R_oeis_a373443_R2_H2_R1.Shift (join_disjoint prime_cover)
open OMA.R_oeis_a373443_R2_H2_R1_H2_R1.HexSieve (hex_poly hex_mono hex_congr lift_cover)

/-- Bounded discriminant grid. Only congruences are needed here. -/
def H1 : Prop :=
  ∀ G x j n : ℕ, (G=1024 ∨ G=2048) → x%3 ≠ 0 → 6*(x+j)+9 < 16*G →
    (192*G-9-12*j)^2 = 8*n+1+384*G*(4*x+3) →
    ((8*n+1)%5=2 ∨ (8*n+1)%5=3) →
    (∀ M : ℕ, 1 < M → M ≤ 23 → M.Coprime 30 →
      ∀ y : ℕ, 0 < y → y < M → (8*n+1)%M ≠ y^2%M) →
    (∀ D M : ℕ, (∃ e : ℕ, D=2^e) → 2 ≤ D → Odd M → Nat.Coprime 3 M →
      M ≤ 8*D-3 → 2*(3*D*M)^2 ≤ n → n ≤ (3*D*M)*((8*D-3)*M) →
      ∀ y : ℕ, y < M → (8*n+1)%M ≠ y^2%M) → False

/-- Find a splitting modulus for a squarefree integer, in each of eight bands.
The size allowance here grows with the square root of R. -/
def H2 : Prop :=
  ∀ R : ℕ, Squarefree R → R%8=1 → 3 ∣ R → ¬9 ∣ R → (R%5=2 ∨ R%5=3) →
    (∀ M : ℕ, 1 < M → M.Coprime 30 → M ≤ 23 →
      ∀ z : ZMod M, (R : ZMod M)=z*z → z=0) →
    ((∀ M ∈ ([13,53] : List ℕ), ¬ IsSquare (R : ZMod M)) ∨
     (∀ M ∈ ([7,29,59,113] : List ℕ), ¬ IsSquare (R : ZMod M))) →
    ∀ J : ℕ, 40 ≤ J → J ≤ 47 →
      ∃ M b : ℕ, Odd M ∧ Nat.Coprime 3 M ∧ 7*(J+1)*2^b ≤ 24*M ∧
        3*M ≤ J*2^b ∧ (M^2 ≤ 327680 ∨ 9*M^2 ≤ R) ∧ IsSquare (R : ZMod M)

/-- The large squarefree discriminants with simultaneous prime constraints. -/
def H3 : Prop :=
  ∀ (G k p q r s t w L n : ℕ), (∃ e : ℕ, G = 2^e) → 4096 ≤ G →
    24*G < k → k < 32*G → p.Prime → 64*G < p → 2*p < 4*k+32*G-1 →
    q.Prime → q+32*G+1=2*p+4*k →
    r.Prime → r+4*k+16*G=4*p+1 →
    w.Prime → w+12*k+72*G=8*p+3 →
    s+16*G+1=4*p+4*k → t+144*G+3=4*p+12*k →
    ((∃ v : ℕ, v+28*k+196*G=16*p+7 ∧ 4*G < v ∧ v.Prime) ∨
      (16*p+7 ≤ 28*k+196*G ∧ 28*G ≤ k ∧ ∃ y : ℕ, y+392*G+7=8*p+28*k ∧ y.Prime)) →
    (60*k+450*G < 32*p+15 →
      ∃ z : ℕ, z+60*k+450*G=32*p+15 ∧ 2*G < z ∧ z.Prime) →
    (∃ b : ℕ, b.Prime ∧ s=3*b ∧ 64*G-3 < b) →
    (26*G ≤ k → ∃ y : ℕ, y+72*G+3=8*p+12*k ∧ y.Prime) →
    (∃ u : ℕ, 3*u+4*k+8*G=8*p+1 ∧ u.Prime) →
    (∃ v : ℕ, 3*v+200*G+5=8*p+20*k ∧ v.Prime) →
    t.Prime → 3*L+1+2*p=4*k+32*G → n=k*(2*k-1)+32*G*p →
    Squarefree (8*n+1) → (n%3=1 ∧ n%9≠1) → ((8*n+1)%5=2 ∨ (8*n+1)%5=3) →
    ((∃ a : ℕ, a.Prime ∧ 16*G-3 < a ∧ 3*a+20*k+100*G=16*p+5) ∧
     (∃ b : ℕ, b.Prime ∧ 16*G-3 < b ∧ 3*b+4*G+1=16*p+4*k) ∧
     (∃ c : ℕ, c.Prime ∧ 16*G-3 < c ∧ 3*c+196*G+7=16*p+28*k) ∧
     (26*G≤k → ∃ d : ℕ, d.Prime ∧ 16*G-3 < d ∧ 3*d+676*G+13=16*p+52*k)) →
    (∀ i : ℕ, i%2=1 → 3*G*i ≤ k+16*G →
    ∃ v : ℕ, v+16*L+6*G*i^2+i=4*(k+16*G)*i ∧ 8*G-3 < v ∧
     (v.Prime ∨ ((i=7 ∨ i=11 ∨ i=13) ∧ i ∣ L ∧
        ∃ b : ℕ, v=i*b ∧ b.Prime ∧ (8*G-3)*i < b))) →
    (∀ M : ℕ, 1 < M → M.Coprime 30 → M ≤ 127 →
    ∀ z : ZMod M, 8*(n : ZMod M)+1=z*z →
    (M ≤ 23 → z=0 ∧ 4*((k+16*G : ℕ) : ZMod M)=1 ∧ M ∣ L) ∧
    (k ≤ 29*G → M ∉ [13,53]) ∧ (29*G ≤ k → M ∉ [7,29,59,113])) →
    (∀ D M : ℕ, (∃ e : ℕ, D=2^e) → 2 ≤ D → Odd M → Nat.Coprime 3 M →
      M ≤ 8*D-3 → 2*(3*D*M)^2 ≤ n → n ≤ (3*D*M)*((8*D-3)*M) →
      ¬ IsSquare (8*(n : ZMod M)+1)) →
    ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)

lemma prime_6 {n G j v : ℕ} (hg : ∃ e : ℕ, G=2^e) (lg : 1024≤G)
    (nb : n ≤ 4608*G^2) (mod3 : n%3=1 ∧ n%9≠1)
    (mod5 : (8*n+1)%5=2 ∨ (8*n+1)%5=3)
    (eq : n=6*G*v+j*(2*j-1)) (odd : v%2=1)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    v.Prime ∧ 16*G-3 < v := by
  have hd : ∃ d : ℕ, 2*G=2^d := by
    obtain ⟨e,he⟩ := hg
    exact ⟨e+1,by rw [he,pow_succ,mul_comm]⟩
  have cov : ∀ i : ℕ, i<16*G-3 → ∃ u ⊆ (6*G).divisors, ∑ x ∈ u, x=i := by
    rw [show 6*G=2*G*3 by ring]
    intro i hi
    exact prime_cover hd Nat.prime_three (by decide) (by omega) i (by omega)
  have bad : ¬ IsPractical (6*G*v) := fun h => fail ⟨_,j,h,eq⟩
  have big : 16*G-3 < v := by
    by_contra! le
    exact bad ⟨Nat.mul_pos (by omega) (by omega),
      fun m hm => lift_cover (by omega) (by omega) le cov m
        (hm.trans_le (Nat.mul_le_mul_right _ (by omega)))⟩
  refine ⟨?_,big⟩
  have hi : v≤768*G := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<6*G)
    rw [show 6*G*(768*G)=4608*G^2 by ring]
    exact (show 6*G*v ≤ n by omega).trans nb
  obtain ⟨y,ex⟩ : ∃ y : ℕ, 8*n+1=y^2+48*G*v := by
    cases j with
    | zero => exact ⟨1,by rw [eq]; ring⟩
    | succ i =>
      refine ⟨4*i+3,?_⟩
      rw [eq,show 2*(i+1)-1=2*i+1 by omega]
      ring
  have d3 : ¬ 3 ∣ v := by
    rintro ⟨z,hz⟩
    rw [hz,show 48*G*(3*z)=9*(16*G*z) by ring] at ex
    have table : ∀ u : Fin 9, u.val^2%9 ∈ ([0,1,4,7] : List ℕ) := by decide
    have t : y^2%9 ∈ ([0,1,4,7] : List ℕ) := by
      rw [Nat.pow_mod]
      exact table ⟨y%9,Nat.mod_lt _ (by decide)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    omega
  have d5 : ¬ 5 ∣ v := by
    rintro ⟨z,hz⟩
    rw [hz,show 48*G*(5*z)=5*(48*G*z) by ring] at ex
    have table : ∀ u : Fin 5, u.val^2%5 ∈ ([0,1,4] : List ℕ) := by decide
    have t : y^2%5 ∈ ([0,1,4] : List ℕ) := by
      rw [Nat.pow_mod]
      exact table ⟨y%5,Nat.mod_lt _ (by decide)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    omega
  by_contra np
  let p := v.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have sq : p^2 ≤ v := Nat.minFac_sq_le_self (by omega) np
  have small : p ≤ 16*G-3 := by nlinarith [Nat.sub_add_cancel (show 3≤16*G by omega)]
  have dv : p ∣ v := Nat.minFac_dvd _
  have lower : 7 ≤ p := by
    by_contra! u
    clear * - pp dv d3 d5 u odd
    have two : ¬2 ∣ v := by omega
    have h : p=2 ∨ p=3 ∨ p=5 := by
      have cases : ∀ i : Fin 7, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 := by decide
      exact cases ⟨p,u⟩ pp
    rcases h with h|h|h <;> rw [h] at dv
    · exact two dv
    · exact d3 dv
    · exact d5 dv
  obtain ⟨b,hb⟩ := dv
  have pb : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ (show 0 < v by omega) : 0 < p*b)
  have bound : b ≤ (16*G-3)*p := by
    apply Nat.le_of_mul_le_mul_left _ pp.pos
    rw [← hb, show p*((16*G-3)*p)=(16*G-3)*p^2 by ring]
    exact hi.trans (by nlinarith [Nat.mul_le_mul_left (16*G-3) (show 49 ≤ p^2 by nlinarith),
      Nat.sub_add_cancel (show 3≤16*G by omega)])
  rw [hb,←mul_assoc] at bad
  have cov' := lift_cover (show 0<6*G by omega) pp.pos small cov
  exact bad ⟨by positivity,fun m hm =>
    lift_cover (by positivity) pb bound cov' m
      (hm.trans_le (Nat.mul_le_mul_right b (Nat.mul_le_mul_right p (by omega))))⟩
lemma four {n G k p s b : ℕ} (hg : ∃ e : ℕ, G=2^e) (lg : 1024≤G)
    (lk : 24*G < k) (uk : k < 32*G) (lp : 64*G<p) (up : 2*p<4*k+32*G-1)
    (es : s+16*G+1=4*p+4*k) (eb : s=3*b)
    (en : n=k*(2*k-1)+32*G*p)
    (mod3 : n%3=1 ∧ n%9≠1)
    (mod5 : (8*n+1)%5=2 ∨ (8*n+1)%5=3)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    ((∃ a : ℕ, a.Prime ∧ 16*G-3 < a ∧ 3*a+20*k+100*G=16*p+5) ∧
  (∃ b : ℕ, b.Prime ∧ 16*G-3 < b ∧ 3*b+4*G+1=16*p+4*k) ∧
  (∃ c : ℕ, c.Prime ∧ 16*G-3 < c ∧ 3*c+196*G+7=16*p+28*k) ∧
  (26*G≤k → ∃ d : ℕ, d.Prime ∧ 16*G-3 < d ∧ 3*d+676*G+13=16*p+52*k)) := by
  have nb : n≤4608*G^2 := by
    have hp : p ≤ 80*G := by omega
    have x := Nat.mul_le_mul uk.le (by omega : 2*k-1 ≤ 64*G)
    nlinarith only [en,x,Nat.mul_le_mul_left (32*G) hp]
  have force {j v : ℕ} (ev : v%2=1) (f : n=6*G*v+j*(2*j-1)) :=
    prime_6 hg lg nb mod3 mod5 f ev fail
  refine ⟨?_,?_,?_,?_⟩
  · let a := (16*p+5-20*k-100*G)/3
    have h : 3*a+20*k+100*G=16*p+5 := by unfold a; omega
    have e : n=6*G*a+(k+10*G)*(2*(k+10*G)-1) := by
      nlinarith only [en,hex_poly k,hex_poly (k+10*G),congrArg (fun x : ℕ => 2*G*x) h]
    obtain ⟨pa,la⟩ := force (by omega) e
    exact ⟨a,pa,la,h⟩
  · let d := (16*p+4*k-4*G-1)/3
    have h : 3*d+4*G+1=16*p+4*k := by unfold d; omega
    let j := k-2*G
    have eq : k=j+2*G := by unfold j; omega
    have e : n=6*G*d+j*(2*j-1) := by
      rw [eq] at en h
      nlinarith only [en,hex_poly (j+2*G),hex_poly j,congrArg (fun x : ℕ => 2*G*x) h]
    obtain ⟨pd,ld⟩ := force (by omega) e
    exact ⟨d,pd,ld,h⟩
  · let d := (16*p+28*k-196*G-7)/3
    have h : 3*d+196*G+7=16*p+28*k := by unfold d; omega
    let j := k-14*G
    have eq : k=j+14*G := by unfold j; omega
    have e : n=6*G*d+j*(2*j-1) := by
      rw [eq] at en h
      nlinarith only [en,hex_poly (j+14*G),hex_poly j,congrArg (fun x : ℕ => 2*G*x) h]
    obtain ⟨pd,ld⟩ := force (by omega) e
    exact ⟨d,pd,ld,h⟩
  · intro lo
    let d := (16*p+52*k-676*G-13)/3
    have h : 3*d+676*G+13=16*p+52*k := by unfold d; omega
    let j := k-26*G
    have eq : k=j+26*G := by unfold j; omega
    have e : n=6*G*d+j*(2*j-1) := by
      rw [eq] at en h
      nlinarith only [en,hex_poly (j+26*G),hex_poly j,congrArg (fun x : ℕ => 2*G*x) h]
    obtain ⟨pd,ld⟩ := force (by omega) e
    exact ⟨d,pd,ld,h⟩

lemma factor_bound {B C v : ℕ} (pos : 0<B) (cl : B≤C)
    (cov : ∀ m : ℕ, m<C → ∃ s ⊆ B.divisors, ∑ x ∈ s, x=m)
    (pv : 0<v) (bad : ¬IsPractical (B*v)) :
    C<v ∧ (¬v.Prime → v.minFac ≤ C → C*v.minFac^2 < v) := by
  have big : C<v := by
    by_contra! le
    exact bad ⟨by positivity,fun m hm =>
      lift_cover pos pv le cov m (hm.trans_le (Nat.mul_le_mul_right v cl))⟩
  refine ⟨big,fun _ le => ?_⟩
  by_contra! small
  obtain ⟨b,hb⟩ := Nat.minFac_dvd v
  have pp := (Nat.minFac_prime (show v≠1 by omega)).pos
  have pb : 0<b := Nat.pos_of_mul_pos_left ((congrArg (fun n => 0<n) hb).mp pv)
  have ub : b≤C*v.minFac := by
    apply Nat.le_of_mul_le_mul_left _ pp
    rw [←hb,show v.minFac*(C*v.minFac)=C*v.minFac^2 by ring]
    exact small
  have cov' := lift_cover pos pp le cov
  rw [hb,←mul_assoc] at bad
  exact bad ⟨by positivity,fun m hm =>
    lift_cover (by positivity) pb ub cov' m
      (hm.trans_le (Nat.mul_le_mul_right b (Nat.mul_le_mul_right v.minFac cl)))⟩

lemma prime_3 {n G j v : ℕ} (hg : ∃ e : ℕ, G=2^e) (lg : 1024≤G)
    (nb : n ≤ 4608*G^2) (mod3 : n%3=1 ∧ n%9≠1)
    (mod5 : (8*n+1)%5=2 ∨ (8*n+1)%5=3)
    (eq : n=3*G*v+j*(2*j-1)) (odd : v%2=1)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    8*G-3 < v ∧ (v.Prime ∨ ∃ d b : ℕ, (d=7 ∨ d=11 ∨ d=13) ∧
      v=d*b ∧ b.Prime ∧ (8*G-3)*d < b) := by
  have cov : ∀ i : ℕ, i<8*G-3 → ∃ u ⊆ (3*G).divisors, ∑ x ∈ u, x=i := by
    rw [mul_comm 3 G]
    intro i hi
    exact prime_cover hg Nat.prime_three (by decide) (by omega) i (by omega)
  have bad : ¬ IsPractical (3*G*v) := fun h => fail ⟨_,j,h,eq⟩
  obtain ⟨big,bound⟩ := factor_bound (by omega) (by omega) cov (by omega) bad
  refine ⟨big,?_⟩
  have hi : v≤1536*G := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<3*G)
    rw [show 3*G*(1536*G)=4608*G^2 by ring]
    exact (show 3*G*v ≤ n by omega).trans nb
  obtain ⟨y,ex⟩ : ∃ y : ℕ, 8*n+1=y^2+24*G*v := by
    cases j with
    | zero => exact ⟨1,by rw [eq]; ring⟩
    | succ i =>
      refine ⟨4*i+3,?_⟩
      rw [eq,show 2*(i+1)-1=2*i+1 by omega]
      ring
  have d3 : ¬ 3 ∣ v := by
    rintro ⟨z,hz⟩
    rw [hz,show 24*G*(3*z)=9*(8*G*z) by ring] at ex
    have table : ∀ u : Fin 9, u.val^2%9 ∈ ([0,1,4,7] : List ℕ) := by decide
    have t : y^2%9 ∈ ([0,1,4,7] : List ℕ) := by
      rw [Nat.pow_mod]
      exact table ⟨y%9,Nat.mod_lt _ (by decide)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    omega
  have d5 : ¬ 5 ∣ v := by
    rintro ⟨z,hz⟩
    rw [hz,show 24*G*(5*z)=5*(24*G*z) by ring] at ex
    have table : ∀ u : Fin 5, u.val^2%5 ∈ ([0,1,4] : List ℕ) := by decide
    have t : y^2%5 ∈ ([0,1,4] : List ℕ) := by
      rw [Nat.pow_mod]
      exact table ⟨y%5,Nat.mod_lt _ (by decide)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    omega
  by_cases np : v.Prime
  · exact Or.inl np
  right
  let p := v.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have sq : p^2 ≤ v := Nat.minFac_sq_le_self (by omega) np
  have small : p ≤ 8*G-3 := by
    by_contra! hh
    have : 7*G≤p := by omega
    nlinarith only [lg,hi,sq,this,Nat.mul_le_mul this this]
  have dv : p ∣ v := Nat.minFac_dvd _
  have lower : 7 ≤ p := by
    by_contra! u
    clear * - pp dv d3 d5 u odd
    have two : ¬2 ∣ v := by omega
    have h : p=2 ∨ p=3 ∨ p=5 := by
      have cases : ∀ i : Fin 7, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 := by decide
      exact cases ⟨p,u⟩ pp
    rcases h with h|h|h <;> rw [h] at dv
    · exact two dv
    · exact d3 dv
    · exact d5 dv
  obtain ⟨b,hb⟩ := dv
  have pb : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ (show 0 < v by omega) : 0 < p*b)
  have pu : p<14 := by
    by_contra! lo
    have s := Nat.mul_le_mul_left (8*G-3) (show 196 ≤ p^2 by nlinarith)
    have q : (8*G-3)*p^2 < v := bound np small
    omega
  have tab : ∀ i : Fin 14, 7 ≤ i.val → i.val.Prime → i.val=7 ∨ i.val=11 ∨ i.val=13 := by decide
  have bnd : b ≤ 220*G := by
    have := Nat.mul_le_mul_right b lower
    omega
  have cov' := lift_cover (show 0<3*G by omega) pp.pos small cov
  rw [hb,←mul_assoc] at bad
  obtain ⟨lb,f⟩ := factor_bound (by positivity) (Nat.mul_le_mul_right p (by omega)) cov' pb bad
  refine ⟨p,b,tab ⟨p,pu⟩ lower pp,hb,?_,lb⟩
  by_contra nbp
  have db : b.minFac ∣ v := (Nat.minFac_dvd b).trans (hb ▸ Nat.dvd_mul_left b p : b ∣ v)
  have lb7 : 7≤b.minFac := lower.trans (Nat.minFac_le_of_dvd (Nat.minFac_prime (by
    have := Nat.mul_le_mul_left (8*G-3) lower
    omega : b≠1)).two_le db)
  have sqb := Nat.minFac_sq_le_self pb nbp
  have le : b.minFac ≤ (8*G-3)*p := by
    have := Nat.mul_le_mul_left (8*G-3) lower
    by_contra! hh
    have a : 7*G ≤ b.minFac := by omega
    nlinarith only [sqb,lg,bnd,a,Nat.mul_le_mul a a]
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left (8*G-3) lower)
    (show 49 ≤ b.minFac^2 by nlinarith)
  have := f nbp le
  omega
lemma ram {G n A j v i d : ℕ} [Fact d.Prime] (hg : ∃ e : ℕ, G=2^e)
    (hd : 3<d) (ei : j+3*G*i=A)
    (eq : n=3*G*v+j*(2*j-1)) (div : d ∣ v)
    (h : IsSquare (8*(n : ZMod d)+1) → 8*(n : ZMod d)+1=0 ∧ 4*(A : ZMod d)=1) :
    d ∣ i := by
  have h0 : n+j=3*G*v+2*j^2 := by
    rw [eq,add_assoc,hex_poly]
  have e : (n : ZMod d)+j=3*G*v+2*j^2 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
      congrArg (fun x : ℕ => (x : ZMod d)) h0
  have hv : (v : ZMod d)=0 := (ZMod.natCast_eq_zero_iff v d).mpr div
  rw [hv,mul_zero,zero_add] at e
  have hx : 8*(n : ZMod d)+1=(4*j-1)*(4*j-1) := by linear_combination 8*e
  obtain ⟨hz,ha⟩ := h ⟨_,hx⟩
  have hj : 4*(j : ZMod d)-1=0 := mul_self_eq_zero.mp (hx.symm.trans hz)
  have ea : (j : ZMod d)+3*G*i=A := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
      congrArg (fun x : ℕ => (x : ZMod d)) ei
  have he : (12 : ZMod d)*G*i=0 := by
    linear_combination 4*ea - hj + ha
  have h12 : (12 : ZMod d) ≠ 0 := by
    have nd : ¬d ∣ 12 := by
      have hp : Nat.Prime d := Fact.out
      rw [show (12:ℕ)=2^2*3 by decide]
      intro dvd
      rcases hp.dvd_mul.mp dvd with dv | dv
      · exact (by omega : ¬ d≤2) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow dv))
      · exact hd.not_ge (Nat.le_of_dvd (by decide) dv)
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 12 d).mp nd
  have hG : (G : ZMod d) ≠ 0 := by
    obtain ⟨e,rfl⟩ := hg
    intro dv
    have hp : Nat.Prime d := Fact.out
    have := hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ d).mp dv)
    exact (by omega : ¬d≤2) (Nat.le_of_dvd (by decide) this)
  exact (ZMod.natCast_eq_zero_iff i d).mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero h12 hG))
lemma eleven {G k p q L a u i v : ℕ} (lg : 1024 ≤ G)
    (lk : 24*G < k) (uk : k < 32*G) (hp : p.Prime) (lp : 64*G<p)
    (hq : q.Prime) (eq : q+32*G+1=2*p+4*k)
    (eL : 3*L+1+2*p=4*k+32*G)
    (ha : a.Prime) (ea : 3*a+20*k+100*G=16*p+5)
    (hu : u.Prime) (eu : 3*u+4*k+8*G=8*p+1)
    (oi : i%2=1) (ui : i≤15)
    (e : v+16*L+6*G*i^2+i=4*(k+16*G)*i)
    (big : (8*G-3)*121<v) (div : 11 ∣ v) : i=11 := by
  have nd {m f : ℕ} (pr : m.Prime) (lo : 11 < m) (nf : ¬11 ∣ f) (dv : 11 ∣ f*m) : False := by
    have ph : Nat.Prime 11 := by decide
    have := (Nat.dvd_prime pr).mp ((ph.dvd_mul.mp dv).resolve_left nf)
    omega
  by_contra h
  have ca : i=1 ∨ i=3 ∨ i=5 ∨ i=7 ∨ i=9 ∨ i=13 ∨ i=15 := by omega
  rcases ca with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at e
  · omega
  · omega
  · omega
  · apply nd (f:=16) hq (by omega) (by decide)
    clear * - div e eL eq
    omega
  · apply nd (f:=32) hp (by omega) (by decide)
    clear * - div e eL
    omega
  · apply nd (f:=6) ha (by omega) (by decide)
    clear * - div e eL ea
    omega
  · apply nd (f:=12) hu (by omega) (by decide)
    clear * - div e eL eu
    omega
lemma shape {G n k p L i j : ℕ} (lg : 1024 ≤ G) (lk : 24*G < k) (uk : k < 32*G)
    (lp : 64*G < p) (eL : 3*L+1+2*p=4*k+32*G) (en : n=k*(2*k-1)+32*G*p)
    (ei : j+3*G*i=k+16*G) (oi : i%2=1) :
    ∃ v : ℕ, v+16*L+6*G*i^2+i=4*(k+16*G)*i ∧ v%2=1 ∧ n=3*G*v+j*(2*j-1) := by
  have ge : 1 ≤ i := by omega
  have lo : 6*G*i+6*G+1 ≤ 4*(k+16*G) := by
    rw [show 6*G*i=2*(3*G*i) by ring]
    omega
  have base : 16*L+6*G+1 < 4*(k+16*G) := by omega
  have le : 16*L+6*G*i^2+i ≤ 4*(k+16*G)*i := by
    nlinarith only [base,Nat.mul_le_mul_left (i-1) lo,
      congrArg (fun z : ℕ => z*(6*G*i+6*G+1)) (Nat.sub_add_cancel ge),
      congrArg (fun z : ℕ => z*(4*(k+16*G))) (Nat.sub_add_cancel ge)]
  let v := 4*(k+16*G)*i-(16*L+6*G*i^2+i)
  have e : v+16*L+6*G*i^2+i=4*(k+16*G)*i := by unfold v; omega
  refine ⟨v,e,?_,?_⟩
  · rw [show 6*G*i^2=2*(3*G*i^2) by ring,show 4*(k+16*G)*i=4*((k+16*G)*i) by ring] at e
    omega
  · have h : (k+16*G)*(2*(k+16*G)-1)=n+48*G*L := by
      nlinarith only [en,hex_poly k,hex_poly (k+16*G),congrArg (fun z : ℕ => 16*G*z) eL]
    rw [←ei] at h e
    nlinarith only [h,hex_poly (j+3*G*i),hex_poly j,congrArg (fun z : ℕ => 3*G*z) e]
lemma coeff7 : (168 : ZMod 7)=0 := by decide
lemma coeff13 : (156 : ZMod 13)=0 := by decide
lemma rows {G n k p q L a u : ℕ} (hg : ∃ e : ℕ, G=2^e) (lg : 1024 ≤ G)
    (lk : 24*G < k) (uk : k < 32*G) (hp : p.Prime) (lp : 64*G<p) (_up : 2*p<4*k+32*G-1)
    (hq : q.Prime) (eq : q+32*G+1=2*p+4*k)
    (eL : 3*L+1+2*p=4*k+32*G)
    (ha : a.Prime) (ea : 3*a+20*k+100*G=16*p+5)
    (hu : u.Prime) (eu : 3*u+4*k+8*G=8*p+1)
    (en : n=k*(2*k-1)+32*G*p)
    (mod3 : n%3=1 ∧ n%9≠1)
    (mod5 : (8*n+1)%5=2 ∨ (8*n+1)%5=3)
    (h7 : IsSquare (8*(n : ZMod 7)+1) →
       8*(n : ZMod 7)+1=0 ∧ k < 26*G ∧ 4*(k : ZMod 7)=104*G+1)
    (h13 : IsSquare (8*(n : ZMod 13)+1) →
       8*(n : ZMod 13)+1=0 ∧ 31*G < k ∧ 4*(k : ZMod 13)=92*G+1)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    (∀ i : ℕ, i%2=1 → 3*G*i ≤ k+16*G →
    ∃ v : ℕ, v+16*L+6*G*i^2+i=4*(k+16*G)*i ∧ 8*G-3 < v ∧
     (v.Prime ∨ ((i=7 ∨ i=11 ∨ i=13) ∧ i ∣ L ∧
        ∃ b : ℕ, v=i*b ∧ b.Prime ∧ (8*G-3)*i < b))) := by
  have nb : n≤4608*G^2 := by
    have hp : p ≤ 80*G := by omega
    have x := Nat.mul_le_mul uk.le (by omega : 2*k-1 ≤ 64*G)
    nlinarith only [en,x,Nat.mul_le_mul_left (32*G) hp]
  intro i oi hi
  have ui : i ≤ 15 := by
    by_contra! h
    have := Nat.mul_le_mul_left (3*G) h
    omega
  let j := k+16*G-3*G*i
  have ei : j+3*G*i=k+16*G := Nat.sub_add_cancel hi
  obtain ⟨v,e,odd,f⟩ := shape lg lk uk lp eL en ei oi
  obtain ⟨big,pr⟩ := prime_3 hg lg nb mod3 mod5 f odd fail
  refine ⟨v,e,big,?_⟩
  rcases pr with pv|⟨d,b,choices,ev,pb,lb⟩
  · exact Or.inl pv
  have dv : d ∣ v := ⟨b,ev⟩
  have di : d=i := by
    rcases choices with rfl|rfl|rfl
    · have : Fact (Nat.Prime 7) := ⟨by decide⟩
      have hv : 7 ∣ i := by
        refine ram hg (by decide) ei f dv ?_
        intro sq
        obtain ⟨hz,_,he⟩ := h7 sq
        refine ⟨hz,?_⟩
        push_cast
        have az := coeff7
        linear_combination he + (G : ZMod 7) * az
      omega
    · exact (eleven lg lk uk hp lp hq eq eL ha ea hu eu oi ui e (by omega) dv).symm
    · have : Fact (Nat.Prime 13) := ⟨by decide⟩
      have hv : 13 ∣ i := by
        refine ram hg (by decide) ei f dv ?_
        intro sq
        obtain ⟨hz,_,he⟩ := h13 sq
        refine ⟨hz,?_⟩
        push_cast
        have az := coeff13
        linear_combination he + (G : ZMod 13) * az
      omega
  subst d
  have dl : i ∣ L := by
    clear * - choices e dv
    rcases choices with rfl|rfl|rfl <;> norm_num at e <;> omega
  exact Or.inr ⟨choices,dl,b,ev,pb,lb⟩

lemma hex_at_sign {n M : ℕ} (mo : Odd M) (y : ZMod M)
    (hy : 8*(n : ZMod M)+1=y*y) :
    ∃ x : ℕ, 4*(x : ZMod M)-1=y ∧ x*(2*x-1) ≡ n [MOD M] := by
  let _ : NeZero M := ⟨mo.pos.ne'⟩
  have co := Nat.coprime_two_left.mpr mo
  have h2 : IsUnit (2 : ZMod M) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using (ZMod.unitOfCoprime 2 co).isUnit
  have h4 : IsUnit (4 : ZMod M) := by
    rw [show (4 : ZMod M)=2^2 by norm_num]
    exact h2.pow 2
  have h8 : IsUnit (8 : ZMod M) := by
    rw [show (8 : ZMod M)=2^3 by norm_num]
    exact h2.pow 3
  obtain ⟨u,hu⟩ := h4
  let x := ((↑u⁻¹ : ZMod M)*(y+1)).val
  have hx : 4*(x : ZMod M)-1=y := by
    unfold x
    rw [ZMod.natCast_zmod_val,←hu,←mul_assoc,Units.mul_inv,one_mul,add_sub_cancel_right]
  have ex := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly x)
  push_cast at ex
  refine ⟨x,hx,(ZMod.natCast_eq_natCast_iff _ _ M).mp (h8.mul_right_inj.mp ?_)⟩
  push_cast
  rw [←hx] at hy
  linear_combination 8*ex - hy

theorem inside_step {a y x n D X Y H B b M A C r : ℕ}
    (ey : y+D*x ≡ a [MOD M]) (lo : X*D ≤ a) (hi : a ≤ Y*D)
    (small : ∀ j : ℕ, j+H*D ≤ a → j*(2*j-1) < n) (large : n ≤ a*(2*a-1))
    (eB : B=b*D) (pos : 0 < B) (hm : 0 < M) (cop : Nat.Coprime B M)
    (ha : a*(2*a-1) ≡ n [MOD B]) (hy : y*(2*y-1) ≡ n [MOD M])
    (base : B ≤ A) (um : M ≤ A) (ca : C*D ≤ A)
    (cov : ∀ m : ℕ, m < A → ∃ s ⊆ B.divisors, ∑ d ∈ s, d = m)
    (low : H ≤ b*r) (inv : b*r ≡ x [MOD M]) (len : b*r ≤ X)
    (bound : 2*r*(2*Y-b*r) ≤ C*M^2) :
    ∃ v j : ℕ, IsPractical v ∧ n=v+j*(2*j-1) := by
  have dd : B*r=D*(b*r) := by rw [eB]; ring
  have dd' : H*D ≤ B*r := by rw [dd,mul_comm D]; exact Nat.mul_le_mul_right D low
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
  have xy : X ≤ Y := Nat.le_of_mul_le_mul_right (lo.trans hi) (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at eB; omega)
  have k : 2*(2*Y-b*r)*D + 2*(B*r) = 4*Y*D := by
    have eq : 2*Y-b*r+b*r=2*Y := by omega
    rw [dd]
    nlinarith only [congrArg (fun x : ℕ => 2*x*D) eq]
  have top : 2*(a+j) ≤ 2*(2*Y-b*r)*D := by
    rw [show 4*Y*D=4*(Y*D) by ring] at k
    have hxy : X*D ≤ Y*D := lo.trans hi
    omega
  have bottom : 2*(2*Y-b*r)*D*(B*r) ≤ B*M*(A*M) := by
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
  exact fun i h => lift_cover pm pt bound (lift_cover pos hm um cov) i (h.trans_le lim)

lemma inside_cover {m D : ℕ} (key : m=1 ∨ m=3)
    (hd : ∃ e : ℕ, D=2^e) (hD : 16 ≤ D) :
    m*D ≤ (if m=1 then 2*D else 8*D-3) ∧
    ∀ j : ℕ, j < (if m=1 then 2*D else 8*D-3) →
      ∃ s ⊆ (m*D).divisors, ∑ d ∈ s, d = j := by
  rcases key with rfl|rfl
  · simp only [one_mul,if_true]
    obtain ⟨e,rfl⟩ := hd
    exact ⟨by omega, binary_cover e⟩
  · change 3*D ≤ 8*D-3 ∧ ∀ j : ℕ, j < 8*D-3 → _
    refine ⟨by omega,?_⟩
    intro j hj
    rw [mul_comm 3 D]
    exact prime_cover hd Nat.prime_three (by decide) (by omega) j (by omega)

theorem shift_in {X Y H a x y n D M m h r : ℕ}
    (hd : ∃ e : ℕ, D=2^e) (d : 16 ≤ D)
    (ey : y+D*x ≡ a [MOD M]) (lo : X*D ≤ a) (hi : a ≤ Y*D)
    (small : ∀ j : ℕ, j+H*D ≤ a → j*(2*j-1) < n) (large : n ≤ a*(2*a-1))
    (hm : 0 < M) (odd : Odd M) (um : M ≤ 8*D)
    (ha : a*(2*a-1) ≡ n [MOD 3072*D]) (hy : y*(2*y-1) ≡ n [MOD M])
    (route : let b := m*2^h; (m=1 ∨ m=3) ∧ b ∣ 3072 ∧ Nat.Coprime b M ∧ 8 ≤ b ∧ H ≤ b*r ∧ b*r % M = x%M ∧ b*r ≤ X ∧ 2*r*(2*Y-b*r) ≤ (if m=1 then 2*2^h else 8*2^h-1)*M^2) :
    ∃ v j : ℕ, IsPractical v ∧ n=v+j*(2*j-1) := by
  obtain ⟨key,dv,cp,eight,pr,inv,len,bound⟩ := route
  obtain ⟨e,ed⟩ := hd
  have hh : 0 < (2:ℕ)^h := by positivity
  have big : 16 ≤ 2^h*D := by exact d.trans (Nat.le_mul_of_pos_left D hh)
  have hd' : ∃ j : ℕ, 2^h*D=2^j := ⟨h+e,by rw [ed,pow_add]⟩
  obtain ⟨base,cov⟩ := inside_cover key hd' big
  rw [←mul_assoc m] at base cov
  have pos : 0 < m*2^h*D := by
    have mp : 0 < m := by omega
    have dp : 0 < D := by omega
    positivity
  have cp' := cp.mul_left (show Nat.Coprime D M by
    rw [ed]; exact (Nat.coprime_two_left.mpr odd).pow_left _)
  have sz : 8*D ≤ m*2^h*D := Nat.mul_le_mul_right D eight
  have ca : (if m=1 then 2*2^h else 8*2^h-1)*D ≤
      (if m=1 then 2*(2^h*D) else 8*(2^h*D)-3) := by
    split
    · rw [mul_assoc]
    · rw [Nat.sub_mul,mul_assoc,one_mul]
      omega
  exact inside_step ey lo hi small large rfl pos hm cp'
    (ha.of_dvd (mul_dvd_mul dv (dvd_refl D))) hy base ((um.trans sz).trans base)
    ca cov pr inv len bound
lemma root_pair {D n A L M : ℕ} (hd : ∃ e : ℕ, D=2^e)
    (diff : A*(2*A-1)=n+3072*D*L)
    (mo : Odd M) {S : List ℕ}
    (only : ∀ x y : ℕ, x < M → y+D*x ≡ A [MOD M] → y*(2*y-1) ≡ n [MOD M] → x ∈ S)
    {z : ZMod M} (hz : 8*(n : ZMod M)+1=z*z) :
    ∃ x ∈ S, ∃ y ∈ S, 2*(D : ZMod M)*(x+y)+1=4*A ∧ (D : ZMod M)*x*y=1536*L ∧
      z=2*(D : ZMod M)*((y : ZMod M)-x) := by
  let _ : NeZero M := ⟨mo.pos.ne'⟩
  have h2 : IsUnit (2 : ZMod M) := by
    simpa only [ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using
      (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr mo)).isUnit
  have cd : Nat.Coprime D M := by
    obtain ⟨e,rfl⟩ := hd
    exact (Nat.coprime_two_left.mpr mo).pow_left _
  have uD : IsUnit (D : ZMod M) := (ZMod.unitOfCoprime D cd).isUnit
  have root {w : ZMod M} (h : 8*(n : ZMod M)+1=w*w) :
      ∃ x ∈ S, 4*(A : ZMod M)-1-4*D*x=w := by
    obtain ⟨y,he,hy⟩ := hex_at_sign mo w h
    let u := ZMod.unitOfCoprime D cd
    let x := ((↑u⁻¹ : ZMod M)*(A-y)).val
    have ex : (y : ZMod M)+D*x=A := by
      unfold x
      rw [ZMod.natCast_zmod_val,show (D : ZMod M)=↑u by simp [u],←mul_assoc,Units.mul_inv,one_mul]
      ring
    have ey : y+D*x ≡ A [MOD M] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      exact ex
    refine ⟨x,only x y (ZMod.val_lt _) ey hy,?_⟩
    linear_combination he - 4*ex
  obtain ⟨x,hx,ex⟩ := root hz
  obtain ⟨y,hy,ey⟩ := root (w := -z) (by rwa [neg_mul_neg])
  refine ⟨x,hx,y,hy,h2.mul_right_inj.mp ?_,?_,h2.mul_right_inj.mp ?_⟩
  · linear_combination -ex - ey
  · have h16 : IsUnit (16 : ZMod M) := by
      rw [show (16 : ZMod M)=2^4 by norm_num]
      exact h2.pow 4
    apply (h16.mul uD).mul_right_inj.mp
    have a : 2*A^2=n+3072*D*L+A := by rw [←hex_poly, diff]
    have a' := congrArg (Nat.cast : ℕ → ZMod M) a
    push_cast at a'
    linear_combination 8*a' + hz - (4*(D : ZMod M)*y)*ex - (4*(A : ZMod M)-1-z)*ey
  · linear_combination ey - ex
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem slots0 {M : ℕ} (hm : 1 < M) (cp : M.Coprime 30) (sm : M ≤ 127) :
    ∃ S : List ℕ, (10 * S.length ≤ M ∨ M=7 ∧ S.length ≤ 1) ∧
    (M ≤ 23 → ∀ x ∈ S, x=0) ∧ (M ∈ [13,53] → S = []) ∧
    ∀ x : ℕ, x < M → x ∉ S → ∃ m h r : ℕ, (let b := m*2^h; (m=1 ∨ m=3) ∧ b ∣ 3072 ∧ Nat.Coprime b M ∧ 8 ≤ b ∧ 144 ≤ b*r ∧ b*r % M = x%M ∧ b*r ≤ 2560 ∧ 2*r*(2*2880-b*r) ≤ (if m=1 then 2*2^h else 8*2^h-1)*M^2) := by
  -- Each row stores a modulus, the exceptional offsets and 16-bit witnesses.
  -- The low four bits encode the odd multiplier, the next four its binary
  -- exponent and the upper eight the shift. The kernel checks each entry.
  let chunks : List (ℕ × List ℕ × ℕ) := [
    (7,[0],0x173059102a1019301a101910000),
    (11,[0],0x781018305910193019103830581018102a101a10000),
    (13,[],0x591078101a10181037302a10581019103630383019301830d63),
    (17,[0],0x57303630d630373077105710591038302a107810193058101a10183019101810000),
    (19,[0],0x19101a1019302a1059105710373034305630181018305810781038301730771016305730000),
    (23,[0],0x77107810553057101931371017305811171095301a10573076301830d71059101910b7103830181037302a10000),
    (29,[0,20],0x19303530771137101810781195303730000019102a109630b711553018303830b530d71076301a1059101730573075305810563057111710000),
    (31,[0,3,19],0x56305730771095313530781018309630b610d7105710000059101930191055313710b71017307630383058101811753117103730b63000002a101a10000),
    (37,[0,9,23],0xd71056301810573136101911171035301831371096301a105610000058103630b5301930d610d6307811161017302a10763057103830000077105910753037307610b630b710b610000),
    (41,[0,26],0x1a102a1076117610d6307710573056107630b530183078101631361000005710d710f4311610b630191019305910563075301730b7113710d6109330181058103830b6109630f5303731171036319610000),
    (43,[0,3],0x114301810173019105710183077101a1037305810b7101930d710781057302a111710383137105910d430f5301630561076103630b610d6105631161136107631761196109631d611f610b63095300000d630d530000),
    (47,[0,39,43],0xb610b710b6300000191136105730000056101a10963137111530d61019323610f530571076302a10d53076103731d610591018105630d71256111430183176111710d43036305811f6109430173116107810d6301630771196103830000),
    (49,[0,4,8],0xd610d710d63016301a11d6107430173136102a10b4303630b7123610f430183196113711343056307810b53056103731f610d530191076311710f530b610193256111530771096305910181116105730000076105810b6300000571176103830000),
    (53,[],0x1930b4313610b530771137103630b6301810781115317612d43037303430d612561019102a1016309630f430b710d53116125430183038307611f6113530d7131430763074301a105910b61236101730573134319610f530581294305630d630571117105611d613543),
    (59,[0,33,44,48],0x2b43236117610b6113530b5311710b710571114300000b63076303630000274302a105810191115309531f61136107610d430000057303730173334323431d61116105610f530591078101a1018109430d630963056301632f4313710d71077115530d53256119610d61154305430383019301830000),
    (61,[0,13,52],0x5810591134313610d631353037313710000116125610f4301a103831153056323613543077111710b430d610b630f53018302a131430b611f610743057105730d5303631d612d43019107810343076109630b5301730d71294305611961000001810193095301631761254317430b7117511553076307530000),
    (67,[0,9,18,27,48],0x1751176117531951019319430953196101631d510d7101812b43096305610b530781017300001d6107612f43057301910d531f610363054302a1057133430b630b610f5311710183094323610d610000038307711153256105630d43137101a100000d631161135305910373114305531361000011510581155313510763154307530b710000),
    (71,[0,13,21,42,48,63],0x11531f510b511f6107630b61194300000b530d5102a10b71018319530d432f4305530b6317610d610163135300001151117101930771018100000d531351236119610563056111433343075303830d7101a10173155305431751256109631161076100000f53195113710781037301911543000009530d631d6113610363175309431d5105910573058105710000),
    (73,[0,8,27,35,54],0x13530343195103530b6319611161036319530f43354309530b5111710d71037305711b4300000f531d510d512361096313610b610163155307431f51055303830781058101830181134300000b53115125611d6107630d6105610000115323511351137105730b710771017317530b43255107530d631f61176105630761174300000d531751059102a1019301a101910000),
    (77,[0,1,39,40],0x17301830373019305730383075113511f512b510b4313431b4307610d61136119611f612561035307530b530f53135317531f330191077105810d7102a113710b5117512351114100000000016303630563076309630b630d630d511951255107430f4317430181057101a10b71078111710591055309530d5311531553195305610b61116117611d612361055111511d5129510d2300000000),
    (79,[0,11,17,45,56],0x2551256101a11753095302a10b610d43115109630173273307510b711d330d531371116115431d510b63018300001351078107611153035317611d4329510d63037300001f5111710d61155307531d61019109430b51019301632b510591136119530b532361077111431751057303630f230d51196101810f53000005811943235103830563000019511f610571135305530d7105610543055107630000),
    (83,[0,5,13,31,57],0x236113530b711f510363055119531f6131510373175105610591114309632951077105531d430383132317610b5305710751000002a111531361195101731b43175307812b5105631151213325610d43019323510b61035319430b6335510581095307611d3300001d610f5301a113510163137115531961255101830b5119331171375107631d5101910000154305732f511161075301810d6300000d710d530d610d510000),
    (89,[0,7,61,75,82],0x1951196119530b5103733d5100000b612f51038301810b531d61000013510b7117530551056337510591019129510b631f4309530d7100000d51136115531d430183315125610561235105731b43075317614751075101a11353194303632b51117123331d51096317430553058141511f330d6111531371017325511f611b33175101934951035311613b51173305710f53236101631f51078113331151076343510000077135510d6307610d5302a10000),
    (91,[0,5,76,81,86],0x96311514751116100001153076111711f51000001930b514151077100000f5301811f6119514f51076305513b510b6113710d53213307811351495103731d333551019123610b53193319610d514351056315332f51056102a1095311330b7107513d5101830d63295121431d610753195313611f4337510363038323511d430d710553175301a11b43315101730b631d5119431761035315530d6105912b510163057317514d510581000013530571256125510000),
    (97,[0,1,2,3,4,5,96],0x163035301730553036307530183095305630b5303730d5307630f530193115309631353057315530b631753038319530d630b330f33133317331b331f332333055101810b5107611151057117510d611d5101a12351136129510b712f511961355107813b511f6141511171475125614d510591174319431b431d431f4321432343075105610d51019113510b61195107711f511161255105812b51176131510d7137511d613d5102a143512361495113714f51000000000000000000000000),
    (101,[0,5,10,15,96],0x295115430b61155300000b71174319510b6301632f51194307711753035319611b431f510383017335511d4311611953055307811f4325510d6303633b5121430581073307531f6123432b510b3301834151055117610f3309531171018131511333056347510b510d7117330b532561076137511b3303734d5111511d611f330d53059105713d51233307634d33175102a127330f5351330d6143510751019355331d51236105611153000001a149510d51096300002351137101911353000013614f51135105730000),
    (103,[0,7,17,96],0x25610f53019111333d5101a100004d5101931351153302a123510163059111530b6119334351136103531543096319511d33236129510173174313530771213349510b710553194305731f51253313712f5103631b431553116105514f51196107531d430b63255101814b33355101831f43175305810b514f3307810953214303832b51076153333b510563234319531761115157331f610b5325430d63315105715b3341510373075100000d7117515f3311710d530561093337510d610000475107630d510d331d611d510000),
    (107,[0,13,24,96],0x56105710563058119610573236105910d331f4300000d5117510b532b513551155349514b3311332143016301910d610373176107810b6313714f3315332343035313511d510d5331513b5117534f5153331933254301730b6101a107630d711f610383134357331d3305510553195123510f5337514151195315435b332133018103630771136101931d6111710d6317435f3325330b5107531f51295111533d51475100001943633329330761018311610b71096302a1256100001b43673307511151095325512f51135343514d5109331d430000),
    (109,[0,72,85,96],0x11511161115311714d331b33056109530b713d510d631b430000057125510963475151331f330d5105632f5102a100001d43016317510581135325615533233301910b531961435100001f4303530d612b5105734d515933273313510373355123610733214301731d511761155305915d3305510b610d53078149510b332343055301a131510b63134361330181195107633b5113710f332543036323510d711753154365330b5107710f531f614f511333274307531361375103831743693307611f5101934151493317330751018329511d61195319430000),
    (113,[0,17,72,89,96,106],0x573075143510761256107530000077115432351593307631733315123430781000015530561236111514d51018300001f51174313615d330f531b330d7125433b5101630b630d5149510571059109530000116119432951613301931f33375127431f610353175301911371175149330563073325511b430b716533115323331d61055141510173038313514f510d614d330b530b3305811d432f516933096327333d5101811171055319530b6111431d51513303730f332b511f431961000013532b3302a10b51475103630d631951134301a155330d5313331761214335510000),
    (119,[0,1,23,24,46,47,69,70,96],0xd610d710d6363330b51255115534f3325430b61019325611b4307510b533b5111431d3303630b712361093300001d5137512b416733076105810b6353332743195111534d511d43056103731f611343213307532f5149510d33016301a11d610000000011512b511753573329430771096305911f430d510d534151154325330183196113711133035323513d51000000000571176103835b3305511f5113534733214301910763117117432933095335514f5115330173136102a1000000001751315119535f330181116105734b33234313510f53475119432d33056307810f43193305532951435100000000),
    (121,[0,1,25,26,50,72,75,96,97],0x116111710f33055331510f432333056302a119430b510f534f5123430d610573553307512951195369330b6107810000000025514751133303630d71114327330b5343511b43076101932b4125431d511553593305610b710d63000019513b51000001630581256117330753375113432b33037323611d43115111534933274301a10b635d330d512f512941000007711f61073303532b514d511b3301831d61154305510d5349511f43057109634d33294323511753613301911961000000001f5141510b330173176105911f3309533d51174301810763137121431751135351332b431361038365331351355100000000),
    (127,[0,24,28,31,55,62,86,93,96,120,124],0x25332543000015331d435f33000015434f332f410d434f5119534751435115533b51375111532f512b510d5323511f5109531751135105530b510751000029332743000019331f43633309331743533300000f4325410d63256123610b631f611d6109631961176107631361116105630d610b6103630761056101632d33294300001d33214367330d3319435733000011432b4123414d514951175341513d511353355131510f53295125510b531d511951075311510d51035305512b43000021332343000011331b435b330000134331412941059113710383117102a1057307810d7101930b710581037301a10771018305710191017301812d430000)]
  have verified : ∀ row ∈ chunks, ((10 * row.2.1.length ≤ row.1 ∨ row.1=7 ∧ row.2.1.length ≤ 1) ∧
    (row.1 ≤ 23 → ∀ x ∈ row.2.1, x=0) ∧ (row.1 ∈ [13,53] → row.2.1 = [])) ∧
      ∀ x : Fin row.1, x.val ∉ row.2.1 →
        (let w := row.2.2 >>> (16*x.val) % 65536; let m := w%16; let h := w/16%16; let r := w/256; let b := m*2^h; (m=1 ∨ m=3) ∧ b ∣ 3072 ∧ Nat.Coprime b row.1 ∧ 8 ≤ b ∧ 144 ≤ b*r ∧ b*r % row.1 = x.val%row.1 ∧ b*r ≤ 2560 ∧ 2*r*(2*2880-b*r) ≤ (if m=1 then 2*2^h else 8*2^h-1)*row.1^2) := by
    unfold chunks
    decide +kernel
  have full : ∀ i : Fin 128, 1 < i.val → i.val.Coprime 30 → i.val ∈ chunks.map Prod.fst := by
    unfold chunks
    decide +kernel
  obtain ⟨⟨M',S,w⟩,mem,eq⟩ := List.mem_map.mp (full ⟨M,by omega⟩ hm cp)
  change M'=M at eq
  subst M'
  obtain ⟨⟨b,z,j⟩,p⟩ := verified (M,S,w) mem
  refine ⟨S,b,z,j,?_⟩
  intro x ux miss
  have f := p ⟨x,ux⟩ miss
  exact ⟨_,_,_,f⟩
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem slots1 {M : ℕ} (hm : 1 < M) (cp : M.Coprime 30) (sm : M ≤ 127) :
    ∃ S : List ℕ, (10 * S.length ≤ M ∨ M=7 ∧ S.length ≤ 1) ∧
    (M ≤ 23 → ∀ x ∈ S, x=0) ∧ (M ∈ [7,29,59,113] → S = []) ∧
    ∀ x : ℕ, x < M → x ∉ S → ∃ m h r : ℕ, (let b := m*2^h; (m=1 ∨ m=3) ∧ b ∣ 3072 ∧ Nat.Coprime b M ∧ 8 ≤ b ∧ 192 ≤ b*r ∧ b*r % M = x%M ∧ b*r ≤ 2880 ∧ 2*r*(2*3072-b*r) ≤ (if m=1 then 2*2^h else 8*2^h-1)*M^2) := by
  -- Each row stores a modulus, the exceptional offsets and 16-bit witnesses.
  -- The low four bits encode the odd multiplier, the next four its binary
  -- exponent and the upper eight the shift. The kernel checks each entry.
  let chunks : List (ℕ × List ℕ × ℕ) := [
    (7,[],0x173059102a1019301a101910773),
    (11,[0],0x781018305910193019103830581018102a101a10000),
    (13,[0],0x591078101a101810b8102a10581019103630383019301830000),
    (17,[0],0x57303630d63037307710b810591038302a107810193058101a10183019101810000),
    (19,[0],0x19101a1019302a10591057103730f630563018101830581078103830b810771016305730000),
    (23,[0],0x77107810773057101930563017305811171095301a105730b8101830d71059101910b7103830181037302a10000),
    (29,[],0x19303530771137101810781195303730773019102a109630b711553018303830b530d71076301a1059101730573075305810b81057111711d53),
    (31,[0,3],0x5630573077109530b8107810183096307730d7105711b53059101930191055313710b71017307630383058101811753117103730b63000002a101a10000),
    (37,[0,23],0xd71056301810573195301911171035301831371096301a107730000058103630b5301930d610d6307811161017302a10763057103831d5307710591075303730b810b630b710b610000),
    (41,[0,11,26],0x1a102a1076117610d6307710573056107630b53018307810b811361000005710d71077311610b630191019305910563075301730b7113710d6100000181058103830b6109630f5303731171036303530000),
    (43,[0,3,6],0xf6301810173019105710183077101a1037305810b7101930d710781057302a1117103831371059107730b8101630561076103630b610d610563116113610763176119610963055300000b63095300000d630d530000),
    (47,[0,39],0xb610b710b630b810191136105730000056101a10963137111530d61019323610f530571076302a10d53076103731d610591018105630d71256111430183176111710f63036305811f6107730173116107810d6301630771196103830000),
    (49,[0,4],0xd610d710d63016301a11d6107730173136102a10f6303630b7123610f430183196113711343056307812961056103731f610b810191076311710f530b610193256111530771096305910181116105732b61076105810b6300000571176103830000),
    (53,[0,20,40],0x1930b4313612b610771137103630b6301810781115317610000037307730d612561019102a1016309630f430b710d53116129610183038307611f6113530d71000007630f6301a105910b61236101730573134319610f5305810b8105630d630571117105611d610000),
    (59,[],0x2b43236117610b6113530b5311710b71057111430f630b630763036337430b8102a10581019111532b611f61136107610d430773057303730173334329611d61116105610f530591078101a1018109430d630963056301632f4313710d71077115530d53256119610d61154305430383019301833b43),
    (61,[0,22],0x5810591134313610d631353037313713943116125610f4301a103831153056323613543077111710b430d610b630f53018302a131430b611f610743057105730d5303631d612d43019107810000076109630b5301730d712943056119610f63018101930b81016317612b6117430b7107731553076329610000),
    (67,[0,9,48,57],0xf631761175319510193194309531961016300000d7101812b43096305610b530781017300001d6107612f43057301910d531f610363054302a1057133430b630b610f5311710183094323610d613743038307711153256105630d43137101a13b430d63116113530591037311432961136100000773058115532b61076315430b810b710000),
    (71,[0,21,42,48],0x11531f5129611f6107630b6119433b430b53077302a10b71018319530d432f432b610b6317610d610163135300000b81117101930771018100000d530f63236119610563056111433343075303830d7101a10173155305431751256109631161076100000f53195113710781037301911543374309530d631d6113610363175309431d5105910573058105710000),
    (73,[0,8,25,27,54,71],0x13530000195129610b6319611161036319530f4335430953077311710d71037305711b4300000f531d512b612361096313610b610163155307431f510b8103830781058101830181134339430b530f6325611d6107630d6105610000115300001351137105730b710771017317530b43314307530d631f61176105630761174300000d531751059102a1019301a101910000),
    (77,[0,1,2,39,40,67],0x17301830373019305730383077313511f5100000b4313431b4307610d61136119611f6125612b6107530b530f53135317531b530191077105810d7102a113710b8117512351394300000000016303630563076309630b630d630f631951255107430f4317430181057101a10b71078111710591055309530d5311531553195305610b61116117611d612361296111511d513543000000000000),
    (79,[0,11,22,45,56],0x2551256101a11753095302a10b610d431151096301733b432b610b711b530d531371116115431d510b630183000013510781076111530b8117611d4329510d63037300001f5111710d61155307531d61019109430f630193016337430591136119530b5323610771114317510573036300000d51196101810f53296105811943235103830563000019511f610571135305530d7105610543077307630000),
    (83,[0,5,31,36,57,62],0x236113530b711f5103630b8119531f6105430373175105610591114309632951077105531d430383000017610b5305710f63000002a111531361195101732961175307812b51056311511d5325610d43019323510b61035319430b630000058109530761077300001d610f5301a113510163137115531961255101830b511b531171094307631d5101912b61154305732f511161075301810d6300000d710d530d610d510000),
    (89,[0,7,33,47,61,75],0x1951196119530b5103730b432b610b612f51038301810b531d61000013510b7117532143056337510591019129510b631f4309530d7100000d51136115530b810183315125610561235105731b43075317610000075101a11353296103632b51117123331d51096317430553058100000f630d6111531371017325511f611d53175101931343035311613b51077305710f53236101631f5107811b53115107630f430000077135510d6307610d5302a10000),
    (91,[0,5,51,61,71,81],0x9631151114311610b811153076111711f51000001930b514151077129610f5301811f6119510000076325333b510b6113710d53213307811351000003730f633551019123610b531d5319610d510000056307732f51056102a109531b530b7107513d5101830d63295121431d610753195313611f4337510363038323511d430d710553175301a12b61315101730b631d5119431761035315530d6105912b5101630573175115430581000013530571256125510000),
    (97,[0,1,2,96],0x163035301730553036307530183095305630b5303730d5307630f530193115309631353057315530b631753038319530d631b5307731d530f631b331f332333273301810b5107611151057117510d611d5101a12351136129510b712f511961355107813b511f6141511171475125614d51059153512b6159511d431f4321432343075105610d51019113510b61195107711f511161255105812b51176131510d7137511d613d5102a143512361495113714f51296155510b81000000000000),
    (101,[0,5,10,15,96],0x295129610b61155300000b71555119510b6301632f510b8107711753035319611b431f510383017335511d4311611953055307811f4325510d6303633b51214305811b5307531f6123432b51077301834151254317611d5309531171018131510f63056347510b510d7117330b532561076137511b3303734d5111511d611f330d53059105713d51233307635351175102a127330f532b610d6143510751019359511d51236105611153000001a149510d51096300002351137101911353000013614f51135105730000),
    (103,[0,7,14,21,28,96],0x25610f5301910f633d5101a100004d5101931351153302a123510163059111530b6119334351136103535351096319511d332361295101732b6113530771213349510b710553595105731f51253313712f5103631b431553116129334f51196107531d430b63255101812961355101831f43175305810b51555107810953214303832b5107610b813b510563234319531761115100001f610b5325430d633151057100004151037307511b530d711751000011710d530561077337510d610000475107630d511d531d611d510000),
    (107,[0,11,22,33,96],0x56105710563058119610573236105910f631f4300000d5117510b532b51355115534951535111332143016301910d610373176107810b6313712b6115332343035313511d510d5331513b5117534f5159511933254301730b6101a107630d711f610383296157331d3327430553195123510f5337514151195355515b332133018103630771136101931d6111710d630b81000025330b5107531f51295111533d5147511b531943000029330761018311610b71096302a1256107731b43000007511151095325512f51135343514d511d531d430000),
    (109,[0,13,26,96],0x115111611153117155511b33056109530b713d510d631b43000005712551096347510b811f330d5105632f5102a11b531d43016317510581135325615533233301910b531961435107731f4303530d612b5105734d515933273313510373355123611d53214301731d511761155305915d332b330b610d53078149510f632343055301a131510b63535161330181195107633b5113710f332543036323510d7117532b6100000b5107710f531f614f511333274307531361375103835951000007611f5101934151296117330751018329511d61195319430000),
    (113,[],0x573075143510761256107531b5307710b812351593307631733315123430781753315530561236111514d51018307731f51174313615d330f531b330d7125433b5101630b630d5149510571059109531d53116119432951613301931f33375127431f6103531753019113711751535105630f6325511b430b716533115323331d61294341510173038313514f510d612b610b530b3305811d432f516933096327333d5101811171055319530b6129611d51595103730f332b511f4319616d3313532b3302a10b51475103630d631951555101a155330d5313331761214335517133),
    (119,[1,96],0xd610d710d6363330b5125511553595125430b61019325611b4307510b533b5155511d3303630b712361093300001d5137511b536733076105810b6353332743195111534d511d43056103731f610b81213307532f5149510d33016301a11d6107736b3311512b511753573329430771096305911f430d510d534151154325330183196113711133035323513d511d536f330571176103835b332b431f5113535351214301910763117117432933095335514f5115330173136102a10f6373331751315119535f330181116105732b61234313510f53475119432d33056307812961193305532951435100007733),
    (121,[0,47,72,96],0x116111710f330553315153512333056302a119430b510f534f5123430d610573553307512951195369330b6107810f63000025514751133303630d712b6127330b5343511b4307610193296125431d511553593305610b710d636d3319513b51000001630581256117330753375159512b33037323611d43115111535551274301a10b635d330d512f511b53713307711f61000003532b514d511b3301831d6115432f330d5349511f43057109630b81294323511753613301911961077375331f5141510b330173176105911f3309533d51174301810763137121431751135351332b43136103836533135135511d530000),
    (127,[0,24,31,55,96,120],0x253325436f3315331d435f33000015434f331d5353514f5119534751435115533b51375111532f512b510d5323511f5109531751135105530b510751000029332743733319331f4363330933174353330f632b6129610d63256123610b631f611d6109631961176107631361116105630d610b6103630761056101632d33294377331d33214367330d33194357330000595155511b534d514951175341513d511353355131510f53295125510b531d511951075311510d51035331332b430000213323436b3311331b435b33000013430b810773059113710383117102a1057307810d7101930b710581037301a10771018305710191017301812d430000)]
  have verified : ∀ row ∈ chunks, ((10 * row.2.1.length ≤ row.1 ∨ row.1=7 ∧ row.2.1.length ≤ 1) ∧
    (row.1 ≤ 23 → ∀ x ∈ row.2.1, x=0) ∧ (row.1 ∈ [7,29,59,113] → row.2.1 = [])) ∧
      ∀ x : Fin row.1, x.val ∉ row.2.1 →
        (let w := row.2.2 >>> (16*x.val) % 65536; let m := w%16; let h := w/16%16; let r := w/256; let b := m*2^h; (m=1 ∨ m=3) ∧ b ∣ 3072 ∧ Nat.Coprime b row.1 ∧ 8 ≤ b ∧ 192 ≤ b*r ∧ b*r % row.1 = x.val%row.1 ∧ b*r ≤ 2880 ∧ 2*r*(2*3072-b*r) ≤ (if m=1 then 2*2^h else 8*2^h-1)*row.1^2) := by
    unfold chunks
    decide +kernel
  have full : ∀ i : Fin 128, 1 < i.val → i.val.Coprime 30 → i.val ∈ chunks.map Prod.fst := by
    unfold chunks
    decide +kernel
  obtain ⟨⟨M',S,w⟩,mem,eq⟩ := List.mem_map.mp (full ⟨M,by omega⟩ hm cp)
  change M'=M at eq
  subst M'
  obtain ⟨⟨b,z,j⟩,p⟩ := verified (M,S,w) mem
  refine ⟨S,b,z,j,?_⟩
  intro x ux miss
  have f := p ⟨x,ux⟩ miss
  exact ⟨_,_,_,f⟩
/-- The two lists depend only on the modulus, independently of the integer being tested. -/
theorem uniform {M : ℕ} (hm : 1 < M) (cp : M.Coprime 30) (sm : M ≤ 127) :
    ∃ S T : List ℕ, (10*S.length ≤ M ∨ M=7 ∧ S.length ≤ 1) ∧
      (10*T.length ≤ M ∨ M=7 ∧ T.length ≤ 1) ∧
      (M ≤ 23 → ∀ x ∈ S, x=0) ∧ (M ≤ 23 → ∀ x ∈ T, x=0) ∧
      (M ∈ [13,53] → S=[]) ∧ (M ∈ [7,29,59,113] → T=[]) ∧
    ∀ G k p n D L : ℕ, (∃ e : ℕ, D=2^e) → 16 ≤ D → G=64*D →
      24*G < k → k < 32*G → 64*G < p → 3*L+1+2*p=4*k+32*G →
      n=k*(2*k-1)+32*G*p →
      (¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) →
      ∀ z : ZMod M, 8*(n : ZMod M)+1=z*z →
      ∀ U : List ℕ, ((k≤29*G ∧ U=S) ∨ (29*G≤k ∧ U=T)) →
      ∃ x ∈ U, ∃ y ∈ U, 2*(D : ZMod M)*(x+y)+1=4*((k+16*G : ℕ) : ZMod M) ∧
        (D : ZMod M)*x*y=1536*L ∧ z=2*(D : ZMod M)*((y : ZMod M)-x) := by
  obtain ⟨S,ls,zs,es,rs⟩ := slots0 hm cp sm
  obtain ⟨T,lt,zt,et,rt⟩ := slots1 hm cp sm
  refine ⟨S,T,ls,lt,zs,zt,es,et,?_⟩
  intro G k p n D L hd dp eg lk uk lp eL en fail z hz U hU
  have mo := Nat.coprime_two_right.mp (cp.of_dvd_right (by decide : 2 ∣ 30))
  have um : M ≤ 8*D := by omega
  let A := k+16*G
  have diff : A*(2*A-1)=n+3072*D*L := by
    suffices A*(2*A-1)=n+48*G*L by rw [this,eg]; ring
    unfold A
    nlinarith only [en,hex_poly k,hex_poly (k+16*G),congrArg (fun z : ℕ => 16*G*z) eL]
  have large : n ≤ A*(2*A-1) := by rw [diff]; omega
  have ha : A*(2*A-1) ≡ n [MOD 3072*D] := by rw [diff]; simp [Nat.ModEq]
  refine root_pair hd diff mo ?_ hz
  intro x y ux ey hy
  by_contra miss
  apply fail
  rcases hU with ⟨lo,hs⟩|⟨hi,ht⟩
  · subst U
    obtain ⟨m,h,r,route⟩ := rs x ux miss
    have L1 : 2560*D ≤ A := by unfold A; omega
    have U1 : A ≤ 2880*D := by unfold A; omega
    refine shift_in hd dp ey L1 U1 ?_ large mo.pos mo um ha hy route
    intro j hj
    have jy : j ≤ k+880*D := by unfold A at hj; omega
    apply (hex_mono jy).trans_lt
    rw [eg] at en lo lp
    nlinarith only [hex_poly (k+880*D),hex_poly k,en,
      Nat.mul_le_mul_right D lo, Nat.mul_lt_mul_of_pos_left lp (by omega : 0 < D),Nat.zero_le D,
      Nat.zero_le (D^2)]
  · subst U
    obtain ⟨m,h,r,route⟩ := rt x ux miss
    have L1 : 2880*D ≤ A := by unfold A; omega
    have U1 : A ≤ 3072*D := by unfold A; omega
    refine shift_in hd dp ey L1 U1 ?_ large mo.pos mo um ha hy route
    intro j hj
    have jy : j ≤ k+13*G := by unfold A at hj; omega
    apply (hex_mono jy).trans_lt
    nlinarith only [hex_poly (k+13*G),hex_poly k,en,
      Nat.mul_lt_mul_of_pos_right uk (by omega : 0<G),
      Nat.mul_lt_mul_of_pos_left lp (by omega : 0<G), Nat.zero_le (G^2),Nat.zero_le G]
lemma crt_sign {B n x M : ℕ} (pos : 0 < B) (mo : Odd M) (cp : Nat.Coprime B M)
    (hx : x*(2*x-1) ≡ n [MOD B]) (y : ZMod M) (hy : 8*(n : ZMod M)+1=y*y) :
    ∃ j : ℕ, j < B*M ∧ j ≡ x [MOD B] ∧ 4*(j : ZMod M)-1=y ∧
      j*(2*j-1) ≡ n [MOD B*M] := by
  obtain ⟨t,ey,ht⟩ := hex_at_sign mo y hy
  obtain ⟨a,ea,fa⟩ := Nat.chineseRemainder cp x t
  have e := Nat.mod_modEq a (B*M)
  have f := (e.of_dvd (Nat.dvd_mul_left M B)).trans fa
  refine ⟨a%(B*M),Nat.mod_lt _ (Nat.mul_pos pos mo.pos),
    (e.of_dvd (Nat.dvd_mul_right B M)).trans ea, ?_, ?_⟩
  · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr f, ey]
  · exact (hex_congr e).trans ((Nat.modEq_and_modEq_iff_modEq_mul cp).mp
      ⟨(hex_congr ea).trans hx,(hex_congr fa).trans ht⟩)

lemma no_small {B n M A L j : ℕ} (pos : 0 < B) (hm : 0 < M)
    (base : B ≤ A) (um : M ≤ A)
    (cov : ∀ m : ℕ, m < A → ∃ s ⊆ B.divisors, ∑ d ∈ s, d = m)
    (lo : 2*L^2 ≤ n) (hi : n ≤ B*M*(A*M))
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (he : j*(2*j-1) ≡ n [MOD B*M]) : L ≤ j := by
  by_contra! hj
  apply fail
  have lt : j*(2*j-1) < n := calc
    _ ≤ j*(2*j) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*j^2 := by ring
    _ < 2*L^2 := by gcongr
    _ ≤ n := lo
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' lt.le).mp he
  have pt : 0 < t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt lt)
  have pm := Nat.mul_pos pos hm
  have bound : t ≤ A*M := Nat.le_of_mul_le_mul_left (by rw [← et]; omega) pm
  have lim := Nat.mul_le_mul_right t (Nat.mul_le_mul_right M base)
  refine ⟨B*M*t,j,⟨Nat.mul_pos pm pt,?_⟩,by omega⟩
  exact fun i h => lift_cover pm pt bound (lift_cover pos hm um cov) i (h.trans_le lim)

lemma square_scale {G M : ℕ} (hg : ∃ e : ℕ, G=2^e) (big : 1024 ≤ G)
    (hm : 2 ≤ M) (ub : M^2 ≤ 52*G) :
    ∃ D : ℕ, (∃ e : ℕ, D=2^e) ∧ D ∣ 4*G ∧ 16 ≤ D ∧ M ≤ 8*D-3 ∧
      20*G ≤ 3*D*M ∧ 3*D*M < 40*G := by
  let a := 12*M/20
  let b := a.log2
  let F := 2^b
  have nz : a ≠ 0 := by unfold a; omega
  have lb : F ≤ a := by
    by_contra! h
    have t := (Nat.log2_lt nz).mpr h
    exact (Nat.lt_irrefl b) t
  have hb : a < F*2 := by
    rw [show F*2=2^(b+1) by rw [pow_succ]]
    exact (Nat.log2_lt nz).mp (Nat.lt_succ_self b)
  have low : 20*F ≤ 12*M := by unfold a at lb; omega
  have high : 12*M < 40*F := by unfold a at hb; omega
  have pf : 0 < F := by unfold F; positivity
  have bg : 4*M ≤ G := by
    by_contra! hh
    have sq := Nat.pow_le_pow_left hh.le 2
    nlinarith only [ub,sq,Nat.mul_le_mul_left G big,big,hh]
  have h4 : ∃ e : ℕ, 4*G=2^e := by
    obtain ⟨e,rfl⟩ := hg
    exact ⟨2+e,by rw [pow_add]; rfl⟩
  obtain ⟨e,he⟩ := h4
  have h : b ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show (2:ℕ)^b ≤ 2^e by change F ≤ _; omega)
  let D := 2^(e-b)
  have eg : 4*G=F*D := by unfold F D; rw [←pow_add,Nat.add_sub_of_le h,←he]
  have dp : 16 ≤ D := Nat.le_of_mul_le_mul_left (by omega : F*16 ≤ F*D) pf
  have s : 5*M ≤ 39*D := by
    apply Nat.le_of_mul_le_mul_left _ pf
    nlinarith only [ub,eg,Nat.mul_le_mul_right M low,Nat.zero_le G]
  refine ⟨D,⟨e-b,rfl⟩,⟨F,eg.trans (Nat.mul_comm _ _)⟩,dp,by omega,?_,?_⟩
  · nlinarith only [eg,Nat.mul_le_mul_right D low]
  · nlinarith only [eg,Nat.mul_lt_mul_of_pos_right high (by omega : 0 < D)]

lemma double_root {M j n : ℕ} (hm : 2 ≤ M) (mo : Odd M)
    (dy : M^2 ∣ 8*n+1) (root : 4*(j : ZMod M)-1=0) :
    j*(2*j-1) ≡ n [MOD M^2] := by
  have hj : 1 ≡ 4*j [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    push_cast
    exact (sub_eq_zero.mp root).symm
  have jp : 1 ≤ 4*j := by
    by_contra! h
    have jz : j=0 := by omega
    rw [jz] at hj
    change 1%M = 0%M at hj
    rw [Nat.mod_eq_of_lt (by omega : 1 < M),Nat.zero_mod] at hj
    omega
  obtain ⟨x,hx⟩ := (Nat.modEq_iff_dvd' jp).mp hj
  have ex : 4*j=1+M*x := by omega
  have dj : M^2 ∣ 8*(j*(2*j-1))+1 := by
    refine ⟨x^2,?_⟩
    nlinarith only [hex_poly j,ex,congrArg (fun t : ℕ => t^2) ex]
  have he : 8*(j*(2*j-1))+1 ≡ 8*n+1 [MOD M^2] := by
    exact (Nat.modEq_zero_iff_dvd.mpr dj).trans (Nat.modEq_zero_iff_dvd.mpr dy).symm
  have hi := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have co : Nat.Coprime 8 (M^2) := ((Nat.coprime_two_left.mpr mo).pow_left 3).pow_right _
  have h8 : IsUnit (8 : ZMod (M^2)) := by
    simpa only [ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using (ZMod.unitOfCoprime 8 co).isUnit
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast at hi ⊢
  exact h8.mul_right_inj.mp (add_right_cancel hi)

theorem exclude_square {G n A L : ℕ} (hg : ∃ e : ℕ, G=2^e) (big : 1024 ≤ G)
    (diff : A*(2*A-1)=n+48*G*L) (nb : 2*(40*G)^2 ≤ n ∧ n ≤ 4608*G^2)
    (h9 : n%9 ≠ 1)
    (fail : ¬∃ a j : ℕ, IsPractical a ∧ n=a+j*(2*j-1)) :
    (∀ M : ℕ, 2 ≤ M → M^2 ≤ 52*G → ¬ M^2 ∣ 8*n+1) := by
  intro M hm upper dm
  have dv : M ∣ 8*n+1 := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans dm
  have mo : Odd M := by
    apply Nat.odd_iff.mpr
    by_contra! h
    have d := (Nat.dvd_of_mod_eq_zero (by omega : M%2=0)).trans dv
    omega
  have c3 : Nat.Coprime 3 M := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro d
    have s : 9 ∣ 8*n+1 := (pow_dvd_pow_of_dvd d 2).trans dm
    omega
  obtain ⟨D,hd,dg,dp,sm,lower,higher⟩ := square_scale hg big hm upper
  have cp : Nat.Coprime (3*D) M := by
    obtain ⟨e,he⟩ := hd
    rw [he]
    exact c3.mul_left ((Nat.coprime_two_left.mpr mo).pow_left e)
  have hx : A*(2*A-1) ≡ n [MOD 3*D] := by
    have dvd : 3*D ∣ 48*G*L := by
      rw [show 48*G*L=3*(4*G)*(4*L) by ring]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 3 dg) _
    rw [diff]
    simpa using (Nat.modEq_zero_iff_dvd.mpr dvd).add_left n
  have z : 8*(n : ZMod M)+1=(0 : ZMod M)*0 := by
    have w := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.modEq_zero_iff_dvd.mpr dv)
    push_cast at w
    simpa using w
  have pos : 0 < 3*D := by omega
  obtain ⟨j,jl,jx,root,_⟩ := crt_sign pos mo cp hx 0 z
  have he : j*(2*j-1) ≡ n [MOD 3*D*M*M] := by
    rw [mul_assoc,←pow_two]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (cp.pow_right 2)).mp
      ⟨(hex_congr jx).trans hx,double_root hm mo dm root⟩
  obtain ⟨base,cov⟩ := inside_cover (m:=3) (by decide) hd dp
  change 3*D ≤ 8*D-3 at base
  change ∀ j : ℕ, j < 8*D-3 → ∃ s ⊆ (3*D).divisors, ∑ x ∈ s, x=j at cov
  have mp := mo.pos
  have m3 : 3 ≤ M := by have := Nat.odd_iff.mp mo; omega
  have ub : n ≤ 3*D*M*M*((8*D-3)*M*M) := by
    have lb : 60*G ≤ 3*D*M*M := by
      nlinarith only [Nat.mul_le_mul lower m3]
    have cap : 120*G ≤ (8*D-3)*M*M := by
      have l := Nat.mul_le_mul_right M (Nat.mul_le_mul_right M (show 6*D ≤ 8*D-3 by omega))
      nlinarith only [lb,l]
    nlinarith only [nb.2,Nat.mul_le_mul lb cap,Nat.zero_le (G^2)]
  have low := no_small (Nat.mul_pos pos mp) mp (Nat.mul_le_mul_right M base)
    (sm.trans (Nat.le_mul_of_pos_right _ mp)) (lift_cover pos mp sm cov) nb.1 ub fail he
  omega
theorem disc_shape {G n : ℕ} (big : 1024 ≤ G) (high : n ≤ 4608*G^2)
    (h3 : n%3=1) (h9 : n%9≠1) (cut : (∀ M : ℕ, 2 ≤ M → M^2 ≤ 52*G → ¬ M^2 ∣ 8*n+1)) :
    ((∀ M : ℕ, 2 ≤ M → M^2 ≤ 52*G → ¬ M^2 ∣ 8*n+1) ∧
    ∀ M : ℕ, 2 ≤ M → M^2 ∣ 8*n+1 →
      M.Prime ∧ 52*G < M^2 ∧ M < 34*G ∧
        ∃ R : ℕ, 8*n+1 = M^2*R ∧ 3 ∣ R ∧ R ≤ 709*G ∧ Squarefree R) := by
  have d : 3 ∣ 8*n+1 := by omega
  have core (M : ℕ) (hm : 2 ≤ M) (dv : M^2 ∣ 8*n+1) :
      52*G < M^2 ∧ M < 34*G ∧ ∃ R : ℕ, 8*n+1 = M^2*R ∧ 3 ∣ R ∧ R ≤ 709*G := by
    have lo : 52*G < M^2 := lt_of_not_ge (fun h => cut M hm h dv)
    have c3 := Nat.prime_three.coprime_iff_not_dvd.mpr
      (show ¬3 ∣ M from fun h => cut 3 (by decide) (by omega) ((pow_dvd_pow_of_dvd h 2).trans dv))
    have cop : Nat.Coprime 3 (M^2) := c3.pow_right 2
    obtain ⟨R,eR⟩ := dv
    have pr : 0 < R := Nat.pos_of_mul_pos_left (eR ▸ (by omega : 0 < 8*n+1) : 0 < M^2*R)
    have dr : 3 ∣ R := cop.dvd_of_dvd_mul_left (by rwa [←eR])
    have odd : M%2=1 := by
      by_contra! h
      have bad : 2 ∣ 8*n+1 := dvd_trans (show 2 ∣ M by omega)
        ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (show M^2 ∣ 8*n+1 from ⟨R,eR⟩))
      omega
    have s : M^2%8=1 := by
      have tab : ∀ i : Fin 8, i.val%2=1 → i.val^2%8=1 := by decide
      rw [Nat.pow_mod]
      exact tab ⟨M%8,Nat.mod_lt _ (by decide)⟩ (by change M%8%2=1; omega)
    have r8 : R%8=1 := by
      have a := congrArg (fun z : ℕ => z%8) eR
      change (8*n+1)%8=(M^2*R)%8 at a
      rw [Nat.mul_mod,s,one_mul,Nat.mod_mod] at a
      omega
    have r9 : ¬ 9 ∣ R := by
      intro h
      have b : 9 ∣ 8*n+1 := eR.symm ▸ dvd_mul_of_dvd_right h (M^2)
      omega
    have lr : 33 ≤ R := by omega
    have limit : M < 34*G := by
      by_contra! ge
      nlinarith only [high,big,eR,Nat.mul_le_mul (Nat.pow_le_pow_left ge 2) lr]
    refine ⟨lo,limit,R,eR,dr,?_⟩
    by_contra! ge
    nlinarith only [high,eR,Nat.mul_le_mul lo ge,big]
  have prime (M : ℕ) (hm : 2 ≤ M) (dv : M^2 ∣ 8*n+1) : M.Prime := by
    by_contra comp
    have p := Nat.minFac_prime (show M ≠ 1 by omega)
    have bd := (Nat.minFac_sq_le_self (by omega : 0 < M) comp).trans
      (core M hm dv).2.1.le
    exact cut M.minFac p.two_le (by omega) ((pow_dvd_pow_of_dvd (Nat.minFac_dvd _) 2).trans dv)
  refine ⟨cut,?_⟩
  intro M hm dv
  obtain ⟨lo,lim,R,eq,dr,ub⟩ := core M hm dv
  refine ⟨prime M hm dv,lo,lim,R,eq,dr,ub,?_⟩
  intro x hx
  have px : 0 < x := by
    by_contra! h
    have : x=0 := by omega
    rw [this,zero_mul,zero_dvd_iff] at hx
    rw [hx,mul_zero] at eq
    omega
  by_cases h : x=1
  · exact h.symm ▸ isUnit_one
  have sq : (M*x)^2 ∣ 8*n+1 := by
    rw [eq,mul_pow,pow_two x]
    exact Nat.mul_dvd_mul_left _ hx
  have pp := prime (M*x) (hm.trans (Nat.le_mul_of_pos_right M px)) sq
  have ma : M ∣ M*x := dvd_mul_right _ _
  have e := (Nat.dvd_prime pp).mp ma
  have bad := lt_mul_of_one_lt_right (show 0 < M by omega) (show 1 < x by omega)
  omega

theorem check_roots {G n k p L : ℕ} (hg : ∃ e : ℕ, G=2^e) (lg : 1024 ≤ G)
    (lk : 24*G < k) (uk : k < 32*G) (lp : 64*G<p) (eL : 3*L+1+2*p=4*k+32*G)
    (en : n=k*(2*k-1)+32*G*p)
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    (∀ M : ℕ, 1 < M → M.Coprime 30 → M ≤ 127 →
    ∀ z : ZMod M, 8*(n : ZMod M)+1=z*z →
    (M ≤ 23 → z=0 ∧ 4*((k+16*G : ℕ) : ZMod M)=1 ∧ M ∣ L) ∧
    (k ≤ 29*G → M ∉ [13,53]) ∧ (29*G ≤ k → M ∉ [7,29,59,113])) := by
  obtain ⟨e,he⟩ := hg
  have l6 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show (2:ℕ)^6 ≤ 2^e by clear * - he lg; norm_num; omega)
  let D := 2^(e-6)
  have eg : G=64*D := by
    change G=2^6*2^(e-6)
    rw [←pow_add,Nat.add_sub_of_le l6,←he]
  have dp : 16 ≤ D := by clear * - lg eg; omega
  intro M hm cp sm z hz
  obtain ⟨S,T,_,_,zs,zt,es,et,th⟩ := uniform hm cp sm
  have test := th G k p n D L ⟨_,rfl⟩ dp eg lk uk lp eL en fail z hz
  refine ⟨?_,?_,?_⟩
  · intro small
    obtain ⟨U,u,f⟩ : ∃ U : List ℕ, ((k≤29*G ∧ U=S) ∨ (29*G≤k ∧ U=T)) ∧
        ∀ x ∈ U, x=0 := by
      rcases le_total k (29*G) with a|a
      · exact ⟨S,Or.inl ⟨a,rfl⟩,zs small⟩
      · exact ⟨T,Or.inr ⟨a,rfl⟩,zt small⟩
    obtain ⟨x,hx,y,hy,h1,h2,h3⟩ := test U u
    rw [f x hx,f y hy] at h1 h2 h3
    simp only [Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add] at h1 h2 h3
    refine ⟨h3,h1.symm,?_⟩
    have cop : Nat.Coprime M 1536 := by
      rw [show (1536:ℕ)=2^9*3 by decide]
      exact ((cp.of_dvd_right (by decide : 2 ∣ 30)).pow_right _).mul_right
        (cp.of_dvd_right (by decide : 3 ∣ 30))
    apply cop.dvd_of_dvd_mul_left
    apply (ZMod.natCast_eq_zero_iff _ M).mp
    push_cast
    exact h2.symm
  · intro lo bad
    obtain ⟨x,hx,_⟩ := test S (Or.inl ⟨lo,rfl⟩)
    simp [es bad] at hx
  · intro hi bad
    obtain ⟨x,hx,_⟩ := test T (Or.inr ⟨hi,rfl⟩)
    simp [et bad] at hx

lemma band {G n : ℕ} (lg : 1024 ≤ G) (nb : 2*(40*G)^2 ≤ n ∧ n ≤ 4608*G^2) :
    ∃ J : ℕ, 40 ≤ J ∧ J ≤ 47 ∧ 2*(J*G)^2 ≤ n ∧ n ≤ 2*((J+1)*G)^2 := by
  let x := Nat.sqrt (n/2)
  have gp : 0<G := by omega
  have lo : 40*G ≤ x := Nat.le_sqrt.mpr (by rw [←pow_two]; omega)
  let J := min 47 (x/G)
  have jl : 40 ≤ J := le_min (by decide) ((Nat.le_div_iff_mul_le gp).mpr lo)
  refine ⟨J,jl,min_le_left _ _,?_,?_⟩
  · have e : J*G ≤ x := (Nat.le_div_iff_mul_le gp).mp (min_le_right _ _)
    have := Nat.le_sqrt.mp e
    rw [←pow_two] at this
    omega
  · rcases le_total 47 (x/G) with ge|le
    · rw [show J=47 from min_eq_left ge]
      nlinarith only [nb.2]
    · rw [show J=x/G from min_eq_right le]
      have h : x < (x/G+1)*G := (Nat.div_lt_iff_lt_mul gp).mp (by omega)
      have : n/2 < ((x/G+1)*G)^2 := by
        by_contra! a
        exact h.not_ge (Nat.le_sqrt.mpr (by rwa [←pow_two]))
      omega

lemma usable {M F G D J : ℕ} (lg : 1024 ≤ G) (pf : 0<F) (g : G=F*D)
    (lj : 40 ≤ J) (low : 7*(J+1)*F ≤ 24*M) (high : 3*M ≤ J*F)
    (sm : M^2 ≤ 80*G) :
    2 ≤ D ∧ M ≤ 8*D-3 ∧ 3*D*M ≤ J*G ∧ 2*((J+1)*G)^2 ≤ 3*D*M*((8*D-3)*M) := by
  have bound : 3*M ≤ G := by
    by_contra! gt
    nlinarith only [Nat.pow_le_pow_left gt.le 2,sm,lg,Nat.mul_le_mul_left G lg]
  have lf : 287*F ≤ 24*M := by nlinarith only [Nat.mul_le_mul_right F lj,low]
  have dp : 30 ≤ D := Nat.le_of_mul_le_mul_left (by omega : F*30≤F*D) pf
  have top : M+3 ≤ 8*D := by
    apply Nat.le_of_mul_le_mul_left _ pf
    nlinarith only [Nat.mul_le_mul_right (M+3) lf,sm,bound,g,lg]
  refine ⟨by omega,by omega,?_,?_⟩
  · nlinarith only [Nat.mul_le_mul_right D high,g,congrArg (fun z : ℕ => J*z) g]
  · have h : 7*((J+1)*G) ≤ 8*(3*D*M) := by
      rw [g]
      nlinarith only [Nat.mul_le_mul_right D low]
    have h' : 90*M ≤ 3*D*M := by
      nlinarith only [Nat.mul_le_mul_right M dp]
    have t := congrArg (fun z : ℕ => 3*D*M*(z*M)) (Nat.sub_add_cancel (show 3≤8*D by omega))
    nlinarith only [Nat.pow_le_pow_left h 2,t,Nat.mul_le_mul_right (3*D*M) h',
      Nat.zero_le ((3*D*M)^2)]

theorem field_window {G n R W : ℕ} (hg : ∃ e : ℕ, G=2^e) (lg : 1024 ≤ G)
    (nb : 2*(40*G)^2 ≤ n ∧ n ≤ 4608*G^2) (eq : 8*n+1=W^2*R)
    (ob : ∀ D M : ℕ, (∃ e : ℕ, D=2^e) → 2 ≤ D → Odd M → Nat.Coprime 3 M →
       M ≤ 8*D-3 → 2*(3*D*M)^2 ≤ n → n ≤ (3*D*M)*((8*D-3)*M) →
       ¬ IsSquare (8*(n : ZMod M)+1)) :
    ∃ J : ℕ, 40 ≤ J ∧ J ≤ 47 ∧ 2*(J*G)^2 ≤ n ∧ n ≤ 2*((J+1)*G)^2 ∧
      ∀ M b : ℕ, Odd M → Nat.Coprime 3 M → 7*(J+1)*2^b ≤ 24*M →
      3*M ≤ J*2^b → M^2 ≤ 80*G → ¬ IsSquare (R : ZMod M) := by
  obtain ⟨J,lj,uj,lo,hi⟩ := band lg nb
  refine ⟨J,lj,uj,lo,hi,?_⟩
  rintro M b mo cp l u sm ⟨z,hz⟩
  have le : 2^b ≤ G := by
    by_contra! gt
    have t : G < M := by nlinarith only [gt,lg,l,Nat.mul_le_mul_right (2^b) lj]
    nlinarith only [Nat.pow_le_pow_left t.le 2,sm,lg,Nat.mul_le_mul_left G lg]
  obtain ⟨e,he⟩ := hg
  have h : b ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he ▸ le)
  let D := 2^(e-b)
  have eg : G=2^b*D := by unfold D; rw [←pow_add,Nat.add_sub_of_le h,←he]
  obtain ⟨dp,cap,L,U⟩ := usable lg (by positivity) eg lj l u sm
  apply ob D M ⟨_,rfl⟩ dp mo cp cap ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left L 2)).trans lo) (hi.trans U)
  have e' := congrArg (Nat.cast : ℕ → ZMod M) eq
  push_cast at e'
  refine ⟨W*z,?_⟩
  rw [e',hz]
  ring
lemma remove_square {G n k A L : ℕ} (hg : ∃ e : ℕ, G=2^e) (lg : 1024 ≤ G)
    (nb : 2*(40*G)^2 ≤ n ∧ n ≤ 4608*G^2)
    (mod3 : n%3=1 ∧ n%9 ≠ 1) (mod5 : (8*n+1)%5=2 ∨ (8*n+1)%5=3)
    (dis : ((∀ M : ℕ, 2 ≤ M → M^2 ≤ 52*G → ¬ M^2 ∣ 8*n+1) ∧
    ∀ M : ℕ, 2 ≤ M → M^2 ∣ 8*n+1 →
      M.Prime ∧ 52*G < M^2 ∧ M < 34*G ∧
        ∃ R : ℕ, 8*n+1 = M^2*R ∧ 3 ∣ R ∧ R ≤ 709*G ∧ Squarefree R)) (test : (∀ M : ℕ, 1 < M → M.Coprime 30 → M ≤ 127 →
    ∀ z : ZMod M, 8*(n : ZMod M)+1=z*z →
    (M ≤ 23 → z=0 ∧ 4*(A : ZMod M)=1 ∧ M ∣ L) ∧
    (k ≤ 29*G → M ∉ [13,53]) ∧ (29*G ≤ k → M ∉ [7,29,59,113])))
    (ob : ∀ D M : ℕ, (∃ e : ℕ, D=2^e) → 2 ≤ D → Odd M → Nat.Coprime 3 M →
       M ≤ 8*D-3 → 2*(3*D*M)^2 ≤ n → n ≤ (3*D*M)*((8*D-3)*M) →
       ¬ IsSquare (8*(n : ZMod M)+1)) :
    (∃ W R J : ℕ, 8*n+1=W^2*R ∧ Squarefree R ∧
    (W=1 ∨ W.Prime ∧ 52*G < W^2 ∧ W < 34*G ∧ R ≤ 709*G) ∧
    R%8=1 ∧ 3 ∣ R ∧ ¬9 ∣ R ∧ (R%5=2 ∨ R%5=3) ∧
    (∀ M : ℕ, 1 < M → M.Coprime 30 → M ≤ 127 →
      ∀ z : ZMod M, (R : ZMod M)=z*z →
      (M ≤ 23 → z=0) ∧
      (k ≤ 29*G → M ∉ [13,53]) ∧ (29*G ≤ k → M ∉ [7,29,59,113])) ∧
    40 ≤ J ∧ J ≤ 47 ∧ 2*(J*G)^2 ≤ n ∧ n ≤ 2*((J+1)*G)^2 ∧
    ∀ M b : ℕ, Odd M → Nat.Coprime 3 M → 7*(J+1)*2^b ≤ 24*M →
      3*M ≤ J*2^b → (M^2 ≤ 80*G ∨ (W≠1 ∧ 9*M^2 ≤ R) ∨ 6*M^4 ≤ R) →
      ¬ IsSquare (R : ZMod M)) := by
  obtain ⟨W,R,eq,sq,caseW⟩ : ∃ W R : ℕ, 8*n+1=W^2*R ∧ Squarefree R ∧
      (W=1 ∨ W.Prime ∧ 52*G < W^2 ∧ W < 34*G ∧ R ≤ 709*G) := by
    by_cases h : ∃ w : ℕ, 2≤w ∧ w^2 ∣ 8*n+1
    · obtain ⟨w,l,d⟩ := h
      obtain ⟨p,u,v,r,e,_,b,s⟩ := dis.2 w l d
      exact ⟨w,r,e,s,Or.inr ⟨p,u,v,b⟩⟩
    · refine ⟨1,8*n+1,by simp,?_,Or.inl rfl⟩
      intro w dw
      have pos := Nat.pos_of_dvd_of_pos dw (by omega)
      by_cases one : w=1
      · exact one.symm ▸ isUnit_one
      have pw := Nat.pos_of_mul_pos_left pos
      exact (h ⟨w,by omega,by rwa [pow_two]⟩).elim
  have cop : ∀ M : ℕ, M≤127 → 0 < M → Nat.Coprime W M := by
    intro M sm po
    rcases caseW with a|⟨p,lo,_⟩
    · simp [a]
    apply p.coprime_iff_not_dvd.mpr
    intro d
    have small := (Nat.le_of_dvd po d).trans sm
    have := Nat.pow_le_pow_left small 2
    norm_num at this
    omega
  obtain ⟨J,lj,uj,lo,hi,miss⟩ := field_window hg lg nb eq ob
  refine ⟨W,R,J,eq,sq,caseW,?_,?_,?_,?_,?_,lj,uj,lo,hi,?_⟩
  · have odd : W%2=1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (cop 2 (by decide) (by decide)))
    have s : W^2%8=1 := by
      have tab : ∀ i : Fin 8, i.val%2=1 → i.val^2%8=1 := by decide
      rw [Nat.pow_mod]
      exact tab ⟨W%8,Nat.mod_lt _ (by decide)⟩ (by change W%8%2=1; omega)
    have a := congrArg (fun z : ℕ => z%8) eq
    change (8*n+1)%8=(W^2*R)%8 at a
    rw [Nat.mul_mod,s,one_mul,Nat.mod_mod] at a
    omega
  · apply ((cop 3 (by decide) (by decide)).symm.pow_right 2).dvd_of_dvd_mul_left
    rw [←eq]
    omega
  · intro d
    have : 9 ∣ 8*n+1 := by rw [eq]; exact dvd_mul_of_dvd_right d _
    omega
  · have t : ∀ w r : Fin 5, ((w.val^2*r.val)%5=2 ∨ (w.val^2*r.val)%5=3) →
        r.val=2 ∨ r.val=3 := by decide
    apply t ⟨W%5,Nat.mod_lt _ (by decide)⟩ ⟨R%5,Nat.mod_lt _ (by decide)⟩
    have a : (W%5)^2*(R%5)%5=(8*n+1)%5 := by
      rw [eq,Nat.mul_mod (W^2),Nat.pow_mod,Nat.mul_mod ((W%5)^2),Nat.mod_mod]
    rw [←a] at mod5
    exact mod5
  · intro M hm cp sm z hz
    have e := congrArg (Nat.cast : ℕ → ZMod M) eq
    push_cast at e
    have h : 8*(n : ZMod M)+1=(W*z)*(W*z) := by rw [e,hz]; ring
    obtain ⟨f,g⟩ := test M hm cp sm _ h
    refine ⟨fun l => ?_,g⟩
    have u : IsUnit (W : ZMod M) := (ZMod.unitOfCoprime W (cop M sm (by omega))).isUnit
    apply u.mul_right_inj.mp
    rw [mul_zero]
    exact (f l).1
  · intro M b mo cp l u size
    apply miss M b mo cp l u
    rcases size with a|⟨ne,a⟩|a
    · exact a
    · have h := (caseW.resolve_left ne).2.2.2
      omega
    · have rw' : R ≤ 8*n+1 := Nat.le_of_dvd (by omega) (by rw [eq]; exact Nat.dvd_mul_left _ _)
      by_contra! gt
      nlinarith only [rw',nb.2,a,Nat.pow_le_pow_left gt.le 2,lg,Nat.mul_le_mul_left G lg]

theorem signature :
  ∀ (G k p q r s t w : ℕ), (∃ e : ℕ, G = 2^e) → 1024 ≤ G →
    24*G < k → k < 32*G → p.Prime → 64*G < p → 2*p < 4*k+32*G-1 →
    q.Prime → q+32*G+1=2*p+4*k →
    r.Prime → r+4*k+16*G=4*p+1 →
    w.Prime → w+12*k+72*G=8*p+3 →
    s+16*G+1=4*p+4*k → t+144*G+3=4*p+12*k →
    ((∃ v : ℕ, v+28*k+196*G=16*p+7 ∧ 4*G < v ∧ v.Prime) ∨
      (16*p+7 ≤ 28*k+196*G ∧ 28*G ≤ k ∧ ∃ y : ℕ, y+392*G+7=8*p+28*k ∧ y.Prime)) →
    (60*k+450*G < 32*p+15 →
      ∃ z : ℕ, z+60*k+450*G=32*p+15 ∧ 2*G < z ∧ z.Prime) →
    (∃ b : ℕ, b.Prime ∧ s=3*b ∧ 64*G-3 < b) →
    (26*G ≤ k → ∃ y : ℕ, y+72*G+3=8*p+12*k ∧ y.Prime) →
    (∃ u : ℕ, 3*u+4*k+8*G=8*p+1 ∧ u.Prime) →
    (∃ v : ℕ, 3*v+200*G+5=8*p+20*k ∧ v.Prime) →
    (let n := k*(2*k-1)+32*G*p
     (n%3=1 ∧ n%9 ≠ 1) ∧
     (∀ D M : ℕ, (∃ e : ℕ, D=2^e) → 2 ≤ D → Odd M → Nat.Coprime 3 M →
       M ≤ 8*D-3 → 2*(3*D*M)^2 ≤ n → n ≤ (3*D*M)*((8*D-3)*M) →
       ¬ IsSquare (8*(n : ZMod M)+1)) ∧
     (∀ ℓ : ℕ, ℓ.Prime → 3 < ℓ → 8*(n : ZMod ℓ)+1 ≠ 0 →
       IsSquare (8*(n : ZMod ℓ)+1) → G < sInf {N : ℕ | ∀ L : ℕ, L=39 ∨ L=43 →
        ∃ a b : ℕ, L*2^b < 3*ℓ^a ∧ 3*ℓ^a < (L+1)*2^b ∧ 16*2^b*ℓ^a ≤ N}) ∧
     (IsSquare (8*(n : ZMod 7)+1) →
       8*(n : ZMod 7)+1=0 ∧ k < 26*G ∧ 4*(k : ZMod 7)=104*G+1) ∧
     (IsSquare (8*(n : ZMod 13)+1) →
       8*(n : ZMod 13)+1=0 ∧ 31*G < k ∧ 4*(k : ZMod 13)=92*G+1) ∧
     (IsSquare (8*(n : ZMod 17)+1) →
       8*(n : ZMod 17)+1=0 ∧ 4*(k : ZMod 17)=4*G+1)) →
    t.Prime →
    (let n := k*(2*k-1)+32*G*p
     (8*n+1)%5=2 ∨ (8*n+1)%5=3) →
    (∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)) ∨ (((∃ a : ℕ, a.Prime ∧ 16*G-3 < a ∧ 3*a+20*k+100*G=16*p+5) ∧
  (∃ b : ℕ, b.Prime ∧ 16*G-3 < b ∧ 3*b+4*G+1=16*p+4*k) ∧
  (∃ c : ℕ, c.Prime ∧ 16*G-3 < c ∧ 3*c+196*G+7=16*p+28*k) ∧
  (26*G≤k → ∃ d : ℕ, d.Prime ∧ 16*G-3 < d ∧ 3*d+676*G+13=16*p+52*k)) ∧ ∃ L : ℕ, 3*L+1+2*p=4*k+32*G ∧ (∀ i : ℕ, i%2=1 → 3*G*i ≤ k+16*G →
    ∃ v : ℕ, v+16*L+6*G*i^2+i=4*(k+16*G)*i ∧ 8*G-3 < v ∧
     (v.Prime ∨ ((i=7 ∨ i=11 ∨ i=13) ∧ i ∣ L ∧
        ∃ b : ℕ, v=i*b ∧ b.Prime ∧ (8*G-3)*i < b))) ∧
       (let n := k*(2*k-1)+32*G*p
        ((∀ M : ℕ, 2 ≤ M → M^2 ≤ 52*G → ¬ M^2 ∣ 8*n+1) ∧
    ∀ M : ℕ, 2 ≤ M → M^2 ∣ 8*n+1 →
      M.Prime ∧ 52*G < M^2 ∧ M < 34*G ∧
        ∃ R : ℕ, 8*n+1 = M^2*R ∧ 3 ∣ R ∧ R ≤ 709*G ∧ Squarefree R) ∧ (∀ M : ℕ, 1 < M → M.Coprime 30 → M ≤ 127 →
    ∀ z : ZMod M, 8*(n : ZMod M)+1=z*z →
    (M ≤ 23 → z=0 ∧ 4*((k+16*G : ℕ) : ZMod M)=1 ∧ M ∣ L) ∧
    (k ≤ 29*G → M ∉ [13,53]) ∧ (29*G ≤ k → M ∉ [7,29,59,113])) ∧ (∃ W R J : ℕ, 8*n+1=W^2*R ∧ Squarefree R ∧
    (W=1 ∨ W.Prime ∧ 52*G < W^2 ∧ W < 34*G ∧ R ≤ 709*G) ∧
    R%8=1 ∧ 3 ∣ R ∧ ¬9 ∣ R ∧ (R%5=2 ∨ R%5=3) ∧
    (∀ M : ℕ, 1 < M → M.Coprime 30 → M ≤ 127 →
      ∀ z : ZMod M, (R : ZMod M)=z*z →
      (M ≤ 23 → z=0) ∧
      (k ≤ 29*G → M ∉ [13,53]) ∧ (29*G ≤ k → M ∉ [7,29,59,113])) ∧
    40 ≤ J ∧ J ≤ 47 ∧ 2*(J*G)^2 ≤ n ∧ n ≤ 2*((J+1)*G)^2 ∧
    ∀ M b : ℕ, Odd M → Nat.Coprime 3 M → 7*(J+1)*2^b ≤ 24*M →
      3*M ≤ J*2^b → (M^2 ≤ 80*G ∨ (W≠1 ∧ 9*M^2 ≤ R) ∨ 6*M^4 ≤ R) →
      ¬ IsSquare (R : ZMod M)))) := by
  intro G k p q r s t w hg lg lk uk hp lp up hq eq _hr _er _hw _ew es _et _hv _hz hs _hy hu _u2 rest _ht disc
  by_cases done : ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)
  · exact Or.inl done
  obtain ⟨b,_,eb,_⟩ := hs
  have ff := four hg lg lk uk lp up es eb rfl rest.1 disc done
  refine Or.inr ⟨ff,?_⟩
  let L := b+16*G-2*p
  have eL : 3*L+1+2*p=4*k+32*G := by
    unfold L
    clear * - es eb up
    omega
  obtain ⟨a,ha,_,ea⟩ := ff.1
  obtain ⟨u,eu,pu⟩ := hu
  refine ⟨L,eL,rows hg lg lk uk hp lp up hq eq eL ha ea pu eu rfl rest.1 disc
    rest.2.2.2.1 rest.2.2.2.2.1 done,?_⟩
  let n := k*(2*k-1)+32*G*p
  have nb : 2*(40*G)^2 ≤ n ∧ n ≤ 4608*G^2 := by
    clear * - lk uk lp up lg n
    unfold n
    constructor
    · nlinarith only [Nat.mul_le_mul (show 24*G≤k by omega) (show 48*G ≤ 2*k-1 by omega),
        Nat.mul_le_mul_left (32*G) lp.le]
    · nlinarith only [Nat.mul_le_mul uk.le (show 2*k-1 ≤ 64*G by omega),
        Nat.mul_le_mul_left (32*G) (show p≤80*G by omega)]
  have diff : (k+16*G)*(2*(k+16*G)-1)=n+48*G*L := by
    unfold n
    nlinarith only [hex_poly k,hex_poly (k+16*G),congrArg (fun z : ℕ => 16*G*z) eL]
  have ds := disc_shape lg nb.2 rest.1.1 rest.1.2 (exclude_square hg lg diff nb rest.1.2 done)
  have ts := check_roots hg lg lk uk lp eL rfl done
  exact ⟨ds,ts,remove_square hg lg nb rest.1 disc ds ts rest.2.1⟩

set_option maxHeartbeats 600000 in
lemma small_grid {G k p n L : ℕ} (small : H1) (hg : ∃ e : ℕ, G=2^e)
    (lg : 1024 ≤ G) (uk : k < 32*G) (hp : p.Prime) (lp : 64*G < p)
    (eL : 3*L+1+2*p=4*k+32*G) (en : n=k*(2*k-1)+32*G*p)
    (mod3 : n%3=1 ∧ n%9≠1) (mod5 : (8*n+1)%5=2 ∨ (8*n+1)%5=3)
    (ts : (∀ M : ℕ, 1 < M → M.Coprime 30 → M ≤ 127 →
    ∀ z : ZMod M, 8*(n : ZMod M)+1=z*z →
    (M ≤ 23 → z=0 ∧ 4*((k+16*G : ℕ) : ZMod M)=1 ∧ M ∣ L) ∧
    (k ≤ 29*G → M ∉ [13,53]) ∧ (29*G ≤ k → M ∉ [7,29,59,113])))
    (ob : ∀ D M : ℕ, (∃ e : ℕ, D=2^e) → 2 ≤ D → Odd M → Nat.Coprime 3 M →
       M ≤ 8*D-3 → 2*(3*D*M)^2 ≤ n → n ≤ (3*D*M)*((8*D-3)*M) →
       ¬ IsSquare (8*(n : ZMod M)+1)) : 4096 ≤ G := by
  by_contra! little
  have size : G=1024 ∨ G=2048 := by
    obtain ⟨e,he⟩ := hg
    have lo : 10 ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (by rw [←he]; exact lg)
    have hi : e < 12 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (by rw [←he]; exact little)
    rcases (by omega : e=10 ∨ e=11) with h|h <;> rw [h] at he <;> omega
  let Y := 4*(k+16*G)-1
  have ey : Y+1=4*(k+16*G) := by unfold Y; omega
  have f : Y^2=8*n+1+384*G*L := by
    nlinarith only [en,hex_poly k,ey,congrArg (fun t : ℕ => t^2) ey,
      congrArg (fun t : ℕ => 128*G*t) eL]
  have y0 : Y%3=0 := by
    have a : Y^2%3=0 := by
      rw [f,show 384*G*L=3*(128*G*L) by ring]
      omega
    rw [Nat.pow_mod] at a
    rcases (by omega : Y%3=0 ∨ Y%3=1 ∨ Y%3=2) with h|h|h
    · exact h
    all_goals rw [h] at a; norm_num at a
  have lm : L%3 ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := Nat.dvd_of_mod_eq_zero y0
    obtain ⟨l,hl⟩ := Nat.dvd_of_mod_eq_zero h
    rw [hi,hl,show (3*i)^2=9*i^2 by ring, show 384*G*(3*l)=9*(128*G*l) by ring] at f
    clear * - mod3 f
    omega
  have po : p%2=1 := hp.eq_two_or_odd.resolve_left (by clear * - lg lp; omega)
  let x := L/4
  let j := (32*G-k)/3
  have ex : L=4*x+3 := by unfold x; clear * - po eL; omega
  have ej : k+3*j+2=32*G := by unfold j; clear * - y0 ey uk; omega
  have yy : 192*G-9-12*j=Y := by clear * - ej ey; omega
  have as_root {M y : ℕ} (a : (8*n+1)%M=y^2%M) :
      8*(n : ZMod M)+1=(y : ZMod M)*y := by
    have e := (ZMod.natCast_eq_natCast_iff (8*n+1) (y^2) M).mpr a
    push_cast at e
    rw [e,pow_two]
  refine small G x j n size (by clear * - ex lm; omega) (by clear * - ej ex eL lp; omega) (by rw [yy,←ex]; exact f) mod5 ?_ ?_
  · intro M hm top cp y yl yu e
    have hz := ((ts M hm cp (by clear * - top; omega) y (as_root e)).1 top).1
    have t := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt yu,ZMod.val_zero] at t
    exact yl.ne' t
  · intro D M hd dp mo cp sm lo hi y _ e
    exact ob D M hd dp mo cp sm lo hi ⟨y,as_root e⟩

lemma core_one {G n k : ℕ} (estimate : H2) (lg : 4096 ≤ G)
    (rad : (∃ W R J : ℕ, 8*n+1=W^2*R ∧ Squarefree R ∧
    (W=1 ∨ W.Prime ∧ 52*G < W^2 ∧ W < 34*G ∧ R ≤ 709*G) ∧
    R%8=1 ∧ 3 ∣ R ∧ ¬9 ∣ R ∧ (R%5=2 ∨ R%5=3) ∧
    (∀ M : ℕ, 1 < M → M.Coprime 30 → M ≤ 127 →
      ∀ z : ZMod M, (R : ZMod M)=z*z →
      (M ≤ 23 → z=0) ∧
      (k ≤ 29*G → M ∉ [13,53]) ∧ (29*G ≤ k → M ∉ [7,29,59,113])) ∧
    40 ≤ J ∧ J ≤ 47 ∧ 2*(J*G)^2 ≤ n ∧ n ≤ 2*((J+1)*G)^2 ∧
    ∀ M b : ℕ, Odd M → Nat.Coprime 3 M → 7*(J+1)*2^b ≤ 24*M →
      3*M ≤ J*2^b → (M^2 ≤ 80*G ∨ (W≠1 ∧ 9*M^2 ≤ R) ∨ 6*M^4 ≤ R) →
      ¬ IsSquare (R : ZMod M))) : Squarefree (8*n+1) := by
  obtain ⟨W,R,J,eq,sq,_,r8,d3,r9,r5,local_test,lj,uj,_,_,miss⟩ := rad
  by_cases one : W=1
  · rw [eq,one,one_pow,one_mul]
    exact sq
  exfalso
  have ban : (∀ M ∈ ([13,53] : List ℕ), ¬ IsSquare (R : ZMod M)) ∨
      (∀ M ∈ ([7,29,59,113] : List ℕ), ¬ IsSquare (R : ZMod M)) := by
    rcases le_total k (29*G) with lo|hi
    · left
      rintro M hm ⟨z,hz⟩
      have key : 1 < M ∧ M.Coprime 30 ∧ M ≤ 127 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl|rfl <;> decide
      exact (local_test M key.1 key.2.1 key.2.2 z hz).2.1 lo hm
    · right
      rintro M hm ⟨z,hz⟩
      have key : 1 < M ∧ M.Coprime 30 ∧ M ≤ 127 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl|rfl|rfl|rfl <;> decide
      exact (local_test M key.1 key.2.1 key.2.2 z hz).2.2 hi hm
  obtain ⟨M,b,mo,cp,l,u,size,hit⟩ := estimate R sq r8 d3 r9 r5
    (fun m h c s z e => (local_test m h c (by omega) z e).1 s) ban J lj uj
  refine miss M b mo cp l u ?_ hit
  rcases size with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨one,h⟩)


theorem main : H1 → H2 → H3 → OMA.R_oeis_a373443_R2_H2_R1_H2_R1.H1 := by
  intro bounded estimate large G k p q r s t w hg lg lk uk hp lp up hq eq hr er hw ew es et
    hv hz hs hy hu u2 rest ht disc
  rcases signature G k p q r s t w hg lg lk uk hp lp up hq eq hr er hw ew es et
    hv hz hs hy hu u2 rest ht disc with done | ⟨ff,L,eL,rr,_,ts,rad⟩
  · exact done
  have big := small_grid bounded hg lg uk hp lp eL rfl rest.1 disc ts rest.2.1
  exact large G k p q r s t w L _ hg big lk uk hp lp up hq eq hr er hw ew es et
    hv hz hs hy hu u2 ht eL rfl (core_one estimate big rad) rest.1 disc ff rr ts rest.2.1

end OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H1_R1
