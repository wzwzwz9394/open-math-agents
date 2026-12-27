import OMAReductions.R_oeis_a373443_R2_H2_R1_H2_R1

-- Reduction oeis-a373443.R2.H2.R1.H2.R1.H2.R1 of step oeis-a373443.R2.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
# A373443. Restricting the square roots of the discriminant

Source: https://oeis.org/A373443
Somu and Tran's conjecture, formalized by @darealpandaboi. This continues
the reductions in #362135, #364121 and #366634. Credit to ddanila for
the discriminant tests, Ali Romman for the divisor argument and ordinarybob
for the earlier small-scale checks recorded in note 3139996.
Source: https://github.com/ddanila/lefttosolve/blob/main/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons

Write P(y) = y(2y−1), n = P(k)+32Gp and Δ = 8n+1. The simultaneous
ramification at 3 and 5 lets us work from a = k+16G, just beyond the
last admissible hexagonal number. If a representation fails, every
solution to P(y) = n modulo M agrees with a modulo M whenever
1 < M ≤ 113 and M is coprime to 30. We prove this by shifting back
from a and covering the residual quotient by sums of divisors.
Both signs of a root must therefore agree. A separate two-root
argument adds eleven moduli once G reaches 8192.

The three obligations separate a bounded congruence calculation, a
counting estimate without the original primality assumptions, and the
remaining large cases. For the last step we also derive a bound for
split primes at every power scale. Products with repetitions are
counted using unique factorization and lifting of nonzero roots.
-/

namespace OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a373443
open OMA.R_oeis_a373443_R2 (binary_cover)
open OMA.R_oeis_a373443_R2_H2_R1.Shift (join_disjoint prime_cover)
open OMA.R_oeis_a373443_R2_H2_R1_H2_R1.HexSieve (hex_poly hex_mono hex_congr lift_cover odd_root combine hensel_square)

/-- Exclude the bounded grid of discriminants for exponents 10 through 20. -/
def H1 : Prop :=
  ∀ G n Y x j : ℕ, (∃ e : ℕ, G=2^e) → 1024≤G → G<2097152 →
    Y+60*j=192*G-4*((33*G-5)%15+1)-1 →
    Y^2=8*n+1+1920*G*(4*x+3) → (4*x+3).Coprime 15 →
    x+j<(16*G+36)/30 → 60*x+150*j≤40*G+38 →
    ¬ IsSquare (8*(n : ZMod 7)+1) →
    (∀ M : ℕ, 1 < M → (M ≤ 113 ∨ 8192 ≤ G ∧ (M ∈ [163,167,173,179,181,223,227,229,233,281,331])) → M.Coprime 30 →
    ∀ y : ℕ, 0 < y → y < M → (8*n+1)%M ≠ y^2%M) → False

/-- Bound the number of small x for which Δ has a square root modulo x². -/
def H2 : Prop :=
  ∀ G k p : ℕ, (∃ e : ℕ, G=2^e) → 2097152≤G → 28*G≤k → k<32*G →
    64*G<p → 2*p<4*k+32*G-1 → (k+G)%15=4 → (p+G)%15=0 →
    let n := k*(2*k-1)+32*G*p
    (¬∃ v j : ℕ, IsPractical v ∧ n=v+j*(2*j-1)) →
    ∀ S : Finset ℕ, (∀ x∈S, (x.Coprime 30 ∧ IsSquare (8*(n : ZMod (x^2))+1)) ∧ 2*x^3≤27*G) → 2*S.card^4 ≤ 625*G

/-- Find a representation in the remaining range subject to all three restrictions. -/
def H3 : Prop :=
  ∀ (G k p q r s t w:ℕ), (∃ e:ℕ, G=2^e)→ 2097152≤G→
  k<32*G→ p.Prime→ 64*G<p→ 2*p<4*k+32*G-1→
  q.Prime→ q+32*G+1=2*p+4*k→
  r.Prime→ r+4*k+16*G=4*p+1→
  w.Prime→ w+12*k+72*G=8*p+3→
  s+16*G+1=4*p+4*k→ t+144*G+3=4*p+12*k→
  ((∃ v:ℕ, v+28*k+196*G=16*p+7∧4*G<v∧v.Prime)∨
  (16*p+7≤28*k+196*G∧28*G≤k∧∃ y:ℕ, y+392*G+7=8*p+28*k∧y.Prime))→
  (60*k+450*G<32*p+15→
  ∃ z:ℕ, z+60*k+450*G=32*p+15∧2*G<z∧z.Prime)→
  (∃ b:ℕ, b.Prime∧s=3*b∧64*G-3<b)→
  (∃ y:ℕ, y+72*G+3=8*p+12*k∧y.Prime)→
  (∃ u:ℕ, 3*u+4*k+8*G=8*p+1∧u.Prime)→
  (∃ v:ℕ, 3*v+200*G+5=8*p+20*k∧v.Prime)→
  (let n:=k*(2*k-1)+32*G*p
  (n%3=1∧n%9≠1)∧
  (∀ D M:ℕ, (∃ e:ℕ, D=2^e)→ 2≤D→ Odd M→ Nat.Coprime 3 M→
  M≤8*D-3→ 2*(3*D*M)^2≤n→ n≤(3*D*M)*((8*D-3)*M)→
  ¬ IsSquare (8*(n:ZMod M)+1))∧
  (∀ ℓ:ℕ, ℓ.Prime→ 3<ℓ→ 8*(n:ZMod ℓ)+1≠0→
  IsSquare (8*(n:ZMod ℓ)+1)→ G < sInf {N:ℕ | ∀ L:ℕ, L=39∨L=43→
  ∃ a b:ℕ, L*2^b<3*ℓ^a∧3*ℓ^a<(L+1)*2^b∧16*2^b*ℓ^a≤N})∧
  (IsSquare (8*(n:ZMod 7)+1)→
  8*(n:ZMod 7)+1=0∧k<26*G∧4*(k:ZMod 7)=104*G+1)∧
  (IsSquare (8*(n:ZMod 13)+1)→
  8*(n:ZMod 13)+1=0∧31*G<k∧4*(k:ZMod 13)=92*G+1)∧
  (IsSquare (8*(n:ZMod 17)+1)→
  8*(n:ZMod 17)+1=0∧4*(k:ZMod 17)=4*G+1))→
  (∃ c:ℕ, c.Prime∧t=5*c∧96*G-5<c)→ 28*G≤k→
  (let n:=k*(2*k-1)+32*G*p
  (8*n+1)%5=0∧(8*n+1)%25≠0)→
  (∃ u:ℕ, 15*u+196*G+7=16*p+28*k∧u.Prime)→
  (∃ v:ℕ, 5*v+8*G+1=8*p+4*k∧v.Prime)→
  (∃ z:ℕ, 15*z+4*k+2*G=32*p+1∧z.Prime)→
  let n:=k*(2*k-1)+32*G*p
  (∀ M:ℕ, 1<M→ M≤113→ M.Coprime 30→ ∀ y:ℕ, y*(2*y-1) ≡ n [MOD M]→ y ≡ k+16*G [MOD M])→
  (∀ M:ℕ, 1<M→ (M≤113∨8192≤G∧(M∈[163,167,173,179,181,223,227,229,233,281,331]))→ M.Coprime 30→
  ∀ y:ℕ, 0<y→ y<M→ (8*n+1)%M≠y^2%M)→
  (∀ S:Finset ℕ, (∀ x∈S, (x.Coprime 30∧IsSquare (8*(n:ZMod (x^2))+1))∧2*x^3≤27*G)→ 2*S.card^4≤625*G)→
  (∀ X m:ℕ, 2*(X^m)^3≤27*G→ ∀ S:Finset ℕ, (∀ p∈S, (p.Prime∧5<p∧8*(n:ZMod p)+1≠0∧IsSquare (8*(n:ZMod p)+1))∧p≤X)→ 2*(S.card^m)^4≤625*G*m.factorial^4)→
  ∃ a b:ℕ, IsPractical a∧n=a+b*(2*b-1)

namespace PrimeBranch

/-- Normalize the simultaneous 3- and 5-ramification. -/
theorem coordinates {G k p z : ℕ} (lg : 1024 ≤ G) (lp : 64*G < p)
    (hp : p.Prime) (uk : k < 32*G) (lk : 28*G ≤ k)
    (up : 2*p < 4*k+32*G-1) (ez : 15*z+4*k+2*G=32*p+1)
    (h3 : (k*(2*k-1)+32*G*p)%3=1)
    (h5 : (8*(k*(2*k-1)+32*G*p)+1)%5=0) :
    let d := (33*G-5)%15+1
    ∃ i j : ℕ, 80*G+7-2*d = p+30*i ∧ 32*G-d = k+15*j ∧
      j < i ∧ i < (16*G+36)/30 := by
  have e : (4*(k+G)-1)^2 + 120*G*z = 8*(k*(2*k-1)+32*G*p)+1 := by
    have a : 4*(k+G)-1+1=4*(k+G) := by omega
    have b : 2*k-1+1=2*k := by omega
    clear * - a b ez
    nlinarith only [congrArg (fun m : ℕ => m^2) a, congrArg (fun m : ℕ => 8*k*m) b,
      congrArg (fun m : ℕ => 8*G*m) ez, a]
  have s : (4*(k+G)-1)^2%15=0 := by clear * - e h3 h5; rw [mul_assoc 120] at e; omega
  have r : (4*(k+G)-1)%15=0 := by
    rw [Nat.pow_mod] at s
    have tab : ∀ x : Fin 15, x.val^2%15=0 → x.val=0 := by decide
    exact tab ⟨_, Nat.mod_lt _ (by decide)⟩ s
  have p2 : p%2 ≠ 0 := fun h =>
    (show 2 ≠ p by clear * - lg lp; omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.dvd_of_mod_eq_zero h))
  have k15 : (k+G)%15=4 := by clear * - r lg; omega
  have p15 : (p+G)%15=0 := by clear * - ez k15; omega
  intro d
  let i := (80*G+7-2*d-p)/30
  let j := (32*G-d-k)/15
  have kj : 32*G-d=k+15*j := by clear * - k15 uk lg d j; dsimp [d,j]; omega
  have pi : 80*G+7-2*d=p+30*i := by
    clear * - p15 p2 up kj lg d i
    dsimp [d,i] at *
    omega
  exact ⟨i,j,pi,kj,by clear * - pi kj up lg d; omega,by clear * - pi lp; omega⟩

end PrimeBranch

lemma cover15 {G e : ℕ} (hg : G = 2^e) (h : 16 ≤ G)
    (j : ℕ) (hj : j ≤ 48*G-24) :
    ∃ u ⊆ (15*G).divisors, ∑ d ∈ u, d = j := by
  have cov (i : ℕ) (hi : i ≤ 8*G-4) :
      ∃ r ⊆ (G*3).divisors, ∑ d ∈ r, d = i :=
    prime_cover ⟨e,hg⟩ Nat.prime_three (by decide) (by omega) i (by omega)
  let a := min (j/5) (8*G-4)
  have lo : 5*a ≤ j := by unfold a; omega
  obtain ⟨r,hr,er⟩ := cov (j-5*a) (by unfold a; omega)
  obtain ⟨s,hs,es⟩ := cov a (min_le_right _ _)
  have dis : Disjoint r (s.image (fun x => 5*x)) := by
    rw [disjoint_left]
    intro x hx hmem
    obtain ⟨y,_,rfl⟩ := mem_image.mp hmem
    have div : 5 ∣ G*3 :=
      (Nat.dvd_mul_right 5 y).trans (Nat.dvd_of_mem_divisors (hr hx))
    have prime : Nat.Prime 5 := by decide
    have dg : 5 ∣ G := (prime.dvd_mul.mp div).resolve_right (by decide)
    rw [hg] at dg
    exact (show ¬5 ∣ 2 by decide) (prime.dvd_of_dvd_pow dg)
  obtain ⟨u,hu,eu⟩ := join_disjoint (by omega : 0 < G*3) (by decide) hr hs dis
  rw [show G*3*5 = 15*G by ring] at hu
  exact ⟨u,hu,eu.trans (by rw [er,es,Nat.sub_add_cancel lo])⟩

theorem range {G k p c : ℕ} (lg : 1024 ≤ G) (lk : 28*G ≤ k) (uk : k < 32*G)
    (up : 2*p < 4*k+32*G-1) (ec : 5*c+144*G+3=4*p+12*k) (lc : 96*G-5<c) :
    let n := k*(2*k-1)+32*G*p
    2*(44*G-1)^2 ≤ n ∧ n ≤ 4608*G^2 := by
  dsimp only
  have a := hex_poly k
  have e : 44*G-1+1 = 44*G := by omega
  have p1 : 156*G ≤ p+3*k+4 := by omega
  have p2 : p ≤ 80*G := by omega
  constructor
  · nlinarith only [a, e, congrArg (fun x : ℕ => x^2) e, uk, lg,
      Nat.mul_le_mul_left (32*G) p1, Nat.mul_le_mul_left (16*G) lk, Nat.mul_le_mul lk lk, Nat.mul_le_mul_left k lk]
  · nlinarith only [a, Nat.mul_le_mul_left (32*G) p2, Nat.mul_le_mul uk.le uk.le, Nat.zero_le k]

/-- For any odd M coprime to 15 in this window, one square root suffices. -/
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

lemma miss_of_order {n B M L x u v : ℕ} {y : ZMod M}
    (mo : Odd M) (low : L ≤ u) (high : v < B*M)
    (eu : u ≡ x [MOD B]) (ev : v ≡ x [MOD B])
    (hu : 4*(u : ZMod M)-1=y) (hv : 4*(v : ZMod M)-1= -y)
    (hy : 8*(n : ZMod M)+1=y*y) (lt : u < v) : (  ∃ j t : ℕ, L ≤ j ∧ 0 < t ∧ j+B*t < B*M ∧ j ≡ x [MOD B] ∧
    4*(j : ZMod M) + 2*(B : ZMod M)*t = 1 ∧
    8*(n : ZMod M)+1 = (2*(B : ZMod M)*t)^2) := by
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' lt.le).mp (eu.trans ev.symm)
  have pt : 0 < t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt lt)
  have eq : v=u+B*t := by omega
  have e2 : IsUnit (2 : ZMod M) := by
    have co := Nat.coprime_two_left.mpr mo
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using (ZMod.unitOfCoprime 2 co).isUnit
  rw [eq] at hv
  push_cast at hv
  have center : 4*(u : ZMod M)+2*(B : ZMod M)*t=1 := by
    apply e2.mul_right_inj.mp
    linear_combination hu + hv
  refine ⟨u,t,low,pt,by omega,eu,center,?_⟩
  have sign : 2*(B : ZMod M)*t= -y := by linear_combination center - hu
  rw [hy,sign,sq,neg_mul_neg]

theorem gap {B n x M A L : ℕ} (pos : 0 < B) (mo : Odd M) (cp : Nat.Coprime B M)
    (hx : x*(2*x-1) ≡ n [MOD B]) (base : B ≤ A) (um : M ≤ A)
    (cov : ∀ m : ℕ, m < A → ∃ s ⊆ B.divisors, ∑ d ∈ s, d = m)
    (lo : 2*L^2 ≤ n) (hi : n ≤ B*M*(A*M))
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (nz : 8*(n : ZMod M)+1 ≠ 0)
    (sq : IsSquare (8*(n : ZMod M)+1)) : (  ∃ j t : ℕ, L ≤ j ∧ 0 < t ∧ j+B*t < B*M ∧ j ≡ x [MOD B] ∧
    4*(j : ZMod M) + 2*(B : ZMod M)*t = 1 ∧
    8*(n : ZMod M)+1 = (2*(B : ZMod M)*t)^2) := by
  obtain ⟨y,hy⟩ := sq
  have yn : 8*(n : ZMod M)+1= -y * -y := by rw [neg_mul_neg,hy]
  obtain ⟨u,ub,eu,hu,v₁⟩ := crt_sign pos mo cp hx y hy
  obtain ⟨v,vb,ev,hv,v₂⟩ := crt_sign pos mo cp hx (-y) yn
  have lower := no_small pos mo.pos base um cov lo hi fail (j := u) v₁
  have lower' := no_small pos mo.pos base um cov lo hi fail (j := v) v₂
  rcases lt_trichotomy u v with lt|eq|gt
  · exact miss_of_order mo lower vb eu ev hu hv hy lt
  · have co := Nat.coprime_two_left.mpr mo
    have e2 : IsUnit (2 : ZMod M) := by
      simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using (ZMod.unitOfCoprime 2 co).isUnit
    subst v
    have z : y=0 := by
      apply e2.mul_right_inj.mp
      linear_combination hv - hu
    exact (nz (by rw [hy,z,zero_mul])).elim
  · exact miss_of_order mo lower' ub ev eu hv (by rw [neg_neg,hu]) yn gt

/-- Every sum below the indicated capacity can be built from divisors of mD. -/

lemma coverage {m D : ℕ} (key : m=3 ∨ m=5 ∨ m=15)
    (hd : ∃ e : ℕ, D=2^e) (hD : 16 ≤ D) :
    m*D ≤ (if m=3 then 8 else if m=5 then 12 else 48) * D - ((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1) ∧
    ∀ j : ℕ, j < (if m=3 then 8 else if m=5 then 12 else 48) * D - ((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1) →
      ∃ s ⊆ (m*D).divisors, ∑ d ∈ s, d = j := by
  rcases key with rfl | rfl | rfl
  · change 3*D ≤ 8*D-3 ∧ ∀ j : ℕ, j < 8*D-3 → _
    refine ⟨by omega,?_⟩
    intro j hj
    rw [mul_comm 3 D]
    exact prime_cover hd Nat.prime_three (by decide) (by omega) j (by omega)
  · change 5*D ≤ 12*D-5 ∧ ∀ j : ℕ, j < 12*D-5 → _
    refine ⟨by omega,?_⟩
    intro j hj
    rw [mul_comm 5 D]
    exact prime_cover hd (by decide : Nat.Prime 5) (by decide) (by omega) j (by omega)
  · change 15*D ≤ 48*D-23 ∧ ∀ j : ℕ, j < 48*D-23 → _
    refine ⟨by omega,?_⟩
    intro j hj
    obtain ⟨e,he⟩ := hd
    exact cover15 he (by omega) j (by omega)

lemma seed {m D n k : ℕ} (key : m=3 ∨ m=5 ∨ m=15)
    (hd : ∃ e : ℕ, D=2^e) (hk : k*(2*k-1) ≡ n [MOD D])
    (h3 : n%3=1) (h5 : (8*n+1)%5=0) :
    ∃ x : ℕ, x*(2*x-1) ≡ n [MOD m*D] := by
  obtain ⟨e,rfl⟩ := hd
  have cp : Nat.Coprime m 2 := by rcases key with rfl|rfl|rfl <;> decide
  obtain ⟨x,ex,fx⟩ := Nat.chineseRemainder (cp.pow_right e) 4 k
  have h15 : 4*(2*4-1) ≡ n [MOD 15] := by
    change 13 = n%15
    clear * - h3 h5
    omega
  have h : m ∣ 15 := by rcases key with rfl|rfl|rfl <;> decide
  exact ⟨x,(Nat.modEq_and_modEq_iff_modEq_mul (cp.pow_right e)).mp
    ⟨(hex_congr ex).trans (h15.of_dvd h),(hex_congr fx).trans hk⟩⟩

lemma grow {a c d G : ℕ} (lg : 8192 ≤ G) (test : a*8192+c ≤ d*8192) :
    a*G+c ≤ d*G := by
  have le : a ≤ d := by omega
  have er : G-8192+8192 = G := by omega
  nlinarith only [test,Nat.mul_le_mul_right (G-8192) le,congrArg (a * ·) er,congrArg (d * ·) er]

lemma upper {m M b R D G : ℕ} (lg : 8192 ≤ G) (eq : G=2^b*D)
    (test : R*(2^b)^2*8192 + (m*M^2*((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1))*2^b ≤ (m*M^2*(if m=3 then 8 else if m=5 then 12 else 48))*8192)
    (ma : M+((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1) ≤ (if m=3 then 8 else if m=5 then 12 else 48)*D) :
    R*G^2 ≤ m*D*M*(((if m=3 then 8 else if m=5 then 12 else 48)*D-((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1))*M) := by
  have a := grow lg test
  rw [eq] at a ⊢
  have bnd : R*(2^b)^2*D + m*M^2*((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1) ≤ m*M^2*(if m=3 then 8 else if m=5 then 12 else 48)*D := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^b)
    nlinarith only [a]
  have e : (if m=3 then 8 else if m=5 then 12 else 48)*D-((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1)+((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1)=(if m=3 then 8 else if m=5 then 12 else 48)*D := by omega
  nlinarith only [Nat.mul_le_mul_right D bnd,congrArg (fun x : ℕ => m*M^2*D*x) e]

theorem force {G n k p M m b α R : ℕ} (lg : 8192 ≤ G) (hg : ∃ e : ℕ, G=2^e)
    (en : n=k*(2*k-1)+32*G*p)
    (low : 2*(α*G-(if α=44 then 1 else 0))^2 ≤ n)
    (high : n ≤ R*G^2)
    (h3 : n%3=1) (h5 : (8*n+1)%5=0)
    (fail : ¬∃ a x : ℕ, IsPractical a ∧ n=a+x*(2*x-1))
    (test :
      (m=3 ∨ m=5 ∨ m=15) ∧ M%2=1 ∧ Nat.Coprime (2*m) M ∧
      32*2^b ≤ 8192 ∧ (M+((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1))*2^b ≤ (if m=3 then 8 else if m=5 then 12 else 48) * 8192 ∧
      m*(M-1) + (if α=44 then 1 else 0) ≤ α*2^b ∧
      R*(2^b)^2*8192 + (m*M^2*((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1))*2^b ≤ (m*M^2*(if m=3 then 8 else if m=5 then 12 else 48))*8192)
    (nz : 8*(n : ZMod M)+1 ≠ 0)
    (sq : IsSquare (8*(n : ZMod M)+1)) : False := by
  obtain ⟨key,o,c,d,a,l,u⟩ := test
  obtain ⟨e,he⟩ := hg
  have mo := Nat.odd_iff.mpr o
  have hb : 0 < (2:ℕ)^b := by positivity
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^b ≤ 2^e by clear * - he d lg; omega)
  let D := 2^(e-b)
  have hd : ∃ j : ℕ, D=2^j := ⟨_,rfl⟩
  have eq : G=2^b*D := by rw [he,←pow_add,Nat.add_sub_of_le le]
  have bd := d.trans lg
  have am := a.trans (Nat.mul_le_mul_left ((if m=3 then 8 else if m=5 then 12 else 48)) lg)
  rw [eq] at bd am
  have ld : 32 ≤ D := Nat.le_of_mul_le_mul_right (by rwa [mul_comm D]) hb
  have ma : M+((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1) ≤ (if m=3 then 8 else if m=5 then 12 else 48)*D := Nat.le_of_mul_le_mul_right (by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using am) hb
  have hk : k*(2*k-1) ≡ n [MOD D] := by
    rw [en,eq,show 32*(2^b*D)*p = (32*2^b*p)*D by ring]
    simp [Nat.ModEq, Nat.add_mul_mod_self_right]
  obtain ⟨x,hx⟩ := seed key hd hk h3 h5
  have cp := (Nat.coprime_mul_iff_left.mp c).2.mul_left
    ((Nat.coprime_two_left.mpr mo).pow_left (e-b))
  obtain ⟨base,cov⟩ := coverage key hd (by omega)
  obtain ⟨j,t,jl,pt,ju,_⟩ := gap (Nat.mul_pos (show 0 < m by omega) (show 0 < D by omega)) mo cp hx base
    (by omega : M ≤ (if m=3 then 8 else if m=5 then 12 else 48)*D-((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1)) cov low (high.trans (upper lg eq u ma)) fail nz sq
  let δ : ℕ := if α=44 then 1 else 0
  have Mpos := mo.pos
  have sub : M-1+1=M := by omega
  have bound : m*D*(M-1)+δ ≤ α*G := by
    rw [eq]
    change m*(M-1)+δ ≤ α*2^b at l
    nlinarith only [Nat.mul_le_mul_right D l,Nat.le_mul_of_pos_right δ (show 0 < D by omega)]
  have tt : m*D ≤ m*D*t := Nat.le_mul_of_pos_right _ pt
  have um : m*D*(M-1)+m*D=m*D*M := by rw [←mul_add_one,sub]
  change α*G-δ ≤ j at jl
  omega

/-- A single multiplier and exponent work on both sides of n = 4050 G². -/
lemma additional_moduli :
    ∀ M ∈ ([163,167,173,179,181,223,227,229,233,281,331] : List ℕ),
      ∃ m b : ℕ, m ≤ 15 ∧ b ≤ 7 ∧
      (∀ α R : ℕ, (α=44 ∧ R=4050 ∨ α=45 ∧ R=4608) →
      (m=3 ∨ m=5 ∨ m=15) ∧ M%2=1 ∧ Nat.Coprime (2*m) M ∧
      32*2^b ≤ 8192 ∧ (M+((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1))*2^b ≤ (if m=3 then 8 else if m=5 then 12 else 48) * 8192 ∧
      m*(M-1) + (if α=44 then 1 else 0) ≤ α*2^b ∧
      R*(2^b)^2*8192 + (m*M^2*((if m=3 then 8 else if m=5 then 12 else 48) / 2 - 1))*2^b ≤ (m*M^2*(if m=3 then 8 else if m=5 then 12 else 48))*8192) := by
  intro M h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨15,6,by decide,by decide,?_⟩
    rintro α R (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · refine ⟨15,6,by decide,by decide,?_⟩
    rintro α R (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · refine ⟨15,6,by decide,by decide,?_⟩
    rintro α R (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · refine ⟨15,6,by decide,by decide,?_⟩
    rintro α R (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · refine ⟨15,6,by decide,by decide,?_⟩
    rintro α R (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · refine ⟨3,4,by decide,by decide,?_⟩
    rintro α R (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · refine ⟨3,4,by decide,by decide,?_⟩
    rintro α R (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · refine ⟨3,4,by decide,by decide,?_⟩
    rintro α R (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · refine ⟨3,4,by decide,by decide,?_⟩
    rintro α R (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · refine ⟨5,5,by decide,by decide,?_⟩
    rintro α R (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · refine ⟨15,7,by decide,by decide,?_⟩
    rintro α R (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

theorem both_ranges {G n k p : ℕ} (lg : 8192 ≤ G) (hg : ∃ e : ℕ, G=2^e)
    (en : n=k*(2*k-1)+32*G*p)
    (nb : 2*(44*G-1)^2 ≤ n ∧ n ≤ 4608*G^2)
    (h3 : n%3=1) (h5 : (8*n+1)%5=0)
    (fail : ¬∃ a x : ℕ, IsPractical a ∧ n=a+x*(2*x-1)) :
    ∀ M ∈ ([163,167,173,179,181,223,227,229,233,281,331] : List ℕ), IsSquare (8*(n : ZMod M)+1) → 8*(n : ZMod M)+1=0 := by
  intro M mem sq
  by_contra nz
  obtain ⟨m,b,_,_,tests⟩ := additional_moduli M mem
  rcases le_total n (4050*G^2) with l|u
  · exact force lg hg en (α := 44) nb.1 l h3 h5 fail (tests 44 4050 (Or.inl ⟨rfl,rfl⟩)) nz sq
  · have u' : 2*(45*G)^2 ≤ n := by nlinarith only [u]
    exact force lg hg en (α := 45) u' nb.2 h3 h5 fail (tests 45 4608 (Or.inr ⟨rfl,rfl⟩)) nz sq

theorem inside_step {a y x n D F B b M A C r : ℕ}
    (ey : y+D*x ≡ a [MOD M]) (lo : 44*F*D ≤ a) (hi : a ≤ 48*F*D)
    (small : ∀ j : ℕ, j+3*F*D ≤ a → j*(2*j-1) < n) (large : n ≤ a*(2*a-1))
    (eB : B=b*D) (pos : 0 < B) (hm : 0 < M) (cop : Nat.Coprime B M)
    (ha : a*(2*a-1) ≡ n [MOD B]) (hy : y*(2*y-1) ≡ n [MOD M])
    (base : B ≤ A) (um : M ≤ A) (ca : C*D ≤ A)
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
  exact fun i h => lift_cover pm pt bound (lift_cover pos hm um cov) i (h.trans_le lim)

lemma inside_cover {m D : ℕ} (key : m=1 ∨ m=3 ∨ m=5 ∨ m=15)
    (hd : ∃ e : ℕ, D=2^e) (hD : 16 ≤ D) :
    m*D ≤ (if m=1 then 2 else (if m=3 then 8 else if m=5 then 12 else 48)) * D - ((if m=1 then 2 else (if m=3 then 8 else if m=5 then 12 else 48)) / 2 - 1) ∧
    ∀ j : ℕ, j < (if m=1 then 2 else (if m=3 then 8 else if m=5 then 12 else 48)) * D - ((if m=1 then 2 else (if m=3 then 8 else if m=5 then 12 else 48)) / 2 - 1) →
      ∃ s ⊆ (m*D).divisors, ∑ d ∈ s, d = j := by
  rcases key with rfl|key
  · simp only [one_mul]
    obtain ⟨e,rfl⟩ := hd
    exact ⟨by norm_num, binary_cover e⟩
  · have hm : m ≠ 1 := by omega
    simpa only [if_neg hm] using coverage key hd hD

theorem shift_in {a x y n D M m h r : ℕ}
    (hd : ∃ e : ℕ, D=2^e) (d : 16 ≤ D)
    (ey : y+D*x ≡ a [MOD M]) (lo : 2816*D ≤ a) (hi : a ≤ 3072*D)
    (small : ∀ j : ℕ, j+192*D ≤ a → j*(2*j-1) < n) (large : n ≤ a*(2*a-1))
    (hm : 0 < M) (odd : Odd M) (um : M ≤ 8*D)
    (ha : a*(2*a-1) ≡ n [MOD 15360*D]) (hy : y*(2*y-1) ≡ n [MOD M])
    (route : let b := m*2^h; (m=1 ∨ m=3 ∨ m=5 ∨ m=15) ∧ b ∣ 15360 ∧ Nat.Coprime b M ∧ 8 ≤ b ∧ 192 ≤ b*r ∧ b*r % M = x%M ∧ b*r ≤ 2816 ∧ 2*r*(6144-b*r) ≤ ((if m=1 then 2 else (if m=3 then 8 else if m=5 then 12 else 48))*2^h-2)*M^2) :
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
  have ca : ((if m=1 then 2 else (if m=3 then 8 else if m=5 then 12 else 48))*2^h-2)*D ≤ (if m=1 then 2 else (if m=3 then 8 else if m=5 then 12 else 48))*(2^h*D)-((if m=1 then 2 else (if m=3 then 8 else if m=5 then 12 else 48)) / 2 - 1) := by
    have lb : ((if m=1 then 2 else (if m=3 then 8 else if m=5 then 12 else 48)) / 2 - 1) ≤ 2*D := by
      rcases key with rfl|rfl|rfl|rfl <;> norm_num <;> omega
    rw [Nat.sub_mul,mul_assoc]
    omega
  exact inside_step (F:=64) ey lo hi small large rfl pos hm cp'
    (ha.of_dvd (mul_dvd_mul dv (dvd_refl D))) hy base ((um.trans sz).trans base)
    ca cov pr inv len bound

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
lemma covers_all {M x : ℕ} (hm : 1 < M) (cp : M.Coprime 30) (small : M ≤ 113)
    (hx : 0 < x) (ux : x < M) : ∃ m h r, (let b := m*2^h; (m=1 ∨ m=3 ∨ m=5 ∨ m=15) ∧ b ∣ 15360 ∧ Nat.Coprime b M ∧ 8 ≤ b ∧ 192 ≤ b*r ∧ b*r % M = x%M ∧ b*r ≤ 2816 ∧ 2*r*(6144-b*r) ≤ ((if m=1 then 2 else (if m=3 then 8 else if m=5 then 12 else 48))*2^h-2)*M^2) := by
  -- For each modulus and each nonzero displacement x, the 16-bit entry at x
  -- gives the multiplier m, the binary exponent h, and the shift r. The
  -- following check verifies the divisibility, residue and size conditions.
  let chunks : List (ℕ × ℕ) := [
    (7,0x034f035f024f0163014f025f0000),
    (11,0x064f023f033f043f084f034f094f044f0a4f054f0000),
    (13,0x043f044f064f033f0a4f0263023f034f054f074f053f0b4f0000),
    (17,0x084f0653074f0663064f0b3f0a3f093f083f073f063f053f043f033f042f094f0000),
    (19,0x033f063f093f052f0f3f094f042f053f083f0b3f0e3f07530a4f043f073f0a3f0d3f103f0000),
    (23,0x093f123f082f0d3f163f083f113f062f0c3f153f073f103f042f0b3f143f063f072f07530a3f133f053f052f0000),
    (29,0x0e2f0e3f0d2f06530c2f0d3f0b2f0c530a2f0c3f092f0743082f0b3f072f1853062f0a3f052f0745042f093f103f173f1753083f0f3f0f2f0000),
    (31,0x102f103f112f0953122f113f071f042f0a3f052f1153062f0b3f072f1a53082f0c3f092f08430a2f0d3f0b2f0d530c2f0e3f0d2f16530e2f0f3f0f2f0000),
    (37,0x082f102f0b1f103f143f0b2f132f1b2f1043062f0e2f071f0f3f133f092f112f192f1053081f0c2f142f1c2f123f072f0f2f091f0b431d530a2f122f1a2f113f0a1f0d2f152f1d2f0000),
    (41,0x1c2f0f2f2b2f1e2f112f081f202f132f0c1f222f152f082f242f172f0a2f262f091f0c2f282f0d1f0e2f2a2f1d2f102f2c2f1f2f122f0a1f212f142f072f232f162f092f252f071f0b2f272f0b1f0d2f0000),
    (43,0x0a1f0a2f0f2f142f071f1e2f232f282f2d2f0e1f0c2f112f162f0b1f202f252f2a2f081f092f0e2f132f182f0f1f222f272f2c2f0c1f0b2f102f152f091f1f2f242f292f2e2f082f0d2f122f172f0d1f212f262f0000),
    (47,0x122f242f0e1f192f2b2f0e2f111f0e45152f272f0a2f091f2e2f112f232f0c1f182f2a2f0d2f0f1f1a43142f262f121f071f2d2f102f222f0a1f172f292f0c2f0d1f0d43132f252f101f1a2f2c2f0f2f212f081f162f282f0b2f0b1f0000),
    (49,0x282f0d1f162f0d2f081f2c2f232f1a2f112f101f0b43272f0b1f152f0c2f10432b2f131f192f102f0e1f1643262f091f142f0b2f1b432a2f111f182f0f2f0c1f2e2f252f071f132f141f1353292f0f1f172f0e2f0a1f2d2f242f1b2f122f121f0000),
    (53,0x0f2f071f2d2f0e1f162f151f0c430e2f1d2f2c2f0c1f152f131f18430d2f1c2f2b2f0a1f142f111f2443181f1b2f2a2f081f132f0f1f1853161f1a2f292f1143122f0d1f0e33141f192f282f1d43112f0b1f1343121f182f272f2943102f091f2e2f101f172f171f0000),
    (59,0x2b431b430b433643113316430c333143214311430d352c432e2f1f1f1d1f1b1f191f171f151f131f111f0f1f0d1f0b1f091f071f202f1f2f1e2f1d2f1c2f1b2f1a2f192f182f172f162f152f142f132f0d0f112f102f1e1f1c1f1a1f181f161f141f121f101f0e1f0c1f0a1f081f3043204310430000),
    (61,0x2f4321431343081f0a1f0c1f0e1f101f121f141f161f181f1a1f1c1f1e1f201f221f122f132f142f152f162f172f182f192f1a2f1b2f1c2f1d2f1e2f1f2f202f212f0e0f091f0b1f0d1f0f1f111f131f151f171f191f1b1f1d1f1f1f211f0b350d0f20431243083333430d331743123338432a431c430e430000),
    (67,0x1d1f1d2f141f0b330b1f0d0f12431f1f1e2f161f39430d1f110f2443211f1f2f181f10330f1f162f3643231f202f1a1f1a43111f172f100f251f212f1c1f1533131f182f0a1f271f222f1e1f1a51151f192f0c1f0f0f232f201f0d43171f1a2f0e1f2b1f242f221f1f43191f1b2f101f11350e0f241f31431b1f1c2f121f1543091f261f0000),
    (71,0x1a1f1a2f0e0f211f1c430e1f281f212f151f2f1f13431c1f1b2f120f231f1733101f0d0f222f171f311f26431e1f1c2f0b1f251f4135121f110f232f191f331f3943201f1d2f0d1f271f1c33141f2e1f242f1b1f0d33100f221f1e2f0f1f291f2143161f301f252f1d1f3b350a1f241f1f2f111f0f0f3443181f321f262f1f1f12330c1f261f202f131f130f0000),
    (73,0x111f221f331f222f0c1f1d1f130f18330e0f181f291f1d2f3843131f241f351f232f0e1f1f1f301f4335120f1a1f0d0f1e2f2743151f261f371f242f101f211f321f1d330b1f1c1f110f1f2f1643171f281f3d35252f121f231f341f22430d1f1e1f150f202f100f191f2a1f1333262f141f251f361f11430f1f201f311f212f140f1b1f0f0f1d43272f161f271f381f0000),
    (77,0x3b1f291f171f292f401f0f0f1c1f140f1f51331f211f0f1f252f381f261f141f28353d1f2b1f191f0e0f421f130f1e1f0c1f1f33351f231f111f262f3a1f281f161f29433f1f0d0f1b1f120f222f170f201f0e1f2443371f251f131f272f3c1f2a1f181f1743411f110f1d1f160f232f341f221f101f1243391f271f151f282f3e1f2c1f1a1f100f431f150f1f1f0d1f242f361f241f121f0000),
    (79,0x150f151f471f2a1f0d1f3f1f221f2a2f371f1a1f262f0f0f121f441f271f140f3c1f1f1f1543341f171f491f2c1f0f1f411f241f0e0f391f1c1f272f130f141f461f291f180f3e1f211f2a43361f191f4b1f0d0f111f431f261f120f3b1f1e1f282f170f161f481f2b1f0e1f401f231f2c35381f1b1f3a43110f131f451f281f160f3d1f201f292f351f181f4a1f2d1f101f421f251f100f3a1f1d1f0000),
    (83,0x2f1f160f3a1f161f451f211f501f2c1f100f1b0f131f421f1e1f4d1f291f581f150f101f3f1f1b1f4a1f261f551f0f0f1a0f3c1f181f471f231f521f2e1f140f391f151f441f201f4f1f2b1f0e0f190f121f411f1d1f4c1f281f571f130f0f1f3e1f1a1f491f251f541f0d0f180f3b1f171f461f221f511f2d1f120f381f141f431f1f1f4e1f2a1f591f170f111f401f1c1f4b1f271f561f110f0e1f3d1f191f481f241f0000),
    (89,0x561f531f501f4d1f4a1f471f441f411f3e1f1d0f170f110f321f2f1f2c1f291f261f231f201f1d1f1a1f171f141f111f1c0f160f100f1a355b1f581f551f521f4f1f4c1f491f461f431f401f3d1f1b0f150f0f0f311f2e1f2b1f281f251f221f1f1f1c1f191f161f131f200f1a0f140f0e0f5d1f5a1f571f541f511f4e1f4b1f481f451f421f3f1f1f0f190f130f0d0f301f2d1f2a1f271f241f211f1e1f1b1f181f151f121f1e0f180f120f1a435c1f0000),
    (91,0x24433235120f180f1e0f121f151f181f1b1f1e1f211f241f271f2a1f2d1f301f331f110f170f1d0f3f1f421f451f481f4b1f4e1f511f541f571f5a1f5d1f1d33100f160f1c0f111f141f171f1a1f1d1f201f231f261f291f2c1f2f1f321f0f0f150f1b0f210f411f441f471f4a1f4d1f501f531f561f591f5c1f30430e0f140f1a0f200f131f161f191f1c1f1f1f221f251f281f2b1f2e1f311f0d0f130f190f1f0f401f431f461f491f4c1f4f1f521f551f581f0000),
    (97,0x2a1f541f1d1f471f200f130f1c332d1f571f201f4a1f260f190f3833301f5a1f231f4d1f161f1f0f120f331f5d1f261f501f191f250f180f361f1733291f531f1c1f461f1e0f110f33332c1f561f1f1f491f240f170f1c352f1f591f221f4c1f151f1d0f100f321f5c1f251f4f1f181f230f160f351f2e33281f521f1b1f451f1c0f0f0f25432b1f551f1e1f481f220f150f33432e1f581f211f4b1f141f1b0f0e0f311f5b1f241f4e1f171f210f140f341f1635271f511f1a1f441f1a0f0d0f0000),
    (101,0x251f4a1f140f2f1f541f280f0d0f43331e1f210f1d33281f4d1f1a0f321f571f171f130f3043211f270f3a332b1f501f200f351f5a1f1a1f190f1833241f491f120f2e1f531f260f381f5d1f1d1f1f0f3533271f4c1f180f311f561f161f110f1333201f250f29432a1f4f1f1e0f341f591f191f170f3033231f481f100f2d1f521f240f371f5c1f1c1f1d0f1a35261f4b1f160f301f551f2a0f0f0f2b331f1f230f3543291f4e1f1c0f331f581f181f150f2443221f290f0e0f2c1f511f220f361f5b1f1b1f1b0f0000),
    (103,0x181f301f290f1133220f291f1b0f591f140f221f0d0f521f1c351b1f331f4b1f3143280f2c1f210f5c1f1a0f251f130f551f3b331e1f361f4e1f4c33171f2f1f270f2c51200f281f190f581f120f211f391f511f36331a1f321f4a1f4733260f2b1f1f0f5b1f180f241f110f541f20331d1f351f4d1f31332c0f2e1f250f42331e0f271f170f571f100f201f381f501f1b33191f311f2b0f2c33240f2a1f1d0f5a1f160f231f0f0f531f36431c1f341f4c1f16332a0f2d1f230f5d1f1c0f261f150f561f0e0f1f1f371f4f1f0000),
    (107,0x521f391f201f0e0f591f150f271f1c0f1a23230f2e1f2a0f33434e1f351f1c1f5433551f0d0f231f140f5c1f1b0f2a1f220f2e51290f311f300f4f33511f381f1f1f3d33581f130f261f1a0f2e43210f2d1f280f4a332f0f341f1b1f3833541f3b1f221f120f5b1f190f291f200f4533270f301f2e0f3333501f371f1e1f2133571f110f251f180f15231f0f2c1f260f2e332d0f331f1a1f1c33531f3a1f211f100f5a1f170f281f1e0f2933250f2f1f2c0f17334f1f361f1d1f3843561f0f0f241f160f5d1f1d0f2b1f240f12332b0f321f191f0000),
    (109,0x1d0f1d1f1b233a1f240f571f2f1f0e0f2b0f241f3443150f320f1123361f1c0f531f2b1f1f33230f201f2f510d0f2a0f5a1f321f140f310f271f1a331b0f1c1f5e33391f220f561f2e1f3e33290f231f1533130f300f5d1f351f1a0f521f2a1f3933210f1f1f10333c1f280f591f311f120f2f0f261f3433190f1b1f1623381f200f551f2d1f5833270f221f2f33110f2e0f5c1f341f180f511f291f53331f0f1e1f2a333b1f260f581f301f100f2d0f251f4e33170f1a1f2533371f1e0f541f2c1f3943250f211f49330f0f2c0f5b1f331f160f501f281f0000),
    (113,0x0f0f1e0f2d0f1e1f3d332d1f6c333c1f160f250f340f5a1f291f6733381f0e0f1d0f2c0f561f251f6233341f2033150f240f330f211f5d33301f1b330d0f1c0f2b0f1d1f5d1f2c1f16333b1f140f230f320f591f281f1133371f40331b0f2a0f551f241f1823331f3b33130f220f310f201f1f252f1f36333e1f1a0f290f1c1f5c1f2b1f31333a1f120f210f300f581f271f2c33361f5b33190f280f370f231f2733321f5633110f200f2f0f1f1f22332e1f51333d1f180f270f360f5b1f2a1f4c33391f100f1f0f2e0f571f261f1d23351f2051170f260f350f221f1323311f0000)]
  have inside_table : ∀ row ∈ chunks, ∀ x : Fin row.1, 0 < x.val →
      (let w := row.2 >>> (16*x.val) % 65536; let m := w%16; let h := w/16%16; let r := w/256; let b := m*2^h; (m=1 ∨ m=3 ∨ m=5 ∨ m=15) ∧ b ∣ 15360 ∧ Nat.Coprime b row.1 ∧ 8 ≤ b ∧ 192 ≤ b*r ∧ b*r % row.1 = x.val%row.1 ∧ b*r ≤ 2816 ∧ 2*r*(6144-b*r) ≤ ((if m=1 then 2 else (if m=3 then 8 else if m=5 then 12 else 48))*2^h-2)*row.1^2) := by
    unfold chunks
    decide +kernel
  have full : ∀ i : Fin 114, 1 < i.val → i.val.Coprime 30 →
      i.val ∈ chunks.map Prod.fst := by unfold chunks; decide +kernel
  obtain ⟨⟨M',w⟩,mem,eq⟩ := List.mem_map.mp (full ⟨M,by omega⟩ hm cp)
  change M'=M at eq
  subst M'
  have f := inside_table (M,w) mem ⟨x,ux⟩ hx
  exact ⟨_,_,_,f⟩

lemma force_root {n a D : ℕ} (hd : ∃ e : ℕ, D=2^e) (dp : 16 ≤ D)
    (lo : 2816*D ≤ a) (hi : a ≤ 3072*D)
    (small : ∀ j : ℕ, j+192*D ≤ a → j*(2*j-1) < n)
    (large : n ≤ a*(2*a-1)) (ha : a*(2*a-1) ≡ n [MOD 15360*D])
    (fail : ¬∃ v j : ℕ, IsPractical v ∧ n=v+j*(2*j-1)) :
    ∀ M : ℕ, 1 < M → M ≤ 113 → M.Coprime 30 → ∀ y : ℕ, y*(2*y-1) ≡ n [MOD M] → y ≡ a [MOD M] := by
  intro M hm sm cp y hy
  let _ : NeZero M := ⟨by omega⟩
  have mo := Nat.coprime_two_right.mp (cp.of_dvd_right (by decide : 2 ∣ 30))
  have cd : Nat.Coprime D M := by
    obtain ⟨e,he⟩ := hd
    rw [he]
    exact (Nat.coprime_two_left.mpr mo).pow_left _
  let u := ZMod.unitOfCoprime D cd
  let x := ((↑u⁻¹ : ZMod M)*(a-y)).val
  have ey : y+D*x ≡ a [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    unfold x
    rw [ZMod.natCast_zmod_val,show (D : ZMod M)=↑u by simp [u],←mul_assoc,Units.mul_inv,one_mul]
    ring
  by_cases hx : x=0
  · simpa [hx] using ey
  have xp : 0 < x := Nat.pos_of_ne_zero hx
  have xu : x < M := ZMod.val_lt _
  obtain ⟨m,h,r,test⟩ := covers_all hm cp sm xp xu
  exact (fail (shift_in hd (by omega) ey lo hi small large mo.pos mo (by omega) ha hy test)).elim

lemma interior {G n k p : ℕ} (big : 1024 ≤ G) (hg : ∃ e : ℕ, G=2^e)
    (en : n=k*(2*k-1)+32*G*p)
    (lk : 28*G ≤ k) (uk : k < 32*G) (lp : 64*G < p)
    (up : 2*p < 4*k+32*G-1) (rk : (k+G)%15=4) (rp : (p+G)%15=0)
    (fail : ¬∃ v j : ℕ, IsPractical v ∧ n=v+j*(2*j-1)) :
    ∀ M : ℕ, 1 < M → M ≤ 113 → M.Coprime 30 → ∀ y : ℕ, y*(2*y-1) ≡ n [MOD M] → y ≡ k+16*G [MOD M] := by
  obtain ⟨e,he⟩ := hg
  have l6 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show (2:ℕ)^6 ≤ 2^e by clear * - he big; norm_num; omega)
  let D := 2^(e-6)
  have eg : G=64*D := by
    change G=2^6*2^(e-6)
    rw [←pow_add,Nat.add_sub_of_le l6,←he]
  have dp : 16 ≤ D := by clear * - big eg; omega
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
  change ∀ M : ℕ, 1 < M → M ≤ 113 → M.Coprime 30 → ∀ y : ℕ, y*(2*y-1) ≡ n [MOD M] → y ≡ a [MOD M]
  apply force_root (D := D) ⟨_,rfl⟩ dp _ _ _ (by rw [diff]; omega) _ fail
  · clear * - a eg lk; unfold a; omega
  · clear * - a eg uk; unfold a; omega
  · intro j hj
    exact (hex_mono (show j ≤ k+13*G by clear * - hj a eg; unfold a at hj; omega)).trans_lt cap
  · rw [diff,eg,show 240*(64*D)*L=15360*D*L by ring]
    simp [Nat.ModEq]

lemma coprime_L {n a G L : ℕ} (ar : (4*a)%15=1)
    (diff : a*(2*a-1)=n+240*G*L) (hn : n%9 ≠ 1) (hn' : (8*n+1)%25 ≠ 0) :
    L.Coprime 15 := by
  let v := (4*a-1)/15
  have ev : 15*v+1=4*a := by clear * - ar v; unfold v; omega
  have sq : 225*(v^2)=8*n+1+1920*(G*L) := by
    nlinarith only [diff,hex_poly a,ev,congrArg (fun x : ℕ => x^2) ev]
  have n3 : ¬ 3 ∣ L := by
    intro h
    have d := dvd_mul_of_dvd_right h G
    clear * - d sq hn
    omega
  have n5 : ¬ 5 ∣ L := by
    intro h
    have d := dvd_mul_of_dvd_right h G
    clear * - d sq hn'
    omega
  exact ((Nat.prime_three.coprime_iff_not_dvd.mpr n3).mul_left
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr n5)).symm

set_option maxRecDepth 8000 in
lemma blocked_of_single {G n A : ℕ} (single : ∀ M : ℕ, 1 < M → M ≤ 113 → M.Coprime 30 → ∀ y : ℕ, y*(2*y-1) ≡ n [MOD M] → y ≡ A [MOD M])
    (both : 8192 ≤ G → ∀ M ∈ ([163,167,173,179,181,223,227,229,233,281,331] : List ℕ), IsSquare (8*(n : ZMod M)+1) → 8*(n : ZMod M)+1=0) :
    ∀ M : ℕ, 1 < M → (M ≤ 113 ∨ 8192 ≤ G ∧ (M ∈ [163,167,173,179,181,223,227,229,233,281,331])) → M.Coprime 30 →
    ∀ y : ℕ, 0 < y → y < M → (8*n+1)%M ≠ y^2%M := by
  intro M pm sm cp y ly uy eq
  have hy : 8*(n : ZMod M)+1=(y : ZMod M)*y := by
    have e := (ZMod.natCast_eq_natCast_iff (8*n+1) (y^2) M).mpr eq
    push_cast at e
    rw [e,pow_two]
  have nz : (y : ZMod M) ≠ 0 := by
    intro e
    have ev := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt uy, ZMod.val_zero] at ev
    omega
  rcases sm with sm|⟨bg,ext⟩
  · have mo := Nat.coprime_two_right.mp (cp.of_dvd_right (by decide : 2 ∣ 30))
    obtain ⟨u,eu,hu⟩ := hex_at_sign mo y hy
    obtain ⟨v,ev,hv⟩ := hex_at_sign mo (-(y : ZMod M)) (by rw [neg_mul_neg,hy])
    have same := (ZMod.natCast_eq_natCast_iff _ _ M).mpr
      ((single M pm sm cp u hu).trans (single M pm sm cp v hv).symm)
    rw [same] at eu
    have e2 : IsUnit (2 : ZMod M) := by
      simpa only [ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using
        (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr mo)).isUnit
    apply nz
    apply e2.mul_right_inj.mp
    linear_combination ev - eu
  · have : Fact (Nat.Prime M) := by
      have checked : ∀ m ∈ ([163,167,173,179,181,223,227,229,233,281,331] : List ℕ), Nat.Prime m := by decide
      exact ⟨checked M ext⟩
    have mem := ext
    have z := both bg M mem ⟨(y : ZMod M),hy⟩
    rw [hy] at z
    exact mul_ne_zero nz nz z

theorem merge_roots {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h1 : IsSquare (8*(n : ZMod (a^2))+1)) (h2 : IsSquare (8*(n : ZMod (b^2))+1)) :
    IsSquare (8*(n : ZMod (a*b))+1) := by
  have down {m l : ℕ} (h : m ∣ l) (sq : IsSquare (8*(n : ZMod l)+1)) :
      IsSquare (8*(n : ZMod m)+1) := by
    simpa only [map_add, map_mul, map_ofNat, map_natCast, map_one] using
      sq.map (ZMod.castHom h (ZMod m))
  let u := Nat.factorizationLCMLeft a b
  let v := Nat.factorizationLCMRight a b
  have hu : u ∣ a := Nat.factorizationLCMLeft_dvd_left a b
  have hv : v ∣ b := Nat.factorizationLCMRight_dvd_right a b
  have cop : u.Coprime v := Nat.coprime_factorizationLCMLeft_factorizationLCMRight a b
  have eq : u*v = Nat.lcm a b :=
    Nat.factorizationLCMLeft_mul_factorizationLCMRight ha.ne' hb.ne'
  have div : a*b ∣ u^2*v^2 := by
    rw [← mul_pow, eq, sq]
    exact Nat.mul_dvd_mul (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_right a b)
  obtain ⟨x, hx⟩ := down (pow_dvd_pow_of_dvd hu 2) h1
  obtain ⟨y, hy⟩ := down (pow_dvd_pow_of_dvd hv 2) h2
  have pair : IsSquare (8*(n : ZMod (u^2) × ZMod (v^2))+1) := by
    refine ⟨(x,y), ?_⟩
    exact Prod.ext hx hy
  apply down div
  simpa only [map_add, map_mul, map_ofNat, map_natCast, map_one] using
    pair.map (ZMod.chineseRemainder ((cop.pow_left 2).pow_right 2)).symm

lemma roots_multiset {n X : ℕ} (s : Multiset ℕ)
    (ok : ∀ p ∈ s, (p.Prime ∧ 5 < p ∧ 8*(n : ZMod p)+1 ≠ 0 ∧ IsSquare (8*(n : ZMod p)+1)) ∧ p≤X) :
    0<s.prod ∧ s.prod.Coprime 30 ∧ s.prod≤X^s.card ∧
    ∀ e : ℕ, IsSquare (8*(n : ZMod (s.prod^e))+1) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero,Multiset.card_zero,pow_zero]
    refine ⟨by decide,by decide,le_rfl,?_⟩
    intro e
    rw [one_pow]
    exact ⟨0,Subsingleton.elim _ _⟩
  | @cons p s ih =>
    obtain ⟨⟨pp,big,nz,sq⟩,bound⟩ := ok p (Multiset.mem_cons_self _ _)
    obtain ⟨pos,co,le,squares⟩ := ih (fun q h => ok q (Multiset.mem_cons_of_mem h))
    have cp : p.Coprime 30 := by
      apply pp.coprime_iff_not_dvd.mpr
      rw [show 30=2*3*5 by decide,pp.dvd_mul,pp.dvd_mul]
      exact not_or.mpr ⟨not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
        Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,Nat.not_dvd_of_pos_of_lt (by decide) big⟩
    rw [Multiset.prod_cons,Multiset.card_cons,pow_succ']
    refine ⟨Nat.mul_pos pp.pos pos,cp.mul_left co,Nat.mul_le_mul bound le,?_⟩
    intro e
    rw [mul_pow]
    apply merge_roots (pow_pos pp.pos e) (pow_pos pos e)
    · rw [← pow_mul]
      exact hensel_square n p pp (by omega) nz sq _
    · rw [← pow_mul]
      exact squares _

lemma unique_primes (s : Multiset ℕ) (ok : ∀ p ∈ s, p.Prime) :
    s = (s.prod.primeFactorsList : Multiset ℕ) := by
  have e : s.toList.prod = s.prod := by simp
  have perm := Nat.primeFactorsList_unique e (fun p hp => ok p (by simpa using hp))
  simpa using (Multiset.coe_eq_coe.mpr perm :
    (s.toList : Multiset ℕ) = (s.prod.primeFactorsList : Multiset ℕ))

lemma multichoose_bound {G n X m : ℕ} (th : ∀ S : Finset ℕ, (∀ x∈S, (x.Coprime 30 ∧ IsSquare (8*(n : ZMod (x^2))+1)) ∧ 2*x^3≤27*G) → 2*S.card^4 ≤ 625*G)
    (wide : 2*(X^m)^3 ≤ 27*G)
    (S : Finset ℕ) (hs : ∀ p ∈ S, (p.Prime ∧ 5 < p ∧ 8*(n : ZMod p)+1 ≠ 0 ∧ IsSquare (8*(n : ZMod p)+1)) ∧ p≤X) :
    2*((S.card+m-1).choose m)^4 ≤ 625*G := by
  classical
  let f : Sym (↥S) m → Multiset ℕ := fun t => t.val.map Subtype.val
  have ok (t : Sym (↥S) m) : ∀ p ∈ f t, (p.Prime ∧ 5 < p ∧ 8*(n : ZMod p)+1 ≠ 0 ∧ IsSquare (8*(n : ZMod p)+1)) ∧ p≤X := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hp
    exact hs x.val x.property
  let w := fun t => (f t).prod
  have inj : Function.Injective w := by
    intro t u eq
    apply Sym.coe_injective
    apply Multiset.map_injective Subtype.val_injective
    change f t = f u
    have hu (v : Sym (↥S) m) : f v = ((w v).primeFactorsList : Multiset ℕ) :=
      unique_primes (f v) (fun p h => (ok v p h).1.1)
    exact (hu t).trans ((congrArg (fun z : ℕ => (z.primeFactorsList : Multiset ℕ)) eq).trans (hu u).symm)
  have mem : ∀ x ∈ univ.image w, (x.Coprime 30 ∧ IsSquare (8*(n : ZMod (x^2))+1)) ∧ 2*x^3 ≤ 27*G := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,co,le,sq⟩ := roots_multiset (f t) (ok t)
    have c : (f t).card = m := by unfold f; rw [Multiset.card_map]; exact t.property
    rw [c] at le
    exact ⟨⟨co,sq 2⟩,(Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 3)).trans wide⟩
  have b := th _ mem
  rw [card_image_of_injective _ inj,card_univ,Sym.card_sym_eq_choose,Fintype.card_coe] at b
  exact b

lemma power_bound {G n X m : ℕ} (th : ∀ S : Finset ℕ, (∀ x∈S, (x.Coprime 30 ∧ IsSquare (8*(n : ZMod (x^2))+1)) ∧ 2*x^3≤27*G) → 2*S.card^4 ≤ 625*G)
    (wide : 2*(X^m)^3 ≤ 27*G)
    (S : Finset ℕ) (hs : ∀ p ∈ S, (p.Prime ∧ 5 < p ∧ 8*(n : ZMod p)+1 ≠ 0 ∧ IsSquare (8*(n : ZMod p)+1)) ∧ p≤X) :
    2*(S.card^m)^4 ≤ 625*G*(m.factorial)^4 := by
  have b := multichoose_bound th wide S hs
  have le : S.card^m ≤ S.card.ascFactorial m := by
    clear * - S m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Nat.ascFactorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  rw [Nat.ascFactorial_eq_factorial_mul_choose',Nat.mul_comm] at le
  apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 4)).trans
  rw [mul_pow,←mul_assoc]
  exact Nat.mul_le_mul_right _ b

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373443_R2_H2_R1_H2_R1.H2 := by
  intro finite count tail G k p q r s t w hg lg _hk uk hp lp up _hq _eq _hr _er _hw _ew _es et _hv _hz _hs _hy _hu _u2 rest
    ht lk disc _ha _hf hz
  have h3 : (k*(2*k-1)+32*G*p)%3=1 := rest.1.1
  have h5 : (8*(k*(2*k-1)+32*G*p)+1)%5=0 := disc.1
  by_cases done : ∃ a b : ℕ, IsPractical a ∧ k*(2*k-1)+32*G*p=a+b*(2*b-1)
  · exact done
  obtain ⟨c,_hc,ec,lc⟩ := ht
  have nb := range lg lk uk up (c := c) (by rw [ec] at et; exact et) lc
  obtain ⟨z,ez,zprime⟩ := hz
  obtain ⟨i,j,pi,kj,_⟩ := PrimeBranch.coordinates lg lp hp uk lk up ez h3 h5
  have rk : (k+G)%15=4 := by clear * - kj lg; omega
  have rp : (p+G)%15=0 := by clear * - pi lg; omega
  have cut := interior lg hg rfl lk uk lp up rk rp done
  have cond (g : 8192 ≤ G) := both_ranges g hg rfl nb h3 h5 done
  have badgrid := blocked_of_single cut cond
  have low : 156*G ≤ p+3*k+4 := by clear * - ec et lc; omega
  have no7 : ¬IsSquare (8*((k*(2*k-1)+32*G*p : ℕ) : ZMod 7)+1) := by
    intro h
    have bad : k < 26*G := (rest.2.2.2.1 h).2.1
    clear * - bad lk
    omega
  have large : 2097152≤G := by
    by_contra! bound
    let d := (33*G-5)%15+1
    obtain ⟨i,j,pi,kj,ji,wi⟩ := PrimeBranch.coordinates lg lp hp uk lk up ez h3 h5
    let x := i-j-1
    let V := 4*(k+16*G)-1
    have eZ : V+60*j=192*G-4*d-1 := by clear * - kj V d lg; omega
    have el : 4*k+32*G=2*p+1+15*(4*x+3) := by clear * - pi kj lg ji x; omega
    have ev : V^2=8*(k*(2*k-1)+32*G*p)+1+1920*G*(4*x+3) := by
      have ea : V+1=4*(k+16*G) := by clear * - V lg; omega
      nlinarith only [hex_poly k,congrArg (fun y : ℕ => 128*G*y) el,
        congrArg (fun y : ℕ => y^2) ea,ea]
    have diff : (k+16*G)*(2*(k+16*G)-1)=k*(2*k-1)+32*G*p+240*G*(4*x+3) := by
      nlinarith only [hex_poly k,hex_poly (k+16*G),congrArg (fun z : ℕ => 16*G*z) el]
    have ar : (4*(k+16*G))%15=1 := by clear * - kj lg; omega
    apply finite G (k*(2*k-1)+32*G*p) V x j hg lg bound eZ ev
      (coprime_L ar diff rest.1.2 disc.2) _ _ no7 badgrid
    · clear * - x wi ji
      unfold x
      omega
    · clear * - el low kj lg lk
      omega
  have sparse := count G k p hg large lk uk lp up rk rp done
  refine tail G k p q r s t w hg large uk hp lp up _hq _eq _hr _er _hw _ew _es et _hv _hz
    _hs (_hy (by omega)) _hu _u2 rest ⟨c,_hc,ec,lc⟩ lk disc _ha _hf ⟨z,ez,zprime⟩ cut badgrid sparse ?_
  intro X m wide S hs
  exact power_bound sparse wide S hs

end OMA.R_oeis_a373443_R2_H2_R1_H2_R1_H2_R1
