import OMAReductions.R_oeis_a275648_R2_H2_R1
import Mathlib

-- Reduction of the remaining families in OEIS A275648. Credit @rongou.
namespace TowerPower

theorem power_split (k h p : ℕ) (hk : 20 < k) (hh : h ≤ 1) (hp : k%2=p) :
    ∃ v : ℕ, 16 ≤ v ∧ 2^k=2^(2*h+p)*v*v := by
  let j := k/2-h
  refine ⟨2^j,?_,?_⟩
  · have ge : 4 ≤ j := by dsimp [j]; omega
    exact Nat.pow_le_pow_right (by decide : 0<2) ge
  · rw [←pow_add,←pow_add]
    congr 1
    dsimp [j]
    omega

theorem tower_poly (k u h p g a c b e w : ℕ) (hk : 20 < k) (hh : h ≤ 1) (par : k%2=p)
    (data : 0<g ∧ 0 < w ∧ b ≤ 15 ∧ e ≤ b*16 ∧
      ((a ≤ b ∧ c+e=0) ∨ (a+1 ≤ b ∧ c+e ≤ 16)) ∧
      g^2*(a^2+b^2)+w^2=(2^(2*h+p))^2*u ∧ g^2*(1+c^2+e^2)=2*w ∧ a*c=b*e) :
    ∃ x y z w' : ℕ, 1<x ∧ y≤z ∧ z≤w' ∧ x^2*(1+y^2+z^2)+w'^2=4^k*u+1 := by
  obtain ⟨v,hv,scale⟩ := power_split k h p hk hh par
  obtain ⟨gp,wp,bcap,ecap,ordering,main,line,cross⟩ := data
  have vpos : 0<v := by omega
  have epos : e≤b*v := ecap.trans (Nat.mul_le_mul_left b hv)
  have wpos : 1≤w*v^2 := Nat.mul_pos wp (pow_pos vpos _)
  have larger : b*v<w*v^2 := calc
    b*v < v*v := Nat.mul_lt_mul_of_pos_right (by omega) vpos
    _ ≤ w*v^2 := by simpa only [pow_two,one_mul] using (Nat.mul_le_mul_right (v*v) (show 1≤w from wp))
  have y_le : a*v+c ≤ b*v-e := by
    rcases ordering with ⟨ab,ce⟩|⟨ab,ce⟩
    · have := Nat.mul_le_mul_right v ab
      omega
    · have up := Nat.mul_le_mul_right v ab
      rw [Nat.add_mul,one_mul] at up
      omega
  refine ⟨g*v,a*v+c,b*v-e,w*v^2-1,?_,y_le,by omega,?_⟩
  · have nv := Nat.mul_le_mul_right v (show 1≤g from gp)
    omega
  have four : 4^k=(2^k : ℕ)^2 := by
    rw [←pow_mul,show k*2=2*k by omega,pow_mul]
    rfl
  rw [four,scale]
  zify [epos,wpos] at main line cross ⊢
  linear_combination (v:ℤ)^4*main + (v:ℤ)^2*line + 2*(g:ℤ)^2*(v:ℤ)^3*cross

end TowerPower

namespace TowerGeometry

theorem square_mod_three (v : ℤ) :
    v^2%3=if v%3=0 then 0 else 1 := by
  have l : 0 ≤ v%3 := by omega
  have h : v%3 < 3 := by omega
  rw [show v^2%3=(v%3)^2%3 from ((Int.mod_modEq v 3).pow 2).symm]
  interval_cases v%3 <;> decide

private theorem adjust_mod_three (N : ℤ) (nr : N%3=2) (j : ℕ) :
    ∀ W b c : ℤ, W%2=1 → b%2=0 → c%2=0 → W^2+b^2+c^2=N →
      ¬(3:ℤ)^(j+1)∣W →
      ∃ Z A B : ℤ, Z%2=1 ∧ A%2=0 ∧ B%2=0 ∧ Z^2+A^2+B^2=N ∧ ¬3∣Z := by
  induction j with
  | zero =>
    intro W b c wo be ce h lim
    exact ⟨W,b,c,wo,be,ce,h,by simpa using lim⟩
  | succ j ih =>
    intro W b c wo be ce h lim
    by_cases Wd : (3:ℤ)∣W
    · have wr := square_mod_three W
      have br := square_mod_three b
      have cr := square_mod_three c
      have wz : W%3=0 := by omega
      rw [if_pos wz] at wr
      have b1 : b%3 ≠ 0 := by
        intro e
        rw [if_pos e] at br
        split at cr <;> omega
      have c1 : c%3 ≠ 0 := by
        rw [if_neg b1] at br
        intro e
        rw [if_pos e] at cr
        omega
      obtain ⟨d,de,ds,bd⟩ : ∃ d : ℤ, d%2=0 ∧ d^2=c^2 ∧ (3:ℤ)∣b-d := by
        by_cases same : 3∣b-c
        · exact ⟨c,ce,rfl,same⟩
        · refine ⟨-c,by omega,by ring,?_⟩
          have hb : b%3=1 ∨ b%3=2 := by omega
          have hc : c%3=1 ∨ c%3=2 := by omega
          rcases hb with hb|hb <;> rcases hc with hc|hc <;> omega
      obtain ⟨t₁,e₁⟩ : (3:ℤ)∣W+b-d := by omega
      obtain ⟨t₂,e₂⟩ : (3:ℤ)∣W-b+d := by omega
      have h' : W^2+b^2+d^2=N := ds ▸ h
      by_cases left : ¬(3:ℤ)^(j+1)∣W-2*t₁
      · apply ih (W-2*t₁) (b-2*t₁) (d+2*t₁) (by omega) (by omega) (by omega) _ left
        linear_combination h' - 4*t₁*e₁
      · push Not at left
        have right : ¬(3:ℤ)^(j+1)∣W-2*t₂ := by
          intro bad
          obtain ⟨m,hm⟩ := left
          obtain ⟨n,hn⟩ := bad
          have dd : (3:ℤ)^(j+1+1)∣2*W := by
            refine ⟨m+n,?_⟩
            calc
              2*W=3*((W-2*t₁)+(W-2*t₂)) := by omega
              _=3^(j+1+1)*(m+n) := by rw [hm,hn,pow_succ (3:ℤ) (j+1)]; ring
          have cop : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
          exact lim (cop.pow_left.dvd_of_dvd_mul_left dd)
        apply ih (W-2*t₂) (b+2*t₂) (d-2*t₂) (by omega) (by omega) (by omega) _ right
        linear_combination h' - 4*t₂*e₂
    · exact ⟨W,b,c,wo,be,ce,h,Wd⟩

theorem unit_odd_coordinate {N W b c : ℤ} (nr : N%3=2)
    (wo : W%2=1) (be : b%2=0) (ce : c%2=0) (h : W^2+b^2+c^2=N) :
    ∃ Z A B : ℤ, Z%2=1 ∧ A%2=0 ∧ B%2=0 ∧ Z^2+A^2+B^2=N ∧ ¬3∣Z := by
  have large (j : ℕ) : j<3^(j+1) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ (3:ℕ) (j+1)]
      omega
  apply adjust_mod_three N nr W.natAbs W b c wo be ce h
  intro hd
  have bound := Int.natAbs_le_of_dvd_ne_zero hd (by intro hh; simp_all)
  rw [Int.natAbs_pow] at bound
  exact (Nat.not_le_of_gt (large W.natAbs)) bound

end TowerGeometry

namespace TowerGeometry

private theorem absolute_parity (v : ℤ) : |v|%2=v%2 := by
  rcases le_or_gt 0 v with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    omega

private theorem cap_strength {W A B X : ℤ} (wp : 0≤W) (ap : 0≤A) (bp : 0≤B)
    (bad : ¬(A≤2*W ∧ B≤2*W)) (estimate : (2*(A+B)-W)^2≤9*X^2) :
    W^2+A^2+B^2≤5*X^2 := by
  have l : 0≤A+B-2*W := by omega
  have r : 0≤11*(A+B)+2*W := by omega
  nlinarith only [mul_nonneg l r,mul_nonneg ap bp,estimate]

private theorem nonnegative_cap {N W A B : ℤ} (nr : N%3=2) (wo : W%2=1)
    (ae : A%2=0) (be : B%2=0) (h : W^2+A^2+B^2=N) (unit : ¬(3:ℤ)∣W)
    (wp : 0≤W) (ap : 0≤A) (bp : 0≤B) :
    ∃ X Y Z : ℤ, X%2=1 ∧ Y%2=0 ∧ Z%2=0 ∧ X^2+Y^2+Z^2=N ∧ Y^2≤4*X^2 ∧ Z^2≤4*X^2 := by
  by_cases good : A≤2*W ∧ B≤2*W
  · refine ⟨W,A,B,wo,ae,be,h,?_,?_⟩
    · nlinarith only [mul_nonneg (show 0≤2*W-A by omega) (show 0≤2*W+A by omega)]
    · nlinarith only [mul_nonneg (show 0≤2*W-B by omega) (show 0≤2*W+B by omega)]
  have wr := square_mod_three W
  have ar := square_mod_three A
  have br := square_mod_three B
  rw [if_neg (show W%3≠0 by omega)] at wr
  have Sunit : (A+B)%3≠0 := by
    split at ar <;> split at br <;> omega
  have choice : (3:ℤ)∣W+A+B ∨ (3:ℤ)∣-W+A+B := by
    have Wu : W%3=1 ∨ W%3=2 := by omega
    have Su : (A+B)%3=1 ∨ (A+B)%3=2 := by omega
    rcases Wu with w|w <;> rcases Su with s|s <;> omega
  have finish (X Y Z : ℤ) (xo : X%2=1) (ye : Y%2=0) (ze : Z%2=0)
      (he : X^2+Y^2+Z^2=N) (estimate : (2*(A+B)-W)^2≤9*X^2) :
      ∃ X Y Z : ℤ, X%2=1 ∧ Y%2=0 ∧ Z%2=0 ∧ X^2+Y^2+Z^2=N ∧ Y^2≤4*X^2 ∧ Z^2≤4*X^2 := by
    have strength := cap_strength wp ap bp good estimate
    exact ⟨X,Y,Z,xo,ye,ze,he,by nlinarith only [h,he,strength,sq_nonneg Z],
      by nlinarith only [h,he,strength,sq_nonneg Y]⟩
  rcases choice with ⟨t,ht⟩|⟨t,ht⟩
  · refine finish (W-2*t) (A-2*t) (B-2*t) (by omega) (by omega) (by omega) ?_ ?_
    · linear_combination h - 4*t*ht
    · have ex : 2*(A+B)-W = -(3*(W-2*t)) := by omega
      rw [ex]
      nlinarith only
  · refine finish (W+2*t) (A-2*t) (B-2*t) (by omega) (by omega) (by omega) ?_ ?_
    · linear_combination h - 4*t*ht
    · have ex : 3*(W+2*t)=2*(A+B)+W := by omega
      have sq := congrArg (fun z : ℤ => z^2) ex
      change (3*(W+2*t))^2=(2*(A+B)+W)^2 at sq
      nlinarith only [sq,mul_nonneg wp (add_nonneg ap bp)]

theorem bounded_even_coordinates {N W b c : ℤ} (nr : N%3=2)
    (wo : W%2=1) (be : b%2=0) (ce : c%2=0) (h : W^2+b^2+c^2=N) :
    ∃ X Y Z : ℤ, X%2=1 ∧ Y%2=0 ∧ Z%2=0 ∧ X^2+Y^2+Z^2=N ∧ Y^2≤4*X^2 ∧ Z^2≤4*X^2 := by
  obtain ⟨W,A,B,wo,ae,be,eq,unit⟩ := unit_odd_coordinate nr wo be ce h
  apply nonnegative_cap (W:=|W|) (A:=|A|) (B:=|B|) nr
    ((absolute_parity W).trans wo) ((absolute_parity A).trans ae)
    ((absolute_parity B).trans be) (by simpa only [sq_abs] using eq)
    _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  rcases le_or_gt 0 W with wl|wl
  · rwa [abs_of_nonneg wl]
  · rw [abs_of_neg wl]
    omega

end TowerGeometry

namespace TowerGeometry

private theorem square_mod_four (v : ℕ) : v^2%4=v%2 := by
  rw [Nat.pow_mod,show v%2=(v%4)%2 by omega]
  have b : v%4≤3 := by omega
  interval_cases v%4 <;> decide

private theorem oriented_three (N : ℕ) (res : N%4=1) :
    ∃ W b c : ℤ, W%2=1 ∧ b%2=0 ∧ c%2=0 ∧ W^2+b^2+c^2=(N:ℤ) := by
  obtain ⟨x,y,z,e⟩ := OMA280831H1.three_squares_of_squarefree
    OMA280831H1.three_squares_squarefree N (by omega)
  have xx := square_mod_four x
  have yy := square_mod_four y
  have zz := square_mod_four z
  have e' : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=N := by exact_mod_cast e
  have lift (a : ℕ) (v : ℕ) (h : a%2=v) : (a:ℤ)%2=(v:ℤ) := by exact_mod_cast h
  by_cases odd : x%2=1
  · exact ⟨x,y,z,lift x 1 odd,lift y 0 (by omega),lift z 0 (by omega),e'⟩
  by_cases odd' : y%2=1
  · exact ⟨y,x,z,lift y 1 odd',lift x 0 (by omega),lift z 0 (by omega),by linarith only [e']⟩
  · exact ⟨z,x,y,lift z 1 (by omega),lift x 0 (by omega),lift y 0 (by omega),by linarith only [e']⟩

/-- Every integer of the form 12m+9 has an ordered witness with x=2. -/
theorem witness_mod_twelve (n : ℕ) (res : n%12=9) :
    ∃ y z w : ℕ, y≤z ∧ z≤w ∧ 4*(1+y^2+z^2)+w^2=n := by
  let N := n-4
  have eqn : N+4=n := by dsimp [N]; omega
  obtain ⟨W,b,c,wo,be,ce,hn⟩ := oriented_three N (by omega)
  have nr : (N:ℤ)%3=2 := by exact_mod_cast (show N%3=2 by omega)
  obtain ⟨X,Y,Z,_,ye,ze,eq,byy,bzz⟩ := bounded_even_coordinates nr wo be ce hn
  obtain ⟨r,hr⟩ : (2:ℤ)∣Y := by omega
  obtain ⟨s,hs⟩ : (2:ℤ)∣Z := by omega
  rw [hr,hs] at eq
  rw [hr] at byy
  rw [hs] at bzz
  have rw' : r.natAbs≤X.natAbs := Int.natAbs_le_iff_sq_le.mpr (by nlinarith only [byy])
  have sw' : s.natAbs≤X.natAbs := Int.natAbs_le_iff_sq_le.mpr (by nlinarith only [bzz])
  have en : (N:ℤ)+4=n := by exact_mod_cast eqn
  have rep : 4*(1+r.natAbs^2+s.natAbs^2)+X.natAbs^2=n := by
    zify
    simpa only [Int.natCast_natAbs,sq_abs] using
      (show 4*(1+r^2+s^2)+X^2=(n:ℤ) by linarith only [eq,en])
  rcases le_total r.natAbs s.natAbs with h|h
  · exact ⟨r.natAbs,s.natAbs,X.natAbs,h,sw',rep⟩
  · exact ⟨s.natAbs,r.natAbs,X.natAbs,h,rw',by linarith only [rep]⟩

theorem tower_mod_three (k u : ℕ) (hk : 20<k) (hu : u%3=2) :
    ∃ x y z w : ℕ, 1<x ∧ y≤z ∧ z≤w ∧ x^2*(1+y^2+z^2)+w^2=4^k*u+1 := by
  have eight : 8∣4^k*u := by
    have d : 4^2∣4^k := pow_dvd_pow 4 (by omega)
    exact dvd_mul_of_dvd_left ((by decide : 8∣4^2).trans d) u
  have three : 4^k%3=1 := by rw [Nat.pow_mod]; norm_num
  have three' : (4^k*u)%3=2 := by rw [Nat.mul_mod,three,hu]
  obtain ⟨y,z,w,hy,hz,he⟩ := witness_mod_twelve (4^k*u+1) (by omega)
  exact ⟨2,y,z,w,by decide,hy,hz,he⟩

end TowerGeometry

namespace OMA.R_oeis_a275648_R2_H2_R1_H3_R1

/-- Remaining bases for even exponents. -/
def H1 : Prop := ∀ k u : ℕ, 20 < k → k%2=0 →
    u ∈ ([19,42,43,46,58,67,70,91,115,133,142,163,190,235,253,403,427] : List ℕ) → Squarefree (4^k*u+1) →
    (∃ p ∈ (4^k*u+1).primeFactors, p%4=3) →
    ∃ x y z w : ℕ, 1 < x ∧ y ≤ z ∧ z ≤ w ∧ x^2*(1+y^2+z^2)+w^2=4^k*u+1

/-- Remaining bases for odd exponents. -/
def H2 : Prop := ∀ k u : ℕ, 20 < k → k%2=1 →
    u ∈ ([22,43,58,67,70,78,93,115,142,190,253,403,427] : List ℕ) → Squarefree (4^k*u+1) →
    (∃ p ∈ (4^k*u+1).primeFactors, p%4=3) →
    ∃ x y z w : ℕ, 1 < x ∧ y ≤ z ∧ z ≤ w ∧ x^2*(1+y^2+z^2)+w^2=4^k*u+1

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a275648_R2_H2_R1.H3 := by
  intro he ho k u hk hu sf bad
  by_cases par : k%2=0
  · by_cases rest : u ∈ ([19,42,43,46,58,67,70,91,115,133,142,163,190,235,253,403,427] : List ℕ)
    · exact he k u hk par rest sf bad
    · have known : u=5 ∨ u=6 ∨ u=10 ∨ u=11 ∨ u=13 ∨ u=14 ∨ u=21 ∨ u=22 ∨ u=30 ∨ u=35 ∨ u=37 ∨ u=78 ∨ u=93 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu rest
        tauto
      rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact TowerPower.tower_poly k 5 0 0 1 0 1 2 0 1 hk (by decide) par (by decide)
      · exact TowerPower.tower_poly k 6 1 0 4 1 0 1 0 8 hk (by decide) par (by decide)
      · exact TowerPower.tower_poly k 10 0 0 1 0 1 3 0 1 hk (by decide) par (by decide)
      · exact TowerGeometry.tower_mod_three k 11 hk (by decide)
      · exact TowerPower.tower_poly k 13 1 0 4 0 0 3 0 8 hk (by decide) par (by decide)
      · exact TowerPower.tower_poly k 14 0 0 1 1 2 2 1 3 hk (by decide) par (by decide)
      · exact TowerPower.tower_poly k 21 1 0 4 1 0 4 0 8 hk (by decide) par (by decide)
      · exact TowerPower.tower_poly k 22 1 0 4 3 0 3 0 8 hk (by decide) par (by decide)
      · exact TowerPower.tower_poly k 30 1 0 4 1 0 5 0 8 hk (by decide) par (by decide)
      · exact TowerGeometry.tower_mod_three k 35 hk (by decide)
      · exact TowerPower.tower_poly k 37 0 0 1 0 1 6 0 1 hk (by decide) par (by decide)
      · exact TowerPower.tower_poly k 78 1 0 4 5 0 7 0 8 hk (by decide) par (by decide)
      · exact TowerPower.tower_poly k 93 1 0 4 5 0 8 0 8 hk (by decide) par (by decide)
  · have odd : k%2=1 := by omega
    by_cases rest : u ∈ ([22,43,58,67,70,78,93,115,142,190,253,403,427] : List ℕ)
    · exact ho k u hk odd rest sf bad
    · have known : u=5 ∨ u=6 ∨ u=10 ∨ u=11 ∨ u=13 ∨ u=14 ∨ u=19 ∨ u=21 ∨ u=30 ∨ u=35 ∨ u=37 ∨ u=42 ∨ u=46 ∨ u=91 ∨ u=133 ∨ u=163 ∨ u=235 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu rest
        tauto
      rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact TowerPower.tower_poly k 5 0 1 2 0 0 2 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 6 0 1 2 1 0 2 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 10 0 1 2 0 0 3 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 11 0 1 2 1 0 3 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 13 0 1 2 0 1 3 0 4 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 14 0 1 2 2 0 3 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 19 0 1 2 3 0 3 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 21 0 1 2 2 0 4 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 30 0 1 2 2 0 5 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 35 0 1 2 3 0 5 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 37 0 1 2 0 0 6 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 42 0 1 2 4 0 5 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 46 0 1 2 3 0 6 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 91 0 1 2 3 0 9 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 133 1 1 8 6 0 9 0 32 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 163 0 1 2 9 0 9 0 2 hk (by decide) odd (by decide)
      · exact TowerPower.tower_poly k 235 0 1 2 3 0 15 0 2 hk (by decide) odd (by decide)

end OMA.R_oeis_a275648_R2_H2_R1_H3_R1
