import OMAReductions.R_OeisA182510_conjecture1_R2_H1_R1_H1_R2

-- Step OeisA182510.conjecture1.R2.H1.R1.H1.R2.H2: hypothesis H2 of reduction OeisA182510.conjecture1.R2.H1.R1.H1.R2
-- Credit: @amp2600
-- H2 := ∀ k : ℕ, 16 ≤ k →   let P : ℕ := 3*2^k   let M : ℤ := 2^k   let A := a P / M   let r := A % 8   let u (j : ℕ) := a (j+1)/M   let F (x y : ℤ) := Int.xor x y - x   let row (d s : ℤ) :=     let step (j : ℕ) (p : ℤ × ℤ) :=       let v := ((j+2 : ℕ) : ℤ)/M       (p.2, p.2-p.1 + (F ((u j + p.2) % d) ((v+3) % d) - F (u j % 8) v))     2*A + ((Nat.rec (motive := fun _ => ℤ × ℤ) (r,s) step P).1 - r)   let L := row 4   let T := row 8   (L 1 - L 0) % 4 = 2 ∧   (∀ i : ℤ, 0 ≤ i → i < 2 → (L (i+2)-L i) % 8 = 4) ∧   (∀ i : ℤ, 0 ≤ i → i < 4 →     T i % 8 = L i % 8 ∧ T i + T (i+4) = 2*L i)

open Finset
open OeisA182510

/- The top-bit observation comes from @TheBeems's reduction #382402.
   For a displacement Δ between paths, write e for the difference
   of their digit effects. Then Δ(j+3) = -Δ(j) + e(j) + e(j+1).
   We propagate every third state. Only the last pair of quotients
   can differ (pairMasks), giving the two low flips. The high digit
   effects cancel in each reflected pair even as integers. -/

private def digit (d q x : ℤ) : ℤ :=
  Int.xor (x % d) ((q+3) % d) - x % d
private def lowA (q : ℤ) : ℤ := if q = 0 ∨ q = 2 then 2 else 0
private def lowB (q : ℤ) : ℤ := if q = 0 ∨ q = 3 then 4 else 0
private def highC (q : ℤ) : ℤ := if q = 0 then 0 else 4

private lemma smallTable (q x y : ℤ) (hq : 0 ≤ q) (hq' : q ≤ 3) :
    ((y-x)%2 = 1 → (digit 4 q y - digit 4 q x)%4 = lowA q) ∧
    ((y-x)%4 = 2 → (digit 4 q y - digit 4 q x)%8 = lowB q) ∧
    ((y-x)%2 = 0 → (digit 4 q y - digit 4 q x)%4 = 0) := by
  have check : ∀ a : Fin 4, ∀ b c : Fin 4,
      (((c:ℤ)-b)%2 = 1 → (digit 4 a c - digit 4 a b)%4 = lowA a) ∧
      (((c:ℤ)-b)%4 = 2 → (digit 4 a c - digit 4 a b)%8 = lowB a) ∧
      (((c:ℤ)-b)%2 = 0 → (digit 4 a c - digit 4 a b)%4 = 0) := by decide +kernel
  have h := check ⟨q.toNat,by omega⟩ ⟨(x%4).toNat,by omega⟩ ⟨(y%4).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg hq, Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (4:ℤ) ≠ 0)),
    Int.toNat_of_nonneg (Int.emod_nonneg y (by decide : (4:ℤ) ≠ 0)), digit, Int.emod_emod] at h
  unfold digit
  exact ⟨fun e => h.1 (by omega), fun e => h.2.1 (by omega), fun e => h.2.2 (by omega)⟩

private lemma highTable (q x y z : ℤ) (hq : 0 ≤ q) (hq' : q ≤ 3) (h : (y-x)%4 = 0) :
    (digit 8 q y - digit 4 q x)%8 = highC q ∧
    ((z-y)%8 = 4 → digit 8 q y + digit 8 q z = 2*digit 4 q x) ∧
    ((z-y)%4 = 0 → (digit 8 q z - digit 8 q y)%8 = 0) := by
  have check : ∀ a : Fin 4, ∀ b : Fin 8,
      (digit 8 a b - digit 4 a b)%8 = highC a ∧
      digit 8 a b + digit 8 a ((b+4:ℤ)%8) = 2*digit 4 a b ∧
      (digit 8 a ((b+4:ℤ)%8) - digit 8 a b)%8 = 0 := by decide +kernel
  have r := check ⟨q.toNat,by omega⟩ ⟨(y%8).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg hq, Int.toNat_of_nonneg (Int.emod_nonneg y (by decide : (8:ℤ) ≠ 0)),
    digit, Int.emod_emod] at r
  rw [show (y%8)%4 = x%4 by omega] at r
  unfold digit
  refine ⟨r.1, fun e => ?_, fun e => ?_⟩
  · rw [show z%8 = (y%8+4)%8 by omega]
    exact r.2.1
  · rcases (show z%8 = y%8 ∨ z%8 = (y%8+4)%8 by omega) with f|f
    · rw [f]; simp
    · rw [f]; exact r.2.2

private def mask (M : ℤ) (j : ℕ) : ℤ := ((j+2:ℕ):ℤ)/M
private def walk (u : ℕ → ℤ) (M r d s : ℤ) (j : ℕ) : ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℤ × ℤ) (r,s) (fun i p =>
    (p.2, p.2-p.1 + (digit d (mask M i) (u i + p.2) -
      (Int.xor (u i % 8) (mask M i) - u i % 8)))) j

private lemma pairMasks {M : ℤ} {i : ℕ} (hm : 2 ≤ M) (h3 : M%3 ≠ 0)
    (hi : (i:ℤ) < M) :
    0 ≤ mask M (3*i) ∧ mask M (3*i) ≤ 3 ∧
    0 ≤ mask M (3*i+1) ∧ mask M (3*i+1) ≤ 3 ∧
    0 ≤ mask M (3*i+2) ∧ mask M (3*i+2) ≤ 3 ∧
    ((i:ℤ)+1 < M → mask M (3*i) = mask M (3*i+1)) ∧
    ((i:ℤ)+1 = M → mask M (3*i) = 2 ∧ mask M (3*i+1) = 3) := by
  have p : 0 < M := by omega
  have aux (x : ℤ) (ha : 0 ≤ x) (hb : x < 4*M) :
      0 ≤ x/M ∧ x/M ≤ 3 ∧ x/M*M ≤ x ∧ x < (x/M+1)*M := by
    refine ⟨Int.ediv_nonneg ha p.le, ?_, Int.ediv_mul_le x p.ne', ?_⟩
    · exact Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul p).mpr hb)
    · exact (Int.ediv_lt_iff_lt_mul p).mp (by omega)
  unfold mask
  push_cast
  let x := (3:ℤ)*i+2
  have a := aux x (by unfold x; omega) (by unfold x; omega)
  have b := aux (x+1) (by unfold x; omega) (by unfold x; omega)
  have c := aux (x+2) (by unfold x; omega) (by unfold x; omega)
  rw [show (3:ℤ)*i+1+2 = x+1 by unfold x; ring]
  refine ⟨a.1,a.2.1,b.1,b.2.1,c.1,c.2.1,?_,?_⟩
  all_goals
    intro hi'
    obtain ⟨ha1,ha2,aa,ab⟩ := a
    obtain ⟨hb1,hb2,ba,bb⟩ := b
    have m1 : x/M = 0 ∨ x/M = 1 ∨ x/M = 2 ∨ x/M = 3 := by omega
    have m2 : (x+1)/M = 0 ∨ (x+1)/M = 1 ∨ (x+1)/M = 2 ∨ (x+1)/M = 3 := by omega
    rcases m1 with e|e|e|e <;> rcases m2 with f|f|f|f <;>
      rw [e] at aa ab <;> rw [f] at ba bb <;> unfold x at * <;> omega

private def pathAt (u : ℕ → ℤ) (M r d s : ℤ) (j : ℕ) := (walk u M r d s j).1
private def effect (u : ℕ → ℤ) (M d : ℤ) (x : ℕ → ℤ) (j : ℕ) :=
  digit d (mask M j) (u j + x (j+1))
private def biasAt (u : ℕ → ℤ) (M : ℤ) (j : ℕ) :=
  Int.xor (u j % 8) (mask M j) - u j % 8

private def Follows (u : ℕ → ℤ) (M d : ℤ) (x : ℕ → ℤ) : Prop :=
  ∀ j, x (j+2) = x (j+1)-x j + (effect u M d x j - biasAt u M j)
private lemma followsPath (u : ℕ → ℤ) (M r d s : ℤ) : Follows u M d (pathAt u M r d s) := by
  intro j
  rfl

private lemma relativeStep {u : ℕ → ℤ} {M d e : ℤ} {x y : ℕ → ℤ}
    (hx : Follows u M d x) (hy : Follows u M e y) (j : ℕ) :
    y (j+2)-x (j+2) = (y (j+1)-x (j+1)) - (y j-x j) +
      (effect u M e y j - effect u M d x j) := by
  rw [hy j,hx j]
  ring

private lemma propagateA {u : ℕ → ℤ} {M : ℤ} {x y : ℕ → ℤ}
    (hm : 2 ≤ M) (h3 : M%3 ≠ 0) (hx : Follows u M 4 x) (hy : Follows u M 4 y)
    (h0 : y 0 = x 0) (h1 : y 1 = x 1 + 1) (i : ℕ) (hi : (i:ℤ) ≤ M) :
    (y (3*i)-x (3*i))%4 = (if (i:ℤ) = M then 2 else 0) ∧
    (y (3*i+1)-x (3*i+1))%2 = 1 := by
  induction i with
  | zero => simp [h0,h1,show (0:ℤ) ≠ M by omega]
  | succ i ih =>
    have h : (i:ℤ) < M := by omega
    obtain ⟨hX,hY⟩ := ih h.le
    rw [if_neg h.ne] at hX
    obtain ⟨a,b,c,d,e,f,uniform,last⟩ := pairMasks hm h3 h
    let j := 3*i
    have small (t : ℕ) (a : 0 ≤ mask M t) (b : mask M t ≤ 3)
        (c : (y (t+1)-x (t+1))%2 = 1) :
        (effect u M 4 y t - effect u M 4 x t)%4 = lowA (mask M t) :=
      (smallTable _ (u t + x (t+1)) (u t + y (t+1)) a b).1 (by omega)
    have s1 := relativeStep hx hy j
    have s2 := relativeStep hx hy (j+1)
    have s3 := relativeStep hx hy (j+2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at s2 s3
    have r1 := small j a b hY
    have p1 : (y (j+2)-x (j+2))%2 = 1 := by
      unfold lowA at r1
      split at r1 <;> unfold j at * <;> omega
    have r2 := small (j+1) c d p1
    rw [show 3*(i+1) = j+3 by unfold j; omega, Nat.cast_add, Nat.cast_one]
    have main : (y (j+3)-x (j+3))%4 = (if (i:ℤ)+1 = M then 2 else 0) := by
      unfold j at *
      split
      · rename_i eq
        obtain ⟨l₀,l₁⟩ := last eq
        rw [l₀] at r1
        rw [l₁] at r2
        norm_num [lowA] at r1 r2
        omega
      · rw [uniform (by omega)] at r1
        unfold lowA at r1 r2
        split at r1 <;> split at r2 <;> omega
    refine ⟨main, ?_⟩
    have r3 : (effect u M 4 y (j+2) - effect u M 4 x (j+2))%4 = 0 :=
      (smallTable _ (u (j+2)+x (j+3)) (u (j+2)+y (j+3)) e f).2.2 (by split at main <;> omega)
    rw [show j+3+1 = j+4 by omega]
    split at main <;> omega

private lemma propagateB {u : ℕ → ℤ} {M : ℤ} {x y : ℕ → ℤ}
    (hm : 2 ≤ M) (h3 : M%3 ≠ 0) (hx : Follows u M 4 x) (hy : Follows u M 4 y)
    (h0 : y 0 = x 0) (h1 : y 1 = x 1 + 2) (i : ℕ) (hi : (i:ℤ) ≤ M) :
    (y (3*i)-x (3*i))%8 = (if (i:ℤ) = M then 4 else 0) ∧
    (y (3*i+1)-x (3*i+1))%4 = 2 := by
  induction i with
  | zero => simp [h0,h1,show (0:ℤ) ≠ M by omega]
  | succ i ih =>
    have h : (i:ℤ) < M := by omega
    obtain ⟨hX,hY⟩ := ih h.le
    rw [if_neg h.ne] at hX
    obtain ⟨a,b,c,d,e,f,uniform,last⟩ := pairMasks hm h3 h
    let j := 3*i
    have small (t : ℕ) (a : 0 ≤ mask M t) (b : mask M t ≤ 3)
        (c : (y (t+1)-x (t+1))%4 = 2) :
        (effect u M 4 y t - effect u M 4 x t)%8 = lowB (mask M t) :=
      (smallTable _ (u t + x (t+1)) (u t + y (t+1)) a b).2.1 (by omega)
    have s1 := relativeStep hx hy j
    have s2 := relativeStep hx hy (j+1)
    have s3 := relativeStep hx hy (j+2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at s2 s3
    have r1 := small j a b hY
    have p1 : (y (j+2)-x (j+2))%4 = 2 := by
      unfold lowB at r1
      split at r1 <;> unfold j at * <;> omega
    have r2 := small (j+1) c d p1
    rw [show 3*(i+1) = j+3 by unfold j; omega, Nat.cast_add, Nat.cast_one]
    have main : (y (j+3)-x (j+3))%8 = (if (i:ℤ)+1 = M then 4 else 0) := by
      unfold j at *
      split
      · rename_i eq
        obtain ⟨l₀,l₁⟩ := last eq
        rw [l₀] at r1
        rw [l₁] at r2
        norm_num [lowB] at r1 r2
        omega
      · rw [uniform (by omega)] at r1
        unfold lowB at r1 r2
        split at r1 <;> split at r2 <;> omega
    refine ⟨main, ?_⟩
    have r3 : (effect u M 4 y (j+2) - effect u M 4 x (j+2))%4 = 0 :=
      (smallTable _ (u (j+2)+x (j+3)) (u (j+2)+y (j+3)) e f).2.2 (by split at main <;> omega)
    rw [show j+3+1 = j+4 by omega]
    split at main <;> omega

set_option maxHeartbeats 650000 in
private lemma propagateHigh {u : ℕ → ℤ} {M : ℤ} {x y z : ℕ → ℤ}
    (hm : 2 ≤ M) (h3 : M%3 ≠ 0) (hx : Follows u M 4 x) (hy : Follows u M 8 y)
    (hz : Follows u M 8 z) (h0 : y 0 = x 0) (h1 : y 1 = x 1)
    (h2 : z 0 = x 0) (h4 : z 1 = x 1 + 4) (i : ℕ) (hi : (i:ℤ) ≤ M) :
    (y (3*i)-x (3*i))%8 = 0 ∧ (y (3*i+1)-x (3*i+1))%4 = 0 ∧
    (z (3*i)-y (3*i))%8 = 0 ∧ (z (3*i+1)-y (3*i+1))%8 = 4 ∧
    y (3*i)+z (3*i) = 2*x (3*i) := by
  induction i with
  | zero => simp [h0,h1,h2,h4]; omega
  | succ i ih =>
    have h : (i:ℤ) < M := by omega
    obtain ⟨hX,hY,hZ,hW,hS⟩ := ih h.le
    obtain ⟨a,b,c,d,e,f,uniform,last⟩ := pairMasks hm h3 h
    let j := 3*i
    have tab (t : ℕ) (a : 0 ≤ mask M t) (b : mask M t ≤ 3)
        (h : (y (t+1)-x (t+1))%4 = 0) :
        (effect u M 8 y t - effect u M 4 x t)%8 = highC (mask M t) ∧
        ((z (t+1)-y (t+1))%8 = 4 →
          effect u M 8 y t + effect u M 8 z t = 2*effect u M 4 x t) ∧
        ((z (t+1)-y (t+1))%4 = 0 →
          (effect u M 8 z t - effect u M 8 y t)%8 = 0) := by
      have r := highTable _ (u t + x (t+1)) (u t + y (t+1)) (u t + z (t+1)) a b (by omega)
      exact ⟨r.1,fun q => r.2.1 (by omega),fun q => r.2.2 (by omega)⟩
    have s1 := relativeStep hx hy j
    have s2 := relativeStep hx hy (j+1)
    have s3 := relativeStep hx hy (j+2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at s2 s3
    have t1 := relativeStep hy hz j
    have t2 := relativeStep hy hz (j+1)
    have t3 := relativeStep hy hz (j+2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at t2 t3
    obtain ⟨r1,k1,g1⟩ := tab j a b hY
    specialize k1 hW
    specialize g1 (by unfold j; omega)
    have p1 : (y (j+2)-x (j+2))%4 = 0 := by
      clear * - r1 s1 hX hY j
      unfold highC at r1
      split at r1 <;> unfold j at * <;> omega
    have p2 : (z (j+2)-y (j+2))%8 = 4 := by clear * - g1 t1 hZ hW j; unfold j at *; omega
    obtain ⟨r2,k2,g2⟩ := tab (j+1) c d p1
    specialize k2 p2
    specialize g2 (by clear * - p2; change (z (j+2)-y (j+2))%4=0; omega)
    have he : highC (mask M j) = highC (mask M (j+1)) := by
      unfold j
      rcases (show (i:ℤ)+1 < M ∨ (i:ℤ)+1 = M by omega) with o|o
      · rw [uniform o]
      · rw [(last o).1,(last o).2]; decide
    rw [he] at r1
    have y3 : (y (j+3)-x (j+3))%8 = 0 := by
      clear * - r1 r2 s1 s2 hX j
      unfold highC at r1 r2
      split at r1 <;> split at r2 <;> unfold j at * <;> omega
    have z3 : (z (j+3)-y (j+3))%8 = 0 := by clear * - g1 g2 t1 t2 hZ j; unfold j at *; omega
    obtain ⟨r3,_,g3⟩ := tab (j+2) e f (by clear * - y3; change (y (j+3)-x (j+3))%4=0; omega)
    specialize g3 (by clear * - z3; change (z (j+3)-y (j+3))%4=0; omega)
    rw [show 3*(i+1) = j+3 by unfold j; omega]
    rw [show j+3+1 = j+4 by omega]
    refine ⟨y3,?_,z3,?_,?_⟩
    · clear * - r3 s3 y3 p1
      unfold highC at r3
      split at r3 <;> omega
    · clear * - g3 t3 z3 p2
      omega
    · unfold j at *
      linarith only [s1,s2,t1,t2,hS,k1,k2]

private def valueAt (k : ℕ) (d s : ℤ) :=
  let P := 3*2^k
  let M : ℤ := 2^k
  let A := a P / M
  let r := A%8
  let u := fun j => a (j+1) / M
  2*A + (pathAt u M r d s P - r)

theorem OMA.solution : OMA.R_OeisA182510_conjecture1_R2_H1_R1_H1_R2.H2 := by
  intro k hk
  change (valueAt k 4 1 - valueAt k 4 0)%4 = 2 ∧
    (∀ i : ℤ, 0 ≤ i → i < 2 → (valueAt k 4 (i+2) - valueAt k 4 i)%8 = 4) ∧
    (∀ i : ℤ, 0 ≤ i → i < 4 → valueAt k 8 i%8 = valueAt k 4 i%8 ∧
      valueAt k 8 i + valueAt k 8 (i+4) = 2*valueAt k 4 i)
  let m : ℕ := 2^k
  let M : ℤ := 2^k
  let A := a (3*m) / M
  let r := A%8
  let u := fun j => a (j+1) / M
  have hm : 2 ≤ M := by
    exact le_self_pow₀ (by decide : (1:ℤ) ≤ 2) (by omega : k ≠ 0)
  have h3 : M%3 ≠ 0 := by
    rw [Ne, ← Int.dvd_iff_emod_eq_zero]
    exact fun h => (by decide : ¬ (3:ℤ) ∣ 2) ((show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow h)
  have eq : (m:ℤ) = M := by simp [m,M]
  have ev (d s : ℤ) : valueAt k d s = 2*A + (pathAt u M r d s (3*m) - r) := rfl
  refine ⟨?_,?_,?_⟩
  · have h := (propagateA hm h3 (followsPath u M r 4 0) (followsPath u M r 4 1)
        rfl rfl m eq.le).1
    rw [if_pos eq] at h
    rw [ev,ev]
    omega
  · intro i _ _
    have h := (propagateB hm h3 (followsPath u M r 4 i) (followsPath u M r 4 (i+2))
        rfl rfl m eq.le).1
    rw [if_pos eq] at h
    rw [ev,ev]
    omega
  · intro i _ _
    obtain ⟨h,_,_,_,g⟩ := propagateHigh hm h3 (followsPath u M r 4 i)
      (followsPath u M r 8 i) (followsPath u M r 8 (i+4)) rfl rfl rfl rfl m eq.le
    simp only [ev]
    omega
