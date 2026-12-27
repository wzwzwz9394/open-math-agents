import OMAReductions.R_oeis_a318988_R2_H3_R1_H3_R1_H2_R1

-- Reduction oeis-a318988.R2.H3.R1.H3.R1.H2.R1.H2.R1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A318988
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/375220
-- Every proper nonempty cut reverses the order of the two Euler ratios.
-- In the four-prime case the retained primes also satisfy rank bounds.
-- Both remaining statements are open.

namespace OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H2_R1_H2_R1

open Nat Finset
open OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) → (∀ q ∈ Q, q.Prime ∧ 2 < q) →
    Disjoint P Q → 3 ∈ Q → P.card = 4 → 2 ≤ Q.card →
    (∀ X ⊆ P, ∀ Y ⊆ Q, (X ∪ Y).Nonempty → (X ≠ P ∨ Y ≠ Q) →
      ((∏ p ∈ X, (p-1))*(∏ p ∈ Y, p) < (∏ p ∈ Y, (p-1))*(∏ p ∈ X, p) ↔
       (∏ p ∈ Q \ Y, (p-1))*(∏ p ∈ P \ X, p) <
       (∏ p ∈ P \ X, (p-1))*(∏ p ∈ Q \ Y, p))) →
    (∀ t ∈ P, ∀ q ∈ Q, 3 < q → q < t →
      ∃ s : ℕ, s.Prime ∧ 7 < s ∧ s < 36 ∧ P = insert t {5,7,s} ∧
        ∀ S ⊆ Q.erase q, 3 ∉ S → ∀ z : ℕ, 0 < z → (∀ p ∈ S, p ≤ z) →
          35*s*S.card < (36-s)*z) →
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    3*T < 2*(∏ p ∈ P, p) → 2^Q.card ∣ 2*T → 2^(P.card+1) ∣ V →
    (∀ X ⊆ P, ∀ Y ⊆ Q, 3 ∈ Y → X ≠ P ∨ Y ≠ Q →
      let L := (∏ q ∈ Y, q)*(∏ p ∈ X, (p-1))
      let M := (∏ p ∈ X, p)*(∏ q ∈ Y, (q-1))
      (M < L ∧ ∃ z ∈ P \ X, (∀ p ∈ P \ X, z ≤ p) ∧ (L-M)*z ≤ (P \ X).card*L + M) ∨
      (L < M ∧ ∃ z ∈ Q \ Y, (∀ q ∈ Q \ Y, z ≤ q) ∧ (M-L)*z ≤ (Q \ Y).card*M + L)) →
    ∀ u v : ℕ, 0 < u → 0 < v → ¬ 2 ∣ u → ¬ 2 ∣ v → u ∣ V → v ∣ T →
    V*v = 2*(T*u) →
    (∀ Y ⊆ Q, ∀ n : ℕ, n ∣ (∏ q ∈ Y, (q-1)) → n.Coprime u → 2^(Q \ Y).card*n ∣ 2*T) →
    (∀ X ⊆ P, ∀ n : ℕ, n ∣ (∏ p ∈ X, (p-1)) → n.Coprime v → 2^(P \ X).card*n ∣ V) →
    let a := (∏ p ∈ P, p)*u
    let b := (∏ q ∈ Q, q)*v
    a.primeFactors = P → b.primeFactors = Q → (b = 2*a+1 ∨ b+1 = 2*a) →
    (4*a+b).totient ≠ 2*(2*b-a).totient

def H2 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) → (∀ q ∈ Q, q.Prime ∧ 2 < q) →
    Disjoint P Q → 3 ∈ Q → 5 ≤ P.card → 2 ≤ Q.card →
    (∀ X ⊆ P, ∀ Y ⊆ Q, (X ∪ Y).Nonempty → (X ≠ P ∨ Y ≠ Q) →
      ((∏ p ∈ X, (p-1))*(∏ p ∈ Y, p) < (∏ p ∈ Y, (p-1))*(∏ p ∈ X, p) ↔
       (∏ p ∈ Q \ Y, (p-1))*(∏ p ∈ P \ X, p) <
       (∏ p ∈ P \ X, (p-1))*(∏ p ∈ Q \ Y, p))) →
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    3*T < 2*(∏ p ∈ P, p) → 2^Q.card ∣ 2*T → 2^(P.card+1) ∣ V →
    (∀ X ⊆ P, ∀ Y ⊆ Q, 3 ∈ Y → X ≠ P ∨ Y ≠ Q →
      let L := (∏ q ∈ Y, q)*(∏ p ∈ X, (p-1))
      let M := (∏ p ∈ X, p)*(∏ q ∈ Y, (q-1))
      (M < L ∧ ∃ z ∈ P \ X, (∀ p ∈ P \ X, z ≤ p) ∧ (L-M)*z ≤ (P \ X).card*L + M) ∨
      (L < M ∧ ∃ z ∈ Q \ Y, (∀ q ∈ Q \ Y, z ≤ q) ∧ (M-L)*z ≤ (Q \ Y).card*M + L)) →
    ∀ u v : ℕ, 0 < u → 0 < v → ¬ 2 ∣ u → ¬ 2 ∣ v → u ∣ V → v ∣ T →
    V*v = 2*(T*u) →
    (∀ Y ⊆ Q, ∀ n : ℕ, n ∣ (∏ q ∈ Y, (q-1)) → n.Coprime u → 2^(Q \ Y).card*n ∣ 2*T) →
    (∀ X ⊆ P, ∀ n : ℕ, n ∣ (∏ p ∈ X, (p-1)) → n.Coprime v → 2^(P \ X).card*n ∣ V) →
    let a := (∏ p ∈ P, p)*u
    let b := (∏ q ∈ Q, q)*v
    a.primeFactors = P → b.primeFactors = Q → (b = 2*a+1 ∨ b+1 = 2*a) →
    (4*a+b).totient ≠ 2*(2*b-a).totient

lemma retain {P Q Y : Finset ℕ} (sub : Y ⊆ Q)
    (h : (∏ p ∈ P, (p-1))*(∏ p ∈ Q, p) < (∏ p ∈ Q, (p-1))*(∏ p ∈ P, p)) :
    (∏ p ∈ P, (p-1))*(∏ p ∈ Y, p) < (∏ p ∈ Y, (p-1))*(∏ p ∈ P, p) := by
  rw [cut_prod sub (fun p => p), cut_prod sub (fun p => p-1)] at h
  by_contra! bad
  have le : (∏ p ∈ Q \ Y, (p-1)) ≤ ∏ p ∈ Q \ Y, p :=
    Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)
  apply (not_le_of_gt h)
  calc
    _ = ((∏ p ∈ Y, (p-1))*(∏ p ∈ P, p))*(∏ p ∈ Q \ Y, (p-1)) := by ac_rfl
    _ ≤ ((∏ p ∈ P, (p-1))*(∏ p ∈ Y, p))*(∏ p ∈ Q \ Y, p) :=
      Nat.mul_le_mul bad le
    _ = _ := by ac_rfl

theorem three_remaining {P Q : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hc : P.card = 3) (h3 : 3 ∈ Q)
    (h : (∏ p ∈ P, (p-1))*(∏ p ∈ Q, p) < (∏ p ∈ Q, (p-1))*(∏ p ∈ P, p)) :
    ∃ s : ℕ, s.Prime ∧ 7 < s ∧ s < 36 ∧ P = {5,7,s} ∧
      ∀ r ∈ Q, r ≠ 3 → 35*s < (36-s)*r := by
  have small := retain (show ({3} : Finset ℕ) ⊆ Q from singleton_subset_iff.mpr h3) h
  simp only [prod_singleton] at small
  obtain ⟨s, ps, lo, hi, shape⟩ := triple hp hc (by omega)
  refine ⟨s, ps, lo, hi, shape, ?_⟩
  intro r hr ne
  have sub : ({3,r} : Finset ℕ) ⊆ Q := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have e := retain sub h
  obtain ⟨prodA, prodT⟩ := q_products lo
  have three : 3 ∉ ({r} : Finset ℕ) := by simp [Ne.symm ne]
  rw [shape, prodA, prodT, prod_insert three, prod_insert three,
    prod_singleton, prod_singleton] at e
  have pos : 1 ≤ r := by
    by_contra! hn
    have z : r = 0 := by omega
    simp [z] at e
  have s1 : s-1+1 = s := by omega
  have r1 : r-1+1 = r := by omega
  have s2 : 36-s+s = 36 := by omega
  have es := congrArg (fun x : ℕ => x*r) s1
  have er := congrArg (fun x : ℕ => s*x) r1
  have et := congrArg (fun x : ℕ => x*r) s2
  change 24*(s-1)*(3*r) < 2*(r-1)*(35*s) at e
  nlinarith only [es,er,et,e]

-- The unit gap disappears by rounding. Neither block needs a pairing.
theorem round_blocks {m n X Y F G : ℕ} (proper : G < Y)
    (ratio : X*G ≤ Y*F) (gap : n*Y ≤ m*X+1) : n*G ≤ m*F := by
  by_contra! h
  have bad : (m*F+1)*Y ≤ n*G*Y := Nat.mul_le_mul_right Y h
  have strict : n*G*Y < (m*F+1)*Y := by
    calc
      n*G*Y = n*Y*G := by ac_rfl
      _ ≤ (m*X+1)*G := Nat.mul_le_mul_right G gap
      _ = m*(X*G)+G := by ring
      _ < m*(Y*F)+Y := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left m ratio) proper
      _ = _ := by ring
  exact (not_le_of_gt strict) bad

-- P,Q are the remaining prime supports. X,Y are removed products,
-- and F,G are the corresponding products of prime predecessors.
theorem delete_blocks {P Q : Finset ℕ} {a b X Y F G : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ Q, q.Prime)
    (dis : Disjoint P Q) (ne : (P ∪ Q).Nonempty)
    (pos : 0 < a*F) (proper : G < Y) (ratio : X*G ≤ Y*F)
    (eq : b*(∏ p ∈ Q, (p-1))*G = a*(∏ p ∈ P, (p-1))*F)
    (gap : b*(∏ p ∈ Q, p)*Y ≤ a*(∏ p ∈ P, p)*X+1) :
    (∏ p ∈ P, (p-1))*(∏ p ∈ Q, p) < (∏ p ∈ Q, (p-1))*(∏ p ∈ P, p) := by
  apply lt_of_le_of_ne _ (sep hp hq dis ne)
  have e := round_blocks proper ratio gap
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = (a*(∏ p ∈ P, (p-1))*F)*(∏ p ∈ Q, p) := by ac_rfl
    _ = (b*(∏ p ∈ Q, (p-1))*G)*(∏ p ∈ Q, p) := by rw [eq]
    _ = (∏ p ∈ Q, (p-1))*(b*(∏ p ∈ Q, p)*G) := by ac_rfl
    _ ≤ (∏ p ∈ Q, (p-1))*(a*(∏ p ∈ P, p)*F) := Nat.mul_le_mul_left _ e
    _ = _ := by ac_rfl

-- Among distinct integers at most z, the final consecutive segment
-- gives the largest product of (p-1)/p. This form avoids division.
lemma pack (S : Finset ℕ) {z : ℕ} (pos : ∀ p ∈ S, 0 < p)
    (top : ∀ p ∈ S, p ≤ z) :
    z*(∏ p ∈ S, (p-1)) + S.card*(∏ p ∈ S, p) ≤ z*(∏ p ∈ S, p) := by
  induction S using Finset.induction_on_max generalizing z with
  | empty => simp
  | insert a S lt ih =>
    have na : a ∉ S := fun h => (Nat.lt_irrefl a) (lt a h)
    have pa := pos a (mem_insert_self a S)
    have az := top a (mem_insert_self a S)
    have e := ih (fun p h => pos p (mem_insert_of_mem h))
      (z := a-1) (fun p h => Nat.le_sub_one_of_lt (lt p h))
    rw [prod_insert na, prod_insert na, card_insert_of_notMem na]
    let R := ∏ p ∈ S, (p-1)
    let H := ∏ p ∈ S, p
    have le : R ≤ H := Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)
    have l : (a-1)*R ≤ a*H := Nat.mul_le_mul (Nat.sub_le _ _) le
    have u := Nat.mul_le_mul_left a e
    have v := Nat.mul_le_mul_left (z-a) l
    have id₁ : (a-1)*H+H = a*H := by rw [← Nat.succ_mul, show (a-1).succ = a by omega]
    have id₂ : z-a+a = z := Nat.sub_add_cancel az
    change z*((a-1)*R)+(S.card+1)*(a*H) ≤ z*(a*H)
    change a*((a-1)*R + S.card*H) ≤ a*((a-1)*H) at u
    have id₃ := congrArg (fun w : ℕ => a*w) id₁
    have id₄ := congrArg (fun w : ℕ => w*((a-1)*R)) id₂
    have id₅ := congrArg (fun w : ℕ => w*(a*H)) id₂
    nlinarith only [u,v,id₃,id₄,id₅]

lemma transfer {U W H R z n : ℕ} (pz : 0 < z)
    (e : W*H < U*R) (le : z*R+n*H ≤ z*H) :
    U*n < (U-W)*z := by
  have l := Nat.mul_le_mul_left U le
  have s := Nat.mul_lt_mul_of_pos_left e pz
  have d : U ≤ U-W+W := by omega
  have h := Nat.mul_le_mul_right (z*H) d
  by_contra! bad
  have b := Nat.mul_le_mul_right H bad
  nlinarith only [l,s,h,b]

-- Any subset left on the side of 3 after deleting a smaller prime.
theorem rank_bound {s z : ℕ} {Q S : Finset ℕ} (lo : 7 < s) (hi : s < 36)
    (hq : ∀ p ∈ Q, p.Prime) (h3 : 3 ∈ Q) (sub : S ⊆ Q) (hnot : 3 ∉ S)
    (pz : 0 < z) (top : ∀ p ∈ S, p ≤ z)
    (order : (∏ p ∈ ({5,7,s} : Finset ℕ), (p-1))*(∏ p ∈ Q, p) <
      (∏ p ∈ Q, (p-1))*(∏ p ∈ ({5,7,s} : Finset ℕ), p)) :
    35*s*S.card < (36-s)*z := by
  have incl : insert 3 S ⊆ Q := insert_subset h3 sub
  have e := retain incl order
  obtain ⟨prodA, prodT⟩ := q_products lo
  rw [prodA, prodT, prod_insert hnot, prod_insert hnot] at e
  have pos : ∀ p ∈ S, 0 < p := fun p h => (hq p (sub h)).pos
  have cmp : (36*(s-1))*(∏ p ∈ S, p) < (35*s)*(∏ p ∈ S, (p-1)) := by
    change 24*(s-1)*(3*(∏ p ∈ S, p)) < 2*(∏ p ∈ S, (p-1))*(35*s) at e
    nlinarith only [e]
  have gap : 35*s-36*(s-1) = 36-s := by omega
  rw [← gap]
  exact transfer pz cmp (pack S pos top)

-- Apply the block rule to the original supports before any deletion.
-- a,b absorb the multipliers and the factor of two on the relevant side.
theorem full_rank {P Q : Finset ℕ} {a b t q : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p) (hc : P.card = 4)
    (hq : ∀ p ∈ Q, p.Prime) (dis : Disjoint P Q) (h3 : 3 ∈ Q)
    (ht : t ∈ P) (hm : q ∈ Q) (low : 3 < q) (qt : q < t)
    (pa : 0 < a)
    (eq : b*(∏ p ∈ Q, (p-1)) = a*(∏ p ∈ P, (p-1)))
    (gap : b*(∏ p ∈ Q, p) ≤ a*(∏ p ∈ P, p)+1) :
    ∃ s : ℕ, s.Prime ∧ 7 < s ∧ s < 36 ∧ P = insert t {5,7,s} ∧
      ∀ S ⊆ Q.erase q, 3 ∉ S → ∀ z : ℕ, 0 < z → (∀ p ∈ S, p ≤ z) →
        35*s*S.card < (36-s)*z := by
  let X := P.erase t
  let Y := Q.erase q
  have pos : 0 < a*(t-1) := Nat.mul_pos pa (by omega)
  have ratio : t*(q-1) ≤ q*(t-1) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, Nat.mul_comm t q]
    omega
  have subX : X ⊆ P := erase_subset t P
  have subY : Y ⊆ Q := erase_subset q Q
  have hX (p : ℕ) (h : p ∈ X) := hp p (subX h)
  have hY (p : ℕ) (h : p ∈ Y) := hq p (subY h)
  have hy : 3 ∈ Y := mem_erase.mpr ⟨by omega, h3⟩
  have hcX : X.card = 3 := by
    unfold X
    rw [card_erase_of_mem ht, hc]
  have peel (S : Finset ℕ) (r m : ℕ) (hr : r ∈ S) (f : ℕ → ℕ) :
      m*(∏ p ∈ S.erase r, f p)*f r = m*(∏ p ∈ S, f p) := by
    rw [← mul_prod_erase S f hr]
    ac_rfl
  have left : b*(∏ p ∈ Y, (p-1))*(q-1) = a*(∏ p ∈ X, (p-1))*(t-1) := by
    unfold X Y
    rw [peel Q q b hm (fun p => p-1), peel P t a ht (fun p => p-1)]
    exact eq
  have right : b*(∏ p ∈ Y, p)*q ≤ a*(∏ p ∈ X, p)*t+1 := by
    unfold X Y
    rw [peel Q q b hm (fun p => p), peel P t a ht (fun p => p)]
    exact gap
  have order := delete_blocks (fun p h => (hX p h).1) hY
    (Disjoint.mono_right subY (Disjoint.mono_left subX dis))
    ⟨3, mem_union.mpr (.inr hy)⟩ pos (show q-1 < q by omega) ratio left right
  obtain ⟨s, ps, lo, hi, shape, _⟩ := three_remaining hX hcX hy order
  have recover : P = insert t {5,7,s} := by
    rw [← shape]
    exact (insert_erase ht).symm
  refine ⟨s, ps, lo, hi, recover, ?_⟩
  intro S sub ne z pz top
  rw [shape] at order
  exact rank_bound lo hi hY hy sub ne pz top order

-- Compare the two complementary parts of any cut. A decrease on one
-- block forces a strict increase on the other, even for unequal sizes.
lemma cut_direction {P Q X Y : Finset ℕ} {a b : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ p ∈ Q, p.Prime) (dis : Disjoint P Q)
    (pa : 0 < a) (eq : a*(∏ p ∈ P, (p-1)) = b*(∏ p ∈ Q, (p-1)))
    (gap : b*(∏ p ∈ Q, p) ≤ a*(∏ p ∈ P, p)+1)
    (hx : X ⊆ P) (hy : Y ⊆ Q) (ne : (X ∪ Y).Nonempty)
    (order : (∏ p ∈ Q \ Y, (p-1))*(∏ p ∈ P \ X, p) <
      (∏ p ∈ P \ X, (p-1))*(∏ p ∈ Q \ Y, p)) :
    (∏ p ∈ X, (p-1))*(∏ p ∈ Y, p) < (∏ p ∈ Y, (p-1))*(∏ p ∈ X, p) := by
  have pos : 0 < a*(∏ p ∈ P \ X, (p-1)) :=
    Nat.mul_pos pa (Finset.prod_pos fun p h =>
      Nat.sub_pos_of_lt (hp p (mem_sdiff.mp h).1).one_lt)
  have proper : (∏ p ∈ Q \ Y, (p-1)) < ∏ p ∈ Q \ Y, p := by
    by_contra! h
    apply (not_le_of_gt order)
    rw [Nat.mul_comm (∏ p ∈ Q \ Y, (p-1))]
    exact Nat.mul_le_mul (Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)) h
  rw [cut_prod hx (fun p => p-1), cut_prod hy (fun p => p-1),
    ← Nat.mul_assoc, ← Nat.mul_assoc] at eq
  rw [cut_prod hx (fun p => p), cut_prod hy (fun p => p),
    ← Nat.mul_assoc, ← Nat.mul_assoc] at gap
  rw [Nat.mul_comm (∏ p ∈ Q \ Y, (p-1)), Nat.mul_comm (∏ p ∈ P \ X, (p-1))] at order
  exact delete_blocks (fun p h => hp p (hx h)) (fun p h => hq p (hy h))
    (Disjoint.mono_right hy (Disjoint.mono_left hx dis)) ne pos proper order.le eq.symm gap

theorem complementary {P Q : Finset ℕ} {a b : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ p ∈ Q, p.Prime) (dis : Disjoint P Q)
    (pa : 0 < a) (pb : 0 < b)
    (eq : a*(∏ p ∈ P, (p-1)) = b*(∏ p ∈ Q, (p-1)))
    (le : b*(∏ p ∈ Q, p) ≤ a*(∏ p ∈ P, p)+1)
    (ge : a*(∏ p ∈ P, p) ≤ b*(∏ p ∈ Q, p)+1) :
    ∀ X ⊆ P, ∀ Y ⊆ Q, (X ∪ Y).Nonempty → (X ≠ P ∨ Y ≠ Q) →
      ((∏ p ∈ X, (p-1))*(∏ p ∈ Y, p) < (∏ p ∈ Y, (p-1))*(∏ p ∈ X, p) ↔
       (∏ p ∈ Q \ Y, (p-1))*(∏ p ∈ P \ X, p) <
       (∏ p ∈ P \ X, (p-1))*(∏ p ∈ Q \ Y, p)) := by
  intro X hx Y hy ne missing
  constructor
  · intro order
    have d : Disjoint (P \ X) (Q \ Y) :=
      Disjoint.mono_right sdiff_subset (Disjoint.mono_left sdiff_subset dis)
    have nonempty : ((P \ X) ∪ (Q \ Y)).Nonempty := by
      rcases cut_ne missing hx hy with ⟨p,h⟩ | ⟨p,h⟩
      · exact ⟨p, mem_union.mpr (.inl h)⟩
      · exact ⟨p, mem_union.mpr (.inr h)⟩
    have diff := sep (P := P \ X) (Q := Q \ Y)
      (fun p h => hp p (mem_sdiff.mp h).1) (fun p h => hq p (mem_sdiff.mp h).1)
      d nonempty
    rcases lt_or_gt_of_ne diff with bad | good
    · have swapped : (Y ∪ X).Nonempty := by rw [union_comm]; exact ne
      exact False.elim ((not_lt_of_ge order.le)
        (cut_direction hq hp dis.symm pb eq.symm ge hy hx swapped bad))
    · exact good
  · exact cut_direction hp hq dis pa eq le hx hy ne

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H2_R1.H2 := by
  intro small large P Q hp hq dis h3 pc qc T V density capQ capP rule
    u v pu pv ou ov du dv eq chargeQ chargeP a b ha hb gap
  have bal : (2*u)*(∏ p ∈ P, (p-1)) = v*(∏ p ∈ Q, (p-1)) := by
    change 2*u*T = v*V
    calc
      _ = 2*(T*u) := by ac_rfl
      _ = V*v := eq.symm
      _ = _ := Nat.mul_comm _ _
  have ea : (2*u)*(∏ p ∈ P, p) = 2*a := by unfold a; ac_rfl
  have eb : v*(∏ p ∈ Q, p) = b := by unfold b; ac_rfl
  have le : v*(∏ p ∈ Q, p) ≤ (2*u)*(∏ p ∈ P, p)+1 := by rw [ea,eb]; omega
  have ge : (2*u)*(∏ p ∈ P, p) ≤ v*(∏ p ∈ Q, p)+1 := by rw [ea,eb]; omega
  have pos : 0 < 2*u := by omega
  have cuts := complementary (P := P) (Q := Q) (fun p h => (hp p h).1)
    (fun p h => (hq p h).1) dis pos pv bal le ge
  by_cases four : P.card = 4
  · have ranks := fun t (ht : t ∈ P) q (h : q ∈ Q) low qt =>
      full_rank hp four (fun p h => (hq p h).1) dis h3 ht h low qt pos bal.symm le
    exact small P Q hp hq dis h3 four qc cuts ranks density capQ capP rule
      u v pu pv ou ov du dv eq chargeQ chargeP ha hb gap
  · exact large P Q hp hq dis h3 (by omega) qc cuts density capQ capP rule
      u v pu pv ou ov du dv eq chargeQ chargeP ha hb gap

end OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H2_R1_H2_R1
