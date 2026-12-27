import OMAReductions.R_oeis_a318988_R2_H3_R1_H3_R1_H1_R1

-- Reduction oeis-a318988.R2.H3.R1.H3.R1.H1.R1.H2.R1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A318988
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/375087
-- Bound the next omitted prime after any partial choice of the two supports.
-- The strict estimate needs two primes still missing in total.
-- Both second-totient exclusions remain open.

namespace OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H1_R1_H2_R1

open Nat Finset
open OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ q ∈ Q, q.Prime ∧ 3 < q) →
    Disjoint P Q → 3 ∈ P → 2 ≤ P.card → 4 ≤ Q.card → P.card + Q.card ≤ 8 →
    (∀ X ⊆ P, ∀ Y ⊆ Q, 2 ≤ (P \ X).card + (Q \ Y).card →
      let L := (∏ p ∈ X, (p-1))*(∏ q ∈ Y, q)
      let R := (∏ q ∈ Y, (q-1))*(∏ p ∈ X, p)
      (R < L → ∀ z : ℕ, 0 < z → (∀ p ∈ P \ X, z ≤ p) →
        z*L < z*R + (P \ X).card*L) ∧
      (L < R → ∀ z : ℕ, 0 < z → (∀ q ∈ Q \ Y, z ≤ q) →
        z*R < z*L + (Q \ Y).card*R)) →
    let B := ∏ q ∈ Q, q
    let V := ∏ q ∈ Q, (q-1)
    let T := ∏ p ∈ P, (p-1)
    let S := P.erase 3
    3*V < 2*B → 2^(P.card+1) ∣ V →
    2^(Q.card + (Q.filter (fun q => q % 4 = 1)).card) ∣ 2*T →
    ∀ u v : ℕ, 0 < u → u ∣ V → ¬ 2 ∣ u → 0 < v → ¬ 2 ∣ v → V*v = 2*(T*u) →
    (∀ z ∈ S,
      let L := S.filter (· < z)
      let m := (S.filter (z ≤ ·)).card
      let A := 4*u*B*(∏ p ∈ L, (p-1))
      let C := 6*u*V*(∏ p ∈ L, p)
      C < A ∧ (A-C)*z ≤ m*A + V ∧
        (m = 1 → z = (A+V)/(A-C) ∨ z = (A-V)/(A-C))) →
    let a := (∏ p ∈ P, p)*u
    let b := B*v
    a.primeFactors = P → b.primeFactors = Q → (b = 2*a+1 ∨ b+1 = 2*a) →
    (4*a+b).totient ≠ 2*(2*b-a).totient

def H2 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ q ∈ Q, q.Prime ∧ 3 < q) →
    Disjoint P Q → 3 ∈ P → 2 ≤ P.card → 4 ≤ Q.card → 9 ≤ P.card + Q.card →
    (∀ X ⊆ P, ∀ Y ⊆ Q, 2 ≤ (P \ X).card + (Q \ Y).card →
      let L := (∏ p ∈ X, (p-1))*(∏ q ∈ Y, q)
      let R := (∏ q ∈ Y, (q-1))*(∏ p ∈ X, p)
      (R < L → ∀ z : ℕ, 0 < z → (∀ p ∈ P \ X, z ≤ p) →
        z*L < z*R + (P \ X).card*L) ∧
      (L < R → ∀ z : ℕ, 0 < z → (∀ q ∈ Q \ Y, z ≤ q) →
        z*R < z*L + (Q \ Y).card*R)) →
    let B := ∏ q ∈ Q, q
    let V := ∏ q ∈ Q, (q-1)
    let T := ∏ p ∈ P, (p-1)
    let S := P.erase 3
    3*V < 2*B → 2^(P.card+1) ∣ V →
    2^(Q.card + (Q.filter (fun q => q % 4 = 1)).card) ∣ 2*T →
    ∀ u v : ℕ, 0 < u → u ∣ V → ¬ 2 ∣ u → 0 < v → ¬ 2 ∣ v → V*v = 2*(T*u) →
    (∀ z ∈ S,
      let L := S.filter (· < z)
      let m := (S.filter (z ≤ ·)).card
      let A := 4*u*B*(∏ p ∈ L, (p-1))
      let C := 6*u*V*(∏ p ∈ L, p)
      C < A ∧ (A-C)*z ≤ m*A + V ∧
        (m = 1 → z = (A+V)/(A-C) ∨ z = (A-V)/(A-C))) →
    let a := (∏ p ∈ P, p)*u
    let b := B*v
    a.primeFactors = P → b.primeFactors = Q → (b = 2*a+1 ∨ b+1 = 2*a) →
    (4*a+b).totient ≠ 2*(2*b-a).totient

-- A nonempty tail has product at least z. Inserting a prime therefore
-- leaves enough room for a correction of z once the size reaches two.
lemma loss_core {S : Finset ℕ} {z : ℕ} (hz : 1 ≤ z)
    (low : ∀ p ∈ S, z ≤ p) :
    ∀ b : ℕ, b ≤ S.card-1 →
      z*(∏ p ∈ S, p) + b*z ≤
        z*(∏ p ∈ S, (p-1)) + S.card*(∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty =>
    intro b hb
    simp at hb
    simp [hb]
  | @insert a S ha ih =>
    intro b hb
    have az := low a (mem_insert_self _ _)
    have sub (p : ℕ) (hp : p ∈ S) :=
      low p (mem_insert_of_mem hp)
    let A := ∏ p ∈ S, p
    let T := ∏ p ∈ S, (p-1)
    have prev : z*A ≤ z*T + S.card*A := by
      simpa only [zero_mul, add_zero] using ih sub 0 (Nat.zero_le _)
    rw [card_insert_of_notMem ha] at hb
    have slack : b*z ≤ S.card*A := by
      rcases S.eq_empty_or_nonempty with he | ⟨p, hp⟩
      · rw [he, card_empty] at hb
        rw [show b = 0 by omega, zero_mul]
        exact Nat.zero_le _
      · have pos : 0 < A :=
          Finset.prod_pos fun q hq => hz.trans (sub q hq)
        have dv : p ∣ A := Finset.dvd_prod_of_mem (fun q => q) hp
        exact Nat.mul_le_mul (by omega) ((sub p hp).trans (Nat.le_of_dvd pos dv))
    have step (x : ℕ) : (a-1)*x+x = a*x := by
      rw [← Nat.succ_mul, show (a-1).succ = a by omega]
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    change z*(a*A)+b*z ≤ z*((a-1)*T)+(S.card+1)*(a*A)
    nlinarith only [Nat.mul_le_mul_left (a-1) prev,
      Nat.mul_le_mul_right A az, slack, step (z*A), step (S.card*A)]

lemma strict_transfer {z L R m G H c : ℕ} (hz : 0 < z)
    (h₁ : L*G < R*H + c*L)
    (h₂ : z*H + c*z ≤ z*G + m*H) :
    z*L < z*R + m*L := by
  by_contra! h
  nlinarith only [Nat.mul_lt_mul_of_pos_left h₁ hz, Nat.mul_le_mul_right L h₂,
    Nat.mul_le_mul_right H h]

lemma parts {P X : Finset ℕ} (hx : X ⊆ P) (f : ℕ → ℕ) :
    (∏ p ∈ P, f p) = (∏ p ∈ X, f p)*(∏ p ∈ P \ X, f p) := by
  rw [Nat.mul_comm, Finset.prod_sdiff hx]

lemma pred_lt {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (ne : S.Nonempty) :
    (∏ p ∈ S, (p-1)) < ∏ p ∈ S, p := by
  obtain ⟨p, h⟩ := ne
  have pos : 0 < ∏ q ∈ S.erase p, q :=
    Finset.prod_pos fun q hq => (hp q (mem_of_mem_erase hq)).pos
  rw [← mul_prod_erase S (fun q => q-1) h, ← mul_prod_erase S (fun q => q) h]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (p-1)
    (show (∏ q ∈ S.erase p, (q-1)) ≤ ∏ q ∈ S.erase p, q from
      Finset.prod_le_prod' fun q _ => Nat.sub_le q 1))
    (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (hp p h).pos (by decide)) pos)

-- Compare the two omitted products before applying the loss estimate.
-- If K < J, the drop on that side already absorbs the affine error.
-- If K = J, two primes remain on the first side, so use the correction.
lemma unit_bound {α β T V A B G H K J z m : ℕ}
    (pa : 0 < α) (pb : 0 < β) (pt : 0 < T) (pv : 0 < V)
    (pz : 0 < z) (vb : V < B)
    (bal : α*T*G = β*V*K) (gap : β*B*J ≤ α*A*H+1)
    (drop : K < J ∨ (K ≤ J ∧ 2 ≤ m))
    (loss : ∀ c : ℕ, c ≤ m-1 → z*H+c*z ≤ z*G+m*H) :
    z*(T*B) < z*(V*A) + m*(T*B) := by
  have eq := congrArg (fun x : ℕ => x*B) bal
  change α*T*G*B = β*V*K*B at eq
  rcases drop with lt | ⟨le,two⟩
  · have step := Nat.mul_le_mul_left (β*B) (show K+1 ≤ J from lt)
    have big : 2 ≤ β*B := by
      have := Nat.mul_le_mul_right B (show 1 ≤ β from pb)
      omega
    have sharp : β*B*K < α*A*H := by
      rw [Nat.mul_add, Nat.mul_one] at step
      omega
    have h : (T*B)*G < (V*A)*H + 0*(T*B) := by
      by_contra! h
      nlinarith only [eq, Nat.mul_lt_mul_of_pos_right sharp pv, Nat.mul_le_mul_left α h]
    exact strict_transfer pz h (loss 0 (Nat.zero_le _))
  · have weak := (Nat.mul_le_mul_left (β*B) le).trans gap
    have small : V < α*T*B := by
      have s : 1 ≤ α*T := Nat.mul_pos pa pt
      exact vb.trans_le (by simpa using Nat.mul_le_mul_right B s)
    have h : (T*B)*G < (V*A)*H + 1*(T*B) := by
      by_contra! h
      nlinarith only [eq, Nat.mul_le_mul_right V weak, small, Nat.mul_le_mul_left α h]
    exact strict_transfer pz h (loss 1 (by omega))

lemma direction {P Q X Y : Finset ℕ} {a b : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ p ∈ Q, p.Prime)
    (pa : 0 < a) (pb : 0 < b)
    (eq : a*(∏ p ∈ P, (p-1)) = b*(∏ p ∈ Q, (p-1)))
    (gap : b*(∏ p ∈ Q, p) ≤ a*(∏ p ∈ P, p)+1)
    (hx : X ⊆ P) (hy : Y ⊆ Q) (many : 2 ≤ (P \ X).card + (Q \ Y).card) :
    let L := (∏ p ∈ X, (p-1))*(∏ q ∈ Y, q)
    let R := (∏ q ∈ Y, (q-1))*(∏ p ∈ X, p)
    R < L → ∀ z : ℕ, 0 < z → (∀ p ∈ P \ X, z ≤ p) →
      z*L < z*R+(P \ X).card*L := by
  intro L R ord z pz low
  have ne : Y.Nonempty := by
    rcases Y.eq_empty_or_nonempty with e | e
    · unfold L R at ord
      rw [e, prod_empty, prod_empty, one_mul, mul_one] at ord
      exact False.elim ((not_le_of_gt ord) (Finset.prod_le_prod' fun p _ => Nat.sub_le p 1))
    · exact e
  have vs := pred_lt (fun q h => hq q (hy h)) ne
  have pt : 0 < ∏ p ∈ X, (p-1) :=
    Finset.prod_pos fun p h => Nat.sub_pos_of_lt (hp p (hx h)).one_lt
  have pv : 0 < ∏ q ∈ Y, (q-1) :=
    Finset.prod_pos fun q h => Nat.sub_pos_of_lt (hq q (hy h)).one_lt
  rw [parts hx (fun p => p-1), parts hy (fun p => p-1),
    ← Nat.mul_assoc, ← Nat.mul_assoc] at eq
  rw [parts hx (fun p => p), parts hy (fun p => p),
    ← Nat.mul_assoc, ← Nat.mul_assoc] at gap
  refine unit_bound pa pb pt pv pz vs eq gap ?_ (loss_core pz low)
  rcases (Q \ Y).eq_empty_or_nonempty with h | h
  · right
    rw [h, card_empty] at many
    rw [h, prod_empty, prod_empty]
    exact ⟨le_rfl, by omega⟩
  · left
    exact pred_lt (fun q hq' => hq q (mem_sdiff.mp hq').1) h

lemma powers {Q : Finset ℕ} (hq : ∀ q ∈ Q, q.Prime ∧ 3 < q) :
    2^(Q.card + (Q.filter (fun q => q % 4 = 1)).card) ∣ ∏ q ∈ Q, (q-1) := by
  have h : (∏ q ∈ Q, (2 : ℕ)*(if q % 4 = 1 then 2 else 1)) ∣ ∏ q ∈ Q, (q-1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq'
    obtain ⟨pq,big⟩ := hq q hq'
    have odd : ¬ 2 ∣ q := by
      intro d
      rcases (Nat.dvd_prime pq).mp d with e | e <;> omega
    split <;> omega
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
    Finset.prod_const, ← pow_add] at h
  exact h

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H1_R1.H2 := by
  intro small large P Q hp hq dis h3 pc qc B V T S density cnt
    u v pu dv ou pv ov eq bounds a b ha hb gap
  have cap : 2^(Q.card + (Q.filter (fun q => q % 4 = 1)).card) ∣ 2*T :=
    (capacity (P := P) ou ov eq _).mp (powers hq)
  have bal : (2*u)*(∏ p ∈ P, (p-1)) = v*(∏ p ∈ Q, (p-1)) := by
    change 2*u*T = v*V
    calc
      _ = 2*(T*u) := by ac_rfl
      _ = V*v := eq.symm
      _ = _ := Nat.mul_comm _ _
  have ea : (2*u)*(∏ p ∈ P, p) = 2*a := by unfold a; ac_rfl
  have eb : v*(∏ p ∈ Q, p) = b := Nat.mul_comm v B
  have le : v*(∏ p ∈ Q, p) ≤ (2*u)*(∏ p ∈ P, p)+1 := by rw [ea,eb]; omega
  have ge : (2*u)*(∏ p ∈ P, p) ≤ v*(∏ p ∈ Q, p)+1 := by rw [ea,eb]; omega
  have pos : 0 < 2*u := by omega
  have primeP (p : ℕ) (h : p ∈ P) := (hp p h).1
  have primeQ (q : ℕ) (h : q ∈ Q) := (hq q h).1
  have both : ∀ X ⊆ P, ∀ Y ⊆ Q, 2 ≤ (P \ X).card + (Q \ Y).card →
      let L := (∏ p ∈ X, (p-1))*(∏ q ∈ Y, q)
      let R := (∏ q ∈ Y, (q-1))*(∏ p ∈ X, p)
      (R < L → ∀ z : ℕ, 0 < z → (∀ p ∈ P \ X, z ≤ p) →
        z*L < z*R + (P \ X).card*L) ∧
      (L < R → ∀ z : ℕ, 0 < z → (∀ q ∈ Q \ Y, z ≤ q) →
        z*R < z*L + (Q \ Y).card*R) := by
    intro X hx Y hy many
    exact ⟨direction primeP primeQ pos pv bal le hx hy many,
      direction primeQ primeP pv pos bal.symm ge hy hx (by omega)⟩
  rcases le_or_gt (P.card + Q.card) 8 with few | more
  · exact small P Q hp hq dis h3 pc qc few both density cnt cap
      u v pu dv ou pv ov eq bounds ha hb gap
  · exact large P Q hp hq dis h3 pc qc more both density cnt cap
      u v pu dv ou pv ov eq bounds ha hb gap

end OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H1_R1_H2_R1
