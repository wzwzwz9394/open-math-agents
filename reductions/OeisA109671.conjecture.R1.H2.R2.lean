import OMAReductions.R_OeisA109671_conjecture_R1

-- Reduction OeisA109671.conjecture.R1.H2.R2 of step OeisA109671.conjecture.R1.H2
-- Credit: @Dirac-sea1

/-!
Entry surplus on tripled prefixes of Angelini's sequence.

For each exceptional pair (u,r) we ask for tripled prefixes of length
L = 6 * 2^k - 1 with unbounded surplus mass(L) - q, where the incoming
walk position is 3*q+r. The entry need not be bounded. The threefold
transition transports a hit of z by the walk starting at q to 3*z+r.

The key point is the end of the interval. If both basic walks attain z
past the initial steps, they do so on every sufficiently large shell
[3*2^k, 6*2^k). Indeed, centers 45 and 177 copy a shell at costs 3 and 5.
The cost-3 copy is a suffix. A large incoming position can be transferred
to that suffix, retaining the surplus until the walk has synchronized.
The proof uses induction on the desired value, never on the size of
the incoming position. No bound on q alone enters the hypotheses.

Background: D. Larsen, Focusing Sequences and Self-Similarity (2020),
@kyka776 (R1), @amp2600 (focus doubling), @Haruzame0 and @perturbedmuffin
(on this sequence), @doncan-orozco (R3 two-walk reduction), and
@brownjasonlee (bounded-entry observation, 2026-12-25).
-/

namespace OMA.R_OeisA109671_conjecture_R1_H2_R2

open OeisA109671

def H1 : Prop :=
  let Z (u n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) u (fun t v =>
      if a (t+1) ≤ v then v-a (t+1) else v+a (t+1)) n
  let mass (n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun k v => v + a (k+1)) n
  ∀ A : Nat, ∃ B k q : Nat,
    (∀ j, 0 < j → j ≤ 6*2^k-1 → a (B+j)=3*a j) ∧
    Z 0 B = 3*q+0 ∧ q+A ≤ mass (6*2^k-1)

def H2 : Prop :=
  let Z (u n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) u (fun t v =>
      if a (t+1) ≤ v then v-a (t+1) else v+a (t+1)) n
  let mass (n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun k v => v + a (k+1)) n
  ∀ A : Nat, ∃ B k q : Nat,
    (∀ j, 0 < j → j ≤ 6*2^k-1 → a (B+j)=3*a j) ∧
    Z 0 B = 3*q+1 ∧ q+A ≤ mass (6*2^k-1)

def H3 : Prop :=
  let Z (u n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) u (fun t v =>
      if a (t+1) ≤ v then v-a (t+1) else v+a (t+1)) n
  let mass (n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun k v => v + a (k+1)) n
  ∀ A : Nat, ∃ B k q : Nat,
    (∀ j, 0 < j → j ≤ 6*2^k-1 → a (B+j)=3*a j) ∧
    Z 1 B = 3*q+1 ∧ q+A ≤ mass (6*2^k-1)

def H4 : Prop :=
  let Z (u n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) u (fun t v =>
      if a (t+1) ≤ v then v-a (t+1) else v+a (t+1)) n
  let mass (n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun k v => v + a (k+1)) n
  ∀ A : Nat, ∃ B k q : Nat,
    (∀ j, 0 < j → j ≤ 6*2^k-1 → a (B+j)=3*a j) ∧
    Z 1 B = 3*q+2 ∧ q+A ≤ mass (6*2^k-1)

section

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA109671_conjecture_R1.H2 := by
  intro input1 input2 input3 input4
  have one : a 1 = 1 := by rw [a.eq_def]; decide

  have dbl (n : Nat) : a (2 * n) = a n := by
    by_cases h : n = 0
    · rw [h]
    rw [a.eq_def (2*n), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 2*n/2 = n by omega]

  have odd (n : Nat) (h : 0 < n) :
      a (2*n+1) = if a (2*n-1) > a n then a (2*n-1) - a n else a (2*n-1) + a n := by
    rw [a.eq_def (2*n+1), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show (2*n+1-1)/2 = n by omega, show 2*n+1-2 = 2*n-1 by omega]

  have parity (n : Nat) : a n % 2 = if n % 3 = 0 then 0 else 1 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < 2
      · have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl
        · rw [a.eq_def]; decide
        · rw [one]; decide
      have : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
      obtain ⟨k, rfl | rfl⟩ := this
      · rw [dbl, ih k (by omega)]
        split <;> split <;> omega
      · have h₁ := ih k (by omega)
        have h₂ := ih (2*k-1) (by omega)
        rw [odd k (by omega)]
        have hr : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
        rcases hr with hr|hr|hr <;> split <;> split <;> split at h₁ <;> split at h₂ <;> omega

  let debt (n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun i v => max (2*a (i+1)-2) (v-a (i+1))) n
  have debtE (i : Nat) : debt (i+1) = max (2*a (i+1)-2) (debt i - a (i+1)) := by rfl

  have track (n : Nat) : a (2*n+1) ≤ debt n + 2 := by
    induction n with
    | zero => rw [show 2*0+1 = 1 by decide, one]; omega
    | succ n ih =>
      rw [odd _ (by omega), show 2*(n+1)-1 = 2*n+1 by omega, debtE]
      split <;> omega

  have refineDebt (n : Nat) :
      debt (2*n+1) ≤ max (2*a (2*n+1)-2) (debt n) := by
    induction n with
    | zero => change max (2*a 1-2) (0-a 1) ≤ max (2*a 1-2) 0; omega
    | succ n ih =>
      have step := odd (n+1) (by omega)
      rw [show 2*(n+1)-1 = 2*n+1 by omega] at step
      rw [debtE, show 2*(n+1) = 2*n+1+1 by omega,
          debtE (2*n+1), show 2*n+1+1 = 2*(n+1) by omega, dbl, debtE n]
      split at step <;> omega

  have reset (n : Nat) (hn : 0 < n) (ht : n%3=0) (hd : debt (n-1)=0) :
      a (2*n-1) = 1 ∧ debt (2*n-1) = 0 := by
    have h := track (n-1)
    have j := refineDebt (n-1)
    have p := parity (2*n-1)
    rw [show 2*(n-1)+1 = 2*n-1 by omega] at h j
    rw [if_neg (by omega)] at p
    omega

  have dyadic (n k : Nat) : a (n*2^k) = a n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2, dbl, ih]

  have seed (k : Nat) : a (3*2^k-1) = 1 ∧ debt (3*2^k-1) = 0 := by
    induction k with
    | zero =>
      unfold debt
      decide +kernel
    | succ k ih =>
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      exact reset _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega) ih.2


  have three : a 3 = 2 := by
    have h := odd 1 (by decide)
    simp [one] at h
    exact h

  have pos (n : Nat) (hn : 0 < n) : 0 < a n := by
    induction n using Nat.strongRecOn with
    | ind n rec =>
      by_cases he : n=1
      · rw [he,one]; decide
      rw [a.eq_def n, if_neg (by omega), if_neg he]
      have hp1 := rec (n/2) (by omega) (by omega)
      split
      · exact hp1
      have hp2 := rec ((n-1)/2) (by omega) (by omega)
      dsimp only
      split <;> omega

  have focused (B : Nat) (hb : 0 < B) (ht : B%3=0) (hd : debt (B-1)=0)
      (k : Nat) : debt (B*2^k-1)=0 := by
    induction k with
    | zero => simpa using hd
    | succ k ih =>
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      have ht' : B*2^k%3=0 := by rw [Nat.mul_mod, ht]; simp
      exact (reset _ (Nat.mul_pos hb (Nat.pow_pos (by decide))) ht' ih).2

  have hom (B k j : Nat) (hb : 0 < B) (ht : B%3=0) (hd : debt (B-1)=0)
      (h : 0 < j) (t : j < 2^k) : a (B*2^k+j) = (a B+1)*a j := by
    induction k generalizing j with
    | zero => simp at t; omega
    | succ k ih =>
      have m : B*2^(k+1) = 2*(B*2^k) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      have hp := Nat.mul_pos hb (Nat.pow_pos (n:=k) (by decide : 0<2))
      have d : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ, Nat.mul_comm]
      induction j using Nat.strongRecOn with
      | ind j prev =>
        have : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2,by omega⟩
        obtain ⟨i, rfl | rfl⟩ := this
        · rw [show B*2^(k+1)+2*i = 2*(B*2^k+i) by omega, dbl, dbl, ih _ (by omega) (by omega)]
        · by_cases hz : i=0
          · subst i
            have ht' : B*2^k%3=0 := by rw [Nat.mul_mod, ht]; simp
            have hs := (reset _ hp ht' (focused B hb ht hd k)).1
            have hpos := pos B hb
            change a (B*2^(k+1)+1) = (a B+1)*a 1
            rw [m, odd _ hp, hs, dyadic, one, Nat.mul_one, if_neg (by omega), Nat.add_comm]
          · have pi := prev (2*i-1) (by omega) (by omega) (by omega)
            rw [show B*2^(k+1)+(2*i+1) = 2*(B*2^k+i)+1 by omega, odd _ (by omega),
              show 2*(B*2^k+i)-1 = B*2^(k+1)+(2*i-1) by omega, pi,
              ih i (by omega) (by omega), odd i (by omega)]
            by_cases gt : a (2*i-1) > a i
            · rw [if_pos gt, if_pos (Nat.mul_lt_mul_of_pos_left gt (Nat.succ_pos _)), Nat.mul_sub]
            · rw [if_neg gt, if_neg (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ (Nat.le_of_not_gt gt))),
                Nat.mul_add]

  -- Identical focused triples have identical descendants.
  have copy (B C : Nat) (hb : 0 < B) (hc : 0 < C)
      (tb : B%3=0) (tc : C%3=0) (db : debt (B-1)=0) (dc : debt (C-1)=0)
      (init : ∀ j, j < 3 → a (B+j) = a (C+j))
      (k j : Nat) (hj : j < 3*2^k) :
      a (B*2^k+j) = a (C*2^k+j) := by
    induction k generalizing j with
    | zero => simpa using init j (by simpa using hj)
    | succ k ih =>
      have b : B*2^(k+1) = 2*(B*2^k) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      have c : C*2^(k+1) = 2*(C*2^k) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      have pb : 0 < B*2^k := Nat.mul_pos hb (Nat.pow_pos (by decide))
      have pc : 0 < C*2^k := Nat.mul_pos hc (Nat.pow_pos (by decide))
      have d : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ, Nat.mul_comm]
      induction j using Nat.strongRecOn with
      | ind j prev =>
        have : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2,by omega⟩
        obtain ⟨i, rfl | rfl⟩ := this
        · rw [show B*2^(k+1)+2*i = 2*(B*2^k+i) by omega,
              show C*2^(k+1)+2*i = 2*(C*2^k+i) by omega, dbl, dbl, ih _ (by omega)]
        · by_cases hz : i=0
          · subst i
            have h0 := init 0 (by decide)
            simp only [Nat.add_zero] at h0
            rw [hom B (k+1) 1 hb tb db (by decide) (by have : 0<2^k := Nat.pow_pos (by decide); omega),
                hom C (k+1) 1 hc tc dc (by decide) (by have : 0<2^k := Nat.pow_pos (by decide); omega), h0]
          · have pi := prev (2*i-1) (by omega) (by omega)
            rw [show B*2^(k+1)+(2*i+1) = 2*(B*2^k+i)+1 by omega,
                show C*2^(k+1)+(2*i+1) = 2*(C*2^k+i)+1 by omega,
                odd _ (by omega), odd (C*2^k+i) (by omega),
                show 2*(B*2^k+i)-1 = B*2^(k+1)+(2*i-1) by omega,
                show 2*(C*2^k+i)-1 = C*2^(k+1)+(2*i-1) by omega,
                pi, ih i (by omega)]

  have triple (k j : Nat) (h : 0 < j) (t : j < 2^k) :
      a (3*2^k+j) = 3*a j := by
    have r := hom 3 k j (by decide) (by decide) (seed 0).2 h t
    rw [three] at r
    exact r

  let Z (u n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) u (fun t v =>
      if a (t+1) ≤ v then v-a (t+1) else v+a (t+1)) n
  let mass (n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun k v => v + a (k+1)) n
  have Ze (u t : Nat) : Z u (t+1) =
      if a (t+1) ≤ Z u t then Z u t - a (t+1) else Z u t + a (t+1) := by rfl
  have Me (i : Nat) : mass (i+1) = mass i + a (i+1) := by rfl
  have zodd (k : Nat) : a (2*k+1) = Z 0 k + 1 := by
    induction k with
    | zero => exact one
    | succ k ih =>
      rw [odd _ (by omega), show 2*(k+1)-1=2*k+1 by omega, ih, Ze]
      split <;> split <;> omega

  have zbounded (u k : Nat) :
      Z u k ≤ max (debt k + 1) (u - mass k) := by
    induction k with
    | zero => change u ≤ max 1 (u-0); omega
    | succ k ih =>
      rw [Ze, debtE, Me]
      split <;> omega

  have zpay (x n : Nat) : Z (mass n+x) n = x := by
    induction n generalizing x with
    | zero => change 0+x=x; omega
    | succ n ih =>
      rw [Ze, Me, Nat.add_assoc, ih]
      split <;> omega

  have zparity (u n : Nat) : Z u n%2 = (u + mass n)%2 := by
    induction n with
    | zero => change u%2=(u+0)%2; omega
    | succ n ih =>
      rw [Me, Ze]
      split <;> omega

  have startZ (B : Nat) (hb : 0 < B) (ht : B%3=0) (hd : debt (B-1)=0)
      (u : Nat) (hu : u ≤ 1) : Z u (B-1) = u := by
    have h0 := (reset B hb ht hd).1
    have hz := zodd (B-1)
    rw [show 2*(B-1)+1=2*B-1 by omega, h0] at hz
    have ho := zparity 0 (B-1)
    have hp := zparity u (B-1)
    have hl := zbounded u (B-1)
    omega

  have moveZ (b c n u v : Nat)
      (he : Z u b = Z v c)
      (ha : ∀ i, i < n → a (b+1+i) = a (c+1+i)) :
      Z u (b+n) = Z v (c+n) ∧
      mass (b+n) + mass c = mass (c+n) + mass b := by
    induction n with
    | zero => simp [he, Nat.add_comm]
    | succ n ih =>
      obtain ⟨hz,hm⟩ := ih fun i hi => ha i (by omega)
      have hv := ha n (by omega)
      rw [show b+1+n=b+n+1 by omega,show c+1+n=c+n+1 by omega] at hv
      rw [← Nat.add_assoc,← Nat.add_assoc c n 1, Ze, Ze v (c+n), hz, Me (b+n), Me (c+n), hv]
      exact ⟨rfl,by omega⟩

  let good (b : Nat) : Prop := 0 < b ∧ b%3=0 ∧ debt (b-1)=0 ∧
      ∀ j, j < 3 → a (b+j) = a (3+j)

  have good3 : good 3 := by
    exact ⟨by decide, by decide, (seed 0).2, fun _ _ => rfl⟩

  -- A small lookup table certified against the recurrence at every index.
  let sample (i : Nat) := ([0,1,1,2,1,1,2,3,1,2,1,1,2,3,3,6,1,5,2,3,1,2,1,1,2,3,3,6,3,3,6,9,1,8,5,3,2,1,3,4,1,3,2,1,1,2,1,1,2,3,3,6,3,3,6,9,3,6,3,3,6,9,9,18,1,17,8,9,5,4,3,1,2,3,1,2,3,5,4,1,1,2,3,5,2,3,1,2,1,1,2,3,1,2,1,1,2,3,3,6,3,3,6,9,3,6,3,3,6,9,9,18,3,15,6,9,3,6,3,3,6,9,9,18,9,9,18,27,1,26,17,9,8,1,9,10,5,5,4,1,3,4,1,3,2,1,3,4,1,3,2,1,3,4,5,9,4,5,1,4,1,3,2,1,3,4,5,9,2,7,3,4,1,3,2,1,1,2,1,1,2] : List Nat)[i]?.getD 0

  let tabDebt (n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun i v => max (2*sample (i+1)-2) (v-sample (i+1))) n
  have tabDebtE (i : Nat) : tabDebt (i+1) = max (2*sample (i+1)-2) (tabDebt i - sample (i+1)) := by rfl

  let formula (i : Nat) : Nat :=
    if i=0 then 0 else if i=1 then 1 else if i%2=0 then sample (i/2)
    else if sample (i-2) > sample ((i-1)/2) then sample (i-2)-sample ((i-1)/2)
    else sample (i-2)+sample ((i-1)/2)
  have checkSample : ∀ i : Fin 180, sample i.val = formula i.val := by decide +kernel

  have checkDebt : tabDebt 176=0 ∧ tabDebt 44=0 := by decide +kernel

  have tabCorrect (i : Nat) (hi : i < 180) : a i = sample i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have t : sample i = formula i := checkSample ⟨i,hi⟩
      rw [t, a.eq_def i]
      unfold formula
      split
      · rfl
      split
      · rfl
      dsimp only
      rw [ih (i/2) (by omega) (by omega), ih (i-2) (by omega) (by omega),
          ih ((i-1)/2) (by omega) (by omega)]

  have tabDCorrect (i : Nat) (hi : i < 180) : debt i = tabDebt i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [debtE,tabDebtE,tabCorrect _ hi,ih (by omega)]

  have good45 : good 45 := by
    refine ⟨by decide,by decide,?_,?_⟩
    · rw [tabDCorrect _ (by decide)]
      exact checkDebt.2
    · intro j hj
      rw [tabCorrect _ (by omega),tabCorrect (3+j) (by omega)]
      have : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases this with rfl|rfl|rfl <;> decide +kernel

  have good177 : good 177 := by
    refine ⟨by decide,by decide,?_,?_⟩
    · rw [tabDCorrect _ (by decide)]
      exact checkDebt.1
    · intro j hj
      rw [tabCorrect _ (by omega),tabCorrect (3+j) (by omega)]
      have : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases this with rfl|rfl|rfl <;> decide +kernel

  let len (k : Nat) := 3*2^k
  let pre (b k : Nat) := b*2^k-1

  have loc (b k : Nat) (g : good b) :
      0 < b*2^k ∧ b*2^k%3=0 ∧ debt (pre b k)=0 ∧
      ∀ i, i < len k → a (pre b k+1+i) = a (pre 3 k+1+i) := by
    obtain ⟨h,t,d,w⟩ := g
    have p := Nat.mul_pos h (by exact Nat.pow_pos (by decide) : 0<2^k)
    refine ⟨p, by rw [Nat.mul_mod,t]; simp, focused _ h t d _, ?_⟩
    intro i hi
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    unfold pre
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    exact copy b 3 h good3.1 t good3.2.1 d good3.2.2.1 w k i hi

  let win (u z k : Nat) : Prop :=
    ∃ t, 0<t ∧ t ≤ len k ∧ Z u (pre 3 k+t) = z

  have winCopy {b k u z : Nat} (g : good b) (hu : u ≤ 1) (hit : win u z k) :
      ∃ t, 0<t ∧ t ≤ len k ∧ Z u (pre b k+t) = z := by
    obtain ⟨t,pt,ht,h⟩ := hit
    obtain ⟨p1,m1,d1,h1⟩ := loc b k g
    obtain ⟨p2,m2,d2,_⟩ := loc 3 k good3
    have he : Z u (pre b k) = Z u (pre 3 k) :=
      (startZ _ p1 m1 d1 u hu).trans (startZ _ p2 m2 d2 u hu).symm
    exact ⟨t,pt,ht,(moveZ _ _ t u u he (fun i hi => h1 i (by omega))).1.trans h⟩

  have jump3 {k u z : Nat} (hu : u ≤ 1) (h : win u z k) : win u z (k+3) := by
    obtain ⟨t,pt,ht,hw⟩ := winCopy good45 hu h
    unfold len at ht
    unfold pre at hw
    unfold win len pre
    rw [Nat.pow_add]
    refine ⟨21*2^k+t,by omega,by omega,?_⟩
    exact (congrArg (Z u) (by omega : 3*(2^k*2^3)-1+(21*2^k+t)=45*2^k-1+t)).trans hw

  have jump5 {k u z : Nat} (hu : u ≤ 1) (h : win u z k) : win u z (k+5) := by
    obtain ⟨t,pt,ht,hw⟩ := winCopy good177 hu h
    unfold len at ht
    unfold pre at hw
    unfold win len pre
    rw [Nat.pow_add]
    refine ⟨81*2^k+t,by omega,by omega,?_⟩
    exact (congrArg (Z u) (by omega : 3*(2^k*2^5)-1+(81*2^k+t)=177*2^k-1+t)).trans hw

  have future {k u z : Nat} (hu : u ≤ 1) (h : win u z k)
      (n : Nat) (hn : k+10 ≤ n) : win u z n := by
    have steps (j i : Nat) (hit : win u z j) : win u z (j + 3*i) := by
      induction i with
      | zero => simpa
      | succ i ih =>
        rw [show j + 3*(i+1)=j+3*i+3 by omega]
        exact jump3 hu ih
    have cases : (∃ i, n=k+3*i) ∨ (∃ i, n=k+5+3*i) ∨ (∃ i, n=k+5+5+3*i) := by
      have m : (n-k)%3=0 ∨ (n-k)%3=1 ∨ (n-k)%3=2 := by omega
      rcases m with m|m|m
      · exact Or.inl ⟨(n-k)/3, by omega⟩
      · exact Or.inr (Or.inr ⟨(n-k-10)/3,by omega⟩)
      · exact Or.inr (Or.inl ⟨(n-k-5)/3,by omega⟩)
    rcases cases with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · exact steps _ i h
    · exact steps _ i (jump5 hu h)
    · exact steps _ i (jump5 hu (jump5 hu h))

  let both (z : Nat) := ∀ u : Nat, u≤1 → ∃ n, 3≤n ∧ Z u n=z

  have window (n : Nat) (hn : 3≤n) : ∃ k, 3*2^k≤n ∧ n<6*2^k := by
    have h (l : Nat) (hl : n<6*2^l) : ∃ k, 3*2^k≤n ∧ n<6*2^k := by
      induction l with
      | zero => exact ⟨0,hn,hl⟩
      | succ l ih =>
        by_cases hlt : n<6*2^l
        · exact ih hlt
        · exact ⟨l+1, by rw [Nat.pow_succ]; omega, hl⟩
    exact h n (by have := Nat.lt_two_pow_self (n:=n); omega)

  have uniform {z : Nat} (hb : both z) :
      ∃ K, ∀ k ≥ K, ∀ u, u ≤ 1 → win u z k := by
    have hs (u : Nat) (hu : u≤1) : ∃ k, win u z k := by
      obtain ⟨n,hn,hz⟩ := hb u hu
      obtain ⟨k,hk,hk'⟩ := window n hn
      refine ⟨k,n-(3*2^k-1),by omega,by unfold len; omega,?_⟩
      unfold pre
      rw [show 3*2^k-1+(n-(3*2^k-1))=n by omega,hz]
    obtain ⟨k0,h0⟩ := hs 0 (by decide)
    obtain ⟨k1,h1⟩ := hs 1 (by decide)
    refine ⟨max k0 k1 + 10, ?_⟩
    intro k hk u hu
    have : u=0 ∨ u=1 := by omega
    rcases this with rfl|rfl
    · exact future (by decide) h0 k (by omega)
    · exact future (by decide) h1 k (by omega)

  let far (k : Nat) := pre 3 k + len k

  have massMono (i j : Nat) (h : i ≤ j) : mass i ≤ mass j := by
    induction j with
    | zero => exact Nat.le_of_eq (congrArg mass (show i=0 by omega))
    | succ j ih =>
      by_cases e : i=j+1
      · exact Nat.le_of_eq (congrArg mass e)
      · have ht := ih (by omega)
        rw [Me]; omega

  have lastcopy (k : Nat) :
      far (k+3) = pre 45 k + len k ∧ pre 3 (k+3) ≤ pre 45 k ∧
      mass (far (k+3)) + mass (pre 3 k) = mass (far k) + mass (pre 45 k) := by
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    have ht : far (k+3) = pre 45 k + len k := by
      unfold far len pre
      rw [Nat.pow_add]; omega
    refine ⟨ht, ?_, ?_⟩
    · unfold pre; rw [Nat.pow_add]; omega
    · rw [ht]
      obtain ⟨a1,a2,a3,w⟩ := loc 45 k good45
      obtain ⟨b1,b2,b3,_⟩ := loc 3 k good3
      have he : Z 0 (pre 45 k) = Z 0 (pre 3 k) :=
        (startZ _ a1 a2 a3 0 (by decide)).trans (startZ _ b1 b2 b3 0 (by decide)).symm
      exact (moveZ _ _ _ _ _ he w).2

  -- A shell ending with a smaller copy can absorb arbitrarily large entries.
  have surplus {z : Nat} (hb : both z) :
      ∃ A, ∀ k q, q+A ≤ mass (far k) → win q z k := by
    obtain ⟨K,hK⟩ := uniform hb
    let A := mass (far (K+2))+1
    have go (k q : Nat) (hs : q+A ≤ mass (far k)) : win q z k := by
      induction k using Nat.strongRecOn generalizing q with
      | ind k ih =>
        have hk : K+2 < k := by
          apply Classical.byContradiction
          intro hbad
          have hle : k ≤ K+2 := by omega
          have cmp := Nat.pow_le_pow_right (by decide : 2>0) (by assumption : k ≤ K+2)
          have hmf : far k ≤ far (K+2) := by unfold far len pre; omega
          have hm := massMono _ _ hmf
          dsimp [A] at hs
          omega
        obtain ⟨r,rfl⟩ : ∃ r,k=r+3 := ⟨k-3,by omega⟩
        obtain ⟨a1,a2,a3,w⟩ := loc 45 r good45
        obtain ⟨b1,b2,b3,_⟩ := loc 3 r good3
        obtain ⟨eqF,hp,hM⟩ := lastcopy r
        let v := Z q (pre 45 r)
        have exist : ∃ u, Z u (pre 3 r) = v ∧ win u z r := by
          rcases (show v ≤ 1 ∨ 1 < v by omega) with hv|hv
          · exact ⟨v, startZ _ b1 b2 b3 v hv, hK r (by omega) v hv⟩
          · have hu : mass (pre 3 r)+v+A ≤ mass (far r) := by
              have h := zbounded q (pre 45 r)
              dsimp [v] at hv ⊢
              omega
            exact ⟨_,zpay v _,ih r (by omega) _ hu⟩
        obtain ⟨u,hu,t,pt,ht,hw⟩ := exist
        have he : Z q (pre 45 r) = Z u (pre 3 r) := hu.symm
        have hit := (moveZ _ _ t _ _ he (fun i hi => w i (by omega))).1.trans hw
        unfold far at eqF
        refine ⟨pre 45 r+t-pre 3 (r+3),by omega,by omega,?_⟩
        rw [show pre 3 (r+3)+(pre 45 r+t-pre 3 (r+3))=pre 45 r+t by omega,hit]
    exact ⟨A, go⟩

  -- Read the walk along the tripled prefix, keeping its residue.
  have scaledZ (u B r q : Nat) (hr : r<3) (start : Z u B = 3*q+r)
      (n : Nat) (h : ∀ j, 0<j → j≤n → a (B+j)=3*a j) :
      Z u (B+n) = 3*Z q n + r := by
    induction n with
    | zero => simpa [Z]
    | succ n ih =>
      have ih' := ih fun j hj hjn => h j hj (by omega)
      have hp := h (n+1) (by omega) (by omega)
      rw [← Nat.add_assoc] at hp ⊢
      rw [Ze u (B+n),Ze q n,ih',hp]
      split <;> split <;> omega

  let Supply (u r : Nat) : Prop :=
    ∀ A : Nat, ∃ B k q : Nat,
      (∀ j, 0 < j → j ≤ far k → a (B+j)=3*a j) ∧
      Z u B = 3*q+r ∧ q+A ≤ mass (far k)

  have transferZ {z u r : Nat} (hr : r<3) (h : Supply u r) (hit : both z) :
      ∃ i, 3 ≤ i ∧ Z u i = 3*z+r := by
    obtain ⟨A,s⟩ := surplus hit
    obtain ⟨B,k,q,bl,e,bd⟩ := h A
    obtain ⟨t,pt,ht,w⟩ := s k q bd
    have hp : 0<2^k := Nat.pow_pos (by decide)
    refine ⟨B+(pre 3 k+t),by unfold pre; omega,?_⟩
    rw [scaledZ u B r q hr e _ (fun j hj hjn => bl j hj (by unfold far; omega)),w]

  have massLower (k : Nat) : k ≤ mass k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := pos (k+1) (by omega)
      rw [Me]; omega

  have canonical (u : Nat) (hu : u≤1) : Supply u ((u+2)%3) := by
    intro A
    let k := A+1
    let b := 3*2^(k+3)
    have ht := Nat.lt_two_pow_self (n:=k)
    have hi : far k < 2^(k+3) := by unfold far len pre; rw [Nat.pow_add 2 k 3]; omega
    refine ⟨b,k,u,fun j hj hjk => triple _ _ hj (by omega),?_,?_⟩
    · have pb : 0<b := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      have h := startZ b pb (by unfold b; omega) (seed _).2 u hu
      have hh : a b = 2 := (dyadic 3 (k+3)).trans three
      have hz := Ze u (b-1)
      rw [Nat.sub_add_cancel pb, h, hh, if_neg (by omega)] at hz
      omega
    · have h := massLower (far k)
      have he : k=A+1 := rfl
      unfold far len pre at h ⊢
      omega

  have shellEnd (k : Nat) : far k = 6*2^k-1 := by
    unfold far pre len
    have : 0 < 2^k := Nat.pow_pos (by decide)
    omega
  have h00 : Supply 0 0 := by
    intro A
    obtain ⟨B,k,q,h,e,c⟩ := input1 A
    refine ⟨B,k,q, ?_,e, ?_⟩
    · rw [shellEnd]; exact h
    · rw [shellEnd]; exact c
  have h01 : Supply 0 1 := by
    intro A
    obtain ⟨B,k,q,h,e,c⟩ := input2 A
    refine ⟨B,k,q, ?_,e, ?_⟩
    · rw [shellEnd]; exact h
    · rw [shellEnd]; exact c
  have h11 : Supply 1 1 := by
    intro A
    obtain ⟨B,k,q,h,e,c⟩ := input3 A
    refine ⟨B,k,q, ?_,e, ?_⟩
    · rw [shellEnd]; exact h
    · rw [shellEnd]; exact c
  have h12 : Supply 1 2 := by
    intro A
    obtain ⟨B,k,q,h,e,c⟩ := input4 A
    refine ⟨B,k,q, ?_,e, ?_⟩
    · rw [shellEnd]; exact h
    · rw [shellEnd]; exact c
  have allSupply (u r : Nat) (hu : u≤1) (hr : r<3) : Supply u r := by
    have u2 : u=0 ∨ u=1 := by omega
    have r3 : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases u2 with rfl|rfl <;> rcases r3 with rfl|rfl|rfl
    · exact h00
    · exact h01
    · exact canonical 0 (by decide)
    · exact canonical 1 (by decide)
    · exact h11
    · exact h12
  have allBoth (z : Nat) : both z := by
    induction z using Nat.strongRecOn with
    | ind z ih =>
      intro u hu
      by_cases hz : z=0
      · subst z
        have h : u=0 ∨ u=1 := by omega
        rcases h with rfl|rfl
        · exact ⟨5,by decide,by decide +kernel⟩
        · exact ⟨7,by decide,by decide +kernel⟩
      · have h := transferZ (by omega) (allSupply u (z%3) hu (by omega)) (ih (z/3) (by omega))
        rw [show 3*(z/3)+z%3=z by omega] at h
        exact h
  intro m hm _
  obtain ⟨i,_,he⟩ := allBoth (m-1) 0 (by decide)
  exact ⟨2*i+1,by omega,by rw [zodd,he]; omega⟩

end

end OMA.R_OeisA109671_conjecture_R1_H2_R2
