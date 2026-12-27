import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1
import Mathlib

/-! Separate the counting lemmas from the exact certificates for the middle sizes. -/
-- Credit: @bigdegenenergy
-- The rows follow Sections 6 and 9 of Robert Renneson's proof
-- of Fonollosa's minimum-modulus conjecture, Hexagon 2612.01482v1.

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H4_R1

open Finset Arxiv.«2607.08366»
section
open scoped Classical

private structure Board {N : ℕ} (A : Finset (ZMod N)) : Prop where
  odd : N % 2 = 1
  low : 15 ≤ A.card
  high : A.card ≤ 99
  short : N + 1 < 2 ^ A.card
  valid : IsValidMod A
  noChain : ∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
    (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False
  cap : ∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card ≤ 6
  paths : ∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card = 6 →
    (A.filter fun b => b + b - c ∈ A ∧
      (b + b - c) + (b + b - c) - c ∈ A).card ≤ 2
  sharp : ∀ (s : Finset (Finset (ZMod N) × Finset (ZMod N)))
      (P Q : (Finset (ZMod N) × Finset (ZMod N)) → Finset (ZMod N)) (z : ZMod N),
      (∀ i ∈ s, P i ⊆ A) →
      (∀ i ∈ s, Q i ⊆ A) →
      (∀ i ∈ s, Disjoint (P i) (Q i)) →
      (∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j) →
      (∀ i ∈ s, (P i).val.sum - (Q i).val.sum = z) →
      (∀ i ∈ s, (P i).card = (Q i).card) →
      let rankTwo := (s.filter fun i => (P i).card = 2).card
      rankTwo ≤ 3 ∧
        ((∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
          (∑ i ∈ s, (1 : ℚ) / 2 ^ ((P i).card + (Q i).card)) ≤
            67 / 256 + e - e * rankTwo)

end

private noncomputable def exchangeCount {N : ℕ} (A : Finset (ZMod N)) (t r : ℕ) : ℕ := by
  classical
  exact ∑ b ∈ A, ∑ a ∈ A.erase b,
    ((A.powerset ×ˢ A.powerset).filter fun (P, Q) =>
      Disjoint P Q ∧ P.card = r ∧ Q.card = r ∧
      b + b + P.val.sum = a + a + Q.val.sum ∧
      (if b ∈ P then 1 else 0) + (if a ∈ Q then 1 else 0) = t).card

private noncomputable def exchangeMass {N : ℕ} (A : Finset (ZMod N)) (tr : ℕ × ℕ) : ℚ :=
  (exchangeCount A tr.1 tr.2 : ℚ) / (2 * A.card.choose 2 * (4 : ℚ) ^ tr.2)

private inductive ExchangeVar
  | share (m j : ℤ)
  | mass (m j : ℤ) (t r : ℕ)
  | triangle
  deriving DecidableEq

private inductive LengthVar
  | repeated (s : ℕ)
  | degree (s x y : ℕ)
  | vacancy (s x : ℕ)
  | use (k : ℕ)
  deriving DecidableEq

private abbrev Key (α : Type) := (ℕ × ℕ) ⊕ α
private abbrev Terms (α : Type) := List (α × ℚ)

private structure Run (α : Type) where
  key : α
  start : ℕ
  count : ℕ
  constant : ℚ
  linear : ℚ
  quadratic : ℚ

private structure Row (α : Type) where
  terms : Terms α
  rhs : ℚ
  eqn : Bool
  runs : List (Run α) := []

private def leRow {α : Type} (a : Terms α) (b : ℚ := 0) : Row α := ⟨a, b, false, []⟩
private def eqRow {α : Type} (a : Terms α) (b : ℚ := 0) : Row α := ⟨a, b, true, []⟩

private def evaluate {α : Type} (v : α → ℚ) (ts : Terms α) : ℚ :=
  (ts.map fun (k, a) => a * v k).sum

private def Run.eval {α : Type} (v : α → ℚ) (shift : α → ℕ → α) (run : Run α) : ℚ :=
  ((List.range' run.start run.count).map fun (y : ℕ) =>
    (run.constant + run.linear * (y : ℚ) + run.quadratic * ((y : ℚ) * ((y : ℚ) - 1))) *
      v (shift run.key y)).sum

private def Row.eval {α : Type} (v : α → ℚ) (shift : α → ℕ → α) (row : Row α) : ℚ :=
  evaluate v row.terms + (row.runs.map (Run.eval v shift)).sum

private def Satisfies {α : Type} (v : α → ℚ) (shift : α → ℕ → α) (rows : List (Row α)) : Prop :=
  ∀ row ∈ rows, if row.eqn then row.eval v shift = row.rhs else row.eval v shift ≤ row.rhs

private def Bounded {α : Type} (v : α → ℚ) : Prop := ∀ k, 0 ≤ v k ∧ v k ≤ 1

private def choose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

private theorem choose_eq (n k : ℕ) : choose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

private def ranks (n : ℕ) : List (ℕ × ℕ) :=
  [0, 1, 2].flatMap fun t => (List.range' 1 ((n + t) / 2 - 1)).map fun r => (t, r)

private def classes : List (ℤ × ℤ) :=
  [(-1,-2), (-1,0), (-1,1), (-1,2), (-1,3), (-1,4), (-1,5), (0,0),
    (0,1), (1,0), (1,1), (1,2), (1,3), (1,4), (2,-2), (2,0)]

private def allowedRank (m j : ℤ) (t r : ℕ) : Bool :=
  decide (2 ≤ r ∧ (t ≠ 0 ∨ (j ≠ -2 ∧ j ≤ (r : ℤ) ∧ (m, j) ≠ (0, 1))))

private def allowed (n : ℕ) (m j : ℤ) : List (ℕ × ℕ) :=
  (ranks n).filter fun (t, r) => allowedRank m j t r

private def share (m j : ℤ) : Key ExchangeVar := .inr (.share m j)
private def mass (m j : ℤ) (t r : ℕ) : Key ExchangeVar := .inr (.mass m j t r)
private def triangle : Key ExchangeVar := .inr .triangle

private def slope : ℚ := 3 / 512
private def rowMass : ℚ := 67 / 256

private def mapShares (f : ℤ → ℤ → ℚ) : Terms (Key ExchangeVar) :=
  classes.map fun (m, j) => (share m j, f m j)

private def classRows (n : ℕ) (m j : ℤ) : List (Row (Key ExchangeVar)) :=
  if 1 ≤ m then [] else
  let pinned : ℕ := if m = 0 then 1 else 0
  let cap (limit : ℚ) (weight : ℕ → ℕ → ℚ) :=
    leRow ((share m j, -limit) ::
      (allowed n m j).map fun (t, r) => (mass m j t r, weight t r))
  let separation := cap 1 fun t r =>
    (4 : ℚ) ^ r / choose (2*r-t-2*pinned) (r-pinned-(if t = 2 then 1 else 0))
  let deltas : List ℚ := [0, slope]
  separation :: if m = 0 then
    [cap 1 (fun _ r => if r = 2 then 16 else 0),
     cap (3 - (j : ℚ)) (fun _ r => if r = 2 then 32 else if r = 3 then 64 else 0)] ++
    deltas.map fun e => cap ((rowMass+e)/4) fun _ r =>
      1 + (if r = 3 then 16*e else 0) - (if r = 2 then 16*(1/12-rowMass/4) else 0)
  else
    let bounds := [cap (if j < 3 then 3 else 2) (fun _ r => if r = 2 then 16 else 0)] ++
      deltas.map fun e => cap (rowMass+e) fun _ r => 1 + (if r = 2 then 16*e else 0)
    let limit : ℚ := if j = 1 then 9/64 else 1 / (2 : ℚ) ^ (j.toNat + 2)
    bounds ++ if j < 1 then [] else
      [cap limit (fun t _ => if t = 0 then 1 else 0),
       cap 1 (fun t r => if t = 0 then (4 : ℚ)^r / choose (2*r-j.toNat) r else 0)] ++
      if 2 ≤ j then
        [cap (9/64) (fun t r => if t = 2 ∨ (r : ℤ) < j then 1 else 0),
         cap (9/64+limit) (fun _ _ => 1)]
      else []

private def rankRow (t r : ℕ) : Row (Key ExchangeVar) :=
  eqRow (((classes.filter fun (m, j) => decide (r = 1 ∧ 0 ≤ m ∧ m = (t : ℤ)) ||
        decide (m < 1) && allowedRank m j t r).map fun (m, j) =>
      if r = 1 then (share m j, (1/4 : ℚ)) else (mass m j t r, (1 : ℚ))) ++
    [((Sum.inl (t, r) : Key ExchangeVar), (-1 : ℚ))])

private def exchangeRows (n : ℕ) : List (Row (Key ExchangeVar)) :=
  let d : ℚ := choose n 2
  let first :=
    [eqRow (mapShares fun _ _ => 1) 1,
     eqRow (mapShares fun m j => (j.natAbs : ℚ) - (if m = 0 then 2 else 0)),
     leRow [(share 2 (-2), d), (share 2 0, d)] 1]
  let siblings := leRow [(mass 0 1 1 2, 32), (mass 0 1 2 2, 32),
    (share 0 1, -1), (share 1 1, -1)] (2/d)
  let domains := leRow (mapShares fun m j =>
      if 3 ≤ j then 1 else if j = 2 ∧ (m = -1 ∨ m = 1) then 1/3 else 0) (n/d)
  let incidence := ([2,3,4] : List ℕ).map fun j =>
    leRow ((((ranks n).filter fun (t, r) => decide (t = 0 ∧ j ≤ r)).map fun (_, r) =>
      (mass (-1) j 0 r, (2 : ℚ)^(j+2))) ++
      [(share 1 j, 1), (share (-1) j, -1), (triangle, if j = 2 then -1 else 0)])
  first ++ (classes.flatMap fun (m, j) => classRows n m j) ++
    ((ranks n).map fun (t, r) => rankRow t r) ++
    [siblings, domains, leRow [(triangle, 1), (share 1 2, -1)],
     leRow [(triangle, 2), (share (-1) 4, -3), (share 1 4, 3)]] ++ incidence ++
    [leRow [(share (-1) 4, 1), (share 1 4, -1), (share 1 3, 2), (triangle, 1)]
        ((5 * (n / 5) : ℕ) / d),
     leRow [(share (-1) 5, 1), (share 1 4, 2)] ((6 * (n / 6) : ℕ) / d)]

private def repeated (s : ℕ) : Key LengthVar := .inr (.repeated s)
private def degree (s x y : ℕ) : Key LengthVar := .inr (.degree s x y)
private def vacancy (s x : ℕ) : Key LengthVar := .inr (.vacancy s x)
private def use (k : ℕ) : Key LengthVar := .inr (.use k)

private def sizeScale (n : ℕ) : ℚ := 2 ^ n
private def lowLength (n : ℕ) : ℕ := max 2 (n / 2 - if n ≤ 45 then 5 else if n ≤ 80 then 10 else 13)
private def highLength (n : ℕ) : ℕ := (n + 1) / 2 + 1

private def natChoose (n : ℕ) (k : ℤ) : ℕ := if k < 0 then 0 else choose n k.toNat

private def degreeShift : Key LengthVar → ℕ → Key LengthVar
  | .inr (.degree s x _), y => degree s x y
  | k, _ => k

private def degreeSegmentAt (n x : ℕ) : List (ℕ × ℕ × ℕ) :=
  if x = 0 then [(x, 1, n)]
  else if x = 1 then [(x, 0, 1), (x, 1, n-1)]
  else [(x, 0, n+1-x)]

private def degreeSegments (n s : ℕ) : List (ℕ × ℕ × ℕ) :=
  if s = 2 then [(1, 0, 1)]
  else (List.range (n-s+2)).flatMap (degreeSegmentAt n)

private def degreeRunsOn (s : ℕ) (segments : List (ℕ × ℕ × ℕ))
    (f : ℕ → ℕ → ℚ × ℚ × ℚ) : List (Run (Key LengthVar)) :=
  segments.map fun (x, start, count) =>
    let (c, b, a) := f x start
    ⟨degree s x start, start, count, c, b, a⟩

private def degreeRuns (n s : ℕ) (f : ℕ → ℕ → ℚ × ℚ × ℚ) : List (Run (Key LengthVar)) :=
  degreeRunsOn s (degreeSegments n s) f

private def layerAt (n s : ℕ) : List (Row (Key LengthVar)) :=
  let h := s - 2
  let k := s - 1
  let l := n - k
  let scale := sizeScale n
  let opposite := if s ≤ n-s ∧ n-s ≤ highLength n then
      [leRow [(repeated s, 1), (repeated (n-s), 1)] (1 - ((choose n s : ℚ)+1)/scale)]
    else []
  let moments := ([0,1,2] : List ℕ).map fun i =>
    let terms : Terms (Key LengthVar) := (ranks n).map fun (t, r) =>
      let count := natChoose (2-t) ((i : ℤ)-t) *
        natChoose (n+t-2-2*r) ((h : ℤ)-r-i+t)
      (Sum.inl (t,r), -((choose n 2 : ℚ) * 4^r * count / scale))
    let runs := degreeRuns n s fun x _ =>
      if i = 0 then (choose x 2, 0, 0) else if i = 1 then (0, x, 0) else (0, 0, 1/2)
    ⟨terms, 0, true, runs⟩
  let first := opposite ++
    [⟨[(repeated s, -1)], 0, false, degreeRuns n s (fun _ _ => (1,0,0))⟩,
     ⟨[], (n : ℚ)*choose (n-1) h/scale, true, degreeRuns n s (fun x _ => (x,0,0))⟩,
     ⟨[], (n : ℚ)*natChoose (n-1) ((h : ℤ)-1)/scale, true,
       degreeRuns n s (fun _ _ => (0,1,0))⟩] ++ moments
  if s = lowLength n then first else
    let xs := List.range' 1 l
    let vacant := xs.map fun x =>
      ⟨[(vacancy s x, n)], 0, false, degreeRunsOn s (degreeSegmentAt n x) fun _ start =>
        ((x : ℚ) + h - n + (if 2 ≤ x+start then 1 else 0), 0, 0)⟩
    first ++ vacant ++
      [leRow ([(repeated k, 1), (repeated s, -1)] ++ xs.map (fun x => (vacancy s x, 1)))
         (-(choose (n-1) h : ℚ) / scale),
       eqRow ((use k, -((n : ℚ)*choose (n-1) h/scale*l)) ::
         xs.map (fun x => (vacancy s x, (n : ℚ)*x)))]

private def cutAt (n k : ℕ) : List (Row (Key LengthVar)) :=
  let edges (f : ℕ → ℚ) : Terms (Key LengthVar) :=
    ((ranks n).filter fun (t, _) => decide (t = 0)).map fun (_, r) =>
      (Sum.inl (0,r), f r * 4^r * natChoose (n-2-2*r) ((k : ℤ)-1-r) / choose (n-2) (k-1))
  (if 2*k ≤ n then [leRow ([(use k, -1), (use (n-k), -1)] ++ edges (fun _ => -1)) (-1)]
    else []) ++
  (if lowLength n < k then
    [leRow ([(use k, (k : ℚ)-1), (use (k-1), 1-(k : ℚ))] ++ edges (fun r => r))]
    else [])

private def lengthRows (n : ℕ) : List (Row (Key LengthVar)) :=
  let lo := lowLength n
  let hi := highLength n
  ((List.range' lo (hi+1-lo)).flatMap (layerAt n)) ++
  ((List.range' lo (n+1-2*lo)).flatMap (cutAt n)) ++
  if n % 2 = 0 then
    [leRow [(repeated (n/2), 2)] (1 - ((choose n (n/2) : ℚ)+2)/sizeScale n)]
  else []

private def Feasible (n : ℕ) (r : (ℕ × ℕ) → ℚ) (u : ExchangeVar → ℚ) (v : LengthVar → ℚ) : Prop :=
  Bounded r ∧ Bounded u ∧ Bounded v ∧
    Satisfies (Sum.elim r u) (fun k _ => k) (exchangeRows n) ∧
    Satisfies (Sum.elim r v) degreeShift (lengthRows n)


def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), Board A →
    Bounded (exchangeMass A) ∧
    ∃ v : ExchangeVar → ℚ, Bounded v ∧
      Satisfies (Sum.elim (exchangeMass A) v) (fun k _ => k) (exchangeRows A.card)

def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), Board A →
    ∃ v : LengthVar → ℚ, Bounded v ∧
      Satisfies (Sum.elim (exchangeMass A) v) degreeShift (lengthRows A.card)

def H3 : Prop :=
  ∀ n : ℕ, 15 ≤ n → n ≤ 21 → ∀ r u v, ¬ Feasible n r u v

def H4 : Prop :=
  ∀ n : ℕ, 22 ≤ n → n ≤ 99 → ∀ r u v, ¬ Feasible n r u v

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1.H4 := by
  intro exchange lengths middle large N A odd low high short valid noChain cap paths sharp
  have board : Board A := ⟨odd, low, high, short, valid, noChain, cap, paths, sharp⟩
  obtain ⟨hr, u, hu, he⟩ := exchange N A board
  obtain ⟨v, hv, hl⟩ := lengths N A board
  have feasible : Feasible A.card (exchangeMass A) u v := ⟨hr, hu, hv, he, hl⟩
  by_cases m : A.card ≤ 21
  · exact middle A.card low m _ _ _ feasible
  · exact large A.card (by omega) high _ _ _ feasible

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H4_R1
