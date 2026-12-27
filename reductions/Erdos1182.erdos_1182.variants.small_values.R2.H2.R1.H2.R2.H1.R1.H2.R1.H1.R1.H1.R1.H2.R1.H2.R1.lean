import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374522
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

/-
The small-values problem, peak of degree six. The Ramsey numbers in
Brandt, Brinkmann and Harmuth, Table 2, motivate the surrounding problem.
Here the statement is the intermediate classification in PR 374522.

Count high vertices (degree six) globally and at the center. If these
counts are r and h, the doubled exterior edge count m satisfies
m + 2h = 30 + r. The choice of center gives 6r ≤ rh + 5(18-r).
Independence when h = 0 and parity then give 26 ≤ m ≤ 36.

The four remaining tasks are coverage of rooted graphs with 13 to 15,
16, 17 and 18 exterior edges. They need only exclude placements inside
the eleven exterior vertices together with the center and at most three of
its six neighbors. One way to enumerate is to extend triangle-free
exteriors by six distinct maximal independent sets of size four or five.
Their union covers the exterior. Every nonadjacent exterior pair with
no common exterior neighbor belongs to some single set. Apply the degree
and peak bounds before testing partial placements.

Each catalog entry is the strict upper triangle of the adjacency
matrix. Pair i < j uses bit j(j-1)/2 + i. Positions 0 to 10 are exterior vertices,
11 to 16 are the six neighbors, and 17 is the center. The first range has no entries. The other three
ranges have respectively eleven, seven and seven proposed entries. The conclusion for every listed entry
is proved below by checking either the ten images or the two exact
profile identities. No completeness of the search is assumed elsewhere.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset SimpleGraph

namespace Peak

/-- In a graph with degrees five or six, the excess of the degree sum
over the baseline on any set is the number of sixes in that set. -/
private lemma excess {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ u, 5 ≤ G.degree u ∧ G.degree u ≤ 6) (S : Finset V) :
    (∑ u ∈ S, G.degree u) = S.card * 5 + (S.filter (fun u => G.degree u = 6)).card := by
  calc
    _ = ∑ u ∈ S, (5 + if G.degree u = 6 then (1 : ℕ) else 0) := by
      apply sum_congr rfl
      intro u _
      have := hd u
      split <;> omega
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id]

/-- Each vertex of degree six has at most h neighbors of degree six.
Count the incidences with vertices of degree six in both directions. -/
private lemma high {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n : Fintype.card V = 18) (o : V) (ho : G.degree o = 6)
    (ha : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 6)
    (hd : ∀ u, 5 ≤ G.degree u ∧ G.degree u ≤ 6)
    (peak : ∀ v, G.degree v = 6 → ((G.neighborFinset v).filter (fun u => G.degree u = 6)).card ≤
      ((G.neighborFinset o).filter (fun u => G.degree u = 6)).card) :
    let h := ((G.neighborFinset o).filter (fun u => G.degree u = 6)).card
    let r := (univ.filter (fun u => G.degree u = 6)).card
    h ≤ 6 ∧ h + 1 ≤ r ∧ r ≤ 18 ∧ 6 * r ≤ r * h + (18-r) * 5 ∧ (h = 0 → r ≤ 6) := by
  let A := univ.filter (fun u => G.degree u = 6)
  let N (v) := (G.neighborFinset v).filter (fun u => G.degree u = 6)
  have size : (univ : Finset V).card = 18 := card_univ.trans n
  have cap (v) : (N v).card ≤ G.degree v :=
    (card_filter_le _ _).trans (G.card_neighborFinset_eq_degree v).le
  have sub : insert o (N o) ⊆ A := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hu with rfl | h
    · exact ho
    · exact (mem_filter.mp h).2
  have lower := card_le_card sub
  rw [card_insert_of_notMem (show o ∉ N o from fun h =>
    G.notMem_neighborFinset_self o (mem_filter.mp h).1)] at lower
  refine ⟨(cap o).trans ho.le, lower, (card_le_univ A).trans n.le, ?_, ?_⟩
  · have row (v) : (N v).card = ∑ u ∈ A, if G.Adj u v then (1 : ℕ) else 0 := by
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp [N, A, G.adj_comm v u, and_comm]
    have total : (∑ v, (N v).card) = 6 * A.card := by
      simp only [row]
      rw [sum_comm]
      calc
        _ = ∑ _u ∈ A, (6 : ℕ) := by
          apply sum_congr rfl
          intro u hu
          have e := G.degree_eq_sum_if_adj (R := ℕ) u
          rw [Nat.cast_id, (mem_filter.mp hu).2] at e
          exact e.symm
        _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have up : ∑ v ∈ A, (N v).card ≤ A.card * (N o).card := by
      simpa only [sum_const, smul_eq_mul] using
        (sum_le_sum (s := A) (fun v hv => peak v (mem_filter.mp hv).2))
    have rest : ∑ v ∈ univ \ A, (N v).card ≤ (18-A.card)*5 := by
      have lo (v) (hv : v ∈ univ \ A) : (N v).card ≤ 5 := by
        have h : G.degree v ≠ 6 := fun h => (mem_sdiff.mp hv).2
          (mem_filter.mpr ⟨mem_univ _, h⟩)
        have := hd v
        exact (cap v).trans (by omega)
      simpa only [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ A), size] using
        (sum_le_sum lo)
    have partition := sum_sdiff (subset_univ A) (f := fun v => (N v).card)
    change 6 * A.card ≤ A.card * (N o).card + (18-A.card)*5
    omega
  · intro hz
    apply ha A
    intro u hu v hv _ e
    have zero := (peak u (mem_filter.mp hu).2).trans hz.le
    have pos : 0 < (N u).card := card_pos.mpr
      ⟨v, mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr e, (mem_filter.mp hv).2⟩⟩
    exact (Nat.not_lt_of_ge zero) pos

/-- The exterior on eleven vertices has between thirteen and eighteen
edges. Count its edges twice, as the sum of its internal degrees. -/
lemma bounds (G : SimpleGraph (Fin 11 ⊕ Option (Fin 6))) [DecidableRel G.Adj]
    (out : ∀ j, ¬G.Adj (.inr none) (.inl j))
    (ins : ∀ i, G.Adj (.inr none) (.inr (some i)))
    (free : ∀ i k, ¬G.Adj (.inr (some i)) (.inr (some k)))
    (ha : ∀ S : Finset (Fin 11 ⊕ Option (Fin 6)),
      G.IsIndepSet (S : Set (Fin 11 ⊕ Option (Fin 6))) → S.card ≤ 6)
    (hd : ∀ u, 5 ≤ G.degree u ∧ G.degree u ≤ 6)
    (peak : ∀ v, G.degree v = 6 → ((G.neighborFinset v).filter (fun u => G.degree u = 6)).card ≤
      ((G.neighborFinset (.inr none)).filter (fun u => G.degree u = 6)).card) :
    26 ≤ (∑ j : Fin 11, (univ.filter (fun k : Fin 11 => G.Adj (.inl j) (.inl k))).card) ∧
    (∑ j : Fin 11, (univ.filter (fun k : Fin 11 => G.Adj (.inl j) (.inl k))).card) ≤ 36 := by
  let V := Fin 11 ⊕ Option (Fin 6)
  let o : V := .inr none
  let a : Fin 6 ↪ V := ⟨fun i => .inr (some i), fun _ _ h => Option.some.inj (Sum.inr.inj h)⟩
  let x : Fin 11 → V := Sum.inl
  let h := ((G.neighborFinset o).filter (fun u => G.degree u = 6)).card
  let r := (univ.filter (fun u => G.degree u = 6)).card
  let m := ∑ j : Fin 11, (univ.filter (fun k : Fin 11 => G.Adj (x j) (x k))).card
  have n : Fintype.card V = 18 := by simp [V]
  have neighbors : G.neighborFinset o = univ.map a := by
    ext v
    rw [mem_neighborFinset, mem_map]
    constructor
    · intro hv
      rcases v with j | (_ | i)
      · exact (out j hv).elim
      · exact (hv.ne rfl).elim
      · exact ⟨i, mem_univ i, rfl⟩
    · rintro ⟨i, _, rfl⟩
      exact ins i
  have ho : G.degree o = 6 := by
    rw [← card_neighborFinset_eq_degree, neighbors, card_map, card_univ, Fintype.card_fin]
  have subtotal : (∑ i, G.degree (a i)) = 30 + h := by
    have e := excess G hd (G.neighborFinset o)
    rw [G.card_neighborFinset_eq_degree, ho] at e
    change (∑ u ∈ G.neighborFinset o, G.degree u) = 30 + h at e
    rw [neighbors, sum_map] at e
    exact e
  have split (v : V) : G.degree v =
      (∑ j, if G.Adj v (x j) then (1:ℕ) else 0) +
      ((if G.Adj v o then (1:ℕ) else 0) + ∑ i, if G.Adj v (a i) then (1:ℕ) else 0) := by
    have e := G.degree_eq_sum_if_adj (R := ℕ) v
    rw [Nat.cast_id, Fintype.sum_sum_type, Fintype.sum_option] at e
    exact e
  let t := ∑ i : Fin 6, ∑ j : Fin 11, if G.Adj (a i) (x j) then (1:ℕ) else 0
  have incident : (∑ i, G.degree (a i)) = t + 6 := by
    have ds (i) : G.degree (a i) = (∑ j, if G.Adj (a i) (x j) then (1:ℕ) else 0) + 1 := by
      rw [split]
      have e : G.Adj (a i) o := (ins i).symm
      have f (k) : ¬G.Adj (a i) (a k) := free i k
      simp only [f, e, if_true, if_false, sum_const_zero, add_zero]
    simp only [ds, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rfl
  have exterior : (∑ j, G.degree (x j)) = m + t := by
    have ds (j) : G.degree (x j) =
        (univ.filter (fun k => G.Adj (x j) (x k))).card +
        ∑ i, if G.Adj (a i) (x j) then (1:ℕ) else 0 := by
      rw [split, sum_boole, Nat.cast_id, if_neg (show ¬G.Adj (x j) o from fun e => out j e.symm),
        zero_add]
      congr 1
      apply sum_congr rfl
      intro i _
      simp only [G.adj_comm (x j) (a i)]
    simp only [ds, sum_add_distrib]
    rw [sum_comm (f := fun j i => if G.Adj (a i) (x j) then (1:ℕ) else 0)]
  have total : (∑ j, G.degree (x j)) + (G.degree o + ∑ i, G.degree (a i)) = 90+r := by
    have e := excess G hd univ
    rw [Fintype.sum_sum_type, Fintype.sum_option, card_univ, n] at e
    exact e
  have even : ∃ q, m = 2*q := by
    let H := G.comap x
    refine ⟨H.edgeFinset.card, ?_⟩
    rw [← H.sum_degrees_eq_twice_card_edges]
    unfold m
    apply sum_congr rfl
    intro j _
    have e := H.degree_eq_sum_if_adj (R := ℕ) j
    rw [Nat.cast_id, sum_boole, Nat.cast_id] at e
    exact e.symm
  obtain ⟨q, hq⟩ := even
  have eq : m + 2*h = 30+r := by omega
  have peaks : h ≤ 6 ∧ h + 1 ≤ r ∧ r ≤ 18 ∧ 6*r ≤ r*h + (18-r)*5 ∧ (h=0 → r ≤ 6) :=
    high G n o ho ha hd peak
  obtain ⟨hh, low, up, cut, zero⟩ := peaks
  change 26 ≤ m ∧ m ≤ 36
  interval_cases h <;> omega

end Peak

open Finset SimpleGraph

namespace Replay

/- Each graph uses its strict upper triangle. The placement digits
are base eighteen, with the image of label zero in the units place. -/
lemma block (xs ys : List ℕ) (len : xs.length = ys.length)
    (ok : ((xs.zip ys).all fun t =>
      (List.range 10).all fun j =>
        (List.range j).all fun i =>
          let u := t.2 / 18^i % 18
          let v := t.2 / 18^j % 18
          (u != v) && ((618970019714747783169716278 : ℕ).testBit (10*i+j) ||
            !((u != v) && t.1.testBit (max u v * (max u v - 1) / 2 + min u v)))) = true) :
    ∀ w ∈ xs, ((∃ f : Fin 10 ↪ Fin 18, ∀ i j, i < j →
        (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
          (((f i).val != (f j).val) && w.testBit (max (f i).val (f j).val * (max (f i).val (f j).val - 1) / 2 + min (f i).val (f j).val)) = false) ∨
      ∃ p ∈ ([(292276065096782332756183954715051008,1380529957),
          (19523137072434939938920509635822592,2454267612),
          (19664648474187145090135602617648640,2454267611)] : List (ℕ × ℕ)),
        (∀ i j : Fin 11, ((i.val != j.val) && w.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)) = p.1.testBit (11*i.val+j.val)) ∧
        ∀ j : Fin 11, ((univ : Finset (Fin 6)).filter
          fun i => (((11+i.val) != j.val) && w.testBit (max (11+i.val) j.val * (max (11+i.val) j.val - 1) / 2 + min (11+i.val) j.val)) = true).card =
            (p.2 >>> (3*j.val)) % 8) := by
  induction xs generalizing ys with
  | nil => simp
  | cons w ws ih =>
    cases ys with
    | nil => simp at len
    | cons z zs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ok
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · left
        let f : Fin 10 → Fin 18 := fun i => ⟨z / 18^i.val % 18, Nat.mod_lt _ (by decide)⟩
        have pair (i j : Fin 10) (lt : i < j) :
            f i ≠ f j ∧ ((618970019714747783169716278 : ℕ).testBit (10*i.val+j.val) = true ∨
             (((f i).val != (f j).val) && g.testBit (max (f i).val (f j).val * (max (f i).val (f j).val - 1) / 2 + min (f i).val (f j).val)) = false) := by
          have a := List.all_eq_true.mp
            (List.all_eq_true.mp ok.1 j.val (List.mem_range.mpr j.isLt))
              i.val (List.mem_range.mpr lt)
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true'] at a
          exact ⟨fun eq => a.1 (congrArg Fin.val eq), a.2⟩
        have inj : Function.Injective f := by
          intro i j eq
          rcases lt_trichotomy i j with lt | same | gt
          · exact ((pair i j lt).1 eq).elim
          · exact same
          · exact ((pair j i gt).1 eq.symm).elim
        refine ⟨⟨f,inj⟩, ?_⟩
        intro i j lt absent
        rw [Nat.mul_comm] at absent
        exact (pair i j lt).2.resolve_left (by simp [absent])
      · exact ih zs len ok.2 g hg

lemma link (xs ys : List ℕ)
    (hx : ∀ w ∈ xs, ((∃ f : Fin 10 ↪ Fin 18, ∀ i j, i < j →
        (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
          (((f i).val != (f j).val) && w.testBit (max (f i).val (f j).val * (max (f i).val (f j).val - 1) / 2 + min (f i).val (f j).val)) = false) ∨
      ∃ p ∈ ([(292276065096782332756183954715051008,1380529957),
          (19523137072434939938920509635822592,2454267612),
          (19664648474187145090135602617648640,2454267611)] : List (ℕ × ℕ)),
        (∀ i j : Fin 11, ((i.val != j.val) && w.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)) = p.1.testBit (11*i.val+j.val)) ∧
        ∀ j : Fin 11, ((univ : Finset (Fin 6)).filter
          fun i => (((11+i.val) != j.val) && w.testBit (max (11+i.val) j.val * (max (11+i.val) j.val - 1) / 2 + min (11+i.val) j.val)) = true).card =
            (p.2 >>> (3*j.val)) % 8))
    (hy : ∀ w ∈ ys, ((∃ f : Fin 10 ↪ Fin 18, ∀ i j, i < j →
        (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
          (((f i).val != (f j).val) && w.testBit (max (f i).val (f j).val * (max (f i).val (f j).val - 1) / 2 + min (f i).val (f j).val)) = false) ∨
      ∃ p ∈ ([(292276065096782332756183954715051008,1380529957),
          (19523137072434939938920509635822592,2454267612),
          (19664648474187145090135602617648640,2454267611)] : List (ℕ × ℕ)),
        (∀ i j : Fin 11, ((i.val != j.val) && w.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)) = p.1.testBit (11*i.val+j.val)) ∧
        ∀ j : Fin 11, ((univ : Finset (Fin 6)).filter
          fun i => (((11+i.val) != j.val) && w.testBit (max (11+i.val) j.val * (max (11+i.val) j.val - 1) / 2 + min (11+i.val) j.val)) = true).card =
            (p.2 >>> (3*j.val)) % 8)) :
    ∀ w ∈ xs ++ ys, ((∃ f : Fin 10 ↪ Fin 18, ∀ i j, i < j →
        (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
          (((f i).val != (f j).val) && w.testBit (max (f i).val (f j).val * (max (f i).val (f j).val - 1) / 2 + min (f i).val (f j).val)) = false) ∨
      ∃ p ∈ ([(292276065096782332756183954715051008,1380529957),
          (19523137072434939938920509635822592,2454267612),
          (19664648474187145090135602617648640,2454267611)] : List (ℕ × ℕ)),
        (∀ i j : Fin 11, ((i.val != j.val) && w.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)) = p.1.testBit (11*i.val+j.val)) ∧
        ∀ j : Fin 11, ((univ : Finset (Fin 6)).filter
          fun i => (((11+i.val) != j.val) && w.testBit (max (11+i.val) j.val * (max (11+i.val) j.val - 1) / 2 + min (11+i.val) j.val)) = true).card =
            (p.2 >>> (3*j.val)) % 8) := by
  intro w hw
  exact (List.mem_append.mp hw).elim (hx w) (hy w)

end Replay

namespace Replay

lemma conclude (xs : List ℕ) (checked : ∀ w ∈ xs, ((∃ f : Fin 10 ↪ Fin 18, ∀ i j, i < j →
        (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
          (((f i).val != (f j).val) && w.testBit (max (f i).val (f j).val * (max (f i).val (f j).val - 1) / 2 + min (f i).val (f j).val)) = false) ∨
      ∃ p ∈ ([(292276065096782332756183954715051008,1380529957),
          (19523137072434939938920509635822592,2454267612),
          (19664648474187145090135602617648640,2454267611)] : List (ℕ × ℕ)),
        (∀ i j : Fin 11, ((i.val != j.val) && w.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)) = p.1.testBit (11*i.val+j.val)) ∧
        ∀ j : Fin 11, ((univ : Finset (Fin 6)).filter
          fun i => (((11+i.val) != j.val) && w.testBit (max (11+i.val) j.val * (max (11+i.val) j.val - 1) / 2 + min (11+i.val) j.val)) = true).card =
            (p.2 >>> (3*j.val)) % 8)) :
  let V := Fin 11 ⊕ Option (Fin 6)
  let a := fun i => (Sum.inr (some i) : V)
  let x := fun j => (Sum.inl j : V)
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let R := fun i => univ.filter (fun j => G.Adj (a i) (x j))
  (∃ w ∈ xs, ∃ e : Fin 18 ↪ V, ∃ z : Equiv.Perm (Fin 11), ∃ b : Equiv.Perm (Fin 6),
      (∀ i : Fin 11, e ⟨i.val, by omega⟩ = x (z i)) ∧
      (∀ i : Fin 6, e ⟨11+i.val, by omega⟩ = a (b i)) ∧
      (∀ i j, G.Adj (e i) (e j) ↔ ((i.val != j.val) && w.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)) = true)) →
  (¬∃ f : Fin 10 ↪ V, ∀ i j, i < j →
    (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j)) →
  ∃ p ∈ ([(292276065096782332756183954715051008,1380529957),
          (19523137072434939938920509635822592,2454267612),
          (19664648474187145090135602617648640,2454267611)] : List (ℕ × ℕ)),
    ∃ z : Equiv.Perm (Fin 11),
      (∀ i j, G.Adj (x (z i)) (x (z j)) ↔ p.1.testBit (11*i.val+j.val) = true) ∧
      ∀ j, (univ.filter (fun i => z j ∈ R i)).card = (p.2 >>> (3*j.val)) % 8 := by
  intro V a x G _ R rep avoid
  obtain ⟨w,mem,e,z,b,exts,rows,ed⟩ := rep
  rcases checked w mem with ⟨f,ok⟩ | ⟨p,hp,base,count⟩
  · exfalso
    apply avoid
    refine ⟨f.trans e, ?_⟩
    intro i j lt empty edge
    have on := (ed (f i) (f j)).mp edge
    exact Bool.false_ne_true ((ok i j lt empty).symm.trans on)
  · refine ⟨p,hp,z,?_,?_⟩
    · intro i j
      rw [← exts i, ← exts j, ed]
      exact iff_of_eq (congrArg (fun t => t = true) (base i j))
    · intro j
      rw [← count j]
      symm
      apply Finset.card_bij (fun i _ => b i)
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        have he := (ed ⟨11+i.val, by omega⟩ ⟨j.val, by omega⟩).mpr hi
        rw [rows, exts] at he
        exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, he⟩⟩
      · exact fun _ _ _ _ eq => b.injective eq
      · intro i hi
        obtain ⟨k,rfl⟩ := b.surjective i
        refine ⟨k,mem_filter.mpr ⟨mem_univ _, ?_⟩,rfl⟩
        apply (ed ⟨11+k.val, by omega⟩ ⟨j.val, by omega⟩).mp
        rw [rows, exts]
        exact (mem_filter.mp (mem_filter.mp hi).2).2

end Replay

def H1 : Prop :=
  let V := Fin 11 ⊕ Option (Fin 6)
  let o : V := .inr none
  let a := fun i => (Sum.inr (some i) : V)
  let x := fun j => (Sum.inl j : V)
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  (∀ j, ¬G.Adj o (x j)) → (∀ i, G.Adj o (a i)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ u v, (∀ t, G.Adj u t ↔ G.Adj v t) → u = v) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 6) →
  (∀ S : Finset V, S.card = 6 → G.IsIndepSet (S : Set V) →
    ((univ \ S).filter fun v => (S.filter (G.Adj v)).card = 1).card ≤ 3) →
  (∀ u, 5 ≤ G.degree u ∧ G.degree u ≤ 6) →
  (∀ v, G.degree v = 6 → ((G.neighborFinset v).filter (fun u => G.degree u = 6)).card ≤
    ((G.neighborFinset o).filter (fun u => G.degree u = 6)).card) →
  (¬∃ f : Fin 10 ↪ V, (∃ S : Finset (Fin 6), S.card ≤ 3 ∧ ∀ i j, f i = a j → j ∈ S) ∧
      ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
        ¬G.Adj (f i) (f j)) →
  let m := ∑ j : Fin 11, (univ.filter (fun k : Fin 11 => G.Adj (x j) (x k))).card
  (26 ≤ m ∧ m ≤ 31) → False

def H2 : Prop :=
  let V := Fin 11 ⊕ Option (Fin 6)
  let o : V := .inr none
  let a := fun i => (Sum.inr (some i) : V)
  let x := fun j => (Sum.inl j : V)
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  (∀ j, ¬G.Adj o (x j)) → (∀ i, G.Adj o (a i)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ u v, (∀ t, G.Adj u t ↔ G.Adj v t) → u = v) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 6) →
  (∀ S : Finset V, S.card = 6 → G.IsIndepSet (S : Set V) →
    ((univ \ S).filter fun v => (S.filter (G.Adj v)).card = 1).card ≤ 3) →
  (∀ u, 5 ≤ G.degree u ∧ G.degree u ≤ 6) →
  (∀ v, G.degree v = 6 → ((G.neighborFinset v).filter (fun u => G.degree u = 6)).card ≤
    ((G.neighborFinset o).filter (fun u => G.degree u = 6)).card) →
  (¬∃ f : Fin 10 ↪ V, (∃ S : Finset (Fin 6), S.card ≤ 3 ∧ ∀ i j, f i = a j → j ∈ S) ∧
      ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
        ¬G.Adj (f i) (f j)) →
  let m := ∑ j : Fin 11, (univ.filter (fun k : Fin 11 => G.Adj (x j) (x k))).card
  (32 ≤ m ∧ m ≤ 33) →
  ∃ w ∈ (
      ([0x1f8000429042a0d905382cc27a2d2a019981200,
    0x1f800078008c211e044c22c2383c432c68c0800,
    0x1f8000470081c12684ac25c07f023254d011200,
    0x1f80004cc045608b82c81c426866d4e80211200,
    0x1f80004cc045608b82c81a42a866d4e80211200,
    0x1f80004cc045608b82c823838866d4e80211200,
    0x1f80004cc045608b82a825838866d4e80211200,
    0x1f8000416041c0aa85342cc55b1391228911200,
    0x1f800060607c008a823414c15bc2190a2465000,
    0x1f800046404340aa854c2b45583665a8a044004] ++
      [0x1f80006a00aa0186832c0dc0781e52a22922200]) : List ℕ), ∃ e : Fin 18 ↪ V, ∃ z : Equiv.Perm (Fin 11), ∃ b : Equiv.Perm (Fin 6),
      (∀ i : Fin 11, e ⟨i.val, by omega⟩ = x (z i)) ∧
      (∀ i : Fin 6, e ⟨11+i.val, by omega⟩ = a (b i)) ∧
      (∀ i j, G.Adj (e i) (e j) ↔ ((i.val != j.val) && w.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)) = true)

def H3 : Prop :=
  let V := Fin 11 ⊕ Option (Fin 6)
  let o : V := .inr none
  let a := fun i => (Sum.inr (some i) : V)
  let x := fun j => (Sum.inl j : V)
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  (∀ j, ¬G.Adj o (x j)) → (∀ i, G.Adj o (a i)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ u v, (∀ t, G.Adj u t ↔ G.Adj v t) → u = v) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 6) →
  (∀ S : Finset V, S.card = 6 → G.IsIndepSet (S : Set V) →
    ((univ \ S).filter fun v => (S.filter (G.Adj v)).card = 1).card ≤ 3) →
  (∀ u, 5 ≤ G.degree u ∧ G.degree u ≤ 6) →
  (∀ v, G.degree v = 6 → ((G.neighborFinset v).filter (fun u => G.degree u = 6)).card ≤
    ((G.neighborFinset o).filter (fun u => G.degree u = 6)).card) →
  (¬∃ f : Fin 10 ↪ V, (∃ S : Finset (Fin 6), S.card ≤ 3 ∧ ∀ i j, f i = a j → j ∈ S) ∧
      ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
        ¬G.Adj (f i) (f j)) →
  let m := ∑ j : Fin 11, (univ.filter (fun k : Fin 11 => G.Adj (x j) (x k))).card
  (34 ≤ m ∧ m ≤ 35) →
  ∃ w ∈ (
      ([0x1f8000464084a129084c4e047a352c81e048900,
    0x1f800064103500ca03480ac0b92caa430265200,
    0x1f800064103500ca03880ac0b92caa430265200,
    0x1f80006180a88151068415c17947451a3944000,
    0x1f80006180a88151070415c17947451a3944000] ++
      ([0x1f800041e054a14a858c52c0f9c34a9414a6000] ++
      [0x1f80006c00a6010704342ac2b81f31c22941200])) : List ℕ), ∃ e : Fin 18 ↪ V, ∃ z : Equiv.Perm (Fin 11), ∃ b : Equiv.Perm (Fin 6),
      (∀ i : Fin 11, e ⟨i.val, by omega⟩ = x (z i)) ∧
      (∀ i : Fin 6, e ⟨11+i.val, by omega⟩ = a (b i)) ∧
      (∀ i j, G.Adj (e i) (e j) ↔ ((i.val != j.val) && w.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)) = true)

def H4 : Prop :=
  let V := Fin 11 ⊕ Option (Fin 6)
  let o : V := .inr none
  let a := fun i => (Sum.inr (some i) : V)
  let x := fun j => (Sum.inl j : V)
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  (∀ j, ¬G.Adj o (x j)) → (∀ i, G.Adj o (a i)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ u v, (∀ t, G.Adj u t ↔ G.Adj v t) → u = v) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 6) →
  (∀ S : Finset V, S.card = 6 → G.IsIndepSet (S : Set V) →
    ((univ \ S).filter fun v => (S.filter (G.Adj v)).card = 1).card ≤ 3) →
  (∀ u, 5 ≤ G.degree u ∧ G.degree u ≤ 6) →
  (∀ v, G.degree v = 6 → ((G.neighborFinset v).filter (fun u => G.degree u = 6)).card ≤
    ((G.neighborFinset o).filter (fun u => G.degree u = 6)).card) →
  (¬∃ f : Fin 10 ↪ V, (∃ S : Finset (Fin 6), S.card ≤ 3 ∧ ∀ i j, f i = a j → j ∈ S) ∧
      ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
        ¬G.Adj (f i) (f j)) →
  let m := ∑ j : Fin 11, (univ.filter (fun k : Fin 11 => G.Adj (x j) (x k))).card
  (m = 36) →
  ∃ w ∈ (
      [0x1f800044e04e0118862449449f020e52c80ab00,
    0x1f800045606c014884a423415f020e16c44d200,
    0x1f800044e078011884a425419f020e165589200,
    0x1f80004e0062212484942783183ea6ca02a6000,
    0x1f80006a008a8125066419813a1715608c0e0a0,
    0x1f800078008d012a04c823c3882e2b4de011200,
    0x1f80006900a9015205883840f84e4b9514a6000] : List ℕ), ∃ e : Fin 18 ↪ V, ∃ z : Equiv.Perm (Fin 11), ∃ b : Equiv.Perm (Fin 6),
      (∀ i : Fin 11, e ⟨i.val, by omega⟩ = x (z i)) ∧
      (∀ i : Fin 6, e ⟨11+i.val, by omega⟩ = a (b i)) ∧
      (∀ i j, G.Adj (e i) (e j) ↔ ((i.val != j.val) && w.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)) = true)

open Replay

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
  intro V o a x G inst R out ins free inj sz independent dom cover tri cm twins alpha sing deg peak avoid
  have localOnly : ¬∃ f : Fin 10 ↪ V, (∃ S : Finset (Fin 6), S.card ≤ 3 ∧ ∀ i j, f i = a j → j ∈ S) ∧
      ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
        ¬G.Adj (f i) (f j) := by
    rintro ⟨f,_,ok⟩
    exact avoid ⟨f,ok⟩
  let m := ∑ j : Fin 11, (univ.filter (fun k : Fin 11 => G.Adj (x j) (x k))).card
  have range : 26 ≤ m ∧ m ≤ 36 := Peak.bounds G out ins free alpha deg peak
  have cases : (26 ≤ m ∧ m ≤ 31) ∨ (32 ≤ m ∧ m ≤ 33) ∨ (34 ≤ m ∧ m ≤ 35) ∨ m = 36 := by omega
  rcases cases with h | h | h | h
  · exact (h1 G out ins tri cm twins alpha sing deg peak localOnly h).elim
  · have rep := h2 G out ins tri cm twins alpha sing deg peak localOnly h
    refine Replay.conclude _ ?_ G rep avoid
    exact (Replay.link _ _ (Replay.block _ [3081675114115,2463871102440,3104829571972,2663527094264,2664751340577,2256400773326,2257012910091,3081675212934,2241565222820,3081675213584] rfl (by decide +kernel))
        (by intro w hw; simp only [List.mem_singleton] at hw; subst w; right; decide +kernel))
  · have rep := h3 G out ins tri cm twins alpha sing deg peak localOnly h
    refine Replay.conclude _ ?_ G rep avoid
    exact (Replay.link _ _ (Replay.block _ [2587340909867,2895563262663,3082936493854,2579956094202,2579956094201] rfl (by decide +kernel))
        (Replay.link _ _ (by intro w hw; simp only [List.mem_singleton] at hw; subst w; right; decide +kernel)
        (by intro w hw; simp only [List.mem_singleton] at hw; subst w; right; decide +kernel)))
  · have rep := h4 G out ins tri cm twins alpha sing deg peak localOnly h
    refine Replay.conclude _ ?_ G rep avoid
    exact (Replay.block _ [2050993372647,2050993372648,2050993372647,2194901921445,1665872855986,2183235623637,2381594913951] rfl (by decide +kernel))

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
