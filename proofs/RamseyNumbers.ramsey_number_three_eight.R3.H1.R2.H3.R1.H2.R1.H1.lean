import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

-- Credit: @lfzax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8ea7b1ad51853f1dadfb8a090b6324e4ce1f151/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H2.R1.H2.lean
/- With no singleton supports there are 18 + δ pair supports.
   At 18 we have two triples. Above 18 the weighted bound still forces
   distinct pair supports, so restrict the graph to any nineteen of them. -/

/- The weighted count and pair normalization adapt @OrcaWhisper's argument.
   Eighteen pair supports are distinct. Up to renaming, the three missing
   pairs have five shapes. In the star case the eighteen supports already
   suffice. In the other cases take one triple support and use a Hall
   violation or one of fourteen refutations on nineteen vertices.
   Each refutation checks the input clauses and unit propagation in Lean. -/

namespace Zero20

namespace Rup19

def Holds (a : ℕ → Bool) (i : ℕ) : Prop := a (i/2) = decide (i%2 = 0)

def Sat (a : ℕ → Bool) (c : List ℕ) : Prop := ∃ i ∈ c, Holds a i

-- Bit i means that literal i has been shown false under the current assumptions.
private def marked (m i : ℕ) : Bool := decide (m / 2^i % 2 = 1)
private def mark (m i : ℕ) : ℕ := m ||| 2^i
private def flip (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

private def Respects (a : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ i, marked m i = true → ¬ Holds a i

private theorem step {a : ℕ → Bool} {m i : ℕ} (h : Respects a m) (e : ¬ Holds a i) :
    Respects a (mark m i) := by
  intro j hj
  have bit (n : ℕ) : marked n j = n.testBit j := by
    rw [marked,Nat.testBit_eq_decide_div_mod_eq]
  rw [bit,mark,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
  rcases hj with t | rfl
  · exact h _ ((bit m).trans t)
  · exact e

private theorem opposite {a : ℕ → Bool} {i : ℕ} (h : Holds a i) : ¬ Holds a (flip i) := by
  unfold Holds at *
  unfold flip
  split <;> rename_i b
  · rw [show (i+1)/2 = i/2 by omega,h,decide_eq_true b,
      decide_eq_false (show (i+1)%2 ≠ 0 by omega)]
    decide
  · rw [show (i-1)/2 = i/2 by omega,h,decide_eq_false b,
      decide_eq_true (show (i-1)%2 = 0 by omega)]
    decide

private theorem assume_neg {a : ℕ → Bool} (c : List ℕ) (notSat : ¬ Sat a c) :
    Respects a (c.foldl mark 0) := by
  suffices ∀ m, Respects a m → Respects a (c.foldl mark m) by
    apply this
    intro i hi
    simp [marked] at hi
  induction c with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro m good
    apply ih (fun ⟨i,h,p⟩ => notSat ⟨i,List.mem_cons_of_mem _ h,p⟩)
    exact step good (fun p => notSat ⟨x,by simp,p⟩)

abbrev DB := Array (List ℕ)

def Known (a : ℕ → Bool) (db : DB) (n : ℕ) : Prop :=
  ∀ i, i < n → Sat a (db[i]?.getD [])

-- Hints may only name earlier clauses. Ignore a hint unless it forces a
-- literal or all its literals have already been falsified.
private def propagate (db : DB) (n : ℕ) : List ℕ → ℕ → Bool
  | [], _ => false
  | j :: js, m =>
    if j < n then
      match (db[j]?.getD []).filter (fun x => !marked m x) with
      | [] => true
      | [x] => propagate db n js (mark m (flip x))
      | _ => propagate db n js m
    else false

private theorem forced {a : ℕ → Bool} {db : DB} {n : ℕ} (known : Known a db n)
    (js : List ℕ) (m : ℕ) (good : Respects a m) (pass : propagate db n js m = true) : False := by
  induction js generalizing m with
  | nil => simp [propagate] at pass
  | cons j js ih =>
    rw [propagate] at pass
    split at pass
    next h =>
      obtain ⟨v,hv,t⟩ := known j h
      have unmarked : marked m v = false := by
        cases hx : marked m v with
        | false => rfl
        | true => exact (good v hx t).elim
      have mem : v ∈ (db[j]?.getD []).filter (fun x => !marked m x) :=
        List.mem_filter.mpr ⟨hv, by simp [unmarked]⟩
      split at pass
      next eq => simp [eq] at mem
      next x eq =>
        rw [eq,List.mem_singleton] at mem
        subst x
        exact ih _ (step good (opposite t)) pass
      next => exact ih _ good pass
    next => contradiction

def verify (db : DB) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, js::rest =>
    propagate db n js ((db[n]?.getD []).foldl mark 0) && verify db (n+1) rest

theorem start {a : ℕ → Bool} {base : List (List ℕ)} (rest : List (List ℕ))
    (sat : ∀ c ∈ base, Sat a c) : Known a (base++rest).toArray base.length := by
  intro i hi
  simpa only [List.getElem?_toArray,List.getElem?_append_left hi,List.getElem?_eq_getElem hi,
    Option.getD_some] using sat base[i] (List.getElem_mem hi)

theorem extend {db : DB} {n : ℕ} {hints : List (List ℕ)}
    (pass : verify db n hints = true) {a : ℕ → Bool}
    (known : Known a db n) : Known a db (n + hints.length) := by
  induction hints generalizing n with
  | nil => exact known
  | cons js rest ih =>
    rw [verify,Bool.and_eq_true] at pass
    have now : Sat a (db[n]?.getD []) := Classical.byContradiction fun bad =>
      forced known js _ (assume_neg _ bad) pass.1
    rw [List.length_cons,show n + (rest.length + 1) = n + 1 + rest.length by omega]
    apply ih pass.2
    intro i hi
    rcases (show i = n ∨ i < n by omega) with rfl | lt
    · exact now
    · exact known i lt

theorem finish {db : DB} {n : ℕ} (empty : db[n]?.getD [] = [])
    {a : ℕ → Bool} (known : Known a db (n+1)) : False := by
  have last := known n (Nat.lt_succ_self _)
  simp [empty, Sat] at last

end Rup19

namespace Input18
open SimpleGraph Finset Rup19
variable {n : ℕ} [NeZero n]

-- Negative entries name three vertices and their edges ij, ik, jk.
-- Positive entries give a Hall witness and all possible edges.
def initial (neg : List (Fin n × Fin n × Fin n × ℕ × ℕ × ℕ))
    (pos : List (Finset (Fin n) × List ℕ)) : List (List ℕ) :=
  neg.map (fun (_,_,_,x,y,z) => [2*x+1,2*y+1,2*z+1]) ++
  pos.map (fun (_,xs) => xs.map (fun k => 2*k))

def inputOK (U : Fin n → Finset (Fin 7)) (E : Array (Fin n × Fin n))
    (neg : List (Fin n × Fin n × Fin n × ℕ × ℕ × ℕ))
    (pos : List (Finset (Fin n) × List ℕ)) : Bool :=
  neg.all (fun (i,j,k,x,y,z) => decide
    (E[x]? = some (i,j) ∧ E[y]? = some (i,k) ∧ E[z]? = some (j,k))) &&
  pos.all (fun (S,xs) => decide ((S.biUnion U).card < S.card) &&
    decide (∀ i ∈ S, ∀ j ∈ S, i < j → Disjoint (U i) (U j) →
        ∃ k ∈ xs, E[k]? = some (i,j)))

theorem initial_sound {U : Fin n → Finset (Fin 7)} {E : Array (Fin n × Fin n)}
    {neg : List (Fin n × Fin n × Fin n × ℕ × ℕ × ℕ)}
    {pos : List (Finset (Fin n) × List ℕ)} (ok : inputOK U E neg pos = true) :
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      (∀ i j, G.Adj i j → Disjoint (U i) (U j)) →
      (∀ I : Finset (Fin n), Gᶜ.IsClique I → I.card ≤ (I.biUnion U).card) →
      ∃ a : ℕ → Bool, ∀ c ∈ initial neg pos, Rup19.Sat a c := by
  classical
  intro G tri apart hall
  let a := fun k : ℕ => decide (G.Adj (E[k]?.getD (0,0)).1 (E[k]?.getD (0,0)).2)
  have positive {x : ℕ} {i j : Fin n} (atx : E[x]? = some (i,j)) (h : G.Adj i j) :
      Holds a (2*x) := by
    rw [Holds, show 2*x/2 = x by omega, show 2*x%2 = 0 by omega]
    simp [a, atx, h]
  have negative {x : ℕ} {i j : Fin n} (atx : E[x]? = some (i,j)) (h : ¬ G.Adj i j) :
      Holds a (2*x+1) := by
    rw [Holds, show (2*x+1)/2 = x by omega, show (2*x+1)%2 = 1 by omega]
    simp [a, atx, h]
  refine ⟨a, ?_⟩
  intro c hc
  rw [inputOK, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at ok
  rw [initial, List.mem_append] at hc
  rcases hc with hn | hp
  · obtain ⟨⟨i,j,k,x,y,z⟩, mem, rfl⟩ := List.mem_map.mp hn
    have checked := ok.1 _ mem
    simp only [decide_eq_true_eq] at checked
    obtain ⟨hx,hy,hz⟩ := checked
    change Sat a [2*x+1,2*y+1,2*z+1]
    by_cases ij : G.Adj i j
    · by_cases ik : G.Adj i k
      · have jk : ¬ G.Adj j k := fun e =>
          tri {i,j,k} (is3Clique_triple_iff.mpr ⟨ij,ik,e⟩)
        exact ⟨_, by simp, negative hz jk⟩
      · exact ⟨_, by simp, negative hy ik⟩
    · exact ⟨_, by simp, negative hx ij⟩
  · obtain ⟨⟨S,xs⟩, mem, rfl⟩ := List.mem_map.mp hp
    have checked := ok.2 _ mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨small,possible⟩ := checked
    change Sat a (xs.map (fun k => 2*k))
    by_contra no
    have absent (i : Fin n) (hi : i ∈ S) (j : Fin n) (hj : j ∈ S) (lt : i < j) :
        ¬ G.Adj i j := by
      intro edge
      obtain ⟨k,hk,eq⟩ := possible i hi j hj lt (apart _ _ edge)
      exact no ⟨_, List.mem_map.mpr ⟨k,hk,rfl⟩, positive eq edge⟩
    apply (not_lt_of_ge (hall S ?_)) small
    intro i hi j hj ne
    refine ⟨ne, ?_⟩
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact absent _ hi _ hj lt
    · exact fun e => absent _ hj _ hi gt e.symm

end Input18

-- Relabelling argument adapted from @OrcaWhisper.
namespace Label18
open Finset

private theorem other {a : Fin 7} {p : Finset (Fin 7)} (hp : p.card = 2) (ha : a ∈ p) :
    ∃ b, a ≠ b ∧ p = {a,b} := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hp
  rcases mem_insert.mp ha with h | h
  · rw [h]
    exact ⟨y, ne, rfl⟩
  · rw [mem_singleton.mp h]
    exact ⟨x, ne.symm, pair_comm _ _⟩

-- The two missing pairs either share one label or use four distinct labels.
private theorem place_two {p q : Finset (Fin 7)} (hp : p.card = 2) (hq : q.card = 2)
    (ne : p ≠ q) :
    ∃ σ : Equiv.Perm (Fin 7), p.map σ.toEmbedding = {0,1} ∧
      (q.map σ.toEmbedding = {0,2} ∨ q.map σ.toEmbedding = {2,3}) := by
  by_cases h : Disjoint p q
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp hp
    obtain ⟨c,d,cd,rfl⟩ := card_eq_two.mp hq
    have ac : a ≠ c := fun e => disjoint_left.mp h (show a ∈ _ by simp) (by simp [e])
    have ad : a ≠ d := fun e => disjoint_left.mp h (show a ∈ _ by simp) (by simp [e])
    have bc : b ≠ c := fun e => disjoint_left.mp h (show b ∈ _ by simp) (by simp [e])
    have bd : b ≠ d := fun e => disjoint_left.mp h (show b ∈ _ by simp) (by simp [e])
    have inj : Function.Injective (![a,b,c,d] : Fin 4 → Fin 7) := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair
      (![a,b,c,d] : Fin 4 → Fin 7) (Fin.castLE (by decide : 4 ≤ 7))
      inj (fun _ _ e => Fin.ext (congrArg (fun x : Fin 7 => x.val) e))
    have ha : σ a = 0 := hs 0
    have hb : σ b = 1 := hs 1
    have hc : σ c = 2 := hs 2
    have hd : σ d = 3 := hs 3
    exact ⟨σ, by simp [ha,hb], Or.inr (by simp [hc,hd])⟩
  · obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp h
    obtain ⟨b,ab,rfl⟩ := other hp ha
    obtain ⟨c,ac,rfl⟩ := other hq ha'
    have bc : b ≠ c := by rintro rfl; exact ne rfl
    have inj : Function.Injective (![a,b,c] : Fin 3 → Fin 7) := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair
      (![a,b,c] : Fin 3 → Fin 7) (Fin.castLE (by decide : 3 ≤ 7))
      inj (fun _ _ e => Fin.ext (congrArg (fun x : Fin 7 => x.val) e))
    have ea : σ a = 0 := hs 0
    have eb : σ b = 1 := hs 1
    have ec : σ c = 2 := hs 2
    exact ⟨σ, by simp [ea,eb], Or.inl (by simp [ea,ec])⟩

def M0 : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,2}}
def M1 : Finset (Finset (Fin 7)) := {{0,1},{0,2},{0,3}}
def M2 : Finset (Finset (Fin 7)) := {{0,1},{1,2},{2,3}}
def M3 : Finset (Finset (Fin 7)) := {{0,1},{1,2},{3,4}}
def M4 : Finset (Finset (Fin 7)) := {{0,1},{2,3},{4,5}}

-- Once two pairs are fixed, the third ranges over only nineteen pairs.
-- The kernel checks injectivity of every candidate permutation and that
-- one of them works for every remaining pair in each of the two cases.
set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
theorem place (M : Finset (Finset (Fin 7))) (h : M.card = 3)
    (d : ∀ p ∈ M, p.card = 2) :
    ∃ σ : Equiv.Perm (Fin 7), M.image (fun p => p.map σ.toEmbedding) ∈
      ({M0,M1,M2,M3,M4} : Finset (Finset (Finset (Fin 7)))) := by
  let moves : Fin 23 → Fin 7 → Fin 7 :=
    ![![1,0,2,3,4,5,6],
      ![0,1,2,3,4,6,5],
      ![0,1,3,2,6,4,5],
      ![0,1,3,4,2,5,6],
      ![0,1,3,4,5,2,6],
      ![0,1,3,4,5,6,2],
      ![1,0,2,4,5,3,6],
      ![1,0,2,4,5,6,3],
      ![1,0,2,5,3,4,6],
      ![1,2,0,5,3,6,4],
      ![1,2,0,5,6,3,4],
      ![1,0,3,2,4,5,6],
      ![1,0,3,4,2,5,6],
      ![1,0,3,4,5,2,6],
      ![1,0,3,4,5,6,2],
      ![1,2,0,3,4,5,6],
      ![1,2,0,4,5,6,3],
      ![3,4,0,1,2,5,6],
      ![3,4,0,1,5,2,6],
      ![3,4,0,1,5,6,2],
      ![3,4,1,0,2,5,6],
      ![3,4,1,0,5,2,6],
      ![3,4,1,0,5,6,2]]
  have inj : ∀ k i j, moves k i = moves k j → i = j := by
    unfold moves
    decide +kernel
  have finish (s t : Finset (Fin 7)) (hs : s = {0,2} ∨ s = {2,3})
      (ht : t.card = 2) (a : t ≠ {0,1}) (b : t ≠ s) :
      ∃ k : Fin 23,
        ({({0,1} : Finset (Fin 7)).image (moves k), s.image (moves k), t.image (moves k)} :
          Finset (Finset (Fin 7))) ∈ ({M0,M1,M2,M3,M4} : Finset (Finset (Finset (Fin 7)))) := by
    unfold moves
    rcases hs with rfl | rfl <;> revert t <;> decide +kernel
  obtain ⟨p,q,r,pq,pr,qr,rfl⟩ := card_eq_three.mp h
  obtain ⟨σ,ep,eq⟩ := place_two (d p (by simp)) (d q (by simp)) pq
  have a : r.map σ.toEmbedding ≠ {0,1} := fun bad =>
    pr (σ.finsetCongr.injective (ep.trans bad.symm))
  have b : r.map σ.toEmbedding ≠ q.map σ.toEmbedding := fun bad =>
    qr (σ.finsetCongr.injective bad.symm)
  obtain ⟨k,hk⟩ := finish _ _ eq ((card_map _).trans (d r (by simp))) a b
  let τ := Equiv.ofBijective (moves k)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j => inj k i j, rfl⟩)
  have comp (s : Finset (Fin 7)) :
      s.map (σ.trans τ).toEmbedding = (s.map σ.toEmbedding).image (moves k) := by
    rw [map_eq_image, map_eq_image, image_image]
    rfl
  refine ⟨σ.trans τ, ?_⟩
  simpa only [image_insert, image_singleton, comp, ep] using hk

end Label18

namespace Label18
open Finset SimpleGraph

abbrev Row := Finset (Fin 7)
abbrev Rows := Finset Row

def Fits (P : Fin 20 → Row) (U : Rows) := ∀ x ∈ U, ∃ i, P i = x

def base (M : Rows) : Rows := (univ : Row).powersetCard 2 \ M

structure Model (G : SimpleGraph (Fin 20)) (P : Fin 20 → Row) : Prop where
  tri : G.CliqueFree 3
  apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j)
  hall : ∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card

def Reject (U : Rows) : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (P : Fin 20 → Row), Model G P → Fits P U → False

def Deny (M : Rows) : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (P : Fin 20 → Row), Model G P → Fits P (base M) →
    (∃ i, (P i).card = 3) → False

private theorem permute {G : SimpleGraph (Fin 20)} {P : Fin 20 → Row}
    (valid : Model G P) (σ : Equiv.Perm (Fin 7)) :
    Model G (fun i => (P i).map σ.toEmbedding) := by
  refine ⟨valid.tri, fun i j h => (disjoint_map _).mpr (valid.apart i j h), ?_⟩
  intro I free
  have e : I.biUnion (fun i => (P i).map σ.toEmbedding) = (I.biUnion P).map σ.toEmbedding := by
    ext y
    simp only [mem_biUnion, mem_map_equiv]
  rw [e, card_map]
  exact valid.hall _ free

-- The smaller graph is induced on one occurrence of each row.
theorem restrict {n : ℕ} (U : Rows) (A : Fin n → Row)
    (ok : (∀ i, A i ∈ U) ∧ ∀ i j, A i = A j → i = j)
    (no : ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      (∀ i j, G.Adj i j → Disjoint (A i) (A j)) →
      (∀ I : Finset (Fin n), Gᶜ.IsClique I → I.card ≤ (I.biUnion A).card) → False) :
    Reject U := by
  intro G P valid fits
  choose f hf using (fun i => fits _ (ok.1 i))
  let e : Fin n ↪ Fin 20 :=
    ⟨f, fun i j h => ok.2 i j ((hf i).symm.trans ((congrArg P h).trans (hf j)))⟩
  have he (i) : P (e i) = A i := hf i
  apply no (G.comap e)
    (CliqueFree.comap (SimpleGraph.Embedding.comap e G).isContained valid.tri)
  · intro i j h
    rw [← he, ← he]
    exact valid.apart _ _ h
  · intro I h
    have free : Gᶜ.IsClique (I.map e) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (h hi hj (fun eq => ne (congrArg e eq))).2⟩
    have cov : (I.map e).biUnion P = I.biUnion A := by
      ext a
      simp only [mem_biUnion, mem_map]
      constructor
      · rintro ⟨_,⟨i,hi,rfl⟩,ha⟩
        exact ⟨i,hi,by rwa [← he]⟩
      · rintro ⟨i,hi,ha⟩
        exact ⟨e i,⟨i,hi,rfl⟩,by rwa [he]⟩
    have t := valid.hall _ free
    rw [card_map,cov] at t
    exact t

-- In the complete triple case all four supports meet pairwise.
def Short (U : Rows) (q : Row) : Prop :=
  let W := insert q (q.powersetCard 2)
  q.powersetCard 2 ⊆ U ∧ (W.biUnion id).card < W.card ∧
    ∀ p ∈ W, ∀ t ∈ W, ¬ Disjoint p t

instance (U : Rows) (q : Row) : Decidable (Short U q) := by
  unfold Short
  dsimp only
  infer_instance

private theorem short_reject {G : SimpleGraph (Fin 20)} {P : Fin 20 → Row}
    {U : Rows} (valid : Model G P) (fits : Fits P U) (i : Fin 20) (small : Short U (P i)) :
    False := by
  let W := insert (P i) ((P i).powersetCard 2)
  let I := univ.filter (fun j => P j ∈ W)
  have eq : I.image P = W := by
    ext t
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    · intro ht
      obtain ⟨j,hj⟩ : ∃ j, P j = t := by
        rcases mem_insert.mp ht with h | h
        · exact ⟨i,h.symm⟩
        exact fits _ (small.1 h)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ ht⟩,hj⟩
  have free : Gᶜ.IsClique I := by
    intro x hx y hy ne
    exact ⟨ne,fun edge => small.2.2 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
      (valid.apart _ _ edge)⟩
  have cov : W.biUnion id = I.biUnion P := by
    rw [← eq]
    ext t
    simp [mem_biUnion]
  have bound : W.card ≤ I.card := by rw [← eq]; exact card_image_le
  have last := valid.hall _ free
  rw [← cov] at last
  exact (not_lt_of_ge (bound.trans last)) small.2.1

def Orbit (M T : Rows) (moves : List (Fin 7 → Fin 7)) (q : Row) : Prop :=
  ∃ f ∈ moves, (∀ i j, f i = f j → i = j) ∧ M.image (fun p => p.image f) = M ∧ q.image f ∈ T

instance (M T : Rows) (moves : List (Fin 7 → Fin 7)) (q : Row) :
    Decidable (Orbit M T moves q) := by unfold Orbit; infer_instance

private theorem transport {M : Rows} {P : Fin 20 → Row} (fits : Fits P (base M))
    (σ : Equiv.Perm (Fin 7)) :
    Fits (fun i => (P i).map σ.toEmbedding) (base (M.image (fun p => p.map σ.toEmbedding))) := by
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  let y := x.map σ.symm.toEmbedding
  have eq : y.map σ.toEmbedding = x := σ.finsetCongr.apply_symm_apply x
  have mem : y ∈ base M := mem_sdiff.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp a).2⟩,
      fun hy => b (mem_image.mpr ⟨y,hy,eq⟩)⟩
  obtain ⟨j,hj⟩ := fits y mem
  exact ⟨j,by change (P j).map σ.toEmbedding = x; rw [hj,eq]⟩

private theorem block {G : SimpleGraph (Fin 20)} {P : Fin 20 → Row}
    {M T : Rows} {moves : List (Fin 7 → Fin 7)}
    (valid : Model G P) (fits : Fits P (base M))
    (no : ∀ q ∈ T, Reject (insert q (base M))) (i : Fin 20)
    (bad : Short (base M) (P i) ∨ Orbit M T moves (P i)) : False := by
  rcases bad with short | ⟨f,_,inj,hf,mem⟩
  · exact short_reject valid fits i short
  let σ := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun _ _ => inj _ _,rfl⟩)
  have h : M.image (fun p => p.map σ.toEmbedding) = M := by
    simp only [map_eq_image]
    exact hf
  have e := transport fits σ
  rw [h] at e
  apply no _ mem G _ (permute valid σ)
  intro p hp
  rcases mem_insert.mp hp with hp | hp
  · exact ⟨i,by change (P i).map σ.toEmbedding = p; rw [map_eq_image]; exact hp.symm⟩
  · exact e _ hp

theorem exclude (M T : Rows) (moves : List (Fin 7 → Fin 7))
    (no : ∀ q ∈ T, Reject (insert q (base M)))
    (three : ∀ q ∈ (univ : Row).powersetCard 3, Short (base M) q ∨ Orbit M T moves q) :
    Deny M := by
  rintro G P valid fits ⟨i,hi⟩
  exact block valid fits no i (three _ (mem_powersetCard.mpr ⟨subset_univ _,hi⟩))

theorem classify (d0 : Deny M0) (d1 : Deny M1) (d2 : Deny M2) (d3 : Deny M3) (d4 : Deny M4)
    (G : SimpleGraph (Fin 20)) (P : Fin 20 → Row)
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (num : (univ.filter (fun i => (P i).card = 2)).card = 18)
    (inj : Set.InjOn P {i | (P i).card = 2})
    (triple : ∃ i, (P i).card = 3) : False := by
  let I := univ.filter (fun i => (P i).card = 2)
  let A := (univ : Row).powersetCard 2
  let M := A \ I.image P
  have sub : I.image P ⊆ A := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hi).2⟩
  have card : (I.image P).card = 18 :=
    (card_image_of_injOn (fun _ hi _ hj => inj (mem_filter.mp hi).2 (mem_filter.mp hj).2)).trans num
  have count : M.card = 3 := by
    rw [show M = A \ I.image P from rfl, card_sdiff_of_subset sub, card]
    unfold A
    decide +kernel
  obtain ⟨σ,hσ⟩ := place M count (fun p h => (mem_powersetCard.mp (mem_sdiff.mp h).1).2)
  have denied : ∀ m ∈ ({M0,M1,M2,M3,M4} : Finset Rows), Deny m := by
    intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption
  have fits : Fits P (base M) := by
    intro x hx
    obtain ⟨h,e⟩ := mem_sdiff.mp hx
    have t : x ∈ I.image P := by
      by_contra n
      exact e (mem_sdiff.mpr ⟨h,n⟩)
    obtain ⟨i,_,eq⟩ := mem_image.mp t
    exact ⟨i,eq⟩
  apply denied _ hσ G _ (permute ⟨tri,apart,hall⟩ σ) (transport fits σ)
  obtain ⟨i,hi⟩ := triple
  exact ⟨i, (card_map _).trans hi⟩

end Label18

namespace T0x7
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{0,1,2}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,9),(0,10),(0,11),(0,15),(0,16),(0,17),(1,4),(1,6),(1,7),(1,8),(1,10),(1,11),(1,13),(1,14),(1,17),(2,4),(2,5),(2,7),(2,8),(2,9),(2,11),(2,12),(2,14),(2,16),(3,4),(3,5),(3,6),(3,8),(3,9),(3,10),(3,12),(3,13),(3,15),(4,9),(4,10),(4,11),(4,15),(4,16),(4,17),(5,8),(5,10),(5,11),(5,13),(5,14),(5,17),(6,8),(6,9),(6,11),(6,12),(6,14),(6,16),(7,8),(7,9),(7,10),(7,12),(7,13),(7,15),(8,15),(8,16),(8,17),(9,13),(9,14),(9,17),(10,12),(10,14),(10,16),(11,12),(11,13),(11,15),(12,17),(12,18),(13,16),(13,18),(14,15),(14,18),(15,18),(16,18),(17,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,5,10,0,4,43),(0,5,11,0,5,44),(0,5,17,0,8,47),(0,6,9,1,3,49),(0,6,11,1,5,50),(0,6,16,1,7,53),(0,7,9,2,3,55),(0,7,10,2,4,56),(0,7,15,2,6,59),(0,9,17,3,8,65),(0,10,16,4,7,68),(0,11,15,5,6,71),(1,4,10,9,13,37),(1,4,11,9,14,38),(1,4,17,9,17,41),(1,6,8,10,12,48),(1,6,11,10,14,50),(1,6,14,10,16,52),(1,7,8,11,12,54),(1,7,10,11,13,56),(1,7,13,11,15,58),(1,8,17,12,17,62),(1,10,14,13,16,67),(1,11,13,14,15,70),(2,4,9,18,22,36),(2,4,11,18,23,38),(2,4,16,18,26,40),(2,5,8,19,21,42),(2,5,11,19,23,44),(2,5,14,19,25,46),(2,7,8,20,21,54),(2,7,9,20,22,55),(2,7,12,20,24,57),(2,8,16,21,26,61),(2,9,14,22,25,64),(2,11,12,23,24,69),(3,4,9,27,31,36),(3,4,10,27,32,37),(3,4,15,27,35,39),(3,5,8,28,30,42),(3,5,10,28,32,43),(3,5,13,28,34,45),(3,6,8,29,30,48),(3,6,9,29,31,49),(3,6,12,29,33,51),(3,8,15,30,35,60),(3,9,13,31,34,63),(3,10,12,32,33,66),(4,9,17,36,41,65),(4,10,16,37,40,68),(4,11,15,38,39,71),(5,8,17,42,47,62),(5,10,14,43,46,67),(5,11,13,44,45,70),(6,8,16,48,53,61),(6,9,14,49,52,64),(6,11,12,50,51,69),(7,8,15,54,59,60),(7,9,13,55,58,63),(7,10,12,56,57,66),(12,17,18,72,73,80),(13,16,18,74,75,79),(14,15,18,76,77,78)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({0,1,4,5,12},[0,9]),({0,2,4,6,13},[1,18]),({0,3,4,7,14},[2,27]),({1,2,5,6,15},[10,19]),({1,3,5,7,16},[11,28]),({2,3,6,7,17},[20,29]),({0,1,8,9,12},[3,12]),({0,2,8,10,13},[4,21]),({0,3,8,11,14},[5,30]),({1,2,9,10,15},[13,22]),({1,3,9,11,16},[14,31]),({2,3,10,11,17},[23,32]),({1,2,12,13,15},[15,24]),({0,2,12,13,15},[6,24]),({0,1,12,13,15},[6,15]),({1,3,12,14,16},[16,33]),({0,3,12,14,16},[7,33]),({0,1,12,14,16},[7,16]),({2,3,13,14,17},[25,34]),({0,3,13,14,17},[8,34]),({0,2,13,14,17},[8,25]),({2,3,15,16,17},[26,35]),({1,3,15,16,17},[17,35]),({1,2,15,16,17},[17,26]),({4,5,8,9,12},[36,42]),({4,6,8,10,13},[37,48]),({4,7,8,11,14},[38,54]),({5,6,9,10,15},[43,49]),({5,7,9,11,16},[44,55]),({6,7,10,11,17},[50,56]),({5,6,12,13,15},[45,51]),({4,6,12,13,15},[39,51]),({4,5,12,13,15},[39,45]),({5,7,12,14,16},[46,57]),({4,7,12,14,16},[40,57]),({4,5,12,14,16},[40,46]),({6,7,13,14,17},[52,58]),({4,7,13,14,17},[41,58]),({4,6,13,14,17},[41,52]),({6,7,15,16,17},[53,59]),({5,7,15,16,17},[47,59]),({5,6,15,16,17},[47,53]),({9,10,12,13,15},[63,66]),({8,10,12,13,15},[60,66]),({8,9,12,13,15},[60,63]),({9,11,12,14,16},[64,69]),({8,11,12,14,16},[61,69]),({8,9,12,14,16},[61,64]),({10,11,13,14,17},[67,70]),({8,11,13,14,17},[62,70]),({8,10,13,14,17},[62,67]),({10,11,15,16,17},[68,71]),({9,11,15,16,17},[65,71]),({9,10,15,16,17},[65,68]),({13,14,15,16,17},[74,76]),({12,14,15,16,17},[72,76]),({12,13,15,16,17},[72,74]),({3,7,8,11,14,18},[30,54,77]),({3,5,7,11,16,18},[28,44,79]),({2,6,10,11,17,18},[23,50,80]),({2,4,6,10,13,18},[18,37,75]),({1,5,9,10,15,18},[13,43,78]),({2,6,9,10,15,18},[22,49,78]),({1,5,9,11,16,18},[14,44,79]),({1,5,6,9,15,18},[10,49,78]),({3,4,7,11,14,18},[27,38,77]),({1,5,8,9,12,18},[12,42,73]),({3,7,9,11,16,18},[31,55,79]),({0,4,8,11,14,18},[5,38,77]),({1,4,5,9,12,18},[9,36,73]),({1,5,7,9,16,18},[11,55,79]),({0,4,8,9,12,18},[3,36,73]),({2,5,6,10,15,18},[19,43,78]),({3,7,10,11,17,18},[32,56,80]),({2,6,7,10,17,18},[20,56,80]),({2,6,8,10,13,18},[21,48,75]),({0,4,8,10,13,18},[4,37,75]),({3,6,7,11,17,18},[29,50,80])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [9,13,39,71,111,127,130,135,139,141],
  [3,13,25,51,71,79,81,85,135],
  [9,13,39,67,68,71,83,85,95,111,131,135,139],
  [9,13,39,67,71,83,85,95,111,127,131,135,139,141],
  [23,71,79,111,143],
  [9,13,39,71,83,85,95,111,127,135,139,141],
  [9,13,25,59,65,85,139,143],
  [9,13,39,83,85,95,105,111,127,139,141],
  [23,39,55,61,75,107,111,127,139,141,143],
  [9,23,39,55,61,83,105,107,111,127,139,141,143],
  [39,55,75,127,137,139,141],
  [9,39,55,61,83,85,105,107,111,127,139,141],
  [9,13,39,83,85,105,111,127,139,141],
  [9,23,65,71,75,81,111,139],
  [39,83,85,105,111,127,139,141],
  [39,75,83,111,127,137,139,141,143],
  [39,55,71,73,97,111,139,141,143],
  [5,20,25,39,41,54,71,74,76,97,105,111,127,130,133,137,139,141],
  [5,20,25,39,54,61,71,74,97,105,111,127,130,137,139,141,143],
  [39,71,73,74,97,105,111,127,130,137,139,141,143],
  [1,39,55,73,83,97,105,111,127,139,141,143],
  [5,41,53,105,111,135,137],
  [39,111,127,139,141],
  [3,9,17,24,65,93,109,146],
  [17,35,97,99,118],
  [3,13,17,35,41,65,79,93,97,143,146,153],
  [39,43,53,99,131],
  [13,17,29,35,39,41,49,53,65,74,79,93,97,159,161],
  [35,39,53,65,74,79,93,97,103,110,113,127,141,161],
  [31,35,39,53,55,65,79,97,99,110,121,127,135,141,151],
  [3,35,39,53,55,65,79,97,99,103,110,115,121,127,141,151],
  [45,79,97,115,121,127,141,143],
  [23,31,35,45,97,127,141],
  [39,55,65,79,103,110,113,127,141,161],
  [39,43,65,79,97,113,127,141,143],
  [5,39,97,99,105,127,141],
  [5,39,43,65,73,79,97,103,110,113,127,141,161],
  [39,41,43,75,79,127,141],
  [31,39,59,65,73,75,127,141],
  [39,127,139,141],
  [17,21,37,41,79,97,99,127,137,139,141,143],
  [17,21,41,97,99,127,139,141],
  [9,21,31,41,63,75,127,137,139,141,143],
  [17,21,41,57,75,109,111,127,131,139,143],
  [17,21,31,41,63,75,79,127,139,141,143],
  [13,17,21,41,75,79,99,111,127,137],
  [15,17,43,55,75,77,79,99],
  [6,13,15,17,43,51,75,77,79,93,99,100,108,121],
  [6,13,17,21,31,41,43,51,75,79,89,93,99,100,121,131],
  [17,21,31,41,51,63,75,79,99,127,139,141],
  [18,37,38,41,43,57,67,75,83,100,119,123],
  [17,21,31,38,51,63,99,127,139,141],
  [17,21,31,41,77,79,87],
  [9,17,19,21,31,41,63,75,79,87,109,127,139,141],
  [17,21,31,41,51,63,79,87,98,127,139,141],
  [5,13,17,43,51,75,111,125],
  [43,51,55,63,75,79,83,98,109,115,125,155],
  [21,59,82,127,141],
  [19,43,51,75,83],
  [13,17,35,37,43,51,63,75,79,83,87,98,119],
  [17,35,37,43,51,63,67,75,79,83,87,98,119,139],
  [17,18,21,40,43,51,63,75,79,83,87,98,107,111,119,127,139],
  [17,21,31,40,43,51,59,63,75,79,83,87,98,127,139,141],
  [9,21,79,83,87,127,139,141],
  [17,21,28,31,51,63,79,87,98,127,139,141],
  [13,15,17,27,47,57,63,75,113],
  [21,31,38,127,139,141],
  [13,17,21,38,46,54,65,71,75,79,83,95,127,139,141,143],
  [13,17,19,21,38,46,49,54,65,75,79,83,95,127,139,141],
  [5,21,49,75,79,82,127,139,141],
  [13,17,21,38,46,49,54,65,75,79,83,95,127,139,141],
  [18,38,43,51,59,61,72,95,113,127,141,155,161],
  [13,18,38,43,51,54,65,69,75,79,83,95,113,127,141,143,161],
  [51,59,99,127,129,135,141],
  [5,13,21,38,46,49,54,65,75,79,95,127,139,141],
  [13,21,38,46,49,65,75,127,139,141],
  [13,21,24,38,46,49,74,79,83,97,127,139,141,143],
  [13,19,29,38,49,51,65,69,74,79,83,85,97,113,127],
  [7,21,51,65,79,111,113,127,137],
  [7,13,21,24,38,46,49,65,74,79,83,97,127,139,141],
  [15,24,55,74,79,81,93,105,110,121,161],
  [7,13,21,24,38,46,49,65,74,79,97,127,139,141],
  [127,139,141],
  [13,75,79,87,113,121,133,139,141],
  [13,57,75,85,87,91,98,121,129,153],
  [13,23,75,79,85,87,98,121,129,143,153],
  [13,21,47,75,79,85,87,91,105,121,129,153],
  [13,18,31,47,53,63,72,75,79,85,87,91,121,161],
  [13,55,75,79,87,91,112,121,139,141],
  [13,25,75,79,85,87,95],
  [25,57,73,75,79,87,88,91,95,101,107,111,121,139,141],
  [13,75,79,87,111,121,133,139,141],
  [13,57,60,75,79,86,99,111,121,133,139,141],
  [35,53,73,75,81,84,99,107,111,133,139,141],
  [13,35,53,57,73,75,79,84,86,99,111,121,133,139,141,143],
  [13,57,75,79,86,99,111,121,133,139,141],
  [23,75,79,99,111,121,139,141,143],
  [21,23,75,85,86,99,101,111,112,115,121,131,133,137],
  [23,75,85,86,99,101,111,112,115,121,131,133,137,139,141,159],
  [13,75,79,111,121,133,139,141],
  [6,25,31,33,49,63,65,75,79,87,121,133],
  [75,79,111,121,133,139,141],
  [75,79,87,93,95,113,121,131,133,139,141],
  [39,75,89,99,109,113,121,131,141,143],
  [21,65,75,76,99,100,109,113,121,131,133,139,141,143,157],
  [75,79,121,133,139,141],
  [15,23,33,45,73,79,93,121,125],
  [15,33,65,79,87,93,97,113,121],
  [15,73,79,97,99,121,141,143],
  [15,33,73,74,79,86,93,97,99,121,141],
  [33,74,79,81,85,86,97,99,121,141,143],
  [15,33,65,74,79,97,113,121,133,141],
  [15,33,37,65,73,76,79,95,97,111,112,121,141,143],
  [15,33,65,79,91,97,111,112,121,141,143],
  [13,39,43,79,97,99,105,131],
  [23,39,43,74,79,84,109,111,112,131,159],
  [15,33,43,65,73,74,79,97,99,121,131,141],
  [15,33,43,65,74,79,91,97,99,101,111,121,131,141],
  [23,33,43,74,79,82,87,97,98,111,112,121,131,153,159],
  [65,74,79,97,121,133,139,141],
  [13,41,47,79,97,99,116,121],
  [13,41,43,47,79,97,99],
  [9,13,57,63,73,97,99,121,139],
  [22,33,41,47,60,74,85,106,121,133,139,141],
  [41,45,47,97,129,131],
  [13,31,47,63,74,79,97,99,121,133,139,141],
  [13,27,28,41,57,74,85,87,95,133,139,141,157],
  [27,28,47,64,74,84,105,107,108,121,131,133,157],
  [34,81,101,121],
  [13,28,31,41,47,63,64,73,74,79,87,97,98,121,131,133,139,141],
  [33,41,47,85,97,118,131],
  [28,31,35,85,104,108,151,157],
  [28,31,33,35,41,47,64,72,85,97,98,108,125,131,133,139,141,151],
  [13,28,31,33,41,47,64,72,74,79,85,87,97,98,121,131,133,139,141],
  [13,28,31,41,47,64,72,74,79,85,87,97,98,118,121,131,133,139,141],
  [13,28,31,41,47,63,64,74,79,87,97,98,121,131,133,139,141],
  [13,28,31,33,47,60,74,79,85,97,98,121,125,131,133,139,141],
  [11,13,28,31,33,40,47,60,74,79,85,87,97,98,121,131,133,139,141],
  [11,13,28,31,40,47,59,60,74,79,85,87,97,98,121,131,133,137,139,141],
  [39,53,57,59,107,114],
  [34,39,57,59,107,121,133,139],
  [5,33,47,57,59,87,105,107,121,129,133,139],
  [13,28,31,47,63,64,74,79,87,97,98,121,131,133,139,141],
  [79,121,133,139,141],
  [33,57,81,88,91,93,100,131,139,141],
  [11,23,33,47,59,60,81,85,93,121,139,141,159],
  [15,33,45,81,85,131,137,159,161],
  [15,23,33,45,59,60,81,85,93,100,111,121,131,139,141,159],
  [15,23,33,45,59,81,85,93,100,111,121,131,139,141,159],
  [33,81,88,91,93,100,103,111,113,121,131,139,141],
  [61,85,97,111,113],
  [33,74,85,88,97,111,113,133,137,139,141,143],
  [33,48,73,97,111,121,141,143],
  [33,61,65,81,84,88,97,111,121,151,161],
  [33,81,88,91,93,100,103,111,113,121,133,139,141],
  [139,141],
  [9,23,33,35,61,85,97,121,123,129,141],
  [9,17,23,59,90],
  [6,23,31,40,59,69,131,135,141,145],
  [6,17,35,40,53,59,75,77,104,111,131,145],
  [17,23,35,40,53,59,69,75,85,111,121,129,131,141,145,153],
  [9,23,33,35,45,53,56,59,75,85,121,129,141,151],
  [9,23,33,35,53,56,59,75,85,121,129,141,151],
  [9,35,116,129],
  [23,25,33,35,41,141,143],
  [33,61,85,121,123,129,141],
  [11,23,33,41,59,60,85,121,123,141,143],
  [23,31,33,41,59,60,85,121,123,129,137,141],
  [11,23,33,41,59,60,85,121,123,129,141],
  [33,34,63,87,121,129,135],
  [23,31,33,59,60,85,121,123,129,141],
  [6,13,17,26,40,59,77,99,123,129,131,135,137,141,155],
  [13,23,33,40,59,60,85,123,129,131,135,137,141],
  [11,23,33,59,60,85,121,123,129,141],
  [19,26,41,59,79,99,121,123,129,135,141,159],
  [11,22,26,33,41,45,57,59,79,121,123,129,135,141],
  [11,15,17,59,79,99,123,129,141],
  [11,17,33,35,40,45,47,79,81,98,112,121,123],
  [15,17,81,85,142],
  [11,22,33,57,59,85,121,123,129,135,141],
  [11,57,59,75,77,99,107,119,129,141],
  [11,33,59,60,85,121,123,129,141],
  [11,41,45,83,117,121,123,129,141],
  [11,18,41,75,83,88,96,115,117,119,123,125,133,141],
  [11,33,41,60,85,104,121,123,129,141],
  [79,85,87,114,121,123],
  [31,33,41,63,67,85,87,97,121,123,129,131,141],
  [9,11,33,39,41,42,48,60,85,87,121,123,129,141,157],
  [33,85,121,123,129,141],
  [19,55,104,127,141],
  [33,85,97,123,127,129,141],
  [33,41,75,96,127,129,135,141],
  [41,75,79,85,87,127,129,141,143],
  [33,41,75,79,85,87,96,127,129,133,141],
  [33,41,75,85,87,96,127,129,133,141],
  [31,41,75,76,79,85,86,110,117,125,127,141,143,151],
  [41,75,79,85,86,96,110,117,125,127,141,143],
  [33,41,75,85,96,123,127,129,133,141],
  [31,33,75,85,87,127,129,141],
  [13,33,40,59,63,75,79,85,96,123,127,129,141],
  [13,27,29,33,75,79,85,123,127,129,133],
  [17,29,43,75,85,87,123,133],
  [9,20,69,76,79,91,127,129,141,151],
  [9,13,17,59,85,90],
  [13,33,40,59,75,79,85,87,96,123,127,129,133,141],
  [33,40,59,75,85,87,96,123,127,129,133,141],
  [33,85,123,129,141],
  [33,35,43,54,71,73,75,79,84,87,116,127,129,141],
  [41,43,75,79,87,127,141],
  [29,51,80,133],
  [5,15,29,33,35,40,59,71,73,75,79,84,89,127,129,141],
  [33,43,73,75,79,84,87,123,127,129,141],
  [17,33,73,87,109,127,131],
  [33,73,75,79,84,87,123,127,129,141],
  [29,33,73,75,79,84,89,103,115,123,127,129,137,141],
  [33,73,75,79,84,123,127,129,141],
  [13,33,73,75,114,121,129],
  [13,59,69,79,84,121,123,125,137,141,143,161],
  [13,17,20,59,69,73,79,84,121,123,125,129,137,141,161],
  [13,20,29,33,59,73,75,79,84,121,123,129,133,137,141,161],
  [29,33,73,75,79,84,121,123,129,133,141],
  [33,43,63,73,79,84,107,109,112,121,123,125,129,137,141,143,155],
  [28,33,63,73,75,79,84,87,93,96,101,107,109,112,115,121,123,129,133,137,141,143,155],
  [28,33,54,63,73,75,79,84,93,101,112,115,121,123,129,133,137,141,143],
  [28,33,54,63,73,75,79,84,121,123,129,133,137,141],
  [5,33,39,43,79,87,98,109,117,121,123,129,133,143],
  [33,73,75,79,84,123,129,141],
  [33,43,74,76,79,84,97,109,123,127,129,133,137,141,143],
  [9,33,35,47,74,76,79,95,97,119,127,129,133,141,143],
  [5,20,28,49,51,53,67,74,97,127,141,155],
  [33,74,76,79,84,95,97,109,119,123,127,129,133,137,141,143],
  [33,73,74,79,84,95,97,119,123,129,141,143],
  [30,79,84,97,115,117,119,123,125,137,141,157],
  [33,39,51,74,79,84,87,97,117,119,123,129,137,141,157],
  [19,23,25,73,117,119],
  [33,73,79,84,123,129,141],
  [25,33,49,91,103,109,111,123,129,137],
  [13,25,49,73,80,103,111,123,129,137],
  [13,25,29,33,49,73,88,91,103,111,123,129,137],
  [25,29,33,73,88,91,103,111,123,129,141],
  [25,33,63,73,111,121,123,135,137,159],
  [5,25,33,63,73,91,103,111,117,123,137,159],
  [5,25,33,39,41,63,87,111,123],
  [5,25,33,63,73,91,103,111,123,129,137,159],
  [5,15,45,73,91,117,129],
  [25,33,73,88,91,103,111,123,129,141],
  [27,29,33,51,91,111,114,123,137],
  [13,29,40,44,51,71,73,115,123,126,129,137,147],
  [13,27,29,33,44,49,51,73,91,103,111,123,129,137,147],
  [7,13,29,33,49,51,73,88,91,103,111,123,129,147],
  [10,17,29,81,83,123,137,157,159],
  [10,17,29,33,49,55,61,103,116,123,129,137,147,159],
  [33,123,129,141],
  [8,13,28,35,44,63,67,71,74,108,115,117,123,129,141],
  [1,13,15,18,38,60,63,67,77,93,108,115,117],
  [8,15,27,35,41,43,44,51,67,71,77,108,115,117,123,129,137,141],
  [7,71,77,117,119,127,141],
  [8,15,35,41,43,51,67,71,77,108,117,123,129,137,141],
  [15,17,35,41,69,71,77,117,123,127,129,137,141],
  [8,15,35,41,43,67,71,77,108,117,123,129,137,141],
  [1,15,41,43,48,77,87,123,127,137,141],
  [1,8,35,41,67,71,77,83,87,114,123,137,141],
  [8,15,35,41,43,67,71,123,129,137,141],
  [8,25,43,54,59,79,88,116,129,135,137,141],
  [5,11,15,29,59,79,123,129,133,135,137,141],
  [15,67,123,129,137,141],
  [9,29,41,42,61,67,75,79,93,98,110,127,129,131,155],
  [10,29,49,61,67,75,117,127,129,131,141,143],
  [15,29,49,61,67,81,121,141,143],
  [10,13,15,29,49,61,67,81,117,123,129,131,141,143],
  [10,13,15,29,49,61,67,117,123,129,131,141,143],
  [10,15,23,29,41,49,56,61,67,72,85,87,98,111,123,129,141,143],
  [70,116,123,129],
  [10,15,23,29,49,56,61,67,71,72,85,87,98,111,123,129,141,143],
  [15,29,67,123,129,131,141,143],
  [9,18,27,28,42,61,67,76,109,111,123,129,131,143],
  [9,27,28,42,61,67,76,79,109,111,123,129,131,143],
  [41,79,93,111,123,127,129,131,141,143],
  [15,27,28,41,67,79,111,123,129,131,141,143],
  [15,17,25,27,61,67,71,85,147,159],
  [15,27,41,63,67,111,123,127,129,131,143,159],
  [15,35,41,53,63,73,111,129,131],
  [15,27,41,61,63,64,111,121,123,129,131,159],
  [31,63,73,81,91,93,121,123,129,131],
  [15,47,94,121],
  [15,28,41,63,67,111,123,129,131,141,143],
  [15,63,73,76,79,91,98,109,111,123,129,131,143,159],
  [15,79,85,87,91,111,118,123,129,143],
  [15,28,63,67,111,123,129,131,141,143],
  [37,41,63,67,73,75,76,79,110,129,131,141,143,151],
  [41,67,72,75,79,83,85,87,110,117,121,123,129,135,141,143,151],
  [15,37,41,63,68,72,75,76,79,86,93,109,110,129,131,151],
  [37,41,64,71,72,76,79,83,110,117,121,123,129,141,151,157],
  [37,41,67,72,76,79,83,86,89,110,117,121,123,129,133,141,151],
  [15,37,41,63,67,72,75,76,79,83,85,89,109,110,117,121,123,129,131,141,143,151],
  [15,37,41,63,67,72,75,76,79,85,89,104,109,110,123,129,131,141,143,151],
  [15,41,42,63,67,76,79,89,107,109,110,123,129,131,141,143],
  [141],
  [13,41,44,67,71,73,79,81,111,115,121,123,125,129,135],
  [15,41,44,67,73,79,92,111,121,123,125,129,135],
  [15,41,79,130],
  [41,73,79,111,123,125,129,135],
  [40,59,73,79,111,121,123,125,129,131,135],
  [40,59,73,79,111,121,123,125,129,135],
  [73,79,111,123,125,129,135],
  [15,67,75,79,94,111,119,121,129,135],
  [44,72,75,79,94,111,119,123,129,135],
  [40,59,69,72,75,77,79,85,96,111,129,135],
  [79,111,123,125,129,135],
  [3,15,73,99,123,125,129],
  [3,15,41,44,64,73,84,91,117,121,123,125,129,133,135],
  [15,41,44,67,73,91,111,117,121,123,125,129,135,143],
  [67,73,91,103,111,121,123,125,129,135,143],
  [66,73,91,111,121,123,125,129,135],
  [73,91,103,111,121,123,125,129,135],
  [8,73,74,83,84,91,95,101,111,112,123,125,129,133,135],
  [14,103,111,135],
  [15,73,91,103,111,123,125,129,135],
  [15,41,44,67,75,85,94,111,119,121,123,125,129,135,147],
  [15,37,67,72,75,85,94,103,111,119,123,125,129,135],
  [33,37,85,116,129,135],
  [111,123,125,129,135],
  [13,57,73,99,111,121,125,129,133,139],
  [15,64,73,111,117,121,125,129,133,135,139],
  [15,73,111,117,121,125,129,133,135,139],
  [15,17,37,46,77,81,85,108,121,139,147,157],
  [15,17,37,40,46,59,69,72,77,85,108,111,121,129,133,135,139,147,157],
  [15,17,77,85,92,133,139],
  [15,111,117,121,125,129,133,135,139],
  [111,117,125,129,135,139],
  [15,81,83,101,111,121,125,139],
  [15,43,85,87,105,111,113,121,125,143],
  [15,41,83,87,91,111,113,115,121,143],
  [15,73,77,83,87,103,111,113,115,121,127,129,135,143],
  [15,43,73,83,87,103,111,113,115,121,127,129,135,143],
  [15,73,81,83,87,111,113,115,121,127,129,135,139],
  [15,81,83,87,98,105,111,115,116,121,125,129,135,139],
  [15,79,81,87,101,111,130,139],
  [15,81,83,87,98,105,111,115,116,125,129,135,139],
  [17,23,79,83,111,121,143],
  [17,23,33,39,56,59,67,69,79,81,83,111,116,121,125,129,135,157],
  [29,33,77,79,81,83,116,129,135,159,161],
  [111,125,129,135],
  [15,73,81,87,94,103,115,121,135],
  [23,48,83,95,103,121,129,143],
  [15,23,73,83,84,87,95,97,103,110,115,121,125,129,135,143,151],
  [15,73,81,83,84,87,91,95,103,110,115,121,125,129,135,143],
  [15,45,73,84,89,91,98,103,105,110,115,117,121,129],
  [15,73,77,81,87,89,91,103,110,121,125,129,135,143],
  [15,45,73,91,99,103,110,117,121,125,129,143,151],
  [27,43,85,86,97,103,108,110,125,151],
  [23,27,43,103,117,121,143],
  [41,51,60,86,108,143,153],
  [15,73,77,81,89,91,103,110,121,125,129,135,143],
  [8,15,23,43,73,77,83,91,99,103,110,117,121,125,129,143],
  [15,73,77,89,91,103,110,121,125,129,135,143],
  [30,37,65,119,121,143],
  [37,85,103,116,121,129,135,143],
  [15,77,89,110,121,125,129,135,143],
  [8,15,43,103,108,110,114,125,129,131,135,137,142],
  [8,15,41,43,65,103,110,117,125,129,131,135,137,142],
  [8,15,37,43,77,103,110,117,121,125,129,131,135,137,142],
  [8,15,41,43,84,97,98,103,108,110,115,117,121,125,129,131,135,137,142,151],
  [8,15,43,77,103,110,117,121,125,129,131,135,137,142],
  [8,15,43,77,103,110,121,125,129,131,135,137,142],
  [16,21,65,91,129,135],
  [8,15,43,77,85,91,110,117,121,125,129,131,135,142],
  [15,45,73,79,91,117,125,129,131],
  [23,27,67,81,84,97,110,115,117,121,125,131,151,157],
  [8,15,43,77,79,89,91,110,117,121,125,129,131,135,137,142],
  [15,77,89,110,121,125,129,135],
  [37,67,73,117,121,125,129,131,135,143],
  [59,87,107,117,135,137,143],
  [8,27,37,40,81,84,91,99,118,125,137,159],
  [8,23,27,29,40,84,93,95,109,159],
  [15,27,37,67,73,76,84,95,107,109,110,117,118,121,125,129,135,143],
  [15,27,37,44,67,73,76,84,95,107,109,110,117,118,121,125,129,135],
  [15,89,110,121,125,129,135],
  [13,49,67,77,81,121,125,135,143],
  [13,17,26,49,55,67,77,81,107,108,121,125,129,135],
  [13,17,26,49,67,94,121,125,129,135],
  [13,17,19,23,33,49,67,73,81,84,117,121,125,129,135,143],
  [13,17,19,23,33,36,49,67,69,73,81,84,89,110,117,121,125,129,135],
  [17,23,26,33,45,67,69,89,110,117,121,125,129,135],
  [21,33,36,58,73,81,84,103,107,159],
  [17,26,33,45,57,58,76,79,81,89,103,121,125,129,159],
  [17,26,33,41,45,57,58,79,81,89,103,121,125,129,159],
  [17,57,58,83,103,121,125,131,157,159],
  [17,22,26,33,45,67,69,89,110,121,125,129,135],
  [29,39,46,72,81,116,121,125,129,157],
  [39,85,116,121,125,129,154],
  [3,17,29,81,83,101,137,143,154,157,159],
  [89,110,121,125,129,135],
  [16,23,89,127,129,133,135],
  [9,23,35,129,133,137,139],
  [7,18,35,81,85,89,107,110,125,127,129,133,135],
  [35,81,87,101,107,117,129,130,133,135],
  [35,81,85,89,107,110,125,127,129,133,135],
  [67,71,100,143,147,148,157],
  [81,85,89,110,125,127,129,133,135],
  [7,73,89,127,129,131,133,135],
  [30,97,115,143],
  [17,23,35,73,74,97,101,110,115,127,129,133,143,147],
  [17,23,35,73,74,81,89,97,101,110,127,129,130,133,135,137,143,147],
  [23,35,73,74,81,89,97,110,127,129,130,133,135,137,143,147],
  [7,73,89,99,101,133,135,137],
  [7,57,73,74,89,101,133,135,137,147,159],
  [35,73,81,84,89,110,125,127,129,133,135],
  [3,61,73,81,89,99,101,125,129,133,135],
  [15,41,53,101,130,137],
  [14,89,101,127,129,133,135],
  [10,25,47,53,73,81,89,98,101,105,110,115,117,119,127,129],
  [10,15,53,61,73,81,87,89,98,101,110,115,119,127,129,131,133,135],
  [3,53,73,81,89,101,110,125,127,129,133,135],
  [81,89,110,125,127,129,133,135],
  [15,73,83,89,99,101,117,125,129,133,135],
  [37,43,85,99,101,127,129,133,135],
  [48,85,117,143],
  [125,129,135],
  [21,31,38,41,54,73,75,79,89,96,99,101,123,125,133,135,137],
  [13,31,47,73,79,89,91,99,101,123,125,133,135,139],
  [31,73,79,91,99,101,111,125,131,133,135,137],
  [41,79,111,130,135],
  [13,31,73,79,88,91,99,101,111,123,125,133,135,137],
  [47,73,79,91,99,101,123,125,133,135,139],
  [73,79,91,99,101,123,125,133,135,139],
  [41,72,75,79,96,112,115,119,123,135,137],
  [72,75,79,85,91,96,99,101,119,123,133,135,137,139],
  [16,41,72,75,79,85,91,101,119,127,133,143,151],
  [41,72,75,76,79,85,91,96,101,109,119,125,127,131,133,139,143],
  [23,29,39,40,62,72,79,99,109,119,131,133,143,151],
  [79,91,99,101,123,125,133,135,139],
  [23,41,73,101,121,125,127,131],
  [23,41,73,79,101,121,123,125,127,135],
  [17,22,41,51,57,73,79,99,101,121,123,125,127,131,135,139],
  [41,73,79,91,99,101,121,123,125,127,135,139],
  [13,39,59,73,79,97,99,101,105,131,135,137],
  [13,23,39,59,73,79,99,101,105,121,125,131,135,137,159],
  [23,39,40,59,62,73,79,99,101,121,123,125,127,131,135],
  [23,29,39,40,59,62,73,79,99,101,121,123,125,127,135],
  [73,79,91,99,101,121,123,125,127,135,139],
  [39,72,77,79,85,86,93,96,108,121,125,127,131,135,137],
  [79,91,99,101,123,125,135,139],
  [39,57,81,87,91,101,117,125,131],
  [13,59,65,73,79,81,98,101,117,123,137],
  [40,61,62,96,98,101,110,115,123,147,155],
  [23,73,79,81,98,101,105,115,117,123,125,131,139],
  [73,79,81,87,91,98,101,115,123,125,131,139],
  [39,41,79,130,133,135],
  [31,40,73,74,76,79,81,84,87,97,98,101,109,112,130,133,135,139,143],
  [73,79,81,87,91,98,101,115,123,125,135,139],
  [57,85,87,139,143],
  [19,23,79,111,127,143],
  [101,123,125,135,139],
  [23,73,79,93,117,121,125,133,135,139],
  [92,109,113,123,137],
  [8,39,110,113,123,125,131,137,161],
  [39,73,79,89,100,110,113,123,125,131,135,137],
  [8,19,38,60,69,73,79,108,110,113,117,121,125,135,137,139],
  [8,24,38,43,54,67,69,71,73,79,89,100,110,113,117,121,123,125,135,137,139],
  [73,79,89,100,105,110,113,117,123,125,131,135,137,139],
  [34,79,113,123],
  [7,39,111,113,123,125,131,137],
  [7,39,53,79,91,111,113,123,125,135,137],
  [7,9,53,79,111,113,123,125,135,137],
  [109,111,125,131,132],
  [7,79,111,113,123,125,135],
  [73,79,89,100,110,113,123,125,131,135,137,139],
  [7,79,89,100,110,113,123,125,131,135,137,139],
  [37,79,113,123,125,130,133,135,137,139,143],
  [7,24,79,89,100,110,113,123,125,135,137,139],
  [37,59,69,73,131,133,135,139],
  [7,51,69,76,79,100,109,110,113,125,131,133,135,139],
  [46,69,75,76,96,100,109,117,121,123,135,143,147,159],
  [79,100,113,123,125,135,139],
  [15,81,86,100,103,111,113,123,125,131,137],
  [50,91,117,121,125,131,143],
  [82,91,93,111,125,131,133,139,143],
  [15,91,100,103,111,113,123,125,131,133,135,139],
  [91,100,103,111,113,123,125,131,135,139],
  [39,86,89,91,93,99,100,121,125,131,133,135],
  [21,48,81,91,117,121,125,131],
  [21,81,91,100,110,117,121,123,125,131,133,139,157],
  [81,86,89,91,93,99,100,110,121,123,125,131,133,135,139],
  [39,89,91,93,99,113,123,125,127,131],
  [21,48,81,91,110,113,117,123,125,131,157],
  [21,81,91,100,110,113,117,123,125,131,133,139,157],
  [89,91,100,103,110,113,123,125,131,133,135,139],
  [8,13,39,110,113,121,123,125,131,161],
  [20,30,36,39,65,73,89,91,103,110,113,121,123,125,127,131,161],
  [33,73,89,91,100,103,105,110,113,117,121,123,125,127,131,135],
  [39,89,91,93,113,123,125,127,131,135],
  [15,39,41,89,91,110,113,117,121,123,125,127,131,135,161],
  [15,38,41,91,110,117,121,123,125,127,131,135,137],
  [23,38,41,67,117,121,123,125,135,139,143,161],
  [32,89,91,100,103,110,113,117,121,123,125,127,131,135,139],
  [33,73,89,91,100,103,110,113,117,121,123,125,127,131,135],
  [26,39,75,85,89,91,96,108,110,113,117,119,123,125,127,131,135,139],
  [30,75,119,139],
  [89,91,100,103,110,113,117,121,123,125,127,131,135,139],
  [39,75,85,89,113],
  [91,100,103,113,123,125,131,135,139],
  [55,71,75,113,137,139,143],
  [7,29,39,71,73,95,100,103,111,113,119,121,135,139,143,147],
  [39,91,100,103,111,113,123,125,135,137,139,143],
  [39,65,75,89,91,103,113,121,123,125,135,137,161],
  [30,77,97,121,123,125,135,137,143],
  [39,61,65,73,74,84,97,110,119,121,123,125,135,137,161],
  [39,65,89,91,103,110,113,121,123,125,135,137,143,161],
  [39,91,100,103,113,123,125,135,137,139,143],
  [21,43,75,91,99,100,103,115,121,123,125,135,139,143,157],
  [21,38,75,91,100,103,121,123,125,135,137,139,143],
  [21,31,38,60,100,103,108,135,139,143,147],
  [21,38,91,100,103,121,123,125,135,137,139,143],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[655]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 141 := by decide +kernel

def hints0 : List (List ℕ) := [
  [116,115,11,71,45,106,10,80,79,47,74,35,75,23,73,46,81,29,98,49,88,42,68,31,72,22],
  [38,65,8,102,5,80,22,72,34,110,54,88,49,114,50,89,18,67,39,71,11],
  [82,81,29,98,96,9,69,2,63,14,86,26,64,142,94,56,92,59,106,45,71,44,68,31,72,22,80,11,114,10],
  [143,46,73,23,75,35,74,47,106,45,71,11,114,10,80,22,72,31,68,44,94,93,41,67,38,65,8,102,6,69,18,89,13,63,2,83,34,110,54,88,49,98,29],
  [50,89,38,65,18,69,6],
  [141,144,79,78,22,72,31,68,10,114,11,71,45,106,42,88,39,67,145,94,56,92,59,96,52,90,43,73,23,75,35,74,37,65,7],
  [11,71,42,88,39,67,37,65,18,89,50,94,56,92,7],
  [51,113,146,85,84,14,63,2,83,82,46,73,29,98,96,26,64,23,75,35,74,32,68,0,90,55,110,3,69,147,114,49,88,54,102,42,10,80,79,47,106,57,44,93,53,41,22,120,121,123,61,117,124,62],
  [37,74,35,75,23,73,46,82,81,29,98,96,49,116,9,69,18,89,50,94,56,92,59,106,45,84,26,64,19,72,31,68,44,79,5],
  [149,88,54,110,55,90,42,68,31,72,19,92,56,94,145,85,14,63,0],
  [49,98,37,74,35,75,29,81,46,73,23],
  [39,67,150,115,114,10,80,151,88,42,68,31,72,22,113,19,92,56,94,38,85,21,69,9,83,82,46,73,29,96,32,75,23],
  [148,104,103,8,65,152,71,11,114,151,88,54,110,55,90,10,79,0,63,14,86,85,38,95,94,56,92,53,44,68,31,72,19,67,41,81,40,74,35,75,29,98,96,59,106,57,120,26,123,23,125,62,117,126,61],
  [49,114,145,94,56,92,37,65,7],
  [27,70,153,77,76,35,74,23,73,46,81,29,98,96,32,68,43,90,40,67,0,63,14,86,85,26,64,154,123,88,42,71,4,92,59,106,19,72,34,110,54,102,57,120,7,65,38,95,94,53,126,61,117,62,44,78,127,17],
  [151,65,49,98,97,29,83,81,46,73,23,77,11,71,8,103,2,63,14,85,45,106,59,92,56,94,145,93,67,41],
  [38,95,94,56,92,36,73,23,77,11,71,45,106,59,96,42,68,31,72,29,81,41,67,19],
  [89,30,70,10,79,47,74,35,76,141,113,75,28,23,126,73,46,81,29,98,21,86,26,123,61,117,8,102,54,110,55,127,128,62],
  [45,106,42,68,31,72,158,50,95,94,56,92,59,96,29,81,41,67,19],
  [157,65,6,69,15,159,71,11,77,76,35,74,23,73,46,81,29,96,32,68,43,127,90,40,67,145,95,94,56,92,59,106,53,126,19,72,34,110,54,102,57,120,62,117,61,123,24]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 141 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 141) : Known a db 161 :=
  extend proof0 h

def hints20 : List (List ℕ) := [
  [36,73,23,77,75,35,74,11,71,42,68,32,96,31,72,29,83,2,104,54,110,55,90,40,67,150,70,30,89,50,94,56,92,19],
  [31,72,22,80,10,70,33,110,55,90,52,98,96,32,76,26,64,8,102,5],
  [58,100,99,155,87,48,116,115,156,88,160,85,84,14,63,161,65,6,69,21,113,15,162,68,42,71,11,77,76,35,74,23,73,43,127,90,52,98,40,67,26,123,18,120,89,62,117,61,126,53,95,50],
  [129,69,9,116,10,79,47,106,57,103,51,113,52,90,3],
  [103,102,54,110,55,101,14,63,2],
  [50,89,30,70,11,164,21,113,52,90,165,57,106,47,78,22,124,131,62],
  [33,110,55,101,48,87,27],
  [32,97,26,123,64,61,119,117,60,166,115,114,9,69,21,113,52,90,165,167,70,10,79,47,106,57,89,13,63,2,104,54,110,55,101,132,48],
  [29,83,81,46,73,23,77,75,130,168,68,44,79,42,71,11,115,114,10,70,167,90,52,113,40,67,27,87,21,129,60,119,61,123,24,72,19],
  [23,73,46,82,165,81,57,89,50,115,167,114,70,36,87,10,80,22,72,34,110,54,104,2,63,14,100,20,67,40,124,39,120,62,117,133,61],
  [3,69,21,113,170,77,75,32,68,44,79,42,71,11,115,167,114,70,10],
  [50,89,57,102,54,110,34,81,46,73,23,77,75,32,68,42,71,11],
  [23,73,46,82,81,34,110,54,104,20,100,14,63,2],
  [38,85,84,37,88,169,98,96,59,106,26,123,64,171,90,40,67,19,72,172,115,114,173,75,32,68,44,79,78,42,10,70,33,110,34,81,46,130,61,119,117,60,27,129,87,48,101,18,120,62,127,17],
  [50,89,30,68,42,71,11,77,23,73,46,81,43,90,40,67,29,96,59,106,172,72,19],
  [55,110,54,102,8,77,76,23,73,46,81,43,68,32,96,29],
  [175,115,114,48,101,100,176,90,40,67,20,77,75,19,72,24,64,8,102,54,110,34,83,81,46,130,9,69,18,15,127,5,79,47,106,44,68,32,97,96,49,123,61,117,62,120,45,85,84,169],
  [30,89,50,114,49,98,97,32,75,29,81,46,73,23],
  [23,73,46,81,43,90,40,67,29,98,49,116,48,100,20],
  [163,91,53,95,93,56,92,28,122,74,174,65,7,70,27,87,177,88,178,68,44,79,179,77,8,103,102,5,64,24,72,19,67,40,90,12,63,2,83,29,98,96,59,106,49,116,167,114,84,45,71,11]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof20 : verify db 161 hints20 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply20 (a : ℕ → Bool) (h : Known a db 161) : Known a db 181 :=
  extend proof20 h

def hints40 : List (List ℕ) := [
  [50,89,30,70,10,80,17,99,58,91,53,93,56,92,7,65,38,85,165,84,57,106,59,97,26],
  [15,69,9,116,115,3,64,181,95,53,91,58,100,99,55,110,54,104,17,80,10,70,33,86,14,63,2],
  [49,97,32,76,11,71,10,80,17,99,58,91,53,93,56,92,20,67,39,87,36,65,7],
  [58,100,99,48,87,39,71,31,72,17,78,12,63,11,76,35,74,47,106,57,103,2],
  [50,89,30,70,183,116,9,69,18,67,184,91,53,93,56,92,7,65,37,74,36,87,39,71,35,76,11],
  [58,99,55,110,31,72,17,80,12,63,10,70,33,84,38,65,8,103,2],
  [38,85,84,37,74,33,110,55,101,25,64,14,63,5,104,2],
  [187,65,8,103,102,5,64,25,122,2,63,12,72,34,110,33,84,45,120,24,87,51,113,52,124,62,118,134,60],
  [30,89,188,80,17,101,99,48,87,20,67,39,71,1,63,14,86,33,110,34,72,12],
  [185,115,114,49,98,97,32,76,9,186,91,53,93,56,92,59,106,189,70,10,80,17,101,99,48,87,20,67,39,71,7,65,38,85,14,63,1],
  [33,84,30,89,25,122,74,47,106,45,120,40,37,65,8,76,32,97,49,116,48,132,60,118,135,62],
  [43,68,182,88,190,95,94,56,92,53,91,58,100,99,55,110,31,72,19,67,17,80,78,12,63,2,104,103,5,64,191,70,10,116,114,184,89,48,132,87,39,120,25,122,74,60,118,62,135,40],
  [50,115,114,9,69,15,88,49,98,97,52,113,32,76,21,85,38,65,8,103,102,51,87,48,101,100,20,67,40,74,25,64,17,80,5],
  [185,115,114,49,98,97,52,113,12,72,31,91,53,93,56,92,59,106,57,103,51,87,48,101,17,80,10],
  [193,89,30,70,0,63,194,88,15,69,9,116,115,10,80,17,101,99,58,91,53,93,56,92,20,133,67,40,74,35,76,14,86,85,38,128,65,11,71,45,106,59,97,26,123,61,117,62,125,34,110,54,102,8],
  [8,103,6,69,21,86,33,110,34,72,12,63,2],
  [38,85,84,37,36,87,51,103,57,106,59,33,110,34,125,62,118,14,132,136,60],
  [101,100,58,91,53,93,44,78,17],
  [14,86,33,110,34,72,12],
  [8,65,38,84,37,74,26,98,97,52,113,25,89,197,131,21,69,11,115,9]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof40 : verify db 181 hints40 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply40 (a : ℕ → Bool) (h : Known a db 181) : Known a db 201 :=
  extend proof40 h

def hints60 : List (List ℕ) := [
  [200,76,35,74,47,106,57,89,50,115,114,49,98,52,113,21,69,9],
  [58,99,17,80,78,5,64,201,86,85,38,65,33,110,34,125,72,26,98,52,113,196,76,35,74,47,106,57,89,50,115,48,132,45,120,62,118,60,40,67,137,19],
  [199,63,2,104,103,202,91,53,93,44,78,17,99,20,67,40,74,35,76,8,65,38,85,84,36,87,39,71,33,110,34,72,22,113,21,69,11,115,9],
  [0,63,14,85,38,65,7,92,56,93,53,91,58,99,17,80,10,116,114,145,67,48,87,40,74,39,71,35,76,11],
  [195,68,198,204,70,203,88,42,71,15,69,9,115,50,89,11,76,35,74,40,67,20,99,17,78,47,106,57,103,44,93,53,126,91,145,85,173,84,72,19,137,14,6,65,36,132,87,60,119,61,123,51,113,52,98,26],
  [12,63,2,104,103,8,65,36,87,39,71,11,114,49,97,59,106,57,89,25,64,5],
  [23,73,46,82,81,192,90,205,95,94,56,92,53,91,58,99,17,80,78,44,68,31,72,19,67,40,74,35,76,206,88,15,69,9,115,11,71,39,87,36,65,6],
  [50,128,11,71,45,106,47,78,17,99,58,91,53,93,56,122,92,59,97,96,49,116,48,87,51,113,52,135,62,118,60,134,9],
  [14,85,208,115,114,49,98,97,48,87,51,113,52,135,90,32,68,43,73,16,122,13,128,62,118,60,134,9],
  [198,100,68,58,91,53,93,56,92,32,97,49,114,50,89,30,70,7],
  [209,63,2],
  [132,87,60,118,62,135,51,113,52,96,59,106,45,84,33,110,34,125,72,55,99,58,91,53,93,44,78,22],
  [50,128,89,30,68,11,71,212,48,116,49,97,59,106,45,85,84,33,110,34,72,19,67,41,93,44,78,40,135,62,118,60,39,129,22,113,21],
  [55,99,58,91,53,93,44,78,34,72,22],
  [210,211,83,82,46,73,16,122,92,7,70,199,63,213,115,114,49,98,97,59,106,48,132,87,60,118,51,113,52,135,90,62,32,68,214,110,33,84,45,120,71,1,91,58,99,17,78,44,93,41,67,18,69,6],
  [37,65,8,103,215,95,94,56,122,92,53,91,58,100,99,17,78,44,68,32,97,96,49,116,114,48,87,51,113,52,135,31,72,19,67,41,82,184,39,120,62,118,60,132,12],
  [50,89,11,131,71,42,68,32,97,30,70,204,135,90,182,82,62,118,117,46,73,16,122,92,60,129,39,67,19,72,31,130,61,123,26,86,24,132,14],
  [14,86,85,38,65,13,128,8,103,102,54,110,51,113,34,72,22,78,19,67,41,93,44,68,40,135,90,62,117,55,99,58,133,61,123,32,97,26],
  [58,99,17,80,10,70,6,65,38,84,33,110,55,90,40,67,34,72,19],
  [217,115,114,48,87,9,83,82,46,73,16,122,92,218,132,63,60,119,219,130,91,61,123,1,71,42,68,39,67,32,97,26,84,38,65,19,72,34,110,54,102,8]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof60 : verify db 201 hints60 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply60 (a : ℕ → Bool) (h : Known a db 201) : Known a db 221 :=
  extend proof60 h

def hints80 : List (List ℕ) := [
  [38,84,26,123,64,5,104,102,57,89,50,114,10,70,33,110,55,90,52,113,51,129,87,60,119,61,130,36],
  [220,198,101,100,68,58,91,53,93,56,122,92,32,97,96,17,80,78,47,106,221,65,8,103,102,54,110,55,90,52,113,51,129,87,60,119,40,67,19,72,34,81,46,130,61,123,24],
  [180,66,207,77,75,35,74,216,88,15,69,222,95,94,56,92,53,91,58,99,17,78,44,68,31,72,19,67,41,82,182,90,40],
  [59,97,96,52,113,49,116,114,50,89,57,103,51,87,48,101,100,11,71,45,85,21,69,9,83,82,29,66,17,78,47,74,35,75,23,73,36,65,20,67,41,93,44,68,30,70,7],
  [41,81,39,71,34,125,62,120,57,103,51,113,52,98,49,114,11],
  [50,89,57,103,51,113,52,98,49,116,18,69,11,131,62,125,34,83,9],
  [55,17,80,225,67,226,114,49,98,52,113,51,104,103,57,89,25,64,5],
  [132,63,60,118,0,70,33,110,27,66,227,99,20,67,225,43,68,41,82,193,89,30],
  [38,85,84,37,136,74,35,75,23,73,36,87,228,14,101,100,20,67,41,81,39,71,12,72,34,110,33,70,11,114,49,98,29,66,17,80,10],
  [51,113,52,98,49,114,50,89,18,67,39,71,11],
  [41,82,81,40,74,35,75,23,126,73,2,63,12,72,34,110,54,31,68,43,24,64,5,80,4,71,45,85,84,33,21,113,52,98,49,116,114,50,131,48,101,17,127,62,117,138,61],
  [224,92,56,93,53,229,65,8,103,102,6,69,230,87,231,67,18,89,50,115,114,49,98,48,101,100,20,75,35,74,47,79,78,17,66,29,83,5,64,24,72,12,63,2],
  [71,11,115,114,49,98,97,59,92,56,93,53,41,82,81,29,135,66,16,126,73,43,68,31,72,12,63,9,69,15,4,64,2,103,57,120,89,62,117,61,138,25,74,47,79,187,78,65,196,113,22],
  [49,116,48,101,55,110,54,33,138,26,64,5,80,79,47,74,35,75,23,73,43,68,31,72,22,113,21,129,69,17,66,28,126,61,119,60,136,59,96,29,83,9],
  [50,89,57,102,11,131,234,98,97,59,92,56,93,53,41,82,165,81,29,135,66,62,117,16,126,73,61,138,43,68,30],
  [233,45,85,84,39,87,235,115,114,49,98,97,59,92,56,93,48,101,55,110,41,81,33,70,29,66,17,80,10],
  [145,85,50,89,57,102,18,69,6,65,37,74,35,75,23,73,43,68,36,31,72,30,20,100,99,55,110,54,138,19,136,92,56,93,53,126,61,119,60,132,14],
  [16,73,43,68,32,75,31,72,20,100,99,55,110,48,17,80,78,47,136,12,132,60,118,10,70,33,84,45,30,120,62,135,27],
  [238,66,27,70,10,80,79,47,136,74,35,75,23,73,43,68,31,72,22,113,51,104,20,100,99,55,110,54,138,61,119,60,48,132,12],
  [232,90,236,67,237,115,114,49,98,97,59,92,56,93,53,121,239,87,48,101,100,20,75,35,74,47,79,78,37,65,17,66,29,83,10,70,167,86,9,69,21,113,22,72,24,64,8,102,5]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof80 : verify db 221 hints80 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply80 (a : ℕ → Bool) (h : Known a db 221) : Known a db 241 :=
  extend proof80 h

def hints100 : List (List ℕ) := [
  [40,67,20,100,99,18,89,50,115,114,49,98,97,59,52,113,48,134,32,137,68,60,118,43,21,85,45,120,62,127,17],
  [240,77,76,35,74,47,78,37,65,23,73,6,69,241,90,43,68,32,97,96,49,116,114,237,67,50,89,57,103,31,72,30,70,22,113,51,87,48,101,17,66,29,81,41,93,56,92,7],
  [224,77,76,52,113,51,87,48,100,35,74,40,67,20],
  [28,74,37,65,7,70,167,84,45,71,30,68,43,73,23,77,11],
  [47,78,37,128,65,62,118,17,101,48,7,70,30,68,43,73,23,77,75,35,122,60,132,14,85,45,71,11],
  [242,91,53,93,56,92,59,97,96,49,116,114,50,89,57,103,102,243,90,244,135,66,245,74,35,76,75,23,73,43,68,30,70,11,71,45,84,26,64,7,65,36,87,39,67,20,99,17,80,5],
  [24,64,5,102,57,89,50,115,48,101,100,20,77,17,66,29,83,9,69,21,85,38,65,8],
  [52,113,40,67,19,72,247,87,51,104,103,57,89,54,110,50,115,114,34,83,10,70,27,66,15,69,9],
  [50,89,57,102,54,110,55,101,48,116,10,70,30,68,43,73,42,71,23,77,11],
  [249,115,114,48,101,100,55,110,54,102,57,17,66,29,83,10,70,167,86,84,45,120,38,65,9,69,21,113,22,124,72,62,117,24,123,61,8,77,23,73,43,68,31,133,20],
  [50,89,57,103,102,54,110,55,99,51,113,22,124,72,34,83,165,86,85,45,71,38,128,62,117,26,123,61,11,77,23,73,43,68,31,133,20],
  [59,97,96,248,90,250,87,251,114,10,70,27,66,17,101,15,69,3,64,26,86,84,45,71,38,65,14,63,6,91,1],
  [249,90,40,67,145,85,84,26,98,97,52,113,247,125,51,21,129,69,6,65,36,73,23,77,75,32,137,60,118,62,131,11],
  [50,89,57,103,102,54,110,5,64,253,87,51,113,22,72,34,83,81,41,67,145,85,165,90,84,52,98,26],
  [167,84,55,110,54,102,38,65,8],
  [30,137,18,129,69,60,119,61,123,9,83,29,98,26,84,38,65,6],
  [48,101,100,17,66,255,77,76,23,73,43,68,32,96,250,40,67,20],
  [257,87,27,66,17,99,16,73,43,68,31,72,22,113,51,104,103,15,69,9,82,41,67,20,77,75,32,97,8,65,38,84,26,64,5],
  [101,100,20,75,17,127,66,62,27,256,120,45,85,42,68,32,96,52,113,29,83,21,69,9],
  [47,79,78,252,92,56,93,53,91,254,115,114,10,70,139,258,90,40,121,67,61,117,259,48,87,27,66,17,99,20,75,15,69,9,83,6,65,38,84,33,110,34,125,72,62,22,113,51,104,103,57,120,42,68,32,97,26,64,5]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof100 : verify db 241 hints100 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply100 (a : ℕ → Bool) (h : Known a db 241) : Known a db 261 :=
  extend proof100 h

def hints120 : List (List ℕ) := [
  [100,99,55,110,54,104,102,57,89,50,115,114,48,87,51,113,8,65,38,84,33,70,10,80,22,72,31,91,28,66,17],
  [30,89,50,115,25,64,3,69,15,66,255,101,48,87,27],
  [36,65,8,102,54,110,55,101,48,115,11,71,45,85,165,82,41,93,56,92,7],
  [104,102,57,120,89,51,113,25,123,22,72,31,133,91,61,117,62,124,53,93,56,92,59,96,52],
  [34,83,31,91,28,66,15,69,9],
  [43,68,261,20,67,262,70,263,87,39,71,11,115,114,10,80,264,54,110,265,72,22,113,51,103,57,89,25,64,8,65,38,85,21,69,3],
  [51,113,52,96,59,92,56,93,53,126,39,71,22,80,11,114,10,139,70,61,117,62,120,30],
  [89,25,123,64,5,80,22,113,17,66,28,126,61,119,117,62,120,45,85,21,129,69,60,136,59,96,29,83,9],
  [86,85,45,71,26,64,4],
  [48,101,100,36,65,20,67,8,103,102,54,110,265,125,72,267,268,30,70,7,92,56,93,53,126,41,82,81,9,69,15,66,29,98,269,21,113,22,80,10,114,50,128,62,117,61,123,26,84,45,71,11],
  [103,102,54,110,265,72,51,113,22],
  [101,99,20,67,39,120,71,62,117,61,126,14,63,1],
  [51,104,54,110,265,125,21,69,9,83,82,272,17,66,29,96,59,136,92,56,93,53,126,61,119,60,132,41,67,20,100,14],
  [271,57,89,25,123,8,65,38,85,273,113,52,96,59,92,56,93,53,91,31,72,22],
  [103,102,54,110,265,125,72,267,67,51,113,52,98,96,59,136,92,269,56,93,53,126,20,100,14,132,60,119,118,62,61,123,26,84,38,128,25],
  [270,87,274,80,275,57,89,50,114,25,123,64,10,70,8,65,38,85,84,33,110,265,125,72,5,104,267,67,51,113,52,96,59,136,92,56,93,53,126,61,119,60,132,20,100,14],
  [51,104,103,57,120,89,54,110,25,123,8,65,38,85,21,69,9,83,34,125,272,62,117,61,126,53,93,56,92,59,96,29,66,17],
  [277,113,52,98,96,59,137,92,269,56,93,22,72,4,64,26,84,38,25,128,89,57,102,54,110,34,81,41,67,24,20,100,99,17,127,62,118,60,132,14],
  [278,80,78,44,93,53,126,91,10,139,70,61,119,117,27,66,15,69,9,83,82,41,67,20,100,48,6,65,38,85,84,33,110,34,125,62,120,57,103,51,113,52,96,59,137,60,132,14],
  [97,96,29,81,41,93,44,79,26,64,5]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof120 : verify db 261 hints120 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply120 (a : ℕ → Bool) (h : Known a db 261) : Known a db 281 :=
  extend proof120 h

def hints140 : List (List ℕ) := [
  [86,280,59,92,269,98,56,93,41,81,29],
  [17,66,28,91,6,69,281,21,113,52,96,59,92,56,93,41,81,34,72,22],
  [276,68,42,71,11,114,279,87,48,101,100,36,65,20,67,8,102,54,110,282,80,78,44,93,53,126,41,81,34,125,10,139,61,117,62,128,25,64,5],
  [246,88,260,74,35,76,75,23,73,266,90,283,116,115,50,89,11,131,71,45,85,84,42,68,30,70,10,80,0,63,14,101,100,20,67,17,127,66,62,117,28,126,61,123,26,98,97,59,92,56,93,41,81,29],
  [41,82,81,29,66,17,101,48,87,39,71,9,134,69,15,88,49,114,11,77,76,35,122,74,60,119,118,40,135,90,62,120,23,126,73,61,138,43,68,30],
  [35,76,75,23,73,43,90,52,113,51,103,57,120,89,25,20,99,17,127,62,117,61,123,49,114,11],
  [49,10,139,70,61,119,60,27,66,17,101,48,134,132,14,86,33,110,34,83,9],
  [71,286,122,74,287,114,11,77,23,73,43,90,52,113,51,103,57,120,20,100,99,48,17,127,66,62,118,117,61,60,132,27,70,14,86,85,154,123,26],
  [288,45,84,42,88,26,64,5,104,102,51,113,52,90,43,73,23,77,75,35,74,37,65,8],
  [285,121,67,19,72,31,68,44,79,289,87,48,101,100,24,64,20,77,75,35,74,17,66,29,83,9,69,18,5,102,8,65,37,123,88,61,117,42,120,62,127,124,52,113,21,86,167,85,157,114,70,10],
  [42,68,39,67,31,72,19],
  [291,71,11,77,76,35,74,47,79,23,126,73,10,139,70,61,117,27,66,17,99,20,67,40,135,90,62,120,43,68,30],
  [76,75,23,73,36,65,11,71,45,85,42,68,31,72,22,113,21,69,6],
  [45,85,84,42,68,31,72,26,64,22,113,21,129,69,60,119,61,121,40,90,3],
  [290,116,115,49,88,292,87,293,35,122,74,47,79,10,139,294,71,11,77,23,126,73,61,119,117,60,129,15,66,29,81,41,67,19,72,31,68,43,127,62,120,18],
  [223,107,105,284,95,94,56,92,59,97,96,53,91,295,80,78,47,74,44,68,35,76,75,31,72,23,73,19,67,41,82,206,88,81,29,66,15,69,9,115,11,71,291,87,36,65,6],
  [54,104,102,57,89,51,113,42,68,22,72,34,83,31,91,53,95,50,115,265,114,74,10,79,47,105,173,75,32,96,52,90,55,101,14,63,2],
  [95,93,44,79,10,116,114,50,89,18,69,9],
  [23,73,46,105,43,90,52,96,59,137,60,134,48,100,20],
  [101,99,58,105,48,134,60,137,59,97,49,114,50,94,44,79,26,64,14,63,5,104,2]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof140 : verify db 281 hints140 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply140 (a : ℕ → Bool) (h : Known a db 281) : Known a db 301 :=
  extend proof140 h

def hints160 : List (List ℕ) := [
  [9,69,21,113,18,89,299,77,300,55,90,52,98,96,49,114,226,94,44,79,26,64,5,104,102,8,65,2,63,14,100,58,105,59,137,60,134,36,73,13],
  [34,83,81,298,53,121,91,61,119,117,31,301,116,115,49,98,10,79,44,94,50,89,57,103,51,113,52,90,43,73,23,77,22,124,62,131,11],
  [302,72,22,113,51,103,57,89,19,92,12,63,0,90,55,101,43,73,23,77,16,66,8,65,37,136,74,28,121,61,119,60,132,48,116,115,50,94,44,79,10],
  [100,99,55,90,14,63,0],
  [21,113,22,72,31,91,53,95,50,89,18],
  [45,85,84,39,67,33,70,297,138,88,303,68,304,20,77,75,32,97,96,49,116,114,305,69,9,83,34,72,29,66,22,113,51,103,57,89,50,95,53,121,61,119,19,17,101,48,14,132,60,136,37,65,8],
  [11,77,76,32,96,23,73,43,90,52,113,51,104,103,57,120,89,54,50,95,53,126,91,31,125,62,117,61,138,27,66,20,99,17],
  [23,73,43,20,99,17,127,66,27,70,304,86,85,10,79,44,94,93,53,126,91,38,65,162,113,51,104,103,57,120,62,117,61,138,54],
  [307,114,308,75,32,97,96,49,88,54,104,102,57,120,51,113,52,90,43,22,124,72,62,117,34,83,31,130,91,61,139,298,53],
  [52,98,269,96,92,59,105,46,81,34,72,22],
  [23,73,43,90,20,99,17,127,66,27,70,304,310,113,51,104,103,57,120,89,62,117,54,138,88,61,126,53,298,95,83,50,114,49,98,29],
  [55,101,99,48,134,43,73,13,63,2,104,103,54,88,49,98,97,52,124,62,118,117,60,137,59,105,58,130,91,61,138,53,95,93,44,79,187,65,8],
  [22,72,34,83,81,9,69,18,120,89,312,90,52,98,96,49,88,15,127,66,62,117,27,70,298,53,91,41,121,61,123,26,86,304,58,105,59,137,287,79,47,74,25],
  [309,311,77,11,115,114,313,113,51,104,103,57,120,89,54,88,49,98,97,8,65,37,74,25,64,5,79,44,94,93,53,91,38,85,84,33,138,70,304,303,58,105,59,92,41,81,29,66,16,126,73,61,117,62,135,225,43],
  [55,101,43,73,23,75,32,96,52,124,14,86,85,38,33,13,128,89,62,117,61,138,57,102,54],
  [31,133,91,1,63,315,90,52,96,40,74,32,75,28,66,23,73,310,17,101,14],
  [55,101,43,73,23,77,11,114,10,70,33,86,84,38,65,14,63,8,103,2],
  [137,92,4,64,26,84,38,25,128,89,57,103,102,54,88,49,116,24,9,134,60,118,62,127,17,101,14,63,2],
  [115,114,49,88,10,70,27,66,15,69,9],
  [22,72,34,83,81,41,95,93,44,79,316,317,90,52,98,96,40,74,319,11,77,23,73,310,318,59,105,46]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof160 : verify db 301 hints160 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply160 (a : ℕ → Bool) (h : Known a db 301) : Known a db 321 :=
  extend proof160 h

def hints180 : List (List ℕ) := [
  [55,99,43,73,23,77,11,114,49,98,97,8,65,37,74,25,64,5,79,44,93,53,91,58,105,59,92,41,81,29,66,16],
  [314,67,320,113,51,104,103,57,120,89,54,88,321,90,40,74,25,64,5,79,44,94,93,53,91,50,115,114,49,98,97,41,81,34,125,62,118,117,29,66,17,101,99,58,105,59,136,92,60,48,132,199,138,61,126,16],
  [34,83,81,31,91,53,95,1,63,14,86,85,38,65,33,70,7,92,269,97,32,76,75,23,73,46,105,20,133,11,115,114,48,10,79,47,136,74,265,138,61,119,60,134,9],
  [59,32,76,75,23,126,20,67,11,115,48,132,8,65,37,136,60,119,61,138,33,86,84,38,95,41,82,21,69,9],
  [101,99,323,72,22,113,51,104,103,57,120,89,54,88,12,63,1,91,58,105,324,97,96,49,116,114,50,95,11,77,23,126,20,67,41,82,81,29,9,69,21,86,33,138,70,61,117,62,135,0],
  [97,96,52,113,51,104,103,57,89,54,88,50,114,49],
  [54,104,51,113,310,22,72,265,74,47,105,173,67,40],
  [76,75,23,73,11,115,114,10,79,327,138,88,49,98,52,113,51,103,57,120,62,117,61,126,29,81,46,105,47,74,28],
  [306,71,322,68,325,55,90,17,127,66,27,70,328,32,326,96,95,53,52,113,51,104,103,57,120,62,117,54,138,61,121,41,81,29],
  [101,99,58,91,53,95,38,85,14],
  [54,104,102,51,113,22,72,34,83,81,46,73,23,77,75,8,65,2,63,330,55,90,52,98,96,32,68,42,71,11,319,115,114,313,79,67,44,93,41],
  [22,72,34,81,46,73,31,130,91,53,95,23,77,75,32,97,96,52,124,49,114,50,89,30,138,61,117,62,131,11],
  [50,89,30,70,0,63,12,72,34,83,81,46,73,23,77,75,32,97,49,116,11,71,39,67,18,69,9],
  [333,115,114,49,98,97,59,32,75,23,73,46,82,81,34,72,29,66,193,89,30,138,17,101,99,58,48,20,133,67,61,119,40,136,60,132,12],
  [334,95,53,91,58,99,31,72,17,66,27,70,12,63,0],
  [23,73,46,82,81,20,133,67,61,117,39,71,11,76,32,97,96,49,116,29,135,62,128,38,85,21,69,9],
  [50,89,30,138,336,77,75,32,97,96,49,116,11,131,71,39,67,18,69,9,83,82,46,130,61,117,62,135,29],
  [332,113,335,90,55,101,99,58,91,53,95,337,115,114,49,97,59,48,32,75,23,73,46,82,81,34,72,20,133,12,132,9,69,21,86,33,138,70,61,119,60,136,47,79,10],
  [23,73,46,81,34,72,12,63,0,70,27,66,17,99,58,91,20,67,39,71,1],
  [46,82,81,34,72,22,113,51,103,12,8,65,38,85,84,37,74,36,132,33,138,70,304,58,91,53,298,133,93,67,61,119,60,137,206,79,44]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof180 : verify db 321 hints180 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply180 (a : ℕ → Bool) (h : Known a db 321) : Known a db 341 :=
  extend proof180 h

def hints200 : List (List ℕ) := [
  [22,113,51,103,8,65,38,85,84,37,74,33,70,304,58,91,28,66,16,92,59,97,49,114,19,67,39,71,11],
  [33,86,27,66,16,92,59,97,96,52,113,49,116,21,69,9],
  [53,91,58,304,99,85,55,127,41,121,61,117,62,128,38],
  [298,93,67,44,79,39,71,11,114,10],
  [340,73,341,72,34,83,81,342,138,70,0,63,13,344,343,53,91,58,99,17],
  [339,77,345,95,94,53,91,58,99,55,44,79,17,127,66,27,138,70,10,114,11,71,39,121,61,117,62,131,0,63,13,73,46,81,34,72,12],
  [329,107,106,331,88,338,68,346,90,55,99,58,91,53,95,93,44,79,43,73,23,77,341,72,34,83,344,317,71,70,39,67,27,66,16,92,59,97,319,50,89,49,116,18,69,9],
  [100,99,55,48,116,115,50,128,89,49,98,97,52,113,30,21,129,17,127,66,62,118,60,137,59,106,45,71,29,81,46,73,23,77,11],
  [178,66,30,89,50,114,49,97,32,75,193,82,46,73,23],
  [98,97,59,92,29,66,16],
  [23,77,8,103,102,5,64,24,72,22,113,21,129,12,63,2,83,1,71,45,106,350,49,116,114,50,131,48,198,101,66,55,127,62,118,60,137,59,96,29],
  [33,86,84,38,65,348,58,91,53,93,349,68,44,79,351,73,46,82,81,43,34,125,72,22,113,21,129,69,12,63,9,116,115,50,128,89,62,118,60,137,49,97,59,106,57,103,2],
  [48,101,100,58,91,17,66,28,74,40,67,18,69,9],
  [352,70,0,63,12,72,34,83,81,46,73,23,75,13,89,353,116,115,49,97,32,68,10,79,44,93,53,91,58,304,85,145,67,41],
  [23,75,32,68,44,79,10,70,33,86,84,351,65,38],
  [354,90,55,101,99,58,91,53,93,48,116,115,50,89,49,98,97,355,73,46,81,43,68,36,128,32,75,30,70,29,135,66,62,118,117,20,133,61,138,54,102,57,106,59,15,129,60,136,47,79,10],
  [97,96,49,116,114,48,101,55,90,52,113,17,66,29,83,11,71,45,85,21,69,9],
  [50,89,57,102,54,11,71,45,85,84,33,138,70,21,129,60,119,61,10,79,44,93,53,121,41],
  [358,115,48,101,55,127,9,69,21,86,85,45,38,65,33,70,10,79,44,93,53,41,121,67,18,120,62,117,61,138,54,102,8],
  [49,350,98,83,81,359,113,52,90,55,101,48,115,50,89,22,124,11,131,71,62,118,60,129,45,84,33,70,18,67,41,93,44,79,10]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof200 : verify db 341 hints200 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply200 (a : ℕ → Bool) (h : Known a db 341) : Known a db 361 :=
  extend proof200 h

def hints220 : List (List ℕ) := [
  [23,77,75,357,59,92,32,137,68,16,360,116,114,50,89,57,102,48,101,55,127,90,11,131,71,62,118,60,129,45,85,84,21,113,52,98,26,64,22,72,34,81,18,67,41,93,44,79,5],
  [33,86,30,137,68,43,21,129,60,118,62,127,125,34,81,358,77,24,64,17,99,20,67,41,93,44,79,5],
  [52,113,362,138,70,10,79,47,136,0,63,12,72,24,64,4,71,45,85,304,21,129,60,119,61,126,53,93,44,68,32,75,31,133,20],
  [50,128,89,57,103,102,54,363,90,55,101,43,68,32,76,30,70,11,71,45,85,14,63,10,79,47,136,2,83,34,72,29,135,62,118,60,129,22,113,21],
  [49,98,97,59,92,364,115,48,101,55,90,52,113,17,127,66,29,83,9,69,21,86,85,45,71,33,70,10,79,47,74,28,126,4,64,25,128,89,62,117,61,138,57,102,54],
  [33,86,84,45,71,30,11,77,20,67,40,74,28,91,6,69,21,113,52,98,96,59,22,72,318,83,34],
  [356,107,105,361,73,36,65,365,116,114,50,128,89,57,102,54,48,101,100,55,90,17,127,66,62,118,117,366,138,70,61,126,53,28,74,40,67,20,77,357,75,59,92,32,137,68,298,83,60,129,34,72,29,98,269,22,113,21],
  [33,86,84,38,128,30,68,42,71,11,77,23,73,46,81,43,34,125,72,62,118,117,22,113,21,129,60,137,59,96,29,66,19,17,99,58,133,91,61,139,53,93,44,79,10],
  [304,58,91,28,66,17,101,15,69,14,63,2,83,82,46,130,73,350,34,23,77,11,131,8,65,38,84,26,123,64,61,117,62,125,3],
  [66,29,98,96,32,68,44,93,53,126,91,58,99,176,127,62,117,61,123,26],
  [368,70,10,79,47,74,369,86,85,38,128,65,8,77,76,23,73,46,81,7,136,370,17,99,58,91,53,93,44,68,32,97,26,123,20,133,61,119,60,129,15],
  [50,89,57,107,106,371,116,48,101,100,58,91,55,90,353,83,82,46,130,73,350,34,125,23,75,17,66,29,96,59,32,137,28,74,40,67,18,129,60,119,118,62,128,61,123,38,84,26],
  [77,75,32,68,42,8,65,38,85,84,33,70,21,129,10,79,44,93,53,91,58,107,105,59,137,60,118,62,120,57],
  [34,72,29,98,96,22,113,373,23,20,67,40,74,28,126,91,58,107,105,59,136,92,269,57,89,25,123,61,119,60,129,21],
  [20,77,18,89,13,73,36,65,8],
  [367,88,54,104,102,372,115,114,48,101,100,55,90,17,127,66,374,83,9,69,2,63,375,67,40,74,28,91,58,107,57,89,25,123,13,126,73,61,117,62,120,45,85,84,42,68,36,65,162,113,21],
  [18,67,41,81,34,72,22,113,21,86,33,70,10,79,44,68,32,97,96,49,88,54,102,57,107,58,99,29,66,17],
  [98,97,32,68,44,79,10,70,33,86,84,21,113,52,90,55,101,99,58,107,48,115,45,71,11],
  [377,89,13,63,378,49,88,54,104,15,66,2,83,82,41,121,34,72,29,96,32,68,42,120,22,113,21,86,26,123,61,117,62,127,55,99,58,107,269,105,92,59],
  [23,77,75,379,116,114,48,101,100,58,107,55,90,17,127,11,71,45,85,84,33,21,113,52,98,96,32,68,44,79,42,138,26,64,22,72,34,83,81,41,121,61,117,62,131,13,63,5,104,2]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof220 : verify db 361 hints220 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply220 (a : ℕ → Bool) (h : Known a db 361) : Known a db 381 :=
  extend proof220 h

def hints240 : List (List ℕ) := [
  [22,72,31,68,43,90,52,98,49,88,54,102,57,42,120,24,123,61,117,62,127,15],
  [58,107,381,113,21,86,85,45,71,33,70,10,79,44,68,7,92,269,98,97,32,76,75,20,67,41,81,29,66,17,101,48,115,11],
  [31,72,22,113,21,86,33,70,7,92,0,63,12,88,54,102,8,76,32,97,269,107,96,46,81,29],
  [382,99,55,90,17,66,383,68,44,79,10,70,33,86,21,113,381,107,46,81,34,72,22],
  [34,81,41,67,24,64,20,77,8,102,5],
  [380,126,73,36,65,384,116,114,48,101,100,58,107,105,55,90,17,66,383,68,44,79,385,72,22,113,21,85,45,71,11,77,20,67,41,81,29,98,269,96,92,59],
  [97,96,49,88,54,104,102,29,66,17,99,58,107,57,89,16,92,19,67,41,82,13,63,2],
  [107,105,350,59,137,60,118,49,88,54,102,57,45,120,71,62,125,55,101,48,115,11],
  [387,32,68,44,79,10,70,33,84,388,58,100,99,48,115,17,66,29,98,49,88,42,71,11],
  [34,72,389,116,114,48,101,100,58,107,105,17,66,29,96,59,32,137,68,60,119,11,71,45,84,42,33,138,61,121,41,82,9],
  [49,88,54,104,2,63,14,86,26,123,61,117,62,131,13],
  [100,99,55,17,127,391,97,32,68,44,79,42,88,37,74,10,70,33,86,84,45,106,59,137,60,118,62,131,25,64,14,63,5,104,2],
  [347,87,376,95,94,53,91,386,129,69,6,65,36,73,23,77,75,390,83,81,41,121,67,9,116,115,11,71,392,58,107,105,45,84,33,70,10,79,47,44,68,32,357,97,31,72,26,123,61,119,60,136,19],
  [139,88,54,102,8,65,38,95,53,126,91,61,119,117,58,107,105,59,47,136,60,45,120,62,125,55,101,36,132,14],
  [120,71,1,91,58,105,59,47,136,74,25,64,5,104,102,8,65,36,132,87,60,118,62,135,52,113,51],
  [32,76,75,23,73,20,67,394,49,98,29,12,63,395,45,107,58,91,53,95,349,90,55,101,50,115,48,87,39],
  [58,91,53,95,50,115,38,65,9,82,46,73,23,77,8],
  [34,72,396,97,96,49,139,88,54,102,29,66,15,69,397,107,105,47,74,45,120,71,25,64,4,92,19,67,3,125,62,117,61,133,6,65,38,95,53,126,41,82,23,77,11,115,9],
  [58,91,53,95,50,115,46,73,23,75,32,97,319,96,87,49,88,54,102,397,69,48,101,55,90,52,113,21],
  [398,83,81,399,107,105,47,74,45,120,71,25,64,5,104,4,92,59,97,96,49,139,2,63,14,101,55,90,52,113,51,87,21,69,13,73,36,65,9,115,50,95,385,125,62,117,61,126,53]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof240 : verify db 381 hints240 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply240 (a : ℕ → Bool) (h : Known a db 381) : Known a db 401 :=
  extend proof240 h

def hints260 : List (List ℕ) := [
  [76,75,23,73,46,82,81,2,104,54,88,349,95,53,91,49,98,52,113,196,65,37,74,25,64,5],
  [97,96,52,113,49,139,88,54,104,51,87,48,115,50,95,53,91,31,72,21,129,69,6,65,36,73,23,77,11,71,45,106,47,2,82,41,121,67,61,119,60,136,19],
  [30,89,400,100,99,55,90,14,63,402,32,401,107,105,76,75,59,47,136,45,120,71,11,115,48,132,60,118,62,127,125,34,83,193,95,53,91,31],
  [100,99,55,90,52,98,49,139,88,42,71,15,127,66,27,87,48,115,50,128,62,117,61,126,23,77,11],
  [23,77,8,102,54,88,49,350,98,83,317,90,52],
  [10,70,33,86,84,403,68,44,94,93,53,91,38,65,6,69,21,113,404,58,107,105,45,71,405,126,73,43,90,52,98,96,59,137,49,139,88,61,119,117,60,134,385,125,62,120,57,102,54],
  [90,52,113,0,63,12,72,34,83,81,46,130,9,69,21,85,45,106,47,74,265,138,61,117,62,127,38,65,16,92,7],
  [58,91,53,95,93,50,131,89,44,68,32,96,30,70,407,55,101,48,87,39,67,18,69,9,83,34,72,29,66,19,92,16],
  [45,84,26,64,5,104,102,57,89,50,95,94,53,91,44,68,32,96,31,72,13,63,2,83,82,41,67,29,66,19,92,16],
  [409,107,408,106,88,58,91,54,102,53,95,93,50,131,47,74,44,68,265,72,28,66,16,92,19,133,67,39,87,48,101,55,125,62,117,61,123,26,84,38,65,8],
  [410,98,97,32,68,44,94,93,53,91,58,107,105,350,83,81,59,137,50,89,57,102,54,88,45,85,84,41,121,67,33,138,61,119,117,301,87,60,129,48,101,55,90,52,113,21],
  [32,97,409,107,106,96,52,113,51,104,54,88,333,95,53,121,47,31,125,72,19,136,92,16,66,29,83,342,138,61,119,117,62,131,60,132,13],
  [85,304,84,70,33],
  [412,145,94,68,44],
  [23,77,75,11,71,411,100,99,55,90,48,87,39,67,413,45,107,414,91,53,95,93,44,68,333,88,54,104,51,113,52,96,32],
  [63,0,90,55,101,99,58,107,105,57,102,54,138,48,132,87,47,74,39,67,20,77,19,136,60,119,118,61,126,28,135,62,131,11],
  [416,12,88,54,102,57,107,58,413,145,100,67,48,87,39],
  [58,100,99,55,90,52,113,48,87,333,88,54,104,51],
  [50,89,30,70,417,71,11,76,32,97,96,418,107,105,57,102,54,138,47,74,5,64,26,86,84,38,128,65,7,136,6,69,21,113,52,90,55,101,48,134,60,119,118,62,135,61,126,28],
  [45,106,47,74,39,67,19,136,60,119,61,18,89,25,123,64,12,63,5,104,2]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof260 : verify db 401 hints260 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply260 (a : ℕ → Bool) (h : Known a db 401) : Known a db 421 :=
  extend proof260 h

def hints280 : List (List ℕ) := [
  [58,413,100,99,55,90,48,87,46,82,9,134,69,420,71,11,76,32,97,96,52,113,51,104,21,86,26,64,5],
  [48,101,55,90,36,65,6,69,21,113,52,98,96,32,76,26,64,8,102,5],
  [45,413,85,84,33,422,87,39,67,20,75,32,97,96,26,64,19,136,5,104,51,113,52,90,55,101,14,132,63,60,119,61,138,3,69,15,66,29,83,2],
  [48,101,100,55,90,52,113,36,65,20,67,41,82,9,69,21,269,92,86,33,70,7],
  [104,103,57,89,25,64,5],
  [31,72,419,95,53,126,421,107,105,47,74,423,71,11,77,76,32,97,96,424,87,425,51,113,52,90,55,99,20,67,41,82,81,29,66,9,69,15,88,12,63,2],
  [48,100,58,107,57,103,102,54,88,36,128,65,385,125,72,62,117,61,138,33,84,145,67,41,82,12,63,2],
  [103,102,54,88,51,113,52,98,5,64,26,84,145,67,41,82,81,34,72,12,63,2],
  [426,68,44,94,93,53,126,50,89,43,90,427,87,428,57,107,106,58,413,46,82,81,38,128,34,125,62,118,117,61,9,134,69,60,137,59,96,52,113,51,104,54,138,33,86,21],
  [48,101,100,55,90,36,128,24,125,72,62,118,117,61,133,20,77,75,32,97,96,52,113,26,86,84,21,19,11,71,45,107,333,129,106,60,136,47],
  [333,326,105,59,92,52,98,269,47,136,32,75,20,133,61,119,60,132,14],
  [82,81,34,72,29,135,12,132,9,69,18,133,67,61,119,117,62,128,60,38,84,37,136,74,206,76,32,97,26],
  [45,71,323,72,38,128,62,118,117,61,133,20,75,32,97,26,86,19,136,60,132,14],
  [47,74,28,135,433,85,84,26,97,59,136,32,75,20,133,61,119,60,132,14],
  [57,103,51,113,431,434,105,46,432,98,96,32,76,26,84,45,71,11],
  [101,99,435,107,333,106,47,74,46,432,98,96,32,75,28,135,26,84,38,128,62,117,61,133,20],
  [54,138,88,5,64,430,87,436,55,90,333,107,326,57,103,51,113,52,98,32,76,26,84,45,71,11],
  [296,109,108,393,80,78,406,116,114,415,73,429,91,53,95,93,50,89,44,68,30,437,104,102,57,107,106,47,74,46,82,81,34,72,28,66,9,69,15,88,12,63,2],
  [45,71,38,65,11,115,114,49,88,54,104,102,57,120,51,48,101,162,100,86,58,105,59,55,125,62,118,47,136,60,129,21],
  [98,96,32,76,439,413,85,84,58,105,59,47,136,74,425,51,33,70,21,129,60,118,10,116,114,50,48,101,55,125,62,131,11]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof280 : verify db 421 hints280 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply280 (a : ℕ → Bool) (h : Known a db 421) : Known a db 441 :=
  extend proof280 h

def hints300 : List (List ℕ) := [
  [116,115,50,89,30,70,10],
  [31,72,22,80,78,441,48,101,100,58,107,440,55,90,52],
  [48,101,100,58,105,55,90,52,98,96,59,137,92,269,21,69,9,83,82,34,72,22,80,78,47,74,425,51,129,60,119,44,93,41,6,65,38,84,36,73,33,26,16,66,28,121,61,138,123,54,102,57,89,50,114,49],
  [443,116,115,50,89,57,103,102,54,88,49,98,52,90,55,101,99,58,105,43,73,350,83,81,2,63,14,86,85,145,67,41,93,44,79,33,70,10],
  [442,68,444,107,58,413,100,48,116,115,145,67,38,65,6,69,21,86,33,70,10,80,79,44,93,41,81,34,72,22],
  [425,74,57,89,50,114,49,98,52,90,55,99,58,105,47],
  [72,22,80,78,12,132,446,107,106,58,413,99,55,125,90,52,98,96,59,49,114,50,47,136,60,118,62,128,38],
  [50,114,49,98,97,52,90,55,99,58,105,59,137,92,43,73,16,66,27,138,70,13,132,60,119,61,10,79,47,74,44,93,41,121,28],
  [445,87,51,104,103,54,88,447,34,83,81,31,68,448,89,57,107,106,58,413,99,55,90,52,98,96,59,137,49,116,114,145,67,41,93,44,78,38,128,17,127,62,118,60,134,9],
  [55,101,48,116,10,70,33,86,21,69,3],
  [5,102,57,450,125,90,52,98,96,59,136,92,269,32,75,21,129,69,60,118,62,120,45,84,33,70,20,67,41,82,10,116,9],
  [58,105,47,74,425,51,451,64,25,89,30,70,10,116,48,101,55,90,52,98,96,32,76,26,84,45,71,11],
  [44,68,31,72,22,80,452,413,99,55,90,52,96,45,71,32,76,11],
  [79,78,22,72,34,83,81,31,24,64,450,90,52,96,5,104,102,57,89,51,2,63,13,73,310,46,105,59,137,36,65,385,413,99,45,120,21,129,60,118,62,127,17],
  [454,453,115,114,48,101,100,58,105,55,90,52,98,49,88,54,104,102,57,89,51,47,74,44,68,265,72,25,64,451,80,22],
  [139,70,33,86,21,129,69,14,63,6,65,36,73,16,66,2,83,82,41,34,72,22,78,47,136,74,60,119,61,121,28],
  [80,79,44,68,31,72,22],
  [455,107,106,58,100,99,55,90,52,98,96,59,92,48,116,49,88,54,104,51,456,10],
  [425,74,57,47,105,58,413,99,55,125,90,52,98,96,45,120,62,118,60,122,269,304,70,37,65,32,76,27,66,16,73,46,82,81,196],
  [44,68,31,72,12,132,459,107,106,58,99,55,90,52,98,47,74,26,86,304,70,30,89,25]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof300 : verify db 441 hints300 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply300 (a : ℕ → Bool) (h : Known a db 441) : Known a db 461 :=
  extend proof300 h

def hints320 : List (List ℕ) := [
  [99,55,90,52,98,26,86,304,70,27,66,17],
  [449,95,94,457,458,87,51,104,103,54,88,5,64,460,78,22,72,34,81,41,67,461,58,107,425,74,37,65,20,77,8],
  [55,101,48,115,11,71,45,85,84,21,69,6,65,36,73,3,64,26,350,97,81,59,92,56,93,41],
  [74,425,51,35,76,75,20,67,463,90,52,98,96,59,136,92,269,56,94,93,41,82,81,34,125,21,129,69,60,118,62,9,115,50,131,11],
  [464,47,78,22,72,34,83,31,68,24,64,5,104,102,57,89,2,63,13,73,43,90,52,96,59,92,56,93,385,65,36],
  [319,50,94,56,122,60,118,62,120,45,84,26],
  [466,97,59,137,92,60,118,62,120,56,94,42,88,448],
  [98,319,96,59,92,56,94,50],
  [465,87,51,425,104,103,74,57,89,47,78,22,72,34,83,81,31,68,5,64,468,52,124,467,132,90,43,73,13],
  [58,107,105,469,457,93,80,79,47,74,35,75,22,72,34,81,41,67,20],
  [269,56,94,21,69,6,65,38,84,26,64,5,104,102,57,89,51,87,50,115,48],
  [51,425,103,74,57,89,50,94,40,67,27,66,19,72,31,68,44,78,17],
  [32,76,31,72,19,67,41,82,40,74,425,11,71,45,85,14,63,2],
  [50,95,473,68,44,78,22,72,34,83,81,46,73,24,64,13,63,5,104,2],
  [474,89,57,102,30,68,44,78,22,72,24,64,5],
  [48,116,115,49,88,10,70,475,94,441,68,50,89,57,102,42,71,11,76,35,74,40,67,145,84,26,64,5],
  [471,92,59,105,476,87,51,425,122,103,74,57,89,40,67,19,72,34,83,319,472,81,70,304,85,154,145,95,473,94,88,291,120,68,46,73,44,78,17,127,62,118,60,132,13],
  [441,116,115,68,49,88,42,71,11,76,35,74,40,67,145,84,26,64,4],
  [477,107,106,59,92,56,94,478,48,87,51,104,5,64,461,78,47,136,74,26,86,304,84,70,38,27,66,25,128,16,73,46,81,34,125,62,118,60,132,14],
  [145,85,50,89,57,103,14,63,2]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof320 : verify db 461 hints320 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply320 (a : ℕ → Bool) (h : Known a db 461) : Known a db 481 :=
  extend proof320 h

def hints340 : List (List ℕ) := [
  [480,115,114,49,88,48,87,461,123,51,103,57,89,42,120,62,118,117,61,121,28,74,47,105,46,73,27,70,304,269,122,60,132,13],
  [50,115,114,49,48,87,461,123,61,119,60,132,13],
  [462,109,470,100,99,55,90,52,98,96,479,457,94,93,80,79,22,72,34,83,81,41,67,31,68,17,127,66,481,107,106,59,137,47,74,46,73,28,121,482,89,18,69,9,116,115,145,85,304,70,49,139,61,119,60,129,27],
  [425,104,74,40,67,5,64,24,72,22,78,44,68,32,75,20,100,48,116,49,88,54,109,56,92,19],
  [76,75,20,11,71,45,413,109,85,56,92,19,72,34,83,14,63,2],
  [485,32,68,44,78,42,71,22,72,34,81,24,64,11,77,20,99,55,17,127,5,102,57,120,62,118,117,61,130,310,46,105,59,137,60,129,21],
  [48,116,49,88,10,139,486,67,41,82,81,34,72,22,78,44,68,32,76,11,71,45,85,14,63,2],
  [385,65,36,130,34,81,41,67,24,20,75,32,68,44,78,17,127,66,28,74,37,123,88,61,119,117,62,42,120,57,102,54,109,56,122,60,129,18],
  [52,96,484,51,487,101,100,55,488,72,22,78,44,68,32,76,75,20,67,41,82,40,74,25,64,5,102,8,65,36,73,13,63,2],
  [385,65,36,130,61,119,34,81,41,67,24,64,450,109,56,20,77,75,35,122,60,11,71,45,85,21,129,51,104,5],
  [51,104,54,109,56,92,27,135,19,133,67,61,117,62,120,39],
  [20,77,19,92,56,109,33,84,45,71,11],
  [120,71,62,135,29,96,32,76,11],
  [489,90,55,101,99,48,116,49,10,139,70,490,72,22,78,44,68,30,492,133,67,61,117,41,81,493,45,85,84,26,64,21,69,3],
  [492,72,490,385,139,65,37,74,425,485,35,109,450,64,25],
  [494,98,97,52,90,55,101,99,48,116,10,70,495,133,67,41,82,81,34,72,22,78,44,68,32,76,11,71,45,85,84,39,33,109,56,21,129,69,14,63,3,64,25,122,74,60,119,61,139,37,65,8,103,2],
  [77,75,11,71,45,84,26,97,32,68,42,88,37,65,8],
  [461,99,78,55,90,52,98,96,44,68,32,76,26,84,45,71,11],
  [50,95,94,496,87,51,425,104,103,74,57,5,64,497,498,20,67,41,82,81,40,90,55,101,39,71,34,72,22,78,44,68,11,76,32,97,96,29,135,26,86,21,69,14,132,466,109,54,88,49,116,9],
  [97,96,52,90,55,101,49,139,88,48,87,491,319,83,72,34]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof340 : verify db 481 hints340 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply340 (a : ℕ → Bool) (h : Known a db 481) : Known a db 501 :=
  extend proof340 h

def hints360 : List (List ℕ) := [
  [30,500,32,76,75,20,133,67,40,90,55,101,48,87,51,103,39,120,27,135,62,117,61,139,37,65,8],
  [25,74,501,68,44,78,22,72,34,83,24,87,319,98,52,124,90,51,103,57,43,73,27,66,16,122,13,132,60,118,62,120,45,85,21,69,9],
  [501,74,265,125,72,32,75,22,78,44,20,133,61,119,117,62,120,45,85,84,33,109,56,21,129,140,60],
  [502,64,5,104,102,57,500,51,87,48,101,55,90,52,98,49,139,88,503,68,44,78,42,120,22,72,34,81,17,127,62,118,117,61,130,310,46,105,59,137,60,129,21],
  [504,100,99,55,90,52,98,49,88,48,87,319,83,51,425,104,74,54,109,56,92,40,67,34,72,19],
  [83,82,41,67,34,72,22,78,47,105,46,73,19,92,16],
  [51,425,103,74,57,27,66,506,319,98,97,52,135,90,55,101,48,9,134,69,21,85,45,120,62,118,117,60,122,16,73,43,68,32,76,75,20,133,67,61,139,41,81,199,63,395,78,34,72,22],
  [385,65,38,85,34,83,21,69,9],
  [20,75,32,68,42,19,137,92,269,21,129,69,60,119,118,62,120,61,130,57,102,54,109,35,74,47,105,46,82,9],
  [507,87,48,101,55,90,52,98,96,49,139,88,508,125,72,22,78,509,67,41,82,40,74,28,66,15,69,9],
  [499,115,114,10,70,505,94,93,510,100,99,55,90,52,98,48,87,319,51,425,74,506,66,27],
  [48,101,55,90,52,98,96,26,86,84,45,71,21,69,11,77,76,32,68,44,93,20,67,41,82,9],
  [52,98,49,88,54,109,42,71,11,77,76,35,74,40,67,20],
  [49,139,88,61,119,26,86,165,82,41,67,21,129,60,137,19],
  [19,137,92,18,129,60,119,61,139,16,66,29,83,12,63,2],
  [512,116,10,70,30,68,44,94,93,513,90,55,101,43,130,73,514,98,515,67,41,82,81,29,135,2,63,199,139,88,165,85,61,117,62,128,38],
  [516,115,114,48,101,55,125,90,52,98,96,49,88,54,109,26,86,84,21,129,10,139,509,133,61,119,117,62,128,60,38,94,56,140,44],
  [511,89,57,103,102,51,87,5,64,24,72,22,78,517,100,99,55,125,90,52,98,48,116,49,26,86,304,139,84,70,30,68,44,94,38,128,62,118,117,61,133,21,129,60,137,19],
  [50,94,44,68,32,96,52,90,11,71,45,85,84,26,64,21,69,3],
  [519,115,114,49,88,54,109,35,9,69,21,269,122,85,45,120,38,94,44,68,32,96,52,124,90,62,118,60,134,55,101,48]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof360 : verify db 501 hints360 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply360 (a : ℕ → Bool) (h : Known a db 501) : Known a db 521 :=
  extend proof360 h

def hints380 : List (List ℕ) := [
  [104,103,57,89,8,65,520,97,32,68,44,94,50,115,38,85,21,69,9],
  [519,89,57,102,18,129,11,131,71,45,85,14,101,55,90,52,96,32,68,513,116,353,105,59,137,60,118,62,127,17],
  [522,115,114,49,123,88,48,101,55,90,52,96,32,68,42,17,127,66,28,74,47,105,353,120,62,117,61,130,46],
  [20,77,75,521,51,87,24,2,63,523,98,52,90,55,101,48,115,14,85,45,71,11],
  [17,101,48,116,49,123,88,61,119,54,109,56,140,60,129,15],
  [89,57,103,102,51,87,24,525,66,28,74,40,124,90,55,101,48,116,49,123,88,165,85,61,117,62,128,38],
  [526,50,115,114,49,88,265,74,40,124,90,55,101,48,87,51,104,103,57,54,109,56,140,39,120,62,118,117,61,123,60,132,26,86,14],
  [48,87,51,104,103,57,39,120,62,118,117,61,9,134,69,60,140,56,109,54,138,33,86,21],
  [133,67,41,95,93,44,68,527,98,97,52,124,90,55,101,32,76,528,115,50,89,57,30,11,131,71,62,117,61,138,165,85,45],
  [87,51,103,57,89,27,70,304,269,122,85,45,120,62,118,60,132,13],
  [51,103,57,120,45,85,304,70,27],
  [4,391,131,109,56,94,50],
  [518,80,79,22,72,34,83,81,529,524,100,99,55,90,52,98,17,127,66,28,74,47,105,46,130,73,530,48,116,115,49,24,123,64,61,119,117,62,531,532,122,60,129,21,85,45,120,18],
  [83,82,46,73,34,72,22,78,47,74,28,66,19,92,16],
  [304,20,75,35,74,47,79,10],
  [63,1,71,39,67,534,9,116,115,49,88,54,109,42,68,535,139,70,30,89,50,94,56,140,92,59,96,52,491,90,72,55,99,34,81,46,130,61,119,60,132,24,64,20,75,35,74,47,79,5],
  [116,115,513,68,49,88,54,109,56,94,441,93,80,50,89,30,70,535,67,41,81,34,72,22],
  [21,69,536,14,101,100,55,90,52,96,59,92,537,9,534,82,67,46,73,40,74,28,66,16],
  [119,117,62,60,140,44,94,50,128,38],
  [51,104,538,86,85,26,64,5,80,79,47,74,28,66,22,72,34,81,46,130,73,17,101,99,16,92,59,96,52,135,90,3,69,15,88,49,116,114,48,134,539,61,138,33,109,35,75,20,67,41,95,93,50,44,140,60,118,62,128,38]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof380 : verify db 521 hints380 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply380 (a : ℕ → Bool) (h : Known a db 521) : Known a db 541 :=
  extend proof380 h

def hints400 : List (List ℕ) := [
  [48,101,55,90,52,96,59,92,9,534,82,67,46,73,40,74,28,66,16],
  [77,75,32,68,42,71,11],
  [59,542,20,304,139,100,99,70,55,14,63,2,104,54,109,56,94,50,89,30,137,60,119,118,61,130,46,81,36,128,62,125,34],
  [543,96,52,90,165,55,101,99,20,77,11,71,42,68,8,65,36,130,73,16,66,28,74,47,79,441,94,78,56,109,391,124,22],
  [534,544,92,59,96,52,90,55,99,20,77,19,72,34,81,46,130,24,123,61,119,60,140,42,71,11],
  [3,64,24,72,22,80,78,47,74,28,66,25,89,16,73,43,68,30,70,10],
  [546,90,52,96,59,40,136,74,60,119,118,61,123,28,66,25,24,125,62,128,36,73,16],
  [21,129,69,541,116,115,49,88,545,133,67,547,92,59,96,52,90,3,64,26,84,24,72,22,80,78,47,74,28,135,539,61,139,10],
  [55,101,48,116,546,69,49,88,42,68,15,66,28,74,47,79,450,441,109,94,56],
  [441,94,56,109,33,70,10],
  [80,79,47,74,28,66,22,72,34,81,46,73,16],
  [28,66,17,78,16,73,46,81,36,65,34,125,15,88,49,114,8,77,76,35,109,33,138,32,68,44,94,50,131,62,117,61,133,20],
  [541,69,48,101,100,552,74,47,78,40,67,534,353,89,22,72,20,75,32,68,42,88,49,114,50,95,385,65,37],
  [4,71,549,90,52,96,551,5,102,553,116,550,68,49,88,42],
  [540,87,548,86,85,26,64,554,92,59,96,52,90,55,101,99,48,116,115,49,123,88,3,69,15,66,29,83,81,46,130,61,117,28,74,47,79,78,22,124,62,5,104,102,2,63,375,67,41,95,50,128,38],
  [48,116,546,69,21,86,550,85,68,43,73,16,66,28,74,47,78,22,72,24,64,450,109,56,94,93,385,65,38],
  [27,66,16,73,46,81,43,68,34,72,30,89,25,74,47,78,22],
  [76,75,20,67,39,71,11],
  [483,91,533,107,106,555,98,97,59,92,551,52,90,55,101,99,556,87,51,104,5,64,557,70,10,116,114,558,32,137,68,43,130,73,350,83,16,66,28,74,47,78,22,124,9,134,69,60,119,118,62,61,138,54,109,56,94,50,128,38,85,21],
  [546,69,49,98,52,135,21,86,33,138,70,10,80,22,72,31,17,101,99,48,115,50,128,62,117,61,133,20]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof400 : verify db 541 hints400 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply400 (a : ℕ → Bool) (h : Known a db 541) : Known a db 561 :=
  extend proof400 h

def hints420 : List (List ℕ) := [
  [28,66,16,73,43,68,36,65,8,102,54,88,560,116,114,50,128,89,48,101,100,30,138,20,67,41,82,17,80,11,71,9,69,21,86,85,45,107,184,133,61,117,62,135,52,98,26,64,5],
  [48,101,100,58,107,20,67,41,82,81,9,69,21,269,350,86,85,73,43,68,162,65,38],
  [441,80,31,72,22],
  [562,115,50,11,131,71,563,68,43,73,42,88,49,350,98,81,52,41,121,67,145,84,33,138,70,61,117,62,124,22,80,10],
  [35,76,75,561,91,564,116,114,48,100,58,107,20,67,41,82,11,71,45,85,21,69,9],
  [565,74,47,79,78,22,72,24,64,5,102,4,71,3,69,21,86,85,45,107,38,65,33,70,10,116,114,50,131,89,48,101,100,58,18,133,67,41,82,353,124,81,62,117,61,138,42,68,17,66,29,96,32,76,8],
  [32,76,75,8,65,38,85,84,37,136,74,33,138,70,10,80,22,72,31,91,28,66,17,101,99,20,133,61,119,60,132,14],
  [49,98,97,59,52,567,137,68,43,73,350,81,41,67,16,66,27,138,70,10,80,79,47,74,35,75,28,121,61,119,117,60,132,22,124,62,20,100,14,85,38,128,13],
  [83,82,46,73,41,16,66,29,96,59,32,558,100,76,8,65,38,85,37,136,74,28,121,61,119,60,132,14],
  [30,138,569,9,69,21,85,38,128,18,67,41,81,39,71,11,76,35,74,40,32,96,29,135,66,184,133,62,117,61],
  [18,69,9,83,350,29,96,59,137,3,64,26,86,84,145,130,61,119,60,132,38,65,14,100,20,77,8],
  [566,87,51,104,103,54,88,568,116,114,50,89,57,107,570,68,43,73,16,66,27,138,571,67,41,82,81,39,71,29,96,59,137,11,76,35,74,47,78,40,37,128,22,124,62,118,60,134,9],
  [48,100,20,75,32,97,269,96,21,69,9,83,82,46,73,29,66,16],
  [573,563,441,116,115,91,80,50,89,57,102,54,88,49,98,97,52,32,75,30,138,22,124,20,99,17,66,29,81,46,130,61,117,62,128,37,74,28],
  [48,101,100,58,133,9,69,21,269,98,97,86,85,52,38,33,70,32,76,29,135,66,17,80,16,73,263,138,61,117,62,128,50,114,10],
  [574,67,41,82,81,575,563,133,116,115,50,89,57,102,54,88,49,98,52,30,138,61,117,29,135,66,62,128,36,73,16],
  [255,70,42,71,10,80,22,72,24,64,4],
  [577,88,49,98,52,29,83,9,69,21,86,167,138,85,70,61,117,45,18,120,62,124,22,80,10],
  [48,101,100,58,130,91,28,74,20,77,578,114,50,89,57,103,102,54,88,51,37,65,18,129,11,71,45,84,167,138,70,61,119,60,137,7],
  [579,116,115,50,89,57,103,102,54,88,51,49,98,29,83,18,69,3,64,24,72,22,80,10,515,130,480,100,58]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof420 : verify db 561 hints420 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply420 (a : ℕ → Bool) (h : Known a db 561) : Known a db 581 :=
  extend proof420 h

def hints440 : List (List ℕ) := [
  [576,68,43,73,16,66,580,67,41,82,81,29,98,269,21,69,9,116,115,50,89,57,165,88,49],
  [29,83,81,46,73,27,138,70,13,132,10,80,22,124,9,69,21,86,85,45,120,62,118,117,61,130,60,58,99,38,65,162,137,7],
  [572,106,105,581,87,51,104,103,57,89,54,88,50,115,114,49,98,97,52,582,135,66,16,73,46,82,43,68,32,76,186,75,9,69,21,86,85,45,120,62,117,33,138,70,61,133,20,99,17,80,10],
  [41,82,40,74,28,91,58,107,269,21,69,9],
  [49,88,54,102,42,8,65,38,84,36,73,33,70,26,123,16,127,10,79,47,106,105,58,130,61,117,62,120,57],
  [130,73,16,127,62,118,117,61,138,60,137,59,106,45,84,33],
  [20,77,75,35,74,32,68,585,114,542,88,50,89,37,128,65,18,69,11,71,9,82,8,103,51,129,6,586,46,105,59,137,60,118,62,127,47,78,17],
  [48,101,100,587,67,584,66,41,82,40,74,35,76,17,80,16,73,36,65,9,69,21,86,26,64,8,102,5],
  [563,441,91,79,47,74,28],
  [137,68,42,71,11,76,35,74,47,79,478,78,40,67,22,72,24,123,20,99,18,129,60,119,118,61,130,36,128,62,127,17],
  [588,116,115,50,89,49,88,542,54,104,102,57,106,59,51,590,589,563,441,80,79,66,47,136,22,72,24,123,17,99,20,133,61,119,60,129,15],
  [40,74,39,71,35,76,11],
  [145,85,58,100,14],
  [56,94,93,583,90,52,98,96,591,87,51,104,103,54,88,49,116,114,50,89,57,107,592,67,18,69,9,82,46,73,16,127,66,27,138,70,0,63,593,130,91,61,117,62,128,37,74,28],
  [20,75,35,74,47,79,78,247,72,22],
  [98,96,59,106,57,102,54,88,49],
  [70,33,86,27,21,129,69,60,119,9,83,82,29,98,96,59,105,49,139,61,130,46],
  [28,122,74,597,10,80,22,72,24,7,65,38,85,37,123,88,54,104,51,36,130,61,119,60,129,21],
  [120,89,13,73,46,105,59,97,96,595,133,52,135,62,117,61,139,49],
  [45,71,1,63,599,596,57,103,102,54,88,52,135,51,129,49,97,59,105,46,73,30,68,44,93,41,67,20,75,35,122,60,118,62,128,13]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof440 : verify db 581 hints440 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply440 (a : ℕ → Bool) (h : Known a db 581) : Known a db 601 :=
  extend proof440 h

def hints460 : List (List ℕ) := [
  [598,66,17,80,78,10,70,33,86,84,38,21,69,9,82,600,107,106,59,97,49,139,88,54,104,51,129,47,74,46,130,61,119,60,140,44,93,41,67,35,75,20],
  [86,85,38,65,33,70,7],
  [9,83,29,98,96,59,105,58,100,49,88,54,104,51,87,48],
  [603,115,50,89,596,52,90,29,83,81,41,67,3,64,26,97,59,106,480,105,100,58],
  [10,457,93,80,604,66,17,101,99,58,107,105,59,97,49,88,54,104,102,57,89,51,87,50,115,48],
  [106,105,58,100,57,103,51,87,48],
  [6,65,38,84,33,70,605,116,114,50,89,606,59,97,96,52,90,26,64,3],
  [48,101,100,601],
  [9,82,608,87,51,104,103,54,88,49,98,97,59,106,105,57,89,52,582,135,90,46,130,73,13,132,3,64,25,122,60,119,118,62,120,61,138,45,84,33],
  [59,97,49,88,54,104,51,87,24,72,22,80,441,78,68,47,74,42,71,35,76,11],
  [609,115,50,89,596,52,90,3,64,610,106,57,103,51,129,87,24,72,22,80,441,78,68,44,93,19,67,41,81,29,135,10,70,33,84,45,71,38,128,62,118,60,122,35,76,11],
  [48,100,24,72,22,78,47,74,44,93,41,67,35,75,20],
  [59,97,96,52,90,29,135,66,3,64,26,84,38,128,65,62,118,117,7,70,30,68,43,130,61,139,612,87,51,103,8,76,35,122,74,60,132,199,101,47,78,17],
  [122,74,60,119,118,61,138,37,128,62,33,84,45,71,30,68,11,77,20,67,41,93,44,78,40,124,22],
  [602,21,69,607,91,611,116,114,50,89,9,83,82,613,106,105,57,103,102,54,88,51,129,87,48,101,100,46,130,614,35,75,28,66,20,67,41,93,17,78,44,140,68,60,119,61,138,30],
  [49,88,54,104,102,51,87,48,101,100,58,107,57,10,70,33,86,84,45,120,21,129,69,603,135,66,62,118,60,140,44,78,17],
  [83,81,41,67,20,77,11,71,45,85,21,69,9],
  [101,100,58,107,617,29,66,17,78,47,74,35,76,75,20,67,41,82,11,71,45,85,21,69,9],
  [59,97,96,52,616,114,618,48,87,51,104,103,5,64,26,86,84,21,69,14,132,9,83,82,41,67,29,135,66,19,72,31,68,44,78,17,99,58,107,425,122,60,118,62,57,120,45],
  [457,619,606,106,105,58,100,99,48,87,51,425,122,104,103,74,54,88,37,65,8,76,7,70,33,84,45,120,27,66,17,78,44,68,32,96,52,135,62,118,60,132,199,81,41,67,31,72,19]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof460 : verify db 601 hints460 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply460 (a : ℕ → Bool) (h : Known a db 601) : Known a db 621 :=
  extend proof460 h

def hints480 : List (List ℕ) := [
  [29,83,81,41,67,28,122,74,47,79,78,22,124,9,69,21,86,167,85,70,45,18,120,62,118,60,134,48,100,617,114,10],
  [76,75,20,67,41,82,9,69,21,85,45,71,15,88,49,114,11],
  [622,35,122,74,47,78,17,101,48,87,51,104,103,57,54,88,49,114,617,37,65,8,77,20,133,67,39,120,62,118,117,61,138,199,132,60],
  [621,135,66,623,100,99,48,87,51,17,80,425,78,74,47],
  [29,83,81,46,73,41,67,28,74,9,69,21,86,167,70,18,89,13,63,7,65,37,88,54,104,2],
  [76,75,20,133,67,41,82,9,69,21,86,33,70,26,64,15,138,88,61,117,62,49,114,558,87,48,101,17,80,11,131,7,65,36,73,13,63,5,104,2],
  [626,35,122,74,47,78,17,101,48,87,51,104,103,54,88,37,65,8,77,20,133,67,41,82,9,134,69,60,119,61,138,33,86,21],
  [59,97,96,52,90,624,107,625,135,66,627,100,99,48,87,51,104,54,88,49,114,17,80,78,47,74,44,140,35,76,11,5,64,26,86,25,131,62,118,60,132,14],
  [597,114,70,33,84,45,71,11],
  [77,75,629,7,65,37,123,88,54,104,102,57,51,36,130,61,119,117,60,129,21,85,45,120,62,127,625,96,542,114,32,68,44,79,10],
  [22,72,24,17,66,28,122,74,630,20,133,67,41,82,40,124,90,9,69,21,86,167,85,70,45,7,65,37,123,88,61,117,62,120,57,102,54],
  [625,90,52],
  [632,96,32,76,629,75,20,67,41,82,10,114,11,71,45,85,21,69,9],
  [10,70,33,86,84,45,30,120,21,69,9,82,46,130,41,67,20,75,32,97,96,52,135,62,117,61,139,49],
  [20,77,75,35,74,32,97,519,96,89,57,103,102,54,88,52,135,51,37,128,62,118,60,129,18],
  [80,78,44,140,68,633,66,634,114,635,67,41,82,9,69,21,86,85,45,71,33,70,15,88,11,76,35,74,37,65,7],
  [631,101,48],
  [632,98,49,114,558,35,74,37,65,27,138,8,77,20,133,67,592,124,61,117,62,120,39],
  [77,75,35,74,37,65,8],
  [636,22,637,87,51,104,103,57,54,88,638,639,20,133,67,41,82,39,120,9,69,21,86,33,138,61,117,62,135,592,114,52,98,49]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof480 : verify db 621 hints480 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply480 (a : ℕ → Bool) (h : Known a db 621) : Known a db 641 :=
  extend proof480 h

def hints500 : List (List ℕ) := [
  [28,74,37,65,27,70,7],
  [620,91,628,106,105,640,100,99,48,87,51,104,103,57,54,88,641,66,17,80,425,122,78,74,44,68,37,65,8,76,32,96,52,135,7,70,33,86,84,45,120,62,118,60,132,14],
  [49,97,59,106,45,71,37,74,35,76,11],
  [57,89,45,120,71,13,63,11,76,35,122,60,118,62,2,83,29,96,59,105,58,99,32,68,44,78,22,72,24,64,17,127,3],
  [457,10,70,33,86,84,27,87,21,129,69,6,65,36,73,643,88,54,104,102,644,106,59,96,52,90,29,81,41,67,19,72,24,64,3],
  [641,87,49,98,52,37,65,29,81,41,67,19,124,72,24,64,7,70,33,86,84,45,21,129,60,118,62,120,57,102,30,68,44,79,5],
  [542,97,77,75,519,79,11,71,45,84,33,70,10],
  [45,85,84,42,68,33,70,21,129,60,119,10,80,79,47,105,22,72,24,123,61,130,46,81,36,65,29,96,32,76,8],
  [646,88,54,104,102,57,89,51,87,647,648,120,71,11,76,1,63,13,73,36,65,7,139,70,33,86,21,129,60,119,118,62,61,133,20,99,19,124,52,96,32,68,44,78,43,127,17],
  [645,91,28,122,74,649,107,106,59,97,96,49,88,54,104,51,87,47,79,78,29,81,46,130,22,72,24,123,61,119,60,129,21,86,33,70,10],
  [33,86,84,45,71,21,69,11,77,76,35,122,32,68,44,78,22,72,17,101,99,20,67,41,81,199,3,64,24,132,87,60,118,62,120,57,103,51],
  [49,98,97,52,135,90,651,70,10,80,79,44,68,32,76,22,72,17,99,558,87,24,64,11,71,45,85,21,69,3],
  [120,71,11,76,35,122,74,60,118,62,135,52,96,40,67,32,68,44,78,20,99,17],
  [652,88,54,104,102,57,89,647,51,87,15,129,653,45,84,42,140,68,60,119,33,70,10,457,80,79,22,72,24,123,61,133,635,99,17],
  [438,112,111,559,110,108,594,92,615,95,94,642,116,115,650,66,654,106,59,97,96,52,135,90,49,88,54,104,51,87,15,129,69,3,64,24,72,22,78,47,74,44,140,60,118,62,35,76,25,131,11]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof500 : verify db 641 hints500 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply500 (a : ℕ → Bool) (h : Known a db 641) : Known a db 656 :=
  extend proof500 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p141 : Known a db 141 := by
    rw [← size]
    exact start derived sat
  have p161 := apply0 a p141
  have p181 := apply20 a p161
  have p201 := apply40 a p181
  have p221 := apply60 a p201
  have p241 := apply80 a p221
  have p261 := apply100 a p241
  have p281 := apply120 a p261
  have p301 := apply140 a p281
  have p321 := apply160 a p301
  have p341 := apply180 a p321
  have p361 := apply200 a p341
  have p381 := apply220 a p361
  have p401 := apply240 a p381
  have p421 := apply260 a p401
  have p441 := apply280 a p421
  have p461 := apply300 a p441
  have p481 := apply320 a p461
  have p501 := apply340 a p481
  have p521 := apply360 a p501
  have p541 := apply380 a p521
  have p561 := apply400 a p541
  have p581 := apply420 a p561
  have p601 := apply440 a p581
  have p621 := apply460 a p601
  have p641 := apply480 a p621
  have p656 := apply500 a p641
  exact finish ends p656

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {0,1,2} (base M0)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T0x7

namespace T0x11
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{0,1,3}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,9),(0,10),(0,11),(0,15),(0,16),(0,17),(1,4),(1,6),(1,7),(1,8),(1,10),(1,11),(1,13),(1,14),(1,17),(2,4),(2,5),(2,7),(2,8),(2,9),(2,11),(2,12),(2,14),(2,16),(3,4),(3,5),(3,6),(3,8),(3,9),(3,10),(3,12),(3,13),(3,15),(4,9),(4,10),(4,11),(4,15),(4,16),(4,17),(5,8),(5,10),(5,11),(5,13),(5,14),(5,17),(6,8),(6,9),(6,11),(6,12),(6,14),(6,16),(7,8),(7,9),(7,10),(7,12),(7,13),(7,15),(8,15),(8,16),(8,17),(9,13),(9,14),(9,17),(9,18),(10,12),(10,14),(10,16),(10,18),(11,12),(11,13),(11,15),(11,18),(12,17),(13,16),(14,15),(15,18),(16,18),(17,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,5,10,0,4,43),(0,5,11,0,5,44),(0,5,17,0,8,47),(0,6,11,1,5,50),(0,6,16,1,7,53),(0,7,9,2,3,55),(0,7,10,2,4,56),(0,7,15,2,6,59),(0,10,16,4,7,69),(1,4,10,9,13,37),(1,4,11,9,14,38),(1,4,17,9,17,41),(1,6,11,10,14,50),(1,6,14,10,16,52),(1,7,10,11,13,56),(1,7,13,11,15,58),(1,8,17,12,17,62),(1,10,14,13,16,68),(1,11,13,14,15,72),(2,4,9,18,22,36),(2,4,11,18,23,38),(2,4,16,18,26,40),(2,5,11,19,23,44),(2,5,14,19,25,46),(2,7,8,20,21,54),(2,7,9,20,22,55),(2,7,12,20,24,57),(2,8,16,21,26,61),(2,9,14,22,25,64),(2,11,12,23,24,71),(3,4,9,27,31,36),(3,4,10,27,32,37),(3,4,15,27,35,39),(3,5,8,28,30,42),(3,5,10,28,32,43),(3,5,13,28,34,45),(3,6,8,29,30,48),(3,6,9,29,31,49),(3,6,12,29,33,51),(3,8,15,30,35,60),(3,9,13,31,34,63),(3,10,12,32,33,67),(4,9,17,36,41,65),(4,10,16,37,40,69),(4,11,15,38,39,73),(5,8,17,42,47,62),(5,10,14,43,46,68),(5,11,13,44,45,72),(6,8,16,48,53,61),(6,9,14,49,52,64),(6,11,12,50,51,71),(7,8,15,54,59,60),(7,9,13,55,58,63),(7,10,12,56,57,67)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({1,4,5,12,18},[9]),({0,4,5,12,18},[0]),({2,4,6,13,18},[18]),({0,4,6,13,18},[1]),({3,4,7,14,18},[27]),({0,4,7,14,18},[2]),({1,2,5,6,15},[10,19]),({1,3,5,7,16},[11,28]),({2,3,6,7,17},[20,29]),({0,1,8,9,12},[3,12]),({0,2,8,10,13},[4,21]),({0,3,8,11,14},[5,30]),({1,2,9,10,15},[13,22]),({1,3,9,11,16},[14,31]),({2,3,10,11,17},[23,32]),({1,2,12,13,15},[15,24]),({0,2,12,13,15},[6,24]),({0,1,12,13,15},[6,15]),({1,3,12,14,16},[16,33]),({0,3,12,14,16},[7,33]),({0,1,12,14,16},[7,16]),({2,3,13,14,17},[25,34]),({0,3,13,14,17},[8,34]),({0,2,13,14,17},[8,25]),({2,3,15,16,17},[26,35]),({1,3,15,16,17},[17,35]),({1,2,15,16,17},[17,26]),({4,5,8,9,12},[36,42]),({4,6,8,10,13},[37,48]),({4,7,8,11,14},[38,54]),({5,6,9,10,15},[43,49]),({5,7,9,11,16},[44,55]),({6,7,10,11,17},[50,56]),({5,6,12,13,15},[45,51]),({4,6,12,13,15},[39,51]),({4,5,12,13,15},[39,45]),({5,7,12,14,16},[46,57]),({4,7,12,14,16},[40,57]),({4,5,12,14,16},[40,46]),({6,7,13,14,17},[52,58]),({4,7,13,14,17},[41,58]),({4,6,13,14,17},[41,52]),({6,7,15,16,17},[53,59]),({5,7,15,16,17},[47,59]),({5,6,15,16,17},[47,53]),({9,10,12,13,15},[63,67]),({8,10,12,13,15},[60,67]),({8,9,12,13,15},[60,63]),({9,11,12,14,16},[64,71]),({8,11,12,14,16},[61,71]),({8,9,12,14,16},[61,64]),({10,11,13,14,17},[68,72]),({8,11,13,14,17},[62,72]),({8,10,13,14,17},[62,68]),({10,11,15,16,17},[69,73]),({9,10,15,16,17},[65,69])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [19,37,43,55,67,123],
  [31,55,95,136],
  [1,3,5,37,55,66,139],
  [19,37,55,67,102,129,143,145],
  [5,19,37,55,67,129,143,145],
  [5,19,37,55,67,139,143,145],
  [1,3,5,19,37,55,67,139,145],
  [5,37,55,111,125,129,137,143],
  [37,49,55,61,67,143],
  [1,5,37,55,67,125,129,131,137,143],
  [1,5,19,37,55,67,125,131,137,139,143],
  [1,3,5,19,37,55,131,139],
  [1,5,19,37,55,67,129,131,143],
  [1,3,5,19,37,55,67,131,143],
  [1,3,5,19,37,55,67,131],
  [1,3,5,19,37,55,131],
  [5,19,37,55,61,67,125,137,139,143],
  [1,3,5,19,37,55,67,125,137,139,143],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[128]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 110 := by decide +kernel

def hints0 : List (List ℕ) := [
  [27,80,78,32,89,88,38,62,24,83,20,68,41,99,31,82,48,98,11,94,52,85,47,106,45,81,30,67,10],
  [107,105,45,81,30,67,18],
  [73,72,8,64,4,98,96,7,71,2,77,76,111,17,66,28,104,102,27,78,32,89,88,50,86,19,81,45,106,47,85,25,62,18,67,40,99,53,90,46,84,37],
  [88,87,47,85,32,79,78,21,92,11,95,94,52,101,99,49,84,46,41,68,29,69,111,97,51,83,20],
  [113,50,86,38,62,6,64,24,83,20,68,41,99,10,67,40,75,28,66,14,61,34,84,49,95,93,52,85,47,89,32,79,11],
  [114,104,110,64,8,74,6,86,50,88,87,47,85,32,79,78,21,92,11,94,52,101,99,41,68,29,69,20,83,51,97,111,46,84,18,67,37,62,25,66,17],
  [115,103,110,102,64,6,86,3,65,0,84,49,95,93,11,79,39,101,52,85,47,89,32],
  [5,63,16,80,79,32,88,50,86,21,92,91,53,99,52,93,49,84,46],
  [29,68,41,100,39,78,31,82,36,62,26,91,21],
  [117,85,1,65,118,70,7,97,45,81,42,95,49,84,46,92,90,21,78,39,100,53,86,50,88,32],
  [119,104,110,64,8,74,17,66,19,81,45,98,97,48,82,43,91,31,68,20,83,51,101,100,53,86,50,88,32,79,11,95,94,52,85,22,60,13],
  [112,116,106,105,120,103,110,102,64,8,74,17,66,28,75,19,81,45,98,97,48,82,43,92,91,46,84,49,93,31,68,20,83,51,101,100,53,86,52,85,40,67,22,60,12],
  [114,106,105,119],
  [122,104,110,64,6,86,50,88,87,32,79,78,21,92,11,94,3,65,118,69,15,61,35,75,33,81,30,67,23,60,12],
  [123,103,110,102,64,6,86,3,65,0,84,49,95,93,42,81,33,61,15,69,11,80,79,32,88,38,62,26,91,21],
  [121,108,124,73,72,4,98,96,7,71,111,17,66,19,81,45,106,18,67,2,77,76,40,101,99,51,83,44,89,88,47,85,28,102,50,86,53,90,46,84,37,62,25],
  [118,70,7,97,45,81,30,67,19,66,17,74,10,83,9,82,36,62,24,64,8],
  [126,65,3,86,6,64,110,104,117,85,1],
  [59,58,57,56,55,54,125,109,112,116,106,105,127,103,110,102,64,8,74,17,66,28,75,19,81,45,98,97,48,82,43,92,91,46,84,49,93,31,68,20,83,51,101,100,53,86,52,85,40,67,22,60,12]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 110 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 110) : Known a db 129 :=
  extend proof0 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p110 : Known a db 110 := by
    rw [← size]
    exact start derived sat
  have p129 := apply0 a p110
  exact finish ends p129

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {0,1,3} (base M0)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T0x11

namespace Label18
open SimpleGraph Finset

def chosen0 : Rows := {{0,1,2},{0,1,3}}
def maps0 : List (Fin 7 → Fin 7) := [![0,1,2,3,4,5,6],![0,1,2,4,3,5,6],![0,1,2,4,5,3,6],![0,1,2,4,5,6,3],![0,2,1,3,4,5,6],![0,2,1,4,3,5,6],![0,2,1,4,5,3,6],![0,2,1,4,5,6,3],![2,0,1,3,4,5,6],![2,0,1,4,3,5,6],![2,0,1,4,5,3,6],![2,0,1,4,5,6,3]]

theorem core0 : ∀ q ∈ chosen0, Reject (insert q (base M0)) := by
  intro q h
  simp only [chosen0,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl
  · exact T0x7.result
  · exact T0x11.result

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem three0 : ∀ q ∈ (univ : Row).powersetCard 3,
    Short (base M0) q ∨ Orbit M0 chosen0 maps0 q := by decide +kernel

theorem finish0 : Deny M0 :=
  exclude M0 chosen0 maps0 core0 three0

end Label18

namespace T1x0
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 18 → Row := ![{0,4},{0,5},{0,6},{1,2},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}]
def edges : Array (Fin 18 × Fin 18) := #[(0,3),(0,4),(0,6),(0,7),(0,8),(0,10),(0,11),(0,13),(0,14),(0,17),(1,3),(1,4),(1,5),(1,7),(1,8),(1,9),(1,11),(1,12),(1,14),(1,16),(2,3),(2,4),(2,5),(2,6),(2,8),(2,9),(2,10),(2,12),(2,13),(2,15),(3,12),(3,13),(3,14),(3,15),(3,16),(3,17),(4,9),(4,10),(4,11),(4,15),(4,16),(4,17),(5,8),(5,10),(5,11),(5,13),(5,14),(5,17),(6,8),(6,9),(6,11),(6,12),(6,14),(6,16),(7,8),(7,9),(7,10),(7,12),(7,13),(7,15),(8,15),(8,16),(8,17),(9,13),(9,14),(9,17),(10,12),(10,14),(10,16),(11,12),(11,13),(11,15),(12,17),(13,16),(14,15)]
def neg : List (Fin 18 × Fin 18 × Fin 18 × ℕ × ℕ × ℕ) :=
  [(0,3,13,0,7,31),(0,3,14,0,8,32),(0,3,17,0,9,35),(0,4,10,1,5,37),(0,4,11,1,6,38),(0,4,17,1,9,41),(0,6,8,2,4,48),(0,6,11,2,6,50),(0,6,14,2,8,52),(0,7,8,3,4,54),(0,7,10,3,5,56),(0,7,13,3,7,58),(0,8,17,4,9,62),(0,10,14,5,8,67),(0,11,13,6,7,70),(1,3,12,10,17,30),(1,3,14,10,18,32),(1,3,16,10,19,34),(1,4,9,11,15,36),(1,4,11,11,16,38),(1,4,16,11,19,40),(1,5,8,12,14,42),(1,5,11,12,16,44),(1,5,14,12,18,46),(1,7,8,13,14,54),(1,7,9,13,15,55),(1,7,12,13,17,57),(1,8,16,14,19,61),(1,9,14,15,18,64),(1,11,12,16,17,69),(2,3,12,20,27,30),(2,3,13,20,28,31),(2,3,15,20,29,33),(2,4,9,21,25,36),(2,4,10,21,26,37),(2,4,15,21,29,39),(2,5,8,22,24,42),(2,5,10,22,26,43),(2,5,13,22,28,45),(2,6,8,23,24,48),(2,6,9,23,25,49),(2,6,12,23,27,51),(2,8,15,24,29,60),(2,9,13,25,28,63),(2,10,12,26,27,66),(3,12,17,30,35,72),(3,13,16,31,34,73),(3,14,15,32,33,74),(4,9,17,36,41,65),(4,10,16,37,40,68),(4,11,15,38,39,71),(5,8,17,42,47,62),(5,10,14,43,46,67),(5,11,13,44,45,70),(6,8,16,48,53,61),(6,9,14,49,52,64),(6,11,12,50,51,69),(7,8,15,54,59,60),(7,9,13,55,58,63),(7,10,12,56,57,66)]
def pos : List (Finset (Fin 18) × List ℕ) :=
  [({0,1,5,6,15},[2,12]),({0,2,5,7,16},[3,22]),({1,2,6,7,17},[13,23]),({0,1,9,10,15},[5,15]),({0,2,9,11,16},[6,25]),({1,2,10,11,17},[16,26]),({0,1,12,13,15},[7,17]),({0,2,12,14,16},[8,27]),({1,2,13,14,17},[18,28]),({1,2,15,16,17},[19,29]),({0,2,15,16,17},[9,29]),({0,1,15,16,17},[9,19]),({4,5,8,9,12},[36,42]),({3,5,8,9,12},[30,42]),({3,4,8,9,12},[30,36]),({4,6,8,10,13},[37,48]),({3,6,8,10,13},[31,48]),({3,4,8,10,13},[31,37]),({4,7,8,11,14},[38,54]),({3,7,8,11,14},[32,54]),({3,4,8,11,14},[32,38]),({5,6,9,10,15},[43,49]),({3,6,9,10,15},[33,49]),({3,5,9,10,15},[33,43]),({5,7,9,11,16},[44,55]),({3,7,9,11,16},[34,55]),({3,5,9,11,16},[34,44]),({6,7,10,11,17},[50,56]),({3,7,10,11,17},[35,56]),({3,6,10,11,17},[35,50]),({5,6,12,13,15},[45,51]),({4,6,12,13,15},[39,51]),({4,5,12,13,15},[39,45]),({5,7,12,14,16},[46,57]),({4,7,12,14,16},[40,57]),({4,5,12,14,16},[40,46]),({6,7,13,14,17},[52,58]),({4,7,13,14,17},[41,58]),({4,6,13,14,17},[41,52]),({6,7,15,16,17},[53,59]),({5,7,15,16,17},[47,59]),({5,6,15,16,17},[47,53]),({9,10,12,13,15},[63,66]),({8,10,12,13,15},[60,66]),({8,9,12,13,15},[60,63]),({9,11,12,14,16},[64,69]),({8,11,12,14,16},[61,69]),({8,9,12,14,16},[61,64]),({10,11,13,14,17},[67,70]),({8,11,13,14,17},[62,70]),({8,10,13,14,17},[62,67]),({10,11,15,16,17},[68,71]),({9,11,15,16,17},[65,71]),({9,10,15,16,17},[65,68]),({13,14,15,16,17},[73,74]),({12,14,15,16,17},[72,74]),({12,13,15,16,17},[72,73]),({0,2,4,5,12,16},[1,21,22,27,40]),({0,2,4,7,14,16},[1,3,8,21,40]),({0,1,4,5,12,15},[1,11,12,17,39]),({1,2,4,7,14,17},[11,13,18,21,41]),({0,1,4,6,13,15},[1,2,7,11,39]),({1,2,4,6,13,17},[11,21,23,28,41]),({1,2,3,6,10,17},[10,20,23,26,35]),({0,2,8,11,14,16},[4,6,8,24,61]),({1,2,3,7,11,17},[10,13,16,20,35]),({0,2,8,9,12,16},[4,24,25,27,61]),({0,2,3,7,11,16},[0,3,6,20,34]),({0,1,8,10,13,15},[4,5,7,14,60]),({0,2,3,5,9,16},[0,20,22,25,34]),({1,2,8,11,14,17},[14,16,18,24,62]),({1,2,8,10,13,17},[14,24,26,28,62]),({0,1,3,6,10,15},[0,2,5,10,33]),({0,1,8,9,12,15},[4,14,15,17,60]),({0,1,3,5,9,15},[0,10,12,15,33])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [85,91,106,109,117],
  [85,91,93,106,109,129],
  [63,65,91,93,98],
  [97,103,109,115,126],
  [61,63,97,103,109,115,117],
  [70,97,103,109,115],
  [61,63,88,97,103,109,117],
  [2,47,75,80,89,91,99,101,103,129,135],
  [2,73,75,80,89,91,93,99,101,103,115,117,129,135],
  [73,75,77,80,89,91,93,99,101,103,115,117,127,135],
  [37,75,77,78,80,93,103,115,117,129,135],
  [73,75,77,89,91,93,97,99,103,109,115,117,127,130,135],
  [97,103,109,115,128],
  [73,75,77,89,91,93,97,103,109,115,117,127,129],
  [37,42,75,80,93,103,105,115,117,129],
  [59,73,75,77,89,93,97,103,109,115,117,127,129],
  [11,75,77,78,89,103,115,133,135],
  [31,73,75,82,89,91,103,105,115,117,129],
  [59,73,75,77,97,103,109,115,117,127,129],
  [54,75,77,78,80,91,93,105,127,141],
  [59,73,75,77,97,103,109,115],
  [31,42,73,82,111,129],
  [2,16,42,80,117,133,139],
  [42,73,75,80,82,91,93,97,105,109,117,129],
  [42,51,77,82,93,99,105,127,133],
  [59,73,75,77,97,109,115],
  [55,73,77,82,91,103,117,133,139,141],
  [73,75,77,82,91,93,97,103,105,109,117,129],
  [55,73,77,78,82,89,91,103,117,133,139],
  [73,75,77,97,109,114],
  [39,73,75,77,89,91,97,103,109,115,117,127,129],
  [51,73,75,80,93,103,105,115,117,127,129],
  [39,73,75,77,97,103,109,115,117],
  [73,75,80,82,91,93,97,105,109,117,129],
  [43,73,75,89,101],
  [39,73,75,77,97,109,115,117],
  [73,75,77,97,109],
  [2,22,24,33,65,71,73,77,93,97,129,140],
  [2,13,22,33,43,65,73,75,77,89,93,97,129],
  [2,13,22,65,75,77,93,97,103,130,133],
  [2,13,22,33,43,65,73,75,77,93,97,103,117,129],
  [2,13,22,33,43,65,73,75,77,93,97,103,117],
  [2,14,22,78,103,105,115],
  [2,22,33,37,65,78,97,103,105,115,117,125,129,135],
  [43,65,73,75,77,97,103,117],
  [42,73,75,77,93,103,117,129,135],
  [31,42,51,73,75,77,113,129,141],
  [51,73,75,80,93,103,105,113,117,129],
  [97,103,112,125,145],
  [23,73,77,87,113],
  [22,35,42,73,75,93,103,105,117,129,142],
  [35,42,65,73,75,77,93,97,103,105,117,125,129,141],
  [35,42,65,73,75,77,93,97,103,117,125,129,141],
  [42,45,51,65,73,75,77,93,97,103,105,117,125,129],
  [42,65,73,75,77,93,97,103,117,129],
  [17,42,73,82,91,124,129],
  [17,42,73,75,82,91,97,103,105,115,117,129,145],
  [42,65,73,75,77,97,103,117,129],
  [65,71,75,77,95,113,117,130],
  [65,71,93,95,140],
  [42,73,77,82,91,93,103,105,113,117,139,141],
  [22,26,42,82,93,103,105],
  [42,66,73,77,82,93,103,105,113,115,127,141],
  [11,42,75,80,103,115,117,135],
  [42,65,71,73,75,77,82,93,95,103,105,113,117,139],
  [22,35,77,78,87,99,103,105,115,117,139],
  [65,73,75,77,97,103,117],
  [13,33,65,91,93,97,105,115,117,141],
  [43,65,73,75,91,93,97,105,115,117],
  [35,42,65,71,73,75,80,82,87,97,105,111,125,129,133],
  [13,42,65,77,80,87,91,93,97,105,115,117,133,141],
  [35,42,51,65,71,73,75,80,82,87,97,105,111,115,125,133],
  [42,65,71,73,75,77,80,82,87,91,93,97,105,111,115,117,133,141],
  [35,42,73,82,93,105,115,133,135,139],
  [42,65,73,75,77,80,82,91,93,97,105,115,117,141],
  [26,42,73,82,91,93,99,101,113],
  [65,73,75,77,97,117],
  [65,93,97,103,105,140],
  [43,65,73,75,77,78,80,91,93,97,103,105,115,141],
  [73,75,77,78,80,87,91,93,103,105,111,113,115,141],
  [65,73,75,77,78,80,87,91,93,97,103,105,111,115,141],
  [73,75,77,97],
  [73,77,97,111,115,125,128,145],
  [63,97,103,115,117,125,148],
  [63,88,97,103,109,111,117,125],
  [13,22,77,78,91,93,97,105,109,129,133,141,145],
  [22,51,61,69,78,83,87,93,97,103,105,109,113,129,145],
  [12,22,69,78,83,87,91,93,97,103,105,109,113,125,129,145],
  [63,69,73,77,87,88,91,93,97,103,105,109,111,125,129,141,145],
  [35,61,63,70,87,111,113,129,139],
  [63,69,73,77,87,88,91,93,97,105,111,125,129,141,145],
  [35,61,63,70,87,93,105,111,113,133,139],
  [63,73,77,87,91,93,97,105,125,141],
  [53,73,79,82,87,97,111,113,122,125,129,133],
  [22,61,63,67,71,73,79,82,87,97,103,105,111,113,117,121,125,129,133,141],
  [20,31,63,70,89,103,105,111,129],
  [20,61,63,70,87,89,103,105,111,113,129],
  [22,61,63,67,73,79,82,87,97,103,105,111,113,117,125,129,141],
  [7,61,63,70,89,101,109,113,117,120,127,129],
  [22,61,63,67,73,79,82,87,97,103,105,113,117,125,129,141],
  [63,67,73,79,82,85,87,97,105,111,113,117,119,122,125,129,139,141],
  [7,97,109,113,117,120,122,127,129,133,139],
  [22,63,73,79,82,87,97,103,105,113,117,125,129,141],
  [7,22,63,68,71,79,82,87,93,99,103,105,111,113,117,133,139],
  [63,73,77,79,82,87,93,97,103,105,113,117,125,141],
  [63,73,77,87,93,97,105],
  [32,73,79,82,93,97,103,105,111,123,124,133,135],
  [63,65,68,73,77,89,93,95,97,99,103,105,111,117,123,133,139,145],
  [35,61,63,70,93,105,111,133,135,139],
  [63,67,73,77,93,95,97,99,105,111,117,119,123,139],
  [4,63,71,73,77,78,91,93,95,99,111,113],
  [6,24,55,61,63,67,71,77,78,119,139],
  [63,67,73,77,93,95,97,99,105,111,113,119,123,139],
  [7,73,79,82,93,103,105,109,117,120,123,133,135,139],
  [32,48,73,79,82,93,103,105,109,123,124,133,135],
  [73,77,85,89,93,95,99,105,109,120,123,127,133,139],
  [29,73,79,82,91,93,99,101,109,113,123],
  [7,28,109,117,120,133,135,139],
  [63,67,73,77,93,95,97,99,105,113,119,123,139],
  [63,73,77,93,97,105],
  [63,106,109,115,117,139],
  [7,63,71,73,82,91,95,97,109,111,115,117,122,129,133,139],
  [0,6,11,33,61,63,71,91,101],
  [63,71,73,82,87,91,97,101,109,111,115,117,122,129,133,139],
  [7,73,79,82,97,109,117,120,122,125,127,129,133,135,139],
  [63,73,79,82,87,97,109,115,117,122,129,133,139],
  [8,47,48,89,122,124,127,129],
  [7,63,89,95,97,109,115,117,122,127,129,139,145],
  [8,15,16,45,85,95,122],
  [63,73,77,79,82,97,105,109,115,117,139],
  [0,4,17,47,53,63,65,91,144],
  [0,4,17,25,32,47,48,53,63,65,95,112,139],
  [7,17,26,32,47,48,53,63,65,73,77,79,82,95,105,115,117,139],
  [7,63,65,73,77,79,82,95,97,105,115,117,139],
  [25,45,63,65,73,77,88,97,105,115,117,139],
  [25,45,63,65,73,77,97,105,115,117,139],
  [45,53,55,63,65,117],
  [0,5,6,22,33,45,63,65,73,77,82,95,97,112,115,139],
  [5,45,52,55,65,89,91,95,99,145],
  [63,65,73,77,79,82,95,97,105,115,117,139],
  [54,73,79,82,97,111,122,125,129,135],
  [63,73,77,79,82,97,105,115,117,139],
  [61,67,115,119,126],
  [61,63,67,115,117,119],
  [17,73,79,82,89,97,105,111,123,124,129,135],
  [63,67,73,77,79,82,97,105,111,115,117,119,123,124,129,135,141],
  [17,73,79,82,89,97,105,115,123,124,127,129,135,141],
  [63,73,77,79,97,105,115],
  [22,31,53,63,77,78,97,103,105,112,115,125,127],
  [73,77,97,103,105,111,115,121,125,146],
  [17,31,48,53,54,63,68,97,105,121,127,129],
  [4,17,47,53,63,73,77,91,97,103,111,115,125,128],
  [17,31,48,53,54,63,97,103,105,115,125,129,148],
  [17,63,73,77,78,89,91,97,103,105,111,115,125,135],
  [11,53,55,67,87,97,103,125],
  [73,77,97,103,105,111,115,125,146],
  [0,11,34,55,68,73,77,78,89,97,103,105,111,115,125,145],
  [11,53,55,97,98,103,125],
  [11,53,55,97,103,105,115,125,149],
  [0,3,8,11,12,27,30,34,67,68,97,103,111,115,149],
  [63,73,77,78,91,97,103,105,111,115,125],
  [97,103,109,115,121,125,145],
  [63,73,77,78,91,97,103,105,115,125],
  [7,97,103,109,111,113,122,127,129],
  [91,97,103,105,109,111,113,115,121,124,127,135,145],
  [22,27,78,83,85,87,111,113,115,123,124,127,141],
  [73,77,78,91,97,103,105,111,113,115,124,135,141,145,149],
  [53,85,87,105,109,120,127,129,133,135,141],
  [27,52,85,109,111,115,120,124,127,141],
  [63,73,77,97,105],
  [53,73,77,78,87,99,101,111,117,133,135],
  [63,73,77,78,91,97,103,111,115,117,125],
  [14,22,77,78,97,99,103,115,125,145],
  [5,13,22,24,33,77,78,97,125,145],
  [8,12,37,48,122,135],
  [63,73,77,78,83,91,97,103,115,117,125],
  [11,13,61,91,93,97,103,125,145],
  [63,65,91,93,144],
  [2,13,61,73,78,91,93,97,103,117,125,145],
  [2,13,63,73,78,91,93,97,103,106,117,125],
  [11,45,53,63,65,91,117],
  [5,13,24,33,77,78,97,125,145],
  [11,13,63,77,78,91,93,97,113,117,119,125,145],
  [8,31,53,63,91,93,97,111,117,119,122],
  [2,13,63,73,77,78,91,93,97,103,113,117,122,125,129,139,145],
  [2,33,77,78,89,139],
  [13,63,73,77,78,91,93,97,103,117,125],
  [97,103,118,125,145],
  [11,17,20,24,30,63,65,91],
  [20,46,52,55,61,145],
  [8,11,12,24,37,45,51,63,91,93,97,111,117,119,125,145],
  [6,24,55,63,67,77,78,91,97,103,109,117,119,128],
  [11,12,51,63,77,78,91,93,97,103,113,117,119,125,145],
  [31,51,63,65,91,93],
  [12,51,63,77,78,91,93,97,103,117,125,145],
  [63,73,77,78,83,91,97,103,117,125],
  [13,22,77,78,101,141],
  [66,73,77,78,83,91,103,111,117,124,133,135,141,145],
  [8,54,97,99,111,122,135],
  [73,77,97],
  [45,61,63,65,70,91,93,95,99,105,111,113,133,139,145],
  [25,40,44,50,65,68,133],
  [61,65,70,73,81,91,93,95,101,111,113,127,133,145],
  [65,73,91,97,109,123,125,145],
  [66,109,111,125,129,135,145],
  [31,61,63,70,91,111,117,129,139],
  [61,63,65,70,89,91,99,109,111,129,135,139,145],
  [0,45,61,63,65,68,87,89,91,101,113,129],
  [61,63,65,68,89,91,109,111,129,135,139,145],
  [45,85,87,89,91,97,101,122,135],
  [44,57,63,65,68,101,127,133],
  [63,65,91,97,109,111,122,125,129,135,139,145],
  [63,65,91,97,109,111,122,125,129,139,145],
  [73,75,114,129,135],
  [73,75,111,113,129,135],
  [73,75,104,111,113],
  [5,12,20,52,61,97,105,122,145],
  [20,37,45,61,73,75,97,111,122,129,139,145],
  [45,65,73,75,91,97,109,111,122,125,129,139,145],
  [73,75,109,111,125,129,135,145],
  [8,26,48,50,61,70,122,139,141],
  [7,8,61,73,75,97,111,122,129,139,141,145],
  [8,35,93,97,105,115,122,127,133,139],
  [65,73,91,97,109,111,122,125,129,139,145],
  [65,69,73,114,129,135],
  [25,61,67,70,89,91,93,97,115,117,122,125,127],
  [61,65,69,70,73,89,91,93,97,101,115,121,122,125,127,129,135],
  [11,45,53,65,73,81,91,117,129],
  [37,61,65,69,73,81,89,91,95,97,101,113,117,122,129,135,145],
  [61,65,69,70,73,81,89,91,95,97,101,109,113,115,117,122,127,129,135,139,145],
  [61,65,69,73,89,91,97,109,115,122,125,129,135,139,145],
  [65,69,73,79,85,89,91,97,98,101,109,117,120,122,125,127,129,133,135,139],
  [7,97,99,109,117,120,122,133,135,139],
  [65,69,73,79,85,89,91,97,101,109,117,120,122,125,127,129,133,135,139],
  [65,73,91,97,109,125,145],
  [7,97,99,109,111,117,122,133,135,139],
  [85,91,97,99,109,111,117,122,124,129,133,135,139,141],
  [53,73,75,82,91,124,129,133],
  [65,69,73,91,97,109,111,117,124,135,141,145],
  [65,69,98,135,137],
  [52,85,99,109,111,115,120,124,127,139,141],
  [80,97,99,105,109,111,120,124,127,133,135,139,141,145],
  [65,73,91,97,109,145],
  [42,53,65,66,71,73,82,87,105,109,117,120,123,133,135,139],
  [65,66,71,73,81,87,91,97,99,101,109,115,117,123,133,135,139],
  [65,66,73,81,87,91,97,99,109,115,117,133,135,139,147],
  [65,66,73,81,87,91,97,99,109,115,117,135,139,147],
  [53,63,65,91,105,111,133,135,144],
  [65,66,73,81,87,91,97,99,109,115,135,139,144,147],
  [65,66,73,87,91,97,99,109,135,144,147],
  [53,87,97,99,109,115,117,122,133],
  [65,66,73,75,87,91,97,99,109,111,117,139,141],
  [53,75,80,83,87,93,105,109,120,123,127,133,141],
  [65,66,73,75,87,91,97,99,109,111,139,141],
  [65,73,91,97,109],
  [53,73,75,82,87,93,103,105,109,113,117,120],
  [65,69,73,87,95,97,99,103,105,109,117,120,127],
  [42,53,75,80,83,87,109,117,120,123,133],
  [73,75,83,87,89,97,99,103,109,117,120,123,127,133,137],
  [63,87,95,103,106,109,117,139,145],
  [8,14,17,35,63,65,69,73,97,99,103,109,117,120,129,133,135],
  [53,63,65,69,73,87,89,95,97,99,103,109,117,120,127,129,133,145],
  [5,8,99,109,115,120,127,129,133],
  [65,69,73,87,89,95,97,99,103,106,109,117,120,123,127,133],
  [65,73,75,89,95,97,99,103,109,117,127,129,133,145],
  [65,73,79,95,97,99,103,106,109,117,120,123,127,133],
  [53,63,65,68,87,93,99,105,111,113,133],
  [63,65,71,87,93,95,97,99,105,109,113,120,133,139,141],
  [17,85,93,97,99,105,111,124,135,139,141],
  [65,73,79,95,97,99,103,106,109,120,123,127,133],
  [65,69,73,79,87,89,97,98,103,109,117,120,123,127,133,135,145],
  [65,73,79,87,95,97,98,103,109,117,120,123,127,133,145,147],
  [65,87,97,98,103,105,109,120,127,133,135,137,145],
  [65,73,79,97,103,109,123],
  [30,63,65,66,68,87,89,113,139,141],
  [47,87,97,99,103,109,122,139,141],
  [7,27,63,97,103,109,113,117,122,125,129,133,139],
  [0,6,12,63,65,87,97,103,109,113,117,118,125,129,139,141],
  [63,65,87,93,97,99,103,109,113,117,122,129,133,139],
  [32,45,48,63,65,85,97,99,111,117,122,124,129,135],
  [65,71,97,99,103,109,113,117,122,129,133,137,139],
  [63,65,69,73,87,89,95,97,99,103,109,117,118,122,127,129,139],
  [65,69,71,73,87,89,95,97,99,103,109,117,118,122,127,129,137,139],
  [35,75,80,85,89,97,103,115,117,122,124,127,129,135,139],
  [65,71,73,97,99,103,109,113,122,129,139],
  [35,73,75,82,103,115,129,135,139],
  [65,73,87,97,98,103,109,113,117,129,135,139,145,147],
  [65,73,85,87,97,98,103,109,113,117,122,129,139,145,147],
  [65,85,87,97,98,103,109,113,122,129,135,137,139,145],
  [73,97],
  [63,73,75,100,109,115,125,129,135],
  [66,73,75,129,135],
  [42,73,75,77,87,89,103,109,115,125,129,135,145],
  [67,73,75,101,103,109,115,125,129,135,146],
  [42,73,75,77,89,103,111,115,129,135,136],
  [63,67,73,75,103,109,115,125,129,135],
  [63,67,71,73,75,82,89,101,103,109,111,115,117,124,129,133,135,136,141],
  [63,67,71,73,75,101,103,109,111,115,124,129,135,136,141],
  [63,67,71,73,75,80,89,93,99,101,103,111,115,117,124,129,133,135],
  [63,67,73,75,103,109,111,115,124,129,135,141],
  [73,75,129,135,142],
  [63,67,73,75,103,108,115,129,135,143],
  [63,67,73,75,103,115,129,135,143],
  [63,73,75,129,135],
  [65,73,75,109,111,125,129,146],
  [109,115,125,126,145],
  [63,65,87,89,103,105,109,111,113,115,125,127,129,141,145],
  [63,65,73,75,89,103,109,111,115,125,129,141,145],
  [50,63,65,68,87,89,93,101,133],
  [63,65,73,75,89,103,109,111,115,125,129,141],
  [2,35,42,73,75,77,80,87,93,103,105,115,117,129,142],
  [63,73,75,89,103,109,111,115,125,129,141],
  [63,73,75,103,109,111,115,125,129,141],
  [73,75,77,89,103,111,115,129,141],
  [53,75,77,80,87,99,115,117,133],
  [63,73,75,103,111,115,125,129,141],
  [65,66,69,73,75,80,83,87,89,99,103,109,115,117,125,127,129,133,145],
  [7,61,63,70,89,99,101,113,115,117,129],
  [63,65,69,73,75,87,89,103,109,115,117,125,127,129,145,149],
  [63,69,73,75,79,87,89,103,109,115,117,125,127,129,141,145,149],
  [73,79,116,129,149],
  [63,66,69,73,75,79,89,103,115,117,125,129,141,145,149],
  [63,73,75,103,115,125,129,141],
  [63,67,87,89,103,105,117,125,129,141,143],
  [63,73,75,103,125,129,141],
  [63,73,75,79,91,108,129],
  [63,73,75,129],
  [35,65,66,73,75,82,103,105,115,135,139],
  [63,65,73,75,103,109,115,117,139],
  [63,65,91,93,109,115,117,125,135],
  [35,61,65,66,70,105,115,135,139],
  [65,66,87,89,91,95,99,105,115,117,125,135,139,145],
  [65,73,75,81,82,87,89,91,105,109,115,117,123,125,135,139,146],
  [63,65,68,73,75,81,82,89,91,105,109,115,117,125,135,139],
  [63,65,73,75,89,91,105,109,115,117,123,125,139],
  [63,65,73,75,91,105,109,115,117,123,125,139],
  [35,65,66,73,75,82,105,115,133,135,139],
  [63,65,73,75,91,105,109,115,117,123,139],
  [63,65,91,93,109,115,117,125,145],
  [63,65,73,75,109,115,117,123,139],
  [100,109,115,125,145],
  [35,42,73,82,91,93,99,101,105,109,115,125,135,139,145],
  [73,75,77,89,105,109,115,117,125,139,145],
  [63,73,75,77,89,105,109,115,117,125,139],
  [63,73,75,77,105,109,115,117,125,139],
  [35,73,75,80,82,93,103,105,115,117,135,139],
  [73,75,77,90,105,115,117,135,139,141],
  [35,73,75,82,93,105,115,133,135,139],
  [63,73,75,77,105,109,115,117,139],
  [63,73,75,109,115,117,123,139],
  [35,63,65,67,93,105,109,117,125,135,139,140],
  [35,63,67,73,75,82,89,91,93,105,109,117,125,135,139,140,143,145],
  [5,45,55,63,65,67,89,91,99,109,117,145],
  [63,67,73,75,82,89,91,93,99,105,109,117,125,135,139,143,145],
  [63,67,73,75,82,89,93,99,105,109,117,125,135,139,143,145],
  [63,67,73,75,82,89,93,99,105,109,117,125,135,139,143],
  [63,73,75,82,93,105,109,117,125,135,139,143],
  [63,65,73,75,81,82,93,103,105,109,113,117,120,125,139,141],
  [63,73,75,81,82,89,93,105,109,117,125,139,141,143],
  [63,73,75,81,82,93,105,109,117,125,139,143],
  [32,73,75,79,81,82,93,103,105,109,111,121,123,124,133,135],
  [63,73,75,81,82,93,99,105,109,117,123,124,135,139,141,148],
  [63,73,75,109,117,123,139],
  [63,65,75,77,117,130,139],
  [63,65,73,75,77,82,93,103,105,113,117,135,139],
  [43,73,75,139,141],
  [63,65,73,75,77,82,93,103,105,117,139],
  [63,65,73,75,77,82,91,93,99,105,115,117,135,139],
  [63,65,73,75,77,82,93,105,117,139],
  [63,73,75,117,123,139],
  [35,75,77,80,91,93,99,103,105,115,139],
  [0,33,67,68,77,78,83,89,103,105,111,113,139],
  [2,11,42,80,113,135],
  [2,34,42,73,78,80,91,93,103,111,113,135],
  [63,65,67,68,73,75,80,83,89,91,93,99,103,105,111,115,125,135,139,143,145],
  [35,63,65,68,91,93,99,101,109,115,125,127,139,140],
  [5,34,42,63,65,75,80,91,93,99,101,105,109,135,140],
  [63,65,67,68,73,75,80,83,89,91,93,99,105,111,115,135,139,143,145],
  [35,42,80,83,85,93,103,105,115,121,124,139],
  [63,65,67,73,75,80,83,93,99,105,115,135,139,143],
  [0,43,63,67,73,75,77,78,83,100,103,105,109,113,115,139],
  [34,42,63,71,73,75,77,78,80,91,93,95,99,103,105,111,113,135],
  [63,73,75,80,83,93,105,115,135,139,143],
  [63,73,75,80,91,93,100,103,105,113,115,125,141,143],
  [63,73,75,80,93,103,105,115,125,139,141,143],
  [26,32,35,40,61,145],
  [35,63,75,80,83,87,93,99,101,105,109,115,123,125,127,139,141,145],
  [73],
  [53,63,68,85,89,91,93,105,111,144],
  [53,61,63,85,93,100,105,143],
  [35,53,61,63,65,70,91,93,101,105,113,120,139],
  [35,53,61,63,85,93,105,139,143],
  [41,61,63,93,105],
  [35,40,61,63,75,85,91,93,105,139],
  [31,35,40,61,77,78,101,111,127,129,141,145],
  [35,40,61,63,75,85,91,93,105],
  [75,79,85,93,113,140,149],
  [40,51,63,65,70,91,93,113,149],
  [15,40,61,63,75,85,91,93,111,139,146],
  [0,40,57,68,91,127],
  [0,12,40,63,65,68,91,93,113],
  [0,40,61,63,65,67,68,75,91,93,119,139],
  [0,33,67,68,75,77,83,89,105,111,113,133,139],
  [0,15,34,40,61,63,75,85,91,93,105,111,139],
  [15,34,61,63,75,85,91,93,105,129],
  [40,61,63,75,85,91,93,105],
  [61,75,79,85,93,103,105,113,146],
  [61,63,65,68,75,79,85,89,93,103,105,111,113,139],
  [61,63,65,68,75,79,85,89,93,103,105,111,113],
  [35,75,80,83,85,93,103,105,115,121,124,139],
  [61,63,75,79,85,93,103,105,113],
  [61,63,75,85,93,105],
  [66,85,93,97,105],
  [35,61,67,70,87,97,111,113,122,125,127,129,139,141,145],
  [61,65,67,70,87,93,97,105,111,113,122,125,127,129,139,141,145],
  [61,65,67,75,87,93,97,105,113,119,122,125,129,139,141],
  [61,67,75,85,93,97,105,113,125,139],
  [35,40,55,61,75,79,119,139,145],
  [61,65,67,75,85,93,97,99,105,113,119,124,135,139,141],
  [61,67,75,85,93,97,105,113,139],
  [85,93,97,105,138],
  [35,87,93,97,105,109,115,122,127,133,139],
  [61,67,93,94,97,105,109,115,139],
  [61,75,85,93,105],
  [61,63,110,139,141],
  [35,61,63,87,93,97,105,109,111,113,122,127,129,133,139,141],
  [61,63,85,87,93,97,105,109,111,113,122,127,129,133,139,141],
  [61,63,112,139,141],
  [61,63,85,87,93,97,105,109,111,113,119,122,129,139,141],
  [61,63,67,85,87,93,97,105,139],
  [55,85,99,109,111,113,119,124,139,141],
  [61,85,93,105],
  [79,81,85,87,103,105,107,109,111,113,124,127,129,135,139,141,149],
  [61,63,81,85,87,103,105,107,109,111,113,115,124,127,135,139,141],
  [61,63,70,79,81,85,87,95,105,107,111,113,124,127,129,135,139,141,149],
  [61,63,81,85,87,95,105,107,109,111,113,115,124,127,135,139,141],
  [35,61,67,87,97,109,111,113,115,122,127,129,135,139,141,143],
  [61,81,85,87,95,105,107,109,111,113,115,124,127,135,139,141],
  [63,67,141,143,144],
  [61,81,86,105,107,139,141],
  [61,81,85,105,109,113,115,121,127,139,141],
  [61,77,81,139,141,148],
  [61,65,66,77,81,85,87,99,105,111,113,115,123,127,139,141,145],
  [61,63,65,66,77,81,85,87,99,105,113,115,123,127,139,141],
  [35,61,66,71,77,78,81,99,103,105,115,135,141],
  [61,81,85,105,113,115,139,141],
  [61,81,85,105,115,139,141],
  [35,63,65,91,103,105,115,139,144],
  [0,30,61,65,66,68,87,89,91,113,127,135],
  [61,81,103,105,107,115,119,135,139],
  [61,65,67,79,81,85,91,105,107,115,119,127,135,139],
  [8,35,97,115,122,127,129,133,135,139],
  [0,57,63,68,91,127],
  [61,67,79,81,85,91,105,107,115,119,135,139],
  [61,81,85,105,115,139],
  [61,63,65,68,70,81,85,87,89,91,105,111,113,121,123,127,129],
  [61,63,65,67,81,85,87,105,115,123,127,129],
  [35,61,63,77,78,101,103,111,115,127,129,135,141,145],
  [61,63,67,77,81,85,87,91,109,113,115,123,127,129],
  [61,63,67,77,81,85,87,91,105,109,115,123,127,129],
  [61,63,67,81,85,87,105,115,123,127,129],
  [61,67,76,115,119],
  [27,77,78,83,85,87,111,113,115,123,124,127,141],
  [61,67,77,78,81,83,85,87,103,111,115,123,124,127,129,135,141,145],
  [61,67,81,85,87,105,115,123,127,129],
  [61,85,105],
  [85,87,118,123,137],
  [62,85,87,123,137],
  [61,70,85,87,89,101,113,115,117,121,123,127,129,137,145],
  [57,61,63,89,101,115,127,141,145],
  [61,63,67,70,79,85,89,99,101,103,113,115,117,123,127,129,137,141,145],
  [13,61,67,89,97,101,103,115,123,124,129,135,141,145],
  [61,69,79,85,89,103,113,115,117,121,123,127,137,141,145],
  [61,69,79,85,89,103,113,115,117,121,123,127,137,141],
  [75,80,85,89,93,97,103,109,115,117,121,122,127,129,139,141],
  [13,75,77,80,87,103,115,139,141],
  [61,69,77,85,89,110,113,115,117,121,127,141],
  [61,65,69,77,89,96,113,115,117,119,135],
  [61,65,69,70,77,81,85,87,89,97,113,115,117,122,129,135,139],
  [57,77,78,81,91,97,103,115,117,122,125,127],
  [61,65,69,77,85,87,89,97,113,115,117,122,125,127,129,135,139],
  [61,69,77,85,89,110,113,115,117,127],
  [47,85,89,97,99,101,103,124,129,135],
  [62,75,77,85,89,97,101,115,117,123,127,149],
  [61,69,77,85,89,110,115,117,127],
  [85,89,97,99,103,106,109,115,117,127,129],
  [61,65,85,89,97,103,109,115,117,127],
  [61,65,76,85,89,97,109,115,117,127],
  [61,69,85,89,110,115,117,127],
  [61,81,85,87,89,93,97,103,110,117,127],
  [61,67,69,81,89,93,94,97,103,117,127,129],
  [67,69,79,81,108],
  [28,46,48,57,61,63,70,89,101,124,127,129,133,135,141],
  [61,63,69,85,89,97,99,103,109,113,117,120,124,127,129,133,135,141],
  [13,28,85,89,93,101,109,120,124,133,135,141],
  [61,65,67,85,89,93,97,99,103,109,120,124,127,129,133,135,141],
  [61,67,69,79,81,85,89,93,97,99,103,109,117,120,124,127,129,135,141],
  [61,67,69,81,85,89,93,97,99,103,110,117,127,129],
  [61,69,81,85,89,93,97,103,110,117,127],
  [61,69,81,85,89,93,97,110,117,127],
  [61,63,70,85,89,93,101,110,113,117,127,141,143,145,149],
  [61,85,117,127],
  [61,96,117,119,135,137],
  [61,65,77,89,97,103,107,133,137,141],
  [61,79,89,94,103,117,121,133,141],
  [61,67,79,85,89,97,101,103,117,121,124,126,133,135,141],
  [47,48,85,97,99,103,111,122,124,129,135,139,141],
  [61,67,79,85,89,95,97,103,117,121,124,126,133,135,141],
  [61,79,85,89,95,97,103,117,121,124,126,133,135,141],
  [61,63,67,85,87,117,123,133,135,141],
  [47,61,63,89,99,101,103,111,129,135,141,145],
  [61,63,67,75,79,89,99,101,103,117,129,133,135,141,145],
  [47,75,80,83,85,89,99,101,103,121,124,129,135],
  [61,63,67,75,79,83,85,89,101,103,117,121,124,133,135,141],
  [61,63,67,75,79,83,85,89,103,117,121,124,133,135,141],
  [47,63,65,68,87,89,99,101,103,129,133,135],
  [61,83,85,89,117,121,126,133,141],
  [47,63,65,68,91,99,101,103,129,133,135],
  [21,61,65,91,117],
  [61,63,65,69,77,89,96,117,119,135],
  [20,61,63,65,68,91,93,101,103,111,129,133,135],
  [61,65,77,89,101,103,107,117,119,133,135],
  [61,65,100,133,135],
  [20,61,63,65,67,79,89,91,101,108,117,119,129,133,135,139],
  [20,61,63,65,79,85,89,91,97,101,108,117,119,122,129,133,135,139],
  [61,83,85,89,117,121,126,133],
  [47,61,67,77,78,81,99,101,103,111,135,141,145],
  [61,63,67,69,77,81,88,99,101,103,109,111,117,121,124,133,135,141,145],
  [61,63,69,85,88,101,111,117,121,133,135],
  [61,67,69,85,97,101,103,111,117,121,126,133,135],
  [85,91,97,99,109,111,117,121,133,135],
  [61,67,69,79,108,133],
  [61,67,69,75,85,97,101,111,117,121,126,133,135],
  [47,77,78,85,97,99,101,103,124,129,135,141],
  [83,85,97,99,101,103,111,115,117,126,133,135,143],
  [61,69,83,85,88,101,111,117,121,126,133,135],
  [61,69,83,85,88,111,117,121,126,133,135],
  [61,69,85,87,107,123,133,137],
  [20,61,65,66,77,85,87,91,97,99,111,115,117,122,133,137,139,141],
  [20,61,65,77,87,91,111,114,117,129,137,139,141],
  [61,65,69,77,79,85,99,101,107,108,111,117,133,141],
  [20,31,63,65,70,77,78,91,93,101,111,129,141],
  [61,65,69,77,78,101,107,111,117,133,141],
  [61,65,69,77,85,101,107,108,111,117,133,141],
  [47,77,78,81,97,99,103,122,125,141],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[680]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 135 := by decide +kernel

def hints0 : List (List ℕ) := [
  [101,99,57,104,58,84,53,109,51],
  [135,101,96,55,81,52,110,51],
  [82,81,52,108,53,86,47,114,46],
  [104,102,59,87,57,99,56,106,54],
  [138,58,85,46,116,45,89,88,59,103,57,99,56,106,54],
  [89,88,59,103,57,99,56,106,54],
  [86,84,58,104,57,99,54,106,56,89,46,116,45],
  [41,67,40,64,13,63,28,68,38,7,60,22,65,117,34],
  [142,62,26,66,11,61,38,68,28,63,23,60,13,7,64,118,33],
  [56,105,143,4,64,43,68,28,63,3],
  [28,63,23,13,67,41,62,26,66,11,3,118,34,65,119,19],
  [113,112,50,49,144,87,59,103,57,99,54,107,106,145,68,43,64,38,61,11,66,29,65,34,26,62,41,117,4],
  [107,105,56,87,59,103,57,99,54],
  [53,108,52,81,146,55,98,48],
  [28,63,23,60,8,67,41,62,26,66,11,118,3],
  [148,92,50,112,111,49,48,98,55,81,52,108,35,149,68,43,64,14,66,26,62,41,67,8,60,22,65,37,117,4],
  [13,67,44,65,41,62,26,22,19,119,3],
  [28,68,38,61,18,11,66,26,62,41,67,8,60,22,65,120,34],
  [58,84,150,95,49,113,111,50,92,53,108,48,98,55,81,152,63,13,67,41,62,26,66,11,61,37,65,22,19,119,3],
  [67,8,60,23,68,43,64,38,14,4,117,34,65,121,19]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 135 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 135) : Known a db 155 :=
  extend proof0 h

def hints20 : List (List ℕ) := [
  [138,147,153,97,96,55,81,48,113,112,50,92,49,95,52,108,53,84,154,41,62,26,66,25,63,14,64,43,68,33,23,60,8,3,119,118,19,65,44,103,57,99,54,106,56,87,10],
  [28,25,120,18],
  [118,67,44,65,29,66,11],
  [55,81,52,108,53,84,58,104,102,57,99,54,106,156,63,3,157,8,60,23,68,38,117,61,44,65,29,66,11],
  [43,68,40,23,60,8,67,44,65,122,19],
  [155,91,90,50,112,111,49,95,48,98,97,35,158,107,54,99,57,104,103,59,87,58,84,53,108,52,81,159,64,7,60,23,68,38,61,22,65,44,67,13,63,18,120,26,66,11],
  [44,65,41,29,66,19,14,64,33,122,38,61,11],
  [55,81,52,108,53,84,58,104,102,57,99,54,106,56,87,161,67,8,60,23,68,38,61,11,66,29,65,34,156,63,10],
  [44,65,41,29,66,22,19,119,11,61,38,122,33,64,4],
  [94,93,49,113,111,50,92,91,48,98,97,162,107,105,54,99,57,104,103,58,84,53,108,163,67,13,63,18,8,60,23,68,43,64,38,61,11,121,4],
  [148,95,53,108,49,113,111,50,48,98,152,63,55,81,20,13,67,41,62,26,66,11,61,38,122,37,65,33,64,22,119,4],
  [43,68,149,33],
  [147,138,58,84,165,92,50,112,111,49,95,48,98,55,81,52,108,166,64,14,66,26,62,41,67,8,60,22,65,37,34,117,4],
  [158,55,81,52,108,53,84,58,104,57,99,54,106,34,65,33,64,29,66,14],
  [34,65,33,64,22,60,7],
  [167,91,90,50,112,111,49,95,48,98,168,107,54,99,57,104,103,59,87,58,84,53,108,52,81,169,159,64,7,60,23,68,38,61,22,65,44,67,13,63,18,120,26,66,11],
  [164,160,70,69,170,97,96,48,113,112,50,92,91,147,138,55,81,49,95,52,108,154,53,84,41,62,26,66,25,63,14,64,43,68,33,23,60,8,5,119,118,19,65,44,103,57,99,54,106,56,87,10],
  [109,108,52,83,81,55,98,48,112,50,119,47,115,45,73,51,101,54,106,29],
  [169,89,22,172,53,92,50,112,48,98,55,82,81,52,110,47,115,45,73,51,101,54,106,29,66,14],
  [113,112,50,49,94,59,88,87,56,106,54,101,7,121,14,109,108,52,83,51,73,47,115,45]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof20 : verify db 155 hints20 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply20 (a : ℕ → Bool) (h : Known a db 155) : Known a db 175 :=
  extend proof20 h

def hints40 : List (List ℕ) := [
  [173,84,58,102,174,48,98,55,82,81,52,110,108,47,115,14,66,29,106,54,101,51,73,45,89,88,59,94,49,111,50,121,7],
  [175,107,105,56,89,54,101,29,66,14,109,108,52,83,51,73,47,115,45],
  [121,66,26,62,41,67,8],
  [55,82,47,115,28,63,13,67,41,62,26,119,22,84,58,102,59,88,87,56,106,54,101,51,73,45],
  [34,65,33,64,19,4,176,95,93,49,113,111,50,92,48,98,177,14,109,108,11,61,38,68,178,105,56,87,59,102,58,84,29,119,22],
  [52,81,55,98,48,113,112,50,92,49,94,145,68,38,61,11,66,26,62,41,117,40,64,4],
  [28,68,43,102,59,94,49,113,111,50,92,53,84,156,48],
  [94,166,102,59],
  [88,87,56,106,54,101,51,73,45],
  [19,65,37,61,18,63,10],
  [112,111,49,94,149,48,120,26],
  [55,82,81,47,115,183,184,185,50,92,53,84,58,102,59,94,49,113,48,156,63,10,61,38,122,68,41,67,23,60,8],
  [186,98,48,113,112,50,92,53,84,58,102,49,94,59,183,115,87,47,82,26,62,41,40,64,7,60,23,68,38,117,4],
  [55,82,81,47,115,183,184,182,49,113,111,50,92,48,38,122,68,41,67,23,60,8],
  [180,110,108,187,66,14,64,11,61,188,98,48,113,112,50,92,53,84,58,102,49,94,59,183,115,47,83,38,68,37,65,28,63,23,19,119,3],
  [110,109,53,84,156,63,13],
  [190,183,59,102,58,84,152,63,53,108,13],
  [189,95,93,49,113,111,50,92,48,98,55,82,81,47,115,191,67,41,62,26,66,11,61,38,122,184,183,109,53,84,58,102,44,65,19],
  [113,112,50,92,49,95,94,59,102,58,84,53,109,108,52,83,51,73,47,115,45],
  [109,108,52,83,51,73,47,115,45]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof40 : verify db 175 hints40 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply40 (a : ℕ → Bool) (h : Known a db 175) : Known a db 195 :=
  extend proof40 h

def hints60 : List (List ℕ) := [
  [53,84,58,102,161,67,8,60,23,68,38,61,10,63,25,120,18],
  [120,62,41,67,23,60,8],
  [83,184,82,196,26,66,14,64,43,122,40],
  [13,67,41,62,26,66,11,118,3],
  [194,195,92,50,111,49,94,59,102,197,47,115,45,73,51,110,52,81,198,63,18,196,26,66,14,64,43,122,40],
  [29,65,37,61,26,62,40,64,11,177,4],
  [179,192,107,105,56,89,87,54,101,193,48,98,199,95,93,59,102,58,84,49,111,50,92,53,109,51,73,45,115,47,83,184,82,200,66,11,61,38,122,41,67,37,65,22,60,8],
  [53,84,58,102,59,88,14,66,29,106,105,55,82,81,54,101,52,110,51,73,47,115,45],
  [34,65,33,64,202,108,52,81,55,107,54,101,194,89,169,88,84,59,102,58],
  [156,63,55,82,47,115,45,73,51,101,54,106,29,65,44,37,117,3],
  [202,65,44,37,117,4],
  [204,107,54,101,51,73,45,115,47,82,40,62,26],
  [52,110,205,64,206,66,11,61,38,68,37,65,23,60,19,122,40,82,47,115,45,73,51,101,54,107,156,106,63,8,157,3],
  [29,65,44,67,26,13,63,18,120,23,60,8],
  [53,84,58,102,59,88,207,83,81,55,107,105,54,101,47,115,45,73,51,110,208,66,14,64,40,62,25,63,13,67,44,65,19,122,38,61,11],
  [62,40,64,7,60,23,120,68,38,61,18,63,10],
  [201,91,90,50,112,111,49,95,94,48,98,203,209,108,52,81,55,107,54,101,194,89,88,210,26,66,11,61,38,68,23,60,8,118,7,64,40,122,18,63,3],
  [108,52,81,55,107,105,56,89,194,101,54],
  [34,65,33,64,14,66,29,105,55,82,81,52,110,47,115,183,59,102,154,41,62,26],
  [184,59,102,154,41,62,26,66,25,63,14,64,43,68,23,119,3]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof60 : verify db 195 hints60 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply60 (a : ℕ → Bool) (h : Known a db 195) : Known a db 215 :=
  extend proof60 h

def hints80 : List (List ℕ) := [
  [52,110,214,183,115,87,56,105,55,82,47],
  [171,79,211,97,96,48,113,112,50,92,91,49,95,94,212,53,84,213,215,83,81,55,107,105,56,89,87,59,102,154,54,101,47,115,45,73,51,110,41,62,25,63,13,10,118,3],
  [107,105,54,101,51,73,45,89,88,59,102,58,97,56,91,50,112,48],
  [115,183,114,59,102,58,85,46],
  [141,73,58,104,57,100,51],
  [14,66,4,121,8,67,44,65,29,106,54,136,73,45,89,7],
  [45,89,56,106,54,99,57,104,43,68,28,63,23,60,10,61,37,8,67,41,30,123,17,71,15,119,5],
  [64,221,73,136,54,51,100,57,104,43,68,28,63,23,60,10,61,36,8,124,6],
  [183,184,219,97,48,112,50,222,220,103,57,100,99,54,106,56,89,51,73,45],
  [29,65,37,61,15,10,63,28,68,31,125,25],
  [55,137,79,223,91,50,112,48,97,58,104,57,100,99,54,106,51,73,45,88,184,224,66,14,64,33,11,61,38,122,68,39,23,60,8,124,6],
  [29,65,44,67,37,61,15,10,63,25,125,31,68,23,60,8],
  [53,86,84,46,116,225,107,105,54,101,99,51,73,45,89,88,184,56,91,50,112,48,97,58,104,102,57,79,137,226,66,14,64,40,33,122,38,61,11],
  [44,37,61,10,63,156,35,70,33,25,62,39,126,12],
  [45,116,115,47,79,219,57,99,54,106,46,228,65,29,66,22,60,14,64,33,11,8,67,41,122,31,6,124,42,70,127,2],
  [28,68,31,25,125,62,41,67,22,60,8],
  [230,63,10,61,37,65,22,60,8,67,41,123,30],
  [58,104,102,229,89,56,106,54,99,57,79,47,114,46,86,231,16,68,31,15,66,14,11,127,0],
  [11,66,15,10,63,28,68,43,64,31,9,7,60,22,125,128,24],
  [232,85,84,46,116,114,47,79,45,89,56,106,54,99,57,104,233,61,37,65,22,60,8,67,41,30,123,17,69,35,122,43,64,15,66,14]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof80 : verify db 215 hints80 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply80 (a : ℕ → Bool) (h : Known a db 215) : Known a db 235 :=
  extend proof80 h

def hints100 : List (List ℕ) := [
  [58,104,102,228,65,57,79,47,114,46,86,29,66,22,60,14,11,61,36,8,124,6],
  [11,66,29,65,44,10,63,28,68,43,9,128,126,39,62,24],
  [55,82,234,73,51,101,100,54,106,235,85,84,46,114,47,79,57,104,103,236,61,37,65,29,66,22,60,14,64,43,33,122,41,67,8],
  [11,66,29,65,44,67,37,10,63,25,196,62,40,35,70,8,60,23,68,31,129,2],
  [184,237,107,105,56,89,54,101,99,51,73,45,116,115,46,85,58,104,102,57,79,47,82,238,61,37,65,29,66,14,64,40,33,122,31,127,0],
  [52,110,108,227,92,90,50,112,48,97,239,183,116,115,87,56,106,105,55,82,54,99,47,79,57,104,58,85,46],
  [65,44,67,13,63,25,62,39,18,196,35,69,27,8,60,130,23],
  [212,56,89,53,92,50,112,48,45,73,51,110,241,29,66,19,14,64,40,33,122,31,11,127,0],
  [29,65,44,67,15,13,63,25,125,31,68,23,60,8],
  [58,104,102,57,79,47,115,114,46,86,242,90,53,194,109,108,89,51,73,243,66,11,61,38,68,23,60,16,8,67,44,30,123,40,64,7],
  [60,23,68,38,61,31,10,63,25,62,40,64,18,4,121,14,109,51,73,45,116,46,129,0],
  [45,116,115,47,79,57,103,46,44,65,30,29,66,19,119,4,127,0],
  [244,97,48,112,50,92,91,56,89,245,8,67,41,62,25,63,10,61,38,68,23,246,73,51,109,53,86,46,114,47,79,57,103,44,36,131,24],
  [11,66,29,65,44,67,13,63,18,9,128,27,69,35,196,24],
  [65,44,67,13,63,18,8,60,23,130,27,69,35,196,24],
  [51,110,109,53,92,90,50,112,48,97,248,61,36,249,29,66,14,64,159,33],
  [27,69,35,210,24],
  [11,66,29,65,44,67,13,128,9],
  [247,85,84,46,116,114,47,79,57,104,103,250,73,45,89,56,91,90,53,108,50,112,48,97,251,252,61,38,68,23,60,7,64,159,33],
  [240,83,81,55,107,105,54,101,99,253,88,87,56,91,90,50,112,48,97,244,85,84,53,194,79,135,73,46,116,45]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof100 : verify db 235 hints100 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply100 (a : ℕ → Bool) (h : Known a db 235) : Known a db 255 :=
  extend proof100 h

def hints120 : List (List ℕ) := [
  [99,57,104,103,59,88,87,58,85,56,90,135,73,46,116,45],
  [11,66,29,65,44,67,26,62,39,9,126,33,190,156,63,51,73,45,116,46,86,53,108,13],
  [45,116,46,86,53,108,22,60,13,67,30,127,7],
  [58,104,57,100,256,61,38,68,37,65,29,66,28,63,0,257,73,51,109,36,131,21,60,14,64,33,190,124,6],
  [252,24,62,39,11,66,29,65,44,67,13,63,28,68,43,126,18,120,35,70,12],
  [59,88,87,56,90,258,85,84,53,109,108,46,116,45,73,51,100,57,104,259,61,38,68,37,65,36,28,63,22,60,13,7,124,6],
  [110,109,53,90,41,126,67,43,68,28,63,13],
  [11,66,29,26,62,39,9,261,51,73,139,90,53,108,45,15,125,31,68,30,67,28,63,13],
  [51,109,36,124,14],
  [255,54,107,55,81,260,103,102,58,85,84,57,100,46,116,262,61,37,65,29,66,22,60,19,8,6,263,73,139,90,45,89,38,7,124,64,39,122,33],
  [116,115,47,83,82,46,86,53,108,40,37,129,31,68,16,132,13],
  [88,87,56,90,265,45,73,51,110,109,53,86,46,114,47,21,130,16,132,13],
  [8,60,1,266,59,102,58,85,46,114,47,83,184,10,132,17,69,35,120,16],
  [11,66,29,65,26,62,39,267,67,44,102,58,85,84,46,116,114,47,83,41,90,53,109,51,73,45,88,184,30,125,17,69,35,120,16],
  [86,84,58,102,59,88,87,56,90,46,116,114,47,83,82,55,217,45,73,38,37,36,131,21],
  [269,22,65,37,83,81,55,47,115,114,46,85,217,109,58,102,59,87,56,90,53],
  [44,102,58,85,46,114,47,83,37],
  [88,87,56,90,38,7,64,33,122,40,82,47,115,114,46,86,85,53,109,217,156,63,257,73,51],
  [53,109,51,73,45,89,38,68,30,16,123,40,64,7],
  [268,61,270,60,8,67,271,65,29,66,19,0,272,59,102,58,85,84,46,116,114,47,82,273,90,56,89,45,73,51,109,41,14,64,43,122,33]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof120 : verify db 255 hints120 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply120 (a : ℕ → Bool) (h : Known a db 255) : Known a db 275 :=
  extend proof120 h

def hints140 : List (List ℕ) := [
  [67,13,63,156,35,70,33,25,62,39,126,12],
  [264,79,274,101,54,107,55,82,47,115,114,46,86,85,58,102,59,88,87,56,90,53,109,108,45,73,275,44,65,29,66,22,60,11,61,38,68,36,28,63,13,7,124,6],
  [104,102,59,88,57,79,47,115,45],
  [277,58,85,46,116,114,47,79,57,103,59,88,45],
  [13,63,156,35,69,28,27,25,62,39,130,22,60,8],
  [58,104,102,57,79,47,114,46,86,53,90,279,67,44,65,41,62,26,66,19,14,64,33,122,31,11,127,0],
  [13,63,28,68,43,64,18,14,66,26,120,62,39,35,69,27,130,22,60,8],
  [50,112,48,97,276,106,105,55,82,54,101,99,278,73,51,110,109,280,85,84,53,90,46,114,47,79,138,57,103,281,67,44,65,41,62,26,66,19,14,64,43,122,33],
  [183,116,87,56,105,55,81,46,37,28,68,43,64,31,129,4,177,0],
  [116,217,114,55,82,47,79,140,57,100,51,73,45],
  [55,81,37,61,28,68,43,31,129,1,79,57,99,54,126,9],
  [217,147,79,265,1],
  [115,183,114,59,103,102,285,46],
  [13,63,25,62,41,39,18,8,60,22,65,286,55,82,287,47,79,138,283,59,103,285,284,46],
  [44,103,37,61,10,183,115,87,56,106,54,99,57,79,47],
  [284,116,183,103,59],
  [217,183,59,102,58,97,55,82,81,289,184,65,22,119,10,5,70,32,127,4],
  [82,81,289],
  [292,55,147,105,79,56,87,47,83,37,61,10],
  [47,79,138,58,97,24,5,70,32,127,10,87,56,106,54,99,133,57]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof140 : verify db 275 hints140 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply140 (a : ℕ → Bool) (h : Known a db 275) : Known a db 295 :=
  extend proof140 h

def hints160 : List (List ℕ) := [
  [290,46,86,53,108,288,67,41,62,26,66,25,63,0,291,115,293,65,22,60,19,119,6,4,294,82,55,107,105,56,87,54,101,51,73,30,127,10],
  [140,57,100,51,73,45],
  [295,85,46,116,183,114,59,103,296,79,47,82,55,107,105,56,89,54,101,51,73,45],
  [10,63,28,68,43,25,62,41,39,126,9],
  [147,140,57,99,55,81,54,45,73,298,61,38,68,37,36,131,28,63,24,62,41,67,13],
  [26,66,25,63,14,64,43,10,61,37,36,131,27,71,21,119,5],
  [59,103,102,58,97,299,79,47,83,184,82,55,107,105,56,89,45,73,300,62,40,64,14,177,4],
  [44,67,37,61,13,63,28,68,43,64,14,9,128,21,60,8],
  [26,66,25,24,133,14,64,43,131,36,61,9],
  [254,93,282,92,91,297,110,109,53,86,84,46,116,114,301,88,87,56,106,105,55,82,81,54,99,47,79,138,57,103,45,73,302,303,62,41,67,13,63,28,68,43,64,38,61,14,9,128,21,60,8],
  [44,67,37,61,13,63,25,62,40,64,18,11,7,121,4],
  [58,102,59,183,116,88,87,56,106,54,101,99,51,73,278,83,82,46,86,53,108,305,65,22,60,7,64,40,62,26,66,25,63,11,257,0],
  [66,26,62,41,40,64,39,4,121,7,89,45,73,51,101,54,126,6],
  [7,89,45,73,51,101,54,106,29,119,4],
  [124,107,28,63,13],
  [218,306,85,84,53,108,46,116,183,59,103,296,79,47,83,184,82,307,11,61,38,68,37,65,22,60,6,308,64,40,62,26,119,5,70,42,309,54,101,273,67,51,73,45,89,56,105,28,63,13],
  [183,45,89,10,61,38,68,23,60,7],
  [116,115,47,83,52,108,53,86,46],
  [311,63,45,89,56,105,28,68,38,61,18,11,121,7],
  [101,99,51,73,313,312,116,79,57,104,58,85,46]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof160 : verify db 295 hints160 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply160 (a : ℕ → Bool) (h : Known a db 295) : Known a db 315 :=
  extend proof160 h

def hints180 : List (List ℕ) := [
  [271,67,37,83,47,114,46,86,53,108,13],
  [308,19],
  [10,61,38,68,23,60,316,65,315,79,57,104,103,58,84,53,108,44,67,13],
  [58,104,102,57,79,137,44,25,62,40,126,39],
  [313,73,51,100,317,63,28,68,38,61,18,11,121,66,29,65,6,318,85,84,53,108,52,83,46,114,47,79,57,104,103,236],
  [29,22,119,19],
  [4,314,54,107,106,56,89,87,319,312,116,79,46,86,85,58,104,102,57,100,53,108,52,81,245,6,320,65,44,67,13,63,25,62,40,126,39],
  [100,99,54,106,56,89,51,73,45],
  [13,108,53,86,46,114,47,134,1],
  [45,123,30],
  [58,104,57,79,315,137,40,62,25,16,323,67,324,73,51,101,54,124,36],
  [107,105,56,89,246,73,135,54],
  [10,61,38,68,23,60,6,325,85,84,53,108,52,83,81,46,114,47,79,57,103,40,62,24,13,67,44,65,326,28,133,29,106,54,136,73,324,15],
  [137,40,62,25,85,84,53,108,52,83,47,114,46],
  [183,322,327,63,328,79,57,104,43,68,28,107,105,56,89,54,135,73,45],
  [310,93,321,64,329,312,116,79,46,86,85,58,104,102,57,100,99,54,106,56,89,87,53,108,52,81,245,40,62,25,63,13,67,44,65,320,29,66,11,61,38,68,6,309,42,70,5],
  [14,7,121,4],
  [83,82,52,93,59,88,87,305,65,56,106,45,73,19,331,64,40,62,26,66,11,61,38,36,131,27,71,21,119,5],
  [67,13,63,25,62,40,126,39],
  [216,77,304,98,96,48,112,50,92,91,330,110,109,53,86,84,58,104,102,46,116,114,332,47,79,141,138,93,73,135,57,100,54,106,56,89,87,52,81,245,6,333,44,65,41,62,29,66,25,63,13,263,61,11]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof180 : verify db 315 hints180 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply180 (a : ℕ → Bool) (h : Known a db 315) : Known a db 335 :=
  extend proof180 h

def hints200 : List (List ℕ) := [
  [38,68,23,60,16,8,67,44,324,273,86,46,114,47,83,226,66,52,108,40,64,14],
  [129,86,22,65,44,67,1],
  [58,97,96,48,113,49,77,137,55,105,335,61,10,63,328,64,7,60,23,68,31,336,46,114,47,83,226,66,52,108,14],
  [54,101,99,57,104,103,51,73,45,89,88,59,94,93,337,85,84,53,108,52,83,81,47,114,46,77,49,113,48,98,212,97,91,251,55,105,252,61,38,68,23,60,8,67,273,44],
  [83,82,55,96,58,104,102,57,100,52,93,59,88,51,73,45],
  [28,68,38,61,31,25,11,66,29,125,15],
  [55,96,58,104,102,57,100,340,63,13,67,44,65,29,66,22,60,273,61,11],
  [38,68,37,65,28,63,22,60,16,323,67,30,10,127,7],
  [45,89,88,341,137,93,81,224,66,59,102,0,342,61,10,63,28,68,43,129,31],
  [38,68,37,65,36,22,60,7,309,6],
  [43,64,31,336,60,7],
  [339,47,114,46,86,343,73,51,100,57,104,103,58,96,55,137,93,81,59,87,344,61,9,345,68,28,63,13,67,44,65,29,133,24,62,39,309,22,60,7],
  [346,108,53,86,46,114,47,83,82,55,96,58,104,102,57,100,51,73,45,340,88,224,66,63,59,93,14,64,40,11,61,315,38,68,23,16,324,67,323],
  [94,93,52,81,55,98,49,113,48],
  [348,59,102,58,97,96,55,81,52,95,49,113,48],
  [98,96,58,102,59,94,49,113,48],
  [8,67,324,39,124,6],
  [45,88,349,108,350,55,81,37,65,29,66,14,351,60,23,95,93,59,102,58,97,49,113,48],
  [38,68,28,63,16,3,352,73,51,100,57,104,58,97,96,55,81,48,113,49,95,52,108,37,65,36,29,66,23,60,14,64,33,8,124,118,9],
  [349,88,45,73,51,100,57,104,58,97,96,55,81,52,95,49,113,48]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof200 : verify db 335 hints200 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply200 (a : ℕ → Bool) (h : Known a db 335) : Known a db 355 :=
  extend proof200 h

def hints220 : List (List ℕ) := [
  [126,64,30,14,66,29,125,15],
  [45,88,10,63,28,68,25,62,39,355,43,102,59,94,49,113,48,156,33],
  [29,65,44,67,26,62,39,126,43,68,23,60,8],
  [347,77,353,61,9,354,108,356,73,51,100,57,104,103,58,97,96,48,113,49,95,94,357,66,14,64,43,68,28,133,24,62,39,124,23,60,8],
  [348,93,77,52,83,47,114,46],
  [23,68,43,38,61,22,11,66,26,62,39,15,125,32,70,30,126,12],
  [52,83,81,55,98,96,48,113,47,114,46,77,169,49,360,60,7,64,43,68,40,62,28,63,26,66,13,11,118,6,309,42,70,5],
  [315,77,49,113,48,98,55,81,37],
  [28,63,16,13,67,10,61,362,65,22,60,273,82,47,114,46,77,49,113,48,98,351,7],
  [363,68,38,61,262,77,169,49,113,48,98,55,82,11,66,29,26,120,20,69,32,125,15],
  [45,89,88,59,103,102,57,100,361,95,364,97,96,55,82,48,113,49,77,47,114,46],
  [82,81,344,61,259,52,95,48,113,49,77,47,114,46],
  [252,24,62,40,39,11,66,29,65,44,126,9],
  [366,55,98,48,113,367,61,344,83,47,114,46,77,49,95,38,68,36,23,60,7,309,6],
  [338,107,106,358,85,84,53,108,359,365,73,51,100,57,104,103,59,183,91,87,368,97,96,55,82,81,52,95,48,113,49,77,47,114,46],
  [11,66,29,65,44,333,9],
  [370,61,38,68,36,28,63,13,67,44,131,65,29,66,24,62,40,64,14],
  [44,67,190,34],
  [58,104,102,57,100,99,54,107,359,106,59,88,45,73,371,82,81,52,95,47,114,46,77,49,113,48,372,65,29,66,14,64,33,190,11,61,263,38,36,131,21,60,6],
  [82,81,52,95,49,77,47,114,46]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof220 : verify db 355 hints220 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply220 (a : ℕ → Bool) (h : Known a db 355) : Known a db 375 :=
  extend proof220 h

def hints240 : List (List ℕ) := [
  [303,65,62,40,64,29,66,14],
  [95,94,59,88,45,73,375,44,67,13,63,25,62,40,64,39,14,66,29,8,60,23,130,21],
  [369,110,109,53,86,84,373,97,96,48,113,374,55,107,105,54,99,57,104,103,376,49,77,46,114,47,83,52,93,59,88,45,73,375,44,67,37,61,13,63,25,62,40,64,14,9,128,21,60,8],
  [44,67,37,61,252,27,71,24,13,63,18,120,16,8,132,2],
  [54,255,99,77,57,104,58,84,169,53,109,49,113,48,98,378,65,29,66,22,60,11,61,38,7,64,40,122,62,24,20,71,18,133,12],
  [59,88,87,379,107,55,98,48,113,49,77,46,86,85,370,61,344,73,58,104,38,68,37,65,28,63,257,22,60,7,6,309,42,70,2],
  [380,103,102,58,85,57,99,54,107,55,98,48,113,49,77,46],
  [44,67,13,63,25,62,8,265,1],
  [381,97,96,55,107,54,99,57,103,59,87,48,113,49,77,46,86,85,382,65,29,22,60,7,64,40,62,25,24,133,6],
  [52,95,93,383,106,105,55,98,96,54,99,57,104,58,85,48,113,49,77,46],
  [44,37,61,11,66,26,62,40,39,126,9],
  [58,104,102,57,99,54,107,55,98,48,113,49,95,94,385,65,29,66,14,64,40,62,33,25,63,11,61,38,68,23,16,134,3,157,1],
  [44,67,37,61,34,117,9,8,60,23,68,43,64,14,5,71,27,128,3],
  [386,97,96,55,107,54,99,57,104,103,48,113,49,95,387,65,29,66,14,64,43,68,40,62,25,24,133,23,60,6],
  [377,116,115,47,83,82,384,108,53,86,84,46,77,388,106,105,55,96,58,104,57,99,54],
  [37,61,34,11,10,63,18,196,24,128,9],
  [55,147,105,94,93,212,56,89,87,52,110,51,73,45,116,46,77,49,113,48,390,65,29,66,14,64,43,40,62,33,122,24,20,71,18,133,12],
  [44,37,117,61,11,9,5,71,27,128,3],
  [49,94,147,59,87,169,392,65,22,60,7,64,43,68,40,62,28,26,24,133,6],
  [255,93,56,89,52,110,51,73,45]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof240 : verify db 375 hints240 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply240 (a : ℕ → Bool) (h : Known a db 375) : Known a db 395 :=
  extend proof240 h

def hints260 : List (List ℕ) := [
  [359,139,73,59,87,26,62,40,64,13,128,21,60,7],
  [44,67,37,61,11,66,9,395,110,183,51,73,45,89,233],
  [59,87,7,64,43,68,40,62,28,26,133,24],
  [391,98,48,113,393,77,46,116,114,47,394,105,396,65,22,60,6,397,359,110,51,73,45,89,7,64,43,68,40,28,16,324,134,67,1],
  [55,98,48,113,49,95,94,140,194,59,183,110,87,169,198,63,45,73,28,68,43,64,14,66,26,62,39,7,60,22,130,21],
  [58,85,84,398,83,47,115,114,46,77,399,147,105,94,93,56,89,194,49,113,48,98,45,73,51,110,248,61,36,249,29,66,14,64,43,40,62,33,122,24,131,44,67,18,63,13],
  [44,67,37,61,10,63,25,62,40,8,60,336,31,68,23],
  [52,110,51,73,45,116,46,86,85,401,65,29,66,22,60,14,64,40,62,25,24,133,6],
  [13,63,25,62,40,64,39,14,66,29,8,60,23,130,21],
  [400,97,96,55,147,105,94,93,212,56,89,87,48,113,49,77,402,83,47,115,114,46,85,45,73,51,110,403,67,44,65,41,62,29,66,25,63,24,14,64,43,131,36,61,10],
  [374,113,52,93,147,140,59,183,109,48,98,281,67,45,73,302,41,62,26,66,24,14,64,43,131,36,61,11],
  [58,85,84,46,77,405,110,183,108,59,94,93,51,73,49,113,48,98,390,65,22,60,8,67,41,324,16,68,43,64,15,66,14],
  [374,86,85,52,93,147,140,59,183,109,45,73,302,303,65,62,41,67,22,60,8],
  [54,101,99,57,104,103,404,82,81,47,115,114,406,97,96,48,113,407,110,183,108,59,94,51,73,49,77,46,86,85,45,89,56,105,231,16,68,43,64,15,66,14],
  [63,10,61,37,65,29,66,22,14,0,134,127,31,68,16],
  [41,40,64,39,126,14,66,29,65,37,61,9],
  [10,63,25,85,46,116,322,57,104,236],
  [322,116,115,100,51,73,141,47,46,409,127,31,68,28],
  [52,110,108,410,62,411,61,37,65,29,66,14,64,0,412,57,104,58,85,46,114,47,43,68,28,23,134,16],
  [65,271,333,67,13,63,28,130,21,60,6]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof260 : verify db 395 hints260 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply260 (a : ℕ → Bool) (h : Known a db 395) : Known a db 415 :=
  extend proof260 h

def hints280 : List (List ℕ) := [
  [59,94,93,49,77,413,83,47,115,114,46,86,85,58,104,57,322,110,370,109,100,61,45,73,36,414,29,66,22,60,14,64,40,62,25,63,13,263,6],
  [46,116,322,110,359,262,139,109,410,73,62,61,37,65,36,29,66,24,131,43,64,14],
  [416,77,49,95,194,410,94,62,52,110,322,115,47,26,66,14,64,43,68,33,28,63,23,16,134,11,3,118,1],
  [29,65,34,198,63,28,26,62,39,261,130,21,60,6],
  [55,98,96,48,113,415,103,102,58,85,84,57,100,417,83,47,115,322,114,110,359,109,46,77,49,45,73,418,66,14,64,43,68,33,198,63,28],
  [29,65,34,26,62,41,67,13,63,28,120,18],
  [52,95,93,138,59,103,296,109,58,85,374,113,48,46,77,420,66,14,64,43,68,33,28,63,13,67,41,122,62,24,20,69,42,131,37,61,11],
  [421,110,322,108,57,104,103,236,61,59,94,93,58,85,84,46,77,49,113,48,98,390,65,36,29,66,22,60,14,64,43,33,8,124,67,41,122,20,71,12],
  [374,85,52,93,138,298,61,59,103,296,109,37,65,36,29,66,14,64,43,131,68,28,63,24,62,41,67,13],
  [334,80,78,389,92,90,408,107,106,56,89,87,419,82,81,47,115,114,45,73,422,97,96,48,113,423,110,322,108,57,104,103,59,94,49,77,46,86,85,298,61,37,65,36,29,66,22,60,14,8,124,6],
  [89,87,349,85,59,103,57,100,51,73,46,116,45],
  [83,82,55,98,52,95,49,113,48],
  [52,95,49,113,111,50,92,48,98,97,152,63,151,103,57,100,51,73,45,88,184,13,67,41,122,62,38,61,26,66,11],
  [116,354,114,84,169,47,80,427,81,55,98,96,180,95,49,113,48],
  [113,111,50,48,156,97,63,151,102,58],
  [425,428,46,86,169,85,354,115,47,80,429,49,95,180,96,55,81,52],
  [169,429,156,80,63,47,115,114,46,45,73,13,67,44,41,62,26,66,24,14,11,61,36,131,31,127,0],
  [113,111,48,97,58,102,431,86,46,114,47,80,50,92,372,65,19,331,64,33,190,67,41,122,62,38,61,26,66,11],
  [169,198,180,80,63,47,115,114,46,45,73,28,68,31,25,62,40,64,7,60,336,36,22,130,21],
  [349,88,87,432,49,95,52,81,55,98,96,58,102,48,112,433,86,46,114,47,80,180,50,34,65,33,64,331,19]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof280 : verify db 415 hints280 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply280 (a : ℕ → Bool) (h : Known a db 415) : Known a db 435 :=
  extend proof280 h

def hints300 : List (List ℕ) := [
  [112,111,49,95,52,81,55,98,48],
  [79,78,50,92,47,114,46,86,85,349,87,169,429,49,95,180,137,96,55],
  [436,430,109,434,85,84,53,92,50,80,47,114,46],
  [348,426,435,437,91,90,50,80,78,47,115,114,46,86,85,354,109,53],
  [116,114,47,82,55,350,96,88,58,104,57,100,51,73,45],
  [104,102,59,88,57,100,51,73,45],
  [59,103,57,100,51,73,45,231,16,68,43,64,15,66,14],
  [440,58,97,96,55,81,48,113,49,95,441,88,87,169,56,106,45,73,51,100,57,103,387,65,22,60,8,67,41,62,26,25,63,24,133,9,118,3],
  [64,7,60,23,68,31,336,37,65,22],
  [439,46,442,115,47,83,82,55,350,98,96,87,169,58,102,48,113,49,95,443,40,62,26,66,25,63,14,11,61,37,65,22,3,118,1,134,127,31,68,16],
  [185,26,62,41,117,37,65,19],
  [53,92,444,80,50,112,111,49,95,48,98,97,58,102,59,87,169,156,63,55,81,3,445,66,11,118,61,37,65,22,60,8],
  [446,86,46,439,116,440,80,58,97,96,55,81,48,113,112,50,92,49,95,214,154,88,87,56,106,45,73,51,100,57,103,387,65,41,62,26,25,63,19,331,64,43,68,23,119,3],
  [53,92,50,112,111,49,95,48,98,97,58,102,59,87,169,156,63,55,81,3,445,66,11,118,61,37,65,22,60,8],
  [44,37,61,34,117,11,66,26,62,40,64,4],
  [447,79,78,448,86,46,114,47,83,82,55,350,98,96,87,58,102,48,113,112,50,92,49,95,449,65,19,331,64,328,63,40,62,26,66,11,61,38,68,23,119,3],
  [59,88,87,169,56,106,45,73,51,100,57,392,65,22,60,397,12,71,17,9,7,64,43,68,28,134,63,3,118,1],
  [11,66,26,62,40,64,15,10,63,28,68,31,125,22,60,7],
  [47,82,55,98,48,113,49,451,103,57,100,51,73,45,89,88,452,61,37,65,22,60,7,64,43,68,40,28,16,324,134,67,1],
  [453,80,50,112,111,49,95,48,98,166,64,14,66,26,62,41,67,8,60,22,65,34,445,4]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof300 : verify db 435 hints300 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply300 (a : ℕ → Bool) (h : Known a db 435) : Known a db 455 :=
  extend proof300 h

def hints320 : List (List ℕ) := [
  [97,96,55,82,48,112,50,80,47],
  [83,82,55,98,48,112,50,78,440,454],
  [450,85,84,53,92,46,116,114,455,456,47,80,79,440,454,81,55,98,50,112,48],
  [53,92,50,80,78,47,115,114,46,85,58,104,57,100,51,73,45,88,231,16,68,31,15,66,14,11,127,0],
  [457,94,93,49,113,111,48,98,97,55,82,81,458,86,84,58,104,46,116,114,47,80,79,57,100,51,73,50,92,45,89,88,184,331,64,33,181,63,10,61,38,122,68,41,67,23,60,8],
  [79,78,50,112,111,49,95,137,55,98,48],
  [438,110,108,459,91,90,53,86,84,46,116,114,455,58,460,440,439,94,80,50,111,49],
  [29,65,34,26,62,41,67,13,63,18,120,16,8,132,1],
  [56,89,87,59,103,102,58,85,57,100,46,116,114,47,83,82,45,73,51,110,109,52,95,49,113,48,98,462,66,14,64,43,40,62,33,122,24,20,69,42,131,37,61,11],
  [312,440,58,85,52,83,47,114,46],
  [29,26,15,125,30,67,13,8,132,1],
  [51,73,45,465,66,11,61,37,65,22,60,273,67,8],
  [116,114,47,82,466,100,57,103,59,88,87,169,378,65,29,66,22,60,11,61,38,7,64,40,122,62,24,20,71,18,133,12],
  [85,58,440,115,104,102,382,65,59,88,87,169,57,100,51,73,47,82,29,66,22,60,11,61,38,8,67,30,7,127,64,40,122,20,71,2],
  [53,108,464,95,49,113,48,468,46,467,114,83,47],
  [469,86,84,58,440,116,46],
  [29,65,44,67,34,26,13,63,18,120,16,8,132,1],
  [470,110,109,53,86,84,58,102,59,88,46,116,114,47,83,82,52,95,49,113,48,45,73,471,66,14,64,40,62,25,63,24,13,67,44,11,61,38,131,36],
  [464,440,108,58,84,53],
  [463,90,472,98,48,113,49,95,312,473,110,109,53,86,52,83,47,114,46]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof320 : verify db 455 hints320 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply320 (a : ℕ → Bool) (h : Known a db 455) : Known a db 475 :=
  extend proof320 h

def hints340 : List (List ℕ) := [
  [89,87,59,103,57,100,51,73,45],
  [208,103,57,100,51,73,45,88,210,26],
  [475,169,56,91,90,53,108,50,112,111,49,95,52,81,48,476,66,11,61,38,68,23,60,8,118,7,64,40,122,18,63,3],
  [477,116,46,85,58,102,59,87,169,56,91,90,53,108,50,112,111,49,95,52,81,48,208,66,11,61,38,68,23,60,8,67,44,65,19,122,40,64,7],
  [478,86,84,58,440,116,46],
  [29,65,34,198,63,26,196,18],
  [92,90,56,87,59,102,50,112,111,49,95,52,81,48,480,66,14,64,43,40,33,198,122,63,18],
  [208,34,65,29],
  [479,110,109,481,53,84,58,102,59,87,56,91,50,112,111,49,95,52,81,48,482,66,14,64,40,62,33,25,63,13,67,44,65,19,122,38,61,11],
  [474,80,483,98,48,112,50,92,91,56,87,350,85,84,53,109,475,116,46],
  [47,114,46,85,58,104,102,57,100,194,243,73,51],
  [29,65,34,485,80,50,91,56,89,45,73,51,100,57,103,163,67,13,63,18,196,24,252,61,38,68,23,60,8],
  [271,273,100,57,104,58,85,47,114,46],
  [53,486,66,11,61,38,68,23,60,8,67,487,80,50,91,163,103,57,100,56,89,51,73,45],
  [488,92,90,56,89,50,80,47,114,46,85,58,104,57,100,51,73,45],
  [489,116,115,47,80,50,92,91,56,89,87,46,85,58,104,102,163,67,57,100,245,8],
  [52,83,81,490,86,84,58,104,57,100,51,73,46,116,114,47,80,50,91,56,89,45],
  [104,58,85,46,114,47,83,390,82,65,29,66,14,64,43,40,62,33,122,24,20,71,18,133,12],
  [53,92,90,56,89,87,50,80,492,57,100,51,73,45,116,115,47,83,82,46,409,85,58,102,401,65,29,66,25,62,40,64,14],
  [491,108,493,86,84,58,104,102,57,100,51,73,46,116,114,45,89,88,56,91,90,50,80,137,335,61,47,83,226,66,11]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof340 : verify db 475 hints340 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply340 (a : ℕ → Bool) (h : Known a db 475) : Known a db 495 :=
  extend proof340 h

def hints360 : List (List ℕ) := [
  [249,65,44,67,42,69,34,20,196,25,63,13],
  [115,114,46,86,85,58,104,102,53,92,90,56,89,45,73,495,29,66,14,64,40,62,25,63,24,13,67,44,11,61,36,131,31,127,0],
  [484,94,93,49,113,111,48,98,494,110,109,52,83,81,496,47,80,50,92,91,56,87,195,34,65,33,64,29,66,14],
  [113,112,50,92,91,56,87,49,95,94,59,102,58,85,84,53,108,52,83,47,114,46],
  [52,83,47,114,46,86,85,58,102,59,94,49,111,50,92,163,67,13,63,25,18,196,34,65,22,60,8],
  [34,65,33,64,29,66,14],
  [56,87,499,108,500,195,92,50,111,49,94,59,102,197,58,85,47,114,46],
  [52,83,47,114,46,86,85,58,102,482,66,59,87,169,11,61,38,68,23,60,8,67,271,65,19,122,40,64,7],
  [501,91,90,137,50,111,49,94,502,108,500,53,86,84,58,102,46,114,47,83,449,65,29,66,19,14,64,40,122,38,61,11],
  [497,79,78,498,48,98,503,95,93,49,111,50,92,91,56,87,59,102,58,85,84,53,108,46,114,47,462,83,184,66,11,61,38,37,65,320,22,60,8,67,41,122,33,64,4],
  [29,65,34,26,62,41,67,40,64,8,60,23,68,38,117,4],
  [320,22,60,8,67,41,62,25,63,10,5,70,32,127,4],
  [13,118,10],
  [507,63,25,62,41,117,38,68,23,119,18],
  [56,475,87,78,50,505,66,0,506,65,34,508,5,70,32,4,127,64,328,63,10],
  [29,26,62,40,64,7,60,23,68,38,345,103,57,100,194,51,73,31,125,15],
  [8,7,64,328,63,40,62,24,3,507,118,88,194,100,57,133,9],
  [53,109,509,91,50,78,475,440,169,510,66,0,511,60,23,68,43,38,129,31],
  [29,26,62,41,67,8,60,23,21,130,42,70,36,117,5],
  [47,115,114,46,86,85,512,92,90,56,89,87,59,103,50,78,475,109,500,45,73,513,66,14,64,40,62,25,63,507,3]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof360 : verify db 495 hints360 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply360 (a : ℕ → Bool) (h : Known a db 495) : Known a db 515 :=
  extend proof360 h

def hints380 : List (List ℕ) := [
  [500,109,475,116,46,86,85,506,65,34],
  [508,245,8,67,41,62,25,63,3],
  [52,83,81,514,80,79,50,92,91,505,66,56,89,87,59,103,57,100,0,515,516,85,84,53,109,475,116,46],
  [53,86,84,46,116,475,114,79,78,50,214,83,47],
  [56,87,59,103,518,92,50,80,78,475,116,115,57,100,51,73,47,83,82,46,86,409,85,25,62,41,67,40,64,14,66,29,65,37,61,15,10,8,132,1],
  [45,125,15],
  [29,65,26,62,40,64,7,60,23,68,31,520,73,51,100,57,103,387],
  [424,76,75,461,107,105,504,97,96,48,113,112,49,95,94,517,110,108,500,519,91,90,53,86,50,80,312,137,78,475,440,46,114,47,83,521,66,14,64,328,63,43,68,40,62,24,23,16,323,3,118,10,88,45,73,51,100,57,133,9],
  [312,79,53,109,108,52,81,51,100,57,103,44,67,13,63,25,62,40,8,60,23,68,38,61,31,129,21,9,128,0],
  [89,87,45,116,115,46,86,85,523,92,50,80,78,47,83,82,401,103,57,100,52,110,51],
  [104,103,44,67,8,60,23,68,38,345,46,114,47,83,226,84,53,108,52],
  [524,56,91,90,50,80,312,78,45,88,525,57,100,51,110,109,53,86,52,83,47,114,46],
  [31,68,30,67,23,60,8],
  [29,65,526,111,49,94,26,520,116,46,86,85,523],
  [28,68,43,64,331,25,520,19],
  [15,528,105,55,137,81,80,79,52,110,108,53,86,84,51,100,57,104,103,46,116,45,89,88,59,94,49,111,50,91,529,63,10,61,38,68,37,123,41,67,23,60,8],
  [109,108,52,83,51,100,47,80,79,57,103,59,94,50,111,49],
  [328,137,63,47,83,40,10,61,38,68,37,123,16],
  [116,114,45,89,88,56,91,531,14,64,532,80,79,50,111,49,94,59,103,102,57,100,51,110,52,81,43,40,62,25,63,24,10,61,36,131,34,507,3],
  [43,129,38]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof380 : verify db 515 hints380 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply380 (a : ℕ → Bool) (h : Known a db 515) : Known a db 535 :=
  extend proof380 h

def hints400 : List (List ℕ) := [
  [127,64,328,63,10],
  [312,45,89,88,56,91,535,7,60,23,68,534,277,104,94,57,78,50,111,49],
  [59,94,49,111,50,91,506],
  [533,46,86,53,109,108,52,83,81,51,100,536,80,79,57,104,534,103,68,58,97,23,60,8,67,44,65,537,87,7,127,64,40,62,25,24,133,9],
  [55,137,81,80,79,52,110,108,53,86,51,100,57,104,103,46,116,45,88,59,94,49,111,50,91,14,64,43,68,28,63,23,60,10,61,37,8,67,41,324,62,24,133,17,71,12],
  [530,66,0,539,105,538,85,84,53,46,116,114,45,89,88,531,91,56],
  [116,114,45,89,56,105,55,82,81,52,110,51,100,47,80,79,57,103,59,94,50,111,49],
  [56,89,45,115,531,47,83,409,82,52,110,51,100,25,62,41,40,64,14,66,29,65,526,401,111,103,57,78,49,37,34,117,4],
  [542,105,55,82,81,52,110,108,51,100,47,115,45,231,16,68,15,66,14,64,43,277,104,94,57,78,50,111,49],
  [513,34,65,29],
  [541,46,86,85,543,80,79,50,111,49,94,59,103,102,58,97,57,100,51,110,109,52,81,55,105,544,66,14,64,43,40,62,25,63,24,10,61,36,131,34,507,3],
  [527,540,92,90,545,88,87,56,106,105,55,82,81,52,110,108,51,100,45,116,115,47,80,79,57,104,103,50,111,49,94,278,97,387,65,46,86,85,22,60,8,67,41,62,26,25,63,24,133,12,70,35,9,118,3],
  [83,82,55,107,54,101,52,110,51],
  [29,65,37,61,10,63,28,68,43,25,520,62,39,355,32,70,12],
  [548,66,14,64,43,68,28,63,23,60,16,351,37,61,10],
  [47,115,45,89,56,91,90,53,84,549,277,104,94,57,78,50,111,49],
  [51,101,100,54,107,55,81,52,108,550,80,79,57,104,103,59,94,49,111,50,92,91,53,84,298,61,38,68,37,65,36,29,66,23,60,14,8,124,6],
  [29,520,65,44,103,57,78,50,111,49,94,26],
  [47,115,45,89,56,91,90,53,84,403,67,30,552,66,14,64,40,62,25,63,10,61,38,68,16,324,44,103,57,78,50,111,49,34,507,3],
  [551,110,109,52,81,55,107,54,99,553,80,79,57,104,103,59,94,49,111,50,92,91,53,84,403,67,44,65,41,62,29,66,25,63,24,14,64,43,131,36,61,10]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof400 : verify db 535 hints400 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply400 (a : ℕ → Bool) (h : Known a db 535) : Known a db 555 :=
  extend proof400 h

def hints420 : List (List ℕ) := [
  [106,105,55,81,54,101,52,110,51],
  [357,29,65,37,61,9],
  [101,100,277,57,103,54,107,55,81,52,108,556,66,14,64,43,68,28,23,60,8,6,133,124,39,62,24],
  [546,76,547,555,554,88,87,56,91,90,45,115,47,80,79,50,111,49,94,557,51,110,109,53,84,52,81,403,67,55,107,54,99,277,57,375,103,44],
  [85,84,53,90,56,89,46,116,45],
  [226,45,116,46,86,53,90,298,61,37,65,29],
  [560,66,14,64,43,68,28,63,23,60,10,61,36,8,124,6],
  [88,87,56,90,53,86,46,116,45],
  [57,104,103,561],
  [52,110,108,51,101,100,54,107,55,559,562,563,79,137,90,56,89,47,115,45],
  [57,104,103,44,65,29,66,14,64,43,40,62,25,63,24,131,36,61,10],
  [558,77,75,555,547,564,81,55,107,54,101,99,51,110,109,562,559,403,67,565,79,47,115,114,46,86,53,90,56,89,45],
  [55,82,47,80,50,111,49,75,54,298,61,37,65,36,29,66,14,64,43,131,68,28,63,24,62,41,67,13],
  [56,89,45,116,115,46,86,53,92,567,147,75,49,111,50,80,47,409,82,25,62,41,67,40,64,14,66,15,13,8,132,1],
  [224,66,55,82,47,80,50,111,49,75,54,14,64,43,68,28,63,13,10,61,263,37,36,131,21,60,6],
  [568,91,90,53,86,46,116,114,45,569,107,54,75,49,111,50,80,47,465,82,66,14,64,43,68,40,62,25,63,16,13,67,324,37,61,10],
  [29,65,37,61,298,91,50,80,47,115,45,26,520,62,39,30,67,13,63,28,68,43,355,9],
  [570,77,76,54,107,55,82,49,111,571,66,14,64,43,68,28,63,13,67,10,61,37,36,131,24,62,41,91,50,80,47,115,21,60,351,16],
  [116,115,47,80,50,92,53,86,46],
  [83,81,55,107,54,76,75,49,111,573,45,89,56,91,90,53,86,50,80,47,114,46]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof420 : verify db 555 hints420 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply420 (a : ℕ → Bool) (h : Known a db 555) : Known a db 575 :=
  extend proof420 h

def hints440 : List (List ℕ) := [
  [57,100,99,51,110,574,572,559,84,77,76,54,107,55,82,53,92,90,140,49,111,50,80,47,115,45],
  [115,114,45,89,56,91,90,53,86,50,111,49,77,46],
  [45,89,56,91,50,111,49,75,54,101,51,110,465,66,14,64,43,68,40,62,25,63,16,13,67,324,37,61,10],
  [559,577,116,46,86,409,53,92,90,50,111,49,75,54,101,51,110,25,62,41,67,40,64,14,66,15,13,8,132,1],
  [26,62,41,67,40,64,15,14,13,8,132,4,177,20,71,2],
  [59,103,102,575,79,78,576,47,83,82,55,107,578,77,76,54,101,51,110,49,111,50,92,91,56,89,53,84,58,97,579,66,14,64,40,62,300,25,63,19,65,37,61,10],
  [580,562,88,87,77,76,56,91,90,53,84,49,111,50,80,78,45,115,47,83,82,55,107,54,101,99,57,104,103,51,375,110,44,67,37,61,13,63,25,62,40,64,14,9,128,21,60,8],
  [29,65,26,62,41,67,8,265,1],
  [63,13,67,30,534,68,16,134,22,65,37,61,10],
  [56,89,87,59,103,102,57,79,78,45,116,115,47,83,82,55,107,54,76,75,49,111,50,92,46,86,85,582,66,0,583,25,62,41,67,8,265,65,60,22],
  [47,115,45,89,88,59,103,57,78,50,111,49,77,75,54,107,55,374,86,85,81,344,224,66,61,10,63,28,68,31,534,0],
  [29,65,44,67,26,62,39,126,43,68,28,63,13],
  [534,31],
  [277,585,80,79,57,103,59,88,87,50,111,49,77,75,54,107,55,81,45,116,46,86,344,61,9,586,66,0,587,68,28,133,24,62,39,309,21,60,7],
  [581,109,108,51,101,100,584,91,90,588,82,55,107,54,76,75,49,111,50,80,78,57,104,103,59,88,87,45,116,46,86,85,382,65,29,66,22,60,7,64,43,68,40,62,25,16,134,0],
  [53,109,51,101,100,57,78,54,75,49,111,50,91,231,16,68,587,38,61,10,63,25,62,41,67,1],
  [47,115,114,46,86,85,45,88,59,103,590,92,90,231,16,68,43,64,15,66,14,109,51,101,100,57,78,54,75,50,111,49],
  [26,62,41,67,13,63,529,31,68,28],
  [59,103,57,100,99,54,75,51,110,109,53,84,58,97,49,111,573,50,91,45,89,592,66,14,64,43,68,28,63,13,67,41,62,300,24,20,69,42,131,37,61,10],
  [593,88,45,116,46,86,85,53,109,108,51,101,100,57,103,54,75,49,111,50,91,151,63,28,68,587,38,61,25,62,41,67,9,8,60,21,128,0]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof440 : verify db 575 hints440 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply440 (a : ℕ → Bool) (h : Known a db 575) : Known a db 595 :=
  extend proof440 h

def hints460 : List (List ℕ) := [
  [591,80,79,594,92,90,50,111,49,75,140,54,101,99,57,103,51,110,109,302,65,45,116,46,86,85,303,62,41,67,22,60,8],
  [80,78,57,103,59,88,47,115,45],
  [300,25,63,19,65,37,61,10],
  [45,89,88,597,62,41,67,13,63,28,68,43,64,331,20,69,32,529,66,14],
  [595,77,76,54,101,99,51,110,109,49,111,596,50,92,91,53,84,58,97,598,115,47,79,57,103,302,303,65,62,59,87,41,67,19,331,64,43,68,28,63,13],
  [566,95,93,589,106,105,55,82,81,599,277,102,100,99,59,88,54,76,75,51,109,49,111,573,45],
  [100,99,54,75,51,110,52,95,49],
  [77,76,54,101,51,110,52,95,49],
  [601,57,79,602,278,82,452,61,37,65,22,60,7,64,43,68,40,28,16,324,134,67,1],
  [43,64,31,14,66,26,520,22,60,7],
  [452,278,100,99,61,54,75,51,110,49,36,604,68,28,63,198,35,69,34,131,27],
  [14,66,26,62,41,67,39,13,63,28,7,60,22,520,130,32,69,27],
  [45,89,56,105,603,83,81,605,77,76,54,101,51,110,49,606,64,43,68,40,28,63,198,35,69,34,17,324,67,13],
  [607,116,115,46,602,83,76,54,99,57,79,47],
  [57,100,51,110,418,66,52,81,14,64,43,68,40,62,28,63,198,34,24,131,36,61,11],
  [14,66,29,65,37,34,26,62,41,117,4],
  [53,92,90,50,111,608,107,106,559,77,76,56,89,49,95,45,115,609,79,47,83,82,610,64,43,68,40,62,28,26,66,23,60,16,134,11,61,36,6,124,1],
  [76,278,83,82,75,52,95,49,111,50,92,91,46,116,45,89,56,105,452,61,38,68,37,65,28,63,22,16,323,67,324,41],
  [89,56,91,90,344,61,50,111,374,452,77,49],
  [43,64,38,61,11,66,26,62,41,39,126,12,71,20,6,121,4]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof460 : verify db 595 hints460 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply460 (a : ℕ → Bool) (h : Known a db 595) : Known a db 615 :=
  extend proof460 h

def hints480 : List (List ℕ) := [
  [52,95,613,45,116,46,77,49,111,50,92,91,614,68,28,63,13,67,41,62,26,66,11,61,37,65,320,36,22,60,6,309,4],
  [59,103,611,109,108,51,101,100,57,79,612,54,107,106,615,83,278,81,77,47,115,45,89,56,91,90,50,111,49,95,360,60,7,64,43,68,40,62,26,66,11,61,36,309,6],
  [41,67,40,64,39,13,63,28,7,60,22,130,21],
  [54,101,51,110,109,53,92,90,56,105,50,111,602,83,81,49,47,79,617,62,26,66,24,14,64,43,68,28,63,198,34,131,36,61,11],
  [616,88,87,45,116,115,46,77,76,618,107,106,56,91,90,53,109,108,51,100,50,111,49,95,52,83,81,47,79,57,103,367,61,38,68,23,60,397,6],
  [101,99,57,103,59,87,51,110,617,109,62,26,66,24,14,64,43,68,28,63,13,67,44,131,36,61,11],
  [147,140,45,115,47,83,82,620,54,106,56,87,59,103,57,100,51,109,410,62,26,66,24,14,64,43,11,61,37,131,36],
  [621,90,135,54,106,53,109,108,51,100,596,83,82,57,103,367,61,344,87,59],
  [619,80,78,622,76,46,116,114,47,83,82,45,89,88,59,103,57,100,51,110,109,604,559,105,452,68,61,53,90,37,36,131,28,63,24,62,41,67,13],
  [52,110,108,53,92,51,101,100,54,107,106,559,77,56,89,87,49,111,50,80,78,57,103,236,61,45,115,47,82,410,62,37,65,29,66,24,22,60,14,64,43,68,28,133,6],
  [101,100,54,106,56,89,87,45,116,115,47,80,79,57,103,236,61,46,77,49,111,50,92,53,108,38,68,28,63,23,60,13,67,44,65,41,62,29,24,133,6],
  [79,78,50,111,49,77,47,114,46],
  [43,64,31,14,66,15,123,44,67,13,63,28,130,22,60,7],
  [46,116,45,89,617,233,62,61,36,24,627,131,68,44,67,28,63,13],
  [14,7,60,23,22,130,65,44,67,36,61,13,128,9],
  [47,115,45,89,617,62,24,629,64,43,68,28,63,16,13,67,324,44],
  [103,630,80,50,111,49,77,628,88,46,116,45],
  [625,51,110,109,53,92,626,631,57,99,54,106,559,77,56,89,49,111,50,80,47,115,45],
  [624,83,81,632,107,105,56,89,54,101,51,109,559,77,53,92,49,111,50,80,47,115,45],
  [633,91,90,53,109,108,52,83,626,135,81,54,106,51,100,57,103,367,61,38,68,36,23,60,6,309,7,89,87,45,116,115,531,77,46]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof480 : verify db 615 hints480 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply480 (a : ℕ → Bool) (h : Known a db 615) : Known a db 635 :=
  extend proof480 h

def hints500 : List (List ℕ) := [
  [559,105,53,92,50,80,78,47,83,82,52,110,51,100,57,233,61,37,65,22,60,7,64,43,68,40,28,16,324,134,67,1],
  [58,85,84,623,94,93,634,76,75,49,111,46,116,114,45,89,88,635,531,109,108,92,91,56,105,52,83,51,100,47,79,57,233,103,61,38,68,28,63,13,67,44,41,324,62,24,17,71,15,133,12],
  [76,75,49,95,94,278,83,52],
  [54,107,106,56,89,87,59,94,576,49,77,559,47,83,82,45,116,46,409,28,68,31,25,62,41,40,64,39,126,14,66,29,65,37,336,60,6],
  [101,100,57,79,78,50,111,638,76,75,49,95,94,278,83,82,449,65,59,88,87,45,116,46,443,85,40,62,26,66,25,22,14,11,0,134,127,31,68,16],
  [56,106,105,54,99,277,94,93,57,626,85,79,78,52,81,617,62,50,111,49,77,47,115,25,63,13,67,44,324,30,15,66,14,11,127,0],
  [41,333,67,40,64,14,66,29,13,63,28,130,21,60,6],
  [640,89,87,59,94,93,52,81,45,115,47,80,79,57,99,54,107,106,50,111,49,77,559,370,61,36,641,62,25,63,13,67,44,65,29,66,263,22,60,6],
  [642,83,82,52,93,138,78,59,88,87,56,106,105,617,62,50,111,602,45,116,46,85,26,66,25,63,14,13,67,30,11,127,0],
  [52,93,278,601,111,573,59,88,45],
  [41,67,40,64,14,66,13,63,28,68,31,25,520,22,60,7],
  [45,88,59,94,49,111,50,80,47,114,46,85,645,62,25,63,13,67,44,324,30,15,66,14,11,127,0],
  [41,67,40,64,13,63,28,7,60,22,65,34,21,130,42,70,36,117,5],
  [56,106,105,644,81,646,573,116,111,49,94,59,88,46,85,647,62,26,66,25,63,198,35,70,14,13,67,30,11,127,2],
  [648,89,87,59,94,49,111,573,45],
  [41,67,40,64,13,63,28,68,31,7,60,336,37,65,22],
  [53,92,90,639,51,110,643,76,75,649,83,82,52,95,93,59,562,105,88,87,49,111,50,80,45,116,46,85,650,62,26,66,25,63,14,13,67,30,11,127,0],
  [41,67,40,64,13,63,28,68,38,31,336,60,7],
  [16,68,38,61,15,66,11],
  [46,116,114,47,83,52,93,612,88,45]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof500 : verify db 635 hints500 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply500 (a : ℕ → Bool) (h : Known a db 635) : Known a db 655 :=
  extend proof500 h

def hints520 : List (List ℕ) := [
  [312,137,652,62,25,63,13,67,324,44],
  [56,106,105,54,637,111,76,75,50,92,653,654,85,655,93,278,151,82,652,63,62,25],
  [89,87,59,93,52,83,47,115,45],
  [278,94,626,93,312,137,85,45,340,63,13,67,44,324,65,40,64,22,60,7],
  [658,83,344,82,61,52,93,59,88,45,116,46,11,66,29,65,44,67,26,62,40,64,13,63,28,68,31,336,60,7],
  [651,109,108,51,101,100,57,79,78,657,656,91,90,653,50,111,637,54,107,106,659,77,49,95,94,277,83,52],
  [41,67,40,64,331,20,69,32,19,14,66,520,25,63,13],
  [141,75,49,111,50,92,661,62,25,63,24,13,67,44,324,17,69,42,131,38,61,15,66,11],
  [46,116,114,45,88,59,94,93,52,83,81,47,80,79,57,100,99,51,109,662,91,90,50,111,49,75,54,107,106,371],
  [56,106,54,101,99,277,94,93,57,626,92,79,653,78,52,81,51,109,47,115,661,62,25,63,13,67,324,44],
  [135,57,100,54,107,106,51,109,371],
  [626,94,79,59,88,47,115,45],
  [664,91,90,666,665,81,52,95,93,59,88,49,111,50,80,47,115,45],
  [41,67,40,64,331,39,19,13,63,28,130,21,60,7],
  [138,78,56,106,105,54,101,51,109,50,92,668,62,26,66,25,63,13,67,44,65,19,11,61,38,36,131,27,71,21,119,5],
  [663,77,76,667,83,82,52,95,93,49,111,669,91,90,665,78,50],
  [670,657,89,87,80,79,59,94,93,52,81,45,116,46,77,76,665,92,50,111,49],
  [602,54,75,49,94,59,88,46,116,45],
  [59,562,77,49,449,95,65,29,66,14,64,40,62,25,11,61,38,68,36,23,134,60,6,124,1],
  [94,576,93,49,77,562,312,45,340,224,66,63,14,64,532,31,68,30,67,323,23]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof520 : verify db 655 hints520 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply520 (a : ℕ → Bool) (h : Known a db 655) : Known a db 675 :=
  extend proof520 h

def hints540 : List (List ℕ) := [
  [666,83,50,111,672,107,106,56,90,653,674,673,76,562,59],
  [328,64,331,28,68,31,25,125,19],
  [92,653,91,56,106,105,54,76,46,116,45,88,59,93,676,63,10,61,315,38,68,23,323,67,324,41],
  [677,675,82,666],
  [41,40,64,39,126,14,12,71,20,6,121,4],
  [522,74,72,600,98,96,636,104,102,660,86,84,671,110,108,51,101,100,57,79,78,678,89,87,59,94,93,45,116,115,47,83,82,46,77,76,54,106,49,111,50,92,91,679,62,25,63,10,61,38,68,37,65,29,23,19,119,3]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof540 : verify db 675 hints540 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply540 (a : ℕ → Bool) (h : Known a db 675) : Known a db 681 :=
  extend proof540 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 18)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 18), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p135 : Known a db 135 := by
    rw [← size]
    exact start derived sat
  have p155 := apply0 a p135
  have p175 := apply20 a p155
  have p195 := apply40 a p175
  have p215 := apply60 a p195
  have p235 := apply80 a p215
  have p255 := apply100 a p235
  have p275 := apply120 a p255
  have p295 := apply140 a p275
  have p315 := apply160 a p295
  have p335 := apply180 a p315
  have p355 := apply200 a p335
  have p375 := apply220 a p355
  have p395 := apply240 a p375
  have p415 := apply260 a p395
  have p435 := apply280 a p415
  have p455 := apply300 a p435
  have p475 := apply320 a p455
  have p495 := apply340 a p475
  have p515 := apply360 a p495
  have p535 := apply380 a p515
  have p555 := apply400 a p535
  have p575 := apply420 a p555
  have p595 := apply440 a p575
  have p615 := apply460 a p595
  have p635 := apply480 a p615
  have p655 := apply500 a p635
  have p675 := apply520 a p655
  have p681 := apply540 a p675
  exact finish ends p681

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (base M1) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T1x0

namespace Label18

theorem finish1 : Deny M1 :=
  fun G P h fits _ => T1x0.result G P h fits

end Label18

namespace T2x7
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{0,1,2}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,8),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,15),(1,16),(1,17),(2,5),(2,7),(2,8),(2,10),(2,11),(2,13),(2,14),(2,17),(3,5),(3,6),(3,8),(3,9),(3,11),(3,12),(3,14),(3,16),(4,5),(4,6),(4,7),(4,9),(4,10),(4,12),(4,13),(4,15),(5,9),(5,10),(5,11),(5,15),(5,16),(5,17),(6,10),(6,11),(6,13),(6,14),(6,17),(7,9),(7,11),(7,12),(7,14),(7,16),(8,9),(8,10),(8,12),(8,13),(8,15),(9,13),(9,14),(9,17),(10,12),(10,14),(10,16),(11,12),(11,13),(11,15),(12,17),(12,18),(13,16),(13,18),(14,15),(14,18),(15,18),(16,18),(17,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,6,13,1,5,51),(0,6,14,1,6,52),(0,6,17,1,9,53),(0,7,12,2,4,56),(0,7,14,2,6,57),(0,7,16,2,8,58),(0,8,12,3,4,61),(0,8,13,3,5,62),(0,8,15,3,7,63),(1,6,10,10,14,49),(1,6,11,10,15,50),(1,6,17,10,18,53),(1,7,9,11,13,54),(1,7,11,11,15,55),(1,7,16,11,17,58),(1,8,9,12,13,59),(1,8,10,12,14,60),(1,8,15,12,16,63),(1,9,17,13,18,66),(1,10,16,14,17,69),(1,11,15,15,16,72),(2,5,17,19,26,48),(2,7,11,20,23,55),(2,7,14,20,25,57),(2,8,10,21,22,60),(2,8,13,21,24,62),(2,10,14,22,25,68),(2,11,13,23,24,71),(3,5,16,27,34,47),(3,6,11,28,31,50),(3,6,14,28,33,52),(3,8,9,29,30,59),(3,8,12,29,32,61),(3,9,14,30,33,65),(3,11,12,31,32,70),(4,5,15,35,42,46),(4,6,10,36,39,49),(4,6,13,36,41,51),(4,7,9,37,38,54),(4,7,12,37,40,56),(4,9,13,38,41,64),(4,10,12,39,40,67),(6,10,14,49,52,68),(6,11,13,50,51,71),(7,9,14,54,57,65),(7,11,12,55,56,70),(8,9,13,59,62,64),(8,10,12,60,61,67)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({0,2,6,9,18},[1]),({0,3,7,10,18},[2]),({0,4,8,11,18},[3]),({1,2,5,6,12},[10,19]),({1,3,5,7,13},[11,27]),({1,4,5,8,14},[12,35]),({2,3,6,7,15},[20,28]),({2,4,6,8,16},[21,36]),({3,4,7,8,17},[29,37]),({0,1,2,9,12},[4,13]),({0,1,3,10,13},[5,14]),({0,1,4,11,14},[6,15]),({2,3,9,10,15},[22,30]),({0,3,9,10,15},[7,30]),({0,2,9,10,15},[7,22]),({2,4,9,11,16},[23,38]),({0,4,9,11,16},[8,38]),({0,2,9,11,16},[8,23]),({3,4,10,11,17},[31,39]),({0,4,10,11,17},[9,39]),({0,3,10,11,17},[9,31]),({2,3,12,13,15},[24,32]),({1,3,12,13,15},[16,32]),({1,2,12,13,15},[16,24]),({2,4,12,14,16},[25,40]),({1,4,12,14,16},[17,40]),({1,2,12,14,16},[17,25]),({3,4,13,14,17},[33,41]),({1,4,13,14,17},[18,41]),({1,3,13,14,17},[18,33]),({3,4,15,16,17},[34,42]),({2,4,15,16,17},[26,42]),({2,3,15,16,17},[26,34]),({6,7,9,10,15},[49,54]),({6,8,9,11,16},[50,59]),({7,8,10,11,17},[55,60]),({6,7,12,13,15},[51,56]),({5,7,12,13,15},[46,56]),({5,6,12,13,15},[46,51]),({6,8,12,14,16},[52,61]),({5,8,12,14,16},[47,61]),({5,6,12,14,16},[47,52]),({7,8,13,14,17},[57,62]),({5,8,13,14,17},[48,62]),({5,7,13,14,17},[48,57]),({7,8,15,16,17},[58,63]),({6,8,15,16,17},[53,63]),({6,7,15,16,17},[53,58]),({9,10,12,13,15},[64,67]),({9,11,12,14,16},[65,70]),({10,11,13,14,17},[68,71]),({10,11,15,16,17},[69,72]),({9,11,15,16,17},[66,72]),({9,10,15,16,17},[66,69])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [36,61,77,113,123],
  [32,47,77,105,123],
  [27,29,77,79,144],
  [27,29,37,63,77,79,95,103,107,125],
  [5,7,29,63,77,79,95,103,107,117,123,125],
  [29,31,77,79,83,103,125],
  [3,5,7,29,47,63,77,79,95,103,107,117,125],
  [25,27,29,47,63],
  [3,5,7,29,47,63,77,79,95,107,117,125],
  [3,5,7,47,63,77,79,107,117,125],
  [27,29,31,47,63,77,79,97,115],
  [32,47,63,105,115],
  [7,29,31,47,63,77,79,97,115],
  [27,36,63,77,79,93,115,117],
  [3,5,7,47,126],
  [36,45,47,61,63,77,79],
  [5,7,33,35,132],
  [5,7,37,45,47,64,127],
  [5,7,45,47,61,63,77,79,127],
  [36,55,61,71,77,102],
  [5,7,27,33,35,45,47,55,61,77,127],
  [5,7,27,35,45,47,55,61,63,77,127],
  [5,7,35,45,47,61,63,77,117,127],
  [3,5,7,13,65,71,77,81],
  [3,5,7,45,47,61,63,77,127],
  [3,5,7,27,35,45,47,55,61,77,79,127],
  [3,5,7,35,45,47,61,77,79,117,127],
  [3,5,7,45,47,61,77,127],
  [3,7,31,33,35,61,71,81],
  [3,5,7,27,33,35,45,47,61,63,79,127],
  [3,5,7,27,35,45,47,61,63,79,107,127],
  [3,5,7,35,45,47,61,63,79,107,127],
  [39,71,114,129,143],
  [3,5,7,47],
  [3,5,7,33,35,45,61,63,71,77,79,107,115],
  [3,5,7,33,35,45,61,63,77,79,107,127],
  [3,5,7,35,37,39,45,49,51,63,79,115,131],
  [3,5,7,35,45,61,63,77,79,107,127],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[140]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 102 := by decide +kernel

def hints0 : List (List ℕ) := [
  [77,76,40,96,47,83,45,97,33],
  [71,70,32,56,38,81,42,98,27],
  [100,99,19,73,41,96,40,76,18],
  [18,101,19,74,73,41,96,46,82,43,98,40,75,29,54,26,60,33,97,34,69,25,55,36,81,23,92,12,52,28,80,21,51,11],
  [6,57,104,105,76,40,96,41,73,37,55,25,71,69,32,56,38,81,20,59,14,52,28,80,9,51,21,92,4],
  [40,96,41,73,37,55,25,71,20,99,19],
  [106,87,1,59,107,76,105,75,57,30,54,22,83,16,53,11,51,3,85,35,79,21,92,23,74,72,41,96,46,82,43,98,42,81,44,97,34,70,20,99,19],
  [16,83,22,54,29,82,15],
  [108,86,84,3,57,109,53,35,78,28,52,14,73,41,96,46,82,40,75,29,54,22,83,12,81,36,55,25,69,34,97,33,60,24],
  [7,58,110,89,88,103,6,57,104,20,59,1],
  [109,104,53,20,71,70,34,97,44,81,27,98,42,87,32,56,9,51,21,79,35,85,39,73,72,26,60,102,19,101,18],
  [71,70,34,97,44,81,42,98,27],
  [112,57,6,87,113,20,99,19,74,73,41,96,40,75,30,54,23],
  [77,76,40,96,41,73,72,23,54,30,89,29,82,15,53,35,78,28,52,14],
  [94,93,5,64,2,68,67,111,91,90,4,59,114,58,0,86,84,3,57,115,18,100,20,113,89,87,70,32,56,39,73,72,23,54,29,82,15,53,35,78,28,52,14],
  [77,76,40,96,41,72,33,97,34,69,27,98,26],
  [101,100,20,59,19,58,7,90,4],
  [70,69,27,98,26,74,17,53,118,18,57,6,88,3,85,35,79,78,28,52,14,95,11,51,21,92,91,7,58,19,99,20,59,4],
  [117,119,34,97,33,75,40,96,41,73,72,26,98,27,71,118,18,57,17,53,6,88,3,85,84,37,55,35,79,78,28,52,24,83,14,95,13,59,11,51,21,92,4],
  [86,84,102,88,35,78,28]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 102 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 102) : Known a db 122 :=
  extend proof0 h

def hints20 : List (List ℕ) := [
  [118,18,77,76,33,97,17,53,121,37,55,24,83,45,85,35,78,28,89,30,54,22],
  [122,71,70,34,97,33,77,75,40,96,27,98,26,72,18,101,19,58,7,90,113,89,87,47,83,32,56,39,85,28,78,35,53,22,54,29,82,15],
  [14,52,123,57,6,88,87,28,78,3,85,84,35,53,17,113,90,71,70,34,97,33,75,37,55,25],
  [4,92,90,7,58,1,87,32,56,39,85,38,81,35,79,21,51,9],
  [120,67,2,95,124,74,73,26,98,27,71,69,34,97,33,77,75,17,53,125,59,20,100,18,57,6,88,3,85,84,37,55,35,78,28,52,24,83,13],
  [122,71,70,27,98,26,72,41,96,40,76,18,101,19,58,7,91,90,4,59,0,84,39,56,32,88,31,82,28,80,21,51,10],
  [14,52,127,57,6,88,87,28,80,78,3,85,35,53,17,71,27,98,42,81,38,56,31,82,26,72,41,96,40,75,30,54,22,83,16,58,7,91,90,21,51,10,59,4],
  [126,68,66,2,95,128,74,73,41,96,40,76,119,75,26,98,27,71,17,53,125,59,20,100,18,57,6,87,30,54,23,92,90,46,82,43,86,35,79,21,51,10],
  [20,99,19,58,7,91,0,86,84,39,56,35,79,31,82,21,51,10],
  [118,18,77,76,33,97,34,69,27,98,26,72,17,53,130,59,4,90,25,55,37,86,36,81,35,78,12,52,28,89,1],
  [131,71,70,34,97,33,77,27,98,26,72,18,101,19,58,11,51,7,91,90,113,87,44,81,36,55,32,56,39,85,24,83,22,54,29,82,21,79,35,53,15],
  [132,57,6,87,3,84,1,59,0,58,19,99,20,113,90,71,70,34,97,33,75,37,55,25],
  [92,90,46,82,43,86,35,79,21],
  [116,8,62,61,129,64,5,95,2,68,67,133,74,73,41,96,26,98,27,71,69,34,97,33,77,17,53,11,51,134,23,54,29,82,46,91,31,56,39,85,35,79,21],
  [4,59,130,72,23,54,29,82,31,56,38,81,36,55,24,83,20,99,19,58,13,52,7,91,0,121,86,35,79,21,51,11],
  [118,17,53,136,90,7,58,19,99,20,59,1,87,6,57,18,102,84,77,76,37,55,33,97,34,69,25],
  [44,81,36,55,25,91,24,83,23,54,29,82,21,80,79,4,59,13,52,28,88,6,57,18,101,19,58,15,53,35,86,0],
  [137,71,70,34,97,33,77,75,40,96,41,72,11,51,138,92,90,25,55,37,84,36,81,38,56,32,88,21,80,28,52,12,57,3],
  [50,49,48,135,65,63,5,95,93,8,62,61,2,68,67,139,74,73,41,96,40,76,75,33,97,34,70,26,98,17,53,11,51,134,23,54,29,82,46,91,31,56,39,85,35,79,21]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof20 : verify db 122 hints20 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply20 (a : ℕ → Bool) (h : Known a db 122) : Known a db 141 :=
  extend proof20 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p102 : Known a db 102 := by
    rw [← size]
    exact start derived sat
  have p122 := apply0 a p102
  have p141 := apply20 a p122
  exact finish ends p141

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {0,1,2} (base M2)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T2x7

namespace T2x11
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{0,1,3}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,8),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,15),(1,16),(1,17),(2,5),(2,7),(2,8),(2,10),(2,11),(2,13),(2,14),(2,17),(3,5),(3,6),(3,8),(3,9),(3,11),(3,12),(3,14),(3,16),(4,5),(4,6),(4,7),(4,9),(4,10),(4,12),(4,13),(4,15),(5,9),(5,10),(5,11),(5,15),(5,16),(5,17),(6,10),(6,11),(6,13),(6,14),(6,17),(7,9),(7,11),(7,12),(7,14),(7,16),(8,9),(8,10),(8,12),(8,13),(8,15),(9,13),(9,14),(9,17),(9,18),(10,12),(10,14),(10,16),(10,18),(11,12),(11,13),(11,15),(11,18),(12,17),(13,16),(14,15),(15,18),(16,18),(17,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(1,6,17,10,18,53),(1,7,16,11,17,58),(1,8,15,12,16,63),(2,5,17,19,26,48),(2,7,14,20,25,57),(2,8,13,21,24,62),(3,5,16,27,34,47),(3,6,14,28,33,52),(3,8,12,29,32,61),(4,5,15,35,42,46),(4,6,13,36,41,51),(4,7,12,37,40,56)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({2,5,6,12,18},[19]),({1,5,6,12,18},[10]),({3,5,7,13,18},[27]),({1,5,7,13,18},[11]),({4,5,8,14,18},[35]),({1,5,8,14,18},[12]),({2,3,6,7,15},[20,28]),({2,4,6,8,16},[21,36]),({3,4,7,8,17},[29,37]),({2,3,12,13,15},[24,32]),({1,3,12,13,15},[16,32]),({1,2,12,13,15},[16,24]),({2,4,12,14,16},[25,40]),({1,4,12,14,16},[17,40]),({1,2,12,14,16},[17,25]),({3,4,13,14,17},[33,41]),({1,4,13,14,17},[18,41]),({1,3,13,14,17},[18,33]),({3,4,15,16,17},[34,42]),({2,4,15,16,17},[26,42]),({2,3,15,16,17},[26,34]),({6,7,12,13,15},[51,56]),({5,7,12,13,15},[46,56]),({5,6,12,13,15},[46,51]),({6,8,12,14,16},[52,61]),({5,8,12,14,16},[47,61]),({5,6,12,14,16},[47,52]),({7,8,13,14,17},[57,62]),({5,8,13,14,17},[48,62]),({5,7,13,14,17},[48,57]),({7,8,15,16,17},[58,63]),({6,8,15,16,17},[53,63]),({6,7,15,16,17},[53,58])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [21,23,105,115,126],
  [21,23,25,96,103,105],
  [21,23,25,105,113,115,123],
  [21,25,103,116,125],
  [21,23,25,39,55,71,103,105],
  [21,23,25,39,55,71,103],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[51]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 45 := by decide +kernel

def hints0 : List (List ℕ) := [
  [43,42,1,26,4,18,7,29,0],
  [41,40,45,2,23,5,19,10,28,27,7,18,4,26,1,44,0],
  [45,2,22,8,20,11,25,24,4,18,7,29,1,44,0],
  [44,42,2,23,5,19,10,28,0],
  [46,3,32,31,9,34,6,37,47,39,48,1,25,11,20,8,22,21,5,19,10,28,2,43,0],
  [49,38,36,6,32,30,9,34,3,40,48,1,25,11,20,8,22,21,5,19,10,28,2,43,0],
  [17,16,15,14,13,12,50,35,33,9,31,30,6,38,37,47,41,3]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 45 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 45) : Known a db 52 :=
  extend proof0 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p45 : Known a db 45 := by
    rw [← size]
    exact start derived sat
  have p52 := apply0 a p45
  exact finish ends p52

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {0,1,3} (base M2)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T2x11

namespace T2x19
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{0,1,4}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,8),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,15),(1,16),(1,17),(2,5),(2,7),(2,8),(2,10),(2,11),(2,13),(2,14),(2,17),(3,5),(3,6),(3,8),(3,9),(3,11),(3,12),(3,14),(3,16),(4,5),(4,6),(4,7),(4,9),(4,10),(4,12),(4,13),(4,15),(5,9),(5,10),(5,11),(5,15),(5,16),(5,17),(6,10),(6,11),(6,13),(6,14),(6,17),(7,9),(7,11),(7,12),(7,14),(7,16),(8,9),(8,10),(8,12),(8,13),(8,15),(9,13),(9,14),(9,17),(10,12),(10,14),(10,16),(10,18),(11,12),(11,13),(11,15),(11,18),(12,17),(13,16),(13,18),(14,15),(14,18),(17,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(1,6,17,10,18,53),(1,7,16,11,17,58),(1,8,15,12,16,63),(2,5,17,19,26,48),(2,7,14,20,25,57),(2,8,13,21,24,62),(3,5,16,27,34,47),(3,6,14,28,33,52),(3,8,12,29,32,61),(4,5,15,35,42,46),(4,6,13,36,41,51),(4,7,12,37,40,56)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({2,5,6,12,18},[19]),({1,5,6,12,18},[10]),({3,6,7,15,18},[28]),({2,6,7,15,18},[20]),({4,6,8,16,18},[36]),({2,6,8,16,18},[21]),({1,3,5,7,13},[11,27]),({1,4,5,8,14},[12,35]),({3,4,7,8,17},[29,37]),({2,3,12,13,15},[24,32]),({1,3,12,13,15},[16,32]),({1,2,12,13,15},[16,24]),({2,4,12,14,16},[25,40]),({1,4,12,14,16},[17,40]),({1,2,12,14,16},[17,25]),({3,4,13,14,17},[33,41]),({1,4,13,14,17},[18,41]),({1,3,13,14,17},[18,33]),({3,4,15,16,17},[34,42]),({2,4,15,16,17},[26,42]),({2,3,15,16,17},[26,34]),({6,7,12,13,15},[51,56]),({5,7,12,13,15},[46,56]),({5,6,12,13,15},[46,51]),({6,8,12,14,16},[52,61]),({5,8,12,14,16},[47,61]),({5,6,12,14,16},[47,52]),({7,8,13,14,17},[57,62]),({5,8,13,14,17},[48,62]),({5,7,13,14,17},[48,57]),({7,8,15,16,17},[58,63]),({6,8,15,16,17},[53,63]),({6,7,15,16,17},[53,58])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [21,33,66,73,85],
  [21,23,73,75,126],
  [21,33,52,57,65,73],
  [21,33,35,57,65,81,82],
  [21,39,41,48,57,73],
  [21,57,73,81,85,94],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[51]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 45 := by decide +kernel

def hints0 : List (List ℕ) := [
  [29,27,10,35,9,19,2,43,0],
  [43,42,1,25,11,33,10,28,0],
  [32,31,45,7,38,36,8,20,6,18,46,2,19,9,35,34,11,25,10,28,1,44,0],
  [28,27,7,38,36,8,20,11,34,0,44,43,2,19,9,30,6,18,1],
  [23,21,47,3,41,4,26,24,48,10,33,11,20,8,37,36,7,45,30,29,6,18,1,44,0],
  [38,37,7,45,27,22,10,33,11,20,8],
  [17,16,15,14,13,12,49,5,40,39,4,26,24,3,32,31,50,6,18,1,44,42,0,29,28,10,35,33,11,20,9,19,7,36,8,22,2]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 45 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 45) : Known a db 52 :=
  extend proof0 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p45 : Known a db 45 := by
    rw [← size]
    exact start derived sat
  have p52 := apply0 a p45
  exact finish ends p52

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {0,1,4} (base M2)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T2x19

namespace T2x22
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{1,2,4}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,8),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,15),(1,16),(1,17),(1,18),(2,5),(2,7),(2,8),(2,10),(2,11),(2,13),(2,14),(2,17),(3,5),(3,6),(3,8),(3,9),(3,11),(3,12),(3,14),(3,16),(3,18),(4,5),(4,6),(4,7),(4,9),(4,10),(4,12),(4,13),(4,15),(4,18),(5,9),(5,10),(5,11),(5,15),(5,16),(5,17),(6,10),(6,11),(6,13),(6,14),(6,17),(7,9),(7,11),(7,12),(7,14),(7,16),(8,9),(8,10),(8,12),(8,13),(8,15),(9,13),(9,14),(9,17),(10,12),(10,14),(10,16),(11,12),(11,13),(11,15),(12,17),(13,16),(13,18),(14,15),(14,18),(17,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,6,13,1,5,54),(0,6,14,1,6,55),(0,6,17,1,9,56),(0,12,17,4,9,76),(0,13,16,5,8,77),(0,14,15,6,7,79),(1,6,10,10,14,52),(1,6,11,10,15,53),(1,6,17,10,18,56),(1,7,9,11,13,57),(1,7,11,11,15,58),(1,7,16,11,17,61),(1,8,9,12,13,62),(1,8,10,12,14,63),(1,8,15,12,16,66),(1,9,17,13,18,69),(1,10,16,14,17,72),(1,11,15,15,16,75),(2,5,17,20,27,51),(2,7,11,21,24,58),(2,7,14,21,26,60),(2,8,10,22,23,63),(2,8,13,22,25,65),(2,10,14,23,26,71),(2,11,13,24,25,74),(3,5,9,28,31,46),(3,5,16,28,35,50),(3,6,11,29,32,53),(3,6,14,29,34,55),(3,8,9,30,31,62),(3,8,12,30,33,64),(3,9,14,31,34,68),(3,11,12,32,33,73),(4,5,9,37,40,46),(4,5,15,37,44,49),(4,6,10,38,41,52),(4,6,13,38,43,54),(4,7,9,39,40,57),(4,7,12,39,42,59),(4,10,12,41,42,70),(5,9,17,46,51,69),(6,10,14,52,55,71),(6,11,13,53,54,74),(7,9,14,57,60,68),(7,11,12,58,59,73),(8,9,13,62,65,67),(8,10,12,63,64,70)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({0,2,6,9,18},[1]),({5,6,9,12,18},[46]),({7,9,10,15,18},[57]),({6,9,10,15,18},[52]),({8,9,11,16,18},[62]),({6,9,11,16,18},[53]),({1,2,5,6,12},[10,20]),({1,3,5,7,13},[11,28]),({1,4,5,8,14},[12,37]),({2,3,6,7,15},[21,29]),({2,4,6,8,16},[22,38]),({3,4,7,8,17},[30,39]),({0,1,2,9,12},[4,13]),({0,1,3,10,13},[5,14]),({0,1,4,11,14},[6,15]),({2,3,9,10,15},[23,31]),({0,3,9,10,15},[7,31]),({0,2,9,10,15},[7,23]),({2,4,9,11,16},[24,40]),({0,4,9,11,16},[8,40]),({0,2,9,11,16},[8,24]),({3,4,10,11,17},[32,41]),({0,4,10,11,17},[9,41]),({0,3,10,11,17},[9,32]),({2,3,12,13,15},[25,33]),({1,3,12,13,15},[16,33]),({1,2,12,13,15},[16,25]),({2,4,12,14,16},[26,42]),({1,4,12,14,16},[17,42]),({1,2,12,14,16},[17,26]),({1,4,13,14,17},[18,43]),({1,3,13,14,17},[18,34]),({2,4,15,16,17},[27,44]),({2,3,15,16,17},[27,35]),({7,8,10,11,17},[58,63]),({6,7,12,13,15},[54,59]),({5,7,12,13,15},[49,59]),({5,6,12,13,15},[49,54]),({6,8,12,14,16},[55,64]),({5,8,12,14,16},[50,64]),({7,8,13,14,17},[60,65]),({5,8,13,14,17},[51,65]),({5,7,13,14,17},[51,60]),({7,8,15,16,17},[61,66]),({6,8,15,16,17},[56,66]),({6,7,15,16,17},[56,61]),({9,10,12,13,15},[67,70]),({9,11,12,14,16},[68,73]),({10,11,13,14,17},[71,74]),({10,11,15,16,17},[72,75]),({9,11,15,16,17},[69,75]),({9,10,15,16,17},[69,72]),({13,14,15,16,17},[77,79]),({12,14,15,16,17},[76,79]),({12,13,15,16,17},[76,77])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [66,93,133,149],
  [47,67,105,119,147],
  [3,19,31,41,47,93,99,105,115,119,125,149],
  [3,31,41,47,93,99,105,115,119,125,149],
  [3,93,105,107,111,115,125],
  [47,51,79,115,119],
  [45,47,51,115,119],
  [3,47,51,93,105,107,115,119,125,129],
  [3,47,93,105,107,115,119,125,129],
  [3,47,93,105,107,115,125,129],
  [3,23,49,84,107,125,129],
  [29,41,99,125,127,129],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[114]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 102 := by decide +kernel

def hints0 : List (List ℕ) := [
  [72,71,24,65,33,55,14],
  [44,81,32,68,35,57,21],
  [2,91,102,103,94,43,89,40,97,18,80,79,34,55,17,73,24,67,65,37,58,30,86,26,54,12,59,10,81,13,60,4,101,3],
  [104,69,35,57,21,81,44,94,43,89,87,40,97,22,73,17],
  [41,95,42,84,82,1,61,7,53,105,62,29,58,38,75,74,37,66,65,24,73,71,17,97,96,40,89,43,94,32,70,20,56,28,78,16,60,15,59,4,101,3],
  [38,74,37,65,24,95,23],
  [22,87,43,94,44,81,21],
  [107,58,30,72,29,63,108,57,35,69,68,27,56,2,91,102,95,23,76,14,55,33,66,65,19,81,46,93,45,88,40,98,97,17,61,16,60,5,99,4],
  [109,73,71,103,94,43,89,40,98,97,30,58,38,75,74,37,66,23,95,42,84,17,61,16,60,4,99,5,63,31,78,25,54,11,92,90,14,55,34,79,18,53,8],
  [110,82,42,95,23,76,74,0,60,16,98,96,40,89,88,45,93,46,81,43,94,39,69,68,32,72,71,27,56,22,57,36,77,19,65,37,58,29,63,17,61,15,59,5,100,3],
  [75,74,11,92,2,70,27,56,20,87,45,93,46,81,19],
  [46,93,45,88,18,79,34,55,13],
  [52,51,50,49,48,47,106,85,111,64,62,29,58,37,65,25,54,9,59,112,38,83,82,0,60,6,53,113,81,19,56,27,70,10,61,5,100,3]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 102 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 102) : Known a db 115 :=
  extend proof0 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p102 : Known a db 102 := by
    rw [← size]
    exact start derived sat
  have p115 := apply0 a p102
  exact finish ends p115

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {1,2,4} (base M2)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T2x22

namespace Label18
open SimpleGraph Finset

def chosen2 : Rows := {{0,1,2},{0,1,3},{0,1,4},{1,2,4}}
def maps2 : List (Fin 7 → Fin 7) := [![0,1,2,3,4,5,6],![3,2,1,0,5,4,6],![0,1,2,3,5,6,4],![0,1,2,3,5,4,6],![3,2,1,0,4,5,6],![3,2,1,0,5,6,4]]

theorem core2 : ∀ q ∈ chosen2, Reject (insert q (base M2)) := by
  intro q h
  simp only [chosen2,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact T2x7.result
  · exact T2x11.result
  · exact T2x19.result
  · exact T2x22.result

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem three2 : ∀ q ∈ (univ : Row).powersetCard 3,
    Short (base M2) q ∨ Orbit M2 chosen2 maps2 q := by decide +kernel

theorem finish2 : Deny M2 :=
  exclude M2 chosen2 maps2 core2 three2

end Label18

namespace T3x7
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{5,6},{0,1,2}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,8),(0,13),(0,14),(0,15),(0,16),(0,17),(1,6),(1,7),(1,8),(1,10),(1,11),(1,12),(1,15),(1,16),(1,17),(2,5),(2,7),(2,8),(2,9),(2,11),(2,12),(2,13),(2,14),(2,17),(3,5),(3,6),(3,8),(3,9),(3,10),(3,12),(3,14),(3,16),(4,5),(4,6),(4,7),(4,9),(4,10),(4,11),(4,13),(4,15),(5,10),(5,11),(5,12),(5,15),(5,16),(5,17),(6,9),(6,11),(6,12),(6,13),(6,14),(6,17),(7,9),(7,10),(7,12),(7,14),(7,16),(8,9),(8,10),(8,11),(8,13),(8,15),(9,15),(9,16),(9,17),(10,13),(10,14),(10,17),(11,14),(11,16),(12,13),(12,15),(13,16),(13,18),(14,15),(14,18),(15,18),(16,18),(17,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,5,15,0,6,46),(0,5,16,0,7,47),(0,5,17,0,8,48),(0,6,13,1,4,52),(0,6,14,1,5,53),(0,6,17,1,8,54),(0,7,14,2,5,58),(0,7,16,2,7,59),(0,8,13,3,4,63),(0,8,15,3,6,64),(0,14,15,5,6,77),(1,6,11,9,13,50),(1,6,17,9,17,54),(1,7,10,10,12,56),(1,7,12,10,14,57),(1,7,16,10,16,59),(1,8,10,11,12,61),(1,8,11,11,13,62),(1,8,15,11,15,64),(1,10,17,12,17,70),(1,11,16,13,16,72),(1,12,15,14,15,74),(2,5,11,18,22,44),(2,5,12,18,23,45),(2,5,17,18,26,48),(2,7,9,19,21,55),(2,7,12,19,23,57),(2,7,14,19,25,58),(2,8,9,20,21,60),(2,8,11,20,22,62),(2,8,13,20,24,63),(2,9,17,21,26,67),(2,11,14,22,25,71),(2,12,13,23,24,73),(3,5,10,27,31,43),(3,5,12,27,32,45),(3,5,16,27,34,47),(3,6,9,28,30,49),(3,6,12,28,32,51),(3,6,14,28,33,53),(3,8,9,29,30,60),(3,8,10,29,31,61),(3,9,16,30,34,66),(3,10,14,31,33,69),(4,5,10,35,39,43),(4,5,11,35,40,44),(4,5,15,35,42,46),(4,6,9,36,38,49),(4,6,11,36,40,50),(4,6,13,36,41,52),(4,7,9,37,38,55),(4,7,10,37,39,56),(4,9,15,38,42,65),(4,10,13,39,41,68),(5,10,17,43,48,70),(5,11,16,44,47,72),(5,12,15,45,46,74),(6,9,17,49,54,67),(6,11,14,50,53,71),(6,12,13,51,52,73),(7,9,16,55,59,66),(7,10,14,56,58,69),(8,9,15,60,64,65),(8,10,13,61,63,68),(13,16,18,75,76,80)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({0,1,5,9,18},[0]),({0,2,6,10,18},[1]),({0,3,7,11,18},[2]),({0,4,8,12,18},[3]),({1,3,5,7,13},[10,27]),({1,4,5,8,14},[11,35]),({2,3,6,7,15},[19,28]),({2,4,6,8,16},[20,36]),({3,4,7,8,17},[29,37]),({0,1,2,9,10},[12,21]),({1,3,9,11,13},[13,30]),({0,3,9,11,13},[4,30]),({0,1,9,11,13},[4,13]),({1,4,9,12,14},[14,38]),({0,4,9,12,14},[5,38]),({0,1,9,12,14},[5,14]),({2,3,10,11,15},[22,31]),({0,3,10,11,15},[6,31]),({0,2,10,11,15},[6,22]),({2,4,10,12,16},[23,39]),({0,4,10,12,16},[7,39]),({0,2,10,12,16},[7,23]),({3,4,11,12,17},[32,40]),({0,4,11,12,17},[8,40]),({0,3,11,12,17},[8,32]),({1,2,3,13,15},[15,24]),({1,2,4,14,16},[16,25]),({3,4,13,14,17},[33,41]),({1,4,13,14,17},[17,41]),({1,3,13,14,17},[17,33]),({3,4,15,16,17},[34,42]),({2,4,15,16,17},[26,42]),({2,3,15,16,17},[26,34]),({5,7,9,11,13},[44,55]),({5,8,9,12,14},[45,60]),({6,7,10,11,15},[50,56]),({6,8,10,12,16},[51,61]),({7,8,11,12,17},[57,62]),({5,6,7,13,15},[46,52]),({5,6,8,14,16},[47,53]),({7,8,13,14,17},[58,63]),({5,8,13,14,17},[48,63]),({5,7,13,14,17},[48,58]),({7,8,15,16,17},[59,64]),({6,8,15,16,17},[54,64]),({6,7,15,16,17},[54,59]),({9,10,11,13,15},[65,68]),({9,10,12,14,16},[66,69]),({11,12,13,14,17},[71,73]),({9,12,13,14,17},[67,73]),({9,11,13,14,17},[67,71]),({11,12,15,16,17},[72,74]),({10,12,15,16,17},[70,74]),({10,11,15,16,17},[70,72]),({13,14,15,16,17},[75,77]),({4,6,8,12,16,18},[36,51,80]),({3,5,7,11,13,18},[27,44,76]),({1,5,6,9,10,18},[9,12,43,49]),({2,5,6,9,10,18},[18,21,43,49])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [45,47,55,61,65,77,79,81,95,127],
  [1,27,29,45,47,61,63,65,77,81,95,127],
  [29,45,47,65,77,81,101,107,127],
  [27,39,47,61,65,77,81,113],
  [1,7,27,29,45,47,61,65,77,81,127,129],
  [27,39,45,47,61,65,77,81],
  [45,53,61,65,79,113,119],
  [1,5,7,16,27,29,45,47,61,77,127],
  [45,61,65,79,113,117,119],
  [27,29,33,47,77,79,101,119],
  [27,29,45,47,61,63,65,77,79,117,119,127],
  [27,45,47,61,77,79,81,119,129,133],
  [1,3,5,7,27,29,45,47,61,77,127],
  [27,29,61,63,65,79,81,113],
  [1,3,5,7,27,29,45,61,77,127],
  [7,45,53,61,65,79,113,123],
  [7,31,77,81,123,129],
  [1,3,5,7,27,45,61,77,127],
  [27,47,61,63,65,77,79,81,113],
  [5,18,27,31,47,61,63,77,81,101,123,127],
  [1,3,5,7,77,127],
  [7,27,47,53,61,65,77,79,81,113],
  [3,7,29,47,53,61,65,77,79,81,85,113,117,133,137],
  [7,27,36,45,47,53,61,65,77,81,97,129],
  [3,5,7,29,47,61,65,77,81,97,113,117],
  [7,27,29,36,45,47,53,61,65,77,79,81,97,101],
  [7,18,27,29,47,53,61,65,77,79,81,97,101,117],
  [7,18,27,29,41,47,61,65,77,79,81,97,101,117],
  [5,7,27,29,41,47,61,65,77,81,97,101,117],
  [1,3,5,7,29,47,61,65,77,81,97,117],
  [29,45,61,63,65,79,81,97,101,107,109,129],
  [1,3,5,7,29,61,65,77,81,97,117],
  [27,29,45,47,134],
  [25,63,77,81,123],
  [27,45,47,53,63,65,77,81,97,117,135],
  [5,27,29,45,47,63,65,77,81,93,97,117],
  [53,63,77,79,81,107,123],
  [77,79,93,97,109,129,144],
  [1,3,5,7,77],
  [18,27,29,41,45,47,61,63,86,97,141],
  [7,27,29,47,61,63,65,79,81,95,97,127],
  [29,45,47,54,95,97,98,105,109,119,151],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[166]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 124 := by decide +kernel

def hints0 : List (List ℕ) := [
  [36,95,52,111,63,101,38,71,35,99,40,73,51,100,48,72,29,102,26],
  [1,85,124,69,14,102,29,72,48,100,51,73,41,101,38,71,17,70,45,98,25,74,13],
  [58,115,113,48,72,33,90,29,102,26,71,39,94,38,101,63,111,52,96,31,74,21,117,19],
  [26,102,17,70,45,98,50,73,40,99,35,69,25,74,13],
  [9,82,125,104,126,100,127,71,39,92,38,101,63,111,62,99,41,73,50,98,45,70,18,90,33,113,32,91,30,72,49,103,56,116,20],
  [127,100,48,72,29,102,26],
  [51,73,40,99,35,69,15,91,32,115,31,74,13],
  [89,88,128,108,7,85,129,71,38,101,63,111,52,96,130,100,126,104,124,69,48,72,29,102,14],
  [130,97,61,112,42],
  [20,118,116,21,90,33,114,113,58,104,15,69,36,97,95,52,111,53,93,31,74,19],
  [132,100,133,91,32,115,113,33,90,27,71,38,101,63,111,52,96,95,42,112,43,94,31,74,21,117,19],
  [60,98,45,70,42,97,95,52,111,53,93,18,90,33,114,113,32,91,31,74,20,118,19],
  [131,5,110,109,9,82,7,85,2,107,134,87,135,112,61,100,133,91,43,94,92,53,111,52,96,32,115,113,33,90,31,74,21,117,19],
  [51,73,41,101,40,99,38,71,35,69,14,102,17,70,45,98,25,74,13],
  [136,86,84,7,110,108,9,82,5,89,88,1,104,137,100,58,115,113,48,72,30,90,21,117,18,70,45,98,50,73,41,101,59,103,46,96,95,42,112,43,94,31,74,19],
  [130,108,51,73,41,82,9],
  [18,70,45,98,50,73,41,82,9],
  [138,80,6,107,4,104,2,89,88,1,86,129,85,124,71,69,38,101,63,111,52,96,139,100,48,72,30,90,140,108,15,91,32,115,31,74,16,70,45,98,50,73,41,82,10,119,120,121,64],
  [127,71,51,73,41,101,38],
  [63,111,52,96,41,73,50,98,45,70,17,102,26,71,37,16,74,31,115,58,104,55,118,116,21,80,6,107,122,54]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 124 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 124) : Known a db 144 :=
  extend proof0 h

def hints20 : List (List ℕ) := [
  [8,77,76,141,83,81,9,109,108,7,86,85,5,89,88,0,103,142,100,48,72,30,90,11,143,101,59,114,57,38,71,26,102,17,70,45,98,60,112,50,73,44,43,92,53,111,52,96,40,99,31,123,23],
  [142,127,81,139,101,71,38],
  [53,92,51,73,40,99,35,69,13,74,31,114,33,90,21,116,145,77,3,103,46,70,18,108,60,98,55,104,39,71,27,91,15],
  [129,71,38,101,140,90,37,33,114,113,32,91,31,123,54,118,20],
  [61,112,42,97,95,52,111,24,146,85,7,110,108,9,83,82,147,77,3,103,46,70,18,90,33,114,57,31,123,74,34,69,13],
  [147,129,108,133,91,71,37,32,115,113,33,90,31,123,54,117,21],
  [24,149,83,81,9,108,133,91,27,71,38,101,41,73,50,98,45,70,37,16,122,74,54,118,55,104,58,115,31],
  [150,97,96,52,111,53,92,42,112,43,81,129,71,39,104,36,69,29,102,14],
  [11,151,85,7,108,9,83,129,82,71,38,101,140,90,41,73,50,98,37,33,113,58,104,55,118,54,122,22,147,97,42,112,43,94,19],
  [148,100,48,72,152,77,3,103,0,83,82,29,102,26,71,38,101,41,73,50,98,45,70,16,74,28,99,35,69,14],
  [58,115,57,48,72,29,102,14,69,35,99,62,111,53,92,43,112,42,97,34,31,123,24],
  [153,86,84,7,110,108,9,83,82,1,104,154,100,61,112,51,73,42,97,139,101,95,52,111,53,93,40,99,35,69,14,102,29,72,47,13,74,31,114,59,103,56,117,54,122,12],
  [115,114,33,90,32,91,21,116,20],
  [41,73,50,98,45,70,16],
  [31,74,24,157,101,38,71,27,91,26,102,29,72,47,123,54,118,20],
  [156,158,97,96,52,111,46,70,17,102,26,71,38,101,157,74,14,69,36,104,39,94,92,53,85,35,99,34,28,72,47,122,12,110,7],
  [157,74,41,73,51,100,58,115,31],
  [118,116,56,99,62,111,54,53,93,19,74,28,72,47,122,12],
  [144,106,105,6,80,2,89,88,155,76,75,3,103,0,83,82,159,86,84,7,110,108,1,104,161,20,91,27,71,39,92,53,111,52,96,160,101,38],
  [156,29,102,26,71,37,122,19,94,43,112,42,97,31,123,24]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof20 : verify db 144 hints20 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply20 (a : ℕ → Bool) (h : Known a db 144) : Known a db 164 :=
  extend proof20 h

def hints40 : List (List ℕ) := [
  [137,100,48,72,30,90,21,117,116,55,98,54,11,163,83,9,108,60,112,43,94,19,122,74,37,71,25],
  [69,15,91,32,113,59,33,90,21,117,116,55,121,64,120,54,49,93,19,122,12],
  [68,67,66,65,162,79,78,6,107,105,8,77,76,4,104,2,89,88,1,86,85,164,82,81,156,10,119,9,109,108,57,0,103,165,36,97,130,100,48,72,31,30,90,24,123,54,117,21]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof40 : verify db 164 hints40 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply40 (a : ℕ → Bool) (h : Known a db 164) : Known a db 167 :=
  extend proof40 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p124 : Known a db 124 := by
    rw [← size]
    exact start derived sat
  have p144 := apply0 a p124
  have p164 := apply20 a p144
  have p167 := apply40 a p164
  exact finish ends p167

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {0,1,2} (base M3)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T3x7

namespace T3x11
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{5,6},{0,1,3}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,8),(0,13),(0,14),(0,15),(0,16),(0,17),(1,6),(1,7),(1,8),(1,10),(1,11),(1,12),(1,15),(1,16),(1,17),(2,5),(2,7),(2,8),(2,9),(2,11),(2,12),(2,13),(2,14),(2,17),(3,5),(3,6),(3,8),(3,9),(3,10),(3,12),(3,14),(3,16),(4,5),(4,6),(4,7),(4,9),(4,10),(4,11),(4,13),(4,15),(5,10),(5,11),(5,12),(5,15),(5,16),(5,17),(6,9),(6,11),(6,12),(6,13),(6,14),(6,17),(7,9),(7,10),(7,12),(7,14),(7,16),(8,9),(8,10),(8,11),(8,13),(8,15),(9,15),(9,16),(9,17),(10,13),(10,14),(10,17),(10,18),(11,14),(11,16),(11,18),(12,13),(12,15),(12,18),(13,16),(14,15),(15,18),(16,18),(17,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,5,15,0,6,46),(0,5,16,0,7,47),(0,5,17,0,8,48),(0,13,16,4,7,78),(0,14,15,5,6,79),(1,6,11,9,13,50),(1,6,12,9,14,51),(1,6,17,9,17,54),(1,7,10,10,12,56),(1,7,12,10,14,57),(1,7,16,10,16,59),(1,8,10,11,12,61),(1,8,11,11,13,62),(1,8,15,11,15,64),(1,10,17,12,17,70),(1,11,16,13,16,73),(1,12,15,14,15,76),(2,5,11,18,22,44),(2,5,12,18,23,45),(2,5,17,18,26,48),(2,7,9,19,21,55),(2,7,12,19,23,57),(2,7,14,19,25,58),(2,8,9,20,21,60),(2,8,11,20,22,62),(2,8,13,20,24,63),(2,9,17,21,26,67),(2,11,14,22,25,72),(2,12,13,23,24,75),(3,5,12,27,32,45),(3,5,16,27,34,47),(3,6,12,28,32,51),(3,6,14,28,33,53),(3,8,9,29,30,60),(3,8,10,29,31,61),(3,9,16,30,34,66),(3,10,14,31,33,69),(4,5,11,35,40,44),(4,5,15,35,42,46),(4,6,11,36,40,50),(4,6,13,36,41,52),(4,7,9,37,38,55),(4,7,10,37,39,56),(4,9,15,38,42,65),(4,10,13,39,41,68),(5,11,16,44,47,73),(5,12,15,45,46,76),(6,11,14,50,53,72),(6,12,13,51,52,75),(7,9,16,55,59,66),(7,10,14,56,58,69),(8,9,15,60,64,65),(8,10,13,61,63,68),(11,16,18,73,74,81),(12,15,18,76,77,80)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({0,1,5,9,18},[0]),({3,5,7,13,18},[27]),({1,5,7,13,18},[10]),({4,5,8,14,18},[35]),({1,5,8,14,18},[11]),({1,2,5,6,18},[9,18]),({2,3,6,7,15},[19,28]),({2,4,6,8,16},[20,36]),({3,4,7,8,17},[29,37]),({0,1,2,9,10},[12,21]),({1,3,9,11,13},[13,30]),({0,3,9,11,13},[4,30]),({0,1,9,11,13},[4,13]),({1,4,9,12,14},[14,38]),({0,4,9,12,14},[5,38]),({0,1,9,12,14},[5,14]),({2,3,10,11,15},[22,31]),({0,3,10,11,15},[6,31]),({0,2,10,11,15},[6,22]),({2,4,10,12,16},[23,39]),({0,4,10,12,16},[7,39]),({0,2,10,12,16},[7,23]),({3,4,11,12,17},[32,40]),({0,4,11,12,17},[8,40]),({0,3,11,12,17},[8,32]),({1,2,3,13,15},[15,24]),({1,2,4,14,16},[16,25]),({3,4,13,14,17},[33,41]),({1,4,13,14,17},[17,41]),({1,3,13,14,17},[17,33]),({3,4,15,16,17},[34,42]),({2,4,15,16,17},[26,42]),({2,3,15,16,17},[26,34]),({5,7,9,11,13},[44,55]),({5,8,9,12,14},[45,60]),({6,7,10,11,15},[50,56]),({6,8,10,12,16},[51,61]),({7,8,11,12,17},[57,62]),({5,6,7,13,15},[46,52]),({5,6,8,14,16},[47,53]),({7,8,13,14,17},[58,63]),({5,8,13,14,17},[48,63]),({5,7,13,14,17},[48,58]),({7,8,15,16,17},[59,64]),({6,8,15,16,17},[54,64]),({6,7,15,16,17},[54,59]),({9,10,11,13,15},[65,68]),({9,10,12,14,16},[66,69]),({11,12,13,14,17},[72,75]),({9,12,13,14,17},[67,75]),({9,11,13,14,17},[67,72]),({11,12,15,16,17},[73,76]),({10,12,15,16,17},[70,76]),({10,11,15,16,17},[70,73]),({13,14,15,16,17},[78,79]),({1,5,9,11,13,18},[13,44,74]),({2,4,8,14,16,18},[20,25,81]),({1,5,9,12,14,18},[14,45,77]),({2,3,7,13,15,18},[19,24,80])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [21,23,65,81,111,117,119,121],
  [1,9,11,21,23,55,59,65,73,77,81,111,121],
  [1,21,23,55,59,65,71,81,97,111,121],
  [1,9,11,21,61,65,71,73,75,81,111,121],
  [1,21,23,55,71,97],
  [43,68,71,103],
  [43,49,55,57,69,71,73,91,113,123,133],
  [21,23,43,49,55,57,71,73,113,123,127,129,133],
  [21,23,55,71,73,81,117,127],
  [9,11,21,43,82,107,115,117],
  [1,21,23,43,55,65,69,71,73,117,121,127,133],
  [1,21,23,43,55,65,71,73,113,117,121,127],
  [21,43,71,73,101,107,117,121,127],
  [1,21,23,43,55,65,71,73,117,121,127],
  [25,33,73,101,103,105,163],
  [1,21,23,55,71,73,117,127],
  [21,23,41,43,57,71,91,101,107,109,127],
  [21,23,41,43,51,55,57,71,109,117,119,127],
  [25,31,57,101,103,107,161],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[133]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 114 := by decide +kernel

def hints0 : List (List ℕ) := [
  [49,102,50,90,39,62,23,64,11,91,31,61,22,81,10],
  [39,90,8,64,20,61,31,91,34,72,4,109,3,76,0,93,40,82,32,94,30,87,85,43,101,52,95,114,98,26,104,28,80,13],
  [33,66,65,12,92,9,70,68,115,62,23,64,11,91,8,90,5,60,19,87,86,38,93,48,103,47,94,30],
  [39,90,42,75,8,64,20,61,31,91,3,109,4,73,1,94,32,82,40,93,38,86,85,35,102,50,95,52,101,51,98,26,105,27,81,10],
  [2,79,78,37,88,29,89,116,63,41,69,68,9,92,12,67,65,117,62,23,64,11,91,8,90,6,60,19,87,86,38,93,48,103,47,94,30],
  [87,85,38,93,48,104,26],
  [35,65,30,94,32,82,40,93,46,106,38,86,26,105,104,28,74,42,63,34,71,27,81,15],
  [52,101,51,89,120,87,85,43,69,68,26,104,28,76,74,42,63,34,72,9,92,12,67,4,109,3],
  [39,90,50,102,37,88,49,98,13,80,8,64,20,61,121,91,119,35,66,65,30,94,32,82,40,93,38,86,26,105,104,28,76,74,44,101,51,89,46,106,15,81,27,73,12,92,9,70,4,109,3],
  [83,82,32,61,22,81,21,76,20,88,10,100,7,60,17,73,4,109,3],
  [35,66,65,30,94,12,92,9,70,123,40,93,38,86,26,105,0,73,27,81,10,98,51,101,52,91,44,74,31,61,21],
  [50,102,124,119,91,87,85,52,101,51,98,49,88,43,68,38,93,40,82,26,105,104,10,81,27,71,34,63,42,74,28,80,22,61,32,94,45,106,16],
  [47,105,103,26,86,38,93,48,91,52,101,51,98,40,82,32,61,22,81,10],
  [125,90,126,94,30,119,91,87,85,52,101,51,98,43,69,68,38,93,40,82,26,105,104,10,81,27,73,71,36,102,49,88,45,106,16,80,28,76,9,92,12,67,4,109,3],
  [48,103,47,94,40,83,14,108,53,45,110,15],
  [122,77,29,89,127,64,11,91,31,61,22,81,10,100,98,51,101,13,80,25,8,90,111,128,93,38,85,30,94,47,103,28,74,44,83,82,14,108,53,15,110,65,35,102,36,71,17,60,7],
  [47,105,103,32,84,26,86,38,93,48,91,52,101,43,69,68,9,92,24,73,12,67,7,60,18,76,4,109,3],
  [23,89,29,77,37,88,49,102,50,90,130,94,30,119,91,87,85,52,101,43,69,68,26,105,27,73,71,36,84,9,92,12,67,7,60,18,76,4,109,3],
  [47,103,48,93,32,84,14,107,54,46,112,16],
  [59,58,57,56,55,118,97,96,129,62,25,80,13,99,98,10,81,22,61,131,64,11,91,31,77,37,88,49,102,50,90,113,132,94,30,85,38,93,48,103,27,71,36,84,82,14,107,54,16,112,68,43,101,44,74,18,60,7]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 114 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 114) : Known a db 134 :=
  extend proof0 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p114 : Known a db 114 := by
    rw [← size]
    exact start derived sat
  have p134 := apply0 a p114
  exact finish ends p134

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {0,1,3} (base M3)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T3x11

namespace T3x25
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{5,6},{0,3,4}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,8),(0,13),(0,14),(0,15),(0,16),(0,17),(1,6),(1,7),(1,8),(1,10),(1,11),(1,12),(1,15),(1,16),(1,17),(2,5),(2,7),(2,8),(2,9),(2,11),(2,12),(2,13),(2,14),(2,17),(3,5),(3,6),(3,8),(3,9),(3,10),(3,12),(3,14),(3,16),(4,5),(4,6),(4,7),(4,9),(4,10),(4,11),(4,13),(4,15),(5,10),(5,11),(5,12),(5,15),(5,16),(5,17),(6,9),(6,11),(6,12),(6,13),(6,14),(6,17),(7,9),(7,10),(7,12),(7,14),(7,16),(7,18),(8,9),(8,10),(8,11),(8,13),(8,15),(8,18),(9,15),(9,16),(9,17),(10,13),(10,14),(10,17),(11,14),(11,16),(11,18),(12,13),(12,15),(12,18),(13,16),(14,15),(17,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,13,16,4,7,79),(0,14,15,5,6,80),(1,10,17,12,17,72),(1,11,16,13,16,74),(1,12,15,14,15,77),(2,9,17,21,26,69),(2,11,14,22,25,73),(2,12,13,23,24,76),(3,9,16,30,34,68),(3,10,14,31,33,71),(4,9,15,38,42,67),(4,10,13,39,41,70)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({0,2,9,10,18},[21]),({0,1,9,10,18},[12]),({2,3,13,15,18},[24]),({1,3,13,15,18},[15]),({2,4,14,16,18},[25]),({1,4,14,16,18},[16]),({1,3,9,11,13},[13,30]),({0,3,9,11,13},[4,30]),({0,1,9,11,13},[4,13]),({1,4,9,12,14},[14,38]),({0,4,9,12,14},[5,38]),({0,1,9,12,14},[5,14]),({2,3,10,11,15},[22,31]),({0,3,10,11,15},[6,31]),({0,2,10,11,15},[6,22]),({2,4,10,12,16},[23,39]),({0,4,10,12,16},[7,39]),({0,2,10,12,16},[7,23]),({3,4,13,14,17},[33,41]),({1,4,13,14,17},[17,41]),({1,3,13,14,17},[17,33]),({3,4,15,16,17},[34,42]),({2,4,15,16,17},[26,42]),({2,3,15,16,17},[26,34]),({9,10,11,13,15},[67,70]),({9,10,12,14,16},[68,71]),({11,12,13,14,17},[73,76]),({9,12,13,14,17},[69,76]),({9,11,13,14,17},[69,73]),({11,12,15,16,17},[74,77]),({10,12,15,16,17},[72,77]),({10,11,15,16,17},[72,74]),({13,14,15,16,17},[79,80])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [25,31,79,85,148],
  [25,31,33,63,69,79,85],
  [25,33,63,69,154],
  [13,25,31,33,43,51,152],
  [8,25,31,33,43,51,79],
  [13,25,31,33,43,49,51],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[51]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 45 := by decide +kernel

def hints0 : List (List ℕ) := [
  [43,41,4,21,10,36,11,31,2],
  [45,3,18,8,37,9,32,30,11,36,10,21,4,42,2],
  [42,41,3,18,8,37,9,32,2],
  [39,38,6,24,5,35,34,46,28,47,4,23,1,44,0,20,19,8,37,9,32,3,43,2],
  [20,19,3,45,43,34,33,8,37,5,40,6,24,9,32,2],
  [48,7,29,27,49,0,44,1,23,22,4,42,2,31,11,36,10,34,33,47,24,6,40,5],
  [17,16,15,14,13,12,50,26,25,6,40,38,7,27,5,35,34,46]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 45 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 45) : Known a db 52 :=
  extend proof0 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p45 : Known a db 45 := by
    rw [← size]
    exact start derived sat
  have p52 := apply0 a p45
  exact finish ends p52

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {0,3,4} (base M3)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T3x25

namespace T3x26
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{5,6},{1,3,4}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,8),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,6),(1,7),(1,8),(1,10),(1,11),(1,12),(1,15),(1,16),(1,17),(2,5),(2,7),(2,8),(2,9),(2,11),(2,12),(2,13),(2,14),(2,17),(3,5),(3,6),(3,8),(3,9),(3,10),(3,12),(3,14),(3,16),(3,18),(4,5),(4,6),(4,7),(4,9),(4,10),(4,11),(4,13),(4,15),(4,18),(5,10),(5,11),(5,12),(5,15),(5,16),(5,17),(6,9),(6,11),(6,12),(6,13),(6,14),(6,17),(7,9),(7,10),(7,12),(7,14),(7,16),(8,9),(8,10),(8,11),(8,13),(8,15),(9,15),(9,16),(9,17),(10,13),(10,14),(10,17),(11,14),(11,16),(11,18),(12,13),(12,15),(12,18),(13,16),(14,15),(17,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,13,16,4,7,80),(0,14,15,5,6,81),(1,6,11,10,14,53),(1,6,12,10,15,54),(1,6,17,10,18,57),(1,7,10,11,13,59),(1,7,12,11,15,60),(1,7,16,11,17,62),(1,8,10,12,13,64),(1,8,11,12,14,65),(1,8,15,12,16,67),(1,10,17,13,18,73),(1,11,16,14,17,75),(1,12,15,15,16,78),(2,5,11,19,23,47),(2,5,12,19,24,48),(2,5,17,19,27,51),(2,7,9,20,22,58),(2,7,12,20,24,60),(2,7,14,20,26,61),(2,8,9,21,22,63),(2,8,11,21,23,65),(2,8,13,21,25,66),(2,9,17,22,27,70),(2,11,14,23,26,74),(2,12,13,24,25,77),(3,5,10,28,32,46),(3,5,16,28,35,50),(3,6,9,29,31,52),(3,6,14,29,34,56),(3,8,9,30,31,63),(3,8,10,30,32,64),(3,9,16,31,35,69),(3,10,14,32,34,72),(4,5,10,37,41,46),(4,5,15,37,44,49),(4,6,9,38,40,52),(4,6,13,38,43,55),(4,7,9,39,40,58),(4,7,10,39,41,59),(4,9,15,40,44,68),(4,10,13,41,43,71),(5,10,17,46,51,73),(5,11,16,47,50,75),(5,12,15,48,49,78),(6,9,17,52,57,70),(6,11,14,53,56,74),(6,12,13,54,55,77),(7,9,16,58,62,69),(7,10,14,59,61,72),(8,9,15,63,67,68),(8,10,13,64,66,71)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({6,7,13,15,18},[55]),({5,7,13,15,18},[49]),({6,8,14,16,18},[56]),({5,8,14,16,18},[50]),({1,2,5,6,18},[10,19]),({1,3,5,7,13},[11,28]),({1,4,5,8,14},[12,37]),({2,3,6,7,15},[20,29]),({2,4,6,8,16},[21,38]),({3,4,7,8,17},[30,39]),({0,1,2,9,10},[13,22]),({1,3,9,11,13},[14,31]),({0,3,9,11,13},[4,31]),({0,1,9,11,13},[4,14]),({1,4,9,12,14},[15,40]),({0,4,9,12,14},[5,40]),({0,1,9,12,14},[5,15]),({2,3,10,11,15},[23,32]),({0,3,10,11,15},[6,32]),({0,2,10,11,15},[6,23]),({2,4,10,12,16},[24,41]),({0,4,10,12,16},[7,41]),({0,2,10,12,16},[7,24]),({1,2,3,13,15},[16,25]),({1,2,4,14,16},[17,26]),({3,4,13,14,17},[34,43]),({1,4,13,14,17},[18,43]),({1,3,13,14,17},[18,34]),({3,4,15,16,17},[35,44]),({2,4,15,16,17},[27,44]),({2,3,15,16,17},[27,35]),({5,6,9,10,18},[46,52]),({5,7,9,11,13},[47,58]),({5,8,9,12,14},[48,63]),({6,7,10,11,15},[53,59]),({6,8,10,12,16},[54,64]),({7,8,11,12,17},[60,65]),({7,8,13,14,17},[61,66]),({5,8,13,14,17},[51,66]),({5,7,13,14,17},[51,61]),({7,8,15,16,17},[62,67]),({6,8,15,16,17},[57,67]),({6,7,15,16,17},[57,62]),({9,10,11,13,15},[68,71]),({9,10,12,14,16},[69,72]),({11,12,13,14,17},[74,77]),({9,12,13,14,17},[70,77]),({9,11,13,14,17},[70,74]),({11,12,15,16,17},[75,78]),({10,12,15,16,17},[73,78]),({10,11,15,16,17},[73,75]),({13,14,15,16,17},[80,81])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [29,47,63,83,99,113,149],
  [47,49,63,101,103,111,156],
  [51,65,111,119,145],
  [49,63,65,99,105,117,147],
  [51,59,63,111,113,147],
  [31,70,99,103,141],
  [51,63,71,101,111,119,125,149],
  [31,51,70,99,111,141,147],
  [31,49,51,63,99,101,111,113,141,147],
  [49,63,99,101,103,111,117,147,156],
  [49,63,99,105,111,117,147],
  [33,63,99,117,139],
  [33,49,68,99,111,141,147],
  [31,49,63,99,101,111,113,141,147],
  [31,49,63,99,101,111,113,147],
  [51,63,71,101,111,113,117,119],
  [31,49,63,99,101,111,113],
  [49,51,63,99,101,111,113,117,119,141,147],
  [11,15,43,51,63,99,101,111,119,131,141,147,149],
  [11,49,51,63,81,99,101,111,113,147],
  [33,63,69,81,99,105,131,141],
  [33,35,63,65,69,93,99],
  [33,49,63,81,99,111,113,141,147],
  [49,63,81,99,101,111,119,145,147],
  [11,49,63,81,99,101,111,113,147],
  [49,63,99,101,111,113],
  [15,23,43,63,99,103,141,145,147],
  [23,63,105,123,141],
  [15,43,63,71,83,99,101,111,113,141,147],
  [63,70,83,99,101,111,113,141,147],
  [15,63,83,99,101,111,113,141,147],
  [31,47,81,101,122,129,147],
  [15,63,83,99,101,111,113,147],
  [23,63,105,127,129,141],
  [45,111,113,117,127],
  [63,99,101,111,113],
  [45,81,99,101,105,111,113,141,143,147],
  [68,99,111,133,141,143,147],
  [9,29,45,99,101,111,113,141,147],
  [27,29,43,99,101,122,135],
  [27,29,41,43,87,99,101,114],
  [23,27,35,111,113,127,133],
  [9,29,99,101,111,113,141,147],
  [27,99,101,119,129],
  [9,29,101,119,129,149,151],
  [37,77,95,119,124,127,129,147,155,157],
  [41,53,77,119,129,147,149,155,157],
  [9,29,99,101,111,113,147],
  [27,29,53,99,101,111,117,119],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[153]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 104 := by decide +kernel

def hints0 : List (List ℕ) := [
  [46,86,39,61,30,85,44,100,24,76,12],
  [101,100,43,84,42,83,28,59,18,88,21,60,37,78,17,62,11],
  [49,89,33,77,37,60,22],
  [28,59,17,62,11,79,33,96,48,94,92,45,98,32,80,35,58,25,75,10],
  [29,77,37,60,28,83,42,90,22],
  [82,80,35,58,23,62,16,56,8,87,3],
  [32,96,106,69,27,57,24,76,7],
  [109,90,82,23,62,22,60,37,78,11],
  [25,97,46,86,111,110,94,45,83,42,91,49,96,32],
  [105,69,107,83,42],
  [107,69,28,59,18,88,21,60,37,78,17,62,11],
  [48,92,32,80,35,58,10],
  [79,77,37,60,11,62,23,81,35,58,20,85,15,56,10,93,4],
  [112,75,13,100,43,84,115,96,116,33,69,29,59,18,88,21,60,37,78,17,62,11],
  [117,99,98,46,86,25,75,13,100,43,84,115,113,96,91,49],
  [32,96,49,89,27,57,22,60,37,77,29,59,17,62,5],
  [118,102,101,44,85,43,84,30,61,38,67,13,75,25,98,97,46,86,39,73,119,109,91,90,82,49,96,48,94,45,83,23,62,22,60,37,77,29,59,19,76,12,65,5,57,26,70,1,103,0],
  [119,114,83,82,42,90,23,62,22,60,37,78,11],
  [22,90,42,83,45,94,110,80,35,58,21,71,9,65,1,103,0],
  [108,59,25,98,97,46,86,18,88,121,84,43,100,44,85,30,61,39,73,122,60,37,78,36,83,42,91,49,96,32,82,23,62,11]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 104 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 104) : Known a db 124 :=
  extend proof0 h

def hints20 : List (List ℕ) := [
  [45,93,36,60,21,69,33,96,32,80,35,58,10],
  [33,96,32,80,35,58,26,57,10,92,7],
  [116,29,59,18,88,124,83,42,91,90,19,76,125,69,21,60,37,78,11,62,23,82,81,40,95,51,87,47,97,46,86,49,96,32],
  [49,91,42,83,114,84,43,100,44,85,36,60,28,59,20,62,18,88,21,69,33,79,11],
  [123,75,126,99,98,47,87,46,86,127,96,115,84,43,100,44,85,32,80,40,95,51,90,42,83,36,60,35,58,20,62,8],
  [120,68,66,128,102,101,44,85,43,84,38,61,30],
  [42,83,45,94,93,28,59,7,76,19,89,22,75,10,58,35,81,23,62,16,56,11,79,33,70,69,21,88,6,68,5,86,2,65,1,103,0],
  [45,94,28,59,19,76,7],
  [32,96,27,57,130,91,90,49,86,46,97,47,87,51,95,131,83,34,58,8,62,23,81,40,67,66,6,88,21,71,9,65,1,103,0],
  [82,80,35,58,23,62,11,78,41,95,40,66,111,109,91,75,13,100,43,84,115,96,49,86,46,97,47,87,8],
  [133,132,60,37,78,77,32,96,33,69,29,59,27,57,11,62,17,84,43,100,44,85,30,61,39,86,46,97,47,87,14,56,4,93,50,95,51,90,89,131,83,42],
  [91,89,51,95,42,83,40,80,36,60,27,57,21,88,6],
  [134,99,98,47,87,46,86,39,61,31,70,69,104,65,30,85,44,100,43,84,0,103,1,68,67,135,49,96,115,75,119,108,80,59,40,95,41,78,17,62,11],
  [131,89,51,95,50,93,45],
  [20,60,37,77,29,59,17],
  [129,74,72,136,102,101,44,85,43,84,30,61,39,86,46,99,97,47,87,138,62,8,58,35,80,34,83,137,57,27],
  [45,94,36,60,20,85,44,100,43,84,48,96,17,59,29,77,41,72,116,75,25,97,46,86,49,89,22],
  [77,41,72,116,75,37,60,22],
  [23,82,81,35,58,27,57,9,88,6,68,66,40,95,140,83,42,91,90,141,29,59,19,76,18,74,72,41,78,17,84,7,94,4,56,14,71,1,103,0],
  [91,89,22,75,10,58,35,81,80,27,57,16,56,5,86,2]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof20 : verify db 124 hints20 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply20 (a : ℕ → Bool) (h : Known a db 124) : Known a db 144 :=
  extend proof20 h

def hints40 : List (List ℕ) := [
  [94,93,143,19,76,12,100,44,85,50,95,41,72,18,88,9,58,35,80,27,57,7],
  [7,92,50,95,51,87,47,97,46,86,5],
  [142,62,11,79,78,37,60,29,59,144,45,83,42,91,90,22,75,19,76,12,100,44,85,13,66,145,57,27,80,40,95,41,72,26,69,21,88,18],
  [8,58,35,80,27,57,5],
  [43,84,12,76,24,71,69,31,61,39,73,38,67,1,103,0],
  [94,92,50,95,51,90,42,83,36,66,13,75,25,72,39,61,31,69,14,56,4],
  [24,69,31,61,39,72,25,75,19,91,42,83,36,66,13],
  [146,99,98,47,87,46,86,147,62,148,100,44,85,138,84,20,60,37,78,77,29,59,149,150,76,7,57,27,80,35,58,9,88,18,74,72,39,61,31,70,69,14,56,4,93,50,95,51,90,42,83,36,67,1,103,0],
  [147,87,47,98,97,24,69,5,57,27,26,83,45,94,93,48,96,49,143,91,109,66,60,36],
  [55,54,53,52,139,64,63,151,102,101,44,85,43,84,138,62,12,76,152,86,46,99,97,47,87,8,58,35,81,2,56,16,90,51,95,50,93,45,83,34,73,72,25,75,13,68,66,38,61,31,70,1,103,0]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof40 : verify db 144 hints40 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply40 (a : ℕ → Bool) (h : Known a db 144) : Known a db 154 :=
  extend proof40 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p104 : Known a db 104 := by
    rw [← size]
    exact start derived sat
  have p124 := apply0 a p104
  have p144 := apply20 a p124
  have p154 := apply40 a p144
  exact finish ends p154

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {1,3,4} (base M3)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T3x26

namespace T3x35
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{5,6},{0,1,5}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,8),(0,13),(0,14),(0,15),(0,16),(0,17),(1,6),(1,7),(1,8),(1,10),(1,11),(1,12),(1,15),(1,16),(1,17),(2,5),(2,7),(2,8),(2,9),(2,11),(2,12),(2,13),(2,14),(2,17),(3,5),(3,6),(3,8),(3,9),(3,10),(3,12),(3,14),(3,16),(4,5),(4,6),(4,7),(4,9),(4,10),(4,11),(4,13),(4,15),(5,10),(5,11),(5,12),(5,15),(5,16),(5,17),(6,9),(6,11),(6,12),(6,13),(6,14),(6,17),(7,9),(7,10),(7,12),(7,14),(7,16),(8,9),(8,10),(8,11),(8,13),(8,15),(9,15),(9,16),(9,17),(9,18),(10,13),(10,14),(10,17),(10,18),(11,14),(11,16),(12,13),(12,15),(12,18),(13,16),(14,15),(14,18),(16,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,5,17,0,8,48),(0,6,17,1,8,54),(0,7,14,2,5,58),(0,7,16,2,7,59),(0,13,16,4,7,78),(0,14,15,5,6,79),(1,6,12,9,14,51),(1,6,17,9,17,54),(1,7,10,10,12,56),(1,7,12,10,14,57),(1,7,16,10,16,59),(1,8,11,11,13,62),(1,8,15,11,15,64),(1,10,17,12,17,71),(1,11,16,13,16,74),(1,12,15,14,15,76),(2,5,12,18,23,45),(2,5,17,18,26,48),(2,7,9,19,21,55),(2,7,12,19,23,57),(2,7,14,19,25,58),(2,8,11,20,22,62),(2,8,13,20,24,63),(2,9,17,21,26,67),(2,11,14,22,25,73),(2,12,13,23,24,75),(3,5,10,27,31,43),(3,5,12,27,32,45),(3,5,16,27,34,47),(3,6,9,28,30,49),(3,6,12,28,32,51),(3,6,14,28,33,53),(3,8,9,29,30,60),(3,8,10,29,31,61),(3,9,16,30,34,66),(3,10,14,31,33,70),(4,5,11,35,40,44),(4,5,15,35,42,46),(4,6,11,36,40,50),(4,6,13,36,41,52),(4,7,9,37,38,55),(4,7,10,37,39,56),(4,9,15,38,42,65),(4,10,13,39,41,69),(5,11,16,44,47,74),(5,12,15,45,46,76),(6,11,14,50,53,73),(6,12,13,51,52,75),(7,9,16,55,59,66),(7,10,14,56,58,70),(8,9,15,60,64,65),(8,10,13,61,63,69),(9,16,18,66,68,81),(10,14,18,70,72,80)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({0,3,7,11,18},[2]),({3,5,7,13,18},[27]),({1,5,7,13,18},[10]),({3,6,7,15,18},[28]),({2,6,7,15,18},[19]),({4,7,8,17,18},[37]),({3,7,8,17,18},[29]),({1,4,5,8,14},[11,35]),({2,4,6,8,16},[20,36]),({0,1,2,9,10},[12,21]),({1,3,9,11,13},[13,30]),({0,1,9,11,13},[4,13]),({1,4,9,12,14},[14,38]),({0,4,9,12,14},[5,38]),({0,1,9,12,14},[5,14]),({2,3,10,11,15},[22,31]),({0,2,10,11,15},[6,22]),({2,4,10,12,16},[23,39]),({0,4,10,12,16},[7,39]),({0,2,10,12,16},[7,23]),({3,4,11,12,17},[32,40]),({0,3,11,12,17},[8,32]),({1,2,3,13,15},[15,24]),({1,2,4,14,16},[16,25]),({3,4,13,14,17},[33,41]),({1,4,13,14,17},[17,41]),({1,3,13,14,17},[17,33]),({3,4,15,16,17},[34,42]),({2,4,15,16,17},[26,42]),({2,3,15,16,17},[26,34]),({5,7,9,11,13},[44,55]),({5,8,9,12,14},[45,60]),({6,7,10,11,15},[50,56]),({6,8,10,12,16},[51,61]),({7,8,11,12,17},[57,62]),({5,6,7,13,15},[46,52]),({5,6,8,14,16},[47,53]),({7,8,13,14,17},[58,63]),({5,8,13,14,17},[48,63]),({5,7,13,14,17},[48,58]),({7,8,15,16,17},[59,64]),({6,8,15,16,17},[54,64]),({6,7,15,16,17},[54,59]),({9,10,11,13,15},[65,69]),({9,10,12,14,16},[66,70]),({11,12,13,14,17},[73,75]),({9,12,13,14,17},[67,75]),({9,11,13,14,17},[67,73]),({11,12,15,16,17},[74,76]),({10,12,15,16,17},[71,76]),({10,11,15,16,17},[71,74]),({13,14,15,16,17},[78,79]),({3,7,13,14,17,18},[33,58,80]),({3,7,10,11,15,18},[31,56,72]),({3,7,9,11,13,18},[30,55,68]),({4,8,15,16,17,18},[42,64,81]),({3,7,15,16,17,18},[34,59,81]),({4,8,13,14,17,18},[41,63,80]),({0,2,6,10,15,18},[1,6,72]),({6,7,9,11,13,15},[49,50,52,55,65]),({5,7,10,11,13,15},[43,44,46,56,69]),({0,1,5,9,13,18},[0,4,68]),({1,2,5,6,13,18},[9,18,24,52]),({1,2,5,6,15,18},[9,15,18,46])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [31,68,71,73,131,135],
  [5,21,27,39,45,55,57,59,75,116,119,127],
  [21,39,45,75,81,111],
  [21,27,39,45,55,57,75,91,127,129],
  [5,21,27,39,45,55,57,59,75,116],
  [52,55,57,71,73],
  [34,55,57,71,73],
  [5,21,27,39,45,55,57,59,75],
  [5,9,17,21,23,55,57,61,73,75,81,98,110],
  [5,21,39,45,55,57,59,75],
  [5,17,21,39,55,57,73,75,81],
  [5,13,17,21,39,41,55,57,63,75,86,111],
  [5,21,23,39,41,75,113],
  [5,21,23,35,39,41,59,104,128],
  [5,13,21,23,39,41,57,59,101,103,107],
  [5,21,23,30,41,53,59,103,153],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[134]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 118 := by decide +kernel

def hints0 : List (List ℕ) := [
  [83,81,42,66,37,89,39,79,23,63,15,103,13],
  [10,77,24,101,99,3,73,72,41,86,25,76,19,88,21,62,38,74,30,87,51,97,33,27,85,50,32,11,61,107,118,28,90,31,106,78,53,98,48,39,89,37,108,109,52],
  [40,66,18,63,9,88,21,62,38,86,8],
  [27,74,120,84,36,61,12,76,22,62,38,86,41,71,25,100,99,24,77,14,104,102,45,89,39,79,78,31,90,28,83,23,63,13],
  [91,119,94,121,85,50,97,51,87,30,74,120,84,36,61,12,76,22,62,38,86,41,71,19,88,11],
  [83,82,37,89,39,78,31,90,28],
  [80,79,39,89,37,81,31,90,28],
  [122,20,77,14,104,102,10,94,2,68,67,40,84,15,76,9,88,21,62,11,61,36,74,30,87,33,27,85,50,97,51,32,108,123,124,13,63,23,101,100,25,71,43,41,107,86,46,90,28,110,52,98,111,53],
  [38,86,41,72,71,8,63,4,105,3,96,94,12,76,25,100,23,83,82,34,98,49,28,90,31,106,78,53,39,1,112,5,67,113,42],
  [125,65,64,32,85,29,27,75,74,120,84,36,61,126,62,21,88,19,73,9,68,3,94,12,76,22,91,2],
  [38,86,41,71,19,88,8,63,18,84,36,61,11,65,64,126,29],
  [40,67,66,18,63,8,5,105,2,93,91,22,76,15,103,102,13,80,79,35,98,48,94,31,90,44,28,110,81,52,12,61,37,0,114,43,72,115,4],
  [41,72,71,19,88,11,64,8,63,3,94,12,76,25,100,23,83,34,98,49,91,22],
  [95,94,10,77,20,91,22,7,3,73,19,88,11,64,32,85,116,16],
  [46,101,99,47,89,31,80,78,131,12,76,25,73,71,43,97,50,85,45,103,102,22,91,20,77,14,65,13,63,23,82,42,67,5,105,4],
  [76,22,92,91,17,2,68,9,88,11,64,32,85,45,117,6],
  [60,59,58,57,56,55,54,127,70,69,33,87,30,75,74,26,128,62,129,84,36,61,130,86,132,90,44,104,102,28,83,81,133,15,66,42,97,12,94,3,72,43,79,131,47,100,23,63,13]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 118 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 118) : Known a db 135 :=
  extend proof0 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p118 : Known a db 118 := by
    rw [← size]
    exact start derived sat
  have p135 := apply0 a p118
  exact finish ends p135

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {0,1,5} (base M3)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T3x35

namespace T3x56
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{5,6},{3,4,5}]
def edges : Array (Fin 19 × Fin 19) := #[(0,5),(0,6),(0,7),(0,8),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,6),(1,7),(1,8),(1,10),(1,11),(1,12),(1,15),(1,16),(1,17),(2,5),(2,7),(2,8),(2,9),(2,11),(2,12),(2,13),(2,14),(2,17),(3,5),(3,6),(3,8),(3,9),(3,10),(3,12),(3,14),(3,16),(4,5),(4,6),(4,7),(4,9),(4,10),(4,11),(4,13),(4,15),(4,18),(5,10),(5,11),(5,12),(5,15),(5,16),(5,17),(6,9),(6,11),(6,12),(6,13),(6,14),(6,17),(7,9),(7,10),(7,12),(7,14),(7,16),(8,9),(8,10),(8,11),(8,13),(8,15),(8,18),(9,15),(9,16),(9,17),(10,13),(10,14),(10,17),(11,14),(11,16),(12,13),(12,15),(12,18),(13,16),(14,15)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,13,16,4,7,79),(0,14,15,5,6,80),(1,10,17,13,18,73),(1,11,16,14,17,75),(1,12,15,15,16,77),(2,9,17,22,27,70),(2,11,14,23,26,74),(2,12,13,24,25,76),(3,9,16,31,35,69),(3,10,14,32,34,72),(4,9,15,39,43,68),(4,10,13,40,42,71)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({2,3,13,15,18},[25]),({1,3,13,15,18},[16]),({10,11,13,15,18},[71]),({9,11,13,15,18},[68]),({14,15,16,17,18},[80]),({13,15,16,17,18},[79]),({0,1,2,9,10},[13,22]),({1,3,9,11,13},[14,31]),({0,3,9,11,13},[4,31]),({0,1,9,11,13},[4,14]),({1,4,9,12,14},[15,39]),({0,4,9,12,14},[5,39]),({0,1,9,12,14},[5,15]),({2,3,10,11,15},[23,32]),({0,3,10,11,15},[6,32]),({0,2,10,11,15},[6,23]),({2,4,10,12,16},[24,40]),({0,4,10,12,16},[7,40]),({0,2,10,12,16},[7,24]),({1,2,4,14,16},[17,26]),({3,4,13,14,17},[34,42]),({1,4,13,14,17},[18,42]),({1,3,13,14,17},[18,34]),({3,4,15,16,17},[35,43]),({2,4,15,16,17},[27,43]),({2,3,15,16,17},[27,35]),({9,10,12,14,16},[69,72]),({11,12,13,14,17},[74,76]),({9,12,13,14,17},[70,76]),({9,11,13,14,17},[70,74]),({11,12,15,16,17},[75,77]),({10,12,15,16,17},[73,77]),({10,11,15,16,17},[73,75])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [33,37,69,86,141,149,161],
  [14,33,51,137,143,161],
  [51,55,68,143,147],
  [10,29,33,51,63,137,143],
  [33,37,70,137,141],
  [29,33,47,51,68,137,143],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[51]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 45 := by decide +kernel

def hints0 : List (List ℕ) := [
  [36,35,5,18,2,44,43,4,24,1,27,26,9,38,8,19,6,31,3],
  [30,29,11,33,32,7,40,39,45,10,23,22,4,43,42,2,18,5,37,1,27,26,9,38,8,19,6,31,3],
  [34,32,11,28,7,40,5,18,2],
  [24,23,10,36,35,8,38,4,43,42,3,31,47,9,25,6,41,39,7,28,11,33,5,18,2],
  [37,35,10,22,5,18,4,43,2],
  [32,11,28,7,39,6,31,3,44,47,42,36,10,22,4],
  [17,16,15,14,13,12,46,0,21,20,48,1,27,26,50,9,38,8,35,10,22,4,42,3,31,6,41,49,39,33,11,28,7]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 45 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 45) : Known a db 52 :=
  extend proof0 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p45 : Known a db 45 := by
    rw [← size]
    exact start derived sat
  have p52 := apply0 a p45
  exact finish ends p52

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {3,4,5} (base M3)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T3x56

namespace Label18
open SimpleGraph Finset

def chosen3 : Rows := {{0,1,2},{0,1,3},{0,3,4},{1,3,4},{0,1,5},{3,4,5}}
def maps3 : List (Fin 7 → Fin 7) := [![0,1,2,3,4,5,6],![2,1,0,4,3,6,5],![0,1,2,4,3,6,5],![2,1,0,3,4,5,6]]

theorem core3 : ∀ q ∈ chosen3, Reject (insert q (base M3)) := by
  intro q h
  simp only [chosen3,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact T3x7.result
  · exact T3x11.result
  · exact T3x25.result
  · exact T3x26.result
  · exact T3x35.result
  · exact T3x56.result

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem three3 : ∀ q ∈ (univ : Row).powersetCard 3,
    Short (base M3) q ∨ Orbit M3 chosen3 maps3 q := by decide +kernel

theorem finish3 : Deny M3 :=
  exclude M3 chosen3 maps3 core3 three3

end Label18

namespace T4x7
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,2},{1,3},{1,4},{1,5},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{5,6},{0,1,2}]
def edges : Array (Fin 19 × Fin 19) := #[(0,6),(0,7),(0,8),(0,9),(0,13),(0,14),(0,15),(0,16),(0,17),(1,5),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,16),(1,17),(2,5),(2,6),(2,8),(2,9),(2,11),(2,12),(2,14),(2,15),(2,17),(3,5),(3,6),(3,7),(3,9),(3,10),(3,12),(3,13),(3,15),(3,16),(4,5),(4,6),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(5,13),(5,14),(5,15),(5,16),(5,17),(6,10),(6,11),(6,12),(6,16),(6,17),(7,11),(7,12),(7,14),(7,15),(7,17),(8,10),(8,12),(8,13),(8,15),(8,16),(9,10),(9,11),(9,13),(9,14),(10,14),(10,15),(10,17),(11,13),(11,15),(11,16),(12,13),(12,14),(13,17),(13,18),(14,16),(14,18),(15,18),(16,18),(17,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,7,14,1,5,56),(0,7,15,1,6,57),(0,7,17,1,8,58),(0,8,13,2,4,61),(0,8,15,2,6,62),(0,8,16,2,7,63),(0,9,13,3,4,66),(0,9,14,3,5,67),(1,7,12,10,15,55),(1,7,17,10,17,58),(1,8,12,11,15,60),(1,8,16,11,16,63),(1,9,10,12,13,64),(1,9,11,12,14,65),(1,11,16,14,16,73),(2,5,14,18,24,45),(2,5,15,18,25,46),(2,5,17,18,26,48),(2,6,11,19,22,50),(2,6,12,19,23,51),(2,6,17,19,26,53),(2,9,11,21,22,65),(2,9,14,21,24,67),(2,11,15,22,25,72),(3,5,13,27,33,44),(3,5,15,27,34,46),(3,5,16,27,35,47),(3,6,10,28,31,49),(3,6,12,28,32,51),(3,6,16,28,35,52),(3,9,10,30,31,64),(3,10,15,31,34,69),(4,5,13,36,42,44),(4,5,14,36,43,45),(4,6,10,37,40,49),(4,6,11,37,41,50),(4,7,11,38,41,54),(4,7,14,38,43,56),(4,8,10,39,40,59),(6,10,17,49,53,70),(6,11,16,50,52,73),(7,11,15,54,57,72),(7,12,14,55,56,75),(8,10,15,59,62,69),(8,12,13,60,61,74)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({2,5,7,10,18},[18]),({0,5,7,10,18},[1]),({3,5,8,11,18},[27]),({0,5,8,11,18},[2]),({4,5,9,12,18},[36]),({0,5,9,12,18},[3]),({1,2,6,7,13},[10,19]),({1,3,6,8,14},[11,28]),({1,4,6,9,15},[12,37]),({2,4,7,9,16},[21,38]),({3,4,8,9,17},[30,39]),({0,1,2,10,13},[4,13]),({0,1,3,11,14},[5,14]),({0,1,4,12,15},[6,15]),({0,2,3,10,11},[22,31]),({2,4,10,12,16},[23,40]),({0,4,10,12,16},[7,40]),({3,4,11,12,17},[32,41]),({0,4,11,12,17},[8,41]),({1,2,3,13,14},[24,33]),({2,4,13,15,16},[25,42]),({1,4,13,15,16},[16,42]),({1,2,13,15,16},[16,25]),({3,4,14,15,17},[34,43]),({1,4,14,15,17},[17,43]),({2,3,4,16,17},[26,35]),({5,6,7,10,13},[44,49]),({5,6,8,11,14},[45,50]),({5,6,9,12,15},[46,51]),({5,7,8,10,11},[54,59]),({7,9,10,12,16},[55,64]),({5,9,10,12,16},[47,64]),({5,7,10,12,16},[47,55]),({8,9,11,12,17},[60,65]),({5,9,11,12,17},[48,65]),({5,8,11,12,17},[48,60]),({6,7,8,13,14},[56,61]),({7,9,13,15,16},[57,66]),({6,9,13,15,16},[52,66]),({6,7,13,15,16},[52,57]),({8,9,14,15,17},[62,67]),({6,9,14,15,17},[53,67]),({6,8,14,15,17},[53,62]),({7,8,9,16,17},[58,63]),({10,12,13,15,16},[69,74]),({11,12,14,15,17},[72,75]),({10,11,12,16,17},[70,73])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [31,37,105,130],
  [3,5,7,37,99,101,105],
  [3,5,7,25,31,37,55,69,103,131],
  [5,35,80,103],
  [3,5,7,25,37,55,69,103,131],
  [3,5,7,37,55,73,99,105],
  [3,5,55,73,75,99],
  [3,5,7,37,55,73,99],
  [3,33,82,103],
  [3,5,7,11,25,55],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[102]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 92 := by decide +kernel

def hints0 : List (List ℕ) := [
  [79,78,17,70,29,52,10],
  [40,91,39,87,86,7,57,4,58,92,13,53,35,63,34,61,5,88,2],
  [13,57,7,85,0,81,3,56,12,76,26,70,17,80,44,89,43,74,31,59,21,54,36,62,28,52,10],
  [61,60,19,51,9,88,5],
  [94,58,13,57,7,85,4],
  [93,72,33,69,68,25,73,95,34,53,96,92,79,58,17,70,26,77,76,12,56,6,82,4,87,85,39,91,7,57,14,67,3,81,42,90,41,74,38,55,30,59,23],
  [34,61,5,88,2,63,35,72,33,69,95,73,68,25],
  [97,84,83,6,56,1,58,98,53,12,76,75,26,70,17,80,79,10,52,27,59,8,51,18,72,33,68,96,73,25],
  [63,62,28,52,11,88,2],
  [7,86,85,4,58,0,81,3,56,12,76,75,26,70,20,51,8],
  [50,49,48,47,46,45,99,71,32,66,65,24,64,16,73,15,72,100,35,53,101,57,13,79,17,70,26,77,76,12,56,6,83,92,58,4,85,22,54,36,74,3,81,42,90,37,69,95,38,55,30,59,23]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 92 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 92) : Known a db 103 :=
  extend proof0 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p92 : Known a db 92 := by
    rw [← size]
    exact start derived sat
  have p103 := apply0 a p92
  exact finish ends p103

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {0,1,2} (base M4)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T4x7

namespace T4x67
open Rup19 Input18 Finset SimpleGraph Label18

def labels : Fin 19 → Row := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,2},{1,3},{1,4},{1,5},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{5,6},{0,1,6}]
def edges : Array (Fin 19 × Fin 19) := #[(0,6),(0,7),(0,8),(0,9),(0,13),(0,14),(0,15),(0,16),(0,17),(1,5),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,16),(1,17),(2,5),(2,6),(2,8),(2,9),(2,11),(2,12),(2,14),(2,15),(2,17),(3,5),(3,6),(3,7),(3,9),(3,10),(3,12),(3,13),(3,15),(3,16),(4,5),(4,6),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(5,13),(5,14),(5,15),(5,16),(5,17),(6,10),(6,11),(6,12),(6,16),(6,17),(7,11),(7,12),(7,14),(7,15),(7,17),(8,10),(8,12),(8,13),(8,15),(8,16),(9,10),(9,11),(9,13),(9,14),(10,14),(10,15),(10,17),(10,18),(11,13),(11,15),(11,16),(11,18),(12,13),(12,14),(13,17),(13,18),(14,16),(14,18)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,7,14,1,5,56),(0,7,15,1,6,57),(0,7,17,1,8,58),(0,8,13,2,4,61),(0,8,15,2,6,62),(0,8,16,2,7,63),(0,9,13,3,4,66),(0,9,14,3,5,67),(0,13,17,4,8,78),(0,14,16,5,7,80),(1,7,11,10,14,54),(1,7,12,10,15,55),(1,7,17,10,17,58),(1,8,10,11,13,59),(1,8,12,11,15,60),(1,8,16,11,16,63),(1,9,10,12,13,64),(1,9,11,12,14,65),(1,10,17,13,17,70),(1,11,16,14,16,74),(2,5,14,18,24,45),(2,5,15,18,25,46),(2,5,17,18,26,48),(2,6,11,19,22,50),(2,6,12,19,23,51),(2,6,17,19,26,53),(2,9,11,21,22,65),(2,9,14,21,24,67),(2,11,15,22,25,73),(2,12,14,23,24,77),(3,5,13,27,33,44),(3,5,15,27,34,46),(3,5,16,27,35,47),(3,6,10,28,31,49),(3,6,12,28,32,51),(3,6,16,28,35,52),(3,9,10,30,31,64),(3,9,13,30,33,66),(3,10,15,31,34,69),(3,12,13,32,33,76),(4,5,13,36,42,44),(4,5,14,36,43,45),(4,6,10,37,40,49),(4,6,11,37,41,50),(4,7,11,38,41,54),(4,7,14,38,43,56),(4,8,10,39,40,59),(4,8,13,39,42,61),(5,13,17,44,48,78),(5,14,16,45,47,80),(6,10,17,49,53,70),(6,11,16,50,52,74),(7,11,15,54,57,73),(7,12,14,55,56,77),(8,10,15,59,62,69),(8,12,13,60,61,76)]
def pos : List (Finset (Fin 19) × List ℕ) :=
  [({4,5,9,12,18},[36]),({0,5,9,12,18},[3]),({4,6,9,15,18},[37]),({1,6,9,15,18},[12]),({4,7,9,16,18},[38]),({2,7,9,16,18},[21]),({4,8,9,17,18},[39]),({3,8,9,17,18},[30]),({0,2,5,7,10},[1,18]),({0,3,5,8,11},[2,27]),({1,2,6,7,13},[10,19]),({1,3,6,8,14},[11,28]),({0,1,2,10,13},[4,13]),({0,1,3,11,14},[5,14]),({0,1,4,12,15},[6,15]),({0,2,3,10,11},[22,31]),({2,4,10,12,16},[23,40]),({0,4,10,12,16},[7,40]),({0,2,10,12,16},[7,23]),({3,4,11,12,17},[32,41]),({0,4,11,12,17},[8,41]),({0,3,11,12,17},[8,32]),({1,2,3,13,14},[24,33]),({2,4,13,15,16},[25,42]),({1,4,13,15,16},[16,42]),({1,2,13,15,16},[16,25]),({3,4,14,15,17},[34,43]),({1,4,14,15,17},[17,43]),({1,3,14,15,17},[17,34]),({2,3,4,16,17},[26,35]),({5,6,7,10,13},[44,49]),({5,6,8,11,14},[45,50]),({5,6,9,12,15},[46,51]),({5,7,8,10,11},[54,59]),({7,9,10,12,16},[55,64]),({5,9,10,12,16},[47,64]),({5,7,10,12,16},[47,55]),({8,9,11,12,17},[60,65]),({5,9,11,12,17},[48,65]),({5,8,11,12,17},[48,60]),({6,7,8,13,14},[56,61]),({7,9,13,15,16},[57,66]),({6,9,13,15,16},[52,66]),({6,7,13,15,16},[52,57]),({8,9,14,15,17},[62,67]),({6,9,14,15,17},[53,67]),({6,8,14,15,17},[53,62]),({7,8,9,16,17},[58,63]),({10,12,13,15,16},[69,76]),({11,12,14,15,17},[73,77]),({10,11,12,16,17},[70,74]),({13,14,15,16,17},[78,80])]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [25,43,65,69,99,105,113,131],
  [25,61,65,67,77,91,113,125],
  [7,25,47,51,61,65,77,99,105,107,113,121,125],
  [7,25,43,51,61,65,73,75,77,79,85,105,125],
  [33,35,55,65,67,69,75],
  [7,25,33,43,61,65,67,73,75,77,91,105,125,139],
  [33,43,77,101,105,109,113,139],
  [7,21,25,67,109,123,125,141],
  [7,25,33,43,51,61,65,67,73,75,77,105,125],
  [21,33,49,51,61,65,86,125],
  [17,21,33,61,63,65,69,123,125],
  [21,43,45,49,51,79,89],
  [7,21,33,43,49,51,61,65,73,75,77,79,105,107,125],
  [39,45,49,51,77,79,117],
  [11,46,75,97],
  [7,25,43,51,61,65,73,75,77,79,105,125],
  [15,33,65,69,127],
  [7,25,43,61,65,73,75,77,79,105,125],
  [15,21,57,65,69,73,75,97,105],
  [45,55,65,67,69,71,73,75,79,105,107],
  [15,21,65,67,69,73,75,77,79,97,105,107,115,119,121,139],
  [21,29,65,67,73,75,77,79,97,105,107,115,121,139],
  [32,37,39,73,75],
  [5,73,91,141,155,161],
  [7,25,43,61,65,73,75,77,79,105],
  [17,25,91,110],
  [13,43,47,57,61,79,99,105],
  [17,23,61,79,91,111,119,127],
  [15,17,21,25,35,43,47,61,69,73,79,91,105,111,119],
  [5,15,17,33,37,99,105,119,130],
  [7,25,43,61,73,75,77,79,105],
  [27,49,75,77,79,99,107,115],
  [27,33,43,49,73,89,91,95],
  [43,45,49,51,79,89,101],
  [17,21,33,49,51,61,63,65,77,111,115,125],
  [14,49,79,115],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[144]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 108 := by decide +kernel

def hints0 : List (List ℕ) := [
  [26,71,38,104,39,78,27,101,50,106,51,87,20,64,17,69,0],
  [39,104,54,89,44,76,37,97,52,105,53,92,90,49,107,16,68,8],
  [50,106,51,87,109,78,29,105,28,71,36,91,33,67,20,64,14,70,4,65,32,85,25,66,1,97,6,68,13,89,10,69,0],
  [47,96,45,83,82,40,86,42,73,72,108,93,110,101,27,78,109,87,51,106,43,76,39,104,54,89,38,71,23,66,18,68,10,69,9,107,8],
  [31,88,34,67,30,86,42,72,24,66,15,103,12],
  [109,96,41,83,82,38,71,26,93,112,65,4,70,14,67,35,85,3,68,18,106,19,69,16,90,11,66,25,101,7],
  [45,83,82,38,71,26,94,23,66,12,103,15,67,35,85,22,64,10,69,0],
  [10,69,7,101,50,86,30,65,4,70,11,90,16,68,3],
  [39,104,54,89,44,76,113,87,51,106,114,96,115,66,23,71,38,84,18,68,3,65,30,86,42,72,33,67,24,88,21,64,15,103,2],
  [83,82,12,103,15,67,34,88,31,65,5,74,29,105,28,71,36,90,11,70,4],
  [38,104,55,95,36,91,90,11,70,4,65,32,85,31,88,34,67,22,64,15,103,2],
  [28,105,29,74,72,46,89,26,94,48,107,10,69,9],
  [117,45,96,41,87,51,106,50,86,43,76,119,71,118,84,36,90,18,68,12,103,15,67,34,88,21,64,11,70,6,97,1],
  [28,105,29,72,46,89,44,76,23,87,20,64,2],
  [74,72,42,86,48,107,9],
  [111,80,116,78,27,101,120,66,25,85,35,67,15,103,121,71,36,91,32,65,4,70,14,95,93,17,69,122,24,88,21,64,2,76,44,89,43,87,49,107,48,86,41,82,108,96,13,68,3],
  [15,67,34,88,31,65,5],
  [123,81,79,47,96,45,83,82,40,86,108,93,42,73,72,124,103,12,66,24,88,31,65,4,70,14,67,35,85,25,101,27,78,109,87,39,104,114,89,54],
  [35,85,34,88,31,65,22,64,5,103,12,83,41,87,43,76,2],
  [32,92,30,86,50,106,51,87,41,83,112,81,80,47,96,53,105,28]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 108 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 108) : Known a db 128 :=
  extend proof0 h

def hints20 : List (List ℕ) := [
  [38,71,126,67,14,70,13,68,1,64,22,85,127,65,5,103,12,83,45,96,3],
  [10,89,46,73,128,84,82,41,87,51,106,50,86,30,65,12,103,5],
  [81,80,40,86,42,72,24,88,21],
  [49,92,53,96,41,83,18,68,3],
  [125,102,100,27,78,39,104,37,97,7,69,17,94,93,129,66,25,85,35,67,14,70,1,64,130,19,106,50,86,48,107,40,79,30,65,21,88,24,72,46,89,52,105,131,87,114,96,23,71,38,84,18,68,3],
  [92,90,49,107,16,68,8],
  [35,85,33,71,26,94,22,64,1,97,37,78,29,105,28,81,79,47,96,27,101,50,106,19,69,0],
  [15,81,80,47,96,53,105,28,71,36,91,49,107,13,68,8],
  [12,103,11,70,5,65,135,67,134,86,40,79,30,78,119,71,38,104,36,91,49,107,48,95,94,55,96,20,64,17,69,0],
  [94,93,22,85,35,67,14,70,13,68,8,107,9,69,19,106,50,102,4],
  [132,77,75,44,89,46,73,72,43,87,41,83,82,133,136,66,24,88,31,65,5,103,2,64,130,21,79,40,86,137,26,71,36,91,49,107,33,67,13,68,8],
  [50,106,42,73,72,29,105,52,89,13,67,33,71,28,81,79,47,96,45,83,82,19,69,0,64,20,87,43,75,124,103,23,66,12],
  [49,107,48,95,94,41,83,82,26,71,38,104,55,96,20,64,18,106,19,69,0],
  [119,66,23],
  [117,45,96,118,84,12,103,15,67,34,88,21,64,11,70,1],
  [74,73,46,89,52,105,29],
  [63,62,61,60,59,58,57,56,138,99,98,37,78,27,101,100,6,68,16,91,90,139,86,40,80,79,140,87,43,76,75,141,71,142,66,25,85,32,65,4,70,143,5,103,2,64,21,88,34,67,24,14,95,122,93,69,17]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof20 : verify db 128 hints20 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply20 (a : ℕ → Bool) (h : Known a db 128) : Known a db 145 :=
  extend proof20 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p108 : Known a db 108 := by
    rw [← size]
    exact start derived sat
  have p128 := apply0 a p108
  have p145 := apply20 a p128
  exact finish ends p145

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem result : Reject (insert {0,1,6} (base M4)) :=
  Label18.restrict _ labels (by decide +kernel) impossible

end T4x67

namespace Label18
open SimpleGraph Finset

def chosen4 : Rows := {{0,1,2},{0,1,6}}
def maps4 : List (Fin 7 → Fin 7) := [![0,1,2,3,4,5,6],![2,3,0,1,4,5,6],![2,3,4,5,0,1,6],![0,1,3,2,4,5,6],![0,1,4,5,3,2,6],![3,2,0,1,4,5,6],![3,2,4,5,0,1,6],![4,5,0,1,3,2,6],![4,5,3,2,0,1,6],![0,1,4,5,2,3,6],![4,5,0,1,2,3,6],![4,5,2,3,0,1,6],![0,1,3,2,5,4,6],![3,2,0,1,5,4,6],![3,2,5,4,0,1,6]]

theorem core4 : ∀ q ∈ chosen4, Reject (insert q (base M4)) := by
  intro q h
  simp only [chosen4,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl
  · exact T4x7.result
  · exact T4x67.result

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem three4 : ∀ q ∈ (univ : Row).powersetCard 3,
    Short (base M4) q ∨ Orbit M4 chosen4 maps4 q := by decide +kernel

theorem finish4 : Deny M4 :=
  exclude M4 chosen4 maps4 core4 three4

end Label18

open Finset SimpleGraph

-- Weight a triple by six if it contains p, two if it misses p, zero otherwise.
set_option maxRecDepth 10000 in
private theorem weight_total :
    ∀ p : Finset (Fin 7), p.card = 2 →
      ∑ t ∈ (univ : Finset (Fin 7)).powersetCard 3,
        (if p ⊆ t then 6 else if Disjoint p t then 2 else 0 : ℕ) = 50 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem weight_pair :
    ∀ p q : Finset (Fin 7), p.card = 2 → q.card = 2 →
      ∑ t ∈ (univ : Finset (Fin 7)).powersetCard 3,
        (if q ⊆ t then (if p ⊆ t then 6 else if Disjoint p t then 2 else 0 : ℕ)
         else 0) = (if p = q then 30 else 6) := by
  decide +kernel

-- Hall bounds every triple by three. Summing with the chosen weights
-- gives a base contribution of six per pair and 24 extra per copy of p.
private theorem multiplicity
    (G : SimpleGraph (Fin 20)) (P : Fin 20 → Finset (Fin 7))
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (p : Finset (Fin 7)) (sizeI : p.card = 2) :
    6 * (univ.filter (fun i => (P i).card = 2)).card +
      24 * (univ.filter (fun i => P i = p)).card ≤ 150 := by
  classical
  let triples := (univ : Finset (Fin 7)).powersetCard 3
  let weight (q t : Finset (Fin 7)) : ℕ :=
    if q ⊆ t then 6 else if Disjoint q t then 2 else 0
  have total : ∑ t ∈ triples, weight p t = 50 := weight_total p sizeI
  have each (q : Finset (Fin 7)) (hq : q.card = 2) :
      ∑ t ∈ triples, (if q ⊆ t then weight p t else 0) = (if p = q then 30 else 6) :=
    weight_pair p q sizeI hq
  let pairs := univ.filter (fun i : Fin 20 => (P i).card = 2)
  let inside (t : Finset (Fin 7)) := pairs.filter (fun i => P i ⊆ t)
  have cap (t : Finset (Fin 7)) (ht : t ∈ triples) : (inside t).card ≤ 3 := by
    have ht3 : t.card = 3 := (mem_powersetCard.mp ht).2
    have clique : Gᶜ.IsClique (inside t) := by
      intro i hi j hj ne
      refine ⟨ne, fun adj => ?_⟩
      have hsubset : P i ∪ P j ⊆ t :=
        union_subset (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have count := card_le_card hsubset
      have si : (P i).card = 2 := (mem_filter.mp (mem_filter.mp hi).1).2
      have sj : (P j).card = 2 := (mem_filter.mp (mem_filter.mp hj).1).2
      rw [card_union_of_disjoint (apart i j adj), si, sj, ht3] at count
      omega
    have cover : (inside t).biUnion P ⊆ t := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).2 hxi
    exact (hall _ clique).trans (ht3 ▸ card_le_card cover)
  let copies := univ.filter (fun k : Fin 20 => P k = p)
  have bound : ∑ t ∈ triples, (inside t).card * weight p t ≤ 150 := by
    calc
      _ ≤ ∑ t ∈ triples, 3 * weight p t :=
        sum_le_sum fun t ht => Nat.mul_le_mul_right _ (cap t ht)
      _ = 150 := by rw [← Finset.mul_sum, total]
                    decide
  have count : ∑ t ∈ triples, (inside t).card * weight p t = 6 * pairs.card + 24 * copies.card := by
    calc
      _ = ∑ t ∈ triples, ∑ k ∈ pairs, if P k ⊆ t then weight p t else 0 := by
        apply sum_congr rfl
        intro t _
        rw [← sum_filter]
        simp [inside]
      _ = ∑ k ∈ pairs, ∑ t ∈ triples, if P k ⊆ t then weight p t else 0 :=
        sum_comm
      _ = ∑ k ∈ pairs, (6 + if P k = p then 24 else 0) := by
        apply sum_congr rfl
        intro k hk
        rw [each (P k) (mem_filter.mp hk).2]
        by_cases h : P k = p
        · simp [h]
        · have hr : p ≠ P k := Ne.symm h
          simp [h, hr]
      _ = 6 * pairs.card + 24 * copies.card := by
        have hf : pairs.filter (fun k => P k = p) = copies := by
          ext k
          simp only [pairs, copies, mem_filter, mem_univ, true_and]
          exact and_iff_right_of_imp (fun eq => eq.symm ▸ (show p.card = 2 from sizeI))
        rw [sum_add_distrib, ← sum_filter]
        simp [hf, Nat.mul_comm]
  rw [count] at bound
  exact bound

open Finset SimpleGraph in
theorem impossible (G : SimpleGraph (Fin 20)) (P : Fin 20 → Finset (Fin 7))
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (pairs : (univ.filter (fun i => (P i).card = 2)).card = 18)
    (triple : ∃ i, (P i).card = 3) : False := by
  have inj : Set.InjOn P {i | (P i).card = 2} := by
    intro i hi j _ eq
    have bound := multiplicity G P apart hall (P i) hi
    have one : (univ.filter (fun k => P k = P i)).card ≤ 1 := by omega
    exact card_le_one.mp one i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      j (mem_filter.mpr ⟨mem_univ _,eq.symm⟩)
  exact Label18.classify Label18.finish0 Label18.finish1 Label18.finish2 Label18.finish3
    Label18.finish4 G P tri apart hall pairs inj triple

end Zero20

namespace Zero20

/- Nineteen different pairs on seven labels omit two pairs. They
either share a label or are disjoint. In both normalized tables, a
triangle forbids three simultaneous edges. Five pair supports on
four labels require an edge, with only two possible choices.
Each learned clause is justified by negating it and propagating
earlier clauses until a contradiction. Only the learned clauses
are retained. The final learned clause is empty. The certificates
were found by conflict-driven search, and checked here in Lean.
See LTS notes #3116711 and #3116856. -/

namespace Label19
open SimpleGraph Finset Rup19

-- Negative entries name three vertices and their edges ij, ik, jk.
-- Positive entries give a Hall witness and its two possible edges.
def initial (neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ))
    (pos : List (Finset (Fin 19) × ℕ × ℕ)) : List (List ℕ) :=
  neg.map (fun (_,_,_,x,y,z) => [2*x+1,2*y+1,2*z+1]) ++
  pos.map (fun (_,x,y) => [2*x,2*y])

def inputOK (U : Fin 19 → Finset (Fin 7)) (E : Array (Fin 19 × Fin 19))
    (neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ))
    (pos : List (Finset (Fin 19) × ℕ × ℕ)) : Bool :=
  neg.all (fun (i,j,k,x,y,z) => decide
    (E[x]? = some (i,j) ∧ E[y]? = some (i,k) ∧ E[z]? = some (j,k))) &&
  pos.all (fun (S,x,y) => decide (S.card = 5 ∧ (S.biUnion U).card < S.card) &&
    decide (∀ i ∈ S, ∀ j ∈ S, i < j → Disjoint (U i) (U j) →
        E[x]? = some (i,j) ∨ E[y]? = some (i,j)))

theorem initial_sound {U : Fin 19 → Finset (Fin 7)} {E : Array (Fin 19 × Fin 19)}
    {neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ)}
    {pos : List (Finset (Fin 19) × ℕ × ℕ)} (ok : inputOK U E neg pos = true) :
    ∀ G : SimpleGraph (Fin 19), G.CliqueFree 3 →
      (∀ i j, G.Adj i j → Disjoint (U i) (U j)) →
      (∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion U).card) →
      ∃ a : ℕ → Bool, ∀ c ∈ initial neg pos, Rup19.Sat a c := by
  classical
  intro G tri apart hall
  let a := fun k : ℕ => decide (G.Adj (E[k]?.getD (0,0)).1 (E[k]?.getD (0,0)).2)
  have positive {x : ℕ} {i j : Fin 19} (atx : E[x]? = some (i,j)) (h : G.Adj i j) :
      Holds a (2*x) := by
    rw [Holds, show 2*x/2 = x by omega, show 2*x%2 = 0 by omega]
    simp [a, atx, h]
  have negative {x : ℕ} {i j : Fin 19} (atx : E[x]? = some (i,j)) (h : ¬ G.Adj i j) :
      Holds a (2*x+1) := by
    rw [Holds, show (2*x+1)/2 = x by omega, show (2*x+1)%2 = 1 by omega]
    simp [a, atx, h]
  refine ⟨a, ?_⟩
  intro c hc
  rw [inputOK, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at ok
  rw [initial, List.mem_append] at hc
  rcases hc with hn | hp
  · obtain ⟨⟨i,j,k,x,y,z⟩, mem, rfl⟩ := List.mem_map.mp hn
    have checked := ok.1 _ mem
    simp only [decide_eq_true_eq] at checked
    obtain ⟨hx,hy,hz⟩ := checked
    change Sat a [2*x+1,2*y+1,2*z+1]
    by_cases ij : G.Adj i j
    · by_cases ik : G.Adj i k
      · have jk : ¬ G.Adj j k := fun e =>
          tri {i,j,k} (is3Clique_triple_iff.mpr ⟨ij,ik,e⟩)
        exact ⟨_, by simp, negative hz jk⟩
      · exact ⟨_, by simp, negative hy ik⟩
    · exact ⟨_, by simp, negative hx ij⟩
  · obtain ⟨⟨S,x,y⟩, mem, rfl⟩ := List.mem_map.mp hp
    have checked := ok.2 _ mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨_,small⟩,possible⟩ := checked
    change Sat a [2*x,2*y]
    by_contra no
    have absent (i : Fin 19) (hi : i ∈ S) (j : Fin 19) (hj : j ∈ S) (lt : i < j) :
        ¬ G.Adj i j := by
      intro edge
      rcases possible i hi j hj lt (apart _ _ edge) with hx | hy
      · exact no ⟨_, by simp, positive hx edge⟩
      · exact no ⟨_, by simp, positive hy edge⟩
    apply (not_lt_of_ge (hall S ?_)) small
    intro i hi j hj ne
    refine ⟨ne, ?_⟩
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact absent _ hi _ hj lt
    · exact fun e => absent _ hj _ hi gt e.symm

end Label19

-- Relabelling argument adapted from @OrcaWhisper.
namespace Label19
open Finset SimpleGraph

private theorem other {a : Fin 7} {p : Finset (Fin 7)} (hp : p.card = 2) (ha : a ∈ p) :
    ∃ b, a ≠ b ∧ p = {a,b} := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hp
  rcases mem_insert.mp ha with h | h
  · rw [h]
    exact ⟨y, ne, rfl⟩
  · rw [mem_singleton.mp h]
    exact ⟨x, ne.symm, pair_comm _ _⟩

-- The two missing pairs either share one label or use four distinct labels.
private theorem place {p q : Finset (Fin 7)} (hp : p.card = 2) (hq : q.card = 2)
    (ne : p ≠ q) :
    ∃ σ : Equiv.Perm (Fin 7), p.map σ.toEmbedding = {0,1} ∧
      (q.map σ.toEmbedding = {0,2} ∨ q.map σ.toEmbedding = {2,3}) := by
  by_cases h : Disjoint p q
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp hp
    obtain ⟨c,d,cd,rfl⟩ := card_eq_two.mp hq
    have ac : a ≠ c := fun e => disjoint_left.mp h (show a ∈ _ by simp) (by simp [e])
    have ad : a ≠ d := fun e => disjoint_left.mp h (show a ∈ _ by simp) (by simp [e])
    have bc : b ≠ c := fun e => disjoint_left.mp h (show b ∈ _ by simp) (by simp [e])
    have bd : b ≠ d := fun e => disjoint_left.mp h (show b ∈ _ by simp) (by simp [e])
    have inj : Function.Injective (![a,b,c,d] : Fin 4 → Fin 7) := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair
      (![a,b,c,d] : Fin 4 → Fin 7) (Fin.castLE (by decide : 4 ≤ 7))
      inj (fun _ _ e => Fin.ext (congrArg (fun x : Fin 7 => x.val) e))
    have ha : σ a = 0 := hs 0
    have hb : σ b = 1 := hs 1
    have hc : σ c = 2 := hs 2
    have hd : σ d = 3 := hs 3
    exact ⟨σ, by simp [ha,hb], Or.inr (by simp [hc,hd])⟩
  · obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp h
    obtain ⟨b,ab,rfl⟩ := other hp ha
    obtain ⟨c,ac,rfl⟩ := other hq ha'
    have bc : b ≠ c := by rintro rfl; exact ne rfl
    have inj : Function.Injective (![a,b,c] : Fin 3 → Fin 7) := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair
      (![a,b,c] : Fin 3 → Fin 7) (Fin.castLE (by decide : 3 ≤ 7))
      inj (fun _ _ e => Fin.ext (congrArg (fun x : Fin 7 => x.val) e))
    have ea : σ a = 0 := hs 0
    have eb : σ b = 1 := hs 1
    have ec : σ c = 2 := hs 2
    exact ⟨σ, by simp [ea,eb], Or.inl (by simp [ea,ec])⟩

private theorem relabel (U : Fin 19 → Finset (Fin 7))
    (impossible : ∀ G : SimpleGraph (Fin 19), G.CliqueFree 3 →
      (∀ i j, G.Adj i j → Disjoint (U i) (U j)) →
      (∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion U).card) → False)
    (G : SimpleGraph (Fin 19)) (P : Fin 19 → Finset (Fin 7)) (tri : G.CliqueFree 3)
    (inj : Function.Injective P) (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (σ : Equiv.Perm (Fin 7)) (all : ∀ i, ∃ j, U j = (P i).map σ.toEmbedding) : False := by
  choose f hf using all
  have fi : Function.Injective f := by
    intro i j h
    exact inj (σ.finsetCongr.injective ((hf i).symm.trans ((congrArg U h).trans (hf j))))
  let e := (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩)).symm
  have agrees (i) : (P (e i)).map σ.toEmbedding = U i := by
    rw [← hf]
    exact congrArg U (e.symm_apply_apply i)
  apply impossible (G.comap e)
    (CliqueFree.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained tri)
  · intro i j edge
    rw [← agrees i, ← agrees j]
    exact (disjoint_map _).mpr (apart _ _ edge)
  · intro I free
    have independent : Gᶜ.IsClique (I.map e.toEmbedding) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (free hi hj (fun eq => ne (congrArg e eq))).2⟩
    have covered : ((I.map e.toEmbedding).biUnion P).map σ.toEmbedding = I.biUnion U := by
      ext a
      simp only [mem_map_equiv, mem_biUnion]
      constructor
      · rintro ⟨v, hv, ha⟩
        refine ⟨e.symm v, hv, ?_⟩
        rw [← agrees, Equiv.apply_symm_apply]
        exact mem_map_equiv.mpr ha
      · rintro ⟨i, hi, ha⟩
        refine ⟨e i, by simpa using hi, ?_⟩
        rw [← agrees] at ha
        exact mem_map_equiv.mp ha
    have h := hall _ independent
    rw [card_map, ← card_map σ.toEmbedding, covered] at h
    exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem normalize :
    let U : Fin 19 → Finset (Fin 7) :=
      ![{0,3},{0,4},{0,5},{0,6},{1,2},{1,3},{1,4},{1,5},{1,6},{2,3},
        {2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}]
    let V : Fin 19 → Finset (Fin 7) :=
      ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,2},{1,3},{1,4},{1,5},{1,6},
        {2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}]
    (∀ G : SimpleGraph (Fin 19), G.CliqueFree 3 →
      (∀ i j, G.Adj i j → Disjoint (U i) (U j)) →
      (∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion U).card) → False) →
    (∀ G : SimpleGraph (Fin 19), G.CliqueFree 3 →
      (∀ i j, G.Adj i j → Disjoint (V i) (V j)) →
      (∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion V).card) → False) →
    ∀ (G : SimpleGraph (Fin 19)) (P : Fin 19 → Finset (Fin 7)), G.CliqueFree 3 →
      (∀ i, (P i).card = 2) → Function.Injective P →
      (∀ i j, G.Adj i j → Disjoint (P i) (P j)) →
      (∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) → False := by
  intro U V noU noV G P tri sizes inj apart hall
  let pairs := (univ : Finset (Fin 7)).powersetCard 2
  have sub : univ.image P ⊆ pairs := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ _, sizes i⟩
  have two : (pairs \ univ.image P).card = 2 := by
    rw [card_sdiff_of_subset sub, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    unfold pairs
    decide +kernel
  obtain ⟨p,q,ne,missing⟩ := card_eq_two.mp two
  obtain ⟨hp,ap⟩ := mem_sdiff.mp (show p ∈ pairs \ univ.image P by rw [missing]; simp)
  obtain ⟨hq,aq⟩ := mem_sdiff.mp (show q ∈ pairs \ univ.image P by rw [missing]; simp)
  obtain ⟨σ,ep,eq⟩ := place (mem_powersetCard.mp hp).2 (mem_powersetCard.mp hq).2 ne
  have avoid (i) (r : Finset (Fin 7)) (hr : r ∉ univ.image P) :
      (P i).map σ.toEmbedding ≠ r.map σ.toEmbedding :=
    fun h => hr (mem_image.mpr ⟨i, mem_univ _, σ.finsetCongr.injective h⟩)
  have first (i) : (P i).map σ.toEmbedding ≠ {0,1} := ep ▸ avoid i p ap
  rcases eq with eq | eq
  · have full : ∀ t : Finset (Fin 7), t.card = 2 → t ≠ {0,1} → t ≠ {0,2} →
        ∃ j, U j = t := by
      unfold U
      decide +kernel
    exact relabel U noU G P tri inj apart hall σ fun i =>
      full _ ((card_map _).trans (sizes i)) (first i) (eq ▸ avoid i q aq)
  · have full : ∀ t : Finset (Fin 7), t.card = 2 → t ≠ {0,1} → t ≠ {2,3} →
        ∃ j, V j = t := by
      unfold V
      decide +kernel
    exact relabel V noV G P tri inj apart hall σ fun i =>
      full _ ((card_map _).trans (sizes i)) (first i) (eq ▸ avoid i q aq)

end Label19

namespace Case0
open Rup19 Label19 Finset SimpleGraph

def labels : Fin 19 → Finset (Fin 7) := ![{0,3},{0,4},{0,5},{0,6},{1,2},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}]
def edges : Array (Fin 19 × Fin 19) := #[(0,4),(0,6),(0,7),(0,8),(0,10),(0,11),(0,12),(0,16),(0,17),(0,18),(1,4),(1,5),(1,7),(1,8),(1,9),(1,11),(1,12),(1,14),(1,15),(1,18),(2,4),(2,5),(2,6),(2,8),(2,9),(2,10),(2,12),(2,13),(2,15),(2,17),(3,4),(3,5),(3,6),(3,7),(3,9),(3,10),(3,11),(3,13),(3,14),(3,16),(4,13),(4,14),(4,15),(4,16),(4,17),(4,18),(5,10),(5,11),(5,12),(5,16),(5,17),(5,18),(6,9),(6,11),(6,12),(6,14),(6,15),(6,18),(7,9),(7,10),(7,12),(7,13),(7,15),(7,17),(8,9),(8,10),(8,11),(8,13),(8,14),(8,16),(9,16),(9,17),(9,18),(10,14),(10,15),(10,18),(11,13),(11,15),(11,17),(12,13),(12,14),(12,16),(13,18),(14,17),(15,16)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,6,11,1,5,53),(0,6,12,1,6,54),(0,6,18,1,9,57),(0,7,10,2,4,59),(0,7,12,2,6,60),(0,7,17,2,8,63),(0,8,10,3,4,65),(0,8,11,3,5,66),(0,8,16,3,7,69),(0,10,18,4,9,75),(0,11,17,5,8,78),(0,12,16,6,7,81),(1,5,11,11,15,47),(1,5,12,11,16,48),(1,5,18,11,19,51),(1,7,9,12,14,58),(1,7,12,12,16,60),(1,7,15,12,18,62),(1,8,9,13,14,64),(1,8,11,13,15,66),(1,8,14,13,17,68),(1,9,18,14,19,72),(1,11,15,15,18,77),(1,12,14,16,17,80),(2,5,10,21,25,46),(2,5,12,21,26,48),(2,5,17,21,29,50),(2,6,9,22,24,52),(2,6,12,22,26,54),(2,6,15,22,28,56),(2,8,9,23,24,64),(2,8,10,23,25,65),(2,8,13,23,27,67),(2,9,17,24,29,71),(2,10,15,25,28,74),(2,12,13,26,27,79),(3,5,10,31,35,46),(3,5,11,31,36,47),(3,5,16,31,39,49),(3,6,9,32,34,52),(3,6,11,32,36,53),(3,6,14,32,38,55),(3,7,9,33,34,58),(3,7,10,33,35,59),(3,7,13,33,37,61),(3,9,16,34,39,70),(3,10,14,35,38,73),(3,11,13,36,37,76),(4,13,18,40,45,82),(4,14,17,41,44,83),(4,15,16,42,43,84),(5,10,18,46,51,75),(5,11,17,47,50,78),(5,12,16,48,49,81),(6,9,18,52,57,72),(6,11,15,53,56,77),(6,12,14,54,55,80),(7,9,17,58,63,71),(7,10,15,59,62,74),(7,12,13,60,61,79),(8,9,16,64,69,70),(8,10,14,65,68,73),(8,11,13,66,67,76)]
def pos : List (Finset (Fin 19) × ℕ × ℕ) :=
  [({0,1,5,6,13},1,11),({0,2,5,7,14},2,21),({0,3,5,8,15},3,31),({1,2,6,7,16},12,22),({1,3,6,8,17},13,32),({2,3,7,8,18},23,33),({0,1,9,10,13},4,14),({0,2,9,11,14},5,24),({0,3,9,12,15},6,34),({1,2,10,11,16},15,25),({1,3,10,12,17},16,35),({2,3,11,12,18},26,36),({1,2,13,14,16},17,27),({0,2,13,14,16},7,27),({0,1,13,14,16},7,17),({1,3,13,15,17},18,37),({0,3,13,15,17},8,37),({0,1,13,15,17},8,18),({2,3,14,15,18},28,38),({0,3,14,15,18},9,38),({0,2,14,15,18},9,28),({2,3,16,17,18},29,39),({1,3,16,17,18},19,39),({1,2,16,17,18},19,29),({5,6,9,10,13},46,52),({4,6,9,10,13},40,52),({4,5,9,10,13},40,46),({5,7,9,11,14},47,58),({4,7,9,11,14},41,58),({4,5,9,11,14},41,47),({5,8,9,12,15},48,64),({4,8,9,12,15},42,64),({4,5,9,12,15},42,48),({6,7,10,11,16},53,59),({4,7,10,11,16},43,59),({4,6,10,11,16},43,53),({6,8,10,12,17},54,65),({4,8,10,12,17},44,65),({4,6,10,12,17},44,54),({7,8,11,12,18},60,66),({4,8,11,12,18},45,66),({4,7,11,12,18},45,60),({6,7,13,14,16},55,61),({5,7,13,14,16},49,61),({5,6,13,14,16},49,55),({6,8,13,15,17},56,67),({5,8,13,15,17},50,67),({5,6,13,15,17},50,56),({7,8,14,15,18},62,68),({5,8,14,15,18},51,68),({5,7,14,15,18},51,62),({7,8,16,17,18},63,69),({6,8,16,17,18},57,69),({6,7,16,17,18},57,63),({10,11,13,14,16},73,76),({9,11,13,14,16},70,76),({9,10,13,14,16},70,73),({10,12,13,15,17},74,79),({9,12,13,15,17},71,79),({9,10,13,15,17},71,74),({11,12,14,15,18},77,80),({9,12,14,15,18},72,80),({9,11,14,15,18},72,77),({11,12,16,17,18},78,81),({10,12,16,17,18},75,81),({10,11,16,17,18},75,78),({14,15,16,17,18},83,84),({13,15,16,17,18},82,84),({13,14,16,17,18},82,83)]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [107,109,117,121,129,133,146],
  [105,107,117,119,131,133,160],
  [93,97,105,117,121,154,169],
  [35,37,102,107,109],
  [35,37,93,97,107,109,161],
  [37,57,81,85,123,125,153],
  [90,105,107,123,153,157],
  [81,83,87,93,119,128,161],
  [35,81,83,87,93,119,161],
  [81,83,87,93,139,152,159],
  [102,105,111,117,119,129],
  [81,89,120,153,157],
  [109,113,122,163,169],
  [37,65,109,111,149],
  [35,37,65,81,93,100,109,119,121,139,153,163],
  [35,37,65,81,89,93,109,119,121,129,139,153,157,163],
  [35,37,65,81,89,93,109,129,139,150,153],
  [81,87,89,110,153,159],
  [35,37,65,81,93,129,137,139],
  [35,37,65,93,97,109,149],
  [35,37,65,93,95,97,109,121],
  [35,81,83,85,93,100,137,145,153,163],
  [35,37,102,109,149],
  [35,81,83,85,93,95,137,145,150,153],
  [35,37,65,81,83,93,95,109,121,137,145,153],
  [35,37,65,81,83,93,95,109,137,145,153],
  [35,37,65,81,83,93,95,109,129,137,145],
  [35,37,65,81,93,129,137,143,145],
  [37,65,90,93,97,153,159],
  [35,37,65,81,85,93,97,109,153,159],
  [35,37,65,81,93,97,109,121,143,152,159],
  [35,37,65,81,85,93,97,109,137,143],
  [37,65,81,85,98,125,153],
  [81,89,153,157,168],
  [37,65,81,85,89,93,97,121,125,153],
  [35,37,65,81,85,89,93,97,121,131,141,145,153],
  [35,37,65,81,93,137,143,145],
  [35,37,65,81,85,93,97,121,137,143,153,155],
  [35,37,65,81,93,97,121,137,143,153,155,161],
  [35,37,65,81,93,97,137,143,153,155,161],
  [35,81,83,93,106,161],
  [35,37,65,81,93,137,143,153,155,161],
  [35,37,65,81,93,137,143],
  [37,65,93,95,97,122],
  [35,37,65,81,93,97,149,153,159],
  [35,37,65,81,85,93,121,137,149,153,159],
  [35,37,65,81,93,137,149,153,159],
  [35,37,81,93,137],
  [35,37,45,65,81,93,97,153,157,163],
  [45,65,81,85,118,153,157],
  [45,65,90,153,159],
  [35,37,45,65,81,93,125,153,157,163],
  [35,37,45,81,87,93,97,107,113,143,153,157],
  [35,37,45,81,93,97,121,125,153,157,163],
  [85,109,113,121,125,163,169],
  [9,35,45,81,85,93,109,113,121,125,153,157,163],
  [9,35,45,81,85,93,113,121,125,129,153,157,163],
  [27,35,37,45,81,93,121,125,153,157,163],
  [35,37,45,81,93,103,125,153,157,163],
  [35,37,45,81,93,113,125,141,147,157,163],
  [117,121,141,148,163],
  [35,37,83,87,93,97,107,117,121,141,163],
  [35,37,83,93,117,121,125,141,163],
  [37,93,98,109,125,131,141,157,169],
  [35,37,81,93],
  [17,35,47,81,93,111,113,121,143,145,149,155,163,167,168],
  [17,35,75,81,93,97,109,121,133,163,167,168],
  [81,137,140,157,168],
  [75,81,93,109,121,133,153,157,168],
  [35,49,109,121,147,151,154],
  [17,35,75,81,93,109,121,133,162,167,168],
  [75,93,109,121,129,133,153],
  [31,43,65,109,111,115,121,141,147,163,167],
  [17,35,75,81,93,109,121,168],
  [49,75,109,113,163,169],
  [81,89,112,153,157],
  [35,49,75,81,89,93,109,113,121,125,151,153,158,169],
  [17,35,71,75,81,89,93,109,121,153,157,169],
  [109,113,121,125,163,169],
  [17,25,35,71,75,81,89,93,109,121,153,169],
  [35,81,83,93,113,144],
  [93,109,113,121,156,169],
  [17,29,35,75,81,83,93,109,113,121,169],
  [29,75,109,121,123,125,135,141,163,169],
  [17,35,75,81,93,109,121,153,169],
  [17,35,75,93,109,113,121,147,169],
  [17,35,75,93,109,121,123,135,141,163,169],
  [17,35,75,93,101,109,121,135,141,163,169],
  [117,125,141,158,169],
  [17,35,75,81,93,109,121],
  [17,35,75,93,111,119,129,131,154,159,163],
  [81,89,101,112,121,148,157,163],
  [17,35,75,81,89,93,119,121,125,131,163,169],
  [17,35,75,81,89,93,121,125,131,163,169],
  [49,65,113,119,121,125,151,169],
  [17,35,75,81,89,93,121,125,131,169],
  [35,49,75,93,113,121,123,131,169],
  [17,35,75,81,89,93,121,131,169],
  [81,89,93,124,131,168],
  [35,93,113,117,121,125,131,152],
  [35,81,89,90,93,113,117,121,125,131,133,168],
  [17,35,75,81,93,121],
  [81,108,120,137,157],
  [49,65,75,81,109,120,125,133,137,151,153,157,169],
  [35,49,113,117,141,143,147,151,169],
  [17,35,65,75,81,113,120,125,133,137,151,157,167,169],
  [35,53,65,113,137,147,151,163,167,169],
  [17,65,78,101,113,141,151,163,169],
  [17,35,65,75,113,125,133,137,151,153,163,167,169],
  [17,35,75,81,93,113,120,125,133,151,167,169],
  [49,75,117,135,141,143,163],
  [17,35,75,81,93,113,120,125,133,167,169],
  [65,86,109,117,125,141,151,163],
  [35,93,101,125,141,147,151,167,169],
  [17,35,75,81,93,120,125,133,167,169],
  [35,81,93],
  [105,113,117,125,138],
  [35,105,113,117,119,125,139,163,169],
  [35,105,113,117,125,163,169],
  [81,83,84,105,141,159,163],
  [81,83,105,113,141,159,163,169],
  [35,81,83,105,113,119,121,125,159,163,169],
  [75,105,123,131,133,153,159,163],
  [35,81,83,105,113,119,125,151,163,169],
  [35,81,105,113,125,151,163,169],
  [35,81,105,111,119,121,129,135,141,148,163],
  [65,105,107,159,163],
  [35,81,86,105,121,125,135,151,163],
  [35,81,105,111,123,125,129,135,141,149,158,163,169],
  [65,105,111,123,135,143,149,163,167],
  [35,81,105,121,125,135,151,163,169],
  [105,109,126,141,163],
  [65,86,105,125,163],
  [65,105,125,141,163,167,169],
  [84,105,109,141,163],
  [35,51,105,109,125,133,141,163,167,169],
  [35,81,105,125,151,163,169],
  [23,35,55,65,105,109,141,163,169],
  [35,55,59,65,79,81,89,99,105,137,147,151,163,169],
  [35,65,81,109,111,123,137,142,147,151,153,163,169],
  [13,35,55,65,81,103,105,109,137,151,163,169],
  [65,81,89,105,131,141,149,153,159,163,169],
  [81,89,96,105,141,143,153,169],
  [13,65,81,89,97,114,141,143,169],
  [13,55,65,81,89,105,131,141,149,153,163,169],
  [35,81,105,151,163,169],
  [71,81,89,116,129,149,155,157],
  [76,105,117,149,151,155,157],
  [65,71,81,87,89,105,127,129,149,151,155,157],
  [35,65,81,87,89,105,141,151,157,169],
  [81,89,105,107,117,137,138,157],
  [13,35,53,81,89,105,107,117,137,141,151,157],
  [13,35,53,65,81,89,105,107,137,141,151,157,169],
  [35,65,81,89,105,107,117,119,143,151,157,159],
  [13,35,65,81,89,105,141,151,157,169],
  [23,65,105,107,109,117,131,141,151,169],
  [35,105,106,131,141,157,169],
  [35,65,81,105,141,151,157,169],
  [35,81,105,117,125,138,151,157,159],
  [27,47,90,159,161],
  [27,35,81,105,117,125,141,151,157,169],
  [35,105,106,121,125,141,157,169],
  [27,35,90,105,113,125,141,157,169],
  [35,81,105,141,151,157,169],
  [81,107,144,153,157,159],
  [81,105,107,127,147,151,153,155,157],
  [29,57,134,157],
  [35,81,105,107,147,151,153,157,159],
  [35,81,105,107,113,143,147,151,153,157],
  [35,81,105,107,147,151,153,157],
  [35,81,87,105,117,119,142,147,151,153,155,157],
  [35,81,87,105,117,119,129,147,151,153,155,157],
  [47,129,131,155,157],
  [35,81,87,105,119,129,147,151,153,155,157],
  [35,81,105,151,169],
  [35,105,109,117,121,122,133,151,155,157],
  [35,81,90,105,109,117,121,133,151,155,157,168],
  [35,81,90,105,117,121,133,151,155,157,167,168],
  [71,119,131,143,145,147,151,155,157],
  [35,81,90,105,121,133,151,155,157,167,168],
  [35,105,121,133,139,142,155,163],
  [45,95,105,109,133],
  [71,105,121,133,135,139,143,163,167],
  [35,105,121,133,145,151,155,163,167],
  [71,105,109,123,133,147,149,151,155,163,167],
  [71,105,109,121,133,151,155,161,163,167],
  [71,105,117,121,131,133,147,151,163,167],
  [35,81,90,105,121,133,151,155,167,168],
  [35,79,109,121,133,147,151,154,161],
  [35,71,105,121,133,145,147,151,154,161,167],
  [97,101,110,121,127],
  [35,81,105,151],
  [81,105,109,121,126,133,155,157,163],
  [35,81,105,109,117,121,133,155,157,163],
  [35,81,89,105,117,125,153,157,163],
  [35,81,105,117,121,133,147,155,157,163],
  [35,81,105,119,121,135,141,148,163],
  [35,81,105,121,133,147,155,157,163],
  [81,105,109,117,122,147,157,163,169],
  [81,105,109,117,121,147,155,157,163,169],
  [35,81,105,117,121,147,155,157,163,169],
  [35,81,105,121,147,155,157,163],
  [105,109,117,121,141,163],
  [35,81,105,108,141,153,155,157],
  [35,81,105,121,155,157,163],
  [35,81,105,117,120,133,147,153,157,163,169],
  [35,81,105,109,117,120,133,147,155,157,163,167,169],
  [35,81,105,120,133,146,155,157,169],
  [35,81,105,117,120,133,147,155,157,163,167,169],
  [35,81,105,155,157,163],
  [35,81,105,117,121,127,139,157,161,163],
  [81,83,109,113,121,135,139,147,161,163],
  [35,81,83,105,113,121,135,139,147,157,161,163],
  [35,81,105,121,127,139,157,161,163],
  [35,81,105,120,133,147,153,157,163,169],
  [81,105,120,127,139,141,157,161,163,169],
  [35,81],
  [81,105,109,117,121,147,157,163,169],
  [81,105,109,121,147,153,157,163,169],
  [27,69,81,153,157,168],
  [27,47,55,81,89,131,157],
  [27,55,69,81,105,121,147,153,157,163],
  [81,105,117,121,141,147,157,163,169],
  [51,81,105,121,133,141,147,157,163,169],
  [105,117,121,141,147,157,163,167],
  [27,55,81,105,121,133,141,147,157,163],
  [27,55,69,81,105,121,147,157,163],
  [27,55,69,81,105,117,121,141,157,163],
  [15,55,81,105,121,157,163],
  [105,109,117,121,125,141,169],
  [105,109,117,121,154],
  [15,55,81,86,89,105,109,117,121,133,137,151,155,157],
  [105,109,117,121,138],
  [85,89,134,155,157],
  [15,55,63,81,89,105,109,117,121,139,141,151,155,157],
  [63,81,87,89,105,109,110,117,121,147,151,153,155,157],
  [15,55,63,81,89,105,109,117,121,139,151,155,157],
  [55,63,81,105,109,111,117,121,131,141,151,155,157],
  [63,110,121,131,155,157],
  [15,55,81,105,109,117,121,151,157],
  [89,114,117,125,141,155,157],
  [15,55,89,117,121,125,139,141,155,157],
  [15,55,81,89,105,111,117,121,125,141,151,155,157],
  [15,55,81,89,105,111,117,121,131,141,151,155,157],
  [55,81,89,105,131,140,155,157],
  [15,55,81,89,105,117,121,131,151,155,157],
  [15,55,81,105,117,121,151,157],
  [67,81,83,95,105,106,113,121,151,157],
  [67,81,95,105,121,135,139,149,166],
  [15,55,81,105,121,157],
  [27,47,55,81,87,105,117,119,121,141,155,163],
  [87,105,109,113,117,121,163,169],
  [15,55,81,87,89,105,109,113,117,121,151,155,163],
  [15,27,47,55,81,89,105,113,117,121,151,155,163],
  [15,27,55,69,81,89,105,117,121,151,163],
  [51,71,109,121,133,140,163,169],
  [51,55,95,105,109,121,133,163,169],
  [27,51,81,83,84,105,141,151,163],
  [27,51,55,69,81,83,95,105,131,133,141,151,155,163,169],
  [27,51,55,69,81,83,95,105,121,131,133,151,155,163,169],
  [15,27,55,69,81,89,105,121,151,163],
  [15,27,55,95,105,107,109,119,121,127,131,151,155],
  [15,27,55,105,109,121,131,141,151,163,169],
  [15,27,55,95,105,109,121,122,131,151,155,163,169],
  [15,27,55,67,95,105,109,121,125,131,151,155,163,169],
  [15,27,55,69,105,109,121,131,151,163,169],
  [71,105,107,109,121,133,151,155,163,167],
  [15,55,81,105,121],
  [15,55,81,105,109,133,141,151,155,163,167,169],
  [55,86,105,109,133,155,157,167],
  [105,123,127,129,131,133,151,155,157],
  [15,55,81,105,109,133,141,151,155,167,169],
  [55,97,105,109,119,125,133,153],
  [15,55,81,105,109,120,133,151,155,167,169],
  [15,55,81,105,109,120,133,155,167,169],
  [69,105,117,131,133],
  [15,55,81,105,120,133,155,167,169],
  [55,63,127,148],
  [106,131,139,149,169],
  [9,15,55,105,107,117,127,131,133,149],
  [9,15,39,55,59,63,99,105,127,131,133,139,149,169],
  [55,63,82,127],
  [15,55,81,105],
  [47,55,93,131,149,155,169],
  [15,55,93,117,131,133,149,155,169],
  [33,65,81,93,113,117,125,131,149,158,161,163,169],
  [15,55,81,93,107,117,131,133,149,161,163,169],
  [15,55,81,93,107,117,131,133,149,161,169],
  [15,55,81,93,117,131,133,149,169],
  [15,73,81,83,93,117,131,133,139,159,163,169],
  [15,55,81,93,117,131,133,169],
  [55,65,69,93,113,117,131,149,151,163],
  [65,81,93,109,117,121,131,133,137,149,157,163,168],
  [15,55,81,93,117,121,131,133,149,163,167,168],
  [15,55,81,93,117,121,131,133,149,167,168],
  [15,45,81,90,93,117,121,131,148,159,163,168],
  [15,55,81,93,117,131,133],
  [69,93,101,113,117,121,131,141,145,161,163,167,169],
  [15,55,93,117,121,131,149,163,167,169],
  [15,55,81,93,117,121,131,149,167,169],
  [15,93,99,117,121,131,148,155,163],
  [15,55,81,93,117,131],
  [56,111,129,151],
  [55,81,83,87,93,95,131,141,149,151,163,169],
  [55,69,81,83,93,95,131,149,151,163],
  [67,69,81,83,113,135,146,157,163,169],
  [67,69,81,83,113,131,135,149,157,163,169],
  [55,69,81,83,93,95,131,149,163],
  [7,29,78,81,83,143,159],
  [15,55,81,83,93,95,131,163],
  [67,109,113,118,125,151,169],
  [15,55,81,93,131],
  [67,101,109,121,125,141,149,151,163,169],
  [55,69,81,89,109,121,125,151,163,169],
  [109,113,118,163,169],
  [15,55,69,81,89,93,109,151,163,169],
  [55,69,112,157],
  [55,69,81,89,93,109,117,121,129,143,157],
  [55,69,81,89,116,123,143,157],
  [109,113,128,163,169],
  [55,69,81,89,93,109,121,123,129,157],
  [15,55,81,89,93,109,163,169],
  [55,81,89,93,109,113,117,121,125,151,157,158,169],
  [15,55,81,89,93,109,113,117,121,125,151,157,169],
  [15,55,81,89,93,109,117,121,125,151,157,169],
  [15,55,81,89,93,109,121,125,151,157,169],
  [15,55,81,89,93,109,169],
  [13,93,95,109,121],
  [47,55,82,93,95,109,121,125,129,133],
  [81],
  [93,105,109,113,117,121,129,155,169],
  [55,93,105,109,117,121,129,169],
  [67,74,93,105,109,113,121,157,169],
  [55,93,95,105,109,113,121,129,169],
  [57,67,109,121,123,125,163,169],
  [55,93,105,109,121,129,169],
  [93,107,109,113,119,121,128,169],
  [55,93,105,109,121,169],
  [55,93,105,109,113,121,123,125,129,167],
  [55,93,105,109,113,121,125,129,167],
  [67,105,119,121,123,157],
  [47,55,105,109,121,129,143,157,163],
  [105,109,121,129,137,154,167],
  [55,105,109,119,121,123,129,157,163],
  [55,93,105,109,113,121,129,167],
  [55,93,97,105,109,119,121,123,143,149,157],
  [55,93,97,105,109,113,121,123,143,149,157,167],
  [55,93,97,105,109,113,121,123,167],
  [55,93,105,109,113,121,167],
  [17,37,55,93,105,109,112,121,157,167],
  [55,67,93,101,105,109,112,121,123,167],
  [13,55,93,105,109,121,127,155,167],
  [55,93,105,109,121],
  [69,87,105,107,109,117,121,143,157,163],
  [35,69,105,109,121,123,125,157,163],
  [15,35,93,105,109,121,163],
  [93,105,109,121],
  [114,117,125,133,137,155,157],
  [85,133,137,140,155,157],
  [54,105,137,163],
  [67,109,111,117,123,137,149,163],
  [89,105,109,111,117,123,137,149,155,157,159,163],
  [89,105,109,111,117,123,133,155,157,163],
  [67,117,123,147,149,155,161,163],
  [89,105,109,117,123,133,155,157,163],
  [105,109,111,117,123,131,133,137,149,155,159,163],
  [23,55,105,109,111,117,123,131,133,149,155,163],
  [35,96,105,123,131,133,155,157],
  [105,109,117,123,133,155,157,163],
  [105,109,117,133,155,157,163],
  [83,85,105,117,129,137,147,153,157,159,163],
  [105,109,117,133,157,163],
  [105,109,122,141,163],
  [25,105,123,131,133,135,147,163],
  [105,109,133,157,163],
  [55,105,109,117,123,125,133,137,141,155,163],
  [55,105,109,117,123,125,133,137,155,163],
  [55,105,109,117,123,125,133,137,163],
  [55,75,83,105,106,109,125,137,163],
  [55,105,109,123,125,133,137,163],
  [93,105,109,133,163],
  [89,105,117,125,134,141,155,157],
  [25,117,123,125,135,147,151,161],
  [102,105,109,117,123,125,133,137,141,147,151,155,157,161],
  [93,102,105,109,117,123,125,133,137,141,151,155,157,161],
  [93,102,105,109,117,123,125,133,137,151,155,157],
  [105,109,117,123,125,133,137,147,151,157,161,167],
  [87,93,102,105,109,117,123,125,128,133,137,139,149,151,157,159,161],
  [93,102,105,109,117,123,125,133,137,151,157],
  [93,102,105,109,123,125,133,137,151,157],
  [93,105,109],
  [89,105,117,123,125,135,137,141,153],
  [89,105,113,117,123,125,131,134,141,153,155],
  [89,105,117,123,125,131,137],
  [89,105,117,123,125,131,133,135,155,157,163],
  [89,105,117,123,125,131,135,155,157,163],
  [89,105,117,123,125,131,135,157,163],
  [89,93,105,117,123,125,131],
  [55,89,105,117,123,135,141,153,157],
  [55,89,93,105,113,117,123,131,134,141,155,157,169],
  [89,93,105,117,123,131],
  [89,93,99,105,117,131,152],
  [55,89,117,119,121,125,135,139,141,155,157,161],
  [89,93,111,113,117,119,121,125,135,139,141,148,155,157,161],
  [89,93,99,105,111,113,117,121,125,131,135,139,155,157],
  [74,105,125,157],
  [53,89,93,99,105,111,113,117,121,125,131,135,157],
  [53,89,93,99,105,111,117,125,141,155,157,169],
  [53,89,93,99,105,111,117,121,125,131,155,157,169],
  [89,93,99,105,111,117,121,125,131,135,153,157],
  [89,93,99,105,111,117,131,135,153,157],
  [53,89,93,99,105,111,117,125,131,134,155,157,169],
  [89,93,99,105,111,113,117,125,131,134,153,157,169],
  [89,93,99,105,111,117,131,153,157],
  [89,93,105,117,131],
  [75,93,105,113,125,131,155,157,169],
  [75,97,105,113,131,135,159,161,163],
  [75,93,95,105,113,125,128,131,135,157,161,169],
  [75,93,113,121,123,125,131,135,147,157,161,169],
  [93,95,105,113,125,131,135,157,169],
  [67,105,106,121,157,163,169],
  [93,95,105,131,157,169],
  [106,121,125,163,169],
  [121,125,128,163,169],
  [67,97,101,121,127,129,151,155,163],
  [55,105,125,131,135,141,151,153,163,169],
  [105,113,121,125,141,163,169],
  [105,106,111,113,123,125,131,133,151,153,163,169],
  [98,105,113,125,131,133,137,141,151,153,163,169],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[561]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 132 := by decide +kernel

def hints0 : List (List ℕ) := [
  [119,117,62,108,60,114,57,121,59,105,56,123,55],
  [124,123,55,108,62,117,61,111,58,122,57,116,54],
  [125,123,54,116,115,57,122,121,59,106,105,56,99,53,127,51,113,112,61,119,60,94,58,97,50],
  [113,112,20,67,40,74,28,66,17],
  [135,56,107,53,127,51],
  [17,66,29,108,62,103,102,59,120,58,97,50,130,48],
  [104,103,62,109,108,59,121,55,125,54,116,57,90,52],
  [94,93,50,130,129,49,101,56,107,105,53,127,51,113,58,120,59,104,48],
  [139,23,73,43,68,36,65,30,70,7,103,102,48,131,130,50,95,49,101,56,107,105,59,120,58,113,53,127,51],
  [118,117,60,94,93,50,130,129,49,100,61,112,51,127,53,106,59,104,48],
  [113,112,58,122,57,116,114,60,119,61,99,56,124,54],
  [104,102,62,109,52,92,49,131,48],
  [106,105,56,123,55,98,53,95,50],
  [56,123,41,81,34,72,22],
  [110,109,62,103,48,130,144,59,120,145,107,53,95,50,98,55,123,23,73,43,68,36,65,32,76,8],
  [146,52,92,49,131,129,48,103,62,108,144,59,120,145,107,53,95,50,98,55,123,23,73,43,68,36,65,30,70,7],
  [128,127,143,147,97,96,40,74,28,66,16,73,36,65,8,76,35,120,145,107,53,95,50,130,129,49,92,52,109,62,103,48],
  [107,105,59,143,126,104,53,95,50,130,48]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 132 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 132) : Known a db 150 :=
  extend proof0 h

def hints18 : List (List ℕ) := [
  [60,119,118,61,100,99,148,51,135,113,98,96,58,120,17,66,149,41,81,29,110,108,62,103,102,59,106,48,131,130,50,95,53,126,52,92,49],
  [145,107,53,127,51,135,113,96,58],
  [151,120,59,106,105,53,127,126,52,110,51,113,41,81,29,66,17],
  [110,109,62,103,48,131,130,50,98,97,55,123,49,100,61,119,23,73,43,68,36,65,32,76,11,71,45,85,21,69,6],
  [135,113,96,58],
  [128,127,153,52],
  [152,95,155,51,154,135,120,113,98,59,105,50,130,48,103,62,108,41,81,29,66,17],
  [156,104,102,62,109,108,52,128,126,51,135,113,98,48,130,50,95,53,107,41,81,29,66,17],
  [157,117,61,100,49,131,129,48,104,152,103,95,50,98,135,97,51,128,52,110,55,123,23,73,43,68,36,65,30,70,7],
  [150,114,57,91,90,158,101,99,61,117,49,131,129,48,104,103,62,109,108,52,128,126,51,113,17,66,29,81,41,107,105,59,120,58,97,53,95,50],
  [104,103,62,108,59,106,105,53,127,51,113,41,81,29,66,17],
  [160,48,130,50,98,136,135,123,55,108,62,102,59,106,53,127,51],
  [152,92,90,59,106,57,114,141,98,135,53,127,51],
  [151,120,161,117,61,100,162,104,48,131,130,50,98,136,135,123,55,110,51,128,52,92,49],
  [107,106,137,81,41],
  [130,129,49,92,52,109,62,103,48],
  [17,66,164,53,126,165,50,97,58,120,160,59,105,48,131,49,92,52,110,41,81,29],
  [166,113,51,128,165,127,53,107,106,59,120,50,97,41,81,34,72,22,123,23,73,43,68,36,65,6,69,21,85,45,71,11,76,32,109,108,52,90,29,66,15]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof18 : verify db 150 hints18 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply18 (a : ℕ → Bool) (h : Known a db 150) : Known a db 168 :=
  extend proof18 h

def hints36 : List (List ℕ) := [
  [159,94,93,163,101,99,61,119,117,167,143,128,126,53,164,113,51],
  [163,101,166,113,51,128,165,50,98,55,110,108,62,103,52,92,49,131,48],
  [169,94,150,114,57,91,90,152,101,49,131,48,103,62,108,55,98,96,140],
  [170,102,62,108,55,98,96,140,91,57,114,150,94,163,101,143,128,126,53,164,113,51],
  [98,96,140],
  [171,93,150,114,57,91,90,172,55,110,108,62,103,52,128,51,135,101,49,131,48],
  [168,125,124,23,73,22,72,173,117,61,100,99,56,105,46,81,34,120,59,104,48,131,49,91,57,114,150,94,93,163],
  [106,105,53,127,126,52,110,51,113,41,81,29,66,17],
  [160,151,101,48,131,49,92,175,59,143,128,126,102,62,108,53,107,51,113,41,81,29,66,17],
  [59,105,145,99,61,119,41,81,34,72,22,125,123,23,73,36,65,6,69,21,86,85,45,71,4,64,26,110,109,62,103,48,130,50,97,58,113,51,127,153,91,29,66,15],
  [176,95,93,177,104,102,62,108,48,130,50,98,97,55,123,23,73,43,68,36,65,30,70,7],
  [20,67,174,122,121,178,117,61,100,99,154,151,145,105,95,93,59,104,102,51,128,48,131,130,50,98,97,49,92,52,110,55,123,23,73,43,68,36,65,30,70,7],
  [53,107,106,41,81,29,110,108,62,103,102,59,120,151,101,52,92,49,131,48],
  [97,96,50,165,101,40,74,28],
  [104,103,62,108,59,105,41,81,29],
  [180,95,181,58,120,182,48,131,130,50,98,40,74,28,101,143,59,105,49,92,52,110,41,81,29],
  [55,123,136,101,165,50,94,29,81,23,73,46,119,60,114,57,91,90,52,109,62,103,49,131,48],
  [53,106,59,121,120,58,97,96,184,110,108,62,103,52,92,90,48,131,49,101,136,123,100,22,72,31,68,42,71,24,64,4]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof36 : verify db 168 hints36 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply36 (a : ℕ → Bool) (h : Known a db 168) : Known a db 186 :=
  extend proof36 h

def hints54 : List (List ℕ) := [
  [144,59,120,58,97,50],
  [28,74,47,79,10,70,186,165,100,6,65,36,73,23,123,55,96,58,122,120,59,106,38,84,33],
  [29,81,187,101,165,50,98,97,58,122,55,123,23,73,46,119,60,114,57,91,90,52,109,62,103,49,131,48],
  [185,95,93,18,69,188,110,108,62,103,52,92,48,131,130,50,97,58,122,120,59,106,49,101,100,28,74,47,79,10,70,33,84,38,65,6],
  [183,67,189,143,104,102,101,62,108,48,130,29,83,28,74,47,79,19,72,24,64,10,70,5,116,2,63,14,86,33,122,58,97,96,55,123,136,95,50],
  [29,81,46,73,23,124,123,55,98,96,58,122,22,72,24,64,3,69,21,86,85,45,71,33,70,11,76,10,79,4,104,48,130,50,95,94,60,114,57,90,53,106,52,109,44,68,32],
  [122,120,59,106,57,114,60,93,53],
  [53,106,59,121,57,114,60,94,50,129,49,101,136,123,100,22,72,31,68,42,71,24,64,4],
  [192,58,97,96,193,95,93,60,114,57,121,59,105,50,129,49,101,100,56,123,22,72,31,68,42,71,24,64,4],
  [107,106,56,124,123,22,72,31,68,44,79,24,64,10,70,5,114,60,94,50,97,58,122,33,86,21,69,3],
  [179,112,111,51,128,127,17,66,190,118,117,191,110,52,92,90,194,104,48,131,130,49,101,100,195,53,95,93,60,114,57,122,58,97,50],
  [55,96,58,113,111,51,128,20,67,41,81,29,66,16,73,36,65,10,70,33,86,84,21,69,6,100,165,118,49,92,52,109,45,71,32,76,11],
  [53,107,106,59,121,120,56,124,123,44,68,197,108,62,118,32,76,11,71,45,85,84,33,70,21,69,10,128,51,112,20,67,41,82,9],
  [119,118,165,100,61],
  [165,100,62,109,52,90,47,74,28,66,16,73,36,65,15,69,6],
  [125,123,56,105,59,121,33,86,23,73,46,82,21,69,9],
  [127,126,51,113,112,20,67,10,70,200,117,61,100,49,92,52,110,201,55,96,58,122,120,59,105,56,124,41,82,33,86,21,69,9],
  [62,108,47,74,28,66,16,73,36,65,7,70,30,68,44,105,56,123,55,96,43]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof54 : verify db 186 hints54 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply54 (a : ℕ → Bool) (h : Known a db 186) : Known a db 204 :=
  extend proof54 h

def hints72 : List (List ℕ) := [
  [56,123,41,82,2,63,12,92,90,192,49,100,61,112,111,58,96,55,110,26,86,14],
  [130,129,48,103,202,198,93,203,118,117,60,115,114,5,64,24,72,19,67,204,105,59,121,57,91,49,100,61,112,51,128,44,68,30,70,10],
  [144,44,68,30,94,93,53,107,56,123,55,98,50],
  [110,108,62,103,52,92,49,131,48],
  [121,120,58,97,96,55,201,119,50,94,203,103,60,114,57,91,49,131,48],
  [10,70,207,206,127,51,113,208,59,105,56,123,55,98,96,50,94,43,68,30],
  [186,144,95,59,120,58,96,55,123,56,107,53],
  [209,128,126,51,113,210,108,62,103,48,131,49,91,15,69,9,82,46,119,192,58,97,50,95,94,60,114,57,121,59,106,53],
  [125,124,172,55],
  [128,126,210,113,51],
  [212,21,86,213,10,70,206,127,51,113,33,122,121,59,105,58,96,56,123,55],
  [59,120,58,97,50,95,53,107,56,124,44,68,32,76,21,85,45,71,11],
  [47,74,28,66,16,73,36,65,211,100,6,69,15,91,90,214,110,108,52,128,126,51,113,112,61,119,215,106,105,56,124,53,95,50,97,58,120,35,76,21,85,45,71,11],
  [213,10,70,206,127,201,55,98,96,51,113,112,58,120,59,105,50,94,30,68,43,73,20,67,41,81,29,66,16],
  [59,121,120,44,68,32,76,11,71,45,84,33,70,10,128,51,113,215,112,69,58,97,50,95,53,107,20,67,41,82,9],
  [218,106,53,95,93,60,114,50,98,97,5,64,26,84,45,71,11,76,32,68,43,73,16,66,28,74,40,67,20,112,111,58,192,90,52,128,51],
  [121,120,58,97,57,114,60,94,50],
  [205,216,118,117,217,110,108,219,127,126,52,90,51,113,112,20,67,10,70,220,59,105,56,124,41,82,9,69,21,86,33,122,58,96,40,74,28,66,15]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof72 : verify db 204 hints72 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply72 (a : ℕ → Bool) (h : Known a db 204) : Known a db 222 :=
  extend proof72 h

def hints90 : List (List ℕ) := [
  [125,123,23,73,43,68,30,70,10,128,51,112,61,119,117,47,74,35,76,20,67,41,82,11,71,45,85,21,69,9],
  [207,118,192,90,52],
  [58,120,59,106,105,53,95,93,50,98,222,55,110,108,223,128,51,112,61,119,192,117,91,62,103,49,131,48],
  [224,97,96,50,95,94,53,106,59,44,68,30,70,10,128,51,112,61,119,220,117,91,49,131,48,103,62,108,55,123,23,73,36,65,7],
  [58,122,120,59,105,41,82,81,33,86,29,66,16,73,43,68,30,94,50,98,55,125,21,69,9],
  [225,127,126,51,112,61,117,207,20,67,10,70,226,97,50,94,30,68,44,105,41,82,81,29,66,9,69,15,91,90,52,109,62,103,49,131,48],
  [59,121,44,68,33,86,30,94,50,98,55,125,123,23,73,36,65,21,69,6],
  [227,113,111,61,119,117,51,128,207,127,10,70,228,106,105,53,95,93,60,114,50,98,97,55,222,125,121,57,91,90,155],
  [113,111,61,117,165,128,51],
  [118,117,61,112,51,127,192,58,96,55,123,23,73,46,81,36,65,29,66,15,69,6],
  [231,165,128,126,51,112,61,119,192,58,96,55,125,123,23,73,36,65,20,67,7,70,6,69,21,86,33,121,182,66,15],
  [221,101,99,229,130,129,49,92,91,48,103,230,232,110,108,62,117,61,112,52,128,51],
  [101,143,117,99,61],
  [143,100,62,109,61,119,52,90,220,47,74,35,76,28,66,15,69,9,82,41,107,105,44,68,30,94,50,97,58,122,57,114,33,84,38,65,8],
  [57,114,60,94,50,98,55,125,123,33,86,23,73,46,82,21,69,9],
  [10,70,234,235,118,117,61,100,49,91,236,122,58,97,96,55,123,56,105,50,94,44,68,30],
  [61,100,99,49,91,28,66,15,69,9,82,46,73,41,107,53,95,50,98,55,123,23],
  [85,84,26,64,5,114,60,94,93,53,107,50,98,55,125,41,82,21,69,9]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof90 : verify db 222 hints90 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply90 (a : ℕ → Bool) (h : Known a db 222) : Known a db 240 :=
  extend proof90 h

def hints108 : List (List ℕ) := [
  [62,109,47,74,238,119,239,45,71,11,76,35,220,120,91,58,97,96,55,123,50,95,53,107,56,101,49],
  [51,112,20,67,237,126,240,118,117,238,74,61,100,49,91,40,98,96,58,122,57,114,60,94,50],
  [57,114,60,93,53,106,44,68,33,84,45,71,32,76,11],
  [241,128,127,10,70,206,101,143,118,49,92,91,52,109,242,122,58,97,50,95,94,53,106,44,68,30],
  [98,97,58,122,57,114,60,93,53,107,41,82,40,74,28,66,15,69,9],
  [51,112,61,100,99,49,92,91,52,126,20,67,244,50,95,94,60,114,57,122,58,96,53,107,41,82,40,74,28,66,15,69,9],
  [243,110,108,62,118,117,245,128,127,52,90,10,70,242,122,58,97,50,95,94,53,106,44,68,30],
  [196,80,78,233,104,102,48,131,130,246,113,111,51,128,234,127,10,70,206,110,108,62,117,61,100,52,92,49],
  [115,114,57,122,58,96,55,125,54],
  [58,122,120,57,116,54,125,124,55,98,50,95,94,60,118,53,107,106,59,102,56,99,23,73,43,68,31,72,22,78,47,74,35,76,19,67,39,71,11],
  [248,249,97,96,55,125,123,54,116,57,122,121,50,95,94,60,119,53,106,59,102,23,73,46,81,34,72,19,67,40,74,39,71,35,76,11],
  [95,94,60,115,54,124,53,107,106,59,104,56,101,49,131,48],
  [251,50,98,55,125,123,54,115,60,93,53,107,106,59,104,56,101,49,131,48],
  [210,101,99,59,106,53,95,50,98,55,123,49,131,48,103,23,73,43,68,31,72,19,67,40,74,39,71,35,76,11],
  [47,74,44,68,35,76,31,72,19,67,39,71,11],
  [58,120,252,119,118,253,104,102,48,131,49,101,144,100,254,78,17,66,29,83,81,46,73,23,123,55,98,50,95,94,53,107,41,67,18,69,9],
  [250,91,255,97,96,55,125,123,54,116,115,50,95,94,60,119,53,107,106,56,101,49,131,48,104,103,59,120,23,73,46,81,34,72,29,66,19,67,40,74,25,64,17,80,5],
  [192,91,60,115,54,124,56,101,99,49,131,48,103,23,73,43,68,32,76,31,72,19,67,39,71,11]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof108 : verify db 240 hints108 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply108 (a : ℕ → Bool) (h : Known a db 240) : Known a db 258 :=
  extend proof108 h

def hints126 : List (List ℕ) := [
  [40,74,39,71,35,76,11],
  [98,97,58,122,120,59,106,105,53,93,257,119,118,62,103,48,131,258,67,18,69,9,82,46,73,23,124,54,116,57,91,90,49,101,100,16,66,28,74,37,65,6],
  [220,91,60,115,54,125,124,56,101,49,131,48,103,62,117,23,73,46,81,34,72,22,78,44,68,32,76,19,67,39,71,11],
  [41,81,39,71,34,72,11,76,32,68,44,78,145,101,49,91,57,116,54,125,22],
  [259,50,95,94,53,107,106,59,121,120,260,119,118,62,103,48,131,261,67,18,69,9,83,82,46,73,34,72,23,124,123,54,116,57,91,49,101,22,78,47,74,28,66,16],
  [116,114,60,93,54,124,56,107,53],
  [98,258,120,97,58],
  [264,50,95,94,60,115,114,54,124,53,107,56,101,49,91,220,258,96,58,122,57],
  [95,94,60,115,54,124,56,107,53],
  [263,266,50,97,58,122,57,91,90,49,100,31,68,43,73,23,124,54,115,60,93,53,106,44,78,17,66,28,74,37,65,27,70,7],
  [256,108,262,104,102,62,118,48,131,265,67,19,72,267,101,99,49,92,91,220,31,68,42,71,11,76,35,74,37,65,7,70,27,66,17,78,242,122,58,97,50,95,53,106,44],
  [266,263,50,98,258,121,120,97,57,90,12,72,34,81,41,107,53,93,60,115,54,125,124,55,108,32,68,43,73,23],
  [53,95,50,98,258,121,97,40,74,38,65,33,70,7,103,48,131,238,108,49,91,57,116,54,124,32,68,43,73,23],
  [122,145,121,78,59,104,102,62,108,48,131,238,74,47],
  [1,63,14,86,85,269,119,118,61,100,270,107,106,56,124,54,116,41,81,271,57,91,90,49,131,48,104,59,120,34,72,12],
  [258,98,149,50,95,94,60,115,54,125,53,106,59,102,254,78,41,81,34,72,22],
  [95,93,60,115,114,57,91,54,125,50,98,55,108,62,103,49,131,48],
  [116,115,60,94,57,91,50,98,49,131,48,104,40,74,25,64,4]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof126 : verify db 258 hints126 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply126 (a : ℕ → Bool) (h : Known a db 258) : Known a db 276 :=
  extend proof126 h

def hints144 : List (List ℕ) := [
  [273,121,274,53,107,106,41,81,34,72,275,54,125,22,80,78,47,74,44,68,32,108,55,98,50,94,60,114,25,64,5],
  [268,113,111,20,67,39,71,11,76,272,101,99,61,119,117,276,122,274,120,258,98,53,106,59,102,62,108,252,91,57,114,60,94,50],
  [91,90,52,110,109,55,96,49,131,48,103,62,117,46,81,43,68,34,72,30,70,22,80,10],
  [82,81,34,72,22,80,10,70,27,66,15,69,9],
  [278,57,121,279,46,117,149,41],
  [50,94,60,115,114,54,125,124,23,73,280,122,120,57,91,90,52,110,109,55,96,49,131,48,104,103,62,117,59,105,56,99,61,111,226,70,43,68,31,72,22,80,10],
  [115,114,57,121,54,125,124,55,207,117,110,61,99,56,105,59,104,52,92,49,131,48],
  [282,60,93,25,64,4,234,143,117,104,48,131,49,92,52,110,55,123,28,66,23,73,46,82,15,69,9],
  [283,91,90,52,110,109,55,125,123,54,115,60,93,275,121,49,131,48,104,103,62,117,61,99,59,105,56],
  [57,116,54,125,124,55,110,52,92,49,131,48,104,59,105,56,99,41,82,23,73,43,68,31,72,22,80,10,70,27,66,15,69,9],
  [281,98,97,40,74,284,111,58,122,120,285,90,52,110,55,125,54,275,115,93,60],
  [40,74,28,66,15,69,9,82,41,107,105,6,65,38,85,14,113,220,112,61,117,59,102,62,108,248,60,94,55,125,54,116,57,122,58,97,50],
  [98,96,50,94,60,115,54,125,124,23,73,43,68,31,72,30,70,22,80,10],
  [39,71,286,101,100,1,63,288,287,90,52,110,55,125,123,54,115,60,94,50,97,23,73,43,68,31,72,12],
  [248,115,114,108,57,122,54,125,279,124,23,73,46,117,207,101,62,102,59,105,56],
  [104,103,59,105,56,99,31,72,19],
  [220,290,60,94,50,98,97,58,122,57,116,54,125,124,55,110,52,92,23,73,43,68,291,48,131,49,101,100,56,105,59,102,31,72,19],
  [288,99,98,96,58,120,59,105,56,124,54,115,60,94,50]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof144 : verify db 276 hints144 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply144 (a : ℕ → Bool) (h : Known a db 276) : Known a db 294 :=
  extend proof144 h

def hints162 : List (List ℕ) := [
  [104,293,55,125,123,54,115,60,94,50,97,58,120,291,68,43,73,23],
  [289,67,20,111,292,91,90,52,110,294,48,131,49,101,100,288,55,125,123,56,105,54,115,60,94,50,97,58,120,59,102,23,73,43,68,31,72,19],
  [125,124,55,207,108,101,62,102,59,105,56],
  [55,207,110,108,101,62,102,52,90,57,122,279,46,73,16,66,28,74,47,79,27,70,10],
  [109,108,52,90,29,66,15],
  [296,54,116,297,123,23,73,46,82,81,9,69,298,62,103,102,59,105,56,101,207,48,131,49,91,29,66,15],
  [55,125,123,54,116,57,91,90,52,109,62,103,102,48,131,49,101,201,100,70,61,111,23,73,46,81,29,66,17,80,10],
  [299,121,120,300,110,52,90,57,116,54,125,279,124,46,73,23],
  [122,279,121,58,111,61,100,149,41,67,20],
  [302,57,116,54,124,23,73,46,279,120,43,68,30,70,10,80,22,72,31,100,149,99,56],
  [31,72,30,70,22,80,10],
  [303,91,90,52,109,62,103,102,48,131,49,101,100,304,68,43,73,16,66,28,74,47,79,27,70,10],
  [277,126,295,119,118,301,98,96,50,94,305,125,123,54,115,23,73,46,82,81,43,68,30,70,10,80,9,69,298,62,102,32,76,21,85,18,67,8,65,38,107,106,59,120,145,99,61,111,58],
  [106,105,56,124,54,116,57,122,279,41,67,20,111,58,96,55,108,62,117,46,73,19,72,34,83,16,66,27,70,9,69,21,85,38,65,7],
  [307,59,121,120,279,57,116,54,124,56,107,23,73,46,117,165,138,100,96,43,68,31,72,22,80,78,47,74,28,66,15,69,10,70,33,84,38,65,6],
  [308,101,165,117,99,61,111,49,92,52,110,55,96,58,122,57,116,54,124,23,73,46,82,81,29,66,15,69,9],
  [46,82,43,68,31,72,22,80,10,70,33,86,21,69,9],
  [309,91,90,52,110,109,62,117,55,96,49,101,100,61,111,58,122,120,59,105,56,124,310,73,16,66,28,74,37,65,27,70,7]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof162 : verify db 294 hints162 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply162 (a : ℕ → Bool) (h : Known a db 294) : Known a db 312 :=
  extend proof162 h

def hints180 : List (List ℕ) := [
  [122,121,59,106,105,53,93,60,119,118,62,108,55,96,58,111,61,99,20,67,145,78,47,74,39,71,35,76,11],
  [28,74,37,65,27,70,7],
  [62,118,117,60,93,53,107,106,59,120,261,67,46,81,34,72,19],
  [54,116,115,312,57,91,90,49,101,100,313,66,16,73,314,109,108,55,96,43,68,31,72,22,80,19,67,5,64,26,86,21,69,9,82,46,119,60,93,53,107,41],
  [46,82,81,34,72,22,78,44,68,19,67,39,71,11,76,32,108,55,96,58,111,61,100,49,92,313,91,66,15,69,9],
  [56,107,105,59,121,120,53,93,316,119,263,117,62,109,108,57,91,55,96,49,100,43,68,31,72,30,70,22,80,7,65,38,84,26,64,5],
  [61,111,46,82,81,9,69,15,66,29,108,62,118,192,58,96,34,72,19,67,258,121,314,114,57],
  [311,126,315,124,23,73,317,101,99,49,91,318,119,192,117,62,108,55,96,58,111,43,68,31,72,22,78,47,74,20,67,39,71,11,76,35,121,57,114,60,93,53,107,41,82,81,29,66,15,69,9],
  [201,70,56,107,38,65,7],
  [46,82,81,9,69,21,85,320,101,99,49,92,91,318,126,52,110,29,66,15],
  [107,105,59,121,57,90,53,126,52],
  [306,130,129,48,104,103,319,125,123,54,116,115,23,73,321,119,117,62,109,60,93,322,56,101,165,126,53,106,59,121,57,91,49],
  [263,118,116,62,108,55,98,96,54,124,56,107,105,59,120,58,111,199,53,95,50],
  [324,57,312,121,115,59,105,56,124,54],
  [207,165,250],
  [325,101,99,61,111,326,118,192,58,97,96,55,110,52,92,49,129,220,251,50],
  [120,59,106,105,257,93,53],
  [327,91,90,52,110,109,62,118,55,98,96,328,58,111,61,100,99,266,50,129,49]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof180 : verify db 312 hints180 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply180 (a : ℕ → Bool) (h : Known a db 312) : Known a db 330 :=
  extend proof180 h

def hints198 : List (List ℕ) := [
  [144,106,105,56,124,54,116,115,57,122,53,95,93,60,118,207,100,61,111,58,97,50],
  [330,59,121,120,57,263,118,116,54,124,56,107,53,95,50,98,97,58,111,61,100,207,55],
  [331,101,99,61,111,326,118,220,192,59,106,58,97,53,95,50],
  [329,103,48,131,130,332,91,90,52,110,55,98,96,50,95,53,106,59,120,58,111,61,100,49],
  [263,57,121,59,106,105,56,124,54,115,60,93,53],
  [101,207,165,99,288,55],
  [333,119,117,335,334,266,90,52,110,109,62,103,55,98,50,130,48],
  [143,100,62,108,250,111,61],
  [337,118,266,263,57,122,50,98,97,58,111,61,100,55,110,52,92,49],
  [119,117,143,100,288,62,108,55],
  [338,234,111,250,110,101,52,92,49],
  [336,104,102,48,131,130,339,340,90,52,110,109,62,118,55,288,99,266,98,50],
  [57,121,59,106,105,56,101,99,53,93,60,119,118,326,111,61],
  [56,107,53,93,60,118,62,103,48,131,130,210,111,61,100,49],
  [343,101,99,61,111,49,131,129,48,103,62,118,294,67,264,60,94,50],
  [342,91,90,52,110,109,344,119,117,62,103,60,93,53,107,56,101,49,131,48],
  [337,90,62,109,52],
  [60,94,93,53,107,56,234,111,50,97,58,122,120,57,91,252,110,90,52]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof198 : verify db 330 hints198 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply198 (a : ℕ → Bool) (h : Known a db 330) : Known a db 348 :=
  extend proof198 h

def hints216 : List (List ℕ) := [
  [247,87,323,128,127,341,125,123,54,116,115,345,104,102,48,130,347,119,118,346],
  [331,330,125,59,121,57,116,54],
  [349,91,90,52,110,210,111,109,62,103,61,100,49,131,48],
  [165,130,100,48,103,62,109,52,90,42,68,31,72,19],
  [32,109,52,92,49,131,48,103,31,72,19],
  [351,350,101,99,352,68,42,91,90,52,109,62,103,49,131,48],
  [349,192,99,61,111,220,59,106,58,97,53,95,50],
  [354,91,90,52,110,252,120,34,81,46,73,16,66,313,99,61,111,58,97,96,55,125,54,115,60,94,50],
  [334,192,101,99,61,111,58,96,49,92,52,110,248,60,93,55,125,54,116,57,121,59,106,53],
  [19,72,355,129,356,91,90,52,109,49,101,313,100,66,61,111,32,68,17,78,44,106,105,56,124,54,115,60,93,53],
  [353,118,357,103,48,131,356,130,91,90,52,110,49,101,210,111,100,61],
  [334,101,99,352,68,42],
  [11,71,39,67,358,119,117,351,359,91,90,52,110,109,62,103,48,131,49,101,266,50,98,55,125,123,56,107,54,115,60,93,53],
  [220,59,105,56,124,54,116,115,60,94,57,122,58,97,50],
  [125,123,56,105,59,121,57,116,54],
  [98,282,97,55,108,32,68,43,73,16,66,28,74,40,67,27,70,19,72,10,79,44,106,105,56,124,54,116,57,122,34,83,9,69,21,85,38,65,8],
  [115,114,57,121,59,105,56,124,54],
  [109,108,55,98,52,92,50,129,49]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof216 : verify db 348 hints216 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply216 (a : ℕ → Bool) (h : Known a db 348) : Known a db 366 :=
  extend proof216 h

def hints234 : List (List ℕ) := [
  [60,94,93,365,32,68,42,71,4,64,25,74,37,92,49,131,129,361,111,50,363,103,48],
  [149,121,120,279,107,46,73,38,84,33,70,16,66,28,74,47,79,10],
  [366,119,118,207,55,98,367,56,124,54,116,57,122,279,121,46,73,35,74,47,79,16,66,27,70,10],
  [56,124,54,116,57,122,279,121,59,106,41,67,38,85,35,74,21,69,9,83,34,72,22,78,47,117,61,111,361,130,48,103,19],
  [107,105,59,121,38,84,33,70,10,80,79,44,68,31,72,22],
  [362,364,8,65,368,100,370,369,119,118,61,111,56,124,54,116,297,96,58,122,57],
  [116,115,60,94,57,122,58,97,96,55,110,52,92,50,129,49],
  [60,94,365,93,32,68,42,71,8,65,4,64,25,74,37,92,49,129,220,59,106,50,98,55,110,38,84,26],
  [373,248,114,110,57,122,279,58,97,52,92,49,131,129,50,94,48,103,41,67,19,72,34,83,18,69,9],
  [374,111,61,117,207,165,55,98,96,50,94,304,68,60,114,57,121,43,73,35,74,47,79,16,66,27,70,10],
  [119,118,207,61,111,55,96,58,120,35,74,47,79,78,17,66,27,70,10],
  [376,375,105,59,121,57,114,373,111,61,117,207,165,60,94,55,98,50],
  [371,101,99,377,125,54,116,115,57,122,121,59,106,105,35,74,8,65,38,85,37,92,49,131,48,103,21,69,9,83,82,41,67,34,72,19],
  [98,96,43,73,16,66,29,83,81,27,70,10,79,44,105,41,67,9,69,18,94,50,130,129,49,101,313,103,48],
  [131,129,48,103,62,118,117,60,94,50,97,58,111,61,99,313,66,43,73,16],
  [360,127,378,91,90,52,110,109,32,68,379,55,125,123,54,115,8,65,37,74,35,120,380,49,101,100,56,105,44,78,28,66,17,111,61,119,117,138,60,94,48,130,50,97,43,73,16],
  [334,192,99,58,111,61,117,31,72,22,78,47,74,35,121,57,114,60,94,50,130,48,103,19],
  [144,59,121,57,116,54,124,56,107,53,95,50]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof234 : verify db 366 hints234 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply234 (a : ℕ → Bool) (h : Known a db 366) : Known a db 384 :=
  extend proof234 h

def hints252 : List (List ℕ) := [
  [364,8,65,383,130,129,49,92,48,103,313,66,37,74,35,121,57,116,54,124,317,73,16],
  [55,98,96,382,119,384,99,61,111,58,122,120,59,106,57,116,54,124,291,53,95,50,130,48],
  [42,68,32,108,385,362,125,123,99,54,116,115,57,122,121,291,59,106,53,95,93,60,119,61,111,58,97,50,130,48],
  [119,118,62,108,144,59,120,46,81,34],
  [313,66,16,73,387,266,263,50,98,97,43,68,32,109,108,55,125,123,56,322,93,60,115,54],
  [251,120,94,34,83,18,69,9],
  [45,84,389,50,98,97,55,108,62,117,61,111,58,122,120,35,74,37,65,33,70,7],
  [390,119,118,62,108,61,111,55,98,96,58,120,59,106,53,95,50],
  [386,91,90,49,131,129,48,103,19,72,388,99,391,125,54,115,8,65,37,74,35,120,34,83,9,69,21,85,45,119,61,111,58,97,50,94,18],
  [55,110,108,32,68,43,73,16,66,28,74,37,65,8,115,54,124,56,322,105,93,59,120,58,111,61,117,47,78,22,72,34,83,18,69,9],
  [334,266,263,90,50,98,97,393,125,123,56,107,54,115,60,93,53],
  [106,105,56,124,54,116,53,95,50,98,97,393],
  [395,59,120,58,97,50,94,44,78,22,72,34,83,18,69,9],
  [394,119,61,111,210,110,108,32,68,42,90,396,125,123,56,105,59,120,58,97,54,116,322,95,50],
  [317,124,55,108,62,118,117,54,115,314,122,316,106,60,93,53],
  [381,128,126,11,71,39,67,392,101,100,397,130,129,48,103,19,72,31,68,42,90,313,66,16,73,43,96,398,125,123,56,105,59,121,54,116,115,314,109,322,95,93,60,119,118,61,111,46,81,137,78,44],
  [266,50,98,55,108,62,117,32,68,11,71,42,91,90,49,100,61,111,265,67,390,72,22,78,44,106,105,56,124,54,115,60,93,53],
  [98,97,55,110,108,62,117,52,92,90,49,100,133,61,111,56,105,32,68,44,79,78,17,66,27,70,10]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof252 : verify db 384 hints252 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply252 (a : ℕ → Bool) (h : Known a db 384) : Known a db 402 :=
  extend proof252 h

def hints270 : List (List ℕ) := [
  [304,68,44,79,78,22,72,10,70,27,66,17,111,61,117,62,109,52,90,57,122,34,83,15,69,9],
  [400,126,401,50,94,60,115,114,54,124,56,105,402,100,49,92,313,91,66,57,122,52,109,32,68,44,78,22,72,34,83,15,69,9],
  [58,122,120,35,74,47,79,78,17,66,313,90,57,116,54,124,56,107,53,126,27,70,10],
  [403,119,118,62,108,55,98,96,50,95,94,404,111,61,100,143,126,53,107,56,124,54,116,49,91,57,122,121,35,74,47,78,145,67,22,72,34,83,18,69,9],
  [405,128,401,127,50,266,119,118,143,100,95,62,108,61,111,404,96,55],
  [42,68,39,67,31,72,19],
  [406,101,99,49,92,91,407,71,11,126,376,234,111,52,110,248,60,94,55,98,50],
  [122,120,57,90,37,74,35],
  [98,96,58,111,61,119,60,94,50],
  [407,71,57,121,35,74,40,67,19,72,34,83,11,127,9],
  [410,411,90,37,74,35,121,33,70,0,63,14,112,61,119,117,62,109,60,93,53,126,52],
  [92,91,57,121,37,74,35],
  [399,104,102,48,131,130,408,125,123,54,116,115,8,65,409,413,49,101,100,56,107,38,85,84,412,69,21],
  [32,108,55,98,96,58,113,51,128,304,94,50],
  [415,68,42,71,11,127,51,113,112,61,117,62,108,58,96,55],
  [220,119,118,61,112,58,97,51,128,50,95,53,107,56,101,143,41,81,29,66,16],
  [11,71,42,68,32,108,31,72,19,67,40,74,35,121,57,114,8,65,36,73,417,113,111,61,119,60,93,53,107,56,51,128,234,41,81,29,66,16],
  [418,127,51,113,112,61,119,220,58,97,50,94,35,74,40,67,19,72,34,83,18,69,9]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof270 : verify db 402 hints270 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply270 (a : ℕ → Bool) (h : Known a db 402) : Known a db 420 :=
  extend proof270 h

def hints288 : List (List ℕ) := [
  [416,123,419,410,114,98,96,58,113,111,57,121,51,128,127,50,95,53,107,106,59,234,56],
  [11,71,42,68,31,72,19,67,40,98,141,50,95,94,60,119,61,112,53,107,106,59,51,128,304,143,123,101,56],
  [420,122,120,57,114,35,74,8,65,37,92,421,127,126,51,113,112,61,119,117,47,79,78,10,70,33,84,38,195,234,106,59],
  [51,113,112,61,119,58,96,55,125,45,85,40,74,35,121,57,114,60,93,53,107,41,82,21,69,9],
  [199,61,117,200,78,145,107,105,59,121,57,114,60,93,53],
  [11,71,42,68,32,109,108,31,72,19,67,423,128,52,92,49,101,424,111,58,96,55,123,56,107,105,59,121,57,114,53,95,93,60,118,203,181,78,66,17],
  [425,127,126,51,113,112,61,117,165,101,200,79,78,62,108,58,96,132,94,55,125,123,56,105,137,83,59,121,10,70,33,86,21,69,9],
  [192,119,118,182,67,61,112,51,128,351,71,11],
  [422,130,129,48,104,426,122,120,59,106,57,114,35,74,8,65,38,84,37,92,49,101,36,73,33,70,16,66,427,127,126,51,112,61,117,200,79,10],
  [45,85,21,69,6,65,36,73,16,66,29,83,9,128,52,92,49,101,144,59,121,57,114,60,93,56,107,53],
  [11,71,42,68,415,125,123,32,109,108,429,119,61,112,111,210,101,51,128,52,92,49],
  [430,127,126,51,113,112,61,119,220,117,59,105,58,97,96,50,94,35,74,47,78,40,67,18,69,17,66,9,83,34,72,29,207,101,56,123,22],
  [192,119,61,112,53,93,51,128,304,68,42,71,11],
  [428,103,102,48,131,130,431,122,120,59,106,105,57,114,35,74,8,65,38,84,37,92,49,101,56,123,33,70,432,127,126,51,112,61,117,47,79,10],
  [83,81,41,67,18,69,9],
  [50,95,94,60,115,53,107,106,434,34,72,12,63,2,82,41,67,19,103,48,131,49,101,56,123,415,68,44,78,22],
  [51,113,112,61,119,117,58,97,96,45,85,435,130,129,49,101,48,104,103,62,108,55,125,123,56,107,105,53,95,93,203,78,137,83,21,69,9],
  [119,117,62,103,102,48,131,49,101,144,59,121,45,84,44,79,33,70,10]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof288 : verify db 420 hints288 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply288 (a : ℕ → Bool) (h : Known a db 420) : Known a db 438 :=
  extend proof288 h

def hints306 : List (List ℕ) := [
  [437,61,111,58,97,96,55,123,50,95,53,107,106,56,101,49,131,48,104,103,62,118,59,121,45,84,44,79,33,70,10],
  [436,128,52,110,109,32,68,438,130,129,49,101,48,104,103,62,118,117,61,111,58,96,55,123,56,105,59,121,45,84,44,79,33,70,10],
  [85,84,33,70,21,124,7,103,102,59,105,56,101,49,131,48],
  [11,71,439,122,120,35,74,37,65,6,69,440,45,119,118,61,112,111,51,128,52,110,109,62,103,102,48,131,130,210,101,49],
  [97,96,55,123,56,105,50,94,44,78,17,66,29,83,28,74,40,67,18,69,9],
  [433,91,90,441,127,126,52,110,109,51,113,112,61,117,62,103,102,48,131,130,49,101,32,68,442,58,120,59,105,56,123,55,98,50,94,434,35,74,47,78,29,66,17],
  [58,97,50,95,94,60,114,322,434,56,123,53,106,44,78,34,72,22],
  [210,110,108,32,68,42,91,49,131,48,103,62,118,45,84,444,122,120,59,106,53,93,60,114,409,65,33,70,7],
  [97,96,55,123,56,107,53,95,50],
  [51,113,445,104,48,131,49,92,91,42,68,32,108,446,58,122,120,57,114,35,74,37,65,8],
  [110,108,52,90,42,68,32],
  [57,114,60,118,42,68,32,109,52,92,49,131,48,103,203,79,30,70,10],
  [91,90,52,109,49,131,48,103,62,118,45,84,33,70,32,68,44,79,10],
  [94,93,53,107,56,123,55,98,50],
  [59,121,450,449],
  [11,71,447,128,448,144,451,452,104,48,131,49,92,91,52,109,42,68,32],
  [220,120,118,58,442,97,68,50,94,32,109,52,92,49,131,48,103,203,79,30,70,10],
  [454,59,105,56,123,55,98,96,58,122,57,114,373,118,50,94,434,35,74,47,78,29,66,17]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof306 : verify db 438 hints306 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply306 (a : ℕ → Bool) (h : Known a db 438) : Known a db 456 :=
  extend proof306 h

def hints324 : List (List ℕ) := [
  [455,207,118,220,110,59,105,56,123,373,114,57,122,58,97,96,52,92,50,94,434,49,131,48,103,35,74,40,67,34,72,19],
  [456,90,52,110,109,32,68,442,58,120,59,105,56,123,55,98,50,94,434,43,73,29,66,16],
  [453,127,126,51,113,457,143,118,104,48,131,49,92,91,52,110,109,32,68,442,58,122,57,114,60,94,50,98,55,125,123,56,105,44,79,78,17,66,29,83,10,70,33,86,21,69,9],
  [4,64,24,72,12,63,1],
  [30,70,7,65,413,114,60,118,203,78,37,74,28,66,17],
  [348,77,75,414,87,443,100,99,458,130,129,49,92,91,48,104,103,459,71,42,68,32,109,108,52,128,126,51,113,460,93,53,107,106,59,120,58,96,56,123,55],
  [55,98,383,127,96,51,142,113,105,59,120,58],
  [364,362,60,118,462,108,32,68,42,71,4,64,24,72,22,78,47,74,44,105,56,124,54,116,57,121,35],
  [79,78,10,70,27,66,17,113,51,127,446,43,73,16],
  [213,52,109,32,68,464,44,144,127,105,56,124,123,55,96,54,115,60,118,51,113,58,120,47,74,35],
  [59,120,58,97,50,95,53,107,56,123,44,78,34,72,22],
  [463,90,459,71,39,67,18,69,465,448,128,126,108,51,113,112,32,68,20,77,9,83,466,106,105,56,124,54,116,115,53,95,50,97,58,409,65,8],
  [451,127,55,123,56,105,59,120,58,113,51],
  [467,94,93,50,98,97,468,108,32,68,43,73,13,63,1,71,448,128,126,53,106,59,120,58,113,51],
  [59,120,58,96,55,362,125,91,90,54,115,60,119,49,100,61,112,51,128,52,109,32,68,44,79,78,17,66,27,70,10],
  [470,105,56,124,123,55,96,58,122,120,54,116,115,60,119,118,57,91,49,100,61,112,51,128,35,74,47,79,78,17,66,27,70,10],
  [44,79,43,73,16,66,27,70,10],
  [32,109,52,90,362,304,100,365,95,57,116,54,124,56,107,53]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof324 : verify db 456 hints324 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply324 (a : ℕ → Bool) (h : Known a db 456) : Known a db 474 :=
  extend proof324 h

def hints342 : List (List ℕ) := [
  [362,125,91,54,115,60,119,61,100,49],
  [472,68,473,121,59],
  [471,113,111,51,128,127,474,55,96,475,106,105,56,124,54,115,60,119,61,100,53,95,365,49,92,459,91,71,42,68,32],
  [472,68,58,113,51,127,53,107,56,124,54,116,57,90,52,109,32],
  [477,96,55,362,125,123,91,90,459,71,56,107,54,116,322,109,53,127,51,112,49,100,61,119,45,84,33,70,32,68,44,79,10],
  [59,121,120,478,128,126,53,107,56,123,55,96,58,113,51],
  [476,93,479,106,105,56,124,123,55,96,54,116,53,127,126,51,113,112,58,122,120,57,91,90,459,71,49,100,61,119,117,45,84,35,74,47,79,33,70,10],
  [448,71,459,92,90,49,100,10,70,27,66,17,113,111,61,119,334,127,51],
  [59,120,44,79,78,481,128,126,51,154,113,112,77,58,96,17,66,28,74,40,67,11,71,42,91,90,49,100,61,119,263,37,65,8,115,54,125,124,56,322,93,22,72,34,83,18,69,9],
  [459,92,90,57,121,49,100,35,74,4,64,24,72,22,78,47,118,334,127,117,61,112,51],
  [469,129,480,110,108,32,68,482,106,105,56,124,123,54,116,115,483,71,448,128,126,53,93,60,119,51,112,61,100,49,91,42],
  [362,57,116,55,110,54,124,56,107,53,95,93,52,92,50,129,49,100,304,68,42],
  [59,121,120,58,97,96,485,90,52,110,55,125,123,56,107,54,115,53,93,60,119,23,73,46,81,29,66,17,80,78,44,68,30,70,10],
  [11,71,39,67,20,112,111,51,128,486,106,105,56,124,123,54,116,115,53,95,93,8,65,36,73,16,66,28,74,37,92,90,57,122,58,97,50,129,49,100,304,68,42],
  [484,76,75,487,127,126,51,112,20,67,39,71,459,90,364,362,8,65,36,73,23,124,54,116,57,122,279,121,59,105,41],
  [116,57,122,58,96,55,108,62,118,372,117,100,61],
  [119,118,62,365,100,61],
  [76,75,20,67,39,71,11]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof342 : verify db 474 hints342 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply342 (a : ℕ → Bool) (h : Known a db 474) : Known a db 492 :=
  extend proof342 h

def hints360 : List (List ℕ) := [
  [44,78,145,67,42,71,20,77,11],
  [491,35,74,492,68,32,365,266,118,94,47,79,30,70,10],
  [56,124,54,116,57,122,121,493,111,372,118,62,108,58,96,55],
  [44,78,42,71,22,72,34,81,46,73,23,77,11],
  [494,107,53,95,365,93,62,118,263,117,60,115,57,122,54,124,495,68,32,491,111,248,110,58,97,52,92,50,129,49],
  [492,68,61,117,254,78,31,72,22],
  [56,124,54,116,115,57,121,497,111,58,96,55,108,62,118,117,60,93,32,68,44,78,22,72,34,81,46,73,13],
  [95,93,304,68,44,79,78,10,70,27,66,17,111,490,61,117,62,108,60,115,55,96,54,124,43,73,23],
  [496,100,407,71,11,77,76,1,63,499,53,107,498,122,57,263,119,118,62,108,61,111,404,96,55],
  [500,106,105,56,124,54,116,115,57,122,53,95,93,60,490,118,111,62,108,58,96,55],
  [491,61,100,49,129,50,98,258,67,35,74,47,79,20,77,11,71,42,68,30,70,10],
  [501,125,123,56,107,54,116,115,57,122,121,53,95,93,60,119,118,62,109,108,52,92,502,111,58,446,129,96,258,67,49,100,19,72,34,81,46,73,23,77,75,411,69,18],
  [106,105,56,124,54,115,60,93,53],
  [61,111,17,78,44,68,32,76,31,72,19,67,39,71,11],
  [503,91,90,313,66,52,110,109,62,118,266,117,504,505,100,49,129,451,60,115,54,125,55,98,50],
  [263,57,122,58,96,55,108,62,117,32,68,495,492,124,107,54,115,60,93,53],
  [507,119,118,62,108,61,100,55,98,96,404,95,58,120,50,129,49,92,313,66,35,74,47,78,17],
  [508,125,123,56,107,54,116,115,57,122,121,58,53,93,60,119,118,62,108,446,129,61,100,49,92,313,66,35,74,47,78,17]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof360 : verify db 492 hints360 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply360 (a : ℕ → Bool) (h : Known a db 492) : Known a db 510 :=
  extend proof360 h

def hints378 : List (List ℕ) := [
  [98,96,58,120,35,74,47,118,266,117,61,100,50,129,49],
  [509,91,90,313,66,17,78,44,68,32,108,510,55,125,123,56,107,54,115,53,93,60,119,118,61,100,49,129,446,58,120,47,74,35],
  [506,128,51,113,112,491,511,504,119,118,105,62,108,144,129,61,100,56,123,55,96,404,93,142,91,49],
  [365,108,248,94,60],
  [17,78,44,68,32,75,23,73,46,82,15,69,9],
  [61,100,513,514,66,313,92,49,129,27,70,10,80,79,44,68,32,75,154,135,122,98,57,114,60,94,50],
  [515,117,62,108,248,60,93,55,96,404,76,75,23,73,36,65,8],
  [489,54,124,516,490,119,118,95,94,62,108,55,96,404,75,23,73,46,81,43,68,30,70,29,66,17,80,10],
  [61,100,49,92,313,66,514,109,52],
  [94,93,50,129,518,117,62,109,52,92,49,100,407,71,1,63,13,73,36,65,8,77,154,78,76,47,74,35],
  [517,125,123,54,116,115,57,122,121,58,97,519,60,119,518,129,118,62,108,442,68,30,70,10,80,154,79,75,47,74,35],
  [520,91,90,313,66,52,110,109,62,117,61,100,49,129,17,80,78,44,68,32,75,10,70,30,94,50,98,97,58,122,55,125,123,33,86,23,73,46,82,21,69,9],
  [488,102,512,127,126,51,113,112,521,105,56,124,123,54,489,115,91,90,52,110,109,62,118,117,61,100,60,94,55,98,50,129,49],
  [62,102,59,220,129,121,120,58,96,57,116,114,60,93,54,125,55,110,49,92,52,126,491,53,107,261,67,32,68,42,71,20,77,11],
  [513,126,55,96,58,192,122,120,102,407,254,78,71,57,116,54,124,22,72,31,68,43,73,23,77,11],
  [61,119,117,523,109,108,248,60,94,524,125,54,116,57,122,121,59,102,407,71,58,97,96,50,129,49,92,52,126,258,67,20,77,11],
  [407,71,62,118,372,117,54,124,11,77,76,32,68,495,122,57,114,60,94,23,73,43,97,96,55,110,52,92,50,129,49],
  [526,102,59,121,120,58,97,96,57,116,55,110,54,124,52,92,49,129,220,119,495,68,304,94,50]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof378 : verify db 510 hints378 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply378 (a : ℕ → Bool) (h : Known a db 510) : Known a db 528 :=
  extend proof378 h

def hints396 : List (List ℕ) := [
  [527,125,123,54,116,115,57,122,121,59,102,407,71,62,118,117,505,66,60,94,58,97,50,129,49,92,52,110,29,81,46,73,23,77,11],
  [525,112,51,128,127,528,109,108,248,52,92,49,129,250,77,11,71,407,102,59,121,120,410,57,116,55,125,54],
  [62,102,59,121,57,116,114,60,94,54,125,32,68,472,97,96,55,110,52,92,50,129,49],
  [365,94,60,114,57,122,121,59,102,416,77,288,55],
  [529,113,111,61,119,117,51,128,127,491,530,109,108,52,92,49,129,531,125,54,116,115,60,93,134,102,407,71,57,122,410,121,258,67,20,77,11],
  [118,117,61,112,111,51,128,127,53,95,93,60,248,114,110,57,122,58,97,52,92,50,129,49],
  [373,77,32,68,43,73,23],
  [192,127,51,112,534,75,20,67,41,82,81,29,66,15,69,9],
  [55,96,58,122,57,116,54,124,535,119,61,112,51,127,432,77,53,93,304,68,43,73,23],
  [79,78,17,66,27,70,10],
  [248,536,125,123,54,116,57,121,35,76,75,23,73,36,65,8],
  [372,220,54,124,35,76,75,23,73,36,65,8,114,57,122,58,97,50,95,53,127,279,51,112,41,67,20],
  [539,119,61,112,51,127,53,95,50,97,58,432,120,76,35],
  [537,47,74,538,110,52,92,49,129,540,134,125,95,54,116,57,122,58,97,50],
  [62,102,541,113,111,61,119,51,127,491,192,53,93,60,115,114,57,121,54,125,304,68,42,71,35,74,47,78,22,72,34,81,41,67,20,77,11],
  [539,365,119,95,61,112,53,127,51],
  [537,248,47,74,543,125,54,116,57,122,58,97,50,95,94,60,119,61,112,53,127,51],
  [542,109,108,52,92,49,129,544,113,111,61,119,51,127,53,95,365,125,93,60,115,54]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof396 : verify db 528 hints396 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply396 (a : ℕ → Bool) (h : Known a db 528) : Known a db 546 :=
  extend proof396 h

def hints414 : List (List ℕ) := [
  [532,106,105,533,545,128,126,53,93,434,51,113,112,491,61,119,60,248,115,114,108,62,102,192,57,121,54,125,35,74,47,78,34,72,22],
  [55,98,96,58,120,50,95,94,304,68,44,106,53,127,51,112,61,119,288,117,75,47,74,35],
  [53,106,59,102,254,117,505,66,44,68,32,75,29,81,46,73,23],
  [94,93,50,97,58,120,548,127,51,112,61,117,62,102,59,47,74,35,75,20,67,226,175,80,70,10],
  [44,68,32,75,228,70,23,73,46,81,29,66,17,80,10],
  [537,547,125,123,54,115,549,60,119,118,62,102,61,112,51,127,47,74,550,106,105,53,95,50,97,58,120,35,75,222,80,23,73,46,81,29,66,17],
  [98,96,472,106,53,95,50],
  [52,110,109,551,113,111,61,119,117,62,102,51,127,491,32,68,552,55,125,54,115,60,94,93,53,106,472,97,50],
  [98,96,58,120,59,106,53,95,50],
  [94,93,53,106,59,120,58,97,50],
  [322,434,53,106,59,120,44,78,34,72,22],
  [62,102,32,68,554,555,60,115,114,54,125,55,110,556,95,50,264,97,67,58,409,65,18,69,6],
  [555,554,60,115,55,125,54],
  [98,96,58,120,254,78,50,94,434,29,66,17],
  [107,106,559,55,125,54,115,60,94,50,264,97,67,58,120,254,78,20,77,17,66,29,83,11,71,45,85,21,69,9],
  [461,89,88,522,101,99,546,91,90,49,129,553,128,126,51,113,112,491,61,119,117,557,108,558,102,560,53,95,93,60,115,54,125,55,98,50]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof414 : verify db 546 hints414 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply414 (a : ℕ → Bool) (h : Known a db 546) : Known a db 562 :=
  extend proof414 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p132 : Known a db 132 := by
    rw [← size]
    exact start derived sat
  have p150 := apply0 a p132
  have p168 := apply18 a p150
  have p186 := apply36 a p168
  have p204 := apply54 a p186
  have p222 := apply72 a p204
  have p240 := apply90 a p222
  have p258 := apply108 a p240
  have p276 := apply126 a p258
  have p294 := apply144 a p276
  have p312 := apply162 a p294
  have p330 := apply180 a p312
  have p348 := apply198 a p330
  have p366 := apply216 a p348
  have p384 := apply234 a p366
  have p402 := apply252 a p384
  have p420 := apply270 a p402
  have p438 := apply288 a p420
  have p456 := apply306 a p438
  have p474 := apply324 a p456
  have p492 := apply342 a p474
  have p510 := apply360 a p492
  have p528 := apply378 a p510
  have p546 := apply396 a p528
  have p562 := apply414 a p546
  exact finish ends p562

end Case0

namespace Case1
open Rup19 Label19 Finset SimpleGraph

def labels : Fin 19 → Finset (Fin 7) := ![{0,2},{0,3},{0,4},{0,5},{0,6},{1,2},{1,3},{1,4},{1,5},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}]
def edges : Array (Fin 19 × Fin 19) := #[(0,6),(0,7),(0,8),(0,9),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,5),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,16),(1,17),(1,18),(2,5),(2,6),(2,8),(2,9),(2,11),(2,12),(2,14),(2,15),(2,18),(3,5),(3,6),(3,7),(3,9),(3,10),(3,12),(3,13),(3,15),(3,17),(4,5),(4,6),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(4,16),(5,13),(5,14),(5,15),(5,16),(5,17),(5,18),(6,10),(6,11),(6,12),(6,16),(6,17),(6,18),(7,11),(7,12),(7,14),(7,15),(7,18),(8,10),(8,12),(8,13),(8,15),(8,17),(9,10),(9,11),(9,13),(9,14),(9,16),(10,14),(10,15),(10,18),(11,13),(11,15),(11,17),(12,13),(12,14),(12,16),(13,18),(14,17),(15,16)]
def neg : List (Fin 19 × Fin 19 × Fin 19 × ℕ × ℕ × ℕ) :=
  [(0,7,14,1,5,61),(0,7,15,1,6,62),(0,7,18,1,9,63),(0,8,13,2,4,66),(0,8,15,2,6,67),(0,8,17,2,8,68),(0,9,13,3,4,71),(0,9,14,3,5,72),(0,9,16,3,7,73),(0,13,18,4,9,83),(0,14,17,5,8,84),(0,15,16,6,7,85),(1,7,11,11,15,59),(1,7,12,11,16,60),(1,7,18,11,19,63),(1,8,10,12,14,64),(1,8,12,12,16,65),(1,8,17,12,18,68),(1,9,10,13,14,69),(1,9,11,13,15,70),(1,9,16,13,17,73),(1,10,18,14,19,76),(1,11,17,15,18,79),(1,12,16,16,17,82),(2,5,14,20,26,48),(2,5,15,20,27,49),(2,5,18,20,28,52),(2,6,11,21,24,54),(2,6,12,21,25,55),(2,6,18,21,28,58),(2,8,12,22,25,65),(2,8,15,22,27,67),(2,9,11,23,24,70),(2,9,14,23,26,72),(2,11,15,24,27,78),(2,12,14,25,26,81),(3,5,13,29,35,47),(3,5,15,29,36,49),(3,5,17,29,37,51),(3,6,10,30,33,53),(3,6,12,30,34,55),(3,6,17,30,37,57),(3,7,12,31,34,60),(3,7,15,31,36,62),(3,9,10,32,33,69),(3,9,13,32,35,71),(3,10,15,33,36,75),(3,12,13,34,35,80),(4,5,13,38,44,47),(4,5,14,38,45,48),(4,5,16,38,46,50),(4,6,10,39,42,53),(4,6,11,39,43,54),(4,6,16,39,46,56),(4,7,11,40,43,59),(4,7,14,40,45,61),(4,8,10,41,42,64),(4,8,13,41,44,66),(4,10,14,42,45,74),(4,11,13,43,44,77),(5,13,18,47,52,83),(5,14,17,48,51,84),(5,15,16,49,50,85),(6,10,18,53,58,76),(6,11,17,54,57,79),(6,12,16,55,56,82),(7,11,15,59,62,78),(7,12,14,60,61,81),(8,10,15,64,67,75),(8,12,13,65,66,80),(9,10,14,69,72,74),(9,11,13,70,71,77)]
def pos : List (Finset (Fin 19) × ℕ × ℕ) :=
  [({0,2,5,7,10},1,20),({0,3,5,8,11},2,29),({0,4,5,9,12},3,38),({1,2,6,7,13},11,21),({1,3,6,8,14},12,30),({1,4,6,9,15},13,39),({2,3,7,8,16},22,31),({2,4,7,9,17},23,40),({3,4,8,9,18},32,41),({0,1,2,10,13},4,14),({0,1,3,11,14},5,15),({0,1,4,12,15},6,16),({2,3,10,11,16},24,33),({0,3,10,11,16},7,33),({0,2,10,11,16},7,24),({2,4,10,12,17},25,42),({0,4,10,12,17},8,42),({0,2,10,12,17},8,25),({3,4,11,12,18},34,43),({0,4,11,12,18},9,43),({0,3,11,12,18},9,34),({2,3,13,14,16},26,35),({1,3,13,14,16},17,35),({1,2,13,14,16},17,26),({2,4,13,15,17},27,44),({1,4,13,15,17},18,44),({1,2,13,15,17},18,27),({3,4,14,15,18},36,45),({1,4,14,15,18},19,45),({1,3,14,15,18},19,36),({3,4,16,17,18},37,46),({2,4,16,17,18},28,46),({2,3,16,17,18},28,37),({5,6,7,10,13},47,53),({5,6,8,11,14},48,54),({5,6,9,12,15},49,55),({7,8,10,11,16},59,64),({5,8,10,11,16},50,64),({5,7,10,11,16},50,59),({7,9,10,12,17},60,69),({5,9,10,12,17},51,69),({5,7,10,12,17},51,60),({8,9,11,12,18},65,70),({5,9,11,12,18},52,70),({5,8,11,12,18},52,65),({7,8,13,14,16},61,66),({6,8,13,14,16},56,66),({6,7,13,14,16},56,61),({7,9,13,15,17},62,71),({6,9,13,15,17},57,71),({6,7,13,15,17},57,62),({8,9,14,15,18},67,72),({6,9,14,15,18},58,72),({6,8,14,15,18},58,67),({8,9,16,17,18},68,73),({7,9,16,17,18},63,73),({7,8,16,17,18},63,68),({10,11,13,14,16},74,77),({10,12,13,15,17},75,80),({11,12,14,15,18},78,81),({11,12,16,17,18},79,82),({10,12,16,17,18},76,82),({10,11,16,17,18},76,79),({14,15,16,17,18},84,85),({13,15,16,17,18},83,85),({13,14,16,17,18},83,84)]


set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem inputs : inputOK labels edges neg pos = true := by decide +kernel

def derived : List (List ℕ) := [
  [101,105,113,117,168],
  [101,103,105,113,115,117],
  [15,51,101,121,171],
  [37,91,103,105,117,141,170],
  [15,69,101,131,171],
  [15,35,37,89,91,103,105,117,125,135,171],
  [15,35,37,45,89,91,103,105,117,125,135],
  [15,35,37,89,91,105,117,121,125,135,171],
  [15,35,37,73,89,91,105,117,125,135],
  [15,35,37,89,91,105,115,117,135,171],
  [15,35,37,73,89,91,105,117,135],
  [15,35,37,39,89,105,117,171],
  [15,35,37,73,89,105,117,135],
  [15,35,37,55,105,115,117,171],
  [15,35,37,73,105,117,135],
  [15,35,37,73,105,117,145,171],
  [37,49,51,73,103,105,117,127,159,169,170],
  [15,35,37,73,105,117],
  [35,37,67,107,117,169],
  [35,37,49,51,73,85,109,159,161,171],
  [49,51,119,121,161,163],
  [35,37,49,67,73,95,159,161,169,171],
  [31,37,49,51,67,85,111,161,165,169],
  [31,37,49,51,67,85,161,165,169,171],
  [23,35,37,49,109,111,161,165],
  [49,51,67,85,95,100,153,161],
  [35,37,49,51,67,111,161,165,169],
  [35,37,49,51,67,95,117,153,161,165,169,171],
  [31,35,37,49,109,161,165,171],
  [35,37,49,67,73,117,161,169,171],
  [35,37,49,51,79,109,159,161,165,171],
  [49,51,101,105,117,127,161,168,171],
  [35,37,49,67,73,105,117,161,171],
  [35,37,73,105,117],
  [23,35,37,49,51,73,109,111,161,169,171],
  [35,37,49,51,73,101,161,169,171],
  [35,37,49,51,73,100,109,119,161,169,171],
  [35,37,49,51,73,145,161,169,171],
  [35,37,49,51,73,135,145,169,171],
  [35,37,49,73,135,145,169,171],
  [23,35,37,49,51,73,101,107,109,145,161,167,171],
  [25,35,37,109,129,167],
  [35,37,49,51,73,107,109,135,145,161,167,171],
  [23,37,49,51,73,101,107,111,112,135,145,161,171],
  [37,49,51,73,97,101,107,135,145,161,171],
  [18,119,145,161],
  [35,37,49,51,73,107,135,145,161,167,171],
  [35,37,49,51,73,105,107,135,145,167,171],
  [35,37,49,73,105,135,145,171],
  [15,51,73,114,135,145,171],
  [37,39,51,77,101,115,171],
  [11,15,37,51,67,73,77,135,145,153,159,161,171],
  [35,37,73,105,135,145,171],
  [11,35,37,49,51,73,101,107,145,169],
  [35,37,49,51,73,135,145,161,165,169],
  [35,37,49,51,73,107,135,145,161,167,169],
  [35,37,51,73,107,135,145,161,167,169],
  [35,37,51,73,107,135,145,167,169],
  [35,37,73,105],
  [35,37,39,49,91,145,159,161,169],
  [9,35,37,39,49,51,91,109,145,161,165],
  [13,35,37,39,49,51,91,145,161,165,169],
  [35,37,49,51,79,105,109,159,161,165,169],
  [35,37,39,49,51,105,109,117,161,165,169],
  [13,35,37,49,51,85,139,161,165,169,171],
  [13,35,37,39,49,51,85,91,105,117,121,139,161,165,169],
  [35,37,39,49,51,91,105,161,165,169],
  [35,39,49,51,85,109,155,159,161,171],
  [49,51,119,121,125,161],
  [35,37,39,49,51,91,105,161,169],
  [25,35,37,39,49,51,161,167,171],
  [35,37,39,49,51,91,105,161],
  [35,37,39,49,51,67,111,165,169],
  [35,37,39,49,51,67,91,109,119,129,169],
  [35,37,39,49,51,91,151,165,169,171],
  [35,37,39,49,51,85,109,159,171],
  [35,37,39,49,51,91,151,169,171],
  [35,37,39,49,107,109,151,171],
  [7,37,107,134],
  [35,37,39,49,51,91,105,151,171],
  [23,35,37,39,107,151,169],
  [39,107,121,135,139,153,167],
  [35,37,39,49,51,91,105],
  [15,63,67,69,85,131,171],
  [15,35,37,39,51,67,91,109,169,171],
  [15,35,37,39,51,67,91,105,109,169],
  [15,35,37,39,51,67,91,105,169],
  [35,37,39,51,91,105],
  [31,35,37,39,49,109,171],
  [17,35,37,39,85,169,171],
  [17,35,37,39,85,91,105,171],
  [35,37,105],
  [11,35,37,39,49,69,109,129,131,141,169,171],
  [35,37,39,49,109,131,141,171],
  [11,15,35,37,39,55,67,109,125,131,149,169,171],
  [35,37,39,109,131,141,171],
  [35,37,39,49,51,87,121,139,141,169,171],
  [35,37,39,51,121,131,139,141,169,171],
  [35,37,39,97,131,141,169,171],
  [67,81,112,131],
  [63,85,114,141],
  [35,37,113,115,126],
  [15,35,39,81,131,167,171],
  [37,39,51,111,113,167],
  [35,37,39,51,63,81,131,141,167,171],
  [7,11,15,39,51,61,69,119,129],
  [35,37,39,51,97,131,141,167,171],
  [35,37,39,67,69,85,101,131,141,167,171],
  [18,43,61,119,121,131,161],
  [33,35,39,67,85,119,121,129,131,141,167],
  [11,35,37,39,49,61,95,113,119,157],
  [35,37,39,67,85,100,131,141,167,171],
  [35,37,39,67,85,131,141,167,171],
  [35,37,39,131,141,171],
  [29,39,67,85,93,115,119,131,141,169],
  [35,39,61,63,67,85,119,131,141,167,169],
  [35,37,39,61,67,85,119,131,141,167,169],
  [18,109,121,131,141,169],
  [37,39,85,131,138,141,167,169],
  [67,79,83,116,119,121,131,139,141,147],
  [43,67,79,83,85,119,121,131,139,141,147],
  [35,37,39,67,85,131,141,167,169],
  [37,39,84,131,141,167,169],
  [37,39,86,121,131,167,169],
  [29,37,39,81,85,129,131,139,141,169],
  [35,37,39,49,79,87,115,121,132,139],
  [35,37,39,49,79,87,115,121,129,131,139],
  [15,35,37,39,49,81,85,121,131,139,141,167,169],
  [35,37,39,131,141],
  [35,37,45,73,79,87,91,121,125,131,155],
  [67,73,85,121,125,131,139],
  [29,79,100,115,121,125],
  [14,73,91,131,141],
  [15,35,37,67,73,75,79,85,91,121,131,141,157],
  [15,35,37,67,73,79,91,121,131,141],
  [15,35,37,57,73,75,79,85,91,121,131,141],
  [15,35,37,73,79,91,121,131,141],
  [11,15,61,73,121,131,141,155],
  [15,35,37,73,91,121,131,141],
  [43,69,73,79,91,109,131],
  [15,17,35,37,73,79,85,91,103,115,131,139,141,169],
  [73,91,112,131,141],
  [15,35,37,73,75,79,85,91,103,131,139,141],
  [15,35,37,73,79,91,103,113,131,139,141],
  [9,11,15,73,85,91,131,139,141],
  [35,37],
  [15,55,57,73,75,89,131,141,155],
  [25,31,57,68,79,149,167,169],
  [15,55,73,79,89,91,113,131,141],
  [16,73,91,131,141],
  [35,55,73,89,91,131,141],
  [7,35,39,55,63,73,85,131,141,169],
  [19,35,39,73,115,125,131,138,169],
  [55,73,79,85,89,121,125,131,139,141,155],
  [35,39,55,73,79,85,89,131,141,155,169],
  [55,73,112,121,131],
  [35,39,55,73,79,85,89,131,141,169],
  [35,39,55,73,85,89,131,141,169],
  [31,51,55,63,73,79,115,121,131,149,169],
  [35,39,55,73,89,131,141,169],
  [14,55,73,121,131],
  [35,39,55,73,121,131,141,167,171],
  [15,35,39,73,89,131,139,141,167,171],
  [39,81,113,128,167,171],
  [35,55,73,89,131,141],
  [15,39,84,89,91,113,121,131,141,169],
  [15,39,55,89,91,113,121,131,141,169],
  [15,35,39,121,131,141,168],
  [15,19,39,89,109,131,141,155,157],
  [15,35,39,55,89,91,121,131,141],
  [35,39,49,91,103,113,121,131,141,169],
  [35,39,89,113,117,121,129,141,155,167,171],
  [35,39,55,89,91,121,131,141],
  [15,19,35,39,91,103,131,139,141,171],
  [15,19,35,39,89,91,103,131,139,141],
  [15,35,39,51,69,91,131,135,141,171],
  [15,35,39,89,91,103,131,139,141],
  [35,55,89,131,141],
  [7,9,15,39,51,63,89,131,159,169,171],
  [15,49,51,121,135,163,171],
  [9,15,39,51,55,61,89,131,153,159,169,171],
  [9,43,61,89,117,153],
  [9,33,55,61,85,89,121,153,159,169],
  [9,15,33,39,55,61,89,131,153,159,169,171],
  [15,35,39,55,89,105,131,171],
  [9,18,35,39,45,55,87,107,131,149,169],
  [9,35,39,55,89,107,131,167,169],
  [13,29,51,55,89,105,120,159,169],
  [55,89,112,121,139],
  [29,51,55,68,89,107,121,139,149,167,169],
  [13,29,35,39,51,55,89,105,107,131,159,167,169],
  [35,39,55,89,105,131,170],
  [35,39,49,55,67,89,105,121,131,163,169,171],
  [35,39,49,55,67,89,105,131,163,169,171],
  [25,29,39,113,171],
  [14,25,39,55,89,121,131,163,167,171],
  [35,39,55,89,105,131],
  [15,51,55,73,89,91,121,131,139,169],
  [15,31,35,69,89,113,117,131,139,171],
  [15,35,55,73,89,91,105,113,121,131,139,169],
  [15,35,73,89,91,109,121,131,171],
  [35,45,55,73,107,113,131],
  [15,35,55,73,89,91,105,109,113,121,131],
  [15,35,55,73,89,91,97,105,113,121,131,169],
  [35,55,73,89,91,105,121,131],
  [15,51,55,63,69,85,131,143,171],
  [51,55,69,73,85,131,171],
  [15,17,35,55,69,73,85,89,91,103,105,131,139,171],
  [35,55,69,73,85,89,91,103,105,131,139,171],
  [15,35,69,91,103,105,115,131,171],
  [35,55,69,73,89,91,103,105,131,139,171],
  [103,105,115,117,164],
  [35,55,73,89,91,103,105,131,139,171],
  [85,89,91,107,139,167],
  [35,55,89,131],
  [33,55,89,93,97,111,139,141,169],
  [33,55,85,89,91,93,97,105,111,139,141],
  [15,33,55,69,85,89,91,105,141,159,164],
  [33,55,69,89,121,139,141,153],
  [63,73,85,103,105,139,141,164],
  [33,55,69,73,85,89,105,139,141,153,164],
  [15,35,55,69,85,89,105,141,171],
  [55,67,81,85,89,105,139,141,163,171],
  [35,55,81,85,89,103,105,113,115,117,145],
  [35,39,113,117,136],
  [35,55,69,85,89,105,141,171],
  [35,63,73,85,89,103,105,115,117,139,141,171],
  [85,87,100,139,141],
  [35,39,55,73,85,87,89,105,139,141,149,171],
  [35,55,87,103,105,115,117,121,141,171],
  [87,89,119,121,125,143,145],
  [35,39,87,103,111,141,169],
  [35,39,55,85,87,89,103,105,117,121,141,171],
  [85,87,100,143,145],
  [35,55,85,89,105,141,171],
  [11,51,55,85,107,109,117,127,141],
  [11,35,51,55,85,103,107,127,141,167,169],
  [35,55,85,89,105,141],
  [35,55,87,103,105,115,117,121,141],
  [35,39,51,55,87,101,103,105,117,121,141,171],
  [17,35,51,55,63,87,89,103,105,117,141,145],
  [17,35,51,55,63,89,103,105,117,141,145],
  [51,89,121,143,163],
  [17,87,103,141,169],
  [17,35,55,87,89,103,105,117,141],
  [31,51,55,63,69,89,101,103,105,117,135,139,171],
  [31,51,55,69,79,89,100,117,135,139],
  [17,19,35,51,55,63,69,89,103,105,117,120,135,139,141,169],
  [17,35,51,55,63,89,103,105,117,141],
  [89,91,112,139,141],
  [19,39,69,101,103,113,115,171],
  [19,39,103,115,170],
  [51,63,89,103,135,139,141,145],
  [14,29,51,55,63,89,107,121,171],
  [17,35,51,55,63,89,103,105,141],
  [35,89,101,103,105,117,139,141,145,171],
  [35,51,55,89,101,103,105,117,141,145,171],
  [35,51,69,89,103,105,117,119,139,141,145,171],
  [17,35,39,103,113,117],
  [14,51,55,73,119,121],
  [51,89,114,119,121],
  [17,35,51,55,69,89,103,105,117,141,145,171],
  [17,35,51,55,89,103,105,141],
  [35,51,55,89,121,139,141,163,171],
  [17,35,51,55,89,105,113,121,139,141,171],
  [31,55,57,75,79,121,124,139,141,167,169],
  [35],
  [51,53,55,71,113,121,139,141,171],
  [17,19,27,139,141],
  [17,53,71,89,113,117,121,139,141,145,171],
  [17,53,55,71,85,89,113,117,121,139,141,171],
  [55,89,116,121,139],
  [53,55,71,89,113,117,121,139,141,145,171],
  [53,55,71,89,113,117,121,139,141,145],
  [53,55,71,89,113,117,121,139,141,171],
  [53,55,71,89,121,139,141],
  [19,69,101,103,113,115,117,141,171],
  [53,89,103,113,117,139,141,155,171],
  [53,63,69,71,103,113,117,135,141,171],
  [19,87,100,103,113,115,139,141],
  [19,33,87,103,113,115,117,139,141,149,171],
  [19,55,63,87,103,113,117,139,141,149,157,171],
  [53,55,71,89,103,113,117,139,141,171],
  [53,55,71,89,103,117,139,141,171],
  [19,55,79,89,103,109,113,115,117,141,167,170],
  [19,53,55,71,89,103,109,113,117,139,141,167,170],
  [18,53,55,71,89,103,141,169],
  [53,55,71,89,103,117,139,141],
  [53,55,71,89,139,141],
  [29,55,101,103,113,115,117,121,149,171],
  [29,55,87,103,113,115,117,121,141,149,171],
  [19,53,55,71,87,89,103,113,115,117,121,141,171],
  [55,71,81,89,119,151,157],
  [19,90,103,113,115,117,121,151,171],
  [29,89,100,115,117,121,125,129,141,145,171],
  [19,53,55,71,89,103,113,115,117,121,141,171],
  [55,71,89,114,121,171],
  [53,55,71,89,103,113,117,121,141,171],
  [19,55,89,103,109,113,115,117,141,167,169,170],
  [53,55,71,89,103,113,117,121,141],
  [15,101,103,117,121,171],
  [53,55,71,89,103,117,121,141],
  [19,55,63,89,101,103,115,121,149,164,171],
  [63,71,81,89,112],
  [19,55,63,71,89,101,103,113,121,149,171],
  [53,55,71,89,141],
  [19,101,103,113,115,117,121,141,171],
  [66,109,121,171],
  [16,53,71,119,129],
  [17,37,71,103,113,115,117,121,141,169,171],
  [19,37,53,71,89,103,113,115,117,121,141,171],
  [19,71,100,103,113,115,135,139,141],
  [19,37,53,71,89,103,113,115,117,141,171],
  [53,87,100,151],
  [37,53,71,89,103,113,115,117,141,171],
  [37,71,81,101,103,113,115,135,145,171],
  [37,53,71,89,103,113,115,141,171],
  [71,89,103,112,115,117,133,141,169,171],
  [71,101,103,112,117,121,123,125,141,167,171],
  [15,37,101,115,126],
  [37,65,71,89,101,103,111,112,115,117,123,125,133,141,171],
  [37,39,87,101,103,115,121,141,145,161,169,171],
  [37,39,71,101,103,115,121,123,125,135,141,145,171],
  [37,53,65,71,89,101,103,112,115,123,125,133,141,171],
  [37,53,71,89,103,115,141,171],
  [37,53,89,101,111,113,115,121,139,171],
  [37,53,71,89,101,115,121,139,171],
  [71,89,116,129,139],
  [17,53,71,89,113,117,119,121,129,139,141,171],
  [37,53,71,89,115,141,171],
  [37,71,83,101,109,111,113,121,123,125,141,171],
  [37,53,71,83,89,101,113,123,125,141,143,149,171],
  [37,53,71,89,141,171],
  [37,87,89,101,113,115,117,141,145,167,169],
  [37,69,71,89,101,113,115,121,129,141,167,169],
  [37,71,89,101,113,115,121,129,141,167,169,170],
  [15,37,72,89,113,117,121,135,141,149,167,169,170],
  [37,53,71,87,89,101,113,115,119,121,141,167,169,170],
  [19,101,103,113,115,117,119,141,151,169,170],
  [19,29,37,53,71,89,101,113,115,117,119,141,151,169,170],
  [19,53,71,81,89,103,115,119,151,169,170],
  [37,53,71,89,101,113,115,121,141,167,169,170],
  [37,53,71,86,121,123,129,153,167,169],
  [37,53,71,89,101,113,121,141,167,169,170],
  [37,39,71,89,101,103,113,115,117,131,141,167,169,170],
  [37,71,89,101,103,113,115,117,139,141,167,169,170],
  [37,53,71,89,101,103,113,115,139,141,167,169,170],
  [53,103,113,117,119,125,139,141,169],
  [37,53,71,89,101,113,141,167,169,170],
  [71,112,117,133,141,153,167],
  [37,65,71,89,101,112,115,117,123,125,133,141,167,169],
  [18,71,89,123,125,135,145],
  [37,53,71,89,101,141,167,169,170],
  [17,71,89,116,129,141,169],
  [53,71,89,141],
  [53,71,89,103,109,117,119,129,169],
  [31,39,51,63,89,101,113,117,131,157,169,171],
  [53,71,89,103,105,113,117,129,131,169],
  [9,89,93,101,119,121,129,131,139],
  [9,43,89,117,119,121,131,139,153,171],
  [9,31,43,71,75,89,117,119,121,131,139,171],
  [53,71,89,113,117,119,121,129,131,139,169],
  [71,89,101,113,114,117,121,129,131,169,171],
  [48,71,89,101,121,129,131,139,171],
  [53,71,89,101,113,117,121,129,131,139,169,171],
  [69,71,89,107,121,129,131,139,157,167,169],
  [29,113,115,129,139],
  [18,71,89,107,121,129,131,139,167,169],
  [53,71,89,105,113,117,129,131,169],
  [15,89,101,117,119,121,131,139,153,171],
  [53,71,89,101,117,119,121,131,139,153,171],
  [53,71,89,101,105,113,117,119,131,139,169,171],
  [31,89,113,117,119,121,139,159,167],
  [89,107,113,117,119,121,131,139,159,167,169],
  [53,71,89,101,105,113,117,119,131,139,169],
  [53,71,89,105,113,117,131,169],
  [53,71,114,119,129],
  [18,53,71,100],
  [53,71,89,105,113,117,131],
  [53,71,89,105,112,115,121,123,125,131,139,151],
  [103,105,115,117,170],
  [53,65,71,89,105,112,115,117,123,125,131,139,151],
  [53,71,89,105,117,131],
  [19,53,69,71,81,89,101,116,131,139,151,171],
  [53,71,81,89,105,116,131,139,145],
  [71,81,86,101,103,115,121,131,135,145,171],
  [71,81,89,101,103,115,121,131,135,145,171],
  [71,81,89,114,121,131],
  [71,81,100,135],
  [53,71,81,89,103,115,119,131,169,170],
  [53,71,89],
  [53,55,69,71,101,115,119,121,129,131,171],
  [53,55,71,101,115,119,121,129,131,171],
  [37,53,55,69,101,111,121,128,131,171],
  [33,115,117,121,131],
  [37,53,55,71,101,115,119,121,131,171],
  [53,55,69,71,115,119,121,129,131],
  [37,53,55,71,115,119,121,131,171],
  [17,69,90,115,117,131,151,171],
  [17,53,69,71,103,115,119,129,131,139,171],
  [53,71,103,115,119,129,131,139,171],
  [37,53,69,71,101,103,111,119,131,171],
  [15,19,37,53,55,63,101,115,117,119,131,139,151,171],
  [17,49,103,119,169],
  [19,47,49,53,55,103,119,139],
  [37,53,55,71,115,119,131,171],
  [71,112,117,141,153,167],
  [53,55,71,101,103,115,117,119,131,151,167,169,170],
  [37,53,55,69,102,117,119,131,151,167,169],
  [37,53,55,69,71,115,117,119,131,151,167,169,170],
  [37,53,55,69,71,115,119,131,167,169,170],
  [29,37,71,102,115,117,131,135,169],
  [37,53,55,71,115,119,131],
  [37,53,101,109,111,115,129,131],
  [37,67,81,97,111,131,145,151],
  [37,53,55,97,101,103,111,115,117,129,131,151,167,171],
  [37,53,55,71,97,101,103,111,115,117,129,131,171],
  [37,53,55,71,101,115,117,129,131,171],
  [19,103,113,115,129,131,141,167,169,170],
  [53,55,71,103,115,117,129,131,167,169,170],
  [37,101,113,115,117,121,129,131,139,167,169],
  [37,53,55,71,101,115,117,129,131],
  [37,53,55,71,115,131],
  [53,55,71,83,103,114,117,121,129,171],
  [53,55,71,83,103,114,117,121,125,169,171],
  [37,53,55,71,83,114,129,131,169,171],
  [37,53,55,71,83,103,114,117,125,131,143,169,171],
  [37,53,55,71,83,114,125,129,131,167,171],
  [37,53,55,71,83,103,114,117,125,131,143,171],
  [37,53,55,71,83,114,125,129,131,171],
  [37,53,55,71,83,114,117,125,131,143,171],
  [37,84,117,125,131,167,169],
  [37,53,55,71,83,114,117,125,131,143],
  [17,39,69,81,101,103,113,119,128,131,171],
  [37,53,55,71,131],
  [5,53,55,71,101,103,105,115,117,129,141,153,169,171],
  [37,53,55,71,103,105,115,117,129,141,169,171],
  [37,53,55,71,111,113,121,139,141,169,171],
  [37,53,55,71,101,121,129,139,141,169,171],
  [37,53,55,71,105,115,117,129,141,169,171],
  [37,53,55,71,105,115,117,129,141,171],
  [37,53,55,71,101,102,129,141,169,171],
  [37,53,55,63,71,81,87,101,115,129,135,141,145,161,169,171],
  [37,53,55,71,105,115,129,141,171],
  [55,71,101,103,111,115,119,121,141,169,171],
  [37,53,55,71,101,111,115,119,121,141,169,171],
  [38,53,71,103,119,123,141,169],
  [37,53,55,71,101,111,115,119,141,169,171],
  [37,53,71,101,103,105,113,115,171],
  [53,55,71,101,103,119,121,123,141,171],
  [37,53,115,123,159],
  [37,53,55,71,101,103,105,107,115,119,141,167,171],
  [53,55,71,101,105,107,113,119,121,139,141,168,171],
  [37,53,55,71,105,115,141,171],
  [63,68,103,115,141,169,170],
  [53,55,71,103,105,115,141,169,170],
  [16,53,55,71,107,139,141,167],
  [37,53,55,71,105,115,141],
  [53,55,71,103,114,125,135,141,169],
  [53,55,71,83,103,114,125,141,149,169,171],
  [53,55,71,83,103,105,114,117,121,125,141,167,168,171],
  [37,53,55,63,107,114,125,141,171],
  [37,53,55,71,83,103,105,114,125,141,149,171],
  [37,53,55,71,83,105,114,125,141,149,171],
  [16,53,83,125],
  []]

def db : DB := (initial neg pos ++ derived).toArray

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem ends : db[603]?.getD [] = [] := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem size : (initial neg pos).length = 138 := by decide +kernel

def hints0 : List (List ℕ) := [
  [137,135,62,107,65,133,63,105,60],
  [138,61,106,64,134,132,65,107,63,105,62,136,60],
  [62,107,28,75,13,83,11],
  [136,135,61,106,60,105,63,134,64,121,71,129,58,88,22,82,10],
  [62,107,40,76,16,83,11],
  [11,83,23,133,132,63,105,60,137,61,106,64,121,22,82,10,89,88,58,129,71,114,59,90,142,110,109,68,130,66,131,47,93,35],
  [143,141,136,135,114,60,105,63,134,30,89,22,82,10],
  [11,83,23,133,132,63,105,60,137,22,82,10,89,140,110,109,88,68,130,66,131,58,129,59,90,47,93,35],
  [43,78,144,113,112,145,136,135,60,105,63,134,22,82,10,88,58,129,59,91,51,77,18,81,9],
  [11,83,23,133,132,64,106,63,105,60,137,61,113,112,13,75,29,104,103,41,76,17,126,20,77,53,119,118,57,80,55,79,44,84,32,114,69,130,68,109,142,140,90,87,59,129,58],
  [146,122,120,147,136,135,60,105,63,134,64,106,61,113,22,82,10,89,88,58,129,71,114,59,90,42,78,30],
  [11,83,23,133,132,63,105,60,137,48,74,22,82,10,89,88,8,127,126,17,76,14,75,29,104,41,122,121,28,107,62,110,109,66,131,56,80,45,93,35],
  [148,100,149,136,135,60,105,63,134,22,82,10,89,88,51,77,20,127,126,17,76,39,84,14,75,29,104,103,41,122,121,43,78,30,114,32,79,27,106,61,112,18,81,9,91,54,110,50,74,6],
  [11,83,23,133,132,64,106,63,105,60,137,61,113,112,22,82,13,75,29,104,103,41,76,17,126,20,77,53,119,67,131,34,84,44,80,10,89,140,109,88,56],
  [150,96,31,78,43,122,151,136,135,60,105,63,134,64,106,61,113,112,42,92,22,82,10,88,51,77,18,81,9],
  [11,83,23,133,132,63,105,60,137,22,82,10,89,88,7,74,48,96,151,122,121,43,78,30,114,71,129,70,111,140,110,109,66,131,56,80,45,93,35],
  [61,106,64,122,43,78,30,114,141,100,27,75,14],
  [152,123,153,136,135,60,105,63,134,22,82,10,89,88,51,77,20,127,126,17,76,39,84,7,74,154,113,112,70,129,18,81,9,92,91,42,78,30,114,71,121,41,102,50,110,54,79,32]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof0 : verify db 138 hints0 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply0 (a : ℕ → Bool) (h : Known a db 138) : Known a db 156 :=
  extend proof0 h

def hints18 : List (List ℕ) := [
  [63,134,39,76,22,82,17,126,20,77,51,88,10],
  [64,122,121,43,78,30,114,71,129,58,100,27,75,14,128,127,20,77,52,90,47,93,35,131,66,110,62,107,40,76,17],
  [67,117,69,114,35,93,47,90,54,79,32],
  [22,82,10,89,88,157,106,61,113,112,44,80,56,109,108,62,107,158,131,66,120,34,96,57,118,65,133,48,74,6,81,21,100,58,129,71,114,59,90,42,78,30],
  [65,119,118,69,114,32,79,55,100,28,75,19,77,14,128,17,76,40,90,54,108,56,80,52,106,61,112,44],
  [160,107,62,110,109,56,80,44,112,61,106,27,75,12],
  [65,119,118,69,114,32,79,55,100,14,128,127,20,77,52,90,40,76,17],
  [110,109,56,80,44,111,158,131,66,120,34,96,48,74,6,81,21,100,58,129,71,114,59,90,42,78,30],
  [65,119,118,28,75,162,106,61,113,112,67,131,44,80,57,96,34],
  [164,107,62,163,110,88,10,82,12,75,29,104,103,27,106,61,113,158,131,112,66,122,44,80,41,76,34,96,57,118,53,77,20,126,17],
  [27,75,162,107,62,110,12],
  [156,105,159,134,132,165,89,87,10,82,166,106,61,113,112,44,80,56,109,62,107,65,119,118,67,131,57,96,34],
  [64,122,52,90,47,93,35,131,66,110,62,107,162,75,28],
  [138,119,118,69,114,62,107,32,79,55,100,28,75,14],
  [167,137,60,105,63,134,133,39,76,17,128,126,20,77,51,87,168,106,169,110,109,15,81,9,92,91,54,79,47,93,35,131,66,120,32,114,69,118,53,103,29,75,14,100,49,74,6],
  [155,86,85,46,130,170,136,135,156,105,60],
  [162,132,157,88,22,82,10],
  [62,107,28,75,172,106,61,113,140,85,164,132,159,105,39,76,22,82,17,126,20,77,51,88,10]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof18 : verify db 156 hints18 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply18 (a : ℕ → Bool) (h : Known a db 156) : Known a db 174 :=
  extend proof18 h

def hints36 : List (List ℕ) := [
  [27,75,12,82,10,88,157,134,132,23,83,11,85,163,105,51,77,39,76,20,126,17],
  [173,110,174,106,61,113,158,131,112,70,129,66,120,71,114,34,96,59,90,42,78,30],
  [175,130,68,109,46,85,140,113,111,70,129,61,106,11,83,23,132,64,122,121,71,114,142,90,59,96,43,78,31],
  [176,89,87,10,82,22,132,23,83,11,85,46,130,166,106,61,113,112,70,129,44,80,56,109,108,62,107,65,119,118,69,114,71,120,67,131,66],
  [62,107,162,132,64,122,121,43,78,30,114,71,129,70,111,140,85,39,76,17,126,20,77,52,91,90,47,93,35,131,66,108,15,81,9],
  [17,126,20,77,52,91,15,81,9],
  [27,75,178,110,109,179,76,39,85,11,83,23,132,64,122,66,131,158,111,70,129,43,78,35,93,47,90,59,96,31],
  [119,118,69,114,32,79,55,100,14,128,17,76,40,90,39,85,140,111,70,129,71,120,59,96,43,78,31],
  [62,107,28,75,181,65,132,22,82,7,74,50,102,49,100,14,128,17,76,41,122,43,78,40,90,39,85,140,111,70,129,59,96,31],
  [92,91,54,79,47,93,33],
  [180,106,182,110,109,183,9,81,15,76,39,85,11,83,23,133,132,22,82,21,100,49,74,7],
  [184,130,68,109,108,62,107,46,85,140,113,111,70,129,28,75,12,82,11,83,23,133,132,7,74,50,103,102,38,73,26,72,0,117,3,81,21,100,49,106,64,122,121,71,114,142,90,59,96,43,78,31],
  [177,137,60,105,185,89,87,51,77,20,126,17,76,39,85,11,83,23,133,132,22,82,7,74,5,73,37,107,40,92,90,9,81,21,100,58,129,59,96,49,106,64,122,43,78,31],
  [122,121,43,78,31,96,30,114,71,129,70,111,140,110,66,131,67,117,57,80,45,93,35],
  [62,107,50,102,41,76,28,75,17,128,14],
  [187,64,106,49,100,21,81,188,110,183,109,9,137,61,112,44,80,56,88,10],
  [186,86,84,46,130,11,83,23,133,132,22,82,7,74,189,89,87,10,137,60,105,51,77,39,76,20,126,17],
  [10,88,51,77,20,127,126,17,76,7,74,50,102,41,122,121,43,78,30,114,71,129,70,112,61,106,58,100,27,75,14]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof36 : verify db 174 hints36 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply36 (a : ℕ → Bool) (h : Known a db 174) : Known a db 192 :=
  extend proof36 h

def hints54 : List (List ℕ) := [
  [23,83,4,73,37,107,65,119,118,69,114,32,79,55,100,28,75,162,106,61,113,112,70,129,67,131,34,96,59,90,40,76,17,128,14],
  [192,132,22,82,191,110,183,10,88,51,77,9,81,18,112,111,158,131,66,122,64,106,61],
  [193,86,84,39,76,17,128,126,20,77,51,88,10,82,22,132,23,83,8,74,4,73,37,107,65,119,118,69,114,28,75,14,100,49,106,179,109,108,50,102,38,113,112,70,129,71,120,67,131,66],
  [194,130,68,109,108,46,84,191,82,22,132,23,83,12,75,28,107,37,73,4],
  [171,125,124,190,136,135,60,105,195,89,87,51,77,20,126,17,76,39,84,10,82,22,132,19,114,5,73,37,107,65,119,118,69,130,68,108,40,90,12,75,27,106,61,113,112,70,129,67,131,59,96,34],
  [22,82,10,88,58,129,7,74,49,106,64,121,71,114,69,117,55,79,33,93,47,90,52,77,27,75,20,127,14],
  [27,75,162,107,14,128,127,20,77,52,91,90,47,93,35,131,33,79,55,119,53,102,17,76,41,122,66,110,62,136,9],
  [197,134,21,81,198,106,61,113,112,70,129,49,74,6,120,1,72,24,93,47,90,59,96,34,131,67,119,65,107,25],
  [168,136,60,105,51,88,22,82,10],
  [27,75,14,127,20,77,52,90,47,93,35,131,34,96,200,134,63,105,60,136,165,85,149],
  [11,85,164,107,62,109,56,80,44],
  [58,129,202,136,60,105,51,77,20,127,126,17,76,14,75,29,104,41,121,71,114,69,117,67,131,34,96,59,90,42,78,30],
  [23,83,199,124,201,106,61,113,112,203,88,10,82,22,134,63,105,60,136,165,85,149,140,110,158,131,96,151,122,66],
  [64,122,121,71,114,30,78,27,75,14,127,20,77,52,90,47,93,42,111,35,131,66,110,142,108,85,56,80,44],
  [158,131,66],
  [204,133,132,197,124,63,105,60,136,22,82,21,81,10,88,58,129,205,106,61,113,112,49,74,6,120,206,110,140,108,85,56,80,44],
  [17,128,126,20,77,14,75,28,107,62,110,109,15,81,9,183,124,91,54,79,32,114,69,118,53,103,29],
  [207,137,135,60,105,208,76,39,85,11,83,23,133,63,124,21,81,9,183,110,92,62,107,40]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof54 : verify db 192 hints54 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply54 (a : ℕ → Bool) (h : Known a db 192) : Known a db 210 :=
  extend proof54 h

def hints72 : List (List ℕ) := [
  [65,119,118,28,75,14,128,127,20,77,17,76,40,90,52,106,61,113,112,67,131,44,80,57,96,34],
  [27,75,14,128,127,20,77,52,90,17,76,12,82,10,88,58,129,56,80,44,111,42,78,30,114,71,121,120,66,131,67,119,53,102,41],
  [23,83,11,85,210,107,62,110,109,68,125,211,106,61,113,112,49,74,44,80,56,88,10,82,22,134,21,81,12,75,29,104,103,6,121,120,66,131,67,119,53,77,41,76,20,126,17],
  [64,122,121,27,75,14,128,127,20,77,52,90,17,76,40,107,62,110,109,66,131,56,80,45,93,35],
  [212,133,132,22,82,21,81,10,88,58,129,213,106,61,113,49,74,7,123,68,109,62,107,28,75,14,128,127,20,77,17,76,40,90,59,96,34,131,67,119,53,102,41,121,6],
  [27,75,14,128,127,20,77,52,90,17,76,40,107,62,109,68,125,63,133,39,85,23,83,11],
  [125,123,63,134,22,82,7],
  [214,137,60,105,215,106,49,74,216,68,109,62,107,28,75,14,128,17,76,40,92,39,85,11,83,23,133,21,81,9],
  [14,127,20,77,51,88,10,82,22,134,63,125,68,108,12],
  [63,124,70,129,21,81,9,92,91,59,96,42,78,31],
  [209,130,217,136,135,60,105,218,75,27,106,61,113,112,49,74,216,219,134,22,82,10,88,58,129,51,77,18,81,9,92,91,59,96,42,78,31],
  [142,109,56,80,44,111,42],
  [11,83,23,132,64,122,121,22,82,10,88,58,129,71,114,30,78,221,90,52,77,20,127,14,75,28,107,62,110,109,66,131,56,80,45,93,35],
  [222,136,60,105,39,76,17,126,20,77,52,91,51,88,10,82,22,134,21,81,9],
  [223,106,61,113,112,49,74,44,80,8,126,17,76,39,105,60,136,140,109,56,88,11,83,23,132,22,82,10],
  [220,86,84,224,137,135,60,105,39,76,17,128,14,75,28,107,62,110,109,179,106,49,74,216,68,130,15,81,11,83,23,133,63,124,183,9],
  [27,75,14,128,127,20,77,52,90,17,76,40,107,62,110,12],
  [10,82,22,132,23,83,11,86,85,226,106,61,113,112,44,80,56,109,62,107,65,119,118,67,131,57,96,34]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof72 : verify db 210 hints72 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply72 (a : ℕ → Bool) (h : Known a db 210) : Known a db 228 :=
  extend proof72 h

def hints90 : List (List ℕ) := [
  [227,137,60,105,51,77,20,127,126,17,76,39,85,84,14,75,27,106,49,74,216,11,83,23,133,63,124,21,81,9,92,40,107,62,110,183,130,109,68],
  [196,101,99,225,89,87,228,136,135,60,105,51,77,20,127,126,17,76,39,84,14,75,27,106,61,113,112,49,74,216,219,134,22,82,10],
  [10,89,88,213,132,30,78,42,111,23,83,202,130,214,99,68,123,70,129,71,120,43],
  [226,82,27,75,14,128,127,20,77,52,91,90,17,76,40,107,62,110,109,230,137,9,81,21,134,133,64,122,66,131,23,83,11,85,39,105,1,72,25,96,48,74,7,123,68,130,168,87,69,117,67,111,56,80,44],
  [10,89,222,99,46,130,69,117,43,78,31,123,70,111,140,110,67,131,66],
  [231,86,84,11,83,23,133,132,64,122,121,71,129,22,82,21,81,16,76,39,105,6,74,48,96,232,137,9,92,142,109,40,107,25,72,0,117,69,130,68,123,70,111,46,99,58,87,42,78,30],
  [32,79,54,110,140,108,85,62,107,210,132,44,80,56,88,22,82,10],
  [30,78,42,90,234,86,140,109,84,44,80,56,88,11,83,23,132,22,82,10],
  [61,113,112,235,89,87,227],
  [119,118,69,130,55,99,46],
  [122,121,71,129,58,99,43],
  [128,127,20,77,53,102,41,76,17],
  [11,83,23,133,21,81,9,92,142,110,91,54],
  [65,133,28,75,21,81,14,128,17,76,40,92,9],
  [240,85,237,241,107,62,110,109,54,91,90,42,111,9,81,18,77,53,102,15,76,41,122,121,71,129,70,123,68,130,69,117,55,99,43],
  [8,127,14,75,7,124,123,68,130,47,93,35,131,66,122,41,104,29],
  [30,78,242,79,32,86,84,11,83,23,133,132,22,82,21,81,16,76,9,92,142,110,109,243,74,49,99,46,130,183,124,69,118,43,122,239,41,104,29,75,14],
  [142,86,62,107,40,76,32,79,237,65,133,132,22,82,21,81,17,128,126,20,77,53,103,51,105,14,75,29,125,124,9,91,54,108,68,130,69,117,56,80,44,111,67,131,34,96,48,74,7]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof90 : verify db 228 hints90 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply90 (a : ℕ → Bool) (h : Known a db 228) : Known a db 246 :=
  extend proof90 h

def hints108 : List (List ℕ) := [
  [183,124,69,117,67,131,66,122,41,104,29],
  [23,133,21,81,16,76,13,75,9,246,130,68,125,46,99,58,129,71,121,41,104,29],
  [66,122,239,41,104,34,96,48,74,14,75,29,124,7],
  [110,109,56,80,44,111,247,83,11,86,32,79,237,54,91,9,81,21,134,22,82,15,76,39,105,248,131,67,117,69,130,68,125,46,99,58,129,71,121,239,41,104,29,75,14],
  [249,245,92,62,107,9,81,21,133,65,237,79,32,86,23,83,11],
  [233,106,236,137,244,87,250,85,240,84,79,32],
  [21,134,64,106,61,113,112,18,77,53,119,118,69,130,67,131,66,120,71,129,58,99,46],
  [238,41,104,102,252,81,9,92,91,42,113,111,61,106,52,77,44,80,56,109,50,74,20,127,19,82,14,75,29,124,7],
  [253,78,30,89,10,82,22,134,21,81,19,77,12,75,9,91,52,106,61,113,246,130,46,99,58,129,71,121,120,66,131,67,119,53,102,41],
  [92,91,52,77,42,78,30,89,19,82,10],
  [112,111,61,106,255,9,81,21,134,64,238,78,30,89,22,82,10],
  [125,124,70,129,71,120,66,131,67,117,69,130,57,96,46,99,31,78,42,90,54,79,52,106,49,74,32,86,8],
  [257,29,103,53,119,118,69,130,67,131,66,120,71,129,58,99,46],
  [256,44,80,56,108,254,76,17,128,126,20,77,14,75,258,113,61,106,52,91,9,81,21,134,64,121,71,129,70,124,58,99,46,130,69,118,53,103,29],
  [88,87,30,78,10,82,22,134,21,81,19,77,9,92,91,52,106,61,113,42],
  [91,90,42,78,30,89,10,82,22,134,21,81,9],
  [21,134,22,82,18,77,15,76,10,89,30,78,238,41,102,53,119,118,69,130,68,123,70,129,71,120,55,99,43],
  [118,239,117,67,131,53,103,34,96,59,129,70,124,29,75,14]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof108 : verify db 246 hints108 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply108 (a : ℕ → Bool) (h : Known a db 246) : Known a db 264 :=
  extend proof108 h

def hints126 : List (List ℕ) := [
  [263,69,130,68,125,123,70,129,59,96,34,131,67,119,239,53,103,29,75,14],
  [261,54,108,262,81,9,92,42,78,30,89,10,82,19,77,51,105,264,121,71,129,70,124,123,68,130,69,118,117,67,131,53,103,34,96,48,74,29,75,14,127,8],
  [251,136,135,260,259,256,85,84,32,79,265,113,61,106,27,75,14,127,20,77,52,91,9,81,21,134,64,238,78,30,89,22,82,10],
  [59,96,52,106,49,74,31,123,7,82,22,132,23,83,1,72,25,107,65,119,118,69,130,67,131,46,84,34],
  [46,130,69,117,67,131,66,108,56,80,44],
  [110,109,66,131,67,119,53,102,41,76,15],
  [86,85,46,130,69,117,55,79,32],
  [58,129,71,121,120,268,112,66,110,108,43,78,267,90,142,136,135,61,106,179,76,41],
  [46,130,69,118,117,67,131,53,103,102,271,88,87,30,78,43,122,120,71,129,42,92,90,52,106,41,76,16,83,11,136,135,61,112,70,124,29,75,10,82,12,108,15,81,9],
  [58,129,71,121,120,51,105,43,78,267,91,41,76,30,89,17,126,16,83,11,136,135,10,82,9,81,15,108,12,75,29,125,31,96,48,74,8],
  [272,84,32,79,55,119,117,69,130,53,103,102,273,87,30,78,43,120,71,129,42,90,54,110,140,135,108,68,123,70,112,61,106,52],
  [71,121,120,43,78,41,104,30,89,10,135,11,83,13,75,29,125,31,96,59,90,142,110,109,68,130,69,117,67,131,66],
  [274,77,20,126,19,82,17,76,275,129,58,88,87,30,78,43,122,41,104,10,135,11,83,23,132,64,106,49,74,13,75,29,124,7],
  [27,84,46,130,69,118,117,55,79,53,103,47,93,33,124,29],
  [61,106,64,132,52,90,23,83,11,136,10,82,277,75,12,108,179,76,56,80,44,84,41,102,53,119,55,79,32],
  [119,118,69,130,55,79,46,84,32],
  [58,129,71,121,120,43,78,41,76,30,89,278,135,16,83,11],
  [53,103,102,280,88,87,30,78,43,122,120,71,129,70,124,41,76,29,75,16,83,11,136,135,61,106,179,108,12,82,10]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof126 : verify db 264 hints126 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply126 (a : ℕ → Bool) (h : Known a db 264) : Known a db 282 :=
  extend proof126 h

def hints144 : List (List ℕ) := [
  [58,129,71,120,43,78,30,89,10,137,135,9,92,142,110,109,91,56,80,54,79,44,84,32],
  [229,116,115,266,101,100,270,276,113,111,279,281,77,19,82,18,81,282,88,87,30,78,43,122,120,10,135,11,83,23,132,64,106,49,74,6],
  [71,121,120,59,91,43,78,41,76,31,125,30,89,29,75,16,83,11,136,135,10,82,12,108,15,81,9],
  [92,90,52,106,61,112,70,124,29,75,12,108,15,81,9],
  [53,103,102,284,129,58,88,87,30,78,43,122,41,76,16,83,11,136,135,10,82,285,42,113,61,106,277,75,52,91,12,108,15,81,9],
  [89,88,58,129,71,120,43,78,30],
  [279,270,286,77,20,126,19,82,287,10,137,135,11,83,16,76,5,73,37,107,40,92,90,59,129,58,87,28,75,13,111,18,81,9],
  [238,43,120,71,129,6,81,21,134,133,64,106,61,113,112,70,123,23,83,4,73,37,107,65,119,118,69,130,67,131,46,84,34],
  [112,111,61,106,64,134,132,23,83,21,81,9,136,11,85,46,130,69,118,117,67,131,66,110,65,107,62],
  [268,85,84,34,131,67,119,53,103,102,284],
  [71,121,120,59,91,290,291,113,61,106,64,134,132,23,83,21,81,9,136,11,85,46,130,69,118,65,107,62,109,56,80,44],
  [119,118,69,130,67,131,46,84,34],
  [51,105,48,74,289,78,31,125,123,292,129,70,111,293,53,103,29,75,14,127,8,86,85,46,130,69,117,67,131,34],
  [294,77,20,127,19,82,14,75,10,89,30,78,289,238,74,48,105,43,120,71,129,28,107,25,72,2,92,42,113,111,70,124,63,134,64,106,61],
  [293,53,103,102,42,90,52,106,61,112,70,124,123,41,76,285,136,29,75,12,110,140,108,86,68,130,69,117,67,131,34],
  [295,88,87,30,78,43,122,120,71,129,10,82,19,77,296,113,61,106,64,134,132,52,91,90,23,83,21,81,9,136,11,86,85,46,130,47,93,35,131,34],
  [86,85,46,130,69,117,67,131,34],
  [298,240,79,32,84,46,130,11,83,23,133,21,81,16,76,13,75,9,246,110,92,142]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof144 : verify db 282 hints144 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply144 (a : ℕ → Bool) (h : Known a db 282) : Known a db 300 :=
  extend proof144 h

def hints162 : List (List ℕ) := [
  [240,79,32,84,46,130,69,118,44,80,11,83,23,133,21,81,16,76,39,105,48,74,9,92,142,110,109,56,87,243,82,47,93,35,131,66,122,41,102,53,77,19],
  [109,108,62,107,65,133,54,91,21,81,9],
  [288,100,297,137,135,299,111,300,86,85,46,130,69,118,44,80,34,131,32,79,301,56,87,35,93,47,92,90,54,110,62,107,65,133,21,81,9],
  [88,87,30,78,42,90,59,129,10,82,19,77,53,103,52,106,61,112,70,124,49,74,29,75,14,127,8],
  [303,58,129,71,121,59,91,90,42,78,31,125,30,89,10,82,19,77,53,103,102,41,76,29,75,12,110,142,136,108,15,81,9],
  [137,135,240,79,32,84,11,83,23,133,21,81,9,92,142,110,109,247,87,42,78,30],
  [71,121,120,66,110,64,134,59,90,142,136,21,81,9],
  [305,304,119,118,67,131,57,80,34,84,44,112,61,106,255,306,129,58,88,87,30,78,42,90,52,77,19,82,10],
  [61,106,255,27,75,14,127,20,77,52,90,42,78,30,89,87,58,129,71,121,64,134,132,65,107,21,81,10,82,12,110,62,136,9],
  [71,121,120,59,91,9,81,21,133,65,107,62,269,77,20,127,15,76,41,104,29,75,14],
  [307,86,85,34,131,67,119,117,69,130,57,80,44,112,32,79,308,137,135,301,68,125,309,129,58,87,30,78,42,92,90,54,110,62,107,65,133,21,81,9],
  [11,83,23,133,132,21,81,9,137,61,106,64,122,121,71,129,70,123,58,88,87,10,82,19,77,52,90,142,110,109,68,130,66,131,47,93,35],
  [311,136,135,61,106,9,81,21,134,133,64,122,121,71,129,70,123,58,87,23,83,18,77,4,73,38,102,53,118,69,130,68,108,66,131,57,80,45,93,35],
  [142,110,109,68,130,69,118,47,93,35,131,66,122,11,83,23,132,64,106,49,74,16,76,243,82,41,102,53,77,19],
  [312,92,91,59,129,70,123,58,88,87,313,135,61,106,52,77,19,82,10],
  [302,101,99,310,113,111,314,86,85,44,80,57,117,55,79,32],
  [8,127,14,75,28,107,62,110,109,6,121,120,66,131,64,106,61,113,112,67,117,69,130,68,123,70,129,59,90,42],
  [140,110,158,130,109,68]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof162 : verify db 300 hints162 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply162 (a : ℕ → Bool) (h : Known a db 300) : Known a db 318 :=
  extend proof162 h

def hints180 : List (List ℕ) := [
  [30,78,316,74,48,105,63,125,124,39,84,34,131,35,93,317,111,70,129,59,90,142,109,68,130,47],
  [63,105,48,74,29,104,41,121,6],
  [13,75,319,125,124,31,78,42,90,59,129,70,112,61,106,64,122,58,99,43],
  [318,87,320,113,111,61,106,64,122,121,6,74,48,105,63,125,124,70,129,59,90,142,109,68,130,69,117,47,93,33,79,55,99,43,78,31],
  [11,83,23,133,132,21,81,16,76,321,137,60,105,63,125,124,9,92,142,110,183,130,109,68],
  [31,125,123,70,112,63,134,61,106,64,121,52,77,30,87,58,99,20,127,14,75,29,103,27,84,46,130,183,110,50,74,6],
  [9,92,91,59,129,323,78,42,113,111,70,124,123,63,134,61,106,64,122,121,52,77,43,99,58,87,20,127,14,75,29,103,6,74,50,110,109,68,130,66,131,47,93,35],
  [113,111,61,106,64,122,121,18,77,1,72,26,103,53,118,57,80,45,93,44,84,35,131,34],
  [119,118,67,131,57,80,44,84,34],
  [18,77,51,88,10,82,326,53,103,285,102,76,41,121,39,84,34,131,67,117,57,80,45,93,35],
  [30,78,325,42,90,59,129,327,112,61,106,64,122,121,52,77,20,127,14,75,27,84,39,76,15,108,66,131,67,117,57,80,45,93,35],
  [136,135,60,105,324,81,21,134,133,23,83,328,89,87,51,77,20,127,126,18,112,111,61,106,64,122,14,75,27,84,39,76,15,108,66,131,67,117,69,130,46,99,58,129,59,90,42,78,31,125,29,104,38,73,5],
  [67,119,117,57,80,44,112,61,106,27,75,14,127,20,77,52,90,42,78,31,125,30,89,87,51,105,48,74,10,82,12,110,139,121,62,107,65,133,21,81,6],
  [330,113,111,61,106,44,80,57,118,27,75,14,128,127,20,77,53,102,38,73,5,88,56,109,62,107,65,133,132,64,121,51,105,48,74,21,81,6],
  [21,133,65,107,62,109,15],
  [298,99,67,119,332,81,9,92,91,59,129,58,87,42,78,30],
  [329,322,86,85,34,131,331,137,60,105,39,76,333,111,44,80,57,118,332,81,9,92,91,59,129,70,124,138,123,109,68,130,56,87,47,93,35],
  [30,78,43,122,42,92,90,59,129,70,124,58,88,10,82,296,77,18,81,9,136,140,110,12,75,29,104,41,76,16,83,11]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof180 : verify db 318 hints180 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply180 (a : ℕ → Bool) (h : Known a db 318) : Known a db 336 :=
  extend proof180 h

def hints198 : List (List ℕ) := [
  [142,110,12,75,29,103,53,77,18,81,11,83,23,133,319,76,16],
  [335,89,87,58,129,59,91,90,42,78,31,125,10,82,336,136,60,105,51,77,18,81,9],
  [11,83,23,132,64,122,43,78,30,87,58,129,59,90,142,110,66,131,67,117,69,130,46,84,27,75,13],
  [31,125,63,133,65,107,37,73,30,89,87,51,77,20,126,5],
  [338,136,60,105,339,78,43,122,64,132,65,107,42,90,59,129,58,88,52,77,37,73,20,126,5],
  [337,112,61],
  [298,293,340,106,341,137,135,60,105,339,78,42,90,59,129,58,87,140,109,11,83,23,133,63,125,68,130,69,117,67,131,34,84,39,76,16],
  [221,142,109,84,56,80,45,93,35,131,34],
  [30,78,43,120,343,86,85,46,130,47,93,35,131,34],
  [142,109,56,80,11,83,23,132,16,76,40,107,37,73,5,126,20,77,51,105,60,137,61,106,64,122,121,45,93,43,78,31,125,123,33,79,55,119,336,82,10],
  [344,89,345,85,46,130,69,118,117,55,79,47,93,44,80,56,109,33,124,139,123,122,43,78,31],
  [142,109,11,83,23,133,132,64,106,61,137,60,105,63,125,124,68,130,69,117,55,79,47,93,33],
  [346,87,30,78,43,122,347,86,85,46,130,47,93,35,131,34],
  [133,132,64,106,63,105,61,137,60],
  [348,92,90,59,129,70,124,123,58,88,31,78,43,122,349,23,83,11,85,46,130,69,118,139,109,65,107,37,73,5,126,20,77,53,102,52,106,61,137,41,76,15,81,9],
  [58,129,59,91,51,77,18,81,9],
  [315,115,334,101,100,342,113,111,350,136,135,61,106,60,105,351,88,87,30,78,43,122,64,134,63,125,124,70,129,59,91,90,10,82,9,81,18,77,277,75,12,108,68,130,69,117,55,79,47,93,33],
  [61,113,326,53,77,19,82,13,75,28,89,10]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof198 : verify db 336 hints198 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply198 (a : ℕ → Bool) (h : Known a db 336) : Known a db 354 :=
  extend proof198 h

def hints216 : List (List ℕ) := [
  [353,137,351,105,60],
  [58,129,71,121,64,106,59,91,49,74,8,127,2,72,26,103,25,107,354,112,349,125,111,42,78,31],
  [326,42,78,31,125,123,63,105,48,74,13,75,29,103,53,77,19,82,7],
  [238,349,124,70,129,71,120,43],
  [356,113,357,78,31,125,349,123,121,71,129,70],
  [11,83,23,133,132,355,100,99,21,81,358,112,111,42,78,31,125,349,121,63,105,48,74,6],
  [44,80,57,118,117,67,113,56,109,62,107,65,132,55,100,301,137,99,357,78,61,106,64,121,71,129,70,123,31],
  [349,139,110,65,107,54,91,25,72,2,127,20,77,53,103,51,105,48,74,29,75,12,82,7],
  [128,126,20,77,53,103,29,75,14],
  [359,86,85,34,131,32,79,360,112,111,67,119,42,78,31,125,123,361,121,71,129,58,100,99,46,130,47,93,35,89,362,5,73,38,104,102,53,77,29,75,20,127,14],
  [357,23,83,11,85,44,80,57,118,139,109,56],
  [110,109,56,80,54,79,44,84,32],
  [70,124,123,31,78,238,43,120,364,113,326,365,62,107,65,133,63,105,48,74,21,81,6],
  [349,23,83,11,86,34,131,67,119,139,110,54,79,32],
  [66,131,67,117,57,80,54,79,45,93,33],
  [61,106,52,77,20,127,19,82,14,75,28,89,10],
  [367,238,122,121,78,31,123,368,110,62,107,369,138,137,119,67,131,60,105,63,133,34,86,23,83,11],
  [110,109,56,80,54,79,45,93,33]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof216 : verify db 354 hints216 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply216 (a : ℕ → Bool) (h : Known a db 354) : Known a db 372 :=
  extend proof216 h

def hints234 : List (List ℕ) := [
  [363,92,90,59,129,58,100,99,366,112,111,370,125,124,31,78,43,120,371,62,107,369,137,60,105,9,81,21,133,65,119,118,67,131,57,80,45,93,34,84,39,76,33,79,54,108,15],
  [63,134,64,238,122,121,78,71,129,58,100,99,31,123,14,75,29,103,27,84,46,130,7,74,50,371,110,90,66,131,47,93,35],
  [61,106,373,125,124,31,78,238,64,134,132,23,83,7,74,4,73,38,102,50,110,109,68,130,183,9,81,21,101,100,58,129,71,120,43],
  [372,136,135,60,105,51,77,20,127,19,82,10,89,374,113,112,18,81,9,92,91,59,129,70,123,42,78,31],
  [367,136,135,61,106,64,134,63,105,60],
  [140,86,62,107,369,138,119,67,131,34],
  [59,129,70,111,376,122,121,368,110,43,101,377,135,61,106,52,77,19,82,10],
  [378,90,42,111,70,129,71,121,349,120,43,99,23,83,1,72,25,107,65,119,118,57,80,55,79,44,84,32],
  [67,117,57,80,45,93,35],
  [61,106,52,77,19,82,10],
  [381,137,135,60,105,63,133,23,83,11,86,85,34,131,32,79,54,110,138,119,118,67,111,57,80,44],
  [62,107,28,75,12,108,68,130,47,93,35,131,34,86,84,44,80,57,118,139,122,65,133,63,105,48,74,43,101,14,127,8],
  [110,109,68,130,47,93,35,131,34,84,44,80,57,118,53,103,29,75,12],
  [10,82,19,77,384,383,136,60,105,63,134,133,23,83,325,81,9],
  [379,123,382,91,90,42,111,385,137,135,60,105,63,133,23,83,11,86,85,44,80,57,118,138,109,68,130,47,93,35,131,34],
  [119,118,57,80,55,79,44,84,32],
  [62,107,65,132,64,106,61,137,40,76,332,81,9],
  [136,135,61,106,64,134,21,81,9]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof234 : verify db 372 hints234 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply234 (a : ℕ → Bool) (h : Known a db 372) : Known a db 390 :=
  extend proof234 h

def hints252 : List (List ℕ) := [
  [70,129,71,121,120,59,91,90,43,101,99,387,389,388,110,109,68,130,66,131,47,93,35],
  [86,85,39,76,34,131,380,120,67,119,332,101,43],
  [386,125,124,390,111,42,92,90,381,137,135,60,105,9,81,391,140,110,109,54,79,32,84,39,76,15],
  [70,129,71,121,349,139,118,57,80,44,85,23,83,11],
  [393,111,140,86,34,131,380,121,139,119,67],
  [70,129,71,121,349,120,66,131,35,93,47,130,23,83,11,86,85,46,99,44,80,57,117,55,79,32],
  [362,5,73,38,104,102,53,77,29,75,20,127,14],
  [86,85,46,130,158,131,34],
  [122,121,380,131,66],
  [394,110,395,111,398,349,23,83,11,397,101,396,119,86,67,131,34],
  [392,78,31,125,382,123,91,90,399,136,135,61,106,60,105,63,134,64,121,71,129,70,111,398,380,131,108,34,84,39,76,15,81,9],
  [67,117,57,80,44,85,84,317,123,70,129,59,90,11,83,356,133,23],
  [401,131,34,86,140,110,66,120,71,129,70,124,11,83,23,133,63,105,60,137,13,75,29,103,53,77,19,82,10],
  [122,120,71,129,70,123,41,76,285,42,78,31],
  [283,98,97,352,116,114,375,88,87,400,113,112,326,402,136,135,60,105,10,82,19,77,53,103,102,26,72,403,1,83,23,133,356,90,63,124,70,129,59],
  [35,131,34,86,140,110,109,66,120,71,129,70,124,123,68,130,47,92,90,365,88,11,83,13,75,29,103,53,77,19,82,18,81,10,137,9],
  [19,82,18,81,10,137,9],
  [70,129,59,91,90,47,130,33,79,406,77,53,103,29,75,13,83,11,85,46,99,55,117,57,80,44]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof252 : verify db 390 hints252 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply252 (a : ℕ → Bool) (h : Known a db 390) : Known a db 408 :=
  extend proof252 h

def hints270 : List (List ℕ) := [
  [407,123,31,78,42,92,406,90,77,59,129,58,99,53,103,43,120,45,80,57,117,67,131,34,86,29,75,13,83,11],
  [125,124,70,129,59,90,42,78,31],
  [407,89,405],
  [70,129,71,121,120,59,91,410,136,135,9,81,18,77,53,102,41,76,15,108,66,131,67,117,57,80,44,85,35,87,51,105,60,116,291,101,99,304],
  [405,89,87,408],
  [326,409,411,123,31,78,42,92,90,59,129,412,136,135,9,81,18,77,53,103,29,75,13,83,4,73,36,105,327,87,51],
  [388,139,116,142,101,100,270],
  [71,121,120,59,91,90,414,110,109,66,131,35,89,406,87,77,56,80,53,103,102,51,105,44,85,41,76,29,75,12,82,11,83,16,116,60,137,10],
  [47,130,68,109,108,62,107,65,133,63,105,40,76,36,73,4,83,16,116,349,238,122,87,66,131,35],
  [365,109,88,406,381,137,77,53,102,41,76,15,81,9],
  [417,139,116,62,107,65,133,132,64,106,61,137,16,76,41,102,53,77,406,88,58,100,21,81,9],
  [34,86,11,83,418,238,122,88,381,137,66,110,62,107,65,133,43,101,21,81,9],
  [415,129,70,123,31,78,416,92,90,419,131,35,89,381,137,87,238,418,83,58,100,99,43,120,45,80,56,301,79,32,86,11],
  [420,387,118,100,99,57,80,45,121,120,44,85,84,43,78,34,131,35,89,87,31,123,70,129,59,91,406,77,51,105,48,74,11,83,8,127,14,75,29,104,41,76,27,106,61,137,60,116,16],
  [389,101,100,64,134,63,105,60,116,270,286],
  [9,81,18,77,52,90,47,130,422,122,121,71,129,70,123,68,108,66,131,35,87,238,78,31],
  [92,91,381,89,88,59,129,58,99,47,130,46,84,35,131,34],
  [421,136,135,61,106,424,423,387,118,100,389,121,57,80,45]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof270 : verify db 408 hints270 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply270 (a : ℕ → Bool) (h : Known a db 408) : Known a db 426 :=
  extend proof270 h

def hints288 : List (List ℕ) := [
  [413,113,425,125,124,70,129,71,121,120,59,91,90,47,130,68,109,31,78,43,101,389,388,99,387],
  [139,116,62,107,65,133,21,101,298,140,100,87,58],
  [427,110,109,54,79,32,86,15,76,41,104,29,75,13,83,11],
  [59,129,428,81,9,137,381,89,88,61,106,64,132,65,107,62,110,109,56,80,45,120,66,131,35],
  [66,120,45,80,57,117,55,99,46,84,34],
  [100,99,46,85,84,11,83,13,75,29,104,41,76,332,81,27,106,61,137,9],
  [269,77,19,82,15,76,41,104,29,75,13,83,11,85,39,105,48,74,7],
  [429,90,414,110,109,47,130,68,123,33,79,430,131,67,117,57,80,45,120,35,89,432,81,9,137,10,82,19,77,53,103,29,75,12],
  [122,121,45,80,57,117,67,131,66,110,108,56,87,140,86,34],
  [434,433,424,137,92,91,42,78,31,123,33,79,54,110,139,116,142,298,101,86,62,107,40,76,333,131,34],
  [422,389,101,100,77,64,134,63,105,60,116,287,19,82,10],
  [435,136,135,424,61,106,436,122,121,45,80,57,117,67,131,66,108,56,88,381,90,47,130,68,123,34,84,46,99,55,79,33],
  [140,89,11,83,13,75,29,104,103,50,74,38,73,8,126,5],
  [437,119,118,67,131,57,80,45,121,120,66,110,34,86,438,136,135,424,389,101,293,116,61,106,64,134,63,105,60],
  [133,132,64,106,61,137,9,81,21,101,100,58,87,140,391,298,116,105,60],
  [119,118,57,80,55,99,45,120,43],
  [434,440,65,107,62],
  [426,112,111,439,125,124,33,79,31,78,42,92,90,59,129,54,110,441,442,135,381,88,238,389,100,58]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof288 : verify db 426 hints288 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply288 (a : ℕ → Bool) (h : Known a db 426) : Known a db 444 :=
  extend proof288 h

def hints306 : List (List ℕ) := [
  [438,139,116,62,107,65,133,132,64,106,61,137,9,81,21,101,100,270],
  [85,84,27,75,13,83,11],
  [89,88,56,80,45,120,66,131,35],
  [381,90,61,106,445,47,130,46,101,10,82,19,77,53,103,102,41,76,29,75,17,128,14],
  [444,110,109,446,447,137,9,81,15,76,41,104,29,75,13,83,11,86,32,79,54,90,47,130,431,68,123,432,120,55,117,57,80,45],
  [417,109,90,68,130,47],
  [448,111,415,129,70,123,449,414,90,418,83,62,107,65,132,64,106,61,137,11,86,85,44,80,57,117,32,79,55,100,301,241,87,56],
  [110,109,68,123,54,79,33],
  [450,92,91,59,129,47,130,451,139,116,142,85,62,107,65,132,64,106,61,137,46,101,241,99,87,58],
  [62,107,65,132,64,106,61,137,22,82,7,74,50,102,49,100,301,68,130,47,92,41,76,332,81,9],
  [452,125,124,33,79,453,110,109,68,130,54,90,47],
  [61,106,64,134,63,105,36,73,3,81,21,101,100,387,111,445,46,130,47,90,381,88,59,129,58],
  [438,86,85,67,131,66,108,32,79,237,116,60,105,55,99,46,130,47,92,39,76,15,81,9],
  [128,127,17,76,41,102,50,74,8],
  [455,137,456,111,387,100,44,85,84,32,79,11,83,457,14,75,29,104,103,50,74,41,76,28,89,87,16,116,60,105,216,51,77,406,92,91,54,108,68,130,47],
  [381,89,188,140,88,86,85,74,61,106,64,132,161,82,7],
  [67,131,66,108,68,130,47,92,90,459,137,9,81,21,134,22,82,15,76,41,102,50,74,7],
  [62,107,458,125,124,33,79,55,100,99,460,111,70,129,59,91,90,47,130,68,108,66,131,46,85,457,142,116,84,35,89,406,87,77,51,105,60,137,61,106,27,75,14]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof306 : verify db 444 hints306 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply306 (a : ℕ → Bool) (h : Known a db 444) : Known a db 462 :=
  extend proof306 h

def hints324 : List (List ℕ) := [
  [454,119,118,57,80,45,120,461,110,109,446,66,131,67,111,387,100,44,85,35,87,365,91,406,90,77,51,105,48,74,47,130,68,125,455,137,60,116,11,83,16,76,41,104,29,75,14,127,8],
  [65,133,132,64,106,24,72,22,82,0,117,57,80,44,85,457,140,89,87,10,137,2,92,142,116,138,125,60,105,351,100,219],
  [62,107,463,119,118,67,131,57,80,45,120,66,108,44,445,106,85,457,24,72,2,92,91,59,129,70,123,68,130,47],
  [125,124,70,129,68,130,59,90,47],
  [407,123,68,130,47,92,406,90,77,54,79,53,103,32,86,29,75,13,83,11],
  [462,113,112,464,110,109,446,465,466,119,118,67,131,66,120,57,80,45],
  [445,67,131,66,108,56,88,87,140,86,32,79,55,100,241,137,99,46,130,47,92,90,381,112,406,77,52],
  [62,107,65,133,132,22,82,0,72,24,106,468,111,70,124,123,63,105,48,74,6,81,21,100,58,88,87,35,131,66,108,68,130,47,92,406,90,77,52],
  [467,122,121,71,129,45,80,57,118,117,469,110,109,66,131,56,87,35],
  [59,129,70,112,381,139,116,88,256,101,100,287],
  [47,130,68,125,123,42,78,471,91,9,81,15,76,41,102,53,77,50,74,216,105,60,116,261,101,100,270,30,87,58,129,275,82,19],
  [472,92,90,59,129,9,81,15,76,41,102,53,77,18,112,389,381,100,88,58],
  [101,99,58,303,116,141,112,88,60,105,219,134,22,82,10],
  [59,129,54,79,33,124,123,32,86,457,84,474,46,130,47,92,9,81,2,72,24,106,64,134,63,105,60,116,52,77,21,100,287,406,112,381],
  [389,139,116,101,100,287,61,106,46,84,27,75,12,82,10],
  [476,112,18,77,53,103,102,41,76,29,75,17,128,14,101,100,46,84,32,79,55,117,57,80,45,120,66,131,35,89,12,82,10],
  [389,101,100,61,106,55,117,57,80,46,84,45,120,66,131,35,89,27,75,12,82,10],
  [473,108,475,91,90,47,130,9,81,477,124,33,79,478,112,70,129,71,120,66,131,67,117,57,80,44,85,35,89,406,87,77,53,102,51,105,48,74,41,76,17,126,8]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof324 : verify db 462 hints324 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply324 (a : ℕ → Bool) (h : Known a db 462) : Known a db 480 :=
  extend proof324 h

def hints342 : List (List ℕ) := [
  [90,47,130,68,125,123,63,105,60,116,261,100,55,79,33],
  [479,122,121,45,80,57,117,67,131,66,108,56,88,87,10,82,22,134,480,381,112,465,63,105,60,116,260,101,43,78,30],
  [389,260,92,91,471,123,59,129,58,99,47,130,68,108,54,79,46,84,32],
  [139,116,482,101,100,287,381,91,406,90,77,53,102,47,130,476,108,41,76,15,81,9],
  [483,465,124,108,70,129,59,91,90,47,130,478,79,33],
  [66,131,35,89,381,91,406,77,53,103,29,75,12,82,10],
  [481,113,111,484,122,121,71,129,70,124,123,45,80,485,108,68,130,56,88,381,90,47],
  [63,105,60,116,36,73,3,81,21,101,100,279],
  [487,134,64,106,61,113,112,387,100,99,67,131,66,108,44,85,457,43,78,22,82,14,75,29,104,103,50,74,41,76,15,81,10,89,30,116,60,105,216,68,130,47,92,9],
  [92,91,59,129,70,111,67,131,66,108,68,130,47],
  [486,119,118,57,80,45,121,120,488,125,124,33,79,55,100,489,389,113,112,465,108,67,131,66],
  [465,125,112,381,90,68,130,47],
  [443,98,470,136,135,490,110,109,446,10,82,22,134,19,77,12,75,491,29,103,53,118,487],
  [446,10,82,12,75,29,104,38,73,27,86,5,126,8,74,48,105,63,134,64,122,121,66,131,45,80,56,87,35],
  [62,107,65,133,132,63,105,48,74,22,98,34,86,316,81,21],
  [61,106,493,110,139,122,121,45,80,57,117,56,88,87,35,131,30,78,43,101,99,55,79,33,123,68,130,47,92,10,82,494,136,60,105,63,134,22,98,34,84,39,76,15,81,9],
  [50,74,6,120,66,131,67,117,69,130,68,123,70,129,59,91,90,57,80,44,85,142,136,9],
  [319,76,63,105,48,74,16,83,11,85,44,80,57,117,67,131,66,120,6]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof342 : verify db 480 hints342 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply342 (a : ℕ → Bool) (h : Known a db 480) : Known a db 498 :=
  extend proof342 h

def hints360 : List (List ℕ) := [
  [497,134,22,98,434,41,76,16,83,11,86,85,44,80,57,117,67,131,34],
  [446,10,82,12,75,29,104,103,53,77,18,81,496,498,136,9,92,91,451,130,47],
  [122,121,45,80,57,117,67,131,56,88,87,30,78,43,101,494,82,10],
  [86,142,140,90,87,84,59,129,58,99,268,120,56,80,45],
  [500,464,98,501,34,131,67,117,69,130,68,123,70,129,59,90,142,85,57,80,44],
  [47,130,68,123,70,129,59,42,78,30,87,351,100,261,99,98,46,84,34],
  [18,77,53,102,41,76,15],
  [92,503,131,91,67,117,69,130,68,123,70,129,59],
  [495,113,112,499,110,502,136,60,105,63,134,505,9,81,504,121,45,80,57,117,67,131,503,90,59,129,56,88,87,327,98,22,82,10],
  [142,140,90,87,59,129,58,100,21,81,497,75,13,83,11],
  [507,86,85,44,80,57,117,67,131,66,122,464,98,34],
  [62,107,65,133,132,508,113,349,122,66,131,61,106,35,89,87,10,82,22,98,12,75,27,86,142,90,59,129,70,123,58,99,43,78,31],
  [22,98,12,75,29,103,53,77,18,81,9,92,91,59,129,70,123,42,78,31],
  [510,82,10,89,88,51,77,30,78,42,92,18,81,9],
  [509,136,60,105,63,134,511,113,139,122,66,131,61,106,35,89,87,351,99,43,78,10,82,22,98,31,123,70,129,59,90,47,130,46,84,27,75,12],
  [506,109,108,512,112,139,122,121,111,66,131,67,117,57,80,45],
  [122,121,66,131,45,80,56,87,35],
  [92,91,451,130,47]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof360 : verify db 498 hints360 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply360 (a : ℕ → Bool) (h : Known a db 498) : Known a db 516 :=
  extend proof360 h

def hints378 : List (List ℕ) := [
  [513,138,137,135,110,109,60,105,514,515,9,81,504,111,15,76,41,104,39,85,29,75,13,83,11],
  [326,98,67,131,66,110,464,136,135,108,68,123,70,129,60,105,503,90,59],
  [136,135,61,106,64,134,63,105,60],
  [44,85,517,113,518,11,83,16,76,41,104,29,75,26,72,0,82,12,110,142,108,90,68,123,70,129,59],
  [516,119,118,69,130,57,80,45,121,120,519,112,518,111,67,131,66,110,438,108,85,237,79,68,123,33],
  [142,85,237,46,101,99,55,117,57,80,45,121,388,113,464,98,409],
  [465,109,108,70,129,59,91,90,47,130,521,136,135,60,105,9,81,18,77,51,87,35,131,430,98,66,122,478,120,113,261,100,55,117,57,80,45],
  [91,90,142,85,237,453,388,101,98,298],
  [523,59,129,54,108,68,130,69,118,453,117,98,55,99,298,142,92,442,78,31],
  [122,121,45,80,57,117,67,131,66,108,56,87,55,99,43,78,30],
  [110,109,68,130,54,90,47],
  [54,91,478,389,130,100,69,117,55],
  [492,115,114,520,125,124,33,79,522,112,111,525,526,524,135,527,108,68,130,69,117,55,100,389,92,47],
  [142,298,101,86,85,47,130,68,123,34,131,67,119,35,87,56,80,44,112,388,91,54,79,33],
  [529,90,54,79,33,123,68,130,69,117,67,131,66,120,45,80,56,87,140,86,34],
  [142,298,101,86,42,78,34,131,67,119,65,132,35,89,31,123,33,79,301,137,22,82,10],
  [16,76,41,104,29,75,13],
  [62,107,530,531,90,54,79,33,124,532,83,11,86,34,131,67,119,65,132,35,89,32,115,138,22,82,10]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof378 : verify db 516 hints378 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply378 (a : ℕ → Bool) (h : Known a db 516) : Known a db 534 :=
  extend proof378 h

def hints396 : List (List ℕ) := [
  [47,130,68,125,532,83,42,78,30,87,56,80,45,120,66,131,67,119,1,72,25,107,65,132,64,106,24],
  [533,109,534,90,451,130,69,117,67,131,54,79,34,86,33,124,532,83,11],
  [100,99,46,85,11,83,16,76,41,104,40,107,37,73,29,75,14,128,5],
  [47,130,68,125,123,33,79,54,91,536,55,119,504,81,9,137,61,106,10,82,12,75,29,104,41,76,27,86,16,83,11],
  [446,537,92,90,54,79,33,124,123,68,130,69,118,504,81,9,137,61,106,10,82,12,75,29,104,41,76,27,86,16,83,11],
  [142,86,85,47,130,46,101,40,76,17,128,16,83,14,75,27,106,24,72,2,91,54,79,33,124,123,29,104,38,73,4],
  [457,11,83,16,76,41,104,29,75,14,101,100,46,84,43,120,34,131,35,89,87,58,129,71,115,12,82,10,137,60,105,51,77,18,81,9],
  [61,106,27,75,12,82,10],
  [34,131,35,89,87,32,115,541,137,60,105,51,77,18,81,9],
  [535,113,111,538,109,62,107,539,92,90,54,79,33,124,123,31,78,542,86,540,130,69,118,139,115,65,132,64,106,61,137,11,83,418,129,71,120,43,101,241,89,406,77,53,102,41,76,16],
  [118,487],
  [518,115,61,106,64,134,544,476,255,111,485,120,91,381,89,88,71,129,58,99,46,84,35,131,34],
  [113,112,42,78,31,123,33,79,54,261,101,293,91,46,84,34,131,35,89,10,82,22,134,63,105,60,115,406,77,53,103,29,75,12],
  [546,545,518,515,389,115,109,534,111,101,100,279,485,449,123,120,71,129,70],
  [47,130,547,125,124,33,79,54,91,31,78,42,113,389,101,46,84,541,89,35,131,34],
  [113,532,112,83,18,77,4,73,36,105,63,134,51,88,22,82,10],
  [543,136,135,548,92,90,54,79,33,124,123,9,81,549,518,389,115,381,101,100,287],
  [64,132,65,119,118,69,130,68,123,33,79,237,85,457,84,55,100,27,75,14]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof396 : verify db 534 hints396 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply396 (a : ℕ → Bool) (h : Known a db 534) : Known a db 552 :=
  extend proof396 h

def hints414 : List (List ℕ) := [
  [237,65,132,46,99,49,74,22,82,7],
  [68,123,33,79,552,85,457,438,142,111,92,84,34,131,35,89,11,83,16,76,41,104,102,50,74,216,105,60,115,406,77,53,119,55,100,29,75,14],
  [61,137,553,130,69,118,139,115,47,92,444,111,504,81,9],
  [62,107,551,106,554,113,532,112,83,11,86,85,44,80,56,87,35,131,34],
  [389,101,100,287,10,82,19,77,53,102,41,76,15,81,9],
  [518,115,61,106,64,134,544,556,255,111,91,381,89,88,56,80,44,84,35,131,34],
  [504,81,9,92,42,78,30,89,87,56,80,44,85,457,10,82,22,134,63,105,60,115,255,106,19,77,53,103,102,41,76,29,75,17,126,14,100,49,74,8],
  [555,136,135,557,113,112,558,293,119,118,101,99,69,130,68,67,131,34,84,44,80,56,260,115,60,105,216,74,63,134,64,106,49],
  [550,110,108,559,125,124,68,130,69,117,47,92,33,79,55,100,99,31,78,43,120,45,80,56,88,87,35,131,34,86,457,14,75,28,107,62,389,136,135,260,115,113,112,60,105,219,134,22,82,10],
  [514,110,438,86,56,87,35,131,34],
  [561,109,438,108,86,541,89,66,131,35],
  [514,110,62,107,56,88,87,35,131,34,84,10,82,22,132,65,237,118,79,69,130,68,123,33],
  [61,106,562,111,563,109,108,66,131,62,107,539,90,52,77,35,89,18,81,10,82,12,75,29,103,50,74,6],
  [514,110,62,107,56,87,35,131,34,84,30,78,43,101,241,237,118,79,69,130,68,123,33],
  [564,137,565,109,108,66,131,62,107,539,92,90,54,79,35,87,33,123,31,78,238,115,138,119,67,111,542,86,84,60,105,39,76,16,83,11],
  [565,137,563],
  [566,113,567,109,108,66,131,67,119,62,107,531,90,65,132,54,79,35,89,87,33,123,31,78,238,115,138,22,82,10],
  [88,87,30,78,43,101,260,115,60,105,63,134,22,82,10]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof414 : verify db 552 hints414 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply414 (a : ℕ → Bool) (h : Known a db 552) : Known a db 570 :=
  extend proof414 h

def hints432 : List (List ℕ) := [
  [568,136,135,569,56,108,66,131,35,89,10,82,22,134,63,105,60,115,544,71,129,58,100,256,485,113,261,99,268,84,54,79,32],
  [301,142,137,86,541],
  [560,122,121,45,80,570,125,124,33,79,526,31,78,43,101,99,55,119,117,69,130,68,108,66,131,54,91,90,42,113,111,70,129,71,115,35,89,87,571,136,60,105,51,77,18,81,9],
  [139,119,118,3,81,21,100,55,79,33,123,68,130,47,90,381,89,88,56,80,35,131,34,86,438,111,84,44],
  [61,106,64,134,63,105,36,73,573,110,446,541,381,90,84,47,130,68,123,46,99,33,79,55,119,447,111,485,120,71,129,70],
  [405,89,65,132,22,82,10],
  [62,107,575,119,67,131,34,86,140,87,84,56,80,44],
  [574,113,112,576,515,110,446,406,77,10,82,22,134,63,105,36,73,12,75,29,104,103,53,118,41,76,15,81,3],
  [577,137,60,105,63,134,64,106,24,72,22,82,0,119,138,515,110,9,81,504,112,111,15,76,39,84,32,79,526,216,74,54,90,49,431,130,47],
  [113,112,576],
  [579,453,119,55,100,459,111,99,70,129,71,120,43],
  [578,125,124,68,130,47,92,90,33,79,526,31,78,580,137,60,105,9,81,15,76,39,84,34,131,35,89,87,51,77,406,112,453,119,111,67],
  [61,106,445,64,132,65,119,67,131,66,120,71,129,34,86,140,89,381,90,87,58,99,47,130,46],
  [582,112,575,119,67,131,66,120,71,129,70,124,34,86,457,140,87,58,100,14,75,29,104,103,50,74,41,76,17,126,8],
  [101,100,55,79,32,84,46,130,47,90,381,89,88,58,129,71,120,66,131,35],
  [583,113,111,61,106,64,134,132,65,119,118,584,21,81,3,73,36,105,63,124,70,129,71,120,66,131,35,89,381,91,406,87,77,51],
  [139,125,124,453,79,33],
  [67,131,66,120,71,129,34,86,438,140,124,87,84,58,99,46,130,47,90,54,79,33]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof432 : verify db 570 hints432 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply432 (a : ℕ → Bool) (h : Known a db 570) : Known a db 588 :=
  extend proof432 h

def hints450 : List (List ℕ) := [
  [64,106,24,72,22,82,0],
  [586,119,587,111,588,134,544,124,70,129,71,120,66,131,35,89,87,51,77,406,91,54,79,33],
  [405,138,124,89,87,51,77,406,91,54,79,33],
  [581,109,108,62,107,585,137,60,105,589,113,112,590,119,588,134,544,124,70,129,71,120,67,131,66],
  [92,389,101,100,90,381,88,58,129,71,120,43],
  [518,125,124,33,79,31,78,592,47,130,68,108,54,91,389,101,100,46,84,541,88,58,129,71,120,43],
  [89,88,51,77,35,131,34,84,44,80,56,108,66,120,71,129,58,99,46,130,47,92,18,81,9],
  [591,136,135,60,105,593,113,112,594,10,82,22,134,63,125,219,124,101,70,129,71,120,43,78,31],
  [31,78,238,88,381,90,87,47,130,68,108,66,131,35],
  [596,125,562,123,111,70],
  [561,109,138,119,456],
  [238,87,43,101,35,131,66,110,62,107,34,84,39,76,28,75,17,128,14],
  [597,137,60,105,599,78,31,125,598,123,111,70],
  [600,113,112,70,123,31,78,599,238,105,87,405,119,67,131,66,110,108,579,137,60],
  [89,88,56,108,66,131,35],
  [404,95,94,528,97,96,572,116,114,595,122,121,71,129,45,80,601,136,135,60,105,602,10,82,22,134,63,125,596,124,112,70]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem proof450 : verify db 588 hints450 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem apply450 (a : ℕ → Bool) (h : Known a db 588) : Known a db 604 :=
  extend proof450 h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem impossible (G : SimpleGraph (Fin 19)) (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (labels i) (labels j))
    (hall : ∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion labels).card) : False := by
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have p138 : Known a db 138 := by
    rw [← size]
    exact start derived sat
  have p156 := apply0 a p138
  have p174 := apply18 a p156
  have p192 := apply36 a p174
  have p210 := apply54 a p192
  have p228 := apply72 a p210
  have p246 := apply90 a p228
  have p264 := apply108 a p246
  have p282 := apply126 a p264
  have p300 := apply144 a p282
  have p318 := apply162 a p300
  have p336 := apply180 a p318
  have p354 := apply198 a p336
  have p372 := apply216 a p354
  have p390 := apply234 a p372
  have p408 := apply252 a p390
  have p426 := apply270 a p408
  have p444 := apply288 a p426
  have p462 := apply306 a p444
  have p480 := apply324 a p462
  have p498 := apply342 a p480
  have p516 := apply360 a p498
  have p534 := apply378 a p516
  have p552 := apply396 a p534
  have p570 := apply414 a p552
  have p588 := apply432 a p570
  have p604 := apply450 a p588
  exact finish ends p604

end Case1

open Finset SimpleGraph

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem nineteen :
  ∀ (G : SimpleGraph (Fin 19)) (P : Fin 19 → Finset (Fin 7)),
    G.CliqueFree 3 → (∀ i, (P i).card = 2) → Function.Injective P →
    (∀ i j, G.Adj i j → Disjoint (P i) (P j)) →
    (∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) → False :=
  Label19.normalize Case0.impossible Case1.impossible

-- Pull the graph and the supports back along an arbitrary embedding
-- of nineteen pair vertices. Every independent set maps to one of equal size.
private theorem restrict_pairs
    (impossible : ∀ (G : SimpleGraph (Fin 19)) (P : Fin 19 → Finset (Fin 7)),
      G.CliqueFree 3 → (∀ i, (P i).card = 2) → Function.Injective P →
      (∀ i j, G.Adj i j → Disjoint (P i) (P j)) →
      (∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) → False)
    (G : SimpleGraph (Fin 20)) (P : Fin 20 → Finset (Fin 7))
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (many : 19 ≤ (univ.filter (fun i => (P i).card = 2)).card)
    (inj : Set.InjOn P {i | (P i).card = 2}) : False := by
  let pairs := univ.filter (fun i => (P i).card = 2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 19) (β := ↥pairs)
    (by rw [Fintype.card_fin, Fintype.card_coe]; exact many)
  let f : Fin 19 ↪ Fin 20 := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  have size (i : Fin 19) : (P (f i)).card = 2 := (mem_filter.mp (e i).property).2
  apply impossible (G.comap f) (P ∘ f)
    (CliqueFree.comap (SimpleGraph.Embedding.comap f G).isContained tri) size
  · exact fun i j h => f.injective (inj (size i) (size j) h)
  · exact fun i j h => apart (f i) (f j) h
  · intro I free
    have independent : Gᶜ.IsClique (I.map f) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (free hi hj (fun eq => ne (congrArg f eq))).2⟩
    have covered : (I.map f).biUnion P = I.biUnion (P ∘ f) := by
      ext a
      simp only [mem_biUnion, mem_map]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, ha⟩
        exact ⟨i, hi, ha⟩
      · rintro ⟨i, hi, ha⟩
        exact ⟨f i, ⟨i, hi, rfl⟩, ha⟩
    simpa only [card_map, covered] using hall _ independent

theorem dense (G : SimpleGraph (Fin 20)) (P : Fin 20 → Finset (Fin 7))
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (many : 19 ≤ (univ.filter (fun i => (P i).card = 2)).card) : False := by
  have inj : Set.InjOn P {i | (P i).card = 2} := by
    intro i hi j _ eq
    have bound := multiplicity G P apart hall (P i) hi
    have one : (univ.filter (fun k => P k = P i)).card ≤ 1 := by omega
    exact card_le_one.mp one i (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      j (mem_filter.mpr ⟨mem_univ _, eq.symm⟩)
  exact restrict_pairs nineteen G P tri apart hall many inj

end Zero20

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H2_R1.H1 := by
  intro F A tri _ _ apart _ hall _ _ _ m δ pairs triples single
  by_cases eighteen : m 2 = 18
  · have positive : 0 < (univ.filter (fun i => (A i).card = 3)).card := by
      change 0 < m 3
      omega
    obtain ⟨i,hi⟩ := card_pos.mp positive
    exact Zero20.impossible F A tri apart hall eighteen ⟨i,(mem_filter.mp hi).2⟩
  · have many : 19 ≤ m 2 := by omega
    exact Zero20.dense F A tri apart hall many
