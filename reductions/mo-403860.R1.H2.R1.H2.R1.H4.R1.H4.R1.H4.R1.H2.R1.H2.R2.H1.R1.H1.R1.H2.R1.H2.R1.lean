import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Explicit split-stage program for
mo-403860.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.

We fix one explicit list program splitAlg (SCC blocks with least representatives,
then a budget-capped worklist: every node of size at least 4 with a pair (w, u)
such that u misses some v in the digraph minus w is split at w, X = the reach set
of u in the digraph minus w) and separate its two obligations.
- H1 (complexity): splitAlg is TM2 computable in polynomial time. The worklist
  holds at most 3m + 3 nodes of size at most m, for every prefix of the loop.
- H2 (correctness): on encode A ++ encode (scc A) the program returns a valid
  decomposition record in the exact output format of the parent H2.
-/

open OMA.S_mo_403860

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

/-- Entry `(i, j)` of a flat `n × n` matrix. -/
private def mg (n : ℕ) (F : List Bool) (i j : ℕ) : Bool := F.getD (i * n + j) false

/-- Reflexive-transitive closure of a flat `n × n` matrix (Warshall). -/
private def warsh (n : ℕ) (F : List Bool) : List Bool :=
  (List.range n).foldl
    (fun R k => (List.range n).flatMap fun i => (List.range n).map fun j =>
      mg n R i j || (mg n R i k && mg n R k j))
    ((List.range n).flatMap fun i => (List.range n).map fun j => decide (i = j) || mg n F i j)

/-- Closure of the matrix with vertex `w` deleted. -/
private def reachW (n : ℕ) (F : List Bool) (w : ℕ) : List Bool :=
  warsh n ((List.range n).flatMap fun i => (List.range n).map fun j =>
    (!decide (i = w) && !decide (j = w)) && mg n F i j)

/-- All pairs `(w, u)`, `u ≠ w`, such that `u` misses some `v ≠ w` in the digraph minus `w`. -/
private def badPairs (n : ℕ) (F : List Bool) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun w => (List.range n).flatMap fun u =>
    if !decide (u = w) && (List.range n).any (fun v => !decide (v = w) && !mg n (reachW n F w) u v)
    then [(w, u)] else []

private def natA (n : ℕ) : List Bool := List.replicate n true ++ [false]

private def encN (nd : ℕ × List Bool) : List Bool :=
  List.replicate nd.1 true ++ [false] ++ List.replicate nd.1 true ++ [false] ++ nd.2

private def inXl (n : ℕ) (F : List Bool) (w u : ℕ) : List Bool :=
  (List.range n).map fun i => !decide (i = w) && mg n (reachW n F w) u i

private def side1 (n : ℕ) (X : List Bool) (w : ℕ) : List ℕ :=
  (List.range n).filter fun i => X.getD i false || decide (i = w)

private def side2 (n : ℕ) (X : List Bool) (w : ℕ) : List ℕ :=
  (List.range n).filter fun i => decide (i = w) || !X.getD i false

private def mat1 (n : ℕ) (F X : List Bool) (w : ℕ) : List Bool :=
  (side1 n X w).flatMap fun a => (side1 n X w).map fun b =>
    if decide (a = w) then (List.range n).any (fun i => !X.getD i false && mg n F i b) else mg n F a b

private def mat2 (n : ℕ) (F X : List Bool) (w : ℕ) : List Bool :=
  (side2 n X w).flatMap fun a => (side2 n X w).map fun b =>
    if decide (b = w) then (List.range n).any (fun j => (X.getD j false || decide (j = w)) && mg n F a j)
    else mg n F a b

private abbrev WSt := List (ℕ × List Bool) × List (List Bool)

/-- Process node `t` of the worklist: record its split (appending the two children) or `none`. -/
private def stepW (K : ℕ) (st : WSt) (t : ℕ) : WSt :=
  if t < st.1.length then
    let n := (st.1.getD t (0, [])).1
    let F := (st.1.getD t (0, [])).2
    match badPairs n F with
    | [] => (st.1, st.2 ++ [[false]])
    | (w, u) :: _ =>
      if 4 ≤ n ∧ st.1.length + 2 ≤ K then
        let X := inXl n F w u
        let s1 := side1 n X w
        let s2 := side2 n X w
        let N := st.1.length
        (st.1 ++ [(s1.length, mat1 n F X w), (s2.length, mat2 n F X w)],
          st.2 ++ [true :: (natA N ++ natA (N + 1) ++ X ++ natA w ++ s1.flatMap natA ++
            natA (s1.filter (fun i => decide (i < w))).length ++ s2.flatMap natA ++
            natA (s2.filter (fun i => decide (i < w))).length)])
      else (st.1, st.2 ++ [[false]])
  else st

private def delim (l : List Bool) : List Bool := l.flatMap (fun b => [true, b]) ++ [false]

/-- The split stage on the SCC-stage output `encode A ++ encode (scc A)`. -/
private def splitAlg (inp : List Bool) : List Bool :=
  let m := (inp.takeWhile id).length
  let o1 := 2 * m + 2
  let o2 := o1 + m * m + 2 * m + 2
  let FA := (List.range m).flatMap fun i => (List.range m).map fun j => inp.getD (o1 + i * m + j) false
  let reps := (List.range m).filter fun u => (List.range u).all fun v => !inp.getD (o2 + u * m + v) false
  let blocks := reps.map fun u => (List.range m).filter fun v => inp.getD (o2 + u * m + v) false
  let roots := blocks.map fun bl => (bl.length, bl.flatMap fun a => bl.map fun b => mg m FA a b)
  let K := 3 * m + 3
  let st := (List.range K).foldl (stepW K) (roots, [])
  let nodes := st.1
  let ctx := encN (m, FA) ++ natA nodes.length ++ natA blocks.length ++
    (nodes.map fun nd => natA nd.1).flatten ++
    ((List.range nodes.length).map fun t => encN (nodes.getD t (0, [])) ++ st.2.getD t [false]).flatten ++
    ((List.range blocks.length).map fun c => natA c ++ (blocks.getD c []).flatMap natA).flatten
  true :: (delim ctx ++ (nodes.map fun nd => delim (encN nd)).flatten)

open Classical in
/-- Reflexive-transitive closure of the digraph of `A`. -/
private noncomputable def reach {m : ℕ} (A : Fin m → Fin m → Bool) : Fin m → Fin m → Bool :=
  fun i j => decide (Relation.ReflTransGen (fun a b => A a b = true) i j)

open Classical in
/-- Reflexive-transitive closure of the digraph of `A` with vertex `w` deleted. -/
private noncomputable def reachDel {m : ℕ} (A : Fin m → Fin m → Bool) (w : Fin m) : Fin m → Fin m → Bool :=
  fun i j => decide (Relation.ReflTransGen (fun a b => a ≠ w ∧ b ≠ w ∧ A a b = true) i j)

/-- The enriched input produced by the pre-pass. -/
private noncomputable def preOut {m : ℕ} (A : Fin m → Fin m → Bool) : List Bool :=
  encode A ++ encode (reach A) ++ (List.ofFn fun w => encode (reachDel A w)).flatten

private def delimit (l : List Bool) : List Bool :=
  l.flatMap (fun b => [true, b]) ++ [false]

private abbrev is2SC {n : ℕ} (B : Fin n → Fin n → Bool) : Prop :=
  4 ≤ n ∧ ∀ w u v : Fin n, u ≠ w → v ≠ w →
    Relation.ReflTransGen (fun i j => i ≠ w ∧ j ≠ w ∧ B i j = true) u v

private abbrev isSplit {n n1 n2 : ℕ} (B : Fin n → Fin n → Bool) (B1 : Fin n1 → Fin n1 → Bool)
    (B2 : Fin n2 → Fin n2 → Bool) (inX : Fin n → Bool) (w : Fin n)
    (e1 : Fin n1 ≃ {i : Fin n // inX i = true ∨ i = w}) (w1 : Fin n1)
    (e2 : Fin n2 ≃ {i : Fin n // i = w ∨ inX i = false}) (w2 : Fin n2) : Prop :=
  inX w = false ∧ (e1 w1).1 = w ∧ (e2 w2).1 = w ∧
  (∀ x y, inX x = true → y ≠ w → inX y = false → B x y = false) ∧
  (B1 = fun a b => if a = w1 then decide (∃ i, inX i = false ∧ B i (e1 b).1 = true) else B (e1 a).1 (e1 b).1) ∧
  (B2 = fun a b => if b = w2 then decide (∃ j, (inX j = true ∨ j = w) ∧ B (e2 a).1 j = true) else B (e2 a).1 (e2 b).1)

private abbrev pack (ctx : List Bool) (qs : List (List Bool)) : List Bool :=
  delimit ctx ++ (qs.map delimit).flatten

/-- A recorded tight-cut split of node `t` into two nodes `i1`, `i2`. -/
private structure SplitD {N : ℕ} (sz : Fin N → ℕ) (t : Fin N) where
  i1 : Fin N
  i2 : Fin N
  inX : Fin (sz t) → Bool
  w : Fin (sz t)
  e1 : Fin (sz i1) ≃ {i : Fin (sz t) // inX i = true ∨ i = w}
  w1 : Fin (sz i1)
  e2 : Fin (sz i2) ≃ {i : Fin (sz t) // i = w ∨ inX i = false}
  w2 : Fin (sz i2)

/-- A decomposition record for an `m × m` matrix. -/
private structure Dec (m : ℕ) where
  N : ℕ
  r : ℕ
  sz : Fin N → ℕ
  nd : ∀ t : Fin N, Fin (sz t) → Fin (sz t) → Bool
  sid : Fin r → Fin N
  emb : ∀ c : Fin r, Fin (sz (sid c)) ↪ Fin m
  spl : ∀ t : Fin N, Option (SplitD sz t)

private def natE (n : ℕ) : List Bool := List.replicate n true ++ [false]

private def splitE {N : ℕ} {sz : Fin N → ℕ} {t : Fin N} : Option (SplitD sz t) → List Bool
  | none => [false]
  | some s => true :: (natE s.i1.1 ++ natE s.i2.1 ++ List.ofFn s.inX ++ natE s.w.1 ++
      (List.ofFn fun a => natE (s.e1 a).1.1).flatten ++ natE s.w1.1 ++
      (List.ofFn fun a => natE (s.e2 a).1.1).flatten ++ natE s.w2.1)

/-- The context string: the matrix, then all sizes, then nodes with their splits, then SCC blocks. -/
private def encD {m : ℕ} (A : Fin m → Fin m → Bool) (D : Dec m) : List Bool :=
  encode A ++ natE D.N ++ natE D.r ++ (List.ofFn fun t => natE (D.sz t)).flatten ++
    (List.ofFn fun t => encode (D.nd t) ++ splitE (D.spl t)).flatten ++
    (List.ofFn fun c => natE (D.sid c).1 ++ (List.ofFn fun a => natE (D.emb c a).1).flatten).flatten

private abbrev Valid {m : ℕ} (A : Fin m → Fin m → Bool) (D : Dec m) : Prop :=
  (∀ u, ∃ c, u ∈ Set.range (D.emb c)) ∧
  (∀ c, ∃ u, ∀ v, Relation.ReflTransGen (fun i j => A i j = true) u v ∧
    Relation.ReflTransGen (fun i j => A i j = true) v u ↔ v ∈ Set.range (D.emb c)) ∧
  (∀ c, D.nd (D.sid c) = fun a b => A (D.emb c a) (D.emb c b)) ∧
  (∀ t : Fin D.N, (∃ c, D.sid c = t) ∨ ∃ p i1 i2 inX w e1 w1 e2 w2,
    p.1 < i1.1 ∧ p.1 < i2.1 ∧ (t = i1 ∨ t = i2) ∧ isSplit (D.nd p) (D.nd i1) (D.nd i2) inX w e1 w1 e2 w2) ∧
  (∀ c c' a b, D.emb c a = D.emb c' b → c = c') ∧
  (∀ t i, D.nd t i i = true) ∧
  (∀ t, D.sz t ≤ 3 ∨ is2SC (D.nd t) ∨ ∃ s, D.spl t = some s ∧ t.1 < s.i1.1 ∧ t.1 < s.i2.1 ∧
    isSplit (D.nd t) (D.nd s.i1) (D.nd s.i2) s.inX s.w s.e1 s.w1 s.e2 s.w2)

open Classical in
/-- The strong-component relation of the digraph of `A`. -/
private noncomputable def sccM {m : ℕ} (A : Fin m → Fin m → Bool) : Fin m → Fin m → Bool :=
  fun i j => decide (Relation.ReflTransGen (fun a b => A a b = true) i j ∧
    Relation.ReflTransGen (fun a b => A a b = true) j i)

/-- The output of the SCC stage. -/
private noncomputable def sccOut {m : ℕ} (A : Fin m → Fin m → Bool) : List Bool :=
  encode A ++ encode (sccM A)

def H1 : Prop := Nonempty (Turing.TM2ComputableInPolyTime id id splitAlg)

def H2 : Prop :=
  ∀ (m : ℕ) (A : Fin m → Fin m → Bool), 8 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
    (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
    ∃ D : Dec m, Valid A D ∧
      splitAlg (sccOut A) = true :: pack (encD A D) (List.ofFn fun t : Fin D.N => encode (D.nd t))

theorem main : H1 → H2 →
    OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro hsplit hQ
  refine ⟨splitAlg, hsplit, ?_⟩
  intro m A hm hd hm2 hcov
  obtain ⟨D, hV, hE⟩ := hQ m A hm hd hm2 hcov
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hV
  refine ⟨?D, ?hV, ?hE⟩
  case D =>
    constructor
    case N => exact D.N
    case r => exact D.r
    case sz => exact D.sz
    case nd => exact D.nd
    case sid => exact D.sid
    case emb => exact D.emb
    case spl =>
      exact fun t => (D.spl t).map fun s => by
        constructor
        case i1 => exact s.i1
        case i2 => exact s.i2
        case inX => exact s.inX
        case w => exact s.w
        case e1 => exact s.e1
        case w1 => exact s.w1
        case e2 => exact s.e2
        case w2 => exact s.w2
  case hV =>
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    intro t
    rcases h7 t with h | h | ⟨s, hs, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨?s, ?e, ?p⟩)
      case e =>
        show Option.map _ (D.spl t) = _
        rw [hs]
        rfl
      case p => exact h
  case hE =>
    show splitAlg (sccOut A) = _
    rw [hE]
    show true :: pack (encode A ++ natE D.N ++ natE D.r ++
        (List.ofFn fun t => natE (D.sz t)).flatten ++
        (List.ofFn fun t => encode (D.nd t) ++ splitE (D.spl t)).flatten ++
        (List.ofFn fun c => natE (D.sid c).1 ++
          (List.ofFn fun a => natE (D.emb c a).1).flatten).flatten)
        (List.ofFn fun t : Fin D.N => encode (D.nd t)) =
      true :: pack (encode A ++ natE D.N ++ natE D.r ++
        (List.ofFn fun t => natE (D.sz t)).flatten ++
        (List.ofFn fun t => encode (D.nd t) ++ _).flatten ++
        (List.ofFn fun c => natE (D.sid c).1 ++
          (List.ofFn fun a => natE (D.emb c a).1).flatten).flatten)
        (List.ofFn fun t : Fin D.N => encode (D.nd t))
    congr 1
    congr 1
    congr 1
    congr 1
    congr 1
    congr 1
    congr 1
    funext t
    congr 1
    dsimp only
    cases D.spl t <;> rfl

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
