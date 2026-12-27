import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_403860

open private Dec Dec.N Dec.r Dec.sz Dec.nd Dec.sid Dec.emb Dec.spl
  Valid is2SC encD natE splitE from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1

open private packet Source SourceOK ResultOK BadNode planBits build from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

private abbrev Square := ℕ × List Bool

private def flatOf {n : ℕ} (A : Fin n → Fin n → Bool) : List Bool :=
  (List.ofFn fun i => List.ofFn (A i)).flatten

private def squareBits (a : Square) : List Bool :=
  natE a.1 ++ natE a.1 ++ a.2

private def get (n : ℕ) (entries : List Bool) (i j : ℕ) : Bool :=
  entries.getD (i * n + j) false

private def tabulate (n : ℕ) (f : ℕ → ℕ → Bool) : List Bool :=
  (List.range n).flatMap fun i => (List.range n).map (f i)

private def warshallStep (n : ℕ) (reach : List Bool) (k : ℕ) : List Bool :=
  tabulate n fun i j => get n reach i j || (get n reach i k && get n reach k j)

private def closure (n : ℕ) (entries : List Bool) : List Bool :=
  (List.range n).foldl (warshallStep n) (tabulate n fun i j => decide (i = j) || get n entries i j)

private def braceFlag (a : Square) : Bool :=
  let (n, entries) := a
  decide (4 ≤ n) && (List.range n).all fun w =>
    let reach := closure n (tabulate n fun i j =>
      (!decide (i = w) && !decide (j = w)) && get n entries i j)
    (List.range n).all fun i => (List.range n).all fun j =>
      decide (i = w) || decide (j = w) || get n reach i j

private def squares {m : ℕ} (D : Dec m) : List Square :=
  List.ofFn fun t => (Dec.sz D t, flatOf (Dec.nd D t))

private def suffix {m : ℕ} (A : Fin m → Fin m → Bool) (D : Dec m)
    (res : Fin (Dec.N D) → List Bool) : List (List Bool) :=
  [encode A, natE (Dec.r D)] ++
    (List.ofFn fun t => splitE (Dec.spl D t)) ++
    (List.ofFn fun c => natE (Dec.sid D c).val ++
      (List.ofFn fun a => natE (Dec.emb D c a).val).flatten) ++
    List.ofFn res

private def layout (nodes : List Square) (rest : List (List Bool)) : List Bool :=
  packet (natE nodes.length :: nodes.map squareBits ++ rest)

private def labeled (flags : List Bool) (body : List Bool) : List Bool :=
  packet [flags] ++ body

private def badFlag {m : ℕ} (D : Dec m) (res : Fin (Dec.N D) → List Bool)
    (flag : Fin (Dec.N D) → Bool) (t : Fin (Dec.N D)) : Prop :=
  (Dec.sz D t = 3 ∧ ∀ i j, Dec.nd D t i j = true) ∨
    (flag t = true ∧ res t = [false])

private def dispatch (f g : List Bool → List Bool) : List Bool → List Bool :=
  fun input => match f input with
  | false :: rest => rest
  | true :: rest => g rest
  | [] => []

-- Read the decomposition fields once and place each matrix and each record
-- in its own packet field. The result records pass through unchanged.
def H1 : Prop :=
  ∃ parse : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id parse) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool) (D : Dec m)
      (res : Fin (Dec.N D) → List Bool),
      parse (packet (encD A D :: List.ofFn res)) =
        true :: layout (squares D) (suffix A D res)

-- Label each extracted matrix by testing reachability after each deletion.
-- All fields after the matrices pass through unchanged.
def H2 : Prop :=
  ∃ classify : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id classify) ∧
    ∀ (nodes : List Square) (rest : List (List Bool)),
      classify (layout nodes rest) = true :: labeled (nodes.map braceFlag) (layout nodes rest)

-- Correctness of the Boolean classification, independently of its running time.
def H3 : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → Bool),
    braceFlag (n, flatOf A) = true ↔ is2SC A

-- With the classification supplied, the only node operations are small
-- sign lookup, reading the given brace signs, and reading the recorded split.
def H4 : Prop :=
  ∃ emit : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id emit) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool) (D : Dec m), Valid A D →
      ∀ (res : Fin (Dec.N D) → List Bool) (flag : Fin (Dec.N D) → Bool),
        ResultOK D res → (∀ t, flag t = true ↔ is2SC (Dec.nd D t)) →
        let input := labeled (List.ofFn flag) (layout (squares D) (suffix A D res))
        ((∃ t, badFlag D res flag t) → emit input = false :: false :: true :: encode A) ∧
        ((∀ t, ¬ badFlag D res flag t) →
          ∃ src : ∀ t, Source D t, (∀ t, SourceOK res t (src t)) ∧
            emit input = true :: planBits (build src))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  rintro ⟨parse, ⟨hp⟩, hparse⟩ ⟨classify, ⟨hc⟩, hclassify⟩ hcorrect
    ⟨emit, ⟨he⟩, hemit⟩
  obtain ⟨htail⟩ := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hc he
  refine ⟨dispatch parse (dispatch classify emit),
    OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hp htail, ?_⟩
  intro m A D hD res hres
  let flags : Fin (Dec.N D) → Bool := fun t => braceFlag (Dec.sz D t, flatOf (Dec.nd D t))
  have hflags (t : Fin (Dec.N D)) : flags t = true ↔ is2SC (Dec.nd D t) := hcorrect _ _
  have hbad (t : Fin (Dec.N D)) : badFlag D res flags t ↔ BadNode D res t := by
    simp only [badFlag, BadNode, hflags]
  have hmap : (squares D).map braceFlag = List.ofFn flags := by
    simp only [squares, List.map_ofFn, Function.comp_def, flags]
  have hval := hclassify (squares D) (suffix A D res)
  rw [hmap] at hval
  simp only [dispatch, hparse m A D res, hval]
  obtain ⟨hfail, hgood⟩ := hemit m A D hD res flags hres hflags
  constructor
  · rintro ⟨t, ht⟩
    exact hfail ⟨t, (hbad t).mpr ht⟩
  · intro ht
    exact hgood (fun t bad => ht t ((hbad t).mp bad))

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
