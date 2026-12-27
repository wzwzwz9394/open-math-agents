import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open private flatOf get tabulate warshallStep closure braceFlag from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
open private is2SC from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1

private lemma flatten_ofFn_getElem? {α : Type*} {m n : ℕ} (f : Fin m → List α)
    (hlen : ∀ i, (f i).length = n) (i : Fin m) (j : Fin n) :
    (List.ofFn f).flatten[i.1 * n + j.1]? = (f i)[j.1]? := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getElem?_append_left (by rw [hlen 0]; exact j.2)]
    | succ k =>
      simp only [Fin.val_succ]
      have hge : (f 0).length ≤ (k.1 + 1) * n + j.1 := by
        rw [hlen 0]; nlinarith
      rw [List.getElem?_append_right hge, hlen 0]
      have hsub : (k.1 + 1) * n + j.1 - n = k.1 * n + j.1 := by
        have : (k.1 + 1) * n = k.1 * n + n := by ring
        omega
      rw [hsub]
      exact ih (fun t => f t.succ) (fun t => hlen t.succ) k

private theorem get_flatOf {n : ℕ} (A : Fin n → Fin n → Bool) (i j : Fin n) :
    get n (flatOf A) i.val j.val = A i j := by
  change ((List.ofFn fun r => List.ofFn (A r)).flatten).getD (i.val * n + j.val) false = A i j
  rw [List.getD_eq_getElem?_getD, flatten_ofFn_getElem? (fun r => List.ofFn (A r)) (fun _ => by simp) i j]
  simp

private theorem tabulate_eq {n : ℕ} (f : ℕ → ℕ → Bool) :
    tabulate n f = flatOf (fun (i j : Fin n) => f i.val j.val) := by
  have range_map (g : ℕ → List Bool) : (List.range n).map g =
      List.ofFn (fun i : Fin n => g i.val) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  have row (i : ℕ) : (List.range n).map (f i) =
      List.ofFn (fun j : Fin n => f i j.val) := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp
  unfold tabulate flatOf
  rw [List.flatMap_def, range_map]
  simp only [row]

private theorem get_tabulate {n i j : ℕ} (f : ℕ → ℕ → Bool) (hi : i < n) (hj : j < n) :
    get n (tabulate n f) i j = f i j := by
  rw [tabulate_eq]
  exact get_flatOf _ ⟨i, hi⟩ ⟨j, hj⟩

namespace OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3

section WarshallProof

variable {n : ℕ} (A : Fin n → Fin n → Bool)

private def edge (i j : Fin n) : Bool := decide (i = j) || A i j

private def IsChainD : Fin n → List (Fin n) → Fin n → Prop
  | i, [], j => edge A i j = true
  | i, w :: ws, j => edge A i w = true ∧ IsChainD w ws j

private lemma isChainD_append {i j m : Fin n} {xs ys : List (Fin n)} :
    IsChainD A i (xs ++ m :: ys) j ↔ IsChainD A i xs m ∧ IsChainD A m ys j := by
  induction xs generalizing i with
  | nil => simp [IsChainD]
  | cons w ws ih =>
    simp only [List.cons_append, IsChainD, ih, and_assoc]

private def HasWalk (k : ℕ) (i j : Fin n) : Prop :=
  ∃ mid : List (Fin n), (∀ w ∈ mid, w.1 < k) ∧ IsChainD A i mid j

private lemma list_split_first {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    ∃ p s : List α, l = p ++ x :: s ∧ x ∉ p := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases hax : a = x
    · subst hax; exact ⟨[], l, rfl, by simp⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact False.elim (hax rfl)
      · obtain ⟨p, s, rfl, hnot⟩ := ih hx'
        exact ⟨a :: p, s, rfl, by simp [Ne.symm hax, hnot]⟩

private lemma list_split_last {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    ∃ p s : List α, l = p ++ x :: s ∧ x ∉ s := by
  have hx' : x ∈ l.reverse := List.mem_reverse.mpr hx
  obtain ⟨p, s, hrev, hnot⟩ := list_split_first hx'
  refine ⟨s.reverse, p.reverse, ?_, by simpa using hnot⟩
  have := congrArg List.reverse hrev
  simpa [List.reverse_append] using this

private lemma hasWalk_succ {k : ℕ} (hk : k < n) (i j : Fin n) :
    HasWalk A (k + 1) i j ↔
      HasWalk A k i j ∨ (HasWalk A k i ⟨k, hk⟩ ∧ HasWalk A k ⟨k, hk⟩ j) := by
  constructor
  · rintro ⟨mid, hlt, hch⟩
    by_cases hmem : (⟨k, hk⟩ : Fin n) ∈ mid
    · obtain ⟨p₁, s₁, h1, hnot₁⟩ := list_split_first hmem
      obtain ⟨p₂, s₂, h2, hnot₂⟩ := list_split_last hmem
      have hch1 := (isChainD_append A).mp (h1 ▸ hch)
      have hch2 := (isChainD_append A).mp (h2 ▸ hch)
      right
      refine ⟨⟨p₁, fun w hw => ?_, hch1.1⟩, ⟨s₂, fun w hw => ?_, hch2.2⟩⟩
      · have hw_mid : w ∈ mid := by rw [h1]; exact List.mem_append_left _ hw
        have hltw := hlt w hw_mid
        have hne : w.1 ≠ k := fun heq => by
          have hwk : w = ⟨k, hk⟩ := Fin.ext heq
          exact hnot₁ (hwk ▸ hw)
        omega
      · have hw_mid : w ∈ mid := by rw [h2]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw)
        have hltw := hlt w hw_mid
        have hne : w.1 ≠ k := fun heq => by
          have hwk : w = ⟨k, hk⟩ := Fin.ext heq
          exact hnot₂ (hwk ▸ hw)
        omega
    · left
      refine ⟨mid, fun w hw => ?_, hch⟩
      have hltw := hlt w hw
      have hne : w.1 ≠ k := fun heq => by
        have hwk : w = ⟨k, hk⟩ := Fin.ext heq
        exact hmem (hwk ▸ hw)
      omega
  · rintro (⟨mid, hlt, hch⟩ | ⟨⟨m₁, hlt₁, hch₁⟩, ⟨m₂, hlt₂, hch₂⟩⟩)
    · exact ⟨mid, fun w hw => by have := hlt w hw; omega, hch⟩
    · refine ⟨m₁ ++ ⟨k, hk⟩ :: m₂, ?_, (isChainD_append A).mpr ⟨hch₁, hch₂⟩⟩
      intro w hw
      rcases List.mem_append.mp hw with hw₁ | hw₂
      · have := hlt₁ w hw₁; omega
      · rcases List.mem_cons.mp hw₂ with rfl | hw₂'
        · exact Nat.lt_succ_self k
        · have := hlt₂ w hw₂'; omega

private theorem edge_reach {i j : Fin n} (h : edge A i j = true) :
    Relation.ReflTransGen (fun a b => A a b = true) i j := by
  have cases : i = j ∨ A i j = true := by simpa [edge] using h
  rcases cases with same | adj
  · cases same
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single adj

private theorem hasWalk_iff (i j : Fin n) :
    HasWalk A n i j ↔ Relation.ReflTransGen (fun a b => A a b = true) i j := by
  constructor
  · rintro ⟨mid, -, hch⟩
    induction mid generalizing i with
    | nil => exact edge_reach A hch
    | cons w ws ih =>
      change edge A i w = true ∧ IsChainD A w ws j at hch
      exact (edge_reach A hch.1).trans (ih w hch.2)
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], by simp, by simp [IsChainD, edge]⟩
    | head hab hbj ih =>
      rename_i a b
      obtain ⟨mid, _, hch⟩ := ih
      exact ⟨b :: mid, fun w _ => w.isLt, by simp [IsChainD, edge, hab, hch]⟩

private theorem closure_spec (i j : Fin n) :
    get n (closure n (flatOf A)) i.val j.val = true ↔
      Relation.ReflTransGen (fun a b => A a b = true) i j := by
  have hinv : ∀ k ≤ n, ∀ i j : Fin n,
      get n ((List.range k).foldl (warshallStep n)
        (tabulate n fun i j => decide (i = j) || get n (flatOf A) i j)) i.val j.val = true ↔
          HasWalk A k i j := by
    intro k hk
    induction k with
    | zero =>
      intro a b
      simp only [List.range_zero, List.foldl_nil]
      rw [get_tabulate _ a.isLt b.isLt, get_flatOf]
      constructor
      · intro h
        refine ⟨[], fun _ hm => by simp at hm, ?_⟩
        simpa [IsChainD, edge, Fin.ext_iff] using h
      · rintro ⟨mid, hlt, hch⟩
        cases mid with
        | nil => simpa [IsChainD, edge, Fin.ext_iff] using hch
        | cons w _ => have := hlt w (List.mem_cons_self ..); omega
    | succ k ih =>
      intro a b
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, warshallStep]
      rw [get_tabulate _ a.isLt b.isLt, Bool.or_eq_true, Bool.and_eq_true]
      have hk' : k < n := by omega
      rw [hasWalk_succ A hk' a b]
      rw [ih (by omega) a b, ih (by omega) a ⟨k, hk'⟩, ih (by omega) ⟨k, hk'⟩ b]
  exact (hinv n (le_refl n) i j).trans (hasWalk_iff A i j)

end WarshallProof

private theorem reach_delete {n : ℕ} (A : Fin n → Fin n → Bool) (w i j : Fin n) :
    get n (closure n (tabulate n fun i j =>
      (!decide (i = w.val) && !decide (j = w.val)) && get n (flatOf A) i j))
      i.val j.val = true ↔
    Relation.ReflTransGen (fun a b => a ≠ w ∧ b ≠ w ∧ A a b = true) i j := by
  rw [tabulate_eq, closure_spec]
  have heq : (fun a b : Fin n =>
      ((!decide (a.val = w.val) && !decide (b.val = w.val)) &&
        get n (flatOf A) a.val b.val) = true) =
      (fun a b => a ≠ w ∧ b ≠ w ∧ A a b = true) := by
    funext a b
    apply propext
    simp [get_flatOf, Fin.ext_iff, and_assoc]
  rw [heq]

private theorem flag_correct (n : ℕ) (A : Fin n → Fin n → Bool) :
    braceFlag (n, flatOf A) = true ↔ is2SC A := by
  simp only [braceFlag, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun w i j hi hj => ?_⟩
    rcases h w.val w.isLt i.val i.isLt j.val j.isLt with (he | he) | hr
    · exact (hi (Fin.ext he)).elim
    · exact (hj (Fin.ext he)).elim
    · exact (reach_delete A w i j).mp hr
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun w hw i hi j hj => ?_⟩
    by_cases hiw : i = w
    · exact Or.inl (Or.inl hiw)
    by_cases hjw : j = w
    · exact Or.inl (Or.inr hjw)
    exact Or.inr ((reach_delete A ⟨w, hw⟩ ⟨i, hi⟩ ⟨j, hj⟩).mpr
      (h ⟨w, hw⟩ ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hiw (congrArg Fin.val e))
        (fun e => hjw (congrArg Fin.val e))))

end OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H3 :=
  OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3.flag_correct
