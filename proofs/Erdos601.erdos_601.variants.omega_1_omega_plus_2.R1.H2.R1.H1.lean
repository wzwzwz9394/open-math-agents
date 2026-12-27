import OMAReductions.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1

open SimpleGraph

namespace Forest601

variable {V : Type} (G : SimpleGraph V)

def ClosedIn (A B : Set V) : Prop :=
  ∀ u ∈ B, ∀ v ∈ A, G.Adj u v → v ∈ B

def part (A : Set V) (x : V) : Set V :=
  {y | ∀ B, ClosedIn G A B → x ∈ B → y ∈ B}

theorem selfPart (A : Set V) (x : V) : x ∈ part G A x :=
  fun _ _ h => h

theorem subPart {A : Set V} {x : V} (h : x ∈ A) : part G A x ⊆ A :=
  fun _ hy => hy A (fun _ _ _ hv _ => hv) h

theorem closedPart (A : Set V) (x : V) : ClosedIn G A (part G A x) :=
  fun u hu v hv e B hb hx => hb u (hu B hb hx) v hv e

theorem complement {A B : Set V} (h : ClosedIn G A B) :
    ClosedIn G A (A \ B) :=
  fun u hu v hv e => ⟨hv, fun hv' => hu.2 (h v hv' u hu.1 e.symm)⟩

theorem samePart {A : Set V} {x y : V} (hx : x ∈ A) (hy : y ∈ part G A x) :
    part G A y = part G A x := by
  have hya := subPart G hx hy
  have back : x ∈ part G A y := by
    by_contra hn
    exact (hy _ (complement G (closedPart G A y)) ⟨hx, hn⟩).2 (selfPart G A y)
  exact Set.Subset.antisymm (fun _ h => h _ (closedPart G A x) hy)
    (fun _ h => h _ (closedPart G A y) back)

def Whole (A : Set V) : Prop := ∀ x ∈ A, part G A x = A

theorem wholePart {A : Set V} {x : V} (hx : x ∈ A) : Whole G (part G A x) := by
  intro y hy
  apply Set.Subset.antisymm (subPart G hy)
  intro z hz
  rw [← samePart G hx hy] at hz
  apply hz (part G (part G A x) y) _ (selfPart G _ _)
  intro u hu v hv e
  exact closedPart G _ _ u hu v (closedPart G A x u (subPart G hy hu) v hv e) e

theorem boundary {A : Set V} (ha : Whole G A) {x r : V}
    (hx : x ∈ A \ {r}) (hr : r ∈ A) :
    ∃ y ∈ part G (A \ {r}) x, G.Adj r y := by
  by_contra hn
  have hc : ClosedIn G A (part G (A \ {r}) x) := by
    intro u hu v hv e
    apply closedPart G _ _ u hu v _ e
    refine ⟨hv, ?_⟩
    rintro (rfl : v = r)
    exact hn ⟨u, hu, e.symm⟩
  have h : r ∈ part G A x := by rw [ha x hx.1]; exact hr
  exact (subPart G hx (h _ hc (selfPart G _ _))).2 rfl

end Forest601

open Forest601

theorem OMA.solution : OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1.H1 := by
  classical
  intro V G noRay
  rcases isEmpty_or_nonempty V with h | h
  · exact ⟨id, fun _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  letI : Nonempty V := h
  let pick (S : Set V) := if hs : S.Nonempty then hs.choose else Classical.choice h
  have picked (S : Set V) (hs : S.Nonempty) : pick S ∈ S := by
    simp only [pick, dif_pos hs]
    exact hs.choose_spec
  let nextState (x : V) (s : Set V × V) :=
    if x = s.2 then (({x} : Set V), x) else
      let B := part G (s.1 \ {s.2}) x
      (B, pick {y | y ∈ B ∧ G.Adj s.2 y})
  let state (x : V) : ℕ → Set V × V :=
    Nat.rec (part G Set.univ x, pick (part G Set.univ x)) (fun _ => nextState x)
  let C (x : V) (n : ℕ) := (state x n).1
  let r (x : V) (n : ℕ) := (state x n).2
  have step (x : V) (n : ℕ) (hn : x ≠ r x n) :
      state x (n+1) = (part G (C x n \ {r x n}) x,
        pick {y | y ∈ part G (C x n \ {r x n}) x ∧ G.Adj (r x n) y}) := by
    change nextState x (state x n) = _
    exact if_neg hn
  have stop (x : V) (n : ℕ) (hn : x = r x n) :
      state x (n+1) = ({x}, x) := by
    change nextState x (state x n) = _
    exact if_pos hn
  have good (x : V) (n : ℕ) :
      x ∈ C x n ∧ Whole G (C x n) ∧ r x n ∈ C x n := by
    induction n with
    | zero =>
      exact ⟨selfPart G _ _, wholePart G (Set.mem_univ x),
        picked _ ⟨x, selfPart G _ _⟩⟩
    | succ n ih =>
      by_cases hn : x = r x n
      · simp only [C, r, stop x n hn]
        refine ⟨rfl, ?_, rfl⟩
        intro y hy
        exact Set.Subset.antisymm (subPart G hy) (by
          obtain rfl : y = x := hy
          exact Set.singleton_subset_iff.mpr (selfPart G _ _))
      have hx : x ∈ C x n \ {r x n} := ⟨ih.1, hn⟩
      simp only [C, r, step x n hn]
      exact ⟨selfPart G _ _, wholePart G hx, (picked _ (boundary G ih.2.1 hx ih.2.2)).1⟩
  have shrink (x : V) (n : ℕ) (hn : x ≠ r x n) :
      C x (n+1) ⊆ C x n \ {r x n} := by
    unfold C
    rw [step x n hn]
    exact subPart G (show x ∈ C x n \ {r x n} from ⟨(good x n).1, hn⟩)
  have edge (x : V) (n : ℕ) (hn : x ≠ r x n) : G.Adj (r x n) (r x (n+1)) := by
    obtain ⟨hx, hw, hr⟩ := good x n
    have ha : x ∈ C x n \ {r x n} := ⟨hx, hn⟩
    have he := boundary G hw ha hr
    unfold r
    rw [step x n hn]
    exact (picked {y | y ∈ part G (C x n \ {r x n}) x ∧ G.Adj (r x n) y} he).2
  have nested (x : V) : Antitone (C x) := by
    apply antitone_nat_of_succ_le
    intro n
    by_cases hn : x = r x n
    · unfold C
      rw [stop x n hn]
      exact Set.singleton_subset_iff.mpr (good x n).1
    exact fun _ hy => (shrink x n hn hy).1
  have distinct (x : V) {i j : ℕ} (lt : i < j) (hi : x ≠ r x i) :
      r x j ≠ r x i :=
    (shrink x i hi (nested x lt (good x j).2.2)).2
  have hit (x : V) : ∃ n, x = r x n := by
    by_contra! he
    apply noRay
    refine ⟨r x, ?_, fun n => edge x n (he n)⟩
    intro i j eq
    rcases lt_trichotomy i j with lt | eq' | gt
    · exact (distinct x lt (he i) eq.symm).elim
    · exact eq'
    · exact (distinct x gt (he j) eq).elim
  let d (x : V) := Nat.find (hit x)
  have atD (x : V) : x = r x (d x) := Nat.find_spec (hit x)
  have before (x : V) {i : ℕ} (hi : i < d x) : x ≠ r x i :=
    Nat.find_min (hit x) hi
  have sync (x y : V) (n : ℕ) (hy : y ∈ C x n) : state y n = state x n := by
    induction n with
    | zero =>
      have eq := samePart G (Set.mem_univ x) hy
      change (part G Set.univ y, pick (part G Set.univ y)) =
        (part G Set.univ x, pick (part G Set.univ x))
      rw [eq]
    | succ n ih =>
      by_cases hn : x = r x n
      · unfold C at hy
        rw [stop x n hn] at hy
        obtain rfl : y = x := hy
        rfl
      have ha := shrink x n hn hy
      have eq := ih ha.1
      have er : r y n = r x n := congrArg Prod.snd eq
      have ec : C y n = C x n := congrArg Prod.fst eq
      have ne : y ≠ r y n := by rw [er]; exact ha.2
      unfold C at hy
      rw [step x n hn] at hy
      have ep := samePart G (show x ∈ C x n \ {r x n} from ⟨(good x n).1, hn⟩) hy
      rw [step y n ne, step x n hn, er, ec, ep]
  have traceRoot (x : V) {i j : ℕ} (le : i ≤ j) : r (r x j) i = r x i :=
    congrArg Prod.snd (sync x _ i (nested x le (good x j).2.2))
  have depth (x : V) {j : ℕ} (hj : j ≤ d x) : d (r x j) = j := by
    apply le_antisymm
    · exact Nat.find_min' (hit (r x j)) (traceRoot x (le_refl j)).symm
    by_contra! lt
    exact distinct x lt (before x (lt_of_lt_of_le lt hj))
      ((atD (r x j)).trans (traceRoot x lt.le))
  let p (x : V) := r x (d x - 1)
  have parent (x : V) {i : ℕ} (hi : i + 1 ≤ d x) : p (r x (i+1)) = r x i := by
    unfold p
    rw [depth x hi, Nat.add_sub_cancel]
    exact traceRoot x (Nat.le_succ i)
  have ancestor (x : V) (i : ℕ) (hi : i ≤ d x) : ∃ k : ℕ, p^[k] x = r x i := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨0, atD x⟩
    | of_succ i hi ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k+1, by rw [Function.iterate_succ_apply', hk, parent x hi]⟩
  have cover (x y : V) (e : G.Adj x y) (le : d y ≤ d x) :
      ∃ k : ℕ, p^[k] x = y := by
    have together (n : ℕ) (hn : n ≤ d y) : y ∈ C x n := by
      induction n with
      | zero => exact closedPart G Set.univ x x (selfPart G _ _) y (Set.mem_univ _) e
      | succ n ih =>
        have hy := ih (Nat.le_of_succ_le hn)
        have er : r y n = r x n := congrArg Prod.snd (sync x y n hy)
        have ne : y ≠ r x n := er ▸ before y hn
        unfold C
        rw [step x n (before x (hn.trans le))]
        exact closedPart G _ x x (selfPart G _ _) y ⟨hy, ne⟩ e
    obtain ⟨k, hk⟩ := ancestor x _ le
    have eq : r y (d y) = r x (d y) :=
      congrArg Prod.snd (sync x y _ (together _ le_rfl))
    exact ⟨k, hk.trans ((atD y).trans eq).symm⟩
  refine ⟨p, d, ?_, ?_⟩
  · intro x ne
    have hx := atD x
    unfold p at ne ⊢
    cases hd : d x with
    | zero =>
      rw [hd] at hx ne
      exact (ne hx.symm).elim
    | succ n =>
      rw [hd] at hx
      have hn : n < d x := hd.symm ▸ Nat.lt_succ_self n
      exact ⟨by have he := edge x n (before x hn); rw [← hx] at he; exact he, by change n+1 = d (r x n)+1; rw [depth x hn.le]⟩
  intro x y e
  rcases le_total (d y) (d x) with le | le
  · exact Or.inl (cover x y e le)
  · exact Or.inr (cover y x e.symm le)
