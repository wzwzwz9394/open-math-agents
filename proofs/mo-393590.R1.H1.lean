import OMAReductions.R_mo_393590_R1
import Mathlib

-- Step mo-393590.R1.H1: hypothesis H1 of reduction mo-393590.R1
-- Credit: @maymeridian

/-!
# Short unique representatives in an automatic group

Choose the first accepted word for each element, comparing length before
lexicographic order. To test whether a continuation is still the first,
it suffices to remember the automaton state and the possible competing
states at bounded displacement, together with the comparison of prefixes.
The Myhill–Nerode theorem then gives regularity.

Beyond the shorter of two adjacent representatives, a repeated state and
displacement would allow a loop to be removed. This bounds the change of
length across an edge and hence gives linear length in the word metric.

Background: Epstein et al., *Word Processing in Groups*, Chapter 2.
-/

open OMA.S_mo_393590

namespace NormalLanguage

variable {G A σ : Type} [Group G]

/-- Displacements are expressed in coordinates based at the first point. -/
lemma displacement {e : A → G} {k : ℕ} {g h : G} (d : WordDistLE e k g h) :
    WordDistLE e k 1 (g⁻¹ * h) := by
  obtain ⟨l, hl, ha, rfl⟩ := d
  exact ⟨l, hl, ha, by simp⟩

/-- There are only finitely many displacements with length at most k. -/
lemma finite_ball [Fintype A] (e : A → G) (k : ℕ) : Set.Finite {g | WordDistLE e k 1 g} := by
  have hs := (Set.finite_range e).union (Set.finite_range (fun a => (e a)⁻¹))
  induction k with
  | zero =>
    refine (Set.finite_singleton (1 : G)).subset ?_
    rintro g ⟨l, hl, _, rfl⟩
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he]
  | succ k ih =>
    refine ((Set.finite_singleton (1 : G)).union (hs.image2 (· * ·) ih)).subset ?_
    rintro g ⟨l, hl, ha, rfl⟩
    cases l with
    | nil => simp
    | cons x xs =>
      right
      refine ⟨x, ?_, xs.prod, ⟨xs, by simpa using hl, ?_, one_mul _⟩, by simp⟩
      · rcases ha x (by simp) with hx | ⟨a, eq⟩
        · exact Or.inl hx
        · exact Or.inr ⟨a, by simp [eq]⟩
      · intro a h
        exact ha a (List.mem_cons_of_mem _ h)

lemma val_append (e : A → G) (u w : List A) :
    wordVal e (u ++ w) = wordVal e u * wordVal e w := by
  simp [wordVal]

lemma generate (e : A → G) (w : List A) : WordDistLE e w.length 1 (wordVal e w) := by
  refine ⟨w.map e, by simp, ?_, one_mul _⟩
  intro g hg
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  exact Or.inl ⟨a, rfl⟩

lemma eval_append (M : DFA A σ) (u w : List A) :
    M.eval (u ++ w) = M.evalFrom (M.eval u) w :=
  M.evalFrom_of_append M.start u w

section Order

variable [LinearOrder A]

/-- Compare first by length, then by lexicographic order. -/
def earlier (v u : List A) : Prop := v.length < u.length ∨ v.length = u.length ∧ v < u

lemma lex_split {u v : List A} (h : v.length = u.length) (x y : List A) :
    v ++ y < u ++ x ↔ v < u ∨ v = u ∧ y < x := by
  induction v generalizing u with
  | nil =>
    have : u = [] := List.length_eq_zero_iff.mp h.symm
    subst u
    simp
  | cons a v ih =>
    cases u with
    | nil => simp at h
    | cons b u =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, List.cons_lt_cons_iff, List.cons.injEq, ih h]
      tauto

/-- Keep the first representative of each group element in the original language. -/
def normal (e : A → G) (M : DFA A σ) : Language A :=
  {u | u ∈ M.accepts ∧ ∀ v ∈ M.accepts, wordVal e v = wordVal e u → ¬ earlier v u}

lemma exists_normal [Fintype A] {e : A → G} {M : DFA A σ}
    (surj : ∀ g : G, ∃ w ∈ M.accepts, wordVal e w = g) (g : G) :
    ∃ w ∈ normal e M, wordVal e w = g := by
  have wf : WellFounded (List.Shortlex ((· < ·) : A → A → Prop)) :=
    List.Shortlex.wf wellFounded_lt
  obtain ⟨w, ⟨hw, vw⟩, small⟩ :=
    wf.has_min {v : List A | v ∈ M.accepts ∧ wordVal e v = g} (surj g)
  refine ⟨w, ⟨hw, ?_⟩, vw⟩
  intro v hv eq
  exact fun h => small v ⟨hv, eq.trans vw⟩ (List.shortlex_def.mpr h)

lemma unique_normal (e : A → G) (M : DFA A σ) :
    Set.InjOn (wordVal e) (normal e M : Set (List A)) := by
  intro u hu v hv eq
  have h₁ := hu.2 v hv.1 eq.symm
  have h₂ := hv.2 u hu.1 eq
  unfold earlier at h₁ h₂
  have h : u.length = v.length := by omega
  exact le_antisymm (le_of_not_gt fun t => h₁ (.inr ⟨h.symm, t⟩))
    (le_of_not_gt fun t => h₂ (.inr ⟨h, t⟩))

/-- Each comparison records whether the second prefix has ended, and how it
compares with the first prefix if the lengths coincide. -/
def profile (e : A → G) (M : DFA A σ) (k : ℕ) (u : List A) (s : σ)
    (d : {g : G // WordDistLE e k 1 g}) (short less same : Prop) : Prop :=
  ∃ v : List A, v.length ≤ u.length ∧ M.eval v = s ∧
    (wordVal e u)⁻¹ * wordVal e v = d.val ∧
    (v.length < u.length ↔ short) ∧ (v < u ↔ less) ∧ (v = u ↔ same)

lemma profile_range [Fintype A] [Fintype σ] (e : A → G) (M : DFA A σ) (k : ℕ) :
    (Set.range (fun u => (M.eval u, profile e M k u))).Finite := by
  classical
  let _ : Fintype {g : G // WordDistLE e k 1 g} := (finite_ball e k).fintype
  exact Set.finite_univ.subset (Set.subset_univ _)

lemma transfer_order {u v u' v' x y : List A}
    (hv : v.length ≤ u.length) (hv' : v'.length ≤ u'.length)
    (hs : v'.length < u'.length ↔ v.length < u.length)
    (hl : v' < u' ↔ v < u) (he : v' = u' ↔ v = u)
    (hy : v.length < u.length → y = []) (h : earlier (v ++ y) (u ++ x)) :
    earlier (v' ++ y) (u' ++ x) := by
  unfold earlier at h ⊢
  simp only [List.length_append] at h ⊢
  by_cases b : v.length < u.length
  · have := hs.mpr b
    rw [hy b]
    left
    simp only [List.length_nil]
    omega
  · have b' := mt hs.mp b
    have e₁ : v.length = u.length := by omega
    have e₂ : v'.length = u'.length := by omega
    rcases h with h | ⟨len, cmp⟩
    · left
      omega
    · right
      refine ⟨by omega, (lex_split e₂ x y).mpr ?_⟩
      rw [hl, he]
      exact (lex_split e₁ x y).mp cmp

/-- Prefixes of representatives of adjacent elements stay a bounded distance apart. -/
def Fellow (e : A → G) (M : DFA A σ) (k : ℕ) : Prop :=
  ∀ u ∈ M.accepts, ∀ v ∈ M.accepts, WordDistLE e 1 (wordVal e u) (wordVal e v) →
    ∀ t, WordDistLE e k (wordVal e (u.take t)) (wordVal e (v.take t))

omit [LinearOrder A] in
lemma transfer_accept {M : DFA A σ} {u u' x : List A} (eq : M.eval u = M.eval u')
    (h : u ++ x ∈ M.accepts) : u' ++ x ∈ M.accepts := by
  rw [DFA.mem_accepts, eval_append, eq] at h
  rwa [DFA.mem_accepts, eval_append]

/-- Transfer a competing word at the cut between the prefix and the suffix.
A shorter competitor may have finished before the cut. In that case the
transferred prefix is already an entire word. -/
lemma transfer_normal {e : A → G} {M : DFA A σ} {k : ℕ} (h : Fellow e M k)
    {u u' x : List A} (eq : M.eval u = M.eval u') (hp : profile e M k u = profile e M k u')
    (hu : u ++ x ∈ normal e M) : u' ++ x ∈ normal e M := by
  have hu' := transfer_accept eq hu.1
  refine ⟨hu', ?_⟩
  intro z hz ev cmp
  let v := z.take u'.length
  let y := z.drop u'.length
  have hv : v.length ≤ u'.length := by simp [v]
  have hxy : v ++ y = z := List.take_append_drop _ _
  have hprefix : WordDistLE e k (wordVal e u') (wordVal e v) := by
    have hdist : WordDistLE e 1 (wordVal e (u' ++ x)) (wordVal e z) :=
      ⟨[], by simp, by simp, by simp [ev]⟩
    have hh := h _ hu' _ hz hdist u'.length
    simpa [List.take_append, v] using hh
  let d : {g : G // WordDistLE e k 1 g} := ⟨_, displacement hprefix⟩
  have hex : profile e M k u (M.eval v) d (v.length < u'.length) (v < u') (v = u') := by
    rw [hp]
    exact ⟨v, hv, rfl, rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  obtain ⟨w, hw, st, val, hs, hl, he⟩ := hex
  have hy : v.length < u'.length → y = [] := by
    simp only [v, List.length_take]
    intro hlt
    exact List.drop_eq_nil_of_le (by omega)
  rw [← hxy] at hz ev cmp
  refine hu.2 (w ++ y) (transfer_accept st.symm hz) ?_ (transfer_order hv hw hs hl he hy cmp)
  rw [val_append, val_append] at ev ⊢
  change (wordVal e u)⁻¹ * wordVal e w = (wordVal e u')⁻¹ * wordVal e v at val
  rw [inv_mul_eq_iff_eq_mul.mp val, mul_assoc, mul_assoc, ev, inv_mul_cancel_left]

/-- Words with the same state and comparison profile have the same left quotient. -/
lemma regular_normal [Fintype A] [Fintype σ] {e : A → G} {M : DFA A σ} {k : ℕ}
    (h : Fellow e M k) : (normal e M).IsRegular := by
  let key := fun u => (M.eval u, profile e M k u)
  have fact : Function.FactorsThrough (normal e M).leftQuotient key := by
    intro u v huv
    obtain ⟨eq, hp⟩ := Prod.mk.inj huv
    ext x
    simp only [Language.mem_leftQuotient]
    exact ⟨transfer_normal h eq hp, transfer_normal h eq.symm hp.symm⟩
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff _).mp fact
  apply Language.isRegular_iff_finite_range_leftQuotient.mpr
  rw [hf, Set.range_comp]
  exact (profile_range e M k).image f

end Order

/-- An accepted word cannot repeat both a state and a group element along its path.
Indeed one could splice the beginning at one position to the end at the other. -/
lemma no_repeat {e : A → G} {M : DFA A σ}
    (uniq : Set.InjOn (wordVal e) M.accepts) {v : List A} (hv : v ∈ M.accepts)
    {i j : ℕ} (hi : i ≤ v.length) (hj : j ≤ v.length)
    (st : M.eval (v.take i) = M.eval (v.take j))
    (eq : wordVal e (v.take i) = wordVal e (v.take j)) : i = j := by
  have ha : v.take i ++ v.drop j ∈ M.accepts :=
    transfer_accept st.symm (by rwa [List.take_append_drop])
  have he : wordVal e (v.take i ++ v.drop j) = wordVal e v := by
    rw [val_append, eq, ← val_append, List.take_append_drop]
  have len := congrArg List.length (uniq ha hv he)
  rw [List.length_append, List.length_take, List.length_drop, min_eq_left hi] at len
  omega

/-- Past the end of the first word, the second path stays in a fixed finite ball.
The pair of its state and its displacement thus bounds the remaining length. -/
lemma adjacent_bound [Fintype A] [Fintype σ] {e : A → G} {M : DFA A σ} {k : ℕ}
    (uniq : Set.InjOn (wordVal e) M.accepts) (h : Fellow e M k) :
    ∃ D : ℕ, ∀ u ∈ M.accepts, ∀ v ∈ M.accepts,
      WordDistLE e 1 (wordVal e u) (wordVal e v) → v.length ≤ u.length + D := by
  classical
  let B := {g : G // WordDistLE e k 1 g}
  let _ : Fintype B := (finite_ball e k).fintype
  refine ⟨Fintype.card (σ × B), ?_⟩
  intro u hu v hv adj
  let pos (i : Fin (v.length - u.length)) := u.length + i.val
  have bound (i : Fin (v.length - u.length)) : pos i ≤ v.length := by
    unfold pos
    omega
  have hd (i : Fin (v.length - u.length)) :
      WordDistLE e k 1 ((wordVal e u)⁻¹ * wordVal e (v.take (pos i))) := by
    have here := h u hu v hv adj (pos i)
    rw [List.take_of_length_le (show u.length ≤ pos i from Nat.le_add_right _ _)] at here
    exact displacement here
  let visit : Fin (v.length - u.length) → σ × B := fun i =>
    (M.eval (v.take (pos i)), ⟨_, hd i⟩)
  have injective : Function.Injective visit := by
    intro i j same
    have state : M.eval (v.take (pos i)) = M.eval (v.take (pos j)) := congrArg Prod.fst same
    have value : (wordVal e u)⁻¹ * wordVal e (v.take (pos i)) =
        (wordVal e u)⁻¹ * wordVal e (v.take (pos j)) :=
      congrArg (fun x : σ × B => x.2.val) same
    have he := no_repeat uniq hv (bound i) (bound j) state (mul_left_cancel value)
    exact Fin.ext (Nat.add_left_cancel he)
  have hc := Fintype.card_le_of_injective visit injective
  rw [Fintype.card_fin] at hc
  omega

/-- A path of s generator steps increases representative length by at most sD. -/
lemma along_path {e : A → G} {M : DFA A σ} {D : ℕ}
    (surj : ∀ g : G, ∃ w ∈ M.accepts, wordVal e w = g)
    (bound : ∀ u ∈ M.accepts, ∀ v ∈ M.accepts,
      WordDistLE e 1 (wordVal e u) (wordVal e v) → v.length ≤ u.length + D)
    (u : List A) (hu : u ∈ M.accepts) (l : List G)
    (hl : ∀ a ∈ l, a ∈ Set.range e ∨ a⁻¹ ∈ Set.range e) :
    ∃ w ∈ M.accepts, wordVal e w = wordVal e u * l.prod ∧
      w.length ≤ u.length + l.length * D := by
  induction l generalizing u with
  | nil => exact ⟨u, hu, by simp⟩
  | cons a l ih =>
    obtain ⟨v, hv, va⟩ := surj (wordVal e u * a)
    have adj : WordDistLE e 1 (wordVal e u) (wordVal e v) := by
      refine ⟨[a], by simp, ?_, by simp [va]⟩
      simpa using hl a (by simp)
    have hvlen := bound u hu v hv adj
    obtain ⟨w, hw, vw, hwlen⟩ := ih v hv (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact ⟨w, hw, by rw [vw, va, mul_assoc, List.prod_cons],
      by rw [List.length_cons, Nat.succ_mul]; omega⟩

/-- The normal language is still a fellow traveller language, since it is a sublanguage. -/
lemma efficient_representatives (G : Type) [Group G] (h : IsAutomatic G) :
    ∃ (A σ : Type) (_ : Fintype A) (_ : Fintype σ) (e : A → G) (M : DFA A σ),
      (∀ g : G, ∃ r, WordDistLE e r 1 g) ∧ Set.InjOn (wordVal e) M.accepts ∧
      ∃ C : ℕ, ∀ r g, WordDistLE e r 1 g →
        ∃ w ∈ M.accepts, wordVal e w = g ∧ w.length ≤ C * (r + 1) := by
  classical
  obtain ⟨A, fa, e, L, k, ⟨σ, fs, M, rfl⟩, cover, fellow⟩ := h
  let _ : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  have hreg := regular_normal (e := e) (M := M) (k := k) fellow
  obtain ⟨τ, ft, N, lang⟩ := hreg
  have unique : Set.InjOn (wordVal e) N.accepts := by
    rw [lang]
    exact unique_normal e M
  have onto : ∀ g : G, ∃ w ∈ N.accepts, wordVal e w = g := by
    rw [lang]
    exact exists_normal cover
  have travel : Fellow e N k := by
    unfold Fellow
    rw [lang]
    exact fun u hu v hv => fellow u hu.1 v hv.1
  refine ⟨A, τ, fa, ft, e, N, ?_, unique, ?_⟩
  · intro g
    obtain ⟨v, _, rfl⟩ := cover g
    exact ⟨_, generate e v⟩
  obtain ⟨D, step⟩ := adjacent_bound unique travel
  obtain ⟨u, hu, vu⟩ := onto 1
  refine ⟨u.length + D, ?_⟩
  rintro r g ⟨l, len, letters, rfl⟩
  obtain ⟨w, hw, vw, bound⟩ := along_path onto step u hu l letters
  refine ⟨w, hw, by rw [vw, vu], bound.trans ?_⟩
  have hmul := Nat.mul_le_mul_left D len
  rw [Nat.mul_comm l.length, Nat.mul_add, Nat.add_mul, Nat.mul_one]
  omega

end NormalLanguage

theorem OMA.solution : OMA.R_mo_393590_R1.H1 :=
  NormalLanguage.efficient_representatives
