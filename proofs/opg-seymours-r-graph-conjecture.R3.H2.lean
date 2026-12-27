import OMAReductions.R_opg_seymours_r_graph_conjecture_R3

-- Step opg-seymours-r-graph-conjecture.R3.H2: hypothesis H2 of reduction opg-seymours-r-graph-conjecture.R3
-- Credit: @mattdax

/-!
# Edge colouring with one extra colour for Seymour's r-graphs

Source: https://www.openproblemgarden.org/op/seymours_r_graph_conjecture
Statement by @lzvxck, nonbipartite case R3.H2 by @bigdegenenergy (PR #250152).
Chen, Jing and Zang, https://arxiv.org/pdf/1901.10316v2, Theorems 1.1 and 1.2.

We combine the accepted Goldberg–Seymour critical edge and counting proofs
with the endpoint count of the Seymour R1 reduction (PR #9951), also used
in Seymour R2 (PR #176848). The odd cut bound gives at most r times half
the vertex count rounded down in every induced subgraph. An obstruction
at r + 1 colours would exceed even this bound on its own vertex set.
The final argument handles every r, including the nonbipartite case.
-/

-- Credit: @wispiANt (reduction and critical-edge lemmas, PR #50422)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/50422#reductions/opg-goldbergs-conjecture.R1.lean (via LTS Wiki)
-- Reduction opg-goldbergs-conjecture.R1 of Goldberg's conjecture (the Goldberg-Seymour theorem).
-- Source: G. Chen, G. Jing, W. Zang, Proof of the Goldberg-Seymour Conjecture on Edge-Colorings
-- of Multigraphs, arXiv:1901.10316 (https://arxiv.org/abs/1901.10316), together with the
-- standard counting lemma of M. Stiebitz, D. Scheide, B. Toft, L. Favrholdt, Graph Edge
-- Coloring: Vizing's Theorem and Goldberg's Conjecture (Wiley 2012), Theorem 1.4.
--
-- Conventions. A multigraph is (V, E, ends) as in the statement. For a set F of edges, an edge
-- e in F and a colouring psi of F - e with k colours, a colour is PRESENT at a vertex u when
-- some edge of F - e at u has that colour (otherwise it is missing at u). A vertex set U is
--   elementary       when no colour is missing at two distinct vertices of U,
--   closed           when the colour of every boundary edge of U is present at every vertex of U,
--   strongly closed  when moreover distinct boundary edges of U have distinct colours.
--
-- H1 (Chen-Jing-Zang, the step proving their Theorem 2.1 from Theorem 3.10 (i) and
--   Corollary 3.11, arXiv v2 p.19-20): if F is k-critical (not k-edge-colourable, but F - d is
--   for every d in F) with k >= Delta + 1, then for every e in F some k-colouring of F - e has
--   an elementary, strongly closed vertex set U containing the ends of e. In the paper U is the
--   vertex set of a maximal extended Tashkinov tree of the k-triple (G, e, phi); the base case
--   is Tashkinov's theorem (their Theorem 2.7).
-- H2 (Chen-Jing-Zang Theorem 2.2, (iv) implies (i), which is Stiebitz et al. Theorem 1.4, in
--   its counting form): such a set U spans more than k * floor(|U| / 2) edges of F. Each colour
--   class is a matching on U that misses at most one vertex of U or leaves U by exactly one
--   edge, so |U| is odd and every colour has (|U| - 1) / 2 edges inside U; the uncoloured edge
--   e is one more.
-- The critical-edge argument below (the reduction to critical multigraphs of their Section 2.2): a minimal
--   set of edges that is not k-edge-colourable is k-critical, so H1 and H2 give a vertex set
--   violating the density hypothesis of the statement.

namespace OMA.GoldbergOdd

/-- Chen-Jing-Zang: a k-critical edge set with `k ≥ Δ + 1` has, for each of its edges `e`, a
colouring of `F - e` with an elementary, strongly closed vertex set containing the ends of `e`. -/
def CriticalExtension : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ,
    (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
    ∀ (F : Finset E) (e : E), e ∈ F →
    (¬ ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) →
    (∀ d ∈ F, ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ d → b ≠ d → a ≠ b →
      (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) →
    ∃ (U : Finset V) (ψ : E → Fin k),
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ v, v ∈ ends a ∧ v ∈ ends b) → ψ a ≠ ψ b) ∧
      (∀ v ∈ ends e, v ∈ U) ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ α : Fin k,
        (∃ a ∈ F, a ≠ e ∧ u ∈ ends a ∧ ψ a = α) ∨ (∃ a ∈ F, a ≠ e ∧ v ∈ ends a ∧ ψ a = α)) ∧
      (∀ a ∈ F, a ≠ e → (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        ∀ u ∈ U, ∃ b ∈ F, b ≠ e ∧ u ∈ ends b ∧ ψ b = ψ a) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        (∃ u ∈ U, u ∈ ends b) → (∃ w, w ∉ U ∧ w ∈ ends b) → ψ a ≠ ψ b)

/-- Every edge set that is not `k`-edge-colourable contains a `k`-critical one. -/
lemma exists_critical {V E : Type} (ends : E → Sym2 V) (k : ℕ) (hk : 0 < k)
    (hno : ¬ ∃ c : E → Fin k, ∀ a b : E, a ≠ b → (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b)
    [Fintype E] :
    ∃ (F : Finset E) (e : E), e ∈ F ∧
      (¬ ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
        (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) ∧
      (∀ d ∈ F, ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ d → b ≠ d → a ≠ b →
        (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) := by
  classical
  have huniv : ¬ ∃ c : E → Fin k, ∀ a ∈ (Finset.univ : Finset E), ∀ b ∈ (Finset.univ : Finset E),
      a ≠ b → (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b := fun ⟨c, hc⟩ =>
    hno ⟨c, fun a b hab h => hc a (Finset.mem_univ _) b (Finset.mem_univ _) hab h⟩
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun F : Finset E => ¬ ∃ c : E → Fin k, ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
      (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  have hFn := (Finset.mem_filter.mp hF).2
  have hne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hFn ⟨fun _ => ⟨0, hk⟩, by simp [h]⟩
  obtain ⟨e, he⟩ := hne
  refine ⟨F, e, he, hFn, ?_⟩
  intro d hd
  by_contra hcon
  have hnot : ¬ ∃ c : E → Fin k, ∀ a ∈ F.erase d, ∀ b ∈ F.erase d, a ≠ b →
      (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b := by
    rintro ⟨c, hc⟩
    exact hcon ⟨c, fun a ha b hb had hbd hab h =>
      hc a (Finset.mem_erase.mpr ⟨had, ha⟩) b (Finset.mem_erase.mpr ⟨hbd, hb⟩) hab h⟩
  have h1 := hmin (F.erase d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  have h2 := Finset.card_erase_lt_of_mem hd
  omega

/-- A vertex set containing both ends of a non-loop edge has at least two vertices. -/
lemma two_le_card {V : Type} (z : Sym2 V) (hz : ¬ z.IsDiag) (U : Finset V)
    (hU : ∀ v ∈ z, v ∈ U) : 2 ≤ U.card := by
  induction z using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := fun h => hz (Sym2.mk_isDiag_iff.mpr h)
    exact Finset.one_lt_card.mpr ⟨x, hU x (Sym2.mem_mk_left x y), y, hU y (Sym2.mem_mk_right x y), hxy⟩

end OMA.GoldbergOdd

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379715#proofs/opg-goldbergs-conjecture.R1.H1.lean (via LTS Wiki)
-- Credit: @longvvy

/-!
# Elementary strongly closed sets in critical multigraphs

This is the structural step of Goldberg–Seymour, as formulated in
Chen, Jing and Zang, arXiv:1901.10316. The use of levels, reserved pairs
and exterior interchanges follows Guangming Jing, *On Edge Coloring of
Multigraphs*, arXiv:2308.15588v7, §§3–5.

## Guide to the proof

* A colouring consists of one involution per colour. Fixed points are
  missing incidences. A two-colour component is studied by counting its
  ports. This works in the presence of parallel edges.
* `Phase.elementary` proves the augmentation lemma by induction on the
  size below a path suffix and then on the size of the whole tree. The
  colours in a reserved pair are released together with their owner.
* `Race.step` pushes a pair of separated terminals past a strictly longer
  retained prefix. Finiteness rules out this configuration. This gives
  both uniqueness of exits and a way to choose an exit that survives the
  interchanges used at the next stage.
* `Plan.finish` refreshes blocked pairs until closure. `Stage.Ok.complete`
  then incorporates all exterior ears of the current connecting colour.
  The choice of exit is extremal over the stable colourings, as formalized
  in `Shield` and `Stage.Ok.localize`.
* `Firm.extend` increases the vertex count whenever a boundary colour
  repeats. The maximal stage in `play` is therefore strongly closed.
  `transfer` realizes the involutions by actual edge colourings of the
  critical edge set with the specified edge removed.

## Matchings

The board records the endpoints of the uncoloured edge, the available
colourings and their closure under consistent local permutations.
-/

namespace OMA.GS
open Set Classical
noncomputable section

structure Board where
  V : Type
  C : Type
  fv : Finite V
  fc : Finite C
  l : V
  r : V
  ne : l ≠ r
  ok : (C → V → V) → Prop
  inv : ∀ {p}, ok p → ∀ a x, p a (p a x) = x
  gap : ∀ {p}, ok p → ∀ x, ∃ a, p a x = x
  spare : ∀ {p}, ok p → ∀ x ∈ ({l,r} : Set V), ∀ a, ∃ b, b ≠ a ∧ p b x = x
  sep : ∀ {p}, ok p → ∀ a, p a l = l → p a r ≠ r
  change : ∀ {p}, ok p → ∀ σ : V → Equiv.Perm C, (∀ a x, σ (p a x) a = σ x a) →
    ok (fun a x => p ((σ x).symm a) x)

instance (G : Board) : Finite G.V := G.fv
instance (G : Board) : Finite G.C := G.fc

def Board.R (G : Board) : Set G.V := {G.l,G.r}

structure Col (G : Board) where
  f : G.C → G.V → G.V
  good : G.ok f

instance (G : Board) : CoeFun (Col G) (fun _ => G.C → G.V → G.V) := ⟨Col.f⟩

section ColouringTheory

variable {G : Board} {p q r : Col G} {a b d g t c : G.C} {x y z u v w : G.V}
  {S T U W X Y Z A B : Set G.V} {D H I : Set G.C}

lemma Board.lR (G : Board) : G.l ∈ G.R := Or.inl rfl
lemma Board.rR (G : Board) : G.r ∈ G.R := Or.inr rfl
lemma Board.rc (G : Board) : G.R.ncard = 2 := ncard_pair G.ne

@[simp] lemma Col.inv (p : Col G) (a : G.C) (x : G.V) : p a (p a x) = x := G.inv p.good a x
lemma Col.inj (p : Col G) (a : G.C) : Function.Injective (p a) :=
  Function.Involutive.injective (p.inv a)
lemma Col.rev (h : p a x = y) : p a y = x := h ▸ p.inv a x
lemma Col.gap (p : Col G) (x : G.V) : ∃ a, p a x = x := G.gap p.good x
lemma Col.spare (p : Col G) (hx : x ∈ G.R) (a : G.C) : ∃ b, b ≠ a ∧ p b x = x :=
  G.spare p.good x hx a

def Col.M (p : Col G) (S : Set G.V) : Set G.C := {a | ∃ x ∈ S, p a x = x}
def Col.El (p : Col G) (S : Set G.V) :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a⦄, p a x = x → p a y = y → x = y
def Col.Cl (p : Col G) (S : Set G.V) (a : G.C) := ∀ ⦃x⦄, x ∈ S → p a x ∈ S
def Col.Closed (p : Col G) (S : Set G.V) := ∀ ⦃a⦄, a ∈ p.M S → p.Cl S a
def Col.Strong (p : Col G) (S : Set G.V) :=
  ∀ ⦃a x y⦄, x ∈ S → y ∈ S → p a x ∉ S → p a y ∉ S → x = y

lemma Col.mm (p : Col G) (h : S ⊆ T) : p.M S ⊆ p.M T :=
  fun _ ⟨x,hx,e⟩ => ⟨x,h hx,e⟩
lemma Col.El.sub (h : p.El T) (s : S ⊆ T) : p.El S :=
  fun _ hx _ hy => h (s hx) (s hy)
lemma Col.El.fresh (h : p.El T) (s : S ⊆ T) (hx : x ∈ T) (ho : x ∉ S)
    (e : p a x = x) : a ∉ p.M S := fun ⟨_,hy,f⟩ => ho (h (s hy) hx f e ▸ hy)
lemma Col.er (p : Col G) : p.El G.R := by
  rintro x (rfl|hx) y (rfl|hy) a e f
  · rfl
  · exact (G.sep p.good a e ((show y = G.r from hy) ▸ f)).elim
  · exact (G.sep p.good a f ((show x = G.r from hx) ▸ e)).elim
  · exact (show x = G.r from hx).trans (show y = G.r from hy).symm
lemma Col.Cl.mem (h : p.Cl S a) : p a x ∈ S ↔ x ∈ S :=
  ⟨fun e => p.inv a x ▸ h e, fun e => h e⟩
lemma Col.Cl.compl (h : p.Cl S a) : p.Cl Sᶜ a := fun _ hx => mt h.mem.mp hx

def Same (p q : Col G) (S : Set G.V) := ∀ ⦃x⦄, x ∈ S → ∀ a, q a x = p a x
def Gaps (p q : Col G) (S : Set G.V) := ∀ ⦃x⦄, x ∈ S → ∀ a, q a x = x ↔ p a x = x
structure Fix (p q : Col G) (S : Set G.V) (D : Set G.C) : Prop where
  gaps : Gaps p q S
  eq : ∀ ⦃x⦄, x ∈ S → ∀ ⦃a⦄, a ∈ p.M S ∪ D → q a x = p a x

lemma Same.sub (h : Same p q T) (s : S ⊆ T) : Same p q S := fun _ hx => h (s hx)
lemma Same.gaps (h : Same p q S) : Gaps p q S := fun _ hx a => by rw [h hx a]
lemma Same.fix (h : Same p q S) : Fix p q S D := ⟨h.gaps, fun _ hx _ _ => h hx _⟩
lemma Gaps.me (h : Gaps p q S) : q.M S = p.M S := by
  ext a
  exact ⟨fun ⟨x,hx,e⟩ => ⟨x,hx,(h hx a).mp e⟩, fun ⟨x,hx,e⟩ => ⟨x,hx,(h hx a).mpr e⟩⟩
lemma Gaps.sub (h : Gaps p q T) (s : S ⊆ T) : Gaps p q S := fun _ hx => h (s hx)
lemma Gaps.el (h : Gaps p q S) (e : p.El S) : q.El S :=
  fun _ hx _ hy _ f f' => e hx hy ((h hx _).mp f) ((h hy _).mp f')
lemma Fix.refl (p : Col G) (S : Set G.V) (D : Set G.C) : Fix p p S D :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩
lemma Fix.trans (h : Fix p q S D) (k : Fix q r S D) : Fix p r S D :=
  ⟨fun _ hx a => (k.gaps hx a).trans (h.gaps hx a),
    fun _ hx _ ha => (k.eq hx (by rwa [h.gaps.me])).trans (h.eq hx ha)⟩
lemma Fix.sub (h : Fix p q T H) (s : S ⊆ T) (d : D ⊆ p.M T ∪ H) : Fix p q S D :=
  ⟨h.gaps.sub s, fun _ hx _ ha => h.eq (s hx) (ha.elim (fun e => Or.inl (p.mm s e)) (fun e => d e))⟩
lemma Fix.cl (h : Fix p q S D) (ha : a ∈ p.M S ∪ D) (c : p.Cl S a) : q.Cl S a :=
  fun _ hx => (h.eq hx ha).symm ▸ c hx
lemma Fix.closed (h : Fix p q S D) (c : p.Closed S) : q.Closed S := by
  intro a ha
  rw [h.gaps.me] at ha
  exact h.cl (Or.inl ha) (c ha)

def Col.Block (p : Col G) (a b : G.C) (X : Set G.V) := p.Cl X a ∧ p.Cl X b

structure Swap (p q : Col G) (a b : G.C) (X : Set G.V) : Prop where
  block : p.Block a b X
  left : ∀ ⦃x⦄, x ∈ X → q a x = p b x
  right : ∀ ⦃x⦄, x ∈ X → q b x = p a x
  out : Same p q Xᶜ
  diff : ∀ ⦃c⦄, c ≠ a → c ≠ b → ∀ x, q c x = p c x

lemma Col.Block.flip (h : p.Block a b X) : p.Block b a X := h.symm
lemma Col.Block.compl (h : p.Block a b X) : p.Block a b Xᶜ := ⟨h.1.compl,h.2.compl⟩
lemma Col.Block.swap (h : p.Block a b X) : ∃ q, Swap p q a b X := by
  let σ (x : G.V) : Equiv.Perm G.C := if x ∈ X then Equiv.swap a b else Equiv.refl _
  have ok : ∀ c x, σ (p c x) c = σ x c := by
    intro c x
    by_cases ha : c = a
    · subst c
      simp only [σ, h.1.mem]
    by_cases hb : c = b
    · subst c
      simp only [σ, h.2.mem]
    simp [σ, apply_ite (fun f : Equiv.Perm G.C => f c),
      Equiv.swap_apply_of_ne_of_ne ha hb]
  refine ⟨⟨_, G.change p.good σ ok⟩, h, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [σ, hx]
  · intro x hx
    simp [σ, hx]
  · intro x hx c
    simp [σ, show x ∉ X from hx]
  · intro c ha hb x
    by_cases hx : x ∈ X <;> simp [σ, hx, Equiv.swap_apply_of_ne_of_ne ha hb]

lemma Swap.flip (h : Swap p q a b X) : Swap p q b a X :=
  ⟨h.block.flip,h.right,h.left,h.out,fun _ a b => h.diff b a⟩
lemma Swap.symm (h : Swap p q a b X) : Swap q p a b X := by
  refine ⟨⟨?_,?_⟩, fun _ hx => (h.right hx).symm, fun _ hx => (h.left hx).symm,
    fun _ hx c => (h.out hx c).symm, fun _ ha hb x => (h.diff ha hb x).symm⟩
  · intro x hx
    rw [h.left hx]
    exact h.block.2 hx
  · intro x hx
    rw [h.right hx]
    exact h.block.1 hx

lemma Swap.or (h : Swap p q a b X) (c : G.C) (x : G.V) :
    q c x = p c x ∨ (c = a ∧ q c x = p b x) ∨ (c = b ∧ q c x = p a x) := by
  by_cases hx : x ∈ X
  · by_cases ha : c = a
    · subst c
      exact .inr (.inl ⟨rfl,h.left hx⟩)
    by_cases hb : c = b
    · subst c
      exact .inr (.inr ⟨rfl,h.right hx⟩)
    exact .inl (h.diff ha hb x)
  exact .inl (h.out hx c)

lemma Swap.keep (h : Swap p q a b X) (s : S ⊆ Xᶜ) : Same p q S := h.out.sub s
lemma Swap.keepGaps (h : Swap p q a b X)
    (s : ∀ ⦃x⦄, x ∈ S → x ∈ X → p a x ≠ x ∧ p b x ≠ x) : Gaps p q S := by
  intro x hx c
  by_cases e : x ∈ X
  · obtain ⟨f,g⟩ := s hx e
    rcases h.or c x with H|⟨rfl,H⟩|⟨rfl,H⟩ <;> simp [H,f,g]
  rw [h.out e c]

/-! ## Ports of two-colour components

In a vertex set a missing incidence and a half-edge going out each count as
one port. The total for two colours is even, and at most two on a connected
set. Edges of different colours between the same vertices count separately.
-/

def Col.port (p : Col G) (a : G.C) (S : Set G.V) : Set G.V :=
  {x | x ∈ S ∧ (p a x = x ∨ p a x ∉ S)}

lemma Col.even (p : Col G) (a : G.C) (S : Set G.V) (hc : p.Cl S a)
    (hn : ∀ x ∈ S, p a x ≠ x) : Even S.ncard := by
  induction n : S.ncard using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases e : S.Nonempty
    · obtain ⟨x,hx⟩ := e
      have hy := hc hx
      have hxy := (hn x hx).symm
      have sub : {x,p a x} ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
      have count := ncard_sdiff_add_ncard_of_subset sub
      rw [ncard_pair hxy] at count
      suffices Even (S \ {x,p a x}).ncard by
        rw [← n, ← count]
        exact this.add (by decide)
      refine ih _ ?_ _ ?_ ?_ rfl
      · omega
      · rintro z ⟨hz,h⟩
        refine ⟨hc hz, ?_⟩
        rintro (e|e)
        · exact h (.inr (Col.rev e).symm)
        · exact h (.inl (p.inj a e))
      · exact fun z hz => hn z hz.1
    · rw [not_nonempty_iff_eq_empty.mp e, ncard_empty] at n
      exact n ▸ Even.zero

lemma Col.parity (p : Col G) (a : G.C) (S : Set G.V) :
    ∃ m, S.ncard = (p.port a S).ncard + (m + m) := by
  have sub : p.port a S ⊆ S := fun _ h => h.1
  have h (x) (hx : x ∈ S \ p.port a S) : p a x ≠ x ∧ p a x ∈ S :=
    ⟨fun e => hx.2 ⟨hx.1,.inl e⟩, Classical.byContradiction fun hn => hx.2 ⟨hx.1,.inr hn⟩⟩
  have cl : p.Cl (S \ p.port a S) a := by
    intro x hx
    refine ⟨(h x hx).2, ?_⟩
    rintro ⟨_,f|f⟩
    · exact (h x hx).1 (p.inj a f)
    · exact f ((p.inv a x).symm ▸ hx.1)
  obtain ⟨m,hm⟩ := p.even a _ cl (fun x hx => (h x hx).1)
  exact ⟨m,by have := ncard_sdiff_add_ncard_of_subset sub; omega⟩

lemma Col.El.odd (e : p.El S) (ha : a ∈ p.M S) (c : p.Cl S a) : Odd S.ncard := by
  obtain ⟨x,hx,h⟩ := ha
  have eq : p.port a S = {x} :=
    Set.ext fun y => ⟨fun hy => e hy.1 hx (hy.2.resolve_right (not_not.mpr (c hy.1))) h,
      fun h' => (show y = x from h').symm ▸ (show x ∈ p.port a S from ⟨hx,.inl h⟩)⟩
  obtain ⟨m,hm⟩ := p.parity a S
  rw [eq,ncard_singleton] at hm
  exact ⟨m, by omega⟩

lemma Col.port_add (p : Col G) (a : G.C) (x : G.V) (S : Set G.V) :
    (p.port a (insert x S)).ncard ≤ (p.port a S).ncard + 1 := by
  apply le_trans _ (ncard_insert_le x _)
  refine ncard_le_ncard ?_
  rintro y ⟨e|e,h⟩
  · exact .inl e
  exact .inr ⟨e,h.imp_right fun hn hs => hn (.inr hs)⟩

lemma Col.port_del (p : Col G) (a : G.C) (ho : x ∉ S) (hi : p a x ∈ S) :
    (p.port a (insert x S)).ncard < (p.port a S).ncard := by
  have ne : p a x ≠ x := fun e => ho (e ▸ hi)
  refine ncard_lt_ncard ?_
  constructor
  · rintro y ⟨rfl|e,h⟩
    · exact (h.elim ne (fun hn => hn (.inr hi))).elim
    exact ⟨e,h.imp_right fun hn hs => hn (.inr hs)⟩
  · intro sub
    have hh := sub (show p a x ∈ p.port a S from ⟨hi,.inr (by simpa using ho)⟩)
    have H := hh.2
    rw [p.inv] at H
    exact H.elim ne.symm (fun hn => hn (mem_insert _ _))

def Col.Adj (p : Col G) (a b : G.C) (x y : G.V) := p a x = y ∨ p b x = y
lemma Col.Adj.symm (h : p.Adj a b x y) : p.Adj a b y x := h.imp Col.rev Col.rev
lemma Col.Adj.flip (h : p.Adj a b x y) : p.Adj b a x y := Or.symm h

def Col.Conn (p : Col G) (a b : G.C) (X : Set G.V) :=
  ∀ ⦃S : Set G.V⦄, S.Nonempty → S ⊆ X →
    (∀ ⦃x y⦄, x ∈ S → y ∈ X → p.Adj a b x y → y ∈ S) → X ⊆ S

lemma Col.Conn.bound (h : p.Conn a b X) (hne : X.Nonempty) :
    (p.port a X).ncard + (p.port b X).ncard ≤ 2 := by
  let ok := fun U : Set G.V => U ⊆ X ∧ U.Nonempty ∧ (p.port a U).ncard + (p.port b U).ncard ≤ 2
  obtain ⟨x,hx⟩ := hne
  have small (c) : (p.port c {x}).ncard ≤ 1 :=
    (ncard_le_ncard (show p.port c {x} ⊆ {x} from fun _ h => h.1)).trans (ncard_singleton x).le
  obtain ⟨T,⟨sub,ne,hT⟩,maxT⟩ := exists_max_image {U | ok U} Set.ncard (toFinite _) (by
    exact ⟨{x}, singleton_subset_iff.mpr hx, singleton_nonempty _,
      add_le_add (small a) (small b)⟩)
  have eq : X = T := by
    refine Subset.antisymm (h ne sub ?_) sub
    intro z y hz hy adj
    by_contra ho
    apply (show T.ncard < (insert y T).ncard by rw [ncard_insert_of_notMem ho]; omega).not_ge
    apply maxT
    refine ⟨insert_subset hy sub, insert_nonempty _ _, ?_⟩
    rcases adj.symm with e|e
    · have := p.port_del a ho (e.symm ▸ hz)
      have := p.port_add b y T
      omega
    · have := p.port_del b ho (e.symm ▸ hz)
      have := p.port_add a y T
      omega
  exact eq.symm ▸ hT

lemma Col.Conn.count (h : p.Conn a b X) (hn : X.Nonempty) (hf : (p.port a X).Nonempty ∨
    (p.port b X).Nonempty) : (p.port a X).ncard + (p.port b X).ncard = 2 := by
  have := h.bound hn
  obtain ⟨i,hi⟩ := p.parity a X
  obtain ⟨j,hj⟩ := p.parity b X
  rcases hf with h|h <;> have := (ncard_pos (toFinite _)).mpr h <;> omega

/-! ## Chains and exterior components

An exterior component is a cell in the complement of a specified set.
Connectivity is expressed by closure under adjacent steps inside the cell.
This gives a convenient cut argument without choosing a traversal order.
-/

/-- Component off S. A chain is a component off the empty set. -/
structure Cell (p : Col G) (a b : G.C) (S X : Set G.V) : Prop where
  out : X ⊆ Sᶜ
  conn : p.Conn a b X
  shut : ∀ ⦃x y⦄, x ∈ X → p.Adj a b x y → y ∉ S → y ∈ X

abbrev Chain (p : Col G) (a b : G.C) := Cell p a b ∅
def EndAt (p : Col G) (a b : G.C) (z : G.V) := p a z = z ∨ p b z = z
def Path (p : Col G) (a b : G.C) (X : Set G.V) :=
  Chain p a b X ∧ ∃ z ∈ X, EndAt p a b z

lemma Col.Conn.spread (h : p.Conn a b X) (hx : x ∈ X) (hs : x ∈ S)
    (k : ∀ ⦃u v⦄, u ∈ X → u ∈ S → v ∈ X → p.Adj a b u v → v ∈ S) : X ⊆ S :=
  fun _ hz => (h (S := X ∩ S) ⟨x,hx,hs⟩ inter_subset_left
    (fun _ _ e f d => ⟨f,k e.1 e.2 f d⟩) hz).2

lemma Col.Conn.cut (h : p.Conn a b X) (hx : x ∈ X) (hs : x ∈ S)
    (hy : y ∈ X) (ho : y ∉ S) :
    ∃ u ∈ X, u ∈ S ∧ ∃ v ∈ X, v ∉ S ∧ p.Adj a b u v := by
  by_contra hn
  exact ho (h.spread hx hs (fun u v hu e hv f =>
    Classical.byContradiction fun he => hn ⟨u,hu,e,v,hv,he,f⟩) hy)

lemma Col.conn_cell (p : Col G) (a b : G.C) (ho : x ∉ S) : ∃ X, x ∈ X ∧ Cell p a b S X := by
  let ok (T : Set G.V) := x ∈ T ∧ ∀ ⦃u v⦄, u ∈ T → p.Adj a b u v → v ∉ S → v ∈ T
  let X := {z | ∀ T, ok T → z ∈ T}
  have init : x ∈ X := fun _ e => e.1
  have out : X ⊆ Sᶜ := fun _ e => e Sᶜ ⟨ho,fun _ _ _ _ hv => hv⟩
  refine ⟨X,init,out,?_,fun _ _ hu d hv T h => h.2 (hu T h) d hv⟩
  intro Y ne sub c
  by_cases hx : x ∈ Y
  · have hc : ok Y := ⟨hx,fun u v hu d hv => c hu (fun T k => k.2 (sub hu T k) d hv) d⟩
    exact fun _ h => h _ hc
  · have hc : ok (X \ Y) := by
      refine ⟨⟨init,hx⟩, ?_⟩
      intro u v hu d hv
      exact ⟨fun T k => k.2 (hu.1 T k) d hv, fun hy => hu.2 (c hy hu.1 d.symm)⟩
    obtain ⟨z,hz⟩ := ne
    exact ((sub hz _ hc).2 hz).elim

lemma Col.chain (p : Col G) (a b : G.C) (x : G.V) : ∃ X, x ∈ X ∧ Chain p a b X :=
  p.conn_cell a b (notMem_empty x)

lemma Col.Conn.into (h : p.Conn a b Y) (c : Cell p a b S X) (hy : y ∈ Y)
    (hx : y ∈ X) (o : Y ⊆ Sᶜ) : Y ⊆ X :=
  h.spread hy hx (fun _ _ _ e hv f => c.shut e f (o hv))

lemma Cell.unique (h : Cell p a b S X) (k : Cell p a b S Y) (hx : x ∈ X) (hy : x ∈ Y) :
    X = Y := Subset.antisymm (h.conn.into k hx hy h.out) (k.conn.into h hy hx k.out)

lemma Cell.flip (h : Cell p a b S X) : Cell p b a S X :=
  ⟨h.out,fun _ ne sub d => h.conn ne sub (fun _ _ hx hy e => d hx hy e.flip),
    fun _ _ hx e => h.shut hx e.flip⟩

lemma EndAt.flip (h : EndAt p a b z) : EndAt p b a z := Or.symm h

lemma Cell.block (h : Chain p a b X) : p.Block a b X :=
  ⟨fun _ hx => h.shut hx (.inl rfl) (notMem_empty _),
    fun _ hx => h.shut hx (.inr rfl) (notMem_empty _)⟩
lemma Path.flip (h : Path p a b X) : Path p b a X :=
  ⟨h.1.flip,by obtain ⟨x,hx,e⟩ := h.2; exact ⟨x,hx,e.flip⟩⟩

lemma Col.Conn.within (h : p.Conn a b X) (k : Chain p a b Y)
    (hx : x ∈ X) (hy : x ∈ Y) : X ⊆ Y :=
  h.into k hx hy (fun _ _ => notMem_empty _)

lemma Col.Conn.block (h : p.Conn a b X) (k : p.Block a b Y)
    (hx : x ∈ X) (hy : x ∈ Y) : X ⊆ Y := by
  refine h.spread hx hy ?_
  rintro _ _ _ e _ (rfl|rfl)
  · exact k.1 e
  · exact k.2 e

lemma Cell.copy (h : Cell p a b S X)
    (k : ∀ ⦃x⦄, x ∈ X → ∀ y, p.Adj a b x y ↔ q.Adj c d x y) : Cell q c d S X :=
  ⟨h.out, fun _ ne sub f => h.conn ne sub (fun _ _ hx hy e => f hx hy ((k (sub hx) _).mp e)),
    fun _ _ hx e => h.shut hx ((k hx _).mpr e)⟩

lemma Swap.chain (h : Swap p q a b X) (k : Chain p a b X) : Chain q a b X := by
  refine k.copy ?_
  intro x hx y
  simp only [Col.Adj,h.left hx,h.right hx,or_comm]

def Col.slots (p : Col G) (a b : G.C) (X : Set G.V) : Set (G.V ⊕ G.V) :=
  Sum.inl '' p.port a X ∪ Sum.inr '' p.port b X

lemma Col.slots_card (p : Col G) (a b : G.C) (X : Set G.V) :
    (p.slots a b X).ncard = (p.port a X).ncard + (p.port b X).ncard := by
  unfold slots
  rw [ncard_union_eq, InjOn.ncard_image Sum.inl_injective.injOn,
    InjOn.ncard_image Sum.inr_injective.injOn]
  exact disjoint_left.mpr (by rintro _ ⟨_,_,rfl⟩ ⟨_,_,e⟩; cases e)

lemma Col.Conn.two (h : p.Conn a b X) {i j k : G.V ⊕ G.V}
    (ne : X.Nonempty) (hi : i ∈ p.slots a b X) (hj : j ∈ p.slots a b X) (ij : i ≠ j)
    (hk : k ∈ p.slots a b X) : k = i ∨ k = j := by
  have hle := h.bound ne
  rw [← p.slots_card] at hle
  have eq := eq_of_subset_of_ncard_le
    (show {i,j} ⊆ p.slots a b X from insert_subset hi (singleton_subset_iff.mpr hj))
    (by rwa [ncard_pair ij])
  rw [← eq] at hk
  exact hk

lemma Col.slotL (h : x ∈ p.port a X) : Sum.inl x ∈ p.slots a b X :=
  Or.inl (mem_image_of_mem _ h)
lemma Col.slotR (h : x ∈ p.port b X) : Sum.inr x ∈ p.slots a b X :=
  Or.inr (mem_image_of_mem _ h)

/-! ## Terminals and exits

In a nontrivial chain containing a gap there are exactly two distinct
terminal vertices. An exit from a set closed in the first colour consists
of a boundary edge of the second colour and an exterior cell with a gap.
The boundary edge and the gap exhaust its two ports.
-/

lemma Col.Conn.other (h : p.Conn a b X) (hx : x ∈ X) {i : G.V ⊕ G.V}
    (hi : i ∈ p.slots a b X) : ∃ j ∈ p.slots a b X, j ≠ i := by
  refine exists_ne_of_one_lt_ncard ?_ i
  rw [p.slots_card, h.count ⟨x,hx⟩ ?_]
  · decide
  rcases hi with ⟨z,hz,_⟩|⟨z,hz,_⟩
  · exact .inl ⟨z,hz⟩
  exact .inr ⟨z,hz⟩

lemma EndAt.slot (h : EndAt p a b x) (hx : x ∈ X) :
    ∃ j ∈ p.slots a b X, Sum.elim id id j = x := by
  rcases h with h|h
  · exact ⟨_,Col.slotL ⟨hx,.inl h⟩,rfl⟩
  exact ⟨_,Col.slotR ⟨hx,.inl h⟩,rfl⟩

lemma Col.Conn.twoEnds (h : p.Conn a b X) (hx : x ∈ X) (ex : EndAt p a b x)
    (hy : y ∈ X) (ey : EndAt p a b y) (ne : x ≠ y) (hz : z ∈ X) (ez : EndAt p a b z) :
    z = x ∨ z = y := by
  obtain ⟨i,hi,ei⟩ := ex.slot hx
  obtain ⟨j,hj,ej⟩ := ey.slot hy
  obtain ⟨k,hk,ek⟩ := ez.slot hz
  have ij : i ≠ j := fun e => ne (ei.symm.trans (e ▸ ej))
  rw [← ei,← ej,← ek]
  exact (h.two ⟨x,hx⟩ hi hj ij hk).imp (congrArg _) (congrArg _)

lemma Cell.mate (h : Chain p a b X) (hx : x ∈ X) (ha : p a x = x) (hb : p b x ≠ x) :
    ∃ y ∈ X, y ≠ x ∧ EndAt p a b y := by
  obtain ⟨j,hj,ne⟩ := h.conn.other hx (Col.slotL (a := a) ⟨hx,.inl ha⟩)
  rcases hj with ⟨y,⟨hy,he⟩,rfl⟩|⟨y,⟨hy,he⟩,rfl⟩
  · exact ⟨y,hy,fun e => ne (congrArg _ e), .inl (he.resolve_right (not_not.mpr (h.block.1 hy)))⟩
  have e := he.resolve_right (not_not.mpr (h.block.2 hy))
  exact ⟨y,hy,fun f => hb (f ▸ e), .inr e⟩

lemma Path.ends (h : Path p a b X) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ EndAt p a b u ∧ EndAt p a b v := by
  obtain ⟨c,z,hz,hz'⟩ := h
  have one : p a z = z → p b z ≠ z := by
    intro e f
    have cl : p.Block a b {z} :=
      ⟨by rintro w (rfl : w = z); exact e, by rintro w (rfl : w = z); exact f⟩
    have sub := c.conn.block cl hz (mem_singleton z)
    exact ne ((show x = z from sub hx).trans (show y = z from sub hy).symm)
  refine ⟨z,hz,?_⟩
  by_cases ha : p a z = z
  · obtain ⟨w,hw,d,k⟩ := c.mate hz ha (one ha)
    exact ⟨w,hw,d.symm,hz',k⟩
  obtain ⟨w,hw,d,k⟩ := c.flip.mate hz (hz'.resolve_left ha) ha
  exact ⟨w,hw,d.symm,hz',k.flip⟩

/-- The exterior component at a boundary edge of colour b has one free end. -/
structure Exit (p : Col G) (a b : G.C) (S : Set G.V) (x : G.V) (X : Set G.V) (z : G.V)
    : Prop where
  base : x ∈ S
  tip : p b x ∈ X
  cell : Cell p a b S X
  mem : z ∈ X
  last : EndAt p a b z

lemma Exit.out (e : Exit p a b S x X z) : p b x ∉ S := e.cell.out e.tip
lemma Exit.outEnd (e : Exit p a b S x X z) : z ∉ S := e.cell.out e.mem

lemma Cell.port (h : Cell p a b S X) (hx : x ∈ S) (hy : p b x ∈ X) :
    p b x ∈ p.port b X := ⟨hy,.inr (by rw [p.inv]; exact fun e => h.out e hx)⟩

lemma Exit.unique (e : Exit p a b S x X z) (hy : y ∈ S) (he : p b y ∈ X) : y = x := by
  have h := e.cell.port e.base e.tip
  have k := e.cell.port hy he
  by_contra hn
  have ne : Sum.inr (p b x) ≠ (Sum.inr (p b y) : G.V ⊕ G.V) :=
    fun eq => hn (p.inj b (Sum.inr.inj eq).symm)
  have htt {i} (hi : i ∈ p.slots a b X) :=
    e.cell.conn.two ⟨z,e.mem⟩ (Col.slotR h) (Col.slotR k) ne hi
  rcases e.last with f|f
  · rcases htt (Col.slotL ⟨e.mem,.inl f⟩) with m|m <;> cases m
  rcases htt (Col.slotR ⟨e.mem,.inl f⟩) with m|m
  · exact e.outEnd (((Col.rev (Sum.inr.inj m).symm).symm.trans f) ▸ e.base)
  · exact e.outEnd (((Col.rev (Sum.inr.inj m).symm).symm.trans f) ▸ hy)

lemma Exit.terminal (e : Exit p a b S x X z) (hw : w ∈ X) (f : EndAt p a b w) : w = z := by
  have ne (u) (he : u ∈ X) (g : p b u = u) :
      u ≠ p b x := by
    intro eq
    have et := (Col.rev eq.symm).symm.trans g
    exact e.cell.out he (et ▸ e.base)
  have uniq (y : G.V) (hy : y ∈ X) (ey : EndAt p a b y) :
      ∃ k ∈ p.slots a b X, Sum.elim id id k = y ∧ k ≠ Sum.inr (p b x) := by
    rcases ey with m|m
    · exact ⟨_,Col.slotL ⟨hy,.inl m⟩,rfl,by simp⟩
    exact ⟨_,Col.slotR ⟨hy,.inl m⟩,rfl,fun h => ne y hy m (Sum.inr.inj h)⟩
  obtain ⟨s,hs,es,ns⟩ := uniq z e.mem e.last
  obtain ⟨t,ht,et,nt⟩ := uniq w hw f
  have eq :=
    (e.cell.conn.two ⟨w,hw⟩ hs (Col.slotR (e.cell.port e.base e.tip)) ns ht).resolve_right nt
  exact et.symm.trans ((congrArg (Sum.elim id id) eq).trans es)

lemma Exit.returnTo (e : Exit p a b S x X z) (h : y ∈ X) (k : p b y ∉ X) : p b y = x :=
  e.unique (Classical.byContradiction fun f => k (e.cell.shut h (.inr rfl) f))
    (by rw [p.inv]; exact h)

lemma Exit.down (e : Exit p a b S x X z) (cl : p.Cl S a) (s : T ⊆ S) (hx : x ∈ T) :
    Exit p a b T x X z := by
  refine ⟨hx,e.tip,⟨fun _ h h' => e.cell.out h (s h'),e.cell.conn,?_⟩,e.mem,e.last⟩
  rintro y _ hy (rfl|rfl) ho
  · exact e.cell.shut hy (.inl rfl) (mt cl.mem.mp (e.cell.out hy))
  exact Classical.byContradiction fun h => ho ((e.returnTo hy h).symm ▸ hx)

lemma Exit.block (e : Exit p a b S x X z) (cl : p.Cl S a) (f : p a x = x) :
    p.Block a b (insert x X) := by
  constructor
  · rintro y (rfl|hy)
    · exact .inl f
    exact .inr (e.cell.shut hy (.inl rfl) (mt cl.mem.mp (e.cell.out hy)))
  · rintro y (rfl|hy)
    · exact .inr e.tip
    exact or_iff_not_imp_right.mpr (fun ho => e.returnTo hy ho)

lemma Cell.another (k : Cell p a b S X) (cl : p.Cl S a)
    (hx : x ∈ S) (h : p b x ∈ X) (no : ∀ z ∈ X, ¬EndAt p a b z) :
    ∃ y ∈ S, y ≠ x ∧ p b y ∈ X := by
  obtain ⟨j,hj,ne⟩ := k.conn.other h (Col.slotR (k.port hx h))
  rcases hj with ⟨y,⟨hy,f|f⟩,rfl⟩|⟨y,⟨hy,f|f⟩,rfl⟩
  · exact (no y hy (.inl f)).elim
  · exact (f (k.shut hy (.inl rfl) (mt cl.mem.mp (k.out hy)))).elim
  · exact (no y hy (.inr f)).elim
  exact ⟨p b y, Classical.byContradiction fun e => f (k.shut hy (.inr rfl) e),
    fun eq => ne (congrArg _ (Col.rev eq).symm), by rw [p.inv]; exact hy⟩

/-! ## Exits and interchangeability -/

lemma Col.Conn.toExit (h : p.Conn a b X) (c : p.Cl S a)
    (hy : y ∈ X) (hs : y ∈ S) (hz : z ∈ X) (ho : z ∉ S) (e : EndAt p a b z)
    (k : ∀ ⦃u v⦄, u ∈ X → p.Adj a b u v → v ∉ S → v ∈ X) :
    ∃ x ∈ X, ∃ Y ⊆ X, Exit p a b S x Y z := by
  obtain ⟨Y,hY,f⟩ := p.conn_cell a b ho
  have sub : Y ⊆ X := f.conn.spread hY hz (fun _ _ _ u v d => k u d (f.out v))
  obtain ⟨u,hu,h',v,hv,hn,d⟩ := h.cut hz hY hy (f.out · hs)
  have vS : v ∈ S := Classical.byContradiction fun he => hn (f.shut h' d he)
  have d' : p b v = u := d.symm.resolve_left (fun eq => f.out h' (eq ▸ c vS))
  exact ⟨v,hv,Y,sub,vS,d'.symm ▸ h',f,hY,e⟩

lemma Cell.toExit (h : Chain p a b X) (c : p.Cl S a) (hy : y ∈ X) (hs : y ∈ S)
    (hz : z ∈ X) (ho : z ∉ S) (e : EndAt p a b z) : ∃ x Y, Exit p a b S x Y z := by
  obtain ⟨x,_,Y,_,k⟩ := h.conn.toExit c hy hs hz ho e
    (fun _ _ hu d _ => h.shut hu d (notMem_empty _))
  exact ⟨x,Y,k⟩

def Col.One (p : Col G) (S : Set G.V) (a b : G.C) :=
  ∀ ⦃x X z y Y w⦄, Exit p a b S x X z → Exit p a b S y Y w → z = w

def Col.Link (p : Col G) (a b : G.C) (x y : G.V) :=
  ∀ ⦃X⦄, Chain p a b X → x ∈ X → y ∈ X

def Col.Links (p : Col G) (S : Set G.V) :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a b⦄, p a x = x → p b y = y → p.Link a b x y

lemma Col.Link.symm (h : p.Link a b x y) : p.Link a b y x := by
  intro Y f hy
  obtain ⟨X,hx,k⟩ := p.chain a b x
  exact k.conn.within f (h k hx) hy hx

lemma Col.Link.flip (h : p.Link a b x y) : p.Link b a y x :=
  fun _ f => h.symm f.flip

lemma Col.Link.eq (h : p.Link a b x y) (g : Chain p a b X) : x ∈ X ↔ y ∈ X :=
  ⟨h g,h.symm g⟩

lemma Col.One.root (h : p.One S a b) (ex : Exit p a b S x X u)
    (ey : Exit p a b S y Y v) : x = y := by
  have e := h ex ey
  have eq := ex.cell.unique ey.cell ex.mem (e.symm ▸ ey.mem)
  exact ey.unique ex.base (eq ▸ ex.tip)

lemma Col.closedOne (c : p.Cl S b) : p.One S a b := by
  intro _ _ _ _ _ _ h
  exact (h.out (c h.base)).elim

lemma Col.One.link (h : p.One S a b) (el : p.El S) (c : p.Cl S a)
    (hx : x ∈ S) (hy : y ∈ S) (ha : p a x = x) (hb : p b y = y) : p.Link a b x y := by
  intro X k hX
  by_contra out
  have ne : x ≠ y := fun e => out (e ▸ hX)
  obtain ⟨Y,hY,f⟩ := p.chain a b y
  obtain ⟨u,hu,nu,eu⟩ := k.mate hX ha (fun e => ne (el hx hy e hb))
  obtain ⟨v,hv,nv,ev⟩ := f.flip.mate hY hb (fun e => ne (el hx hy ha e))
  have uo : u ∉ S := by
    intro t
    rcases eu with e|e
    · exact nu (el t hx e ha)
    · exact out (el t hy e hb ▸ hu)
  have vo : v ∉ S := by
    intro t
    rcases ev with e|e
    · exact nv (el t hy e hb)
    · exact out (f.conn.within k hv ((el t hx e ha).symm ▸ hX) hY)
  obtain ⟨_,_,e⟩ := k.toExit c hX hx hu uo eu
  obtain ⟨_,_,d⟩ := f.toExit c hY hy hv vo ev.flip
  exact out (f.conn.within k hv (h e d ▸ hu) hY)

lemma Col.One.noOther (h : p.One S a b) (el : p.El S) (c : p.Cl S a)
    (hx : x ∈ S) (ha : p a x = x) (path : Path p a b X) (ho : x ∉ X) : X ⊆ Sᶜ := by
  intro y hy (hs : y ∈ S)
  obtain ⟨f,z,hz,hz'⟩ := path
  have out (w) (hw : w ∈ X) (e : EndAt p a b w) : w ∉ S := by
    intro t
    rcases e with e|e
    · exact ho (el t hx e ha ▸ hw)
    exact ho ((h.link el c hx t ha e).symm f hw)
  have hn := out z hz hz'
  obtain ⟨u,hu,r,hr,d,g,k⟩ := Path.ends (show Path p a b X from ⟨f,z,hz,hz'⟩) hy hz
    (fun e => hn (e ▸ hs))
  obtain ⟨_,_,i⟩ := f.toExit c hy hs hu (out u hu g) g
  obtain ⟨_,_,j⟩ := f.toExit c hy hs hr (out r hr k) k
  exact d (h i j)

lemma Exit.whole (e : Exit p a b S x X z) (h : Chain p a b T) (hz : z ∈ T) :
    X ⊆ T ∧ x ∈ T :=
  ⟨e.cell.conn.within h e.mem hz,
    h.block.2.mem.mp (e.cell.conn.within h e.mem hz e.tip)⟩

lemma Col.One.existsExit (el : p.El S) (c : p.Cl S a) (ha : a ∈ p.M S) (hb : b ∉ p.M S) :
    ∃ x X z, Exit p a b S x X z := by
  obtain ⟨u,hu,e⟩ := ha
  obtain ⟨T,ht,h⟩ := p.chain a b u
  obtain ⟨v,hv,ne,d⟩ := h.mate ht e (fun f => hb ⟨u,hu,f⟩)
  have ho : v ∉ S := fun k => d.elim (fun f => ne (el k hu f e)) (fun f => hb ⟨v,k,f⟩)
  obtain ⟨x,X,k⟩ := h.toExit c ht hu hv ho d
  exact ⟨x,X,v,k⟩

/-- Failure of uniqueness gives a second path, avoiding the specified gap. -/
lemma Col.second (bad : ¬p.One S a b) (hx : x ∈ S) (ha : p a x = x) :
    ∃ X, Path p a b X ∧ x ∉ X ∧ ∃ y ∈ X, y ∈ S := by
  by_contra hn
  have meet {y Y u} (k : Exit p a b S y Y u) {X} (hu : u ∈ X)
      (f : Chain p a b X) : x ∈ X :=
    Classical.byContradiction fun o => hn ⟨X,⟨f,u,hu,k.last⟩,o,y,(k.whole f hu).2,k.base⟩
  apply bad
  intro y Y u z Z v e d
  obtain ⟨X,hu,f⟩ := p.chain a b u
  obtain ⟨W,hv,g⟩ := p.chain a b v
  exact ((f.conn.twoEnds (meet e hu f) (.inl ha) hu e.last
    (fun q => e.outEnd (q ▸ hx))
    (g.conn.within f (meet d hv g) (meet e hu f) hv) d.last).resolve_left
      (fun q => d.outEnd (q.symm ▸ hx))).symm

lemma Exit.eqAt (h : Exit p a b S x X z) (f : q d x = p b x)
    (k : ∀ ⦃u⦄, u ∈ X → q c u = p a u) (l : ∀ ⦃u⦄, u ∈ X → q d u = p b u) :
    Exit q c d S x X z := by
  refine ⟨h.base, f.symm ▸ h.tip, h.cell.copy ?_, h.mem, ?_⟩
  · intro u hu v
    rw [Col.Adj,Col.Adj,k hu,l hu]
  rw [EndAt,k h.mem,l h.mem]
  exact h.last

lemma Exit.rename (h : Exit p a b S x X z) (s : Swap p q a c Sᶜ)
    (ne : b ≠ a) (nd : b ≠ c) : Exit q c b S x X z :=
  h.eqAt (s.diff ne nd x) (fun _ hx => s.right (h.cell.out hx)) (fun _ _ => s.diff ne nd _)

lemma Col.One.rename (h : q.One S c b) (s : Swap p q a c Sᶜ) (ne : b ≠ a) (nd : b ≠ c) :
    p.One S a b := fun _ _ _ _ _ _ i j => h (i.rename s ne nd) (j.rename s ne nd)

section TashkinovTrees

/-! ## Augmentation and reserved colours

At a given level a pair of colours can be reserved for a connecting colour.
They are released as soon as the connecting colour is missing. With empty
reserves this is ordinary Tashkinov augmentation.
-/

structure Rule (G : Board) where
  D : Set G.C
  pair : G.C → Set G.C

def plain (G : Board) : Rule G := ⟨∅,fun _ => ∅⟩

variable {L : Rule G} {J : Set G.C}

def Rule.Free (L : Rule G) (a : G.C) := ∀ d, a ∉ L.pair d
def Rule.live (L : Rule G) (p : Col G) (T : Set G.V) : Set G.C :=
  {a | a ∈ p.M T ∧ ∀ d, a ∈ L.pair d → d ∈ p.M T}
def Rule.Done (L : Rule G) (p : Col G) (T : Set G.V) :=
  ∀ ⦃a⦄, a ∈ L.live p T → p.Cl T a

lemma Rule.lift (L : Rule G) (h : p.M S ⊆ q.M T) : L.live p S ⊆ L.live q T :=
  fun _ ha => ⟨h ha.1,fun d e => h (ha.2 d e)⟩
lemma Rule.mono (L : Rule G) (p : Col G) (h : S ⊆ T) : L.live p S ⊆ L.live p T :=
  L.lift (p.mm h)
lemma Gaps.live (h : Gaps p q S) (L : Rule G) : L.live q S = L.live p S := by
  unfold Rule.live
  rw [h.me]
lemma Rule.Free.live (h : L.Free a) (k : a ∈ p.M T) : a ∈ L.live p T :=
  ⟨k,fun d hd => (h d hd).elim⟩
@[simp] lemma plain_live (p : Col G) (S : Set G.V) : (plain G).live p S = p.M S := by
  ext a
  simp [Rule.live,plain]
@[simp] lemma plain_done : (plain G).Done p S ↔ p.Closed S := by
  simp [Rule.Done, Col.Closed]

inductive Tree (L : Rule G) (p : Col G) (S : Set G.V) : Set G.V → Set G.C → Prop
  | root : Tree L p S S ∅
  | add {T : Set G.V} {I : Set G.C} {x y : G.V} {a : G.C}
      (prev : Tree L p S T I) (hx : x ∈ T) (hy : y ∉ T)
      (ha : a ∈ L.live p T) (edge : p a x = y) : Tree L p S (insert y T) (insert a I)

def Grow (L : Rule G) (p : Col G) (S T : Set G.V) := ∃ I, Tree L p S T I

lemma Tree.sub (h : Tree L p S T I) : S ⊆ T := by
  induction h with
  | root => exact Subset.rfl
  | add _ _ _ _ _ ih => exact ih.trans (subset_insert _ _)

lemma Tree.used (h : Tree L p S T I) : I ⊆ L.live p T := by
  induction h with
  | root => exact empty_subset _
  | add _ _ _ ha _ ih =>
    exact (insert_subset ha ih).trans (L.mono p (subset_insert _ _))

lemma Tree.size (h : Tree L p S T I) : I.ncard + S.ncard ≤ T.ncard := by
  induction h with
  | root => simp
  | @add _ J _ _ c _ _ hy _ _ ih =>
    rw [ncard_insert_of_notMem hy]
    have := ncard_insert_le c J
    omega

lemma Tree.join (h : Tree L p S T I) (k : Tree L p T U J) : Tree L p S U (J ∪ I) := by
  induction k with
  | root => simpa only [empty_union] using h
  | add _ hx hy ha e ih => rw [insert_union]; exact ih.add hx hy ha e

lemma Tree.inside (h : Tree L p S T I) (c : L.Done p U) (s : S ⊆ U) : T ⊆ U := by
  induction h with
  | root => exact s
  | add _ hx _ ha e ih => exact insert_subset (e ▸ c (L.mono p ih ha) (ih hx)) ih

lemma Tree.copy (h : Tree L p S T I) (m : ∀ ⦃U⦄, S ⊆ U → U ⊆ T → p.M U ⊆ q.M U)
    (k : ∀ ⦃a⦄, a ∈ I → ∀ ⦃x⦄, x ∈ T → p a x ∈ T → q a x = p a x) : Tree L q S T I := by
  induction h with
  | root => exact .root
  | @add U J x y a f hx hy ha e ih =>
    have sub := subset_insert y U
    exact (ih (fun _ s t => m s (t.trans sub))
        (fun _ h _ i j => k (.inr h) (sub i) (sub j))).add hx hy
      (L.lift (m f.sub sub) ha)
      ((k (.inl rfl) (sub hx) (e.symm ▸ mem_insert y U)).trans e)

lemma Tree.fix (h : Tree L p S T I) (e : Fix p q T D) : Tree L q S T I :=
  h.copy (fun _ _ u => (e.gaps.sub u).me.symm.subset)
    (fun _ ha _ hx _ => e.eq hx (.inl (h.used ha).1))

lemma Tree.grow (h : Tree L p S T I) : Grow L p S T := ⟨_,h⟩
lemma Grow.root (L : Rule G) (p : Col G) (S : Set G.V) : Grow L p S S := ⟨_,.root⟩
lemma Grow.sub (h : Grow L p S T) : S ⊆ T := h.choose_spec.sub
lemma Grow.trans (h : Grow L p S T) (k : Grow L p T U) : Grow L p S U :=
  (h.choose_spec.join k.choose_spec).grow
lemma Grow.add (h : Grow L p S T) (hx : x ∈ T) (hy : y ∉ T) (ha : a ∈ L.live p T)
    (e : p a x = y) : Grow L p S (insert y T) := (h.choose_spec.add hx hy ha e).grow
lemma Grow.inside (h : Grow L p S T) (c : L.Done p U) (s : S ⊆ U) : T ⊆ U :=
  h.choose_spec.inside c s

lemma Grow.weaken (h : Grow L p S T) {K : Rule G}
    (le : ∀ ⦃U⦄, S ⊆ U → L.live p U ⊆ K.live p U) : Grow K p S T := by
  obtain ⟨_,h⟩ := h
  induction h with
  | root => exact .root ..
  | add f hx hy ha e ih => exact ih.add hx hy (le f.sub ha) e

lemma Grow.plain (h : Grow L p S T) : Grow (plain G) p S T :=
  h.weaken fun _ _ _ ha => by rw [plain_live]; exact ha.1

lemma Grow.close (L : Rule G) (p : Col G) (S : Set G.V) :
    ∃ T, Grow L p S T ∧ L.Done p T := by
  obtain ⟨T,h,m⟩ := exists_max_image {T | Grow L p S T} Set.ncard (toFinite _)
    ⟨S,Grow.root L p S⟩
  change Grow L p S T at h
  refine ⟨T,h,?_⟩
  intro a ha x hx
  by_contra ho
  have := m _ (h.add hx ho ha rfl)
  rw [ncard_insert_of_notMem ho] at this
  omega

lemma Grow.unique (h : Grow L p S T) (c : L.Done p T) (k : Grow L p S U) (d : L.Done p U) :
    T = U := Subset.antisymm (h.inside d k.sub) (k.inside c h.sub)

lemma Grow.split (h : Grow L p S T) (s : S ⊆ U) (e : T ⊆ U → False) :
    ∃ W x y a, Grow L p S W ∧ W ⊆ U ∧ x ∈ W ∧ y ∈ T ∧ y ∉ U ∧
      a ∈ L.live p W ∧ p a x = y ∧ Grow L p (insert y W) T := by
  obtain ⟨_,h⟩ := h
  induction h with
  | root => exact (e s).elim
  | @add W I x y a f hx hy ha k ih =>
    by_cases sub : W ⊆ U
    · exact ⟨W,x,y,a,f.grow,sub,hx,.inl rfl,fun t => e (insert_subset t sub),ha,k,
        Grow.root ..⟩
    obtain ⟨V,w,z,b,g,t,hw,hz,ho,hb,d,r⟩ := ih sub
    exact ⟨V,w,z,b,g,t,hw,.inr hz,ho,hb,d,r.add hx hy ha k⟩

/-- Stop at the last point of a prescribed set. -/
lemma Grow.last (h : Grow L p S T) (sub : X ⊆ T) (no : ¬ X ⊆ S) :
    ∃ W x, Grow L p S W ∧ x ∈ X ∧ x ∉ W ∧ X ⊆ insert x W ∧
      Grow L p W (insert x W) ∧ Grow L p (insert x W) T := by
  obtain ⟨_,h⟩ := h
  induction h with
  | root => exact (no sub).elim
  | @add W I x y a f hx hy ha k ih =>
    by_cases e : y ∈ X
    · exact ⟨W,y,f.grow,e,hy,sub,(Grow.root ..).add hx hy ha k,Grow.root ..⟩
    obtain ⟨U,z,g,hz,ho,d,r,t⟩ := ih (fun w hw =>
      (sub hw).resolve_left fun eq => e (eq ▸ hw))
    exact ⟨U,z,g,hz,ho,d,r,t.add hx hy ha k⟩

/-! ## Supply of free colours -/

lemma Col.El.more (h : p.El T) (s : S ⊆ T) :
    (p.M S).ncard + T.ncard ≤ (p.M T).ncard + S.ncard := by
  choose f hf using p.gap
  have hl : (T \ S).ncard ≤ (p.M T \ p.M S).ncard :=
    ncard_le_ncard_of_injOn f (fun x hx =>
      ⟨⟨x,hx.1,hf x⟩,h.fresh s hx.1 hx.2 (hf x)⟩)
      (fun x hx y hy e => h hx.1 hy.1 (hf x) (e.symm ▸ hf y))
  have := ncard_sdiff_add_ncard_of_subset s
  have := ncard_sdiff_add_ncard_of_subset (p.mm s)
  omega

lemma Col.roots (p : Col G) : 4 ≤ (p.M G.R).ncard := by
  obtain ⟨a,ha⟩ := p.gap G.l
  obtain ⟨b,nb,hb⟩ := p.spare G.lR a
  obtain ⟨c,hc⟩ := p.gap G.r
  obtain ⟨d,nd,hd⟩ := p.spare G.rR c
  have h (x) (hx : x ∈ ({b,a} : Set G.C)) : p x G.l = G.l := by
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> assumption
  have k (x) (hx : x ∈ ({d,c} : Set G.C)) : p x G.r = G.r := by
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> assumption
  have dis : Disjoint ({b,a} : Set G.C) {d,c} :=
    disjoint_left.mpr fun x hx hy => G.sep p.good _ (h x hx) (k x hy)
  have sub : ({b,a} : Set G.C) ∪ {d,c} ⊆ p.M G.R :=
    fun x hx => hx.elim (fun e => ⟨G.l,G.lR,h x e⟩) (fun e => ⟨G.r,G.rR,k x e⟩)
  have := ncard_le_ncard sub
  rwa [ncard_union_eq dis,ncard_pair nb,ncard_pair nd] at this

lemma Col.El.supply (h : p.El T) (s : G.R ⊆ T) : T.ncard + 2 ≤ (p.M T).ncard := by
  have := h.more s
  have := p.roots
  have := G.rc
  omega

structure Rule.Valid (L : Rule G) (A : Set G.C) (g t : G.C) : Prop where
  absent : ∀ ⦃d⦄, d ∈ L.D → d ∉ A
  size : ∀ ⦃d⦄, d ∈ L.D → (L.pair d).ncard = 2
  owner : ∀ ⦃d a⦄, a ∈ L.pair d → d ∈ L.D
  old : ∀ ⦃d a⦄, a ∈ L.pair d → a ∈ A
  uniq : ∀ ⦃d b a⦄, a ∈ L.pair d → a ∈ L.pair b → d = b
  first : L.Free g
  second : L.Free t

lemma plain_valid (A : Set G.C) (g t : G.C) : (plain G).Valid A g t := by
  constructor <;> simp [Rule.Free,plain]

lemma Rule.Valid.release (v : L.Valid H g t) (h : H ⊆ p.M T) (e : a ∈ L.pair d)
    (k : d ∈ p.M T) : a ∈ L.live p T :=
  ⟨h (v.old e),fun _ f => v.uniq e f ▸ k⟩
lemma Rule.Valid.free (v : L.Valid H g t) (h : a ∉ H) : L.Free a :=
  fun _ f => h (v.old f)

lemma Rule.Valid.bounds (v : L.Valid H g t) (A : Set G.C) :
    {a | ∃ d ∈ A, d ∈ L.D ∧ a ∈ L.pair d}.ncard ≤ 2 * A.ncard := by
  induction A, toFinite A using Set.Finite.induction_on with
  | empty => simp
  | @insert d A ho _ ih =>
    have m : (L.pair d).ncard ≤ 2 := by
      by_cases e : d ∈ L.D
      · exact (v.size e).le
      have : L.pair d = ∅ := eq_empty_of_forall_notMem fun _ f => e (v.owner f)
      simp [this]
    have sub : {a | ∃ b ∈ insert d A, b ∈ L.D ∧ a ∈ L.pair b} ⊆
        L.pair d ∪ {a | ∃ b ∈ A, b ∈ L.D ∧ a ∈ L.pair b} := by
      rintro a ⟨b,rfl|e,k,f⟩
      · exact .inl f
      exact .inr ⟨_,e,k,f⟩
    have := (ncard_le_ncard sub).trans (ncard_union_le _ _)
    rw [ncard_insert_of_notMem ho]
    omega

/-- Colours that can be used immediately and do not disturb protected edges. -/
def Rule.pool (L : Rule G) (p : Col G) (T : Set G.V) (g : G.C) :=
  L.live p T \ insert g L.D

lemma Rule.Valid.supply (v : L.Valid H g t) (p : Col G) (T : Set G.V) :
    (p.M T).ncard ≤ (L.pool p T g).ncard + 2 * L.D.ncard + 1 := by
  let A := L.D \ p.M T
  let B := L.D ∩ p.M T
  let C := {a | ∃ d ∈ A, d ∈ L.D ∧ a ∈ L.pair d}
  have sub : p.M T ⊆ L.pool p T g ∪ insert g (B ∪ C) := by
    intro a ha
    by_cases k : a ∈ insert g L.D
    · rcases k with e|e
      · exact .inr (.inl e)
      exact .inr (.inr (.inl ⟨e,ha⟩))
    by_cases f : a ∈ C
    · exact .inr (.inr (.inr f))
    exact .inl ⟨⟨ha,fun d hd => Classical.byContradiction fun h =>
      f ⟨d,⟨v.owner hd,h⟩,v.owner hd,hd⟩⟩,k⟩
  have hC : C.ncard ≤ 2 * A.ncard := v.bounds A
  have eq : A.ncard + B.ncard = L.D.ncard := by
    rw [← ncard_union_eq (show Disjoint A B from disjoint_sdiff_inter)]
    rw [show A ∪ B = L.D from sdiff_union_inter _ _]
  have := (ncard_le_ncard sub).trans (ncard_union_le _ _)
  have := ncard_insert_le g (B ∪ C)
  have := ncard_union_le B C
  omega

def Rule.used (L : Rule G) := {a | ∃ d, a ∈ L.pair d}

lemma Rule.Valid.small (v : L.Valid H g t) : L.used.ncard ≤ 2 * L.D.ncard :=
  (ncard_le_ncard (show L.used ⊆ {a | ∃ d ∈ L.D, d ∈ L.D ∧ a ∈ L.pair d} from
    fun _ ⟨d,e⟩ => ⟨d,v.owner e,v.owner e,e⟩)).trans (v.bounds L.D)

lemma Rule.Valid.put {P : Set G.C} (v : L.Valid H g t) (h : P ⊆ H) (k : P.ncard = 2)
    (ho : Disjoint P (insert g (insert t L.used))) (e : d ∉ H) :
    (Rule.mk (insert d L.D) (Function.update L.pair d P)).Valid H g t := by
  have avoid {a} (ha : a ∈ P) : a ∉ insert g (insert t L.used) :=
    disjoint_left.mp ho ha
  have alt {c a} (ha : a ∈ Function.update L.pair d P c) :
      (c = d ∧ a ∈ P) ∨ (c ≠ d ∧ a ∈ L.pair c) := by
    by_cases eq : c = d
    · subst c
      exact .inl ⟨rfl,by simpa using ha⟩
    exact .inr ⟨eq,by simpa [eq] using ha⟩
  constructor
  · rintro c (rfl|hc)
    · exact e
    exact v.absent hc
  · intro c hc
    by_cases eq : c = d
    · subst c
      change (Function.update L.pair d P d).ncard = 2
      simpa using k
    change (Function.update L.pair d P c).ncard = 2
    rw [Function.update_of_ne eq]
    exact v.size (hc.resolve_left eq)
  · intro c a ha
    rcases alt ha with h|h
    · exact .inl h.1
    exact .inr (v.owner h.2)
  · intro c a ha
    exact (alt ha).elim (fun e => h e.2) (fun e => v.old e.2)
  · intro c b a ha hb
    rcases alt ha with h|h <;> rcases alt hb with k|k
    · exact h.1.trans k.1.symm
    · exact (avoid h.2 (.inr (.inr ⟨b,k.2⟩))).elim
    · exact (avoid k.2 (.inr (.inr ⟨c,h.2⟩))).elim
    exact v.uniq h.2 k.2
  · intro c hc
    exact (alt hc).elim (fun h => avoid h.2 (.inl rfl)) (fun h => v.first _ h.2)
  · intro c hc
    exact (alt hc).elim (fun h => avoid h.2 (.inr (.inl rfl))) (fun h => v.second _ h.2)

lemma Rule.alloc (g t : G.C) (h : ∀ d ∈ D, d ∉ H) (k : 2 * D.ncard + 2 ≤ H.ncard) :
    ∃ L : Rule G, L.D = D ∧ L.Valid H g t := by
  induction D, toFinite D using Set.Finite.induction_on with
  | empty => exact ⟨plain G,rfl,plain_valid H g t⟩
  | @insert d D ho _ ih =>
    rw [ncard_insert_of_notMem ho] at k
    obtain ⟨L,e,v⟩ := ih (fun _ b => h _ (.inr b)) (by omega)
    let C := insert g (insert t L.used)
    have two : 1 < (H \ C).ncard := by
      have m : H ⊆ (H \ C) ∪ C := by
        intro a ha
        by_cases q : a ∈ C
        · exact .inr q
        exact .inl ⟨ha,q⟩
      have z := (ncard_le_ncard m).trans (ncard_union_le _ _)
      have l : C.ncard ≤ _ := ncard_insert_le g (insert t L.used)
      have := ncard_insert_le t L.used
      have sn := v.small
      rw [e] at sn
      omega
    obtain ⟨a,ha,b,hb,ne⟩ := (one_lt_ncard (toFinite _)).mp two
    have s : {a,b} ⊆ H \ C := insert_subset ha (singleton_subset_iff.mpr hb)
    exact ⟨_,congrArg (insert d) e, v.put (fun _ hy => (s hy).1) (ncard_pair ne)
      (disjoint_left.mpr fun _ hy => (s hy).2) (h d (.inl rfl))⟩

end TashkinovTrees

section ElementaryPrefixes

/-! ## One level of the construction

A phase starts at S. Either the first edge is prescribed (its new endpoint
is already in Y), or augmentation starts at S itself. P collects the
colourings for which the earlier stages are still available.
-/

def Avoid (p : Col G) (S : Set G.V) (a b : G.C) (X : Set G.V) :=
  ∀ ⦃x⦄, x ∈ S → x ∈ X → p a x ≠ x ∧ p b x ≠ x

def Permit (g t : G.C) (D H : Set G.C) (a b : G.C) :=
  (a = g → b = t) ∧ (b = g → a = t) ∧ (a ∈ H ∨ b ∈ H ∨ (a ∉ D ∧ b ∉ D))

lemma Permit.flip (h : Permit g t D H a b) : Permit g t D H b a :=
  ⟨h.2.1,h.1,h.2.2.elim (fun e => .inr (.inl e))
    (fun e => e.elim Or.inl (fun f => .inr (.inr f.symm)))⟩

structure Phase (G : Board) where
  S : Set G.V
  Y : Set G.V
  L : Rule G
  g : G.C
  t : G.C
  P : Col G → Prop
  sy : S ⊆ Y
  shape : ∀ {p}, P p → Y = S ∨ (p.Closed S ∧ ∃ w ∉ S, Y = insert w S)
  el : ∀ {p}, P p → p.El Y
  link : ∀ {p}, P p → p.Links S
  roots : G.R ⊆ S
  hg : ∀ {p}, P p → g ∈ p.M G.R
  ht : ∀ {p}, P p → t ∈ p.M S
  ne : t ≠ g
  val : ∀ {p}, P p → L.Valid (p.M S) g t
  funds : ∀ {p}, P p → 2 * L.D.ncard + 4 + S.ncard ≤ (p.M S).ncard + Y.ncard
  guard : ∀ {p}, P p → ∀ ⦃a x⦄, a ∈ L.live p S → a ≠ g → x ∈ S → p a x ∉ S →
    ∃ b ∈ L.live p S, b ≠ g ∧ b ≠ a ∧ (p b x = x ∨ (p.Cl S b ∧ p.One S b a))
  swap : ∀ {p q a b X}, P p → Permit g t L.D (p.M S) a b →
    Path p a b X → Avoid p S a b X → Swap p q a b X → P q
  repaint : ∀ {p q a b x y}, P p → x ∉ S → y ∉ S → x ≠ y → p a x = x → p a y = y →
    p b x = y → Swap p q a b {x,y} → P q

variable {F : Phase G} {L : Rule G} {J K : Set G.C} {m n : ℕ} {V : Set G.V}

abbrev Phase.Allows (F : Phase G) (p : Col G) := Permit F.g F.t F.L.D (p.M F.S)

lemma Phase.gs (F : Phase G) (h : F.P p) : F.g ∈ p.M F.S := p.mm F.roots (F.hg h)
lemma Phase.gl (F : Phase G) (h : F.P p) : F.g ∈ F.L.live p F.S :=
  (F.val h).first.live (F.gs h)
lemma Phase.tl (F : Phase G) (h : F.P p) : F.t ∈ F.L.live p F.S :=
  (F.val h).second.live (F.ht h)
lemma Phase.es (F : Phase G) (h : F.P p) : p.El F.S := (F.el h).sub F.sy
lemma Phase.gt (F : Phase G) (h : F.P p) : F.Allows p F.g F.t :=
  ⟨fun _ => rfl,fun k => (F.ne k).elim,.inl (F.gs h)⟩
lemma Phase.spare (F : Phase G) (h : F.P p) (hx : x ∈ F.S) :
    ∃ b, b ≠ F.g ∧ p b x = x := by
  obtain ⟨b,hb⟩ := p.gap x
  by_cases k : b = F.g
  · subst b
    obtain ⟨w,hw,e⟩ := F.hg h
    exact p.spare ((F.es h (F.roots hw) hx e hb) ▸ hw) F.g
  exact ⟨b,k,hb⟩

lemma Phase.pool (F : Phase G) (h : F.P p) (tr : Tree F.L p F.Y U I) (el : p.El U) :
    I.ncard + 3 ≤ (F.L.pool p U F.g).ncard := by
  have := F.funds h
  have := el.more (F.sy.trans tr.sub)
  have := (F.val h).supply p U
  have := tr.size
  omega

lemma Phase.free (F : Phase G) (h : F.P p) (tr : Tree F.L p F.Y U I) (el : p.El U) (a b : G.C) :
    ∃ c ∈ F.L.pool p U F.g, c ∉ insert a (insert b I) := by
  by_contra no
  have e : F.L.pool p U F.g ⊆ insert a (insert b I) :=
    fun c hc => Classical.byContradiction fun k => no ⟨c,hc,k⟩
  have := ncard_le_ncard e
  have := ncard_insert_le a (insert b I)
  have := ncard_insert_le b I
  have := F.pool h tr el
  omega

lemma Rule.Valid.pick (h : L.Valid H g t) (hd : d ∈ L.D) (a : G.C) :
    ∃ b ∈ L.pair d, b ≠ a :=
  exists_ne_of_one_lt_ncard (by rw [h.size hd]; decide) a

lemma Rule.pairFree (e : a ∈ L.pair d) (k : d ∉ p.M U)
    (i : I ⊆ L.live p U) : a ∉ I := fun ha => k ((i ha).2 d e)

lemma Rule.Valid.poolPair (h : L.Valid (p.M S) g t) (s : S ⊆ U)
    (e : a ∈ L.pair d) (k : d ∈ p.M U) : a ∈ L.pool p U g :=
  ⟨h.release (p.mm s) e k,fun f => f.elim (fun l => h.first d (l ▸ e))
    (fun l => h.absent l (h.old e))⟩

lemma Rule.poolG (ha : a ∈ L.pool p U g) : a ≠ g := fun e => ha.2 (.inl e)
lemma Rule.poolD (ha : a ∈ L.pool p U g) : a ∉ L.D := fun e => ha.2 (.inr e)

lemma Col.El.insert (el : p.El S)
    (h : ∀ a, p a x = x → a ∉ p.M S) : p.El (insert x S) := by
  rintro u (rfl|hu) v (rfl|hv) a e f
  · rfl
  · exact (h a e ⟨v,hv,f⟩).elim
  · exact (h a f ⟨u,hu,e⟩).elim
  exact el hu hv e f

lemma Col.edgeBlock (ha : p a x = x) (hb : p a y = y) (e : p b x = y) :
    p.Block a b {x,y} := by
  constructor
  · rintro u (rfl|hu)
    · rw [ha]; exact .inl rfl
    rw [show u = y from hu,hb]; exact .inr rfl
  rintro u (rfl|hu)
  · rw [e]; exact .inr rfl
  rw [show u = y from hu,Col.rev e]; exact .inl rfl

lemma Col.Links.edge (h : p.Links S) (hx : x ∈ S) (hy : y ∉ S) (ha : p a x = x)
    (hb : p b x = y) (k : b ∈ p.M S) : p a y ≠ y := by
  intro e
  obtain ⟨w,hw,f⟩ := k
  have shut := Col.edgeBlock ha e hb
  obtain ⟨X,hX,c⟩ := p.chain a b x
  rcases c.conn.block shut hX (mem_insert _ _) (h hx hw ha f c hX) with rfl|e
  · exact hy (hb ▸ f.symm ▸ hx)
  exact hy ((show w = y from e) ▸ hw)

/-! ## The path at the top of a tree

The rank counts the vertices below a path suffix, then the total number
of vertices. We keep both a forward and a backward description of the path.
-/

inductive Start (F : Phase G) (p : Col G) : Set G.V → G.V → Set G.C → Prop
  | skip {y : G.V} (ho : y ∉ F.S) (eq : F.Y = insert y F.S) : Start F p F.S y ∅
  | reg {U : Set G.V} {I : Set G.C} {x y : G.V} {a : G.C}
      (tr : Tree F.L p F.Y U I) (hx : x ∈ U) (ho : y ∉ U)
      (ha : a ∈ F.L.live p U) (e : p a x = y) : Start F p U y (insert a I)

inductive Stem (F : Phase G) (p : Col G) (U : Set G.V) : Set G.V → G.V → Set G.C → Prop
  | start {y : G.V} {I : Set G.C} (h : Start F p U y I) : Stem F p U (insert y U) y I
  | next {V : Set G.V} {I : Set G.C} {x y : G.V} {a : G.C} (h : Stem F p U V x I) (ho : y ∉ V)
      (ha : a ∈ F.L.live p V) (e : p a x = y) : Stem F p U (insert y V) y (insert a I)

inductive Run (L : Rule G) (p : Col G) : Set G.V → G.V → Set G.V → G.V → Prop
  | stop {V : Set G.V} {x : G.V} : Run L p V x V x
  | step {V : Set G.V} {x y : G.V} {a : G.C} {T : Set G.V} {z : G.V}
      (ho : y ∉ V) (ha : a ∈ L.live p V) (e : p a x = y)
      (rest : Run L p (insert y V) y T z) : Run L p V x T z

lemma Start.out (h : Start F p U y I) : y ∉ U := by cases h <;> assumption
lemma Start.sub (h : Start F p U y I) : F.S ⊆ U := by
  cases h with
  | skip => exact Subset.rfl
  | reg tr => exact F.sy.trans tr.sub

lemma Start.tree (h : Start F p U y I) : Tree F.L p F.Y (insert y U) I := by
  cases h with
  | skip _ e => rw [← e]; exact .root
  | reg tr hx hy ha e => exact tr.add hx hy ha e

lemma Start.used (h : Start F p U y I) : I ⊆ F.L.live p U := by
  cases h with
  | skip => exact empty_subset _
  | reg tr _ _ ha => exact insert_subset ha tr.used

lemma Stem.tip (h : Stem F p U V x I) : x ∈ V := by cases h <;> exact .inl rfl
lemma Stem.sub (h : Stem F p U V x I) : U ⊆ V := by
  induction h with
  | start => exact subset_insert _ _
  | next _ _ _ _ ih => exact ih.trans (subset_insert _ _)

lemma Stem.out (h : Stem F p U V x I) : x ∉ U := by
  cases h with
  | start h => exact h.out
  | next h ho => exact fun e => ho (h.sub e)

lemma Stem.tree (h : Stem F p U V x I) : Tree F.L p F.Y V I := by
  induction h with
  | start h => exact h.tree
  | next h ho ha e ih => exact ih.add h.tip ho ha e

lemma Stem.su (h : Stem F p U V x I) : F.S ⊆ U := by
  induction h with
  | start h => exact h.sub
  | next _ _ _ _ ih => exact ih

lemma Run.sub (h : Run L p V x T z) : V ⊆ T := by
  induction h with
  | stop => exact Subset.rfl
  | step _ _ _ _ ih => exact (subset_insert _ _).trans ih

lemma Run.endpt (h : Run L p V x T z) (hx : x ∈ V) : z ∈ T := by
  induction h with
  | stop => exact hx
  | step _ _ _ _ ih => exact ih (.inl rfl)

lemma Run.last (h : Run L p V x T z) : (V = T ∧ x = z) ∨ z ∉ V := by
  induction h with
  | stop => exact .inl ⟨rfl,rfl⟩
  | step ho _ _ _ ih =>
    exact .inr (ih.elim (fun e => e.2 ▸ ho) (fun e k => e (.inr k)))

lemma Run.snoc (h : Run L p V x T z) (ho : y ∉ T) (ha : a ∈ L.live p T) (e : p a z = y) :
    Run L p V x (insert y T) y := by
  induction h with
  | stop => exact .step ho ha e .stop
  | step h k f _ ih => exact .step h k f (ih ho ha e)

lemma Stem.run (h : Stem F p U V x I) (r : Run F.L p V x T z) :
    ∃ J, Stem F p U T z J := by
  induction r generalizing I with
  | stop => exact ⟨_,h⟩
  | step ho ha e _ ih => exact ih (h.next ho ha e)

lemma Stem.split (h : Stem F p U T z I) :
    ∃ y J, Start F p U y J ∧ Run F.L p (insert y U) y T z := by
  induction h with
  | start h => exact ⟨_,_,h,.stop⟩
  | next _ ho ha e ih =>
    obtain ⟨y,J,f,r⟩ := ih
    exact ⟨y,J,f,r.snoc ho ha e⟩

lemma Stem.cut (h : Stem F p U T z I) (hx : x ∈ T) (ho : x ∉ U) :
    ∃ W J, Stem F p U W x J ∧ Run F.L p W x T z := by
  induction h with
  | start h =>
    obtain rfl := hx.resolve_right ho
    exact ⟨_,_,.start h,.stop⟩
  | next h he ha e ih =>
    rcases hx with rfl|hx
    · exact ⟨_,_,h.next he ha e,.stop⟩
    obtain ⟨W,J,f,r⟩ := ih hx
    exact ⟨W,J,f,r.snoc he ha e⟩

def EqOnC (p q : Col G) (I : Set G.C) := ∀ ⦃c⦄, c ∈ I → ∀ x, q c x = p c x
lemma EqOnC.sub (h : EqOnC p q I) (s : J ⊆ I) : EqOnC p q J := fun _ e => h (s e)
lemma EqOnC.trans (h : EqOnC p q I) (k : EqOnC q r I) : EqOnC p r I :=
  fun _ e x => (k e x).trans (h e x)
lemma Gaps.trans (h : Gaps p q V) (k : Gaps q r V) : Gaps p r V :=
  fun _ e c => (k e c).trans (h e c)

lemma Tree.agree (tr : Tree L p Y V I) (m : Gaps p q V) (e : EqOnC p q I) : Tree L q Y V I :=
  tr.copy (fun _ _ u => (m.sub u).me.symm.subset) (fun _ a _ _ _ => e a _)

lemma Start.agree (h : Start F p U x I) (m : Gaps p q U) (e : EqOnC p q I) :
    Start F q U x I := by
  cases h with
  | skip ho eq => exact .skip ho eq
  | reg tr hx ho ha f =>
    exact .reg (tr.agree m (e.sub (subset_insert _ _))) hx ho
      (by rwa [m.live F.L]) ((e (.inl rfl) _).trans f)

lemma Stem.agree (h : Stem F p U V x I) (m : Gaps p q V) (e : EqOnC p q I) :
    Stem F q U V x I := by
  induction h with
  | start h => exact .start (h.agree (m.sub (subset_insert _ _)) e)
  | next h ho ha f ih =>
    have k := m.sub (subset_insert _ _)
    exact .next (ih k (e.sub (subset_insert _ _))) ho (by rwa [k.live F.L])
      ((e (.inl rfl) _).trans f)

/-- Induction hypotheses strictly below the current rank. -/
def Bound (F : Phase G) (n m : ℕ) :=
  ∀ ⦃p U T z I⦄, F.P p → Stem F p U T z I →
    (U.ncard < n ∨ (U.ncard ≤ n ∧ T.ncard < m)) → p.El T

lemma Bound.tree (bd : Bound F n m) (hp : F.P p) (tr : Tree F.L p F.Y V I)
    (hn : V.ncard ≤ n) : p.El V := by
  cases tr with
  | root => exact F.el hp
  | add tr hx ho ha f =>
    rw [ncard_insert_of_notMem ho] at hn
    exact bd hp (.start (.reg tr hx ho ha f)) (.inl (by omega))

lemma Bound.base (bd : Bound F n m) (hp : F.P p) (h : Start F p U x I)
    (hn : U.ncard ≤ n) : p.El U := by
  cases h with
  | skip => exact F.es hp
  | reg tr => exact bd.tree hp tr hn

lemma Bound.before (bd : Bound F U.ncard T.ncard) (hp : F.P p)
    (h : Stem F p U T z I) : p.El (T \ {z}) := by
  cases h with
  | start h =>
    rw [insert_sdiff_self_of_notMem h.out]
    exact bd.base hp h le_rfl
  | next h ho =>
    rw [insert_sdiff_self_of_notMem ho]
    exact bd hp h (.inr ⟨le_rfl,by rw [ncard_insert_of_notMem ho]; omega⟩)

lemma Run.lt (r : Run L p V x T z) (hx : x ∈ V) (ho : z ∉ V) : V.ncard < T.ncard :=
  ncard_lt_ncard ⟨r.sub,fun k => ho (k (r.endpt hx))⟩

/-! ## Interchange on short prefixes

Unless one of the two colours has already been used, their gaps are
linked. A swap at a third gap therefore preserves the earlier gaps.
-/

structure Fit (F : Phase G) (p : Col G) (V : Set G.V) (I : Set G.C) : Prop where
  sub : F.S ⊆ V
  el : p.El V
  link : ∀ ⦃a b x y⦄, F.Allows p a b → a ∉ I → b ∉ I → x ∈ V → y ∈ V →
    p a x = x → p b y = y → p.Link a b x y

lemma Fit.base (hp : F.P p) (I : Set G.C) : Fit F p F.S I :=
  ⟨Subset.rfl,F.es hp,fun _ _ _ _ _ _ _ hx hy e f => F.link hp hx hy e f⟩

lemma Swap.eqOn (h : Swap p q a b X) (ha : a ∉ I) (hb : b ∉ I) : EqOnC p q I :=
  fun _ e => h.diff (fun k => ha (k ▸ e)) (fun k => hb (k ▸ e))

lemma Fit.add (h : Fit F p V I) (hp : F.P p) (ho : w ∉ V) (sub : I ⊆ J)
    (e : ∀ ⦃q⦄, F.P q → Gaps p q V → EqOnC p q J → q.El (insert w V)) :
    Fit F p (insert w V) J := by
  have el := e hp (fun _ _ _ => Iff.rfl) (fun _ _ _ => rfl)
  have key {a b y} (k : F.Allows p a b) (na : a ∉ J) (nb : b ∉ J) (hy : y ∈ V)
      (ha : p a w = w) (hb : p b y = y) : p.Link a b w y := by
    intro X c hx
    by_contra hn
    have av : Avoid p V a b X := by
      intro u hu hX
      exact ⟨fun f => ho ((el (.inr hu) (.inl rfl) f ha) ▸ hu),
        fun f => hn ((h.el hu hy f hb) ▸ hX)⟩
    obtain ⟨q,s⟩ := c.block.swap
    have g := s.keepGaps av
    have hq := F.swap hp k ⟨c,w,hx,.inl ha⟩ (fun _ i => av (h.sub i)) s
    exact ho ((e hq g (s.eqOn na nb) (.inr hy) (.inl rfl) ((g hy b).mpr hb)
      ((s.right hx).trans ha)) ▸ hy)
  refine ⟨h.sub.trans (subset_insert _ _),el,?_⟩
  rintro a b x y k na nb (rfl|hx) (rfl|hy) ha hb
  · exact fun _ _ f => f
  · exact key k na nb hy ha hb
  · exact (key k.flip nb na hx hb ha).flip
  exact h.link k (mt (@sub _) na) (mt (@sub _) nb) hx hy ha hb

lemma Fit.seed (hp : F.P p) : Fit F p F.Y ∅ := by
  rcases F.shape hp with e|⟨_,w,ho,e⟩
  · rw [e]
    exact .base hp _
  rw [e]
  exact (Fit.base hp ∅).add hp ho Subset.rfl (fun _ h _ _ => e ▸ F.el h)

lemma Bound.fit (bd : Bound F n m) (hp : F.P p) (tr : Tree F.L p F.Y V I)
    (hn : V.ncard ≤ n) : Fit F p V I := by
  induction tr with
  | root => exact .seed hp
  | @add V I x y a tr hx ho ha f ih =>
    have k := (ncard_le_ncard (subset_insert y V)).trans hn
    refine (ih k).add hp ho (subset_insert _ _) ?_
    intro q hq g e
    exact bd.tree hq ((tr.agree g (e.sub (subset_insert _ _))).add hx ho
      (a := a) (by rwa [g.live F.L]) ((e (.inl rfl) _).trans f)) hn

lemma Bound.top (bd : Bound F n m) (hp : F.P p) (h : Stem F p U V x I)
    (hn : U.ncard ≤ n) (hm : V.ncard < m) : Fit F p V I := by
  induction h with
  | @start y I h =>
    have base : ∃ J ⊆ I, Fit F p U J := by
      cases h with
      | skip => exact ⟨∅,Subset.rfl,.base hp _⟩
      | reg tr => exact ⟨_,subset_insert _ _,bd.fit hp tr hn⟩
    obtain ⟨J,s,e⟩ := base
    exact e.add hp h.out s (fun _ hq g k =>
      bd hq (.start (h.agree g k)) (.inr ⟨hn,hm⟩))
  | @next V I x y a h ho ha f ih =>
    refine (ih ((ncard_le_ncard (subset_insert y V)).trans_lt hm)).add hp ho (subset_insert _ _) ?_
    intro q hq g e
    exact bd hq ((h.agree g (e.sub (subset_insert _ _))).next ho
      (a := a) (by rwa [g.live F.L]) ((e (.inl rfl) _).trans f)) (.inr ⟨hn,hm⟩)

lemma Fit.away (h : Fit F p V I) (k : F.Allows p a b) (na : a ∉ I) (nb : b ∉ I)
    (ma : a ∈ p.M V) (mb : b ∈ p.M V) (ho : z ∉ V) (ha : p a z = z)
    (c : Chain p a b X) (hz : z ∈ X) : Avoid p V a b X := by
  obtain ⟨x,hx,f⟩ := ma
  obtain ⟨y,hy,g⟩ := mb
  have d := (h.link k na nb hx hy f g).eq c
  have no : x ∉ X := by
    intro l
    by_cases e : x = y
    · subst y
      have shut : p.Block a b {x} := by
        constructor <;> rintro u (rfl : u = x) <;> assumption
      exact ho ((show z = x from c.conn.block shut l (mem_singleton x) hz).symm ▸ hx)
    rcases c.conn.twoEnds l (.inl f) (d.mp l) (.inr g) e hz (.inl ha) with rfl|rfl
    · exact ho hx
    exact ho hy
  exact fun u hu hX => ⟨fun e => no (h.el hu hx e f ▸ hX),
    fun e => no (d.mpr (h.el hu hy e g ▸ hX))⟩

/-- All augmentations from supersets of V can still be made. -/
def Flow (L : Rule G) (p q : Col G) (V : Set G.V) :=
  ∀ ⦃W⦄, V ⊆ W → ∀ ⦃a⦄, a ∈ L.live p W → ∀ x, ∃ b ∈ L.live q W, q b x = p a x

lemma Flow.trans (h : Flow L p q V) (k : Flow L q r V) : Flow L p r V := by
  intro W s a ha x
  obtain ⟨b,hb,f⟩ := h s ha x
  obtain ⟨c,hc,g⟩ := k s hb x
  exact ⟨c,hc,g.trans f⟩

lemma Flow.sub (h : Flow L p q V) (s : V ⊆ W) : Flow L p q W :=
  fun _ t => h (s.trans t)

lemma Run.flow (h : Run L p V x T z) (k : Flow L p q V) : Run L q V x T z := by
  induction h with
  | stop => exact .stop
  | @step V x _ _ _ _ ho ha e _ ih =>
    obtain ⟨b,hb,f⟩ := k Subset.rfl ha x
    exact .step ho hb (f.trans e) (ih (k.sub (subset_insert _ _)))

lemma Swap.flow (s : Swap p q a b X) (e : Gaps p q V) (ha : a ∈ L.live p V)
    (hb : b ∈ L.live p V) : Flow L p q V := by
  intro W u c hc x
  have mono : p.M W ⊆ q.M W := by
    rintro d ⟨y,hy,f⟩
    by_cases da : d = a
    · subst d
      exact q.mm u (e.me.symm ▸ ha.1)
    by_cases db : d = b
    · subst d
      exact q.mm u (e.me.symm ▸ hb.1)
    exact ⟨y,hy,(s.diff da db _).trans f⟩
  rcases s.symm.or c x with h|⟨rfl,h⟩|⟨rfl,h⟩
  · exact ⟨_,L.lift mono hc,h.symm⟩
  · exact ⟨_,L.lift mono (L.mono p u hb),h.symm⟩
  exact ⟨_,L.lift mono (L.mono p u ha),h.symm⟩

/-- The same short prefix can be used under any compatible colouring. -/
def Solid (F : Phase G) (p : Col G) (V : Set G.V) (I : Set G.C) :=
  ∀ ⦃q⦄, F.P q → Gaps p q V → EqOnC p q I → Fit F q V I

lemma Solid.fit (h : Solid F p V I) (hp : F.P p) : Fit F p V I :=
  h hp (fun _ _ _ => Iff.rfl) (fun _ _ _ => rfl)
lemma Solid.base (p : Col G) (F : Phase G) (I : Set G.C) : Solid F p F.S I :=
  fun _ h _ _ => .base h I
lemma Bound.solid (bd : Bound F n m) (tr : Tree F.L p F.Y V I) (hn : V.ncard ≤ n) :
    Solid F p V I := fun _ hp g e => bd.fit hp (tr.agree g e) hn
lemma Bound.path (bd : Bound F n m) (h : Stem F p U V x I) (hn : U.ncard ≤ n)
    (hm : V.ncard < m) : Solid F p V I :=
  fun _ hp g e => bd.top hp (h.agree g e) hn hm

lemma Fit.exchange (h : Fit F p V I) (hp : F.P p) (k : F.Allows p a b)
    (na : a ∉ I) (nb : b ∉ I) (ma : a ∈ p.M V) (mb : b ∈ p.M V)
    (ho : z ∉ V) (ha : p a z = z) :
    ∃ q X, F.P q ∧ Gaps p q V ∧ Swap p q a b X ∧ z ∈ X := by
  obtain ⟨X,hz,c⟩ := p.chain a b z
  have av := h.away k na nb ma mb ho ha c hz
  obtain ⟨q,s⟩ := c.block.swap
  exact ⟨q,X,F.swap hp k ⟨c,z,hz,.inl ha⟩ (fun _ i => av (h.sub i)) s,
    s.keepGaps av,s,hz⟩

structure Shift (F : Phase G) (p q : Col G) (V : Set G.V) (I : Set G.C) : Prop where
  good : F.P q
  gaps : Gaps p q V
  eq : EqOnC p q I
  flow : Flow F.L p q V

lemma Shift.trans (h : Shift F p q V I) (k : Shift F q r V I) : Shift F p r V I :=
  ⟨k.good,h.gaps.trans k.gaps,h.eq.trans k.eq,h.flow.trans k.flow⟩

lemma Fit.move (h : Fit F p V I) (hp : F.P p) (k : F.Allows p a b)
    (na : a ∉ I) (nb : b ∉ I) (ma : a ∈ F.L.live p V) (mb : b ∈ F.L.live p V)
    (ho : z ∉ V) (ha : p a z = z) :
    ∃ q, Shift F p q V I ∧ q b z = z := by
  obtain ⟨q,X,hq,g,s,hz⟩ := h.exchange hp k na nb ma.1 mb.1 ho ha
  exact ⟨q,⟨hq,g,s.eqOn na nb,s.flow g ma mb⟩,(s.right hz).trans ha⟩

def Relay (F : Phase G) (p : Col G) (V : Set G.V) (I : Set G.C) :=
  ∃ c ∈ F.L.live p V, c ≠ F.g ∧ c ∈ p.M F.S ∧ c ∉ I

lemma Relay.pair (hp : F.P p) (s : F.S ⊆ V) (e : c ∈ F.L.pair d) (hd : d ∈ p.M V)
    (k : c ∉ I) : Relay F p V I :=
  ⟨c,(F.val hp).release (p.mm s) e hd,fun f => (F.val hp).first d (f ▸ e),
    (F.val hp).old e,k⟩

lemma Solid.move (h : Solid F p V I) (hp : F.P p) (ag : a ≠ F.g) (bg : b ≠ F.g)
    (na : a ∉ I) (nb : b ∉ I) (ma : a ∈ F.L.live p V) (mb : b ∈ F.L.live p V)
    (k : (a ∉ F.L.D ∧ b ∉ F.L.D) ∨ Relay F p V I)
    (ho : z ∉ V) (ha : p a z = z) : ∃ q, Shift F p q V I ∧ q b z = z := by
  have f := h.fit hp
  rcases k with k|⟨c,hc,cg,oc,nc⟩
  · exact f.move hp ⟨fun e => (ag e).elim,fun e => (bg e).elim,.inr (.inr k)⟩ na nb ma mb ho ha
  obtain ⟨q,m,e⟩ := f.move hp
    ⟨fun e => (ag e).elim,fun e => (cg e).elim,.inr (.inl oc)⟩ na nc ma hc ho ha
  have oc' : c ∈ q.M F.S := by rwa [(m.gaps.sub f.sub).me]
  obtain ⟨r,u,l⟩ := (h m.good m.gaps m.eq).move m.good
    ⟨fun e => (cg e).elim,fun e => (bg e).elim,.inl oc'⟩ nc nb
    (by rwa [m.gaps.live]) (by rwa [m.gaps.live]) ho e
  exact ⟨r,m.trans u,l⟩

/-! ## Moving a repeated gap along the path

A gap at the tip is fresh on the preceding prefix. If its colour is
protected, a released reserve can serve as an intermediate colour.
At the last step the two ends can be given the same gap and the edge
can be recoloured directly.
-/

lemma Stem.before (h : Stem F p U V x I) : U ⊆ V \ {x} :=
  fun _ e => ⟨h.sub e,fun k => h.out ((show _ = x from k) ▸ e)⟩

lemma Stem.used (h : Stem F p U V x I) : I ⊆ F.L.live p (V \ {x}) := by
  cases h with
  | start h =>
    rw [insert_sdiff_self_of_notMem h.out]
    exact h.used
  | next h ho ha =>
    rw [insert_sdiff_self_of_notMem ho]
    exact insert_subset ha h.tree.used

lemma Stem.relay (h : Stem F p U V x I) (hp : F.P p) (el : p.El V)
    (ha : p a x = x) (d : a ∈ F.L.D) (b : G.C) :
    Relay F p V (insert b I) := by
  obtain ⟨c,hc,ne⟩ := (F.val hp).pick d b
  have na := el.fresh (sdiff_subset (s := V) (t := {x})) h.tip
    (fun e => e.2 (mem_singleton x)) ha
  exact Relay.pair hp (h.su.trans h.sub) hc ⟨x,h.tip,ha⟩
    (fun e => Rule.pairFree hc na h.used (e.resolve_left ne))

lemma Relay.sub (h : Relay F p V I) (s : V ⊆ W) (u : J ⊆ I) : Relay F p W J := by
  obtain ⟨c,hc,k,e,f⟩ := h
  exact ⟨c,F.L.mono p s hc,k,e,fun h => f (u h)⟩

lemma Stem.fresh (h : Stem F p U V x I) (hp : F.P p) (el : p.El V) (ha : p a x = x) :
    a ∈ F.L.live p V ∧ a ≠ F.g ∧ a ∉ I ∧ a ∉ p.M F.S := by
  have n := el.fresh (sdiff_subset (s := V) (t := {x})) h.tip
    (fun e => e.2 (mem_singleton x)) ha
  have no : a ∉ p.M F.S := fun e => n (p.mm (h.su.trans h.before) e)
  exact ⟨((F.val hp).free no).live ⟨x,h.tip,ha⟩,fun e => no (e.symm ▸ F.gs hp),
    fun e => n (h.used e).1,no⟩

lemma Stem.toTip (h : Stem F p U V x I) (hp : F.P p) (f : Solid F p V I)
    (ho : z ∉ V) (ha : p a z = z) (ma : a ∈ F.L.live p V) (ag : a ≠ F.g)
    (na : a ∉ I) (k : a ∉ F.L.D ∨ Relay F p V I) (hb : p b x = x) :
    ∃ q, F.P q ∧ Stem F q U V x I ∧ Flow F.L p q V ∧ q b x = x ∧ q b z = z := by
  have el := (f.fit hp).el
  obtain ⟨l,g,n,_⟩ := h.fresh hp el hb
  have d : (a ∉ F.L.D ∧ b ∉ F.L.D) ∨ Relay F p V I := by
    by_cases d : b ∈ F.L.D
    · exact .inr ((h.relay hp el hb d b).sub Subset.rfl (subset_insert _ _))
    exact k.imp_left fun e => ⟨e,d⟩
  obtain ⟨q,s,e⟩ := f.move hp ag g na n ma l d ho ha
  exact ⟨q,s.good,h.agree s.gaps s.eq,s.flow,(s.gaps h.tip _).mpr hb,e⟩

lemma Start.same (h : Start F p U y I) (s : Same p q U) : Start F q U y I := by
  cases h with
  | skip ho eq => exact .skip ho eq
  | @reg _ _ x _ a tr hx ho ha e =>
    exact .reg (tr.fix (s.fix (D := ∅))) hx ho (a := a) (by rwa [s.gaps.live]) ((s hx a).trans e)

lemma Stem.same (h : Stem F p U V x I) (s : Same p q (V \ {x})) : Stem F q U V x I := by
  induction h with
  | start h =>
    rw [insert_sdiff_self_of_notMem h.out] at s
    exact .start (h.same s)
  | @next _ _ _ _ a h ho ha e ih =>
    rw [insert_sdiff_self_of_notMem ho] at s
    exact .next (ih (s.sub sdiff_subset)) ho (a := a) (by rwa [s.gaps.live])
      ((s h.tip a).trans e)

/-- Recolour the last edge with the gap shared by its two ends. -/
lemma Bound.finalEdge (bd : Bound F U.ncard (insert z V).ncard) (hp : F.P p)
    (h : Stem F p U V x I) (ho : z ∉ V) (hb : b ∈ F.L.live p V) (e : p b x = z)
    (hx : p a x = x) (hz : p a z = z) : False := by
  have ne : x ≠ z := fun f => ho (f ▸ h.tip)
  obtain ⟨q,s⟩ := (Col.edgeBlock hx hz e).swap
  have hq := F.repaint hp (fun k => h.out (h.su k))
    (fun k => ho (h.sub (h.su k))) ne hx hz e s
  have stay : Same p q (V \ {x}) := s.keep (by
    rintro u ⟨hu,hx⟩ (rfl|f)
    · exact hx rfl
    exact ho ((show u = z from f) ▸ hu))
  have el := bd hq (h.same stay) (.inr ⟨le_rfl,by rw [ncard_insert_of_notMem ho]; omega⟩)
  obtain ⟨w,hw,f⟩ := hb.1
  have nx : w ≠ x := by
    rintro rfl
    exact ne (f.symm.trans e)
  exact nx (el hw h.tip ((stay ⟨hw,nx⟩ b).trans f) ((s.right (.inl rfl)).trans hx))

/-- Push a repetition down the path, one vertex at a time. -/
lemma Bound.push (bd : Bound F U.ncard T.ncard) (hp : F.P p)
    (h : Stem F p U V x I) (r : Run F.L p V x T z) (ho : z ∉ V)
    (hx : p a x = x) (hz : p a z = z) : False := by
  generalize hn : T.ncard - V.ncard = n
  induction n using Nat.strong_induction_on generalizing p V x I a with
  | h n ih =>
    cases r with
    | stop => exact ho h.tip
    | @step _ _ y b _ _ hy hb e r =>
      rcases r.last with ⟨rfl,rfl⟩|out
      · exact bd.finalEdge hp h hy hb e hx hz
      obtain ⟨c,hc⟩ := p.gap y
      have g := h.next hy hb e
      have small := r.lt g.tip out
      have el := bd hp h (.inr ⟨le_rfl,(ncard_le_ncard (subset_insert _ _)).trans_lt small⟩)
      obtain ⟨l,ag,na,_⟩ := h.fresh hp el hx
      have ab : a ≠ b := by
        rintro rfl
        exact hy (e ▸ hx.symm ▸ h.tip)
      have k : a ∉ F.L.D ∨ Relay F p (insert y V) (insert b I) :=
        or_iff_not_imp_left.mpr fun f =>
          (h.relay hp el hx (not_not.mp f) b).sub (subset_insert _ _) Subset.rfl
      obtain ⟨q,hq,gq,t,u,v⟩ := g.toTip hp (bd.path g le_rfl small) out hz
        (F.L.mono p (subset_insert _ _) l) ag (fun i => na (i.resolve_left ab)) k hc
      exact ih _ (by rw [ncard_insert_of_notMem hy] at small ⊢; omega) hq gq
        (r.flow t) out u v rfl

lemma Bound.suffix (bd : Bound F U.ncard T.ncard) (hp : F.P p)
    (h : Stem F p U T z I) (hx : x ∈ T) (ho : x ∉ U) (ne : x ≠ z)
    (ha : p a x = x) (hz : p a z = z) : False := by
  obtain ⟨V,J,g,r⟩ := h.cut hx ho
  exact bd.push hp g r (r.last.resolve_left (fun e => ne e.2)) ha hz

/-! ## Reattaching the path

If the two-colour chain of the last vertex meets the trunk, we can start a
path earlier and use the induction hypothesis for a smaller first coordinate.
Otherwise an exchange on that chain leaves the trunk unchanged.
-/

lemma Start.attach (h : Start F p V u I) (hp : F.P p) (hx : x ∈ V)
    (hy : y ∉ V) (ha : a ∈ F.L.live p V) (e : p a x = y) : ∃ J, Start F p V y J := by
  cases h with
  | skip ho eq =>
    rcases F.shape hp with k|k
    · exact (ho ((eq.symm.trans k) ▸ mem_insert u F.S)).elim
    exact (hy (e ▸ k.1 ha.1 hx)).elim
  | reg tr => exact ⟨_,.reg tr hx hy ha e⟩

def CanReach (F : Phase G) (p : Col G) (V : Set G.V) (x : G.V) :=
  x ∈ V ∨ ∃ W I, Stem F p V W x I

lemma CanReach.next (h : CanReach F p V x) (hp : F.P p) (s : Start F p V u I)
    (ha : a ∈ F.L.live p V) (e : p a x = y) : CanReach F p V y := by
  by_cases hy : y ∈ V
  · exact .inl hy
  right
  rcases h with hx|⟨W,J,w⟩
  · obtain ⟨K,k⟩ := s.attach hp hx hy ha e
    exact ⟨_,_,.start k⟩
  by_cases k : y ∈ W
  · obtain ⟨A,K,r,_⟩ := w.cut k hy
    exact ⟨A,K,r⟩
  exact ⟨_,_,w.next k (F.L.mono p w.sub ha) e⟩

/-- A chain meeting the trunk would give a smaller first coordinate. -/
lemma Bound.graft (bd : Bound F (insert u V).ncard m) (hp : F.P p) (s : Start F p V u I)
    (ha : a ∈ F.L.live p V) (hb : b ∈ F.L.live p V) (ho : z ∉ insert u V)
    (hz : p a z = z) (c : Chain p a b X) (hX : z ∈ X) : insert u V ⊆ Xᶜ := by
  intro x hx (k : x ∈ X)
  have init : CanReach F p V x := by
    rcases hx with rfl|e
    · exact .inr ⟨_,_,.start s⟩
    exact .inl e
  have key : X ⊆ {y | CanReach F p V y} := c.conn.spread (S := {y | CanReach F p V y}) k init (by
    rintro i j _ h _ (e|e)
    · exact CanReach.next h hp s ha e
    exact CanReach.next h hp s hb e)
  rcases key hX with h|⟨W,J,h⟩
  · exact ho (.inr h)
  have f := bd hp h (.inl (by rw [ncard_insert_of_notMem s.out]; omega))
  exact f.fresh h.sub h.tip h.out hz ha.1

lemma Bound.detach (bd : Bound F (insert u V).ncard T.ncard) (hp : F.P p)
    (s : Start F p V u I) (hy : y ∉ insert u V) (hc : c ∈ F.L.live p (insert u V))
    (e : p c u = y) (r : Run F.L p (insert y (insert u V)) y T z)
    (ha : a ∈ p.M (insert u V)) (hz : p a z = z) : False := by
  obtain ⟨J,h⟩ := ((Stem.start s).next hy hc e).run r
  have sub : insert u V ⊆ T := (subset_insert y _).trans r.sub
  have no : z ∉ insert u V := r.last.elim (fun f => f.2 ▸ hy) (fun f k => f (.inr k))
  exact (bd hp h (.inl (by rw [ncard_insert_of_notMem s.out]; omega))).fresh sub h.tip no hz ha

lemma Bound.omit (bd : Bound F (insert u V).ncard m) (hp : F.P p)
    (s : Start F p V u I) (hx : x ∈ V) (hy : y ∉ insert u V)
    (hc : c ∈ F.L.live p V) (e : p c x = y) (ha : a ∈ p.M V) (hz : p a y = y) : False := by
  obtain ⟨J,g⟩ := s.attach hp hx (fun k => hy (.inr k)) hc e
  have el := bd hp (.start g) (.inl (by rw [ncard_insert_of_notMem s.out]; omega))
  exact el.fresh (subset_insert _ _) (mem_insert _ _) g.out hz ha

lemma Fit.mono (h : Fit F p V I) (s : I ⊆ J) : Fit F p V J :=
  ⟨h.sub,h.el,fun _ _ _ _ k na nb => h.link k (fun e => na (s e)) (fun e => nb (s e))⟩

lemma Solid.mono (h : Solid F p V I) (s : I ⊆ J) : Solid F p V J :=
  fun _ hp g e => (h hp g (e.sub s)).mono s

lemma Gaps.pool (h : Gaps p q V) (L : Rule G) (g : G.C) :
    L.pool q V g = L.pool p V g := by rw [Rule.pool,h.live,Rule.pool]

lemma Start.free (s : Start F p V u I) (hp : F.P p) (el : p.El V) (c : G.C) :
    ∃ b ∈ F.L.pool p V F.g, b ∉ insert c I := by
  cases s with
  | skip ho e =>
    have h := F.funds hp
    rw [e,ncard_insert_of_notMem ho] at h
    have := (F.val hp).supply p F.S
    obtain ⟨b,hb,k⟩ := exists_ne_of_one_lt_ncard
      (show 1 < (F.L.pool p F.S F.g).ncard by omega) c
    exact ⟨b,hb,by simpa using k⟩
  | reg tr _ _ ha => exact F.free hp tr el c _

lemma Bound.fromTip (bd : Bound F (insert u V).ncard m) (hp : F.P p)
    (s : Start F p V u I) (hz : z ∉ insert u V) (ea : p a u = u) (ez : p a z = z)
    (hb : b ∈ F.L.pool p V F.g) (nb : b ∉ insert c I) (ne : a ≠ c) :
    ∃ q, Shift F p q (insert u V) (insert c I) ∧ q b z = z := by
  have f := bd.solid s.tree le_rfl
  have el := (f.fit hp).el
  obtain ⟨l,g,n,_⟩ := (Stem.start s).fresh hp el ea
  have relay : (a ∉ F.L.D ∧ b ∉ F.L.D) ∨ Relay F p (insert u V) (insert c I) := by
    by_cases e : a ∈ F.L.D
    · exact .inr ((Stem.start s).relay hp el ea e c)
    exact .inl ⟨e,Rule.poolD hb⟩
  exact (f.mono (subset_insert _ _)).move hp g (Rule.poolG hb)
    (fun e => n (e.resolve_left ne)) nb l (F.L.mono p (subset_insert _ _) hb.1) relay hz ez

lemma Bound.freshen (bd : Bound F (insert u V).ncard m) (hp : F.P p)
    (s : Start F p V u I) (hz : z ∉ insert u V) (ha : a ∈ F.L.pool p V F.g)
    (ez : p a z = z) (c : G.C) :
    ∃ q b, F.P q ∧ Same p q (insert u V) ∧ Flow F.L p q (insert u V) ∧
      b ∈ F.L.pool q V F.g ∧ b ∉ insert c I ∧ q b z = z := by
  have el := (bd.tree hp s.tree le_rfl).sub (subset_insert u V)
  obtain ⟨b,hb,nb⟩ := s.free hp el c
  obtain ⟨X,hzX,k⟩ := p.chain a b z
  have avoid := bd.graft hp s ha.1 hb.1 hz ez k hzX
  obtain ⟨q,r⟩ := k.block.swap
  have permit : F.Allows p a b :=
    ⟨fun e => (Rule.poolG ha e).elim,fun e => (Rule.poolG hb e).elim,
      .inr (.inr ⟨Rule.poolD ha,Rule.poolD hb⟩)⟩
  have hq := F.swap hp permit ⟨k,z,hzX,.inl ez⟩
    (fun _ h e => (avoid (.inr (s.sub h)) e).elim) r
  have same := r.keep avoid
  have sub := subset_insert u V
  exact ⟨q,b,hq,same,r.flow same.gaps (F.L.mono p sub ha.1) (F.L.mono p sub hb.1),
    by rwa [(same.sub sub).gaps.pool],nb,(r.right hzX).trans ez⟩

/-! ## A single edge above a nonempty stem -/

lemma Bound.early (bd : Bound F (insert u V).ncard m) (hp : F.P p)
    (s : Start F p V u I) (hx : x ∈ V) (hy : y ∉ insert u V)
    (hc : c ∈ F.L.live p V) (e : p c x = y) (ha : a ∈ p.M (insert u V)) (hz : p a y = y) :
    False := by
  obtain ⟨w,hw,f⟩ := ha
  rcases hw with rfl|hw
  · have el := (bd.tree hp s.tree le_rfl).sub (subset_insert _ V)
    obtain ⟨b,hb,nb⟩ := s.free hp el c
    have ac : a ≠ c := by
      rintro rfl
      exact hy (.inr (((Col.rev e).symm.trans hz) ▸ hx))
    obtain ⟨q,t,k⟩ := bd.fromTip hp s hy f hz hb nb ac
    have g := t.gaps.sub (subset_insert _ V)
    exact bd.omit t.good (s.agree g (t.eq.sub (subset_insert _ _))) hx hy
      (a := b) (c := c) (by rwa [g.live]) ((t.eq (.inl rfl) _).trans e)
      (by rw [g.me]; exact hb.1.1) k
  exact bd.omit hp s hx hy hc e ⟨_,hw,f⟩ hz

lemma Bound.direct (bd : Bound F (insert u V).ncard m) (hp : F.P p)
    (s : Start F p V u I) (hx : x ∈ V) (hy : y ∉ insert u V)
    (hc : c ∈ F.L.live p (insert u V)) (e : p c x = y) (cg : c ≠ F.g) (cd : c ∉ F.L.D)
    (nc : c ∉ I) (hb : b ∈ F.L.pool p V F.g) (nb : b ∉ I) (hz : p b y = y) : False := by
  have k : F.Allows p b c := ⟨fun h => (Rule.poolG hb h).elim,fun h => (cg h).elim,
    .inr (.inr ⟨Rule.poolD hb,cd⟩)⟩
  obtain ⟨q,X,hq,g,t,inside⟩ := (bd.fit hp s.tree le_rfl).exchange hp k nb nc
    (p.mm (subset_insert _ _) hb.1.1) hc.1 hy hz
  have g' := g.sub (subset_insert u V)
  exact bd.early hq (s.agree g' (t.eqOn nb nc)) hx hy
    (a := c) (c := b) (by rw [g'.live]; exact hb.1)
    ((t.left (t.block.2.mem.mp (e.symm ▸ inside))).trans e)
    (by rw [g.me]; exact hc.1) ((t.right inside).trans hz)

lemma Bound.reservedEdge (bd : Bound F (insert u V).ncard m) (hp : F.P p)
    (s : Start F p V u I) (hx : x ∈ V) (hy : y ∉ insert u V)
    (hc : c ∈ F.L.live p (insert u V)) (e : p c x = y) (cd : c ∈ F.L.D)
    (no : c ∉ F.L.live p V) (hb : b ∈ F.L.pool p V F.g) (nb : b ∉ I)
    (hz : p b y = y) : False := by
  have f := bd.fit hp s.tree le_rfl
  have v := F.val hp
  have cg : c ≠ F.g := fun k => v.absent cd (k.symm ▸ F.gs hp)
  have nc : c ∉ I := fun k => no (s.used k)
  have cm : c ∉ p.M V := fun k => no ((v.free (v.absent cd)).live k)
  have cu : p c u = u := by
    obtain ⟨w,l,k⟩ := hc.1
    rcases l with rfl|l
    · exact k
    exact (cm ⟨w,l,k⟩).elim
  obtain ⟨d,hd,_⟩ := v.pick cd b
  have nd := Rule.pairFree hd cm s.used
  have old := v.old hd
  have dc : d ≠ c := fun k => v.absent cd (k ▸ old)
  have dg : d ≠ F.g := fun k => v.first c (k ▸ hd)
  have dd : d ∉ F.L.D := fun k => v.absent k old
  have k : F.Allows p b d := ⟨fun h => (Rule.poolG hb h).elim,fun h => (dg h).elim,
    .inr (.inl old)⟩
  obtain ⟨q,X,hq,g,t,inside⟩ := f.exchange hp k nb nd
    (p.mm (subset_insert _ _) hb.1.1) (p.mm f.sub old) hy hz
  have qc : q c x = y := (t.diff (fun h => Rule.poolD hb (h ▸ cd)) dc.symm _).trans e
  have k' : F.Allows q d c :=
    ⟨fun h => (dg h).elim,fun h => (cg h).elim,.inl (by rwa [(g.sub f.sub).me])⟩
  obtain ⟨r,Y,hr,j,l,iy⟩ := (bd.fit hq (s.tree.agree g (t.eqOn nb nd)) le_rfl).exchange hq
    k' nd nc (by rw [g.me]; exact p.mm f.sub old) (by rw [g.me]; exact hc.1)
    hy ((t.right inside).trans hz)
  have gaps := g.trans j
  have er : r d x = y := (l.left (l.block.2.mem.mp (qc.symm ▸ iy))).trans qc
  have sr := s.agree (gaps.sub (subset_insert _ _)) ((t.eqOn nb nd).trans (l.eqOn nd nc))
  have rb : b ∈ F.L.pool r V F.g := by rwa [(gaps.sub (subset_insert _ V)).pool]
  have ndv : d ∉ F.L.live p V := fun k => cm (k.2 c hd)
  have bn : b ∉ insert d I :=
    fun h => nb (h.resolve_left (fun w => ndv (w ▸ hb.1)))
  obtain ⟨o,m,wo⟩ := bd.fromTip hr sr hy ((gaps (.inl rfl) _).mpr cu)
    ((l.right iy).trans ((t.right inside).trans hz)) rb bn dc.symm
  have all := gaps.trans m.gaps
  exact bd.direct m.good (sr.agree (m.gaps.sub (subset_insert _ _)) (m.eq.sub (subset_insert _ _)))
    hx hy (by rw [all.live]; exact v.release (p.mm f.sub) hd hc.1)
    ((m.eq (.inl rfl) _).trans er) dg dd nd (by rwa [(m.gaps.sub (subset_insert _ V)).pool]) nb wo

lemma Bound.atTip (bd : Bound F U.ncard T.ncard) (hp : F.P p)
    (h : Stem F p U V x I) (r : Run F.L p V x T z) (ho : z ∉ V)
    (ha : a ∈ F.L.pool p V F.g) (na : a ∉ I) (hz : p a z = z) : False := by
  obtain ⟨b,hb⟩ := p.gap x
  obtain ⟨q,hq,w,t,f,e⟩ := h.toTip hp (bd.path h le_rfl (r.lt h.tip ho)) ho hz
    ha.1 (Rule.poolG ha) na (.inl (Rule.poolD ha)) hb
  exact bd.push hq w (r.flow t) ho f e

lemma Rule.poolMono (h : a ∈ L.pool p V g) (s : V ⊆ W) : a ∈ L.pool p W g :=
  ⟨L.mono p s h.1,h.2⟩

lemma Bound.normal (bd : Bound F (insert u V).ncard T.ncard) (hp : F.P p)
    (s : Start F p V u I) (hx : x ∈ V) (hy : y ∉ insert u V)
    (hc : c ∈ F.L.live p (insert u V)) (e : p c x = y)
    (r : Run F.L p (insert y (insert u V)) y T z) (ha : a ∈ F.L.pool p V F.g)
    (hz : p a z = z) : False := by
  have ho : z ∉ insert u V := r.last.elim (fun f => f.2 ▸ hy) (fun f h => f (.inr h))
  obtain ⟨q,b,hq,k,flow,hb,nb,ez⟩ := bd.freshen hp s ho ha hz c
  have g := s.same (k.sub (subset_insert _ _))
  have h : c ∈ F.L.live q (insert u V) := by rwa [k.gaps.live]
  have eq := (k (.inr hx) c).trans e
  rcases r.last with ⟨rfl,rfl⟩|out
  · by_cases l : c ∈ F.L.live q V
    · exact bd.early hq g hx hy l eq (q.mm (subset_insert _ _) hb.1.1) ez
    have bn : b ∉ I := fun j => nb (.inr j)
    by_cases d : c ∈ F.L.D
    · exact bd.reservedEdge hq g hx hy h eq d l hb bn ez
    have cg : c ≠ F.g := fun j => l (j.symm ▸ F.L.mono q g.sub (F.gl hq))
    exact bd.direct hq g hx hy h eq cg d (fun i => l (g.used i)) hb bn ez
  exact bd.atTip hq (.start (.reg g.tree (.inr hx) hy h eq)) (r.flow (flow.sub (subset_insert _ _)))
    out (Rule.poolMono hb ((subset_insert _ _).trans (subset_insert _ _))) nb ez

lemma Bound.lastTrunk (bd : Bound F (insert u V).ncard T.ncard) (hp : F.P p)
    (s : Start F p V u I) (hx : x ∈ V) (hy : y ∉ insert u V)
    (hc : c ∈ F.L.live p (insert u V)) (e : p c x = y)
    (r : Run F.L p (insert y (insert u V)) y T z) (ha : p a u = u) (hz : p a z = z) :
    False := by
  have ho : z ∉ insert u V := r.last.elim (fun f => f.2 ▸ hy) (fun f h => f (.inr h))
  have el := bd.tree hp s.tree le_rfl
  obtain ⟨b,hb,nb⟩ := s.free hp (el.sub (subset_insert _ _)) F.g
  obtain ⟨q,m,ez⟩ := bd.fromTip hp s ho ha hz hb nb ((Stem.start s).fresh hp el ha).2.1
  obtain ⟨d,hd,f⟩ := m.flow Subset.rfl hc x
  have g := m.gaps.sub (subset_insert _ V)
  exact bd.normal m.good (s.agree g (m.eq.sub (subset_insert _ _))) hx hy hd (f.trans e)
    (r.flow (m.flow.sub (subset_insert _ _))) (by rwa [g.pool]) ez

/-- Two colours that become available together can be permuted even on
the part of the tree constructed after their release. -/
def Together (F : Phase G) (p : Col G) (a b : G.C) :=
  ∀ ⦃W⦄, F.S ⊆ W → (a ∈ F.L.live p W ↔ b ∈ F.L.live p W)

lemma Together.gt (hp : F.P p) : Together F p F.g F.t :=
  fun _ s => iff_of_true (F.L.mono p s (F.gl hp)) (F.L.mono p s (F.tl hp))
lemma Together.pair (hp : F.P p) (k : b ∈ F.L.pair a) : Together F p a b := by
  have v := F.val hp
  have f := v.free (v.absent (v.owner k))
  exact fun _ s => ⟨fun e => v.release (p.mm s) k e.1,fun e => f.live (e.2 a k)⟩

lemma Together.edge (h : Together F p a b) (s : Swap p q a b X)
    (sub : F.S ⊆ V) (g : Gaps p q V) (hc : c ∈ F.L.live p V) (x : G.V) :
    ∃ d ∈ F.L.live q V, q d x = p c x := by
  rw [g.live]
  rcases s.symm.or c x with k|⟨rfl,k⟩|⟨rfl,k⟩
  · exact ⟨_,hc,k.symm⟩
  · exact ⟨_,(h sub).mp hc,k.symm⟩
  exact ⟨_,(h sub).mpr hc,k.symm⟩

lemma Together.tree (h : Together F p a b) (s : Swap p q a b X) (g : Gaps p q V)
    (tr : Tree F.L p F.Y V I) : Grow F.L q F.Y V := by
  induction tr with
  | root => exact .root ..
  | @add W _ x _ _ tr hx hy hc e ih =>
    have f := g.sub (subset_insert _ W)
    obtain ⟨d,hd,k⟩ := h.edge s (F.sy.trans tr.sub) f hc x
    exact (ih f).add hx hy hd (k.trans e)

lemma Together.start (h : Together F p a b) (s : Swap p q a b X) (g : Gaps p q V)
    (r : Start F p V u I) : ∃ J, Start F q V u J := by
  cases r with
  | skip ho e => exact ⟨_,.skip ho e⟩
  | @reg _ _ x _ _ tr hx ho hc e =>
    obtain ⟨d,hd,k⟩ := h.edge s (F.sy.trans tr.sub) g hc x
    exact ⟨_,.reg (h.tree s g tr).choose_spec hx ho hd (k.trans e)⟩

lemma Bound.togetherFit (bd : Bound F n m) (hp : F.P p) (tr : Tree F.L p F.Y V I)
    (hn : V.ncard ≤ n) (h : Together F p a b) (ha : a ∈ F.L.live p V)
    (hb : b ∈ F.L.live p V) (k : F.Allows p a b) (ho : z ∉ V) (hz : p a z = z) :
    ∃ q X, F.P q ∧ Gaps p q V ∧ Swap p q a b X ∧ z ∈ X := by
  induction tr with
  | root =>
    exact (Fit.seed hp).exchange hp k (notMem_empty _) (notMem_empty _) ha.1 hb.1 ho hz
  | @add W J x y c tr hx hy hc e ih =>
    have sub := subset_insert y W
    have f := bd.fit hp (tr.add hx hy hc e) hn
    by_cases old : a ∈ F.L.live p W
    · have old' := (h (F.sy.trans tr.sub)).mp old
      obtain ⟨q,X,hq,g,s,iz⟩ := ih ((ncard_le_ncard sub).trans hn) old old' (fun i => ho (.inr i))
      have clear (d) (hd : d ∈ p.M W) : p d y ≠ y := fun fy =>
        f.el.fresh sub (.inl rfl) hy fy hd
      refine ⟨q,X,hq,?_,s,iz⟩
      rintro w (rfl|hw) d
      · have l := clear _ old.1
        have j := clear _ old'.1
        rcases s.or d w with e|⟨rfl,e⟩|⟨rfl,e⟩ <;> simp [e,l,j]
      exact g hw d
    have old' := mt (h (F.sy.trans tr.sub)).mpr old
    have used := insert_subset hc tr.used
    exact f.exchange hp k (fun i => old (used i)) (fun i => old' (used i)) ha.1 hb.1 ho hz

lemma Bound.together (bd : Bound F (insert u V).ncard T.ncard) (hp : F.P p)
    (s : Start F p V u I) (hx : x ∈ V) (hy : y ∉ insert u V)
    (hc : c ∈ F.L.live p (insert u V)) (e : p c x = y)
    (r : Run F.L p (insert y (insert u V)) y T z) (ha : a ∈ F.L.live p V)
    (hz : p a z = z) (hb : b ∈ F.L.pool p V F.g) (k : F.Allows p a b) (h : Together F p a b) :
    False := by
  have ho : z ∉ insert u V := r.last.elim (fun f => f.2 ▸ hy) (fun f i => f (.inr i))
  have sub := subset_insert u V
  have l := F.L.mono p sub ha
  have j := F.L.mono p sub hb.1
  obtain ⟨q,X,hq,g,t,iz⟩ := bd.togetherFit hp s.tree le_rfl h l j k ho hz
  have f := t.flow g l j
  obtain ⟨d,hd,eq⟩ := f Subset.rfl hc x
  obtain ⟨J,w⟩ := h.start t (g.sub sub) s
  exact bd.normal hq w hx hy hd (eq.trans e) (r.flow (f.sub (subset_insert _ _)))
    (by rwa [(g.sub sub).pool]) ((t.right iz).trans hz)

/-! ## Release times

A repeated reserved colour can be moved to its owner when that owner
first becomes missing. If this never happens before the last vertex,
the colour is unused on the entire prefix.
-/

lemma Bound.released (bd : Bound F (insert u V).ncard T.ncard) (hp : F.P p)
    (s : Start F p V u I) (hx : x ∈ V) (hy : y ∉ insert u V)
    (hc : c ∈ F.L.live p (insert u V)) (e : p c x = y)
    (r : Run F.L p (insert y (insert u V)) y T z) (ha : a ∈ F.L.live p V)
    (hz : p a z = z) : False := by
  have v := F.val hp
  by_cases ag : a = F.g
  · subst a
    have k : F.t ∈ F.L.pool p V F.g :=
      ⟨F.L.mono p s.sub (F.tl hp),fun h => h.elim F.ne (fun f => v.absent f (F.ht hp))⟩
    exact bd.together hp s hx hy hc e r ha hz k (F.gt hp) (.gt hp)
  by_cases ad : a ∈ F.L.D
  · obtain ⟨b,hb,_⟩ := v.pick ad F.g
    have k : F.Allows p a b :=
      ⟨fun h => (ag h).elim,fun h => (v.first a (h ▸ hb)).elim,.inr (.inl (v.old hb))⟩
    exact bd.together hp s hx hy hc e r ha hz (v.poolPair s.sub hb ha.1) k (.pair hp hb)
  exact bd.normal hp s hx hy hc e r ⟨ha,fun f => f.elim ag ad⟩ hz

lemma Rule.blocked (ha : a ∈ p.M V) (k : a ∉ L.live p V) : ∃ d, a ∈ L.pair d ∧ d ∉ p.M V :=
  Classical.byContradiction fun h => k ⟨ha,fun d f => Classical.byContradiction fun e =>
    h ⟨d,f,e⟩⟩

lemma Bound.due (bd : Bound F U.ncard T.ncard) (hp : F.P p)
    (h : Stem F p U T z I) (k : a ∈ F.L.pair d) (hd : d ∉ p.M U)
    (l : d ∈ p.M (T \ {z})) (hz : p a z = z) : False := by
  obtain ⟨x,⟨hx,ne⟩,e⟩ := l
  obtain ⟨W,J,g,r⟩ := h.cut hx (fun i => hd ⟨x,i,e⟩)
  have ho := r.last.resolve_left (fun f => ne f.2)
  have f := bd.top hp g le_rfl (r.lt g.tip ho)
  obtain ⟨dl,dg,nd,_⟩ := g.fresh hp f.el e
  have v := F.val hp
  have al := v.release (p.mm f.sub) k dl.1
  have permit : F.Allows p a d :=
    ⟨fun i => (v.first d (i ▸ k)).elim,fun i => (dg i).elim,.inl (v.old k)⟩
  have n := f.el.fresh (sdiff_subset (s := W) (t := {x})) g.tip
    (fun i => i.2 (mem_singleton x)) e
  obtain ⟨q,m,b⟩ := f.move hp permit (Rule.pairFree k n g.used) nd al dl ho hz
  exact bd.push m.good (g.agree m.gaps m.eq) (r.flow m.flow) ho ((m.gaps g.tip d).mpr e) b

lemma Bound.stalled (bd : Bound F U.ncard (insert z W).ncard) (hp : F.P p)
    (h : Stem F p U W x I) (ho : z ∉ W) (hc : c ∈ F.L.live p W)
    (e : p c x = z) (k : a ∈ F.L.pair d) (hd : d ∉ p.M W)
    (hz : p a z = z) : False := by
  have f := bd.top hp h le_rfl (by rw [ncard_insert_of_notMem ho]; omega)
  obtain ⟨b,hb⟩ := p.gap x
  obtain ⟨bl,bg,nb,_⟩ := h.fresh hp f.el hb
  have v := F.val hp
  have permit : F.Allows p a b :=
    ⟨fun i => (v.first d (i ▸ k)).elim,fun i => (bg i).elim,.inl (v.old k)⟩
  have na := Rule.pairFree k hd h.tree.used
  obtain ⟨q,X,hq,g,t,iz⟩ := f.exchange hp permit na nb (p.mm f.sub (v.old k)) bl.1 ho hz
  have ca : c ≠ a := fun i => hd (hc.2 d (i.symm ▸ k))
  have cb : c ≠ b := fun i => ho (((show p c x = x from i.symm ▸ hb).symm.trans e) ▸ h.tip)
  exact bd.finalEdge hq (h.agree g (t.eqOn na nb)) ho (by rwa [g.live])
    ((t.diff ca cb _).trans e) ((g h.tip b).mpr hb) ((t.right iz).trans hz)

lemma Run.pred (h : Run L p V x T z) : (V = T ∧ x = z) ∨
    ∃ W w c, Run L p V x W w ∧ z ∉ W ∧ c ∈ L.live p W ∧ p c w = z ∧ T = insert z W := by
  induction h with
  | stop => exact .inl ⟨rfl,rfl⟩
  | step ho ha e _ ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|⟨W,w,c,r,k,l,f,g⟩
    · exact ⟨_,_,_,.stop,ho,ha,e,rfl⟩
    exact ⟨W,w,c,.step ho ha e r,k,l,f,g⟩

lemma Bound.stuck (bd : Bound F (insert u V).ncard (insert y (insert u V)).ncard)
    (hp : F.P p) (s : Start F p V u I) (hx : x ∈ V) (hy : y ∉ insert u V)
    (hc : c ∈ F.L.live p (insert u V)) (e : p c x = y)
    (k : a ∈ F.L.pair d) (hd : d ∉ p.M (insert u V)) (hz : p a y = y) : False := by
  have f := bd.fit hp s.tree le_rfl
  obtain ⟨b,hb,nb⟩ := s.free hp (f.el.sub (subset_insert _ _)) c
  have v := F.val hp
  have permit : F.Allows p a b :=
    ⟨fun i => (v.first d (i ▸ k)).elim,fun i => (Rule.poolG hb i).elim,.inl (v.old k)⟩
  have na := Rule.pairFree k hd (insert_subset hc s.tree.used)
  obtain ⟨q,X,hq,g,t,iz⟩ := (f.mono (subset_insert c I)).exchange hp permit na nb
    (p.mm f.sub (v.old k)) (p.mm (subset_insert _ _) hb.1.1) hy hz
  have w := g.sub (subset_insert u V)
  have eq := t.eqOn na nb
  exact bd.normal hq (s.agree w (eq.sub (subset_insert _ _))) hx hy (by rwa [g.live])
    ((eq (.inl rfl) _).trans e) .stop (by rwa [w.pool]) ((t.right iz).trans hz)

lemma Bound.waiting (bd : Bound F (insert u V).ncard T.ncard) (hp : F.P p)
    (s : Start F p V u I) (hx : x ∈ V) (hy : y ∉ insert u V)
    (hc : c ∈ F.L.live p (insert u V)) (e : p c x = y)
    (r : Run F.L p (insert y (insert u V)) y T z)
    (k : a ∈ F.L.pair d) (hd : d ∉ p.M V) (hz : p a z = z) : False := by
  have st := Stem.start (Start.reg s.tree (.inr hx) hy hc e)
  by_cases old : d ∈ p.M (insert u V)
  · have f := bd.fit hp s.tree le_rfl
    have v := F.val hp
    have al := v.release (p.mm f.sub) k old
    have dl := (v.free (v.absent (v.owner k))).live old
    have dg : d ≠ F.g := fun b => hd (b.symm ▸ p.mm s.sub (F.gs hp))
    have permit : F.Allows p a d :=
      ⟨fun i => (v.first d (i ▸ k)).elim,fun i => (dg i).elim,.inl (v.old k)⟩
    have ho : z ∉ insert u V := r.last.elim (fun w => w.2 ▸ hy) (fun w h => w (.inr h))
    obtain ⟨q,m,b⟩ := f.move hp permit (Rule.pairFree k hd s.used) (fun i => hd (s.used i).1)
      al dl ho hz
    obtain ⟨w,l,g⟩ := old
    have du : p d u = u := by
      rcases l with rfl|l
      · exact g
      exact (hd ⟨w,l,g⟩).elim
    obtain ⟨c',ac,eq⟩ := m.flow Subset.rfl hc x
    exact bd.lastTrunk m.good (s.agree (m.gaps.sub (subset_insert _ _)) m.eq) hx hy ac
      (eq.trans e) (r.flow (m.flow.sub (subset_insert _ _))) ((m.gaps (.inl rfl) _).mpr du) b
  by_cases l : d ∈ p.M (T \ {z})
  · exact bd.due hp (st.run r).choose_spec k old l hz
  rcases r.pred with ⟨rfl,rfl⟩|⟨W,w,b,r',ho,hb,f,rfl⟩
  · exact bd.stuck hp s hx hy hc e k old hz
  rw [insert_sdiff_self_of_notMem ho] at l
  exact bd.stalled hp (st.run r').choose_spec ho hb f k l hz

lemma Bound.internal (bd : Bound F (insert u V).ncard T.ncard) (hp : F.P p)
    (s : Start F p V u I) (hx : x ∈ insert u V) (hy : y ∉ insert u V)
    (hc : c ∈ F.L.live p (insert u V)) (e : p c x = y)
    (r : Run F.L p (insert y (insert u V)) y T z)
    (ha : a ∈ p.M (insert u V)) (hz : p a z = z) : False := by
  rcases hx with rfl|hx
  · exact bd.detach hp s hy hc e r ha hz
  obtain ⟨w,hw,f⟩ := ha
  rcases hw with rfl|hw
  · exact bd.lastTrunk hp s hx hy hc e r f hz
  by_cases k : a ∈ F.L.live p V
  · exact bd.released hp s hx hy hc e r k hz
  obtain ⟨d,b,l⟩ := Rule.blocked (show a ∈ p.M V from ⟨w,hw,f⟩) k
  exact bd.waiting hp s hx hy hc e r b l hz

lemma Start.prev (s : Start F p U y I) (hp : F.P p) (h : U ≠ F.S) :
    ∃ V u J, U = insert u V ∧ Start F p V u J := by
  cases s with
  | skip => exact (h rfl).elim
  | reg tr =>
    cases tr with
    | root =>
      obtain ⟨_,u,ho,e⟩ := (F.shape hp).resolve_left h
      exact ⟨_,_,_,e,.skip ho e⟩
    | add tr hx hy ha e => exact ⟨_,_,_,rfl,.reg tr hx hy ha e⟩

lemma Bound.trunk (bd : Bound F U.ncard T.ncard) (hp : F.P p)
    (s : Start F p U y I) (r : Run F.L p (insert y U) y T z)
    (ha : a ∈ p.M U) (hz : p a z = z) (k : U ≠ F.S) : False := by
  obtain ⟨V,u,J,rfl,t⟩ := s.prev hp k
  generalize f : insert u V = W at s
  cases s with
  | skip => exact k f
  | reg tr hx hy hc e =>
    subst W
    exact bd.internal hp t hx hy hc e r ha hz

/-! ## The path starts right at S -/

lemma Start.first (s : Start F p F.S y I) :
    (I = ∅ ∧ F.Y = insert y F.S) ∨
    ∃ x ∈ F.S, ∃ c ∈ F.L.live p F.S, p c x = y ∧ F.Y = F.S ∧ I = {c} := by
  generalize k : F.S = W at s
  cases s with
  | skip ho e => exact .inl ⟨rfl,e⟩
  | @reg _ J x _ c tr hx ho hc e =>
    subst W
    have eq := Subset.antisymm tr.sub F.sy
    have d := tr.size
    rw [eq] at d
    have z : J = ∅ := (eq_of_subset_of_ncard_le (empty_subset J) (by omega)).symm
    exact .inr ⟨x,hx,c,hc,e,eq,by simp [z]⟩

lemma Bound.firstEdge (hp : F.P p) (s : Start F p F.S y I)
    (ha : a ∈ p.M F.S) (ag : a ≠ F.g) (hz : p a y = y) : False := by
  rcases s.first with ⟨_,eq⟩|⟨x,hx,c,hc,e,_,_⟩
  · exact (show p.El (insert y F.S) by rw [← eq]; exact F.el hp).fresh
      (subset_insert _ _) (mem_insert _ _) s.out hz ha
  obtain ⟨b,bg,hb⟩ := F.spare hp hx
  have mb : b ∈ p.M F.S := ⟨x,hx,hb⟩
  have k : F.Allows p a b := ⟨fun i => (ag i).elim,fun i => (bg i).elim,.inl ha⟩
  obtain ⟨q,X,hq,g,t,iy⟩ := (Fit.base hp ∅).exchange hp k (notMem_empty _) (notMem_empty _)
    ha mb s.out hz
  have ca : c ≠ a := by
    rintro rfl
    exact s.out (((Col.rev e).symm.trans hz) ▸ hx)
  have cb : c ≠ b := fun i => s.out (((show p c x = x from i.symm ▸ hb).symm.trans e) ▸ hx)
  exact (F.link hq).edge hx s.out ((g hx b).mpr hb) ((t.diff ca cb x).trans e)
    (by rw [g.me]; exact hc.1) ((t.right iy).trans hz)

lemma Phase.ready (hp : F.P p) (ha : a ∈ F.L.live p F.S) (ag : a ≠ F.g) :
    a ∈ F.L.pool p F.S F.g :=
  ⟨ha,fun f => f.elim ag (fun k => (F.val hp).absent k ha.1)⟩

lemma Bound.firstUsed (bd : Bound F F.S.ncard T.ncard) (hp : F.P p)
    (hx : x ∈ F.S) (hy : y ∉ F.S) (eq : F.Y = F.S) (e : p a x = y)
    (r : Run F.L p (insert y F.S) y T z) (ho : z ∉ insert y F.S)
    (ha : a ∈ F.L.live p F.S) (ag : a ≠ F.g) (hz : p a z = z) : False := by
  obtain ⟨b,hb,bg,ne,alt⟩ := F.guard hp ha ag hx (fun h => hy (e ▸ h))
  have k : F.Allows p a b := ⟨fun i => (ag i).elim,fun i => (bg i).elim,.inl ha.1⟩
  obtain ⟨X,iz,c⟩ := p.chain a b z
  have path : Path p a b X := ⟨c,z,iz,.inl hz⟩
  have av := (Fit.base hp ∅).away k (notMem_empty _) (notMem_empty _) ha.1 hb.1
    (fun i => ho (.inr i)) hz c iz
  have ox : x ∉ X := by
    rcases alt with f|⟨cl,one⟩
    · exact fun h => (av hx h).2 f
    obtain ⟨u,hu,l⟩ := hb.1
    exact fun h => one.noOther (F.es hp) cl hu l path.flip (fun i => (av hu i).2 l) h hx
  obtain ⟨q,t⟩ := c.block.swap
  have hq := F.swap hp k path av t
  have g := t.keepGaps av
  have tr : Tree F.L q F.Y F.S ∅ := by rw [eq]; exact .root
  have l : a ∈ F.L.live q F.S := by rwa [g.live]
  have j : b ∈ F.L.live q F.S := by rwa [g.live]
  exact bd.atTip hq (.start (.reg tr hx hy l ((t.out ox a).trans e)))
    (r.flow ((t.flow g ha hb).sub (subset_insert _ _))) ho
    (Rule.poolMono (Phase.ready hq j bg) (subset_insert _ _))
    (by simpa using ne) ((t.right iz).trans hz)

lemma Bound.startFree (bd : Bound F F.S.ncard T.ncard) (hp : F.P p)
    (s : Start F p F.S y I) (r : Run F.L p (insert y F.S) y T z)
    (ha : a ∈ p.M F.S) (ag : a ≠ F.g) (hz : p a z = z) : False := by
  obtain ⟨rfl,rfl⟩|ho := r.last
  · exact Bound.firstEdge hp s ha ag hz
  by_cases l : a ∈ F.L.live p F.S
  · by_cases k : a ∈ I
    · rcases s.first with ⟨m,_⟩|⟨x,hx,c,_,e,eq,m⟩
      · exact (notMem_empty _ (m ▸ k)).elim
      have ac : a = c := show a ∈ ({c} : Set G.C) from m ▸ k
      subst c
      exact bd.firstUsed hp hx s.out eq e r ho l ag hz
    exact bd.atTip hp (.start s) r ho (Rule.poolMono (Phase.ready hp l ag) (subset_insert _ _)) k hz
  obtain ⟨d,k,nd⟩ := Rule.blocked ha l
  by_cases u : d ∈ p.M (T \ {z})
  · exact bd.due hp ((Stem.start s).run r).choose_spec k nd u hz
  obtain ⟨W,w,b,r',h,hb,e,rfl⟩ := r.pred.resolve_left (fun f => ho (f.2 ▸ mem_insert _ _))
  rw [insert_sdiff_self_of_notMem h] at u
  exact bd.stalled hp ((Stem.start s).run r').choose_spec h hb e k u hz

lemma Bound.start (bd : Bound F F.S.ncard T.ncard) (hp : F.P p)
    (s : Start F p F.S y I) (r : Run F.L p (insert y F.S) y T z)
    (ha : a ∈ p.M F.S) (hz : p a z = z) : False := by
  by_cases ag : a = F.g
  · subst a
    have ho : z ∉ F.S := r.last.elim (fun f => f.2 ▸ s.out) (fun f h => f (.inr h))
    obtain ⟨q,X,hq,g,t,iz⟩ := (Fit.base hp ∅).exchange hp (F.gt hp)
      (notMem_empty _) (notMem_empty _) ha (F.ht hp) ho hz
    obtain ⟨J,w⟩ := (Together.gt hp).start t g s
    exact bd.startFree hq w (r.flow ((t.flow g (F.gl hp) (F.tl hp)).sub (subset_insert _ _)))
      (F.ht hq) F.ne ((t.right iz).trans hz)
  exact bd.startFree hp s r ha ag hz

lemma Bound.prove (bd : Bound F U.ncard T.ncard) (hp : F.P p)
    (h : Stem F p U T z I) : p.El T := by
  have el := bd.before hp h
  have eq : insert z (T \ {z}) = T :=
    Subset.antisymm (insert_subset h.tip sdiff_subset)
      (fun x hx => (eq_or_ne x z).imp_right fun e => ⟨hx,e⟩)
  rw [← eq]
  apply el.insert
  rintro a hz ⟨x,⟨hx,ne⟩,e⟩
  by_cases k : x ∈ U
  · obtain ⟨y,J,s,r⟩ := h.split
    by_cases w : U = F.S
    · subst U
      exact bd.start hp s r ⟨x,k,e⟩ hz
    exact bd.trunk hp s r ⟨x,k,e⟩ hz w
  exact bd.suffix hp h hx k ne e hz

lemma Stem.el (h : Stem F p U T z I) (hp : F.P p) : p.El T := by
  generalize hn : U.ncard = n
  induction n using Nat.strong_induction_on generalizing p U T z I with
  | h n ih =>
    generalize hm : T.ncard = m
    induction m using Nat.strong_induction_on generalizing p U T z I with
    | h m jh =>
      refine Bound.prove ?_ hp h
      rintro q W V w J hq k (small|⟨s,t⟩)
      · exact ih _ (by omega) k hq rfl
      by_cases f : W.ncard < n
      · exact ih _ f k hq rfl
      exact jh _ (by omega) k hq (by omega) rfl

theorem Phase.elementary (hp : F.P p) (h : Grow F.L p F.Y T) : p.El T := by
  obtain ⟨I,k⟩ := h
  cases k with
  | root => exact F.el hp
  | add t hx hy ha e => exact (Stem.start (.reg t hx hy ha e)).el hp

end ElementaryPrefixes

section Crossings

/-! ## Two crossings

The two exterior paths will be tracked by their endpoint pairs. In this
relation loops at the terminals record missing colours. Separating both
terminals from the two starting vertices needs two different pairs.
-/

structure Fork (G : Board) where
  A : Set G.V
  K : G.V → G.V → Prop
  u : G.V
  v : G.V
  ne : u ≠ v
  left : K u u
  right : K v v
  force : ∀ ⦃W : Set G.V⦄, A ⊆ W → (∀ ⦃i j⦄, i ∈ W → K i j → j ∈ W) → u ∈ W ∧ v ∈ W
  two : ∀ ⦃W : Set G.V⦄, A ⊆ W → u ∉ W → v ∉ W → ∀ x y,
    ∃ i ∈ W, ∃ j ∉ W, K i j ∧ (i ≠ x ∨ j ≠ y)

def Col.outer (p : Col G) (S : Set G.V) (D : Set G.C) (x y : G.V) :=
  (x ∉ S ∨ y ∉ S) ∧ ∃ c ∈ D, p c x = y

structure Arm (p : Col G) (a b : G.C) (S : Set G.V) (x : G.V) (X : Set G.V) : Prop where
  base : x ∈ S
  tip : p b x ∈ X
  cell : Cell p a b S X

lemma Exit.arm (h : Exit p a b S x X z) : Arm p a b S x X := ⟨h.base,h.tip,h.cell⟩

lemma Exit.apart (h : Exit p a b S x X u) (k : Arm p a b S y Y) (ne : x ≠ y) :
    Disjoint (insert x X) (insert y Y) := by
  apply disjoint_left.mpr
  rintro w (rfl|hw) (rfl|hv)
  · exact ne rfl
  · exact k.cell.out hv h.base
  · exact h.cell.out hw k.base
  have eq := k.cell.unique h.cell hv hw
  exact ne (h.unique k.base (eq ▸ k.tip)).symm

lemma Col.outerAdj (o : x ∉ S ∨ y ∉ S) (ha : a ∈ D) (hb : b ∈ D)
    (e : p.Adj a b x y) : p.outer S D x y :=
  ⟨o,e.elim (fun k => ⟨a,ha,k⟩) (fun k => ⟨b,hb,k⟩)⟩

lemma Arm.into (h : Arm p a b S x X) (ha : a ∈ D) (hb : b ∈ D)
    (hx : x ∈ W) (cl : ∀ ⦃i j⦄, i ∈ W → p.outer S D i j → j ∈ W) : X ⊆ W :=
  h.cell.conn.spread h.tip (cl hx ⟨.inr (h.cell.out h.tip),b,hb,rfl⟩)
    (fun _ _ hi k _ e => cl k (Col.outerAdj (.inl (h.cell.out hi)) ha hb e))

lemma Arm.cross (h : Arm p a b S x X) (ha : a ∈ D) (hb : b ∈ D)
    (hx : x ∈ W) (hu : u ∈ X) (ho : u ∉ W) :
    ∃ i ∈ W, i ∈ insert x X ∧ ∃ j ∉ W, p.outer S D i j := by
  by_cases k : p b x ∈ W
  · obtain ⟨i,hi,l,j,_,m,e⟩ := h.cell.conn.cut h.tip k hu ho
    exact ⟨i,l,.inr hi,j,m,Col.outerAdj (.inl (h.cell.out hi)) ha hb e⟩
  exact ⟨x,hx,.inl rfl,p b x,k,.inr (h.cell.out h.tip),b,hb,rfl⟩

lemma Exit.cross (h : Exit p a b S x X z) (k : Arm p a b S y Y) (ne : x ≠ y)
    (ha : a ∈ D) (hb : b ∈ D) (sub : ({x,y} : Set G.V) ⊆ W) (hu : u ∈ X) (ho : u ∉ W)
    (hv : v ∈ Y) (hp : v ∉ W) (w r : G.V) :
    ∃ i ∈ W, ∃ j ∉ W, p.outer S D i j ∧ (i ≠ w ∨ j ≠ r) := by
  obtain ⟨i,hi,ix,j,hj,l⟩ := h.arm.cross ha hb (sub (.inl rfl)) hu ho
  by_cases e : i = w
  · obtain ⟨i',hi',iy,j',hj',l'⟩ := k.cross ha hb (sub (.inr rfl)) hv hp
    exact ⟨i',hi',j',hj',l',.inl fun f => disjoint_left.mp (h.apart k ne) ix
      ((f.trans e.symm) ▸ iy)⟩
  exact ⟨i,hi,j,hj,l,.inl e⟩

def Exit.fork (h : Exit p a b S x X u) (k : Exit p a b S y Y v) (ne : x ≠ y)
    (ha : a ∈ D) (hb : b ∈ D) : Fork G where
  A := {x,y}
  K := p.outer S D
  u := u
  v := v
  ne := fun eq => disjoint_left.mp (h.apart k.arm ne) (.inr h.mem) (.inr (eq.symm ▸ k.mem))
  left := Col.outerAdj (.inl h.outEnd) ha hb h.last
  right := Col.outerAdj (.inl k.outEnd) ha hb k.last
  force := fun _ s c => ⟨h.arm.into ha hb (s (.inl rfl)) c h.mem,
    k.arm.into ha hb (s (.inr rfl)) c k.mem⟩
  two := fun _ s o e => h.cross k.arm ne ha hb s h.mem o k.mem e

lemma Path.parallel (h : Path p a b X) (hi : x ∈ X) (e : p a x = y)
    (f : p b x = y) : x = y := by
  have shut : p.Block a b {x,y} := by
    constructor
    · rintro w (rfl|hw)
      · rw [e]; exact .inr rfl
      rw [show w = y from hw,Col.rev e]; exact .inl rfl
    rintro w (rfl|hw)
    · rw [f]; exact .inr rfl
    rw [show w = y from hw,Col.rev f]; exact .inl rfl
  obtain ⟨z,hz,ez⟩ := h.2
  rcases h.1.conn.block shut hi (mem_insert _ _) hz with rfl|l
  · exact ez.elim (fun g => g.symm.trans e) (fun g => g.symm.trans f)
  have ey : EndAt p a b y := (show z = y from l) ▸ ez
  exact ey.elim (fun g => (Col.rev e).symm.trans g) (fun g => (Col.rev f).symm.trans g)

lemma Col.manySlots (p : Col G) (a b : G.C) (V : Set G.V)
    (h : (p.slots a b V).Nonempty) : 1 < (p.slots a b V).ncard := by
  obtain ⟨m,v⟩ := p.parity a V
  obtain ⟨n,w⟩ := p.parity b V
  have k := h.ncard_pos
  rw [p.slots_card] at k ⊢
  omega

lemma Path.cross2 (h : Path p a b X) (s : X ⊆ Sᶜ) (ha : a ∈ D) (hb : b ∈ D)
    (hu : u ∈ X) (ou : u ∉ W) (hv : v ∈ X) (ov : v ∉ W)
    (ne : u ≠ v) (eu : EndAt p a b u) (ev : EndAt p a b v)
    (hw : w ∈ X) (kw : w ∈ W) (x y : G.V) :
    ∃ i ∈ W, ∃ j ∉ W, p.outer S D i j ∧ (i ≠ x ∨ j ≠ y) := by
  by_contra bad
  have key {i j} (hi : i ∈ X) (wi : i ∈ W) (hj : j ∉ W) (e : p.Adj a b i j) :
      i = x ∧ j = y := by
    have f : ¬(i ≠ x ∨ j ≠ y) := fun f => bad ⟨i,wi,j,hj,Col.outerAdj (.inl (s hi)) ha hb e,f⟩
    exact ⟨not_not.mp (fun k => f (.inl k)),not_not.mp (fun k => f (.inr k))⟩
  have ng {i} (hi : i ∈ X ∩ W) (e : EndAt p a b i) : False :=
    (h.1.conn.twoEnds hu eu hv ev ne hi.1 e).elim (fun k => ou (k ▸ hi.2))
      (fun k => ov (k ▸ hi.2))
  obtain ⟨i,hi,wi,j,_,hj,e⟩ := h.1.conn.cut hw kw hu ou
  obtain ⟨rfl,rfl⟩ := key hi wi hj e
  have pos : (p.slots a b (X ∩ W)).Nonempty := by
    rcases e with k|k
    · exact ⟨_,Col.slotL ⟨⟨hi,wi⟩,.inr (fun f => hj (k ▸ f.2))⟩⟩
    exact ⟨_,Col.slotR ⟨⟨hi,wi⟩,.inr (fun f => hj (k ▸ f.2))⟩⟩
  have one : p.slots a b (X ∩ W) ⊆
      {if p a i = j then Sum.inl i else Sum.inr i} := by
    rintro _ (⟨l,⟨m,f⟩,rfl⟩|⟨l,⟨m,f⟩,rfl⟩)
    · have out : p a l ∉ W := fun k =>
        f.elim (fun t => ng m (.inl t)) (fun t => t ⟨h.1.block.1 m.1,k⟩)
      obtain ⟨rfl,k⟩ := key m.1 m.2 out (.inl rfl)
      simp [k]
    have out : p b l ∉ W := fun k =>
      f.elim (fun t => ng m (.inr t)) (fun t => t ⟨h.1.block.2 m.1,k⟩)
    obtain ⟨rfl,k⟩ := key m.1 m.2 out (.inr rfl)
    have o : p a l ≠ j := fun z => hj (h.parallel m.1 z k ▸ m.2)
    simp [o]
  have k := ncard_le_ncard one
  rw [ncard_singleton] at k
  exact (p.manySlots _ _ _ pos).not_ge k

lemma Exit.bridge (h : Exit p a b S x X z) (k : Arm p a b S y Y) (ne : x ≠ y)
    (ha : a ∈ D) (hb : b ∈ D) (ht : t ∈ D) (hc : c ∈ D)
    (l : Path p t c Z) (o : Z ⊆ Sᶜ) (ki : (Z ∩ X).Nonempty) (kj : (Z ∩ Y).Nonempty) :
    ∃ J : Fork G, J.A = {x,y} ∧ J.K = p.outer S D ∧ J.u ∉ S ∧ J.v ∉ S := by
  obtain ⟨i,hi,ix⟩ := ki
  obtain ⟨j,hj,jy⟩ := kj
  have nij : i ≠ j := fun f =>
    disjoint_left.mp (h.apart k ne) (.inr ix) (.inr (f.symm ▸ jy))
  obtain ⟨u,hu,v,hv,nu,eu,ev⟩ := l.ends hi hj nij
  refine ⟨⟨{x,y},p.outer S D,u,v,nu,Col.outerAdj (.inl (o hu)) ht hc eu,
    Col.outerAdj (.inl (o hv)) ht hc ev,?_,?_⟩,rfl,rfl,o hu,o hv⟩
  · intro W sub cl
    have s : Z ⊆ W := l.1.conn.spread hi (h.arm.into ha hb (sub (.inl rfl)) cl ix)
      (fun _ _ e w _ f => cl w (Col.outerAdj (.inl (o e)) ht hc f))
    exact ⟨s hu,s hv⟩
  intro W sub ou ov w r
  by_cases meet : (Z ∩ W).Nonempty
  · obtain ⟨m,hm,mw⟩ := meet
    exact l.cross2 o ht hc hu ou hv ov nu eu ev hm mw w r
  exact h.cross k ne ha hb sub ix (fun e => meet ⟨i,hi,e⟩) jy (fun e => meet ⟨j,hj,e⟩) w r

lemma Col.lone (cl : p.Cl U t) (hx : x ∈ U) (k : p a x ∉ U)
    (uniq : ∀ y ∈ U, p a y ∉ U → y = x) :
    ∃ X z, Exit p t a U x X z := by
  obtain ⟨X,h,c⟩ := p.conn_cell t a k
  by_contra no
  obtain ⟨y,hy,ne,f⟩ := c.another cl hx h (fun z hz e => no ⟨X,z,hx,h,c,hz,e⟩)
  exact ne (uniq y hy (c.out f))

lemma Exit.full (e : Exit p t a U x X z) (cl : p.Cl U t)
    (uniq : ∀ y ∈ U, p a y ∉ U → y = x) : p.Block t a (U ∪ X) :=
  ⟨by
    rintro i (h|h)
    · exact .inl (cl h)
    exact .inr (e.cell.shut h (.inl rfl) (mt cl.mem.mp (e.cell.out h))),
    by
    rintro i (h|h)
    · exact or_iff_not_imp_left.mpr (fun no => (uniq i h no).symm ▸ e.tip)
    exact or_iff_not_imp_right.mpr (fun n => (e.returnTo h n).symm ▸ e.base)⟩

lemma Exit.later (e : Exit p t a U x X z) (hx : x ∈ W) (cu : p.Cl U t) (cl : p.Cl W t)
    (k : (X ∩ W).Nonempty) (o : z ∉ W) :
    ∃ y ∈ X, ∃ Y ⊆ X, Exit p t a W y Y z := by
  obtain ⟨i,hi,wi⟩ := k
  refine e.cell.conn.toExit cl hi wi e.mem o e.last ?_
  rintro u v hu (rfl|rfl) h
  · exact e.cell.shut hu (.inl rfl) (mt cu.mem.mp (e.cell.out hu))
  exact Classical.byContradiction fun no => h ((e.returnTo hu no).symm ▸ hx)

end Crossings

section Propagation

/-! ## Admissible changes during propagation

B is the part that must not be touched. When a protected colour becomes
available, retaining the internal edges of the protected colours suffices.
-/

def Hold (p q : Col G) (U : Set G.V) (H : Set G.C) :=
  ∀ ⦃a⦄, a ∈ H → ∀ ⦃x⦄, x ∈ U → p a x ∈ U → p a x ≠ x → q a x = p a x

lemma Same.trans (h : Same p q S) (k : Same q r S) : Same p r S :=
  fun _ e a => (k e a).trans (h e a)

lemma Hold.trans (h : Hold p q S H) (k : Hold q r S H) : Hold p r S H := by
  intro a ha x hx hy ne
  have e := h ha hx hy ne
  exact (k ha hx (e.symm ▸ hy) (by rwa [e])).trans e

lemma Hold.sub (h : Hold p q S H) (k : T ⊆ S) : Hold p q T H :=
  fun _ i _ x y => h i (k x) (k y)
lemma Same.hold (h : Same p q S) : Hold p q S H := fun _ _ _ i _ _ => h i _
lemma EqOnC.hold (h : EqOnC p q H) : Hold p q S H := fun _ i _ _ _ _ => h i _

structure Arena (G : Board) where
  B : Set G.V
  Y : Set G.V
  H : Set G.C
  L : Rule G
  P : Col G → Prop
  sub : B ⊆ Y
  el : ∀ {p U}, P p → Grow L p Y U → p.El U
  old : ∀ {p}, P p → L.used ⊆ p.M B
  fixed : ∀ {p q}, P p → Same p q B → EqOnC p q H → P q
  freeze : ∀ {p q U a}, P p → Grow L p Y U → L.Done p U → a ∈ H →
    a ∈ L.live p U → a ∉ p.M B → Same p q B → Hold p q U H → P q

variable {R : Arena G} {J : Fork G} {L : Rule G} {V : Set G.V}

def Arena.Cover (R : Arena G) (p : Col G) (b : G.C) (X : Set G.V) :=
  b ∈ R.H → ∀ ⦃q⦄, Same p q R.B →
    (∀ ⦃c⦄, c ∈ R.H → ∀ w, q c w = p c w ∨ (c = b ∧ w ∈ X)) → R.P q

lemma Arena.Cover.trivial (h : b ∉ R.H) : R.Cover p b X := fun e => (h e).elim

lemma Arena.Cover.keep (h : R.Cover p b X) (k : Same p q R.B)
    (m : b ∈ R.H → EqOnC p q R.H) : R.Cover q b X :=
  fun f _ s e => h f (k.trans s) (fun _ i w => (e i w).imp_left fun l => l.trans (m f i w))

lemma Arena.free (h : R.P p) (k : a ∉ p.M R.B) : R.L.Free a :=
  fun d hd => k (R.old h ⟨d,hd⟩)

lemma Arena.align (h : R.P p) (r : Grow R.L p R.Y U) (done : R.L.Done p U)
    (s : Swap p q t a Uᶜ) (nt : t ∉ R.H) (ha : a ∈ R.L.live p U) (oa : a ∉ p.M R.B) :
    R.P q := by
  have same : Same p q U := s.keep (fun _ e f => f e)
  have k := same.sub (R.sub.trans r.sub)
  by_cases e : a ∈ R.H
  · exact R.freeze h r done e ha oa k same.hold
  exact R.fixed h k (s.eqOn nt e)

lemma Swap.onInside (h : Swap p q a b Uᶜ) : Same p q U :=
  h.keep (fun _ e f => f e)

lemma Grow.same (h : Grow L p S T) (k : Same p q T) : Grow L q S T :=
  (h.choose_spec.fix (k.fix (D := ∅))).grow

lemma Rule.Done.same (h : L.Done p U) (k : Same p q U) : L.Done q U := by
  intro a ha x hx
  rw [k.gaps.live] at ha
  rw [k hx a]
  exact h ha hx

structure Prefix (L : Rule G) (p : Col G) (Y U Z : Set G.V) (x : G.V) : Prop where
  tip : x ∈ Z
  stem : Grow L p Y Z
  rest : Grow L p Z U
  keep : ∀ ⦃q⦄, Same p q (U \ {x}) → Grow L q Y Z

lemma Prefix.whole (h : Prefix L p Y U Z x) : Grow L p Y U := h.stem.trans h.rest
lemma Prefix.same (h : Prefix L p Y U Z x) (s : Same p q U) : Prefix L q Y U Z x :=
  ⟨h.tip,h.stem.same (s.sub h.rest.sub),h.rest.same s,
    fun _ k => h.keep ((s.sub sdiff_subset).trans k)⟩

lemma Prefix.seed (h : Grow L p Y U) (hx : x ∈ Y) : Prefix L p Y U Y x :=
  ⟨hx,.root ..,h,fun _ _ => .root ..⟩

lemma Grow.single (h : Grow L p T (insert x T)) (o : x ∉ T)
    (s : Same p q T) : Grow L q T (insert x T) := by
  obtain ⟨W,w,y,a,k,u,l,m,n,c,e,_⟩ := h.split (U := T) Subset.rfl (fun f => o (f (.inl rfl)))
  obtain rfl := m.resolve_right n
  exact (Grow.root ..).add (u l) n (a := a)
    (by rw [s.gaps.live]; exact L.mono p u c) ((s (u l) a).trans e)

lemma Grow.latest (h : Grow L p Y U) (s : X ⊆ U) (o : ¬ X ⊆ Y) :
    ∃ x ∈ X, x ∉ Y ∧ ∃ Z, X ⊆ Z ∧ Prefix L p Y U Z x := by
  obtain ⟨W,x,k,hx,n,e,f,t⟩ := h.last s o
  refine ⟨x,hx,fun i => n (k.sub i),_,e,.inl rfl,k.trans f,t,?_⟩
  intro q l
  have u : W ⊆ U \ {x} := fun _ hw =>
    ⟨t.sub (.inr hw),fun i => n ((show _ = x from i) ▸ hw)⟩
  exact (k.same (l.sub u)).trans (f.single n (l.sub u))

lemma Prefix.extend (h : Grow L p Y Z) (r : Grow L p Z W) (hx : x ∈ W) (ho : x ∉ Z) :
    ∃ U, Z ⊆ U ∧ Z.ncard < U.ncard ∧ Prefix L p Y W U x := by
  obtain ⟨y,e,_,U,_,k⟩ := r.latest (singleton_subset_iff.mpr hx)
    (fun f => ho (f (mem_singleton x)))
  have eq : y = x := e
  subst y
  have u := k.stem.sub
  have i : Z ⊆ W \ {x} := fun _ z =>
    ⟨r.sub z,fun e => ho ((show _ = x from e) ▸ z)⟩
  exact ⟨U,u,ncard_lt_ncard ⟨u,fun l => ho (l k.tip)⟩,k.tip,h.trans k.stem,k.rest,
    fun _ s => (h.same (s.sub i)).trans (k.keep s)⟩

/-! ## The initial exchange

The exit is attached at a vertex missing its companion colour. Flipping
the exit makes the boundary colour missing there. The retained prefix
still grows, so a boundary colour missing earlier would give a repetition.
-/

structure Launch (R : Arena G) (p : Col G) (U Z X : Set G.V) (x : G.V) (a b : G.C) : Prop where
  good : R.P p
  pre : Prefix R.L p R.Y U Z x
  done : R.L.Done p U
  fresh : x ∉ R.B
  gap : p a x = x
  port : ∃ v, Exit p a b U x X v
  cover : R.Cover p b (insert x X)

lemma Launch.el (h : Launch R p U Z X x a b) : p.El U := R.el h.good h.pre.whole
lemma Launch.un (h : Launch R p U Z X x a b) : R.B ⊆ Z := R.sub.trans h.pre.stem.sub
lemma Launch.oa (h : Launch R p U Z X x a b) : a ∉ p.M R.B :=
  h.el.fresh (h.un.trans h.pre.rest.sub) (h.pre.rest.sub h.pre.tip) h.fresh h.gap
lemma Launch.free (h : Launch R p U Z X x a b) : R.L.Free a := Arena.free h.good h.oa
lemma Launch.al (h : Launch R p U Z X x a b) : a ∈ R.L.live p Z :=
  h.free.live ⟨x,h.pre.tip,h.gap⟩
lemma Launch.au (h : Launch R p U Z X x a b) : a ∈ R.L.live p U :=
  R.L.mono p h.pre.rest.sub h.al
lemma Launch.ca (h : Launch R p U Z X x a b) : p.Cl U a := h.done h.au
lemma Launch.ex (h : Launch R p U Z X x a b) : Exit p a b U x X h.port.choose := h.port.choose_spec
lemma Launch.ne (h : Launch R p U Z X x a b) : b ≠ a := fun e => h.ex.out (e.symm ▸ h.ca h.ex.base)
lemma Launch.turn (h : Launch R p U Z X x a b) : ∃ q, Swap p q a b (insert x X) :=
  (h.ex.block h.ca h.gap).swap

lemma Launch.same (h : Launch R p U Z X x a b) (s : Swap p q a b (insert x X)) :
    Same p q (U \ {x}) :=
  s.keep fun _ i k => i.2 (k.resolve_right (fun e => h.ex.cell.out e i.1))

lemma Launch.bi (h : Launch R p U Z X x a b) : R.B ⊆ U \ {x} := by
  intro v e
  exact ⟨h.pre.rest.sub (h.un e),fun k => h.fresh ((show v = x from k) ▸ e)⟩

lemma Launch.hold (h : Launch R p U Z X x a b) (s : Swap p q a b (insert x X)) :
    Hold p q U H := by
  intro c _ y hy e f
  by_cases eq : y = x
  · subst y
    exact s.diff (c := c) (fun i => f (i.symm ▸ h.gap)) (fun i => h.ex.out (i ▸ e)) _
  exact h.same s ⟨hy,eq⟩ c

lemma Launch.preserve (h : Launch R p U Z X x a b) (s : Swap p q a b (insert x X))
    (k : Same q r U) (keep : a ∉ R.H → EqOnC q r R.H) : R.P r := by
  have same := ((h.same s).trans (k.sub sdiff_subset)).sub h.bi
  by_cases m : a ∈ R.H
  · exact R.freeze h.good h.pre.whole h.done m h.au h.oa same (h.hold s |>.trans k.hold)
  by_cases n : b ∈ R.H
  · refine h.cover n same ?_
    intro c hc w
    rw [keep m hc]
    by_cases cb : c = b
    · by_cases i : w ∈ insert x X
      · exact .inr ⟨cb,i⟩
      exact .inl (s.out i _)
    exact .inl (s.diff (fun l => m (l ▸ hc)) cb _)
  exact R.fixed h.good same ((s.eqOn m n).trans (keep m))

lemma Launch.absent (h : Launch R p U Z X x a b) : b ∉ p.M U := by
  intro k
  have mb : b ∈ p.M R.B := by
    by_contra no
    exact h.ex.out (h.done ((Arena.free h.good no).live k) h.ex.base)
  obtain ⟨q,s⟩ := h.turn
  have hp := h.preserve s (r := q) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have e := R.el hp (h.pre.keep (h.same s))
  exact e.fresh h.un h.pre.tip h.fresh ((s.right (.inl rfl)).trans h.gap)
    (by rwa [((h.same s).sub h.bi).gaps.me])

lemma Launch.nextCover (h : Launch R p U Z X x a b) (s : Swap p q a b (insert x X))
    (k : Same q r U) (o : W ⊆ Uᶜ) : R.Cover r a W := by
  intro m l j z
  have same := (((h.same s).trans (k.sub sdiff_subset)).sub h.bi).trans j
  have hold : Hold r l U R.H := fun _ i _ w _ _ => (z i _).resolve_right
    (fun e => o e.2 w)
  exact R.freeze h.good h.pre.whole h.done m h.au h.oa same
    (((h.hold s).trans k.hold).trans hold)

/-! ## Propagating along two exterior paths

The retained prefix is Z and its closure is U. The two starting vertices
are in Z and the terminals are outside U. Flipping the exit creates just
one boundary edge of colour a at U. We keep its exterior component in
colours t and a, and exchange these colours elsewhere outside U.
-/

/-- Colours available at Z even after a swap at x. -/
def Stays (L : Rule G) (p : Col G) (U Z : Set G.V) (x : G.V) (a b c : G.C) :=
  ∀ ⦃q⦄, Same p q (U \ {x}) → (∀ d, d ≠ a → d ≠ b → q d x = p d x) → c ∈ L.live q Z

lemma Stays.old (k : c ∈ L.live p V) (s : V ⊆ Z) (u : V ⊆ U) (ho : x ∉ V) :
    Stays L p U Z x a b c := by
  intro q h _
  have i : V ⊆ U \ {x} := fun _ e => ⟨u e,fun l => ho ((show _ = x from l) ▸ e)⟩
  exact L.mono q s (by rwa [(h.sub i).gaps.live])

lemma Stays.free (k : c ∈ L.live p Z) (f : L.Free c) (s : Z ⊆ U) (ca : c ≠ a)
    (cb : c ≠ b) : Stays L p U Z x a b c := by
  intro q h e
  obtain ⟨u,hu,j⟩ := k.1
  apply f.live
  refine ⟨u,hu,?_⟩
  by_cases m : u = x
  · subst u
    exact (e c ca cb).trans j
  exact (h ⟨s hu,m⟩ c).trans j

structure Race (R : Arena G) (J : Fork G) (p : Col G) (U Z X : Set G.V) (x : G.V)
    (a b t : G.C) : Prop where
  start : Launch R p U Z X x a b
  anchor : J.A ⊆ Z
  left : J.u ∉ U
  right : J.v ∉ U
  spare : t ∈ R.L.live p Z
  free : R.L.Free t
  good : t ∉ R.H
  diff : t ≠ a
  paint : ∀ ⦃i j⦄, J.K i j → ∃ c, p c i = j ∧
    (c = a ∨ c = b ∨ Stays R.L p U Z x a b c) ∧ (c = t → i ∈ U) ∧ (c = a → i ∉ U)

lemma Race.tb (h : Race R J p U Z X x a b t) : t ≠ b := fun e =>
  h.start.absent (e ▸ p.mm h.start.pre.rest.sub h.spare.1)

lemma Race.ct (h : Race R J p U Z X x a b t) : p.Cl U t :=
  h.start.done (R.L.mono p h.start.pre.rest.sub h.spare)

lemma Race.stay (h : Race R J p U Z X x a b t) : Stays R.L p U Z x a b t :=
  Stays.free h.spare h.free h.start.pre.rest.sub h.diff h.tb

lemma Race.tLive (h : Race R J p U Z X x a b t) (s : Swap p q a b (insert x X))
    (k : Same q r U) : t ∈ R.L.live r Z :=
  h.stay ((h.start.same s).trans (k.sub sdiff_subset))
    (fun _ f g => (k h.start.ex.base _).trans (s.diff f g _))

lemma Race.bLive (h : Race R J p U Z X x a b t) (s : Swap p q a b (insert x X))
    (k : Same q r U) : b ∈ R.L.live r Z :=
  (Arena.free h.start.good (a := b) (fun f => h.start.absent
    (p.mm (h.start.un.trans h.start.pre.rest.sub) f))).live
      ⟨x,h.start.pre.tip,(k h.start.ex.base _).trans ((s.right (.inl rfl)).trans h.start.gap)⟩

lemma Race.only (h : Race R J p U Z X x a b t) (s : Swap p q a b (insert x X)) :
    ∀ y ∈ U, q a y ∉ U → y = x :=
  fun _ hy e => Classical.byContradiction fun ne =>
    e (((h.start.same s ⟨hy,ne⟩ _).symm) ▸ h.start.ca hy)

lemma Race.ct' (h : Race R J p U Z X x a b t) (s : Swap p q a b (insert x X)) :
    q.Cl U t := fun _ hy => (s.diff h.diff h.tb _).symm ▸ h.ct hy

lemma Race.kick (h : Race R J p U Z X x a b t) (s : Swap p q a b (insert x X)) :
    ∃ V w r, Exit q t a U x V w ∧ Swap q r t a (U ∪ V)ᶜ := by
  have o : q a x ∉ U := by rw [s.left (.inl rfl)]; exact h.start.ex.out
  obtain ⟨V,w,e⟩ := Col.lone (h.ct' s) h.start.ex.base o (h.only s)
  obtain ⟨r,k⟩ := (e.full (h.ct' s) (h.only s)).compl.swap
  exact ⟨V,w,r,e,k⟩

lemma Race.repaint (h : Race R J p U Z X x a b t) (s : Swap p q a b (insert x X))
    (k : Same q r U) (i j) (ij : J.K i j) :
    ∃ c, q c i = j ∧ (c = a ∨ c ∈ R.L.live r Z) ∧
      (c = t → i ∈ U) ∧ (c = a → i ∈ U → i = x) := by
  obtain ⟨c,e,l,f,g⟩ := h.paint ij
  by_cases m : i ∈ insert x X
  · by_cases ca : c = a
    · subst c
      exact ⟨b,(s.right m).trans e,.inr (h.bLive s k),fun w => (h.tb w.symm).elim,
        fun w => (h.start.ne w).elim⟩
    by_cases cb : c = b
    · subst c
      exact ⟨a,(s.left m).trans e,.inl rfl,fun w => (h.diff w.symm).elim,
        fun _ hi => m.resolve_right fun j => h.start.ex.cell.out j hi⟩
    have w := (l.resolve_left ca).resolve_left cb
    exact ⟨c,(s.diff ca cb _).trans e,.inr (w ((h.start.same s).trans (k.sub sdiff_subset))
      (fun _ v d => (k h.start.ex.base _).trans (s.diff v d _))),f,fun l u => (g l u).elim⟩
  refine ⟨c,(s.out m _).trans e,?_,f,fun l u => (g l u).elim⟩
  rcases l with l|rfl|l
  · exact .inl l
  · exact .inr (h.bLive s k)
  exact .inr (l ((h.start.same s).trans (k.sub sdiff_subset))
    (fun _ v d => (k h.start.ex.base _).trans (s.diff v d _)))

def Lit (L : Rule G) (J : Fork G) (p : Col G) (Z V : Set G.V) (x : G.V) (a : G.C) :=
  ∀ ⦃i j⦄, J.K i j → (∃ c ∈ L.live p Z, p c i = j) ∨
    (p a i = j ∧ (i ∈ V ∨ i = x))

lemma Race.lit (h : Race R J p U Z X x a b t) (s : Swap p q a b (insert x X))
    (l : Swap q r t a (U ∪ V)ᶜ) : Lit R.L J r Z V x a := by
  intro i j ij
  have same : Same q r U := l.onInside.sub subset_union_left
  obtain ⟨c,e,k,f,g⟩ := h.repaint s same i j ij
  by_cases m : i ∈ U ∪ V
  · rcases k with rfl|k
    · exact .inr ⟨(l.onInside m _).trans e,m.elim (fun u => .inr (g rfl u)) Or.inl⟩
    exact .inl ⟨_,k,(l.onInside m _).trans e⟩
  have ct : c ≠ t := fun i => m (.inl (f i))
  by_cases ca : c = a
  · subst c
    exact .inl ⟨t,h.tLive s same,(l.left m).trans e⟩
  exact .inl ⟨_,k.resolve_left ca,(l.diff ct ca _).trans e⟩

lemma Lit.terminal (h : Lit L J p Z V x a) (s : Z ⊆ W) (el : p.El W)
    (k : J.K u u) (ho : u ∉ Z) (hu : u ∈ W) : p a u = u := by
  rcases h k with ⟨c,hc,e⟩|e
  · exact (el.fresh s hu ho e hc.1).elim
  exact e.1

lemma Lit.inside (h : Lit L J p Z V x a) (s : Z ⊆ W) (cl : L.Done p W) (ij : J.K u v)
    (hu : u ∈ W) (ho : v ∉ W) : p a u = v ∧ (u ∈ V ∨ u = x) := by
  apply (h ij).resolve_left
  rintro ⟨c,hc,e⟩
  exact ho (e ▸ cl (L.mono p s hc) hu)

lemma Lit.advance (h : Lit L J p Z V x a) (s : Z ⊆ W) (cl : L.Done p W) (el : p.El W)
    (f : L.Free a) (k : J.A ⊆ Z) (u : J.u ∉ Z) (v : J.v ∉ Z) :
    a ∉ p.M W ∧ J.u ∉ W ∧ J.v ∉ W ∧ (V ∩ W).Nonempty := by
  have na : a ∉ p.M W := by
    intro m
    obtain ⟨l,r⟩ := J.force (k.trans s) (fun i j hi e => Classical.byContradiction fun out =>
      out ((h.inside s cl e hi out).1 ▸ cl (f.live m) hi))
    exact J.ne (el l r (h.terminal s el J.left u l) (h.terminal s el J.right v r))
  have nu : J.u ∉ W := fun l => na ⟨_,l,h.terminal s el J.left u l⟩
  have nv : J.v ∉ W := fun l => na ⟨_,l,h.terminal s el J.right v l⟩
  obtain ⟨i,hi,j,hj,d,e⟩ := J.two (k.trans s) nu nv x (p a x)
  obtain ⟨eq,m⟩ := h.inside s cl d hi hj
  exact ⟨na,nu,nv,i,m.resolve_right (fun g => e.elim (fun f => f g)
    (fun f => f (g ▸ eq.symm))),hi⟩

lemma Arena.live (hp : R.P p) (pre : Prefix R.L p R.Y U Z x)
    (o : x ∉ R.B) (e : p a x = x) : a ∉ p.M R.B ∧ a ∈ R.L.live p U := by
  have el := R.el hp pre.whole
  have n := el.fresh (R.sub.trans pre.whole.sub) (pre.rest.sub pre.tip) o e
  exact ⟨n,(Arena.free hp n).live ⟨x,pre.rest.sub pre.tip,e⟩⟩

lemma Arena.openAt (hp : R.P p) (pre : Prefix R.L p R.Y U Z x)
    (done : R.L.Done p U) (fresh : x ∉ R.B) (ha : p a x = x)
    (ht : t ∈ R.L.live p U) (nt : t ∉ R.H)
    (e : Exit p t b U x X v) (cover : R.Cover p b (insert x X)) :
    ∃ q, Swap p q t a Uᶜ ∧ Launch R q U Z X x a b := by
  obtain ⟨oa,al⟩ := Arena.live hp pre fresh ha
  have ca := done al
  have bt : b ≠ t := fun i => e.out (i.symm ▸ done ht e.base)
  have ba : b ≠ a := fun i => e.out (i.symm ▸ ca e.base)
  obtain ⟨q,s⟩ := (Col.Block.compl (show p.Block t a U from ⟨done ht,ca⟩)).swap
  have m := s.onInside
  have hq := Arena.align hp pre.whole done s nt al oa
  refine ⟨q,s,hq,pre.same m,done.same m,fresh,(m e.base _).trans ha,⟨_,e.rename s bt ba⟩,?_⟩
  have keep := m.sub (R.sub.trans pre.whole.sub)
  by_cases ah : a ∈ R.H
  · intro _ r f ch
    refine R.freeze hp pre.whole done ah al oa (keep.trans f) (m.hold.trans ?_)
    intro d hd w hw inU _
    rcases ch hd w with l|⟨rfl,rfl|hw'⟩
    · exact l
    · exact ((e.rename s bt ba).out inU).elim
    exact (e.cell.out hw' hw).elim
  exact cover.keep keep (fun _ => s.eqOn nt ah)

lemma Race.restart (hp : R.P p) (pre : Prefix R.L p R.Y U Z x)
    (done : R.L.Done p U) (e : Exit p t b U x X v) (cover : R.Cover p b (insert x X))
    (s : W ⊆ Z) (base : R.B ⊆ W) (o : x ∉ W)
    (mt : t ∈ R.L.live p W) (ft : R.L.Free t) (nt : t ∉ R.H)
    (nb : b ∉ p.M U) (anchor : J.A ⊆ W) (left : J.u ∉ U) (right : J.v ∉ U)
    (paint : ∀ ⦃i j⦄, J.K i j → ∃ c, p c i = j ∧ (c = b ∨ c ∈ R.L.live p W)) :
    ∃ q a, Race R J q U Z X x a b t := by
  obtain ⟨a,ha⟩ := p.gap x
  have u := s.trans pre.rest.sub
  have na := (R.el hp pre.whole).fresh u e.base o ha
  have ta : t ≠ a := fun k => na (k ▸ mt.1)
  have bt : b ≠ t := fun k => nb (k.symm ▸ p.mm u mt.1)
  have ba : b ≠ a := fun k => nb ⟨x,e.base,k.symm ▸ ha⟩
  obtain ⟨q,j,h⟩ := Arena.openAt hp pre done (fun k => o (base k)) ha
    (R.L.mono p u mt) nt e cover
  have same := j.onInside
  have tw : t ∈ R.L.live q W := by rwa [(same.sub u).gaps.live]
  refine ⟨q,a,h,anchor.trans s,left,right,R.L.mono q s tw,ft,nt,ta,?_⟩
  intro i l k
  obtain ⟨c,m,hc⟩ := paint k
  rcases hc with rfl|hc
  · exact ⟨_,(j.diff bt ba _).trans m,.inr (.inl rfl),fun h => (bt h).elim,fun h => (ba h).elim⟩
  have ca : c ≠ a := fun k => na (k ▸ hc.1)
  have cw : c ∈ R.L.live q W := by rwa [(same.sub u).gaps.live]
  have stay := Stays.old (x := x) (a := a) (b := b) cw s u o
  by_cases hi : i ∈ U
  · exact ⟨_,(same hi _).trans m,.inr (.inr stay),fun _ => hi,fun h => (ca h).elim⟩
  by_cases ct : c = t
  · subst c
    exact ⟨a,(j.right hi).trans m,.inl rfl,fun k => (ta k.symm).elim,fun _ => hi⟩
  exact ⟨_,(j.diff ct ca _).trans m,.inr (.inr stay),fun h => (ct h).elim,fun h => (ca h).elim⟩

/-! ## Strict growth of the retained prefix

Both terminals must stay outside the new closure. Otherwise the only
possible gap there closes the whole relation and both terminals have
that gap. Two crossing pairs now force a later exit on the retained
exterior component, so we can restart with a strictly larger prefix.
-/

lemma Race.step (h : Race R J p U Z X x a b t) :
    ∃ W T Y y l c, Z.ncard < T.ncard ∧ Race R J l W T Y y c a t := by
  obtain ⟨q,s⟩ := h.start.turn
  obtain ⟨V,w,r,e,k⟩ := h.kick s
  have m : Same q r U := k.onInside.sub subset_union_left
  have f := h.start.preserve s m (fun i => k.eqOn h.good i)
  have gz := h.start.pre.keep ((h.start.same s).trans (m.sub sdiff_subset))
  obtain ⟨W,g,d⟩ := Grow.close R.L r Z
  have el := R.el f (gz.trans g)
  have lit := h.lit s k
  have sub := h.start.pre.rest.sub
  obtain ⟨na,nu,nv,vw⟩ := lit.advance g.sub d el h.start.free h.anchor
    (fun i => h.left (sub i)) (fun i => h.right (sub i))
  have j : Exit r t a U x V w := e.eqAt (m e.base _)
    (fun _ hv => k.onInside (.inr hv) _) (fun _ hv => k.onInside (.inr hv) _)
  have mt := h.tLive s m
  have wo : w ∉ W := by
    intro hw
    rcases j.last with l|l
    · exact el.fresh g.sub hw (fun i => j.outEnd (sub i)) l mt.1
    exact na ⟨w,hw,l⟩
  have cu : r.Cl U t := fun _ i => (m i t).symm ▸ h.ct' s i
  obtain ⟨y,iy,Y,iY,l⟩ := j.later (g.sub h.start.pre.tip) cu (d (R.L.mono r g.sub mt)) vw wo
  obtain ⟨T,iT,lt,pref⟩ := Prefix.extend gz g l.base (fun i => j.cell.out iy (sub i))
  have scope : insert y Y ⊆ Uᶜ := (insert_subset iy iY).trans j.cell.out
  have cover := h.start.nextCover s m scope
  have paint : ∀ ⦃i j⦄, J.K i j → ∃ c, r c i = j ∧ (c = a ∨ c ∈ R.L.live r Z) := by
    intro i j l
    rcases lit l with ⟨c,hc,eq⟩|⟨eq,_⟩
    · exact ⟨_,eq,.inr hc⟩
    exact ⟨_,eq,.inl rfl⟩
  obtain ⟨l',c,k'⟩ := Race.restart f pref d l cover iT h.start.un (fun i => j.cell.out iy (sub i))
    mt h.free h.good na h.anchor nu nv paint
  exact ⟨W,T,Y,y,l',c,lt,k'⟩

/-- The strict increase of the retained prefix rules out a launch. -/
lemma Race.false (h : Race R J p U Z X x a b t) : False := by
  let ok (T : Set G.V) := ∃ W Y y l c d, Race R J l W T Y y c d t
  obtain ⟨T,⟨W,Y,y,l,c,d,h'⟩,max⟩ := exists_max_image {T | ok T} Set.ncard (toFinite _)
    ⟨Z,U,X,x,p,a,b,h⟩
  obtain ⟨W',T',Y',y',l',c',lt,k⟩ := h'.step
  exact lt.not_ge (max T' ⟨W',Y',y',l',c',c,k⟩)

lemma Launch.stop (h : Launch R p U Z X x a b) (J : Fork G)
    (k : J.K = p.outer U D) (sub : J.A ⊆ Z) (u : J.u ∉ U) (v : J.v ∉ U)
    (keep : ∀ c ∈ D, c = a ∨ c = b ∨ Stays R.L p U Z x a b c)
    (mt : t ∈ R.L.live p Z) (ft : R.L.Free t) (nt : t ∉ R.H)
    (ne : t ≠ a) (o : t ∉ D) : False := by
  apply Race.false (R := R) (J := J) (p := p) (a := a) (b := b) (t := t)
    (U := U) (Z := Z) (X := X) (x := x)
  refine ⟨h,sub,u,v,mt,ft,nt,ne,?_⟩
  intro i j ij
  rw [k] at ij
  obtain ⟨m,c,hc,e⟩ := ij
  refine ⟨c,e,keep c hc,fun f => (o (f ▸ hc)).elim,?_⟩
  rintro rfl hi
  exact m.elim (fun ho => ho hi) (fun ho => ho (e ▸ h.ca hi))

lemma Launch.pair (h : Launch R p U Z X x a b) (e : Exit p a b U y Y v) (ne : x ≠ y)
    (hy : y ∈ Z) (mt : t ∈ R.L.live p Z) (ft : R.L.Free t) (nt : t ∉ R.H)
    (ta : t ≠ a) : False := by
  have tb : t ≠ b := fun i => h.absent (i ▸ p.mm h.pre.rest.sub mt.1)
  let J := h.ex.fork e ne (show a ∈ ({a,b} : Set G.C) from .inl rfl) (.inr rfl)
  exact h.stop J (D := {a,b}) rfl (insert_subset h.pre.tip (singleton_subset_iff.mpr hy))
    h.ex.outEnd e.outEnd (fun _ hc => hc.imp_right Or.inl) mt ft nt ta
    (fun l => l.elim ta tb)

lemma Launch.knot (h : Launch R p U Z X x a b) (e : Arm p a b U y Y) (ne : x ≠ y)
    (hy : y ∈ Z) (l : Path p d c W) (kc : c = a ∨ c = b)
    (s : W ⊆ Uᶜ) (i : (W ∩ X).Nonempty) (j : (W ∩ Y).Nonempty)
    (md : d ∈ R.L.live p Z) (fd : R.L.Free d) (da : d ≠ a)
    (mt : t ∈ R.L.live p Z) (ft : R.L.Free t) (nt : t ∉ R.H)
    (ta : t ≠ a) (td : t ≠ d) : False := by
  have db : d ≠ b := fun f => h.absent (f ▸ p.mm h.pre.rest.sub md.1)
  have tb : t ≠ b := fun f => h.absent (f ▸ p.mm h.pre.rest.sub mt.1)
  let D : Set G.C := {a,b,d}
  have ha : a ∈ D := .inl rfl
  have hb : b ∈ D := .inr (.inl rfl)
  have hc : c ∈ D := kc.elim (fun k => k.symm ▸ ha) (fun k => k.symm ▸ hb)
  obtain ⟨J,f,k,u,v⟩ := h.ex.bridge e ne ha hb (.inr (.inr rfl)) hc l s i j
  refine h.stop J k (by rw [f]; exact insert_subset h.pre.tip (singleton_subset_iff.mpr hy))
    u v ?_ mt ft nt ta (fun l => l.elim ta (fun z => z.elim tb td))
  rintro w (m|m|m)
  · exact .inl m
  · exact .inr (.inl m)
  obtain rfl : w = d := m
  exact .inr (.inr (Stays.free md fd h.pre.rest.sub da db))

end Propagation

section ExitUniqueness

variable {R : Arena G} {J : Fork G} {L : Rule G} {V : Set G.V}

/-! ## Uniqueness of the exit -/

lemma Grow.order (h : Grow L p Y U) (hx : x ∈ U) (hy : y ∈ U) :
    (∃ Z, Prefix L p Y U Z x ∧ y ∈ Z) ∨ (∃ Z, Prefix L p Y U Z y ∧ x ∈ Z) := by
  by_cases s : ({x,y} : Set G.V) ⊆ Y
  · exact .inl ⟨Y,Prefix.seed h (s (.inl rfl)),s (.inr rfl)⟩
  obtain ⟨z,k,_,Z,d,f⟩ := h.latest (insert_subset hx (singleton_subset_iff.mpr hy)) s
  rcases k with rfl|e
  · exact .inl ⟨Z,f,d (.inr rfl)⟩
  obtain rfl : z = y := e
  exact .inr ⟨Z,f,d (.inl rfl)⟩

def Arena.Spares (R : Arena G) (p : Col G) (U : Set G.V) :=
  ∀ x ∈ U, x ∉ R.B → ∃ a t, p a x = x ∧ t ∈ R.L.live p R.Y ∧
    R.L.Free t ∧ t ∉ R.H ∧ t ≠ a

lemma Arena.ordered (hp : R.P p) (done : R.L.Done p U) (sp : R.Spares p U)
    (hc : c ∈ R.L.live p U) (nc : c ∉ R.H)
    (h : Exit p c b U x X u) (k : Exit p c b U y Y v) (ne : x ≠ y)
    (ox : x ∉ R.B) (cx : R.Cover p b (insert x X))
    (pre : Prefix R.L p R.Y U Z x) (hy : y ∈ Z) : False := by
  obtain ⟨a,t,gap,mt,ft,nt,ta⟩ := sp x h.base ox
  obtain ⟨q,s,f⟩ := Arena.openAt hp pre done ox gap hc nc h cx
  have bc : b ≠ c := fun i => h.out (i.symm ▸ done hc h.base)
  have tm : t ∈ R.L.live q Z := by
    rw [(s.onInside.sub pre.rest.sub).gaps.live]
    exact R.L.mono p pre.stem.sub mt
  exact f.pair (k.rename s bc f.ne) ne hy tm ft nt ta

lemma Arena.pair (hp : R.P p) (g : Grow R.L p R.Y U)
    (done : R.L.Done p U) (sp : R.Spares p U)
    (hc : c ∈ R.L.live p U) (nc : c ∉ R.H)
    (h : Exit p c b U x X u) (k : Exit p c b U y Y v) (ne : x ≠ y)
    (ox : x ∉ R.B) (cx : R.Cover p b (insert x X))
    (oy : y ∉ R.B) (cy : R.Cover p b (insert y Y)) : False := by
  rcases g.order h.base k.base with ⟨Z,f,l⟩|⟨Z,f,l⟩
  · exact Arena.ordered hp done sp hc nc h k ne ox cx f l
  exact Arena.ordered hp done sp hc nc k h ne.symm oy cy f l

lemma Exit.same (h : Exit p a b S x X u) (k : Exit p a b S x Y v) : u = v := by
  have eq := k.cell.unique h.cell k.tip h.tip
  exact (h.terminal (eq ▸ k.mem) k.last).symm

lemma Col.rootLinks (p : Col G) : p.Links G.R := by
  intro x hx y hy a b ea eb X k ix
  by_contra no
  have ne : x ≠ y := fun f => no (f ▸ ix)
  obtain ⟨q,s⟩ := k.block.swap
  exact ne (q.er hx hy ((s.right ix).trans ea) ((s.out no _).trans eb))

lemma Col.three (p : Col G) (a b c : G.C) :
    ∃ d ∈ p.M G.R, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  by_contra no
  have s : p.M G.R ⊆ {a,b,c} := by
    intro d hd
    by_cases e : d = a
    · exact .inl e
    by_cases k : d = b
    · exact .inr (.inl k)
    exact .inr (.inr (Classical.byContradiction fun l => no ⟨d,hd,e,k,l⟩))
  have h := ncard_le_ncard s
  have := ncard_insert_le a ({b,c} : Set G.C)
  have k := ncard_insert_le b ({c} : Set G.C)
  rw [ncard_singleton] at k
  have := p.roots
  omega

def rootPhase (hg : g ∈ p.M G.R) (ht : t ∈ p.M G.R) (ne : t ≠ g) : Phase G where
  S := G.R
  Y := G.R
  L := plain G
  g := g
  t := t
  P q := Gaps p q G.R
  sy := Subset.rfl
  shape := fun _ => .inl rfl
  el := fun {q} _ => q.er
  link := fun {q} _ => q.rootLinks
  roots := Subset.rfl
  hg := fun h => by rwa [h.me]
  ht := fun h => by rwa [h.me]
  ne := ne
  val := fun _ => plain_valid ..
  funds := by
    intro q _
    simpa [plain] using q.roots
  guard := by
    intro q _ a x _ _ hx out
    obtain ⟨b,k,e⟩ := q.spare hx g
    exact ⟨b,by rw [plain_live]; exact ⟨x,hx,e⟩,k,
      fun f => out (f ▸ e.symm ▸ hx),.inl e⟩
  swap := fun h _ _ a s => h.trans (s.keepGaps a)
  repaint := by
    intro q r a b x y h nx ny _ _ _ _ s
    have same : Same q r G.R :=
      s.keep (fun _ i e => e.elim (fun f => nx (f ▸ i))
        (fun f => ny ((show _ = y from f) ▸ i)))
    exact h.trans same.gaps

theorem Col.tashkinov (h : Grow (plain G) p G.R S) : p.El S := by
  obtain ⟨a,ha⟩ := p.gap G.l
  obtain ⟨b,ne,hb⟩ := p.spare G.lR a
  let F := rootPhase (show a ∈ p.M G.R from ⟨_,G.lR,ha⟩) ⟨_,G.lR,hb⟩ ne
  exact Phase.elementary (F := F) (p := p) (fun _ _ _ => Iff.rfl) h

def rootArena (G : Board) : Arena G where
  B := ∅
  Y := G.R
  H := ∅
  L := plain G
  P _ := True
  sub := empty_subset _
  el := fun _ h => Col.tashkinov h
  old := fun _ _ ⟨_,e⟩ => e.elim
  fixed := fun _ _ _ => trivial
  freeze := fun _ _ _ _ _ _ _ _ => trivial

lemma Col.rootOne (h : Grow (plain G) p G.R S) (cl : p.Closed S)
    (ha : a ∈ p.M S) : p.One S a b := by
  intro x X u y Y v e f
  by_cases ne : x = y
  · subst y
    exact e.same f
  have sp : (rootArena G).Spares p S := by
    intro w _ _
    obtain ⟨i,hi⟩ := p.gap w
    obtain ⟨j,k,hj⟩ := p.spare G.lR i
    exact ⟨i,j,hi,by change j ∈ (plain G).live p G.R; rw [plain_live]; exact ⟨_,G.lR,hj⟩,
      fun _ => notMem_empty _,notMem_empty _,k⟩
  have l : a ∈ (plain G).live p S := by rwa [plain_live]
  exact (Arena.pair (R := rootArena G) trivial h (plain_done.mpr cl) sp l (notMem_empty _)
    e f ne (notMem_empty _) (.trivial (notMem_empty _))
      (notMem_empty _) (.trivial (notMem_empty _))).elim

/-! ## Choosing an exit over stable colourings -/

lemma Path.copy (h : Path p a b X) (k : ∀ ⦃i⦄, i ∈ X → q c i = p a i)
    (l : ∀ ⦃i⦄, i ∈ X → q d i = p b i) : Path q c d X := by
  obtain ⟨f,z,hz,e⟩ := h
  refine ⟨f.copy ?_,z,hz,?_⟩
  · intro i hi j
    rw [Col.Adj,Col.Adj,k hi,l hi]
  rw [EndAt,k hz,l hz]
  exact e

lemma Arm.rename (h : Arm p a b S x X) (s : Swap p q a c Sᶜ)
    (ne : b ≠ a) (nd : b ≠ c) : Arm q c b S x X := by
  refine ⟨h.base,(s.diff ne nd _).symm ▸ h.tip,h.cell.copy ?_⟩
  intro i hi j
  rw [Col.Adj,Col.Adj,s.right (h.cell.out hi),s.diff ne nd]

lemma Arm.down (h : Arm p a b S x X) (k : B ⊆ S) (hx : x ∈ B) :
    ∃ Y, X ⊆ Y ∧ Arm p a b B x Y := by
  have o : X ⊆ Bᶜ := fun _ e f => h.cell.out e (k f)
  obtain ⟨Y,hY,c⟩ := p.conn_cell a b (o h.tip)
  exact ⟨Y,h.cell.conn.into c h.tip hY o,hx,hY,c⟩

def Clear (p : Col G) (S : Set G.V) (g t : G.C) (x y : G.V) :=
  ∀ ⦃b X Y z c W⦄, b ∉ p.M S → Exit p g b S x X z → Arm p g b S y Y →
    (c = g ∨ c = b) → Path p t c W → W ⊆ Sᶜ →
    (W ∩ X).Nonempty → (W ∩ Y).Nonempty → False

def Shield (p : Col G) (S : Set G.V) (D : Set G.C) (g t : G.C) :=
  ∀ ⦃A⦄, A ⊆ S → A.Nonempty → ∃ x ∈ A, ∀ ⦃q⦄, Fix p q S D →
    ∀ ⦃y⦄, y ∈ A → x ≠ y → Clear q S g t x y

lemma Clear.up (h : Clear p B g t x y) (s : B ⊆ S) (hx : x ∈ B) (hy : y ∈ B)
    (cl : p.Cl S g) : Clear p S g t x y := by
  intro b X Y z c W mb e k m l o i j
  obtain ⟨Y',u,f⟩ := k.down s hy
  exact h (fun v => mb (p.mm s v)) (e.down cl s hx) f m l (fun _ e f => o e (s f))
    i (j.mono (fun _ w => ⟨w.1,u w.2⟩))

lemma Swap.relabel (l : Path p t c W) (o : W ⊆ Sᶜ) (k : c = g ∨ c = b)
    (s : Swap p q g a Sᶜ) (tg : t ≠ g) (ta : t ≠ a) (bg : b ≠ g) (ba : b ≠ a) :
    ∃ d, (d = a ∨ d = b) ∧ Path q t d W := by
  rcases k with rfl|rfl
  · exact ⟨a,.inl rfl,l.copy (fun _ _ => s.diff tg ta _) (fun _ i => s.right (o i))⟩
  exact ⟨_,.inr rfl,l.copy (fun _ _ => s.diff tg ta _) (fun _ _ => s.diff bg ba _)⟩

lemma Col.El.spare (h : p.El U) (s : G.R ⊆ U) (ht : t ∈ p.M G.R) (hx : x ∈ U) :
    ∃ a, a ≠ t ∧ p a x = x := by
  obtain ⟨a,ha⟩ := p.gap x
  by_cases k : a = t
  · subst a
    obtain ⟨y,hy,e⟩ := ht
    exact p.spare (h (s hy) hx e ha ▸ hy) t
  exact ⟨a,k,ha⟩

lemma Arena.clear (hp : R.P p) (lr : R.L = plain G) (pre : Prefix R.L p R.Y U Z x)
    (cl : p.Closed U) (roots : G.R ⊆ R.Y)
    (hg : g ∈ p.M G.R) (ht : t ∈ p.M G.R) (tg : t ≠ g)
    (lock : ∀ c ∈ p.M G.R, c ≠ g → c ∉ R.H)
    (preserve : ∀ ⦃q⦄, Same p q R.B → Hold p q U R.H → R.P q)
    (ox : x ∉ R.B) (hy : y ∈ Z) (ne : x ≠ y) : Clear p U g t x y := by
  intro b X Y z c W mb e k m l o i j
  have el := R.el hp pre.whole
  have rz := roots.trans pre.stem.sub
  have ru := rz.trans pre.rest.sub
  have bu := R.sub.trans pre.whole.sub
  obtain ⟨a,at',gap⟩ := el.spare ru ht e.base
  obtain ⟨d,md,da,dt,dg⟩ := p.three a t g
  have ma : a ∈ p.M U := ⟨_,e.base,gap⟩
  have ba : b ≠ a := fun f => mb (f.symm ▸ ma)
  have bg : b ≠ g := fun f => mb (f.symm ▸ p.mm ru hg)
  obtain ⟨q,s⟩ := (Col.Block.compl (show p.Block g a U from ⟨cl (p.mm ru hg),cl ma⟩)).swap
  have same := s.onInside
  have hq := preserve (same.sub bu) same.hold
  have eq := e.rename s bg ba
  have cover : R.Cover q b (insert x X) := by
    intro _ r f change
    refine preserve ((same.sub bu).trans f) (same.hold.trans ?_)
    intro d hd w hw inU _
    rcases change hd w with a|⟨rfl,rfl|hw'⟩
    · exact a
    · exact (eq.out inU).elim
    exact (eq.cell.out hw' hw).elim
  have start : Launch R q U Z X x a b := by
    refine ⟨hq,pre.same same,?_,ox,(same e.base _).trans gap,⟨_,eq⟩,cover⟩
    rw [lr]
    exact (plain_done.mpr cl).same same
  obtain ⟨c',kc,lc⟩ := Swap.relabel l o m s tg at'.symm bg ba
  have free (a) : R.L.Free a := by rw [lr]; exact fun _ => notMem_empty _
  have miss : p.M G.R ⊆ R.L.live q Z := by
    rw [(same.sub pre.rest.sub).gaps.live,lr,plain_live]
    exact p.mm rz
  exact start.knot (k.rename s bg ba) ne hy lc kc o i j (miss ht) (free t) at'.symm
    (miss md) (free d) (lock d md dg) da dt

lemma Grow.fix (h : Grow L p Y U) (k : Fix p q U D) : Grow L q Y U :=
  (h.choose_spec.fix k).grow

lemma Grow.select (h : Grow L p Y U) (base : B ⊆ Y) (s : A ⊆ U) (no : ¬A ⊆ B) :
    ∃ x ∈ A, x ∉ B ∧ ∃ Z, A ⊆ Z ∧ ∀ ⦃q D⦄, Fix p q U D → Prefix L q Y U Z x := by
  by_cases k : A ⊆ Y
  · obtain ⟨x,e,o⟩ := not_subset.mp no
    exact ⟨x,e,o,Y,k,fun _ _ r => Prefix.seed (h.fix r) (k e)⟩
  obtain ⟨W,x,l,hx,n,e,f,t⟩ := h.last s k
  refine ⟨x,hx,fun i => n (l.sub (base i)),_,e,?_⟩
  intro q D r
  have u : W ⊆ U \ {x} := fun _ hw =>
    ⟨t.sub (.inr hw),fun i => n ((show _ = x from i) ▸ hw)⟩
  have l' := l.fix (r.sub (u.trans sdiff_subset) (empty_subset _))
  have f' := f.fix (r.sub t.sub (empty_subset _))
  exact ⟨.inl rfl,l'.trans f',t.fix r,fun _ g =>
    (l'.same (g.sub u)).trans (f'.single n (g.sub u))⟩

def Col.Unique (p : Col G) (U : Set G.V) :=
  ∀ ⦃a b⦄, a ∈ p.M U → p.One U a b

structure Firm (p : Col G) (S : Set G.V) (D : Set G.C) (g t : G.C) : Prop where
  roots : G.R ⊆ S
  hg : g ∈ p.M G.R
  ht : t ∈ p.M G.R
  ne : t ≠ g
  el : p.El S
  cl : p.Closed S
  funds : 2 * D.ncard + 5 ≤ (p.M S).ncard
  one : ∀ ⦃q⦄, Fix p q S D → q.Unique S
  shield : Shield p S D g t

lemma Col.rootFirm (h : Grow (plain G) p G.R S) (cl : p.Closed S)
    (hg : g ∈ p.M G.R) (ht : t ∈ p.M G.R) (ne : t ≠ g) : Firm p S ∅ g t := by
  have el := Col.tashkinov h
  have s := h.sub
  have odd := el.odd (p.mm s hg) (cl (p.mm s hg))
  have l := ncard_le_ncard s
  have f := el.supply s
  rw [G.rc] at l
  obtain ⟨k,eq⟩ := odd
  refine ⟨s,hg,ht,ne,el,cl,by rw [ncard_empty]; omega,?_,?_⟩
  · intro q u a b ha
    exact Col.rootOne (h.fix u) (u.closed cl) ha
  intro A ha n
  obtain ⟨x,hx,o,Z,z,pre⟩ := h.select (empty_subset _) ha
    (fun e => n.ne_empty (eq_empty_of_subset_empty e))
  refine ⟨x,hx,?_⟩
  intro q r y hy d
  have sub := (r.gaps.sub s).me
  exact Arena.clear (R := rootArena G) trivial rfl (pre r) (r.closed cl) Subset.rfl
    (by rwa [sub]) (by rwa [sub]) ne (fun _ _ _ => notMem_empty _)
    (fun _ _ _ => trivial) o (z hy) d

lemma Firm.mg (h : Firm p S D g t) : g ∈ p.M S := p.mm h.roots h.hg
lemma Firm.mt (h : Firm p S D g t) : t ∈ p.M S := p.mm h.roots h.ht
lemma Firm.odd (h : Firm p S D g t) : Odd S.ncard := h.el.odd h.mg (h.cl h.mg)
lemma Firm.closed (h : Firm p S D g t) (k : Fix p q S D) : q.Closed S := k.closed h.cl
lemma Firm.elementary (h : Firm p S D g t) (k : Fix p q S D) : q.El S := k.gaps.el h.el

end ExitUniqueness

section ChoiceOfExit

/-! ## A stage with a repeated boundary colour

At a firm set B we fix the incidences of a repeated boundary colour d.
Among the possible exits for g and d in all such stable colourings,
choose a vertex x using the shield. A colouring is admissible for this
stage if it keeps that exit.
-/

def Defect (p : Col G) (S : Set G.V) (d : G.C) :=
  ∃ x ∈ S, ∃ y ∈ S, p d x ∉ S ∧ p d y ∉ S ∧ x ≠ y

lemma Col.defect (h : ¬p.Strong S) : ∃ d, Defect p S d := by
  by_contra no
  exact h fun d x y hx hy i j => Classical.byContradiction fun k =>
    no ⟨d,x,hx,y,hy,i,j,k⟩
lemma Defect.absent (h : Defect p S d) (cl : p.Closed S) : d ∉ p.M S := by
  obtain ⟨_,hx,_,_,o,_⟩ := h
  exact fun m => o (cl m hx)
lemma Defect.fix (h : Defect p S d) (f : Fix p q S D) (hd : d ∈ D) :
    Defect q S d := by
  obtain ⟨x,hx,y,hy,i,j,k⟩ := h
  exact ⟨x,hx,y,hy,by rwa [f.eq hx (.inr hd)],by rwa [f.eq hy (.inr hd)],k⟩

def Emits (p : Col G) (B : Set G.V) (g d : G.C) (x : G.V) :=
  ∃ X z, Exit p g d B x X z

def Candidates (p : Col G) (B : Set G.V) (D : Set G.C) (g d : G.C) : Set G.V :=
  {x | ∃ q, Fix p q B (insert d D) ∧ Emits q B g d x}

structure Stage (G : Board) where
  ref : Col G
  B : Set G.V
  D : Set G.C
  g : G.C
  t : G.C
  d : G.C
  x : G.V
  firm : Firm ref B D g t
  bad : Defect ref B d
  candidate : x ∈ Candidates ref B D g d
  priority : ∀ ⦃q⦄, Fix ref q B (insert d D) → ∀ ⦃y⦄, y ∈ Candidates ref B D g d →
    x ≠ y → Clear q B g t x y

def Stage.protected (M : Stage G) := insert M.d M.D
def Stage.pair (M : Stage G) : Set G.C := {M.g,M.d}
abbrev Stage.Match (M : Stage G) (p : Col G) := Fix M.ref p M.B M.protected
structure Stage.Ok (M : Stage G) (p : Col G) : Prop where
  fix : M.Match p
  emits : Emits p M.B M.g M.d M.x

lemma Firm.stage (h : Firm p B D g t) (bad : Defect p B d) :
    ∃ M : Stage G, M.B = B := by
  let A := Candidates p B D g d
  have s : A ⊆ B := fun _ ⟨_,_,_,_,k⟩ => k.base
  obtain ⟨x,X,z,f⟩ := Col.One.existsExit h.el (h.cl h.mg) h.mg (bad.absent h.cl)
  obtain ⟨y,e,m⟩ := h.shield s ⟨x,p,Fix.refl ..,X,z,f⟩
  exact ⟨⟨p,B,D,g,t,d,y,h,bad,e,fun _ k => m (k.sub Subset.rfl
    (fun _ l => .inr (.inr l)))⟩,rfl⟩

variable {M : Stage G} {V : Set G.V}

lemma Stage.start (M : Stage G) : ∃ q, M.Ok q := by
  obtain ⟨q,h,k⟩ := M.candidate
  exact ⟨q,h,k⟩
lemma Stage.lower (h : M.Match p) : Fix M.ref p M.B M.D :=
  h.sub Subset.rfl (fun _ k => .inr (.inr k))
lemma Stage.el (h : M.Match p) : p.El M.B := M.firm.elementary (Stage.lower h)
lemma Stage.cl (h : M.Match p) : p.Closed M.B := M.firm.closed (Stage.lower h)
lemma Stage.mg (h : M.Match p) : M.g ∈ p.M M.B := by rw [h.gaps.me]; exact M.firm.mg
lemma Stage.mt (h : M.Match p) : M.t ∈ p.M M.B := by rw [h.gaps.me]; exact M.firm.mt
lemma Stage.dg (M : Stage G) : M.d ≠ M.g :=
  fun e => M.bad.absent M.firm.cl (e.symm ▸ M.firm.mg)
lemma Stage.dt (M : Stage G) : M.d ≠ M.t :=
  fun e => M.bad.absent M.firm.cl (e.symm ▸ M.firm.mt)
lemma Stage.nt (M : Stage G) : M.t ∉ M.pair :=
  fun e => e.elim M.firm.ne (fun k => M.dt (show M.t = M.d from k).symm)
lemma Stage.nd (h : M.Match p) : M.d ∉ p.M M.B := by
  rw [h.gaps.me]
  exact M.bad.absent M.firm.cl
lemma Stage.unique (h : M.Match p) : p.Unique M.B := M.firm.one (Stage.lower h)
lemma Stage.one (h : M.Match p) : p.One M.B M.g M.d := Stage.unique h (Stage.mg h)
lemma Stage.cg (h : M.Match p) : p.Cl M.B M.g := Stage.cl h (Stage.mg h)
lemma Stage.existsExit (h : M.Match p) : ∃ x X z, Exit p M.g M.d M.B x X z :=
  Col.One.existsExit (Stage.el h) (Stage.cg h) (Stage.mg h) (Stage.nd h)

lemma Stage.pg (M : Stage G) : M.g ∈ M.pair := .inl rfl
lemma Stage.pd (M : Stage G) : M.d ∈ M.pair := .inr rfl
lemma Stage.mem (M : Stage G) (h : a ∈ M.pair) : a = M.g ∨ a = M.d := h
lemma Stage.pSub (h : M.Match p) : M.pair ⊆ p.M M.B ∪ M.protected := by
  intro a ha
  rcases M.mem ha with rfl|rfl
  · exact .inl (Stage.mg h)
  exact .inr (.inl rfl)

lemma Stage.eq (f : M.Match p) (k : M.Match q) (hx : x ∈ M.B) (ha : a ∈ M.pair) :
    q a x = p a x := by
  have l := Stage.pSub (M := M) (Fix.refl ..) ha
  exact (k.eq hx l).trans (f.eq hx l).symm

lemma Stage.Ok.identical (hp : M.Ok p) (hq : M.Match q) (h : EqOnC p q M.pair) : M.Ok q := by
  obtain ⟨X,z,e⟩ := hp.emits
  exact ⟨hq,_,_,e.eqAt (h M.pd _) (fun _ _ => h M.pg _) (fun _ _ => h M.pd _)⟩

lemma Stage.Ok.localize (hp : M.Ok p) (hq : M.Match q) (k : c = M.g ∨ c = M.d)
    (l : Path p M.t c W) (o : W ⊆ M.Bᶜ)
    (change : ∀ ⦃a⦄, a ∈ M.pair → ∀ x, x ∉ W → q a x = p a x) : M.Ok q := by
  obtain ⟨X,u,e⟩ := hp.emits
  obtain ⟨y,Y,v,f⟩ := Stage.existsExit hq
  by_cases ne : M.x = y
  · exact ⟨hq,_,_,ne.symm ▸ f⟩
  have mask := M.priority hp.fix (y := y) ⟨q,hq,Y,v,f⟩ ne
  have del := Stage.eq hp.fix hq f.base M.pd
  obtain ⟨Z,iz,cZ⟩ := p.conn_cell M.g M.d (show p M.d y ∉ M.B by rw [← del]; exact f.out)
  have i : (W ∩ X).Nonempty := by
    by_contra no
    have h {w} (hw : w ∈ X) : w ∉ W := fun l => no ⟨w,l,hw⟩
    have ex := e.eqAt (Stage.eq hp.fix hq e.base M.pd)
      (fun _ hw => change M.pg _ (h hw)) (fun _ hw => change M.pd _ (h hw))
    exact ne ((Stage.one hq).root ex f)
  have j : (W ∩ Z).Nonempty := by
    by_contra no
    have h {w} (hw : w ∈ Z) : w ∉ W := fun l => no ⟨w,l,hw⟩
    have r : Cell q M.g M.d M.B Z := by
      refine cZ.copy ?_
      intro w hw z
      rw [Col.Adj,Col.Adj,change M.pg _ (h hw),change M.pd _ (h hw)]
    have eq := f.cell.unique r f.tip (del.symm ▸ iz)
    have ey := f.eqAt del.symm (fun _ hw => (change M.pg _ (h (eq ▸ hw))).symm)
      (fun _ hw => (change M.pd _ (h (eq ▸ hw))).symm)
    exact ne ((Stage.one hp.fix).root e ey)
  exact (mask (Stage.nd hp.fix) e ⟨f.base,iz,cZ⟩ k l o i j).elim

/-! ## Exterior ears

An ear is an exterior component incident with the base and having no
missing incidence. Its two ports are both boundary edges.
-/

structure Ear (M : Stage G) (p : Col G) (X : Set G.V) : Prop where
  arm : ∃ y, Arm p M.g M.d M.B y X
  full : ∀ ⦃i⦄, i ∈ X → ¬EndAt p M.g M.d i

def Stage.ears (M : Stage G) (p : Col G) := {i | ∃ X, Ear M p X ∧ i ∈ X}
def Stage.seed (M : Stage G) (p : Col G) := M.B ∪ M.ears p

lemma Ear.cell (h : Ear M p X) : Cell p M.g M.d M.B X := h.arm.choose_spec.cell
lemma Ear.sub (h : Ear M p X) : X ⊆ M.ears p := fun _ i => ⟨X,h,i⟩
lemma Ear.noloop (h : Ear M p X) (ha : a ∈ M.pair) (hi : x ∈ X) : p a x ≠ x := by
  rcases M.mem ha with rfl|rfl
  · exact fun k => h.full hi (.inl k)
  exact fun k => h.full hi (.inr k)
lemma Ear.into (h : Ear M p X) (ha : a ∈ M.pair) (hi : x ∈ X) : p a x ∈ M.seed p := by
  by_cases k : p a x ∈ M.B
  · exact .inl k
  have adj : p.Adj M.g M.d x (p a x) := by
    rcases M.mem ha with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  exact .inr (h.sub (h.cell.shut hi adj k))

lemma Ear.avoid (h : Ear M p X) (e : Exit p M.g M.d M.B y Y z) : Disjoint X Y := by
  refine disjoint_left.mpr ?_
  intro i hi hy
  have eq := e.cell.unique h.cell hy hi
  exact h.full (eq ▸ e.mem) e.last

lemma Stage.Ok.ear (h : M.Ok p) (k : Arm p M.g M.d M.B y Y) (ne : M.x ≠ y) : Ear M p Y := by
  obtain ⟨X,u,e⟩ := h.emits
  exact ⟨⟨y,k⟩,fun z hz f => ne ((Stage.one h.fix).root e ⟨k.base,k.tip,k.cell,hz,f⟩)⟩

lemma Stage.Ok.atEdge (h : M.Ok p) (hy : y ∈ M.B) (ho : p M.d y ∉ M.B)
    (ne : M.x ≠ y) : p M.d y ∈ M.ears p := by
  obtain ⟨X,hX,c⟩ := p.conn_cell M.g M.d ho
  exact (h.ear ⟨hy,hX,c⟩ ne).sub hX

lemma Stage.Ok.someEar (h : M.Ok p) : (M.ears p).Nonempty := by
  obtain ⟨i,hi,j,hj,o,k,ne⟩ := M.bad.fix h.fix (Or.inl rfl)
  by_cases n : M.x = i
  · exact ⟨_,h.atEdge hj k (n.symm ▸ ne)⟩
  exact ⟨_,h.atEdge hi o n⟩

lemma Stage.earOut (h : x ∈ M.ears p) : x ∉ M.B := by
  obtain ⟨_,e,f⟩ := h
  exact e.cell.out f

lemma Stage.noGap (h : x ∈ M.ears p) (ha : a ∈ M.pair) : p a x ≠ x := by
  obtain ⟨_,e,f⟩ := h
  exact e.noloop ha f

lemma Stage.seedClosed (s : M.B ⊆ U) (bg : p.Cl U M.g) (bd : p.Cl U M.d) :
    M.seed p ⊆ U := by
  rintro i (f|⟨X,e,hi⟩)
  · exact s f
  obtain ⟨y,k⟩ := e.arm
  exact e.cell.conn.block ⟨bg,bd⟩ k.tip (bd (s k.base)) hi

def Stage.Save (M : Stage G) (p q : Col G) :=
  ∀ ⦃i⦄, i ∈ M.ears p → ∀ ⦃a⦄, a ∈ M.pair → q a i = p a i

lemma Stage.save (h : Hold p q U M.pair) (s : M.seed p ⊆ U) : M.Save p q := by
  rintro i ⟨X,e,hi⟩ a ha
  exact h ha (s (.inr (e.sub hi))) (s (e.into ha hi)) (e.noloop ha hi)

lemma Ear.copy (h : Ear M p X) (s : M.Save p q) (hp : M.Match p) (hq : M.Match q) : Ear M q X := by
  obtain ⟨i,k⟩ := h.arm
  refine ⟨⟨i,k.base, (Stage.eq hp hq k.base M.pd).symm ▸ k.tip, k.cell.copy ?_⟩,?_⟩
  · intro w hw j
    rw [Col.Adj,Col.Adj,s (h.sub hw) M.pg,s (h.sub hw) M.pd]
  intro w hw
  rw [EndAt,s (h.sub hw) M.pg,s (h.sub hw) M.pd]
  exact h.full hw

lemma Stage.Ok.saved (h : M.Ok p) (hq : M.Match q) (s : M.Save p q) : M.Ok q := by
  obtain ⟨y,Y,z,e⟩ := Stage.existsExit hq
  by_cases ne : M.x = y
  · exact ⟨hq,_,_,ne.symm ▸ e⟩
  have eq := Stage.eq h.fix hq e.base M.pd
  have f := h.atEdge e.base (by rw [← eq]; exact e.out) ne
  obtain ⟨X,k,hi⟩ := f
  exact (disjoint_left.mp ((k.copy s h.fix hq).avoid e) hi (eq ▸ e.tip)).elim

lemma Stage.Ok.seedEq (h : M.Ok p) (hq : M.Match q) (s : M.Save p q) : M.seed q = M.seed p := by
  apply congrArg (fun W => M.B ∪ W)
  refine Subset.antisymm ?_ ?_
  · rintro i ⟨X,e,hi⟩
    obtain ⟨y,k⟩ := e.arm
    obtain ⟨Y,z,j⟩ := (h.saved hq s).emits
    have ne : M.x ≠ y := fun a => disjoint_left.mp (e.avoid j) k.tip (a ▸ j.tip)
    have eq := Stage.eq h.fix hq k.base M.pd
    obtain ⟨Z,f,w⟩ := h.atEdge k.base (by rw [← eq]; exact k.cell.out k.tip) ne
    exact f.sub ((e.cell.unique (f.copy s h.fix hq).cell k.tip (eq.symm ▸ w)) ▸ hi)
  rintro i ⟨X,e,hi⟩
  exact (e.copy s h.fix hq).sub hi

lemma Stage.Ok.blocked (h : M.Ok p) (hq : M.Match q) (u : M.B ⊆ U) (bg : p.Cl U M.g)
    (bd : p.Cl U M.d) (k : Hold p q U M.pair) : M.Ok q :=
  h.saved hq (Stage.save k (Stage.seedClosed u bg bd))

lemma Stage.Ok.repaint (h : M.Ok p) (nx : x ∉ M.B) (ny : y ∉ M.B)
    (hx : p a x = x) (hy : p a y = y) (e : p b x = y) (s : Swap p q a b {x,y}) :
    M.Ok q := by
  have same : Same p q M.B := s.keep (by
    rintro v hv (rfl|k)
    · exact nx hv
    exact ny ((show v = y from k) ▸ hv))
  have hq : M.Match q := h.fix.trans same.fix
  by_cases meet : x ∈ M.ears p ∨ y ∈ M.ears p
  · have oa : a ∉ M.pair := fun k => meet.elim (fun i => Stage.noGap i k hx)
      (fun i => Stage.noGap i k hy)
    by_cases ob : b ∈ M.pair
    · obtain ⟨X,z,f⟩ := h.emits
      have adj : p.Adj M.g M.d x y := by
        rcases M.mem ob with rfl|rfl
        · exact .inl e
        exact .inr e
      have o {w} (hw : w ∈ X) : w ∉ M.ears p := by
        rintro ⟨Y,k,j⟩
        exact disjoint_left.mp (k.avoid f) j hw
      have i : x ∉ X := fun i => meet.elim (o i) (o (f.cell.shut i adj ny))
      have j : y ∉ X := fun j => i (f.cell.shut j adj.symm nx)
      have k : Same p q X := s.keep (by
        rintro v hv (rfl|m)
        · exact i hv
        exact j ((show v = y from m) ▸ hv))
      exact ⟨hq,_,_,f.eqAt (same f.base _) (fun _ l => k l _) (fun _ l => k l _)⟩
    exact h.identical hq (s.eqOn oa ob)
  refine h.saved hq ?_
  intro v hv c _
  apply s.out
  rintro (rfl|k)
  · exact meet (.inl hv)
  exact meet (.inr ((show v = y from k) ▸ hv))

/-- On a path outside the level, rename the closed colour to the spare
root colour. This projects the question to the chosen exit at the base. -/
lemma Stage.Ok.lift (hp : M.Ok p) (u : M.B ⊆ U) (cg : p.Cl U M.g) (ct : p.Cl U M.t)
    (ca : p.Cl U a) (ag : a ≠ M.g) (l : Path p a b X) (o : X ⊆ Uᶜ)
    (s : Swap p q a b X) : M.Ok q := by
  have same : Same p q U := s.keep (fun _ e f => o f e)
  have hq : M.Match q := hp.fix.trans (same.sub u).fix
  by_cases ad : a = M.d
  · subst a
    exact hp.blocked hq u cg ca same.hold
  have n : a ∉ M.pair := fun e => (M.mem e).elim ag ad
  by_cases k : b ∈ M.pair
  · obtain ⟨r,f⟩ := (Col.Block.compl (show p.Block a M.t U from ⟨ca,ct⟩)).swap
    have eq := f.eqOn n M.nt
    have hr := hp.identical (hp.fix.trans (f.onInside.sub u).fix) eq
    have proj : Path r M.t b X := l.copy (fun _ h => f.right (o h)) (fun _ _ => eq k _)
    exact hr.localize hq (M.mem k) proj (fun _ i j => o i (u j))
      (fun _ h _ i => (s.out i _).trans (eq h _).symm)
  exact hp.identical hq (s.eqOn n k)

lemma Stage.Ok.enter (h : M.Ok p) (u : M.B ⊆ U) (cl : p.Closed U) (el : p.El U)
    (o : w ∉ U)
    (k : ∀ ⦃q⦄, M.Ok q → Fix p q U M.protected → w ∈ M.ears q) : p.El (insert w U) := by
  apply el.insert
  intro a ha ma
  have mg := p.mm u (Stage.mg h.fix)
  have mt := p.mm u (Stage.mt h.fix)
  have ag : a ≠ M.g := fun e => Stage.noGap (k h (Fix.refl ..)) M.pg (e ▸ ha)
  obtain ⟨X,hw,c⟩ := p.chain a M.g w
  have path : Path p a M.g X := ⟨c,w,hw,.inl ha⟩
  obtain ⟨i,hi,gi⟩ := ma
  have out : X ⊆ Uᶜ := by
    have block : p.Block a M.g U := ⟨cl ⟨_,hi,gi⟩,cl mg⟩
    exact c.conn.block block.compl hw o
  obtain ⟨q,s⟩ := c.block.swap
  have hq := h.lift u (cl mg) (cl mt) (cl ⟨_,hi,gi⟩) ag path out s
  exact Stage.noGap (k hq (s.keep (fun _ e f => out f e)).fix) M.pg ((s.right hw).trans ha)

lemma Stage.Ok.next (h : M.Ok p) (u : M.B ⊆ U) (no : ¬M.seed p ⊆ U) :
    ∃ w ∉ U, ∀ ⦃q⦄, M.Ok q → Fix p q U M.protected → w ∈ M.ears q := by
  let good := {w | ∀ ⦃q⦄, M.Ok q → Fix p q U M.protected → w ∈ M.ears q}
  by_contra bad
  have all : good ⊆ U := fun w hw => Classical.byContradiction fun o => bad ⟨w,o,hw⟩
  apply no
  rintro i (hi|⟨X,k,hi⟩)
  · exact u hi
  obtain ⟨y,f⟩ := k.arm
  obtain ⟨Y,z,e⟩ := h.emits
  have ne : M.x ≠ y := fun eq => disjoint_left.mp (k.avoid e) f.tip (eq ▸ e.tip)
  have gy : p M.d y ∈ good := by
    intro q hq l
    have eq := Stage.eq h.fix hq.fix f.base M.pd
    rw [← eq]
    exact hq.atEdge f.base (by rw [eq]; exact k.cell.out f.tip) ne
  have sub : X ⊆ good := by
    refine k.cell.conn.spread f.tip gy ?_
    intro v w _ j hw adj q hq l
    obtain ⟨Z,r,hv⟩ := j hq l
    apply r.sub
    refine r.cell.shut hv ?_ (k.cell.out hw)
    have jump {c} (hc : c ∈ M.pair) (e : p c v = w) : q c v = w := by
      have h : c ∈ p.M U ∪ M.protected :=
        (Stage.pSub h.fix hc).imp_left (fun z => p.mm u z)
      exact (l.eq (all j) h).trans e
    exact adj.imp (jump M.pg) (jump M.pd)
  exact all (sub hi)

end ChoiceOfExit

section Hierarchy

variable {M : Stage G} {L : Rule G} {V : Set G.V} {P : Col G → Prop}

/-! ## Passing to a new level

The predicate P keeps precisely the earlier levels needed in subsequent
interchanges. The two fixed colours g and t are always closed at S.
-/

def Col.Sealed (p : Col G) (S : Set G.V) (a : G.C) := a ∈ p.M S ∧ p.Cl S a

structure Site (M : Stage G) (S : Set G.V) (P : Col G → Prop) : Prop where
  sub : M.B ⊆ S
  ok : ∀ {p}, P p → M.Ok p
  el : ∀ {p}, P p → p.El S
  cg : ∀ {p}, P p → p.Cl S M.g
  ct : ∀ {p}, P p → p.Cl S M.t
  links : ∀ {p}, P p → p.Links S
  one : ∀ {p}, P p → ∀ ⦃a b⦄, a ∈ p.M S → a ≠ M.g → p.Cl S a → p.One S a b
  stable : ∀ {p q}, P p → M.Ok q → Fix p q S M.protected → P q
  loose : ∀ {p q a b X}, P p → a ∈ p.M S → ¬p.Cl S a → ¬p.Sealed S b →
    Path p a b X → Avoid p S a b X → Swap p q a b X → P q

lemma Site.roots (h : Site M S P) : G.R ⊆ S := M.firm.roots.trans h.sub
lemma Site.hg (h : Site M S P) (hp : P p) : M.g ∈ p.M G.R := by
  rw [((h.ok hp).fix.gaps.sub M.firm.roots).me]; exact M.firm.hg
lemma Site.ht (h : Site M S P) (hp : P p) : M.t ∈ p.M G.R := by
  rw [((h.ok hp).fix.gaps.sub M.firm.roots).me]; exact M.firm.ht
lemma Site.mg (h : Site M S P) (hp : P p) : M.g ∈ p.M S := p.mm h.roots (h.hg hp)
lemma Site.mt (h : Site M S P) (hp : P p) : M.t ∈ p.M S := p.mm h.roots (h.ht hp)

lemma Avoid.flip (h : Avoid p S a b X) : Avoid p S b a X :=
  fun _ i j => (h i j).symm

lemma Site.sealed (h : Site M S P) (hp : P p) (ma : p.Sealed S a) (ag : a ≠ M.g)
    (l : Path p a b X) (o : Avoid p S a b X) (s : Swap p q a b X) : P q := by
  obtain ⟨x,hx,e⟩ := ma.1
  have out := (h.one hp (b := b) ma.1 ag ma.2).noOther (h.el hp) ma.2 hx e l
    (fun i => (o hx i).1 e)
  exact h.stable hp ((h.ok hp).lift h.sub (h.cg hp) (h.ct hp) ma.2 ag l out s)
    (s.keep (fun _ i j => out j i)).fix

lemma Site.far (h : Site M S P) (hp : P p)
    (da : a ∉ p.M S ∪ M.protected) (db : b ∉ p.M S ∪ M.protected)
    (o : Avoid p S a b X) (s : Swap p q a b X) : P q := by
  have eq := s.eqOn da db
  have sub : M.pair ⊆ p.M S ∪ M.protected := fun _ e =>
    (Stage.pSub (h.ok hp).fix e).imp_left (fun k => p.mm h.sub k)
  have k : Fix p q S M.protected := ⟨s.keepGaps o,fun _ _ _ i => eq i _⟩
  exact h.stable hp ((h.ok hp).identical ((h.ok hp).fix.trans
    (k.sub h.sub (fun _ i => .inr i))) (eq.sub sub)) k

lemma Site.swap (h : Site M S P) (hp : P p)
    (k : Permit M.g M.t (M.protected \ p.M S) (p.M S) a b)
    (l : Path p a b X) (o : Avoid p S a b X) (s : Swap p q a b X) : P q := by
  by_cases ag : a = M.g
  · have bt := k.1 ag
    subst b
    exact h.sealed hp ⟨h.mt hp,h.ct hp⟩ M.firm.ne l.flip o.flip s.flip
  by_cases bg : b = M.g
  · have at' := k.2.1 bg
    subst a
    exact h.sealed hp ⟨h.mt hp,h.ct hp⟩ M.firm.ne l o s
  by_cases ma : p.Sealed S a
  · exact h.sealed hp ma ag l o s
  by_cases mb : p.Sealed S b
  · exact h.sealed hp mb bg l.flip o.flip s.flip
  by_cases i : a ∈ p.M S
  · exact h.loose hp i (fun j => ma ⟨i,j⟩) mb l o s
  by_cases j : b ∈ p.M S
  · exact h.loose hp j (fun e => mb ⟨j,e⟩) ma l.flip o.flip s.flip
  obtain ⟨da,db⟩ := (k.2.2.resolve_left i).resolve_left j
  exact h.far hp (fun f => f.elim i (fun u => da ⟨u,i⟩))
    (fun f => f.elim j (fun u => db ⟨u,j⟩)) o s

lemma Site.repaint (h : Site M S P) (hp : P p) (nx : x ∉ S) (ny : y ∉ S)
    (hx : p a x = x) (hy : p a y = y) (e : p b x = y) (s : Swap p q a b {x,y}) : P q := by
  have k : Same p q S := s.keep (by
    rintro v hv (rfl|i)
    · exact nx hv
    exact ny ((show v = y from i) ▸ hv))
  exact h.stable hp ((h.ok hp).repaint (fun i => nx (h.sub i)) (fun i => ny (h.sub i))
    hx hy e s) k.fix

structure Plan (M : Stage G) (S : Set G.V) (P : Col G → Prop) (Y : Set G.V)
    (L : Rule G) : Prop where
  site : Site M S P
  sy : S ⊆ Y
  shape : ∀ {p}, P p → Y = S ∨ (p.Closed S ∧ ∃ w ∉ S, Y = insert w S)
  el : ∀ {p}, P p → p.El Y
  val : ∀ {p}, P p → L.Valid (p.M S) M.g M.t
  left : ∀ {p}, P p → L.D = M.protected \ p.M S
  funds : ∀ {p}, P p → 2 * L.D.ncard + 4 + S.ncard ≤ (p.M S).ncard + Y.ncard

def Plan.phase (h : Plan M S P Y L) : Phase G where
  S := S
  Y := Y
  L := L
  g := M.g
  t := M.t
  P := P
  sy := h.sy
  shape := h.shape
  el := h.el
  link := h.site.links
  roots := h.site.roots
  hg := h.site.hg
  ht := h.site.mt
  ne := M.firm.ne
  val := h.val
  funds := h.funds
  guard := by
    intro p hp a x _ _ hx out
    have ct := h.site.ct hp
    have ne : M.t ≠ a := fun k => out (k ▸ ct hx)
    exact ⟨M.t,(h.val hp).second.live (h.site.mt hp),M.firm.ne,ne,
      .inr ⟨ct,h.site.one hp (h.site.mt hp) M.firm.ne ct⟩⟩
  swap := fun hp k => h.site.swap hp (by rwa [← h.left hp])
  repaint := fun hp nx ny _ => h.site.repaint hp nx ny

lemma Plan.elementary (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) : p.El U :=
  Phase.elementary (F := h.phase) hp l

lemma Plan.gl (h : Plan M S P Y L) (hp : P p) : M.g ∈ L.live p S :=
  (h.val hp).first.live (h.site.mg hp)
lemma Plan.tl (h : Plan M S P Y L) (hp : P p) : M.t ∈ L.live p S :=
  (h.val hp).second.live (h.site.mt hp)
lemma Plan.small (h : Plan M S P Y L) (hp : P p) {a : G.C}
    (ha : a ∉ p.M S) : L.Free a := (h.val hp).free ha

lemma Plan.cg (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) (k : L.Done p U) :
    p.Cl U M.g := k (L.mono p (h.sy.trans l.sub) (h.gl hp))
lemma Plan.ct (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) (k : L.Done p U) :
    p.Cl U M.t := k (L.mono p (h.sy.trans l.sub) (h.tl hp))
lemma Plan.inB (h : Plan M S P Y L) (l : Grow L p Y U) : M.B ⊆ U :=
  h.site.sub.trans (h.sy.trans l.sub)

lemma Site.identical (h : Site M S P) (hp : P p) (s : Same p q S)
    (i : EqOnC p q M.pair) : P q :=
  h.stable hp ((h.ok hp).identical ((h.ok hp).fix.trans (s.sub h.sub).fix) i) s.fix

def Plan.arena (h : Plan M S P Y L) : Arena G where
  B := S
  Y := Y
  H := M.pair
  L := L
  P := P
  sub := h.sy
  el := h.elementary
  old := fun hp _ ⟨_,e⟩ => (h.val hp).old e
  fixed := h.site.identical
  freeze := by
    intro p q U a hp l k i al na s hold
    have ad := (M.mem i).resolve_left (fun f => na (f.symm ▸ h.site.mg hp))
    subst a
    have ok := h.site.ok hp
    exact h.site.stable hp (ok.blocked (ok.fix.trans (s.sub h.site.sub).fix)
      (h.inB l) (h.cg hp l k) (k al) hold) s.fix

lemma Plan.spares (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) : h.arena.Spares p U := by
  intro x hx ho
  obtain ⟨a,ha⟩ := p.gap x
  have n := (h.elementary hp l).fresh (h.sy.trans l.sub) hx ho ha
  exact ⟨a,M.t,ha,L.mono p h.sy (h.tl hp),(h.val hp).second,M.nt,
    fun e => n (e ▸ h.site.mt hp)⟩

/-- If the repeated colour is the current connecting colour, transfer
the obstruction to the base using the chosen exit. -/
lemma Plan.protect (h : Plan M S P Y L) (hp : P p)
    (path : Path p M.t b W) (o : W ⊆ Sᶜ) (s : X ⊆ W) : h.arena.Cover p b X := by
  intro ib q same ch
  have ok := h.site.ok hp
  have hq : M.Match q := ok.fix.trans (same.sub h.site.sub).fix
  refine h.site.stable hp (ok.localize hq (M.mem ib) path
    (fun _ i j => o i (h.site.sub j)) ?_) same.fix
  intro c hc x nx
  exact (ch hc x).resolve_right (fun f => nx (s f.2))

lemma Plan.pair (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) (k : L.Done p U)
    (path : Path p M.t b W) (o : W ⊆ Sᶜ)
    (hu : u ∈ W) (nu : u ∉ U) (eu : EndAt p M.t b u)
    (hv : v ∈ W) (nv : v ∉ U) (ev : EndAt p M.t b v)
    (ne : u ≠ v) (meet : w ∈ W) (base : w ∈ U) : False := by
  have ct := h.ct hp l k
  obtain ⟨x,X,e⟩ := path.1.toExit ct meet base hu nu eu
  obtain ⟨y,Z,f⟩ := path.1.toExit ct meet base hv nv ev
  obtain ⟨s,i⟩ := e.whole path.1 hu
  obtain ⟨r,j⟩ := f.whole path.1 hv
  have d : x ≠ y := by
    rintro rfl
    exact ne (e.same f)
  have tl := L.mono p (h.sy.trans l.sub) (h.tl hp)
  exact Arena.pair (R := h.arena) hp l k (h.spares hp l) tl M.nt e f d
    (o i) (h.protect hp path o (insert_subset i s))
    (o j) (h.protect hp path o (insert_subset j r))

lemma Plan.oldGap (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) (k : L.Done p U)
    (no : ¬p.Cl U a) (hx : x ∈ U) (f : p a x = x) : x ∈ S := by
  by_contra ho
  have n := (h.elementary hp l).fresh (h.sy.trans l.sub) hx ho f
  exact no (k ((h.small hp n).live ⟨x,hx,f⟩))

lemma Plan.oneT (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) (k : L.Done p U) :
    p.One U M.t b := by
  by_contra no
  have nc : ¬p.Cl U b := fun f => no (Col.closedOne f)
  have mt := h.site.mt hp
  have tl := h.site.one hp (b := b) mt M.firm.ne (h.site.ct hp)
  have sub := h.sy.trans l.sub
  obtain ⟨i,hi,e⟩ := mt
  obtain ⟨W,path,oi,w,hw,wi⟩ := Col.second no (sub hi) e
  have o := tl.noOther (h.site.el hp) (h.site.ct hp) hi e path oi
  have out {z} (hz : z ∈ W) (ez : EndAt p M.t b z) : z ∉ U := by
    intro zu
    rcases ez with f|f
    · exact oi (h.elementary hp l zu (sub hi) f e ▸ hz)
    exact o hz (h.oldGap hp l k nc zu f)
  obtain ⟨z,hz,f⟩ := path.2
  obtain ⟨u,hu,v,hv,d,eu,ev⟩ := path.ends hw hz (fun m => out hz f (m ▸ wi))
  exact h.pair hp l k path o hu (out hu eu) eu hv (out hv ev) ev d hw wi

lemma Plan.one (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) (k : L.Done p U)
    (ag : a ≠ M.g) (ca : p.Cl U a) : p.One U a b := by
  by_cases cb : p.Cl U b
  · exact Col.closedOne cb
  have ct := h.ct hp l k
  have ba : b ≠ a := fun e => cb (e.symm ▸ ca)
  have bt : b ≠ M.t := fun e => cb (e.symm ▸ ct)
  obtain ⟨q,s⟩ := (Col.Block.compl (show p.Block a M.t U from ⟨ca,ct⟩)).swap
  have m := s.onInside
  have r := m.sub (h.sy.trans l.sub)
  have hq : P q := by
    by_cases ad : a = M.d
    · subst a
      have ok := h.site.ok hp
      exact h.site.stable hp (ok.blocked (ok.fix.trans (m.sub (h.inB l)).fix)
        (h.inB l) (h.cg hp l k) ca m.hold) r.fix
    exact h.site.identical hp r (s.eqOn (fun i => (M.mem i).elim ag ad) M.nt)
  exact (h.oneT hq (l.same m) (k.same m)).rename s ba bt

lemma Plan.newLink (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) (k : L.Done p U)
    (hx : x ∈ U) (hy : y ∈ U) (ha : p a x = x) (hb : p b y = y) (nx : x ∉ S) :
    p.Link a b x y := by
  have el := h.elementary hp l
  have na := el.fresh (h.sy.trans l.sub) hx nx ha
  have ag : a ≠ M.g := fun e => na (e.symm ▸ h.site.mg hp)
  have ca := k ((h.small hp na).live ⟨x,hx,ha⟩)
  exact (h.one hp l k ag ca).link el ca hx hy ha hb

lemma Plan.links (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) (k : L.Done p U) :
    p.Links U := by
  intro x hx y hy a b ha hb
  by_cases i : x ∈ S
  · by_cases j : y ∈ S
    · exact h.site.links hp i j ha hb
    exact (h.newLink hp l k hy hx hb ha j).flip
  exact h.newLink hp l k hx hy ha hb i

lemma Rule.Done.fix (h : L.Done p U) (s : Fix p q U D) : L.Done q U := by
  intro a ha
  rw [s.gaps.live] at ha
  exact s.cl (.inl ha.1) (h ha)

lemma Rule.Done.move (h : L.Done p U) (k : Gaps p q U)
    (s : EqOnC p q (L.live p U)) : L.Done q U := by
  intro a ha i hi
  rw [k.live] at ha
  rw [s ha]
  exact h ha hi

def Advance (P : Col G → Prop) (Y : Set G.V) (L : Rule G) (p : Col G) (U : Set G.V)
    (q : Col G) := P q ∧ Grow L q Y U ∧ L.Done q U ∧ Gaps p q U

lemma Advance.here (hp : P p) (h : Grow L p Y U) (k : L.Done p U) : Advance P Y L p U p :=
  ⟨hp,h,k,fun _ _ _ => Iff.rfl⟩

lemma Plan.loose (h : Plan M S P Y L) (f : Advance P Y L p U q)
    (ma : a ∈ q.M U) (na : ¬q.Cl U a) (nb : ¬q.Sealed U b)
    (l : Path q a b X) (o : Avoid q U a b X) (s : Swap q r a b X) : Advance P Y L p U r := by
  obtain ⟨hq,j,k,g⟩ := f
  have i : a ∉ L.live q U := fun u => na (k u)
  have t : b ∉ L.live q U := fun u => nb ⟨u.1,k u⟩
  have old : a ∈ q.M S := Classical.byContradiction fun e => i ((h.small hq e).live ma)
  have ag : a ≠ M.g := fun e => na (e.symm ▸ h.cg hq j k)
  have bg : b ≠ M.g := fun e => t (e.symm ▸ L.mono q (h.sy.trans j.sub) (h.gl hq))
  have permit : Permit M.g M.t L.D (q.M S) a b :=
    ⟨fun e => (ag e).elim,fun e => (bg e).elim,.inl old⟩
  have hr := h.phase.swap hq permit l (fun _ e => o (h.sy.trans j.sub e)) s
  have z := s.keepGaps o
  have d := s.eqOn i t
  exact ⟨hr,(j.choose_spec.agree z (d.sub j.choose_spec.used)).grow,k.move z d,g.trans z⟩

lemma Plan.advance (h : Plan M S P Y L) (l : Grow L p Y U) :
    Site M U (Advance P Y L p U) where
  sub := h.inB l
  ok := fun f => h.site.ok f.1
  el := fun f => h.elementary f.1 f.2.1
  cg := fun f => h.cg f.1 f.2.1 f.2.2.1
  ct := fun f => h.ct f.1 f.2.1 f.2.2.1
  links := fun f => h.links f.1 f.2.1 f.2.2.1
  one := fun f _ _ _ => h.one f.1 f.2.1 f.2.2.1
  loose := h.loose
  stable := by
    rintro q r ⟨hq,j,k,g⟩ ok f
    exact ⟨h.site.stable hq ok (f.sub (h.sy.trans l.sub) (fun _ i => .inr i)),j.fix f,
      k.fix f,g.trans f.gaps⟩

/-! ## Fully closed levels -/

structure Level (M : Stage G) (p : Col G) (U : Set G.V) : Prop where
  ok : M.Ok p
  sub : M.B ⊆ U
  el : p.El U
  cl : p.Closed U
  one : ∀ ⦃q⦄, M.Ok q → Fix p q U M.protected → ∀ ⦃a b⦄, a ∈ q.M U → a ≠ M.g → q.One U a b

lemma Stage.Ok.level (hp : M.Ok p) : Level M p M.B :=
  ⟨hp,Subset.rfl,Stage.el hp.fix,Stage.cl hp.fix,
    fun _ h _ _ _ ha _ => Stage.unique h.fix ha⟩

lemma Site.level (h : Site M S P) (hp : P p) (cl : p.Closed S) : Level M p S :=
  ⟨h.ok hp,h.sub,h.el hp,cl,fun _ ok k _ _ ha ne =>
    h.one (h.stable hp ok k) ha ne (k.closed cl ha)⟩

def Stage.Stable (M : Stage G) (p : Col G) (S : Set G.V) (q : Col G) :=
  M.Ok q ∧ Fix p q S M.protected

lemma Level.stable (h : Level M p S) : M.Stable p S p := ⟨h.ok,Fix.refl ..⟩

lemma Level.site (h : Level M p S) : Site M S (M.Stable p S) where
  sub := h.sub
  ok := fun k => k.1
  el := fun k => k.2.gaps.el h.el
  cg := fun k => k.2.closed h.cl (Col.mm _ h.sub (Stage.mg k.1.fix))
  ct := fun k => k.2.closed h.cl (Col.mm _ h.sub (Stage.mt k.1.fix))
  links := by
    rintro q ⟨_,k⟩ x hx y hy a b e f
    have c := k.closed h.cl
    exact (Col.closedOne (c ⟨_,hy,f⟩)).link (k.gaps.el h.el) (c ⟨_,hx,e⟩) hx hy e f
  one := fun k _ _ ha ne _ => h.one k.1 k.2 ha ne
  stable := fun k ok i => ⟨ok,k.2.trans i⟩
  loose := fun k ma n => (n (k.2.closed h.cl ma)).elim

lemma Level.funds (h : Level M p S) :
    2 * (M.protected \ p.M S).ncard + 3 ≤ (p.M S).ncard := by
  have k : (M.protected \ p.M S).ncard ≤ M.protected.ncard := ncard_le_ncard sdiff_subset
  have n : M.protected.ncard ≤ M.D.ncard + 1 := ncard_insert_le _ _
  have s := ncard_le_ncard (p.mm h.sub)
  rw [h.ok.fix.gaps.me] at s
  have := M.firm.funds
  omega

lemma Level.jump (h : Level M p S) (o : w ∉ S)
    (k : ∀ ⦃q⦄, M.Stable p S q → w ∈ M.ears q) :
    ∃ L, Plan M S (M.Stable p S) (insert w S) L := by
  obtain ⟨L,e,v⟩ := Rule.alloc (H := p.M S) (D := M.protected \ p.M S) M.g M.t
    (fun _ i => i.2) (by have := h.funds; omega)
  refine ⟨L,h.site,subset_insert _ _,fun f => .inr ⟨f.2.closed h.cl,w,o,rfl⟩,?_,?_,?_,?_⟩
  · intro q f
    exact f.1.enter h.sub (f.2.closed h.cl) (f.2.gaps.el h.el) o
      (fun _ ok i => k ⟨ok,f.2.trans i⟩)
  · intro q f
    rw [f.2.gaps.me]
    exact v
  · intro q f
    rwa [f.2.gaps.me]
  intro q f
  rw [f.2.gaps.me,e,ncard_insert_of_notMem o]
  have := h.funds
  omega

/-! ## Refreshing a blocked pair

Only a connecting colour that has not yet become missing needs a pair.
For the one preventing closure, reserve two newly acquired colours.
-/

def Rule.trim (L : Rule G) (I : Set G.C) : Rule G :=
  ⟨I,fun a => if a ∈ I then L.pair a else ∅⟩

lemma Rule.trimPair : a ∈ (L.trim I).pair d ↔ d ∈ I ∧ a ∈ L.pair d := by
  by_cases e : d ∈ I <;> simp [Rule.trim,e]

lemma Rule.Valid.trim (v : L.Valid H g t) (h : H ⊆ D)
    (s : I ⊆ L.D) (k : ∀ i ∈ I, i ∉ D) : (L.trim I).Valid D g t where
  absent := fun d e => k d e
  size := by
    intro d hd
    change d ∈ I at hd
    simp [Rule.trim,hd,v.size (s hd)]
  owner := fun _ _ i => (Rule.trimPair.mp i).1
  old := fun _ _ i => h (v.old (Rule.trimPair.mp i).2)
  uniq := fun _ _ _ i j => v.uniq (Rule.trimPair.mp i).2 (Rule.trimPair.mp j).2
  first := fun d i => v.first d (Rule.trimPair.mp i).2
  second := fun d i => v.second d (Rule.trimPair.mp i).2

lemma Rule.Valid.refresh (v : L.Valid H g t) (hg : g ∈ H) (ht : t ∈ H)
    (h : H ⊆ D) (enough : H.ncard + 2 ≤ D.ncard)
    (k : a ∈ L.pair d) (nd : d ∉ D) :
    ∃ K : Rule G, K.Valid D g t ∧ K.D = L.D \ D ∧ K.Free a := by
  let I := (L.D \ D) \ {d}
  have s : I ⊆ L.D := fun _ e => e.1.1
  have sub := v.trim h s (fun _ e => e.1.2)
  have two : 1 < (D \ H).ncard := by
    have := ncard_sdiff_add_ncard_of_subset h
    omega
  obtain ⟨j,hj,m,hm,ne⟩ := (one_lt_ncard (toFinite _)).mp two
  have u : ({j,m} : Set G.C) ⊆ D \ H := insert_subset hj (singleton_subset_iff.mpr hm)
  have old : insert g (insert t (L.trim I).used) ⊆ H := by
    refine insert_subset hg (insert_subset ht ?_)
    exact fun _ ⟨_,i⟩ => v.old (Rule.trimPair.mp i).2
  have w := sub.put (d := d) (u.trans sdiff_subset) (ncard_pair ne)
    (disjoint_left.mpr fun _ l f => (u l).2 (old f)) nd
  refine ⟨_,w,?_,?_⟩
  · change insert d I = L.D \ D
    exact insert_sdiff_self_of_mem (show d ∈ L.D \ D from ⟨v.owner k,nd⟩)
  intro b hb
  change a ∈ Function.update (L.trim I).pair d {j,m} b at hb
  by_cases e : b = d
  · subst b
    rw [Function.update_self] at hb
    exact (u hb).2 (v.old k)
  rw [Function.update_of_ne e] at hb
  exact e (v.uniq (Rule.trimPair.mp hb).2 k)

lemma Col.El.gain (el : p.El U) (s : S ⊆ U) (ne : S ≠ U)
    (o : Odd S.ncard) (u : Odd U.ncard) : (p.M S).ncard + 2 ≤ (p.M U).ncard := by
  have k := ncard_lt_ncard (show S ⊂ U from ⟨s,fun i => ne (Subset.antisymm s i)⟩)
  obtain ⟨x,hx⟩ := o
  obtain ⟨y,hy⟩ := u
  have := el.more s
  omega

lemma Plan.gain (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) (k : L.Done p U)
    (ne : S ≠ U) : (p.M S).ncard + 2 ≤ (p.M U).ncard := by
  have sub := h.sy.trans l.sub
  have el := h.elementary hp l
  have mt := h.site.mt hp
  exact el.gain sub ne ((h.site.el hp).odd mt (h.site.ct hp))
    (el.odd (p.mm sub mt) (h.ct hp l k))

lemma Plan.next (h : Plan M S P Y L) (hp : P p) (l : Grow L p Y U) (k : L.Done p U)
    (ne : S ≠ U) (nc : ¬p.Closed U) :
    ∃ K, Plan M U (Advance P Y L p U) U K ∧ ¬ K.Done p U := by
  have w : ∃ a ∈ p.M U, ¬p.Cl U a :=
    Classical.byContradiction fun f => nc fun a i => Classical.byContradiction fun z => f ⟨a,i,z⟩
  obtain ⟨a,ma,no⟩ := w
  obtain ⟨d,r,o⟩ := Rule.blocked ma (show a ∉ L.live p U from fun i => no (k i))
  have sub := p.mm (h.sy.trans l.sub)
  have n := h.gain hp l k ne
  obtain ⟨K,v,e,f⟩ := (h.val hp).refresh (h.site.mg hp) (h.site.mt hp) sub n r o
  refine ⟨K,⟨h.advance l,Subset.rfl,fun _ => .inl rfl,
    fun i => h.elementary i.1 i.2.1,?_,?_,?_⟩,fun cl => no (cl (f.live ma))⟩
  · intro q hq
    rwa [hq.2.2.2.me]
  · intro q hq
    rw [hq.2.2.2.me,e,h.left hp]
    exact Subset.antisymm (fun _ i => ⟨i.1.1,i.2⟩)
      (fun _ i => ⟨⟨i.1,fun z => i.2 (sub z)⟩,i.2⟩)
  intro q hq
  rw [hq.2.2.2.me,e]
  have len : Y.ncard ≤ S.ncard + 1 := by
    rcases h.shape hp with z|⟨_,b,i,z⟩
    · rw [z]; omega
    rw [z,ncard_insert_of_notMem i]
  have m := ncard_le_ncard (sdiff_subset (s := L.D) (t := p.M U))
  have := h.funds hp
  omega

lemma Plan.finish (h : Plan M S P Y L) (hp : P p)
    (progress : Y ≠ S ∨ ¬ L.Done p S) :
    ∃ U, Grow (plain G) p Y U ∧ Level M p U := by
  generalize hn : (univ : Set G.V).ncard - S.ncard = n
  induction n using Nat.strong_induction_on generalizing S Y L P with
  | h n ih =>
    obtain ⟨U,l,k⟩ := Grow.close L p Y
    have sub := h.sy.trans l.sub
    have ne : S ≠ U := by
      rintro rfl
      exact progress.elim (fun f => f (Subset.antisymm l.sub h.sy)) (fun f => f k)
    by_cases cl : p.Closed U
    · exact ⟨U,l.plain,(h.advance l).level (.here hp l k) cl⟩
    obtain ⟨K,next,no⟩ := h.next hp l k ne cl
    have inc := ncard_lt_ncard (show S ⊂ U from ⟨sub,fun i => ne (Subset.antisymm sub i)⟩)
    have ub := ncard_le_ncard (subset_univ U)
    have lt : (univ : Set G.V).ncard - U.ncard < n := by omega
    obtain ⟨W,r,w⟩ := ih _ lt next (Advance.here hp l k) (.inr no) rfl
    exact ⟨W,l.plain.trans r,w⟩

/-! ## Incorporating all ears -/

lemma Level.more (h : Level M p S) (nc : ¬ M.seed p ⊆ S)
    (sub : S ⊆ T) (seed : M.seed p ⊆ T) (cl : p.Closed T) :
    ∃ U, Level M p U ∧ U ⊆ T ∧ S.ncard < U.ncard := by
  obtain ⟨w,o,k⟩ := h.ok.next h.sub nc
  obtain ⟨L,l⟩ := h.jump o (fun _ f => k f.1 f.2)
  have ne : insert w S ≠ S := fun e => o (e ▸ mem_insert w S)
  obtain ⟨U,g,r⟩ := l.finish h.stable (.inl ne)
  have m := ncard_le_ncard g.sub
  rw [ncard_insert_of_notMem o] at m
  have i : w ∈ M.seed p := .inr (k h.ok (Fix.refl ..))
  exact ⟨U,r,g.inside (plain_done.mpr cl) (insert_subset (seed i) sub),m⟩

theorem Stage.Ok.complete (hp : M.Ok p) (g : Grow (plain G) p (M.seed p) T)
    (cl : p.Closed T) : Level M p T := by
  have sub : M.B ⊆ T := subset_union_left.trans g.sub
  obtain ⟨S,⟨h,u⟩,max⟩ := exists_max_image {S | Level M p S ∧ S ⊆ T} Set.ncard (toFinite _)
    ⟨M.B,hp.level,sub⟩
  by_cases k : M.seed p ⊆ S
  · exact (Subset.antisymm u (g.inside (plain_done.mpr h.cl) k)) ▸ h
  obtain ⟨U,r,w,i⟩ := h.more k u g.sub cl
  exact (i.not_ge (max U ⟨r,w⟩)).elim

lemma Stage.Ok.grown (hp : M.Ok p) (g : Grow (plain G) p (M.seed p) U) : p.El U := by
  obtain ⟨T,r,k⟩ := Grow.close (plain G) p (M.seed p)
  exact (hp.complete r (plain_done.mp k)).el.sub (g.inside k r.sub)

def Stage.Kept (M : Stage G) (p q : Col G) :=
  M.Match q ∧ Hold p q (M.seed p) M.pair

lemma Stage.Ok.kept (hp : M.Ok p) (k : M.Kept p q) : M.Ok q :=
  hp.saved k.1 (Stage.save k.2 Subset.rfl)

lemma Stage.Ok.keptSeed (hp : M.Ok p) (k : M.Kept p q) : M.seed q = M.seed p :=
  hp.seedEq k.1 (Stage.save k.2 Subset.rfl)

lemma Stage.Ok.strongFix (hp : M.Ok p) (sub : M.seed p ⊆ U) (f : Fix p q U M.protected) :
    M.Kept p q := by
  have bu : M.B ⊆ U := subset_union_left.trans sub
  refine ⟨hp.fix.trans (f.sub bu (fun _ i => .inr i)),?_⟩
  intro c hc x hx _ _
  exact f.eq (sub hx) ((Stage.pSub hp.fix hc).imp_left (fun i => p.mm bu i))

lemma Stage.keep (h : M.Kept p q) (k : Same q r M.B) (m : Hold q r (M.seed p) M.pair) :
    M.Kept p r := ⟨h.1.trans k.fix,h.2.trans m⟩

def Stage.Ok.arena (hp : M.Ok p) : Arena G where
  B := M.B
  Y := M.seed p
  H := M.pair
  L := plain G
  P := M.Kept p
  sub := subset_union_left
  el := by
    intro q U h g
    rw [← hp.keptSeed h] at g
    exact (hp.kept h).grown g
  old := fun _ _ ⟨_,e⟩ => e.elim
  fixed := fun h k i => Stage.keep h k i.hold
  freeze := fun h g _ _ _ _ k i => Stage.keep h k (i.sub g.sub)

lemma Stage.hgr (h : M.Match p) : M.g ∈ p.M G.R := by
  rw [(h.gaps.sub M.firm.roots).me]; exact M.firm.hg
lemma Stage.htr (h : M.Match p) : M.t ∈ p.M G.R := by
  rw [(h.gaps.sub M.firm.roots).me]; exact M.firm.ht

lemma Stage.Ok.shield (hp : M.Ok p) (g : Grow (plain G) p (M.seed p) T)
    (cl : p.Closed T) : Shield p T M.protected M.g M.t := by
  intro A s ne
  have bt : M.B ⊆ T := subset_union_left.trans g.sub
  by_cases small : A ⊆ M.B
  · obtain ⟨x,hx,h⟩ := M.firm.shield small ne
    refine ⟨x,hx,?_⟩
    intro q f y hy d
    have l := (hp.strongFix g.sub f).1
    exact (h (Stage.lower l) hy d).up bt (small hx) (small hy)
      (f.closed cl (q.mm bt (Stage.mg l)))
  obtain ⟨x,hx,o,Z,u,k⟩ := g.select subset_union_left s small
  refine ⟨x,hx,?_⟩
  intro q f y hy d
  have i := hp.strongFix g.sub f
  have lock : ∀ c ∈ q.M G.R, c ≠ M.g → c ∉ M.pair := by
    intro c m ng l
    have eq := (M.mem l).resolve_left ng
    exact Stage.nd i.1 (eq ▸ q.mm M.firm.roots m)
  exact Arena.clear (R := hp.arena) i rfl (k f) (f.closed cl)
    (M.firm.roots.trans subset_union_left) (Stage.hgr i.1) (Stage.htr i.1) M.firm.ne lock
    (fun _ a b => Stage.keep i a (b.sub g.sub)) o (u hy) d

/-! ## Maximality

A completed stage contains all the ears of its base. Stability on the completion
retains them, so interchanges outside the completion also allow the
first root colour to be treated by renaming it to the second one.
-/

lemma Stage.Ok.completeOne (hp : M.Ok p) (g : Grow (plain G) p (M.seed p) T)
    (cl : p.Closed T) (f : Fix p q T M.protected) : q.Unique T := by
  intro a b ma
  have lvl := hp.complete g cl
  have ok := hp.kept (hp.strongFix g.sub f)
  by_cases ag : a = M.g
  · subst a
    have mt := q.mm lvl.sub (Stage.mt ok.fix)
    have cg := f.closed cl ma
    have ct := f.closed cl mt
    by_cases cb : q.Cl T b
    · exact Col.closedOne cb
    obtain ⟨r,s⟩ := (Col.Block.compl (show q.Block M.g M.t T from ⟨cg,ct⟩)).swap
    have k := f.trans s.onInside.fix
    have h := hp.kept (hp.strongFix g.sub k)
    have tr : M.t ∈ r.M T := by rwa [s.onInside.gaps.me]
    exact (lvl.one h k tr M.firm.ne).rename s
      (fun e => cb (e.symm ▸ cg)) (fun e => cb (e.symm ▸ ct))
  exact lvl.one ok f ma ag

lemma Stage.Ok.bigger (hp : M.Ok p) (g : Grow (plain G) p (M.seed p) T) :
    M.B.ncard < T.ncard := by
  obtain ⟨x,hx⟩ := hp.someEar
  exact ncard_lt_ncard ⟨subset_union_left.trans g.sub,
    fun e => Stage.earOut hx (e (g.sub (.inr hx)))⟩

theorem Stage.Ok.firm (hp : M.Ok p) (g : Grow (plain G) p (M.seed p) T)
    (cl : p.Closed T) : Firm p T M.protected M.g M.t := by
  have lvl := hp.complete g cl
  have h := M.firm
  refine ⟨h.roots.trans lvl.sub,Stage.hgr hp.fix,Stage.htr hp.fix,h.ne,lvl.el,cl,?_,
    fun _ f => hp.completeOne g cl f,hp.shield g cl⟩
  have mg := p.mm lvl.sub (Stage.mg hp.fix)
  have ne : M.B ≠ T := fun eq => (hp.bigger g).ne (congrArg Set.ncard eq)
  have gain := lvl.el.gain lvl.sub ne h.odd (lvl.el.odd mg (cl mg))
  rw [hp.fix.gaps.me] at gain
  have m : M.protected.ncard ≤ M.D.ncard + 1 := ncard_insert_le _ _
  have := h.funds
  omega

/-- A stage with a repeated boundary colour is strictly extendible. -/
lemma Firm.extend (h : Firm p S D g t) (no : ¬p.Strong S) :
    ∃ (q : Col G), ∃ U H a b, Firm q U H a b ∧ S.ncard < U.ncard := by
  obtain ⟨d,bad⟩ := Col.defect no
  obtain ⟨M,e⟩ := h.stage bad
  obtain ⟨q,hq⟩ := M.start
  obtain ⟨U,l,k⟩ := Grow.close (plain G) q (M.seed q)
  exact ⟨q,U,_,_,_,hq.firm l (plain_done.mp k),e ▸ hq.bigger l⟩

theorem play (G : Board) (p : Col G) :
    ∃ (q : Col G) (U : Set G.V), G.R ⊆ U ∧ q.El U ∧ q.Closed U ∧ q.Strong U := by
  obtain ⟨g,hg⟩ := p.gap G.l
  obtain ⟨t,ne,ht⟩ := p.spare G.lR g
  obtain ⟨S,k,c⟩ := Grow.close (plain G) p G.R
  have base := Col.rootFirm k (plain_done.mp c) (g := g) (t := t)
    ⟨_,G.lR,hg⟩ ⟨_,G.lR,ht⟩ ne
  let stages := {U | ∃ (q : Col G), ∃ D a b, Firm q U D a b}
  obtain ⟨U,⟨q,D,a,b,h⟩,max⟩ := exists_max_image stages Set.ncard (toFinite _)
    ⟨S,p,∅,g,t,base⟩
  refine ⟨q,U,h.roots,h.el,h.cl,?_⟩
  by_contra no
  obtain ⟨r,W,H,i,j,f,d⟩ := h.extend no
  exact d.not_ge (max W ⟨r,H,i,j,f⟩)

end Hierarchy

end ColouringTheory

/-! ## Returning to multigraphs

A trace identifies each nontrivial matching incidence with an edge of
the chosen colour in F other than e. Properness supplies uniqueness at
a vertex, even with parallel edges. The global degree hypothesis gives
a gap at every vertex and an extra one at each end of e.
-/

section Incidence

variable {V E : Type} {k : ℕ} {j : E → Sym2 V} {F : Finset E} {e : E}
  {f : E → Fin k} {m : Fin k → V → V}

def Proper (j : E → Sym2 V) (F : Finset E) (e : E) (f : E → Fin k) :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
    (∃ x, x ∈ j a ∧ x ∈ j b) → f a ≠ f b

def AtV (j : E → Sym2 V) (F : Finset E) (e : E) (f : E → Fin k) (x : V) (a : Fin k) :=
  ∃ i ∈ F, i ≠ e ∧ x ∈ j i ∧ f i = a

structure Trace (j : E → Sym2 V) (F : Finset E) (e : E) (f : E → Fin k)
    (m : Fin k → V → V) : Prop where
  prop : Proper j F e f
  pair : ∀ i ∈ F, i ≠ e → ∀ x (h : x ∈ j i), m (f i) x = Sym2.Mem.other h
  full : ∀ x a, m a x ≠ x → AtV j F e f x a

def Legal (j : E → Sym2 V) (F : Finset E) (e : E) (m : Fin k → V → V) :=
  ∃ f, Trace j F e f m

lemma realize (h : Proper j F e f) : ∃ m, Trace j F e f m := by
  let m (a : Fin k) (x : V) := if hx : AtV j F e f x a then
    Sym2.Mem.other hx.choose_spec.2.2.1 else x
  refine ⟨m,h,?_,?_⟩
  · intro i hi ne x hx
    have H : AtV j F e f x (f i) := ⟨i,hi,ne,hx,rfl⟩
    have d : H.choose = i := by
      obtain ⟨hi',ne',hx',he⟩ := H.choose_spec
      exact Classical.byContradiction fun hn => h _ hi' _ hi ne' ne hn ⟨x,hx',hx⟩ he
    rw [show m (f i) x = Sym2.Mem.other H.choose_spec.2.2.1 from dif_pos H]
    rw [← Sym2.congr_right (a := x), Sym2.other_spec, Sym2.other_spec, d]
  · intro x a ne
    by_contra h
    exact ne (dif_neg h)

lemma Trace.inv (h : Trace j F e f m) (a : Fin k) (x : V) : m a (m a x) = x := by
  by_cases e : m a x = x
  · rw [e,e]
  obtain ⟨i,hi,di,hx,rfl⟩ := h.full x a e
  rw [h.pair i hi di x hx, h.pair i hi di _ (Sym2.other_mem hx), Sym2.other_invol]

lemma Trace.move (h : Trace j F e f m) (σ : V → Equiv.Perm (Fin k))
    (hs : ∀ a x, σ (m a x) a = σ x a) :
    Legal j F e (fun a x => m ((σ x).symm a) x) := by
  let c (i : E) := σ (j i).out.1 (f i)
  have eq (i) (hi : i ∈ F) (di : i ≠ e) (x) (hx : x ∈ j i) : c i = σ x (f i) := by
    have ho : s((j i).out.1,(j i).out.2) = j i := (j i).out_eq
    have h' : (j i).out.1 ∈ s(x,Sym2.Mem.other hx) := by
      rw [Sym2.other_spec]
      exact Eq.mp (congrArg (fun z : Sym2 V => (j i).out.1 ∈ z) ho) (Sym2.mem_mk_left _ _)
    rcases Sym2.mem_iff.mp h' with h'|h'
    · exact congrArg (fun v => σ v (f i)) h'
    · exact (congrArg (fun v => σ v (f i)) h').trans (by
        rw [← h.pair i hi di x hx, hs])
  refine ⟨c,?_,?_,?_⟩
  · rintro i hi l hl di dl ne ⟨x,hx,hy⟩
    rw [eq i hi di x hx, eq l hl dl x hy]
    exact (σ x).injective.ne (h.prop i hi l hl di dl ne ⟨x,hx,hy⟩)
  · intro i hi di x hx
    rw [eq i hi di x hx, Equiv.symm_apply_apply, h.pair i hi di x hx]
  · intro x a H
    obtain ⟨i,hi,di,hx,hf⟩ := h.full x _ H
    exact ⟨i,hi,di,hx,by rw [eq i hi di x hx, hf, Equiv.apply_symm_apply]⟩

lemma Trace.occurs (h : Trace j F e f m) (hl : ∀ i, ¬ (j i).IsDiag)
    (x : V) (a : Fin k) : AtV j F e f x a ↔ m a x ≠ x := by
  refine ⟨?_, h.full x a⟩
  rintro ⟨i,hi,di,hx,rfl⟩
  rw [h.pair i hi di x hx]
  exact Sym2.other_ne (hl i) hx

open Finset in
lemma Trace.room [Fintype E] [DecidableEq V] (h : Trace j F e f m)
    (hd : ∀ v, (univ.filter fun i => v ∈ j i).card + 1 ≤ k) (x : V)
    (s : Finset (Fin k)) (hs : s.card ≤ if x ∈ j e then 1 else 0) :
    ∃ a, a ∉ s ∧ m a x = x := by
  let I := univ.filter fun i => x ∈ j i
  have hi : (I.erase e).card + s.card < k := by
    have hi : I.card + 1 ≤ k := hd x
    by_cases hx : x ∈ j e
    · rw [if_pos hx] at hs
      have he : e ∈ I := mem_filter.mpr ⟨mem_univ _,hx⟩
      have hh := card_erase_lt_of_mem he
      omega
    · rw [if_neg hx] at hs
      have hh := Finset.card_le_card (erase_subset e I)
      omega
  by_contra hno
  have sub : (univ : Finset (Fin k)) ⊆ ((I.erase e).image f ∪ s) := by
    intro a _
    by_cases ha : a ∈ s
    · exact mem_union_right _ ha
    obtain ⟨i,_,di,hx,hf⟩ := h.full x a (fun eq => hno ⟨a,ha,eq⟩)
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_erase.mpr
      ⟨di,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,hf⟩)
  have h1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := I.erase e) (f := f)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

def Wins (G : Board) :=
  ∃ (q : Col G) (U : Set G.V), G.R ⊆ U ∧ q.El U ∧ q.Closed U ∧ q.Strong U

theorem transfer (play : ∀ G, Col G → Wins G) : OMA.GoldbergOdd.CriticalExtension := by
  intro V E _ _ _ j hl k hd F e he hn hc
  obtain ⟨l,r,hr⟩ : ∃ l r, j e = s(l,r) :=
    ⟨(j e).out.1,(j e).out.2,(j e).out_eq.symm⟩
  have mem (x : V) : x ∈ j e ↔ x ∈ ({l,r} : Set V) := by rw [hr, Sym2.mem_iff]; rfl
  have ne : l ≠ r := fun hy => hl e (hr.symm ▸ Sym2.mk_isDiag_iff.mpr hy)
  have sep {m : Fin k → V → V} (h : Legal j F e m) (a) (ha : m a l = l)
      (hb : m a r = r) : False := by
    obtain ⟨f,h⟩ := h
    have no (i) (hi : i ∈ F) (di : i ≠ e) (x) (hx : x ∈ j i) (hy : x ∈ j e) : f i ≠ a := by
      intro eq
      apply ((h.occurs hl x a).mp ⟨i,hi,di,hx,eq⟩)
      rw [hr, Sym2.mem_iff] at hy
      rcases hy with rfl|rfl <;> assumption
    apply hn
    refine ⟨fun i => if i = e then a else f i, ?_⟩
    rintro i hi b hB hib ⟨x,hx,hy⟩
    dsimp only
    by_cases di : i = e
    · subst i
      rw [if_pos rfl,if_neg hib.symm]
      exact (no b hB hib.symm x hy hx).symm
    rw [if_neg di]
    by_cases db : b = e
    · subst b
      rw [if_pos rfl]
      exact no i hi di x hx hy
    rw [if_neg db]
    exact h.prop i hi b hB di db hib ⟨x,hx,hy⟩
  let G : Board := {
    V := V, C := Fin k, fv := inferInstance, fc := inferInstance, l := l, r := r, ne := ne
    ok := Legal j F e
    inv := fun ⟨_,h⟩ => h.inv
    gap := fun ⟨_,h⟩ x => by
      obtain ⟨a,_,ha⟩ := h.room hd x ∅ (by simp)
      exact ⟨a,ha⟩
    spare := fun ⟨_,h⟩ x hx a => by
      obtain ⟨b,hb,hx⟩ := h.room hd x {a} (by rw [if_pos ((mem x).mpr hx)]; simp)
      exact ⟨b,by simpa using hb,hx⟩
    sep := sep
    change := fun ⟨_,h⟩ => h.move }
  obtain ⟨f,hf⟩ := hc e he
  obtain ⟨m,hm⟩ := realize (show Proper j F e f from hf)
  obtain ⟨q,U,hR,el,cl,st⟩ := play G ⟨m,f,hm⟩
  obtain ⟨ψ,hψ⟩ := show Legal j F e q.f from q.good
  let L : Finset V := (show Set V from U).toFinset
  have lm (x : V) : x ∈ L ↔ x ∈ U := Set.mem_toFinset
  have cross (i : E) (hi : i ∈ F) (di : i ≠ e) (u : V) (hu : u ∈ L)
      (hui : u ∈ j i) (out : ∃ w, w ∉ L ∧ w ∈ j i) : q (ψ i) u ∉ U := by
    obtain ⟨w,hw,hwi⟩ := out
    have eq : Sym2.Mem.other hui = w :=
      Sym2.congr_right.mp ((Sym2.other_spec hui).trans
        ((Sym2.mem_and_mem_iff (show u ≠ w from fun h => hw (h ▸ hu))).mp ⟨hui,hwi⟩))
    rw [hψ.pair i hi di u hui,eq]
    exact mt (lm w).mpr hw
  refine ⟨L,ψ,hψ.prop,fun x hx => (lm x).mpr (hR ((mem x).mp hx)),?_,?_,?_⟩
  · intro u hu v hv huv a
    by_cases h : q a u = u
    · exact .inr ((hψ.occurs hl v a).mpr (fun e' =>
        huv (el ((lm _).mp hu) ((lm _).mp hv) h e')))
    exact .inl ((hψ.occurs hl u a).mpr h)
  · rintro i hi di ⟨u,hu,hui⟩ out v hv
    exact (hψ.occurs hl v (ψ i)).mpr (fun e' =>
      cross i hi di u hu hui out (cl ⟨v,(lm v).mp hv,e'⟩ ((lm u).mp hu)))
  · rintro i hi b hb di db hib ⟨u,hu,hui⟩ out ⟨v,hv,hvb⟩ out' eq
    have h' := cross b hb db v hv hvb out'
    rw [← eq] at h'
    have h : u = v := st ((lm _).mp hu) ((lm _).mp hv) (cross i hi di u hu hui out) h'
    exact hψ.prop i hi b hb di db hib ⟨v,h ▸ hui,hvb⟩ eq

end Incidence

end
end OMA.GS

-- Credit: @wispiANt (matching count, PR #50978)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/50978#proofs/opg-goldbergs-conjecture.R1.H2.lean (via LTS Wiki)
open Finset

-- Step opg-goldbergs-conjecture.R1.H2: the counting lemma of the Goldberg-Seymour reduction.
-- Step of the reduction in PR #50422 by wispiANt.
-- Method: direct counting proof, no certificate and no computation. A colour missing at an end
-- of the uncoloured edge shows |U| is odd; every colour class has at least (|U| - 1) / 2 edges
-- inside U; summing over the k colours and adding the uncoloured edge gives the bound.
-- Source: Chen, Jing, Zang, arXiv:1901.10316v2, Theorem 2.2, (iv) implies (i)
-- (Stiebitz, Scheide, Toft, Favrholdt, Graph Edge Coloring, Theorem 1.4).

namespace OMA.GoldbergH2

theorem card_ends {V : Type} [Fintype V] [DecidableEq V] (z : Sym2 V) (h : ¬ z.IsDiag) :
    (univ.filter fun v => v ∈ z).card = 2 := by
  revert h
  induction z using Sym2.ind
  rename_i p q
  intro h
  have hpq : p ≠ q := fun hpq => h (Sym2.mk_isDiag_iff.mpr hpq)
  have hs : (univ.filter fun v => v ∈ s(p, q)) = {p, q} := by
    ext v
    simp [Sym2.mem_iff]
  rw [hs]
  exact card_pair hpq

theorem closed_set_count :
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ k : ℕ,
    (∀ v : V, (univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
    ∀ (F : Finset E) (e : E), e ∈ F →
    ∀ (U : Finset V) (ψ : E → Fin k),
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ v, v ∈ ends a ∧ v ∈ ends b) → ψ a ≠ ψ b) →
      (∀ v ∈ ends e, v ∈ U) →
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ α : Fin k,
        (∃ a ∈ F, a ≠ e ∧ u ∈ ends a ∧ ψ a = α) ∨ (∃ a ∈ F, a ≠ e ∧ v ∈ ends a ∧ ψ a = α)) →
      (∀ a ∈ F, a ≠ e → (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        ∀ u ∈ U, ∃ b ∈ F, b ≠ e ∧ u ∈ ends b ∧ ψ b = ψ a) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a ≠ b →
        (∃ u ∈ U, u ∈ ends a) → (∃ w, w ∉ U ∧ w ∈ ends a) →
        (∃ u ∈ U, u ∈ ends b) → (∃ w, w ∉ U ∧ w ∈ ends b) → ψ a ≠ ψ b) →
      k * (U.card / 2) < (F.filter fun a => ∀ v : V, v ∈ ends a → v ∈ U).card := by
  intro V E _ _ _ ends hloop k hdeg F e he U ψ hprop heU helem hclosed hstrong
  classical
  obtain ⟨x, hx⟩ : ∃ x, x ∈ ends e := by
    have h2 := card_ends (ends e) (hloop e)
    obtain ⟨x, hx⟩ := card_pos.mp
      (by omega : 0 < (univ.filter fun v => v ∈ ends e).card)
    exact ⟨x, by simpa using hx⟩
  have hxU := heU x hx
  obtain ⟨α0, hα0⟩ : ∃ α0 : Fin k, ¬ ∃ a ∈ F, a ≠ e ∧ x ∈ ends a ∧ ψ a = α0 := by
    by_contra hcon
    push Not at hcon
    have hsub : (univ : Finset (Fin k)) ⊆
        (F.filter (fun a => a ≠ e ∧ x ∈ ends a)).image ψ := by
      intro α _
      obtain ⟨a, haF, hae, hxa, hψ⟩ := hcon α
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨haF, hae, hxa⟩, hψ⟩
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := F.filter (fun a => a ≠ e ∧ x ∈ ends a)) (f := ψ)
    have h3 : F.filter (fun a => a ≠ e ∧ x ∈ ends a) ⊆
        (univ.filter fun a => x ∈ ends a).erase e := by
      intro a ha
      simp only [mem_filter] at ha
      simp [ha.2.1, ha.2.2]
    have h4 := card_le_card h3
    have h5 := card_erase_of_mem (s := univ.filter fun a => x ∈ ends a) (a := e)
      (by simpa using hx)
    have h6 := hdeg x
    simp only [card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨I, hI⟩ : ∃ I : Fin k → Finset E, ∀ α a,
      a ∈ I α ↔ a ∈ F ∧ a ≠ e ∧ ψ a = α ∧ ∀ v, v ∈ ends a → v ∈ U :=
    ⟨fun α => F.filter (fun a => a ≠ e ∧ ψ a = α ∧ ∀ v, v ∈ ends a → v ∈ U),
      fun α a => by simp only [mem_filter]⟩
  have hCeq0 : ∀ α, ((I α).biUnion fun a => univ.filter fun v => v ∈ ends a).card
      = 2 * (I α).card := by
    intro α
    rw [card_biUnion]
    · rw [sum_congr rfl (fun a _ => card_ends (ends a) (hloop a)), sum_const,
        smul_eq_mul, mul_comm]
    · intro a ha b hb hab
      show Disjoint _ _
      rw [disjoint_left]
      intro v hva hvb
      simp only [mem_filter, mem_univ, true_and] at hva hvb
      have ha' := (hI α a).mp ha
      have hb' := (hI α b).mp hb
      exact hprop a ha'.1 b hb'.1 ha'.2.1 hb'.2.1 hab ⟨v, hva, hvb⟩
        (ha'.2.2.1.trans hb'.2.2.1.symm)
  obtain ⟨C, hCmem, hCeq⟩ : ∃ C : Fin k → Finset V,
      (∀ α v, v ∈ C α ↔ ∃ a ∈ I α, v ∈ ends a) ∧ ∀ α, (C α).card = 2 * (I α).card :=
    ⟨fun α => (I α).biUnion fun a => univ.filter fun v => v ∈ ends a,
      fun α v => by simp [mem_biUnion], hCeq0⟩
  have hlow : ∀ α, U.card ≤ 2 * (I α).card + 1 := by
    intro α
    rw [← hCeq α]
    by_cases hA : ∃ x' ∈ U, ¬ ∃ a ∈ F, a ≠ e ∧ x' ∈ ends a ∧ ψ a = α
    · obtain ⟨x', hx'U, hx'⟩ := hA
      have hsub : U ⊆ insert x' (C α) := by
        intro u hu
        by_cases hux : u = x'
        · simp [hux]
        · apply mem_insert_of_mem
          rcases helem u hu x' hx'U hux α with ⟨a, haF, hae, hua, hψ⟩ | h
          · refine (hCmem α u).mpr ⟨a, (hI α a).mpr ⟨haF, hae, hψ, ?_⟩, hua⟩
            intro v hv
            by_contra hvU
            obtain ⟨b, hbF, hbe, hxb, hψb⟩ :=
              hclosed a haF hae ⟨u, hu, hua⟩ ⟨v, hvU, hv⟩ x' hx'U
            exact hx' ⟨b, hbF, hbe, hxb, hψb.trans hψ⟩
          · exact absurd h hx'
      exact (card_le_card hsub).trans (card_insert_le _ _)
    · push Not at hA
      by_cases hB : U ⊆ C α
      · exact (card_le_card hB).trans (Nat.le_succ _)
      · rw [not_subset] at hB
        obtain ⟨u0, hu0U, hu0C⟩ := hB
        obtain ⟨b0, hb0F, hb0e, hu0b, hψb0⟩ := hA u0 hu0U
        have hnot : ∀ u ∈ U, u ∉ C α → ∀ a ∈ F, a ≠ e → u ∈ ends a → ψ a = α →
            ∃ w, w ∉ U ∧ w ∈ ends a := by
          intro u hu huC a haF hae hua hψ
          by_contra hcon
          refine huC ((hCmem α u).mpr ⟨a, (hI α a).mpr ⟨haF, hae, hψ, ?_⟩, hua⟩)
          intro v hv
          by_contra hvU
          exact hcon ⟨v, hvU, hv⟩
        obtain ⟨w0, hw0U, hw0b⟩ := hnot u0 hu0U hu0C b0 hb0F hb0e hu0b hψb0
        have hsub : U ⊆ C α ∪ ((univ.filter fun v => v ∈ ends b0).filter
            fun v => v ∈ U) := by
          intro u hu
          by_cases huC : u ∈ C α
          · exact mem_union_left _ huC
          · apply mem_union_right
            obtain ⟨a, haF, hae, hua, hψ⟩ := hA u hu
            have hab : a = b0 := by
              by_contra hab
              obtain ⟨w, hwU, hwa⟩ := hnot u hu huC a haF hae hua hψ
              exact hstrong a haF b0 hb0F hae hb0e hab ⟨u, hu, hua⟩ ⟨w, hwU, hwa⟩
                ⟨u0, hu0U, hu0b⟩ ⟨w0, hw0U, hw0b⟩ (hψ.trans hψb0.symm)
            subst hab
            simp [hua, hu]
        have hS : ((univ.filter fun v => v ∈ ends b0).filter
            fun v => v ∈ U).card ≤ 1 := by
          have h2 := card_ends (ends b0) (hloop b0)
          have := card_lt_card
            (filter_ssubset.mpr ⟨w0, by simpa using hw0b, hw0U⟩ :
              ((univ.filter fun v => v ∈ ends b0).filter fun v => v ∈ U) ⊂
                (univ.filter fun v => v ∈ ends b0))
          omega
        have h1 := card_le_card hsub
        have h2 := card_union_le (C α)
          ((univ.filter fun v => v ∈ ends b0).filter fun v => v ∈ U)
        omega
  have hup : 2 * (I α0).card + 1 ≤ U.card := by
    rw [← hCeq α0]
    have hsub : C α0 ⊆ U.erase x := by
      intro v hv
      obtain ⟨a, ha, hva⟩ := (hCmem α0 v).mp hv
      obtain ⟨haF, hae, hψ, hall⟩ := (hI α0 a).mp ha
      refine mem_erase.mpr ⟨?_, hall v hva⟩
      rintro rfl
      exact hα0 ⟨a, haF, hae, hva, hψ⟩
    have h1 := card_le_card hsub
    have h2 := card_erase_of_mem hxU
    have h3 := card_pos.mpr ⟨x, hxU⟩
    omega
  have heG : e ∈ F.filter (fun a => ∀ v : V, v ∈ ends a → v ∈ U) :=
    mem_filter.mpr ⟨he, heU⟩
  have hcardG := card_erase_of_mem heG
  have hfib := card_eq_sum_card_fiberwise (f := ψ)
    (s := (F.filter fun a => ∀ v : V, v ∈ ends a → v ∈ U).erase e) (t := univ)
    (by intro a _; exact mem_univ _)
  have hIeq : ∀ α, ((F.filter fun a => ∀ v : V, v ∈ ends a → v ∈ U).erase e).filter
      (fun a => ψ a = α) = I α := by
    intro α
    ext a
    rw [hI]
    simp only [mem_filter, mem_erase]
    tauto
  rw [sum_congr rfl (fun α _ => congrArg card (hIeq α))] at hfib
  have hsum : (univ : Finset (Fin k)).card • (U.card / 2) ≤ ∑ α, (I α).card :=
    card_nsmul_le_sum _ _ _ (fun α _ => by
      have := hlow α
      have := hlow α0
      omega)
  rw [smul_eq_mul, card_univ, Fintype.card_fin] at hsum
  have hpos := card_pos.mpr ⟨e, heG⟩
  omega

end OMA.GoldbergH2

namespace OMA.GoldbergOdd

-- Credit: @mattdax, shared local adaptation of Goldberg R1 and the two merged proofs above.
/-- An uncolourable graph with degree strictly below k at every vertex has
an overfull vertex set. The edge minimization preserves all endpoints. -/
theorem overfull_of_no_colouring {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) (k : ℕ) (hk : 0 < k)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k)
    (hno : ¬ ∃ c : E → Fin k, ∀ a b : E, a ≠ b →
      (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b) :
    ∃ U : Finset V, 2 ≤ U.card ∧ k * (U.card / 2) <
      (Finset.univ.filter fun a => ∀ v : V, v ∈ ends a → v ∈ U).card := by
  obtain ⟨F, e, he, hFn, hcrit⟩ := exists_critical ends k hk hno
  have critical_closed_set : CriticalExtension := OMA.GS.transfer OMA.GS.play
  obtain ⟨U, ψ, hψ, hU, hel, hcl, hst⟩ :=
    critical_closed_set V E ends hl k hdeg F e he hFn hcrit
  have hcount := OMA.GoldbergH2.closed_set_count V E ends hl k hdeg F e he U ψ hψ hU hel hcl hst
  refine ⟨U, two_le_card (ends e) (hl e) U hU, lt_of_lt_of_le hcount ?_⟩
  exact Finset.card_le_card
    (Finset.filter_subset_filter (fun a => ∀ v : V, v ∈ ends a → v ∈ U) (Finset.subset_univ F))

end OMA.GoldbergOdd

namespace OMA.SeymourOddCut

open scoped Sym2

-- Credit: @lzvxck, Seymour R1 (PR #9951)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/opg-seymours-r-graph-conjecture.R1.lean#L11-L45 (via LTS Wiki)
private theorem count_ends {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (z : Sym2 V)
    (hz : ¬ z.IsDiag) :
    (S.filter (fun v => v ∈ z)).card =
      2 * (if ∀ v : V, v ∈ z → v ∈ S then 1 else 0) +
      (if (∃ v : V, v ∈ z ∧ v ∈ S) ∧ ∃ v : V, v ∈ z ∧ v ∉ S then 1 else 0) := by
  induction z using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa using hz
    have h1 : (∀ v : V, v ∈ s(a, b) → v ∈ S) ↔ (a ∈ S ∧ b ∈ S) := by simp [Sym2.mem_iff]
    have h2 : ((∃ v : V, v ∈ s(a, b) ∧ v ∈ S) ∧ ∃ v : V, v ∈ s(a, b) ∧ v ∉ S) ↔
        ((a ∈ S ∨ b ∈ S) ∧ (a ∉ S ∨ b ∉ S)) := by simp [Sym2.mem_iff]
    simp only [h1, h2]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · have : S.filter (fun v => v ∈ s(a, b)) = {a, b} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl) <;> simp_all
      rw [this, Finset.card_pair hab]; simp [ha, hb]
    · have : S.filter (fun v => v ∈ s(a, b)) = {a} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩ <;> simp_all
        · rintro rfl; simp_all
      rw [this]; simp [ha, hb]
    · have : S.filter (fun v => v ∈ s(a, b)) = {b} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩ <;> simp_all
        · rintro rfl; simp_all
      rw [this]; simp [ha, hb]
    · have : S.filter (fun v => v ∈ s(a, b)) = ∅ := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl | rfl⟩ <;> simp_all
      rw [this]; simp [ha, hb]

-- Credit: @lzvxck, Seymour R1 (PR #9951)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/opg-seymours-r-graph-conjecture.R1.lean#L47-L56 (via LTS Wiki)
private theorem double_count {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (S : Finset V) :
    ∑ v ∈ S, (Finset.univ.filter fun e => v ∈ ends e).card =
      2 * (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card +
      (Finset.univ.filter fun e =>
          (∃ v : V, v ∈ ends e ∧ v ∈ S) ∧ ∃ v : V, v ∈ ends e ∧ v ∉ S).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.card_filter, count_ends S (ends e) (hloop e)]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag)
    (r : ℕ) (hreg : ∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card = r)

include hl hreg

/-- Summing degrees counts each internal edge twice and each cut edge once. -/
theorem regular_cut_count (S : Finset V) :
    r * S.card =
      2 * (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card +
      (Finset.univ.filter fun e =>
        (∃ v : V, v ∈ ends e ∧ v ∈ S) ∧ ∃ v : V, v ∈ ends e ∧ v ∉ S).card := by
  simpa only [hreg, Finset.sum_const, smul_eq_mul, Nat.mul_comm S.card r]
    using double_count ends hl S

variable (hodd : ∀ X : Finset V, Odd X.card →
      r ≤ (Finset.univ.filter fun e =>
        (∃ v : V, v ∈ ends e ∧ v ∈ X) ∧ ∃ v : V, v ∈ ends e ∧ v ∉ X).card)
include hodd

-- Credit: @lzvxck, parity argument of of_H1_H2. See also @samuelkahessay, PR #176848.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/opg-seymours-r-graph-conjecture.R1.lean#L81-L107 (via LTS Wiki)
/-- The sharp density estimate has coefficient r before allowing an extra colour.
It holds for every vertex set, including the empty set. -/
theorem regular_density (S : Finset V) :
    (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card ≤ r * (S.card / 2) := by
  have hdc := regular_cut_count ends hl r hreg S
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' S.card
  · rw [hm] at hdc ⊢
    rw [show 2 * m / 2 = m by omega]
    nlinarith
  · have hcut := hodd S ⟨m, hm⟩
    rw [hm] at hdc ⊢
    rw [show (2 * m + 1) / 2 = m by omega]
    nlinarith

/-- The density argument works for every r and uses no bipartition. -/
theorem colour_regular :
    ∃ c : E → Fin (r + 1), ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f := by
  by_contra hno
  obtain ⟨S, _, hmore⟩ :=
    OMA.GoldbergOdd.overfull_of_no_colouring ends hl (r + 1) (Nat.succ_pos r)
      (fun v => by rw [hreg v]) hno
  exact (not_lt_of_ge ((regular_density ends hl r hreg hodd S).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ r)))) hmore

end OMA.SeymourOddCut

theorem OMA.solution : OMA.R_opg_seymours_r_graph_conjecture_R3.H2 := by
  intro V E _ _ _ ends hl _ r _ hreg hodd
  exact OMA.SeymourOddCut.colour_regular ends hl r hreg hodd
