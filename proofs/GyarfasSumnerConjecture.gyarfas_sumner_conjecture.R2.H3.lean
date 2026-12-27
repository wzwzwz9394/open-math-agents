import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R2
/-! Step H3 of the Gyárfás–Sumner conjecture: the vertex step.
Adapted from the complete Lean 4 proof in https://github.com/RaphaelSteiner21/gyarfas-sumner
commit 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104, path GSProof/ (root GSProof/Result.lean).
Authors, as that repository's formalization.yaml names them: Jedrzej Hodor, Freddie Illingworth, Piotr Micek,
Raphael Steiner. The proof and its ideas are theirs.
Licence: Apache License 2.0, http://www.apache.org/licenses/LICENSE-2.0
Main theorems used here, all in the source's namespace GS: vertexZero, Layer.claim7, Layer.fromClaim7, Layer.vertexStep and lemma6.
Changes from the source: ported from Lean 4.36.0 to Lean 4.33.1 and its Mathlib (four renamed library lemmas, a few
proof lines, one local name), the order of two hypotheses changed in
the statement of leastStep, module headers and comments removed, the modules joined into this one file, and only
the declarations that this step needs kept. The mathematics is unchanged. -/
section
namespace GS
open SimpleGraph
theorem clique_iff {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.cliqueNum ≤ k ↔ G.CliqueFree (k+1) := by
  constructor
  · intro h s hs
    have hle := IsClique.card_le_cliqueNum (tc := hs.isClique)
    rw [hs.card_eq] at hle
    exact Nat.not_succ_le_self k (hle.trans h)
  · intro h
    by_contra! hlt
    obtain ⟨s,hs⟩ := G.exists_isNClique_cliqueNum
    exact h.mono hlt s hs
abbrev Addr (d h : ℕ) := {l : List (Fin d) // l.length ≤ h}
def Full (d h : ℕ) : SimpleGraph (Addr d h) where
  Adj x y := (∃ a, x.val = a :: y.val) ∨ (∃ a, y.val = a :: x.val)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    intro x hx
    rcases hx with ⟨a,e⟩ | ⟨a,e⟩ <;>
      have h := congrArg List.length e <;> simp at h
theorem eraseCommon {I : Type*} {X A : I → Type}
    (L : ∀ i, X i → Finset (A i)) (μ : ∀ i, Set (X i) → ℕ)
    (zero : ∀ i, μ i ∅ = 0) (r : ℕ) (width : ∀ i x, (L i x).card ≤ r)
    (large : ∀ n, ∃ i, n < μ i Set.univ) :
    ∃ b : ℕ, ∀ n : ℕ, ∃ (i : I) (U : Set (X i)) (D : Finset (A i)),
      n < μ i U ∧ (∀ x ∈ U, D ⊆ L i x) ∧
      ∀ a ∉ D, μ i {x | x ∈ U ∧ a ∈ L i x} ≤ b := by
  classical
  let P := fun j : ℕ => ∀ n : ℕ, ∃ (i : I) (U : Set (X i)) (D : Finset (A i)),
    n < μ i U ∧ (∀ x ∈ U, D ⊆ L i x) ∧ D.card = j
  have p0 : P 0 := by
    intro n
    obtain ⟨i,hi⟩ := large n
    exact ⟨i,Set.univ,∅,hi,fun _ _ => Finset.empty_subset _,rfl⟩
  have bounded : ∀ j, P j → j ≤ r := by
    intro j hj
    obtain ⟨i,U,D,hu,hd,rfl⟩ := hj 0
    have hu' : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e; rw [e,zero] at hu; exact Nat.lt_irrefl _ hu)
    obtain ⟨x,hx⟩ := hu'
    exact (Finset.card_le_card (hd x hx)).trans (width i x)
  obtain ⟨j,pj,pnext⟩ : ∃ j, P j ∧ ¬ P (j+1) := by
    by_contra! h
    have all : ∀ j, P j := fun j => Nat.rec p0 h j
    exact Nat.not_succ_le_self r (bounded _ (all (r+1)))
  by_contra! bad
  apply pnext
  intro b
  obtain ⟨n,hn⟩ := bad b
  obtain ⟨i,U,D,hu,hd,hj⟩ := pj n
  obtain ⟨a,ha,hm⟩ := hn i U D hu hd
  refine ⟨i,{x | x ∈ U ∧ a ∈ L i x},insert a D,hm,?_,by rw [Finset.card_insert_of_notMem ha,hj]⟩
  exact fun x hx => Finset.insert_subset hx.2 (hd x hx.1)
section Selection
variable {I : Type} [Preorder I]
def LargeClosed (size : I → ℕ) (S : Set I) : Prop :=
  (∀ n, ∃ x ∈ S, n < size x) ∧ ∀ ⦃x y⦄, x ∈ S → y ≤ x → y ∈ S
def Unavoidable (size : I → ℕ) (S : Set I) (out : I → ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ m, ∃ n, ∀ x ∈ S, n < size x → m < out x b
theorem selection (size : I → ℕ) (out : I → ℕ → ℕ)
    (restrict : ∀ {x y}, x ≤ y → ∀ b, out x b ≤ out y b)
    (large : ∀ n, ∃ x, n < size x)
    (supply : ∀ S, LargeClosed size S → ∃ b, ∀ m, ∃ x ∈ S, m < out x b) :
    ∃ S, LargeClosed size S ∧ ∃ b, Unavoidable size S out b := by
  classical
  by_contra! bad
  let Family := {S : Set I // LargeClosed size S}
  have step (b : ℕ) (S : Family) :
      ∃ R : Family, R.val ⊆ S.val ∧ ∃ m, ∀ x ∈ R.val, out x b ≤ m := by
    have h := bad S.val S.property b
    unfold Unavoidable at h
    push Not at h
    obtain ⟨m,hm⟩ := h
    let R := {x | x ∈ S.val ∧ out x b ≤ m}
    have hr : LargeClosed size R := by
      constructor
      · intro n
        obtain ⟨x,hx,hn,ho⟩ := hm n
        exact ⟨x,⟨hx,ho⟩,hn⟩
      · intro x y hx hy
        exact ⟨S.property.2 hx.1 hy, (restrict hy b).trans hx.2⟩
    exact ⟨⟨R,hr⟩, fun _ hx => hx.1,m,fun _ hx => hx.2⟩
  let first : Family := ⟨Set.univ,fun n => by
    obtain ⟨x,hx⟩ := large n
    exact ⟨x,Set.mem_univ _,hx⟩,fun _ _ _ _ => Set.mem_univ _⟩
  let S : ℕ → Family := Nat.rec first (fun b s => (step b s).choose)
  have down (n : ℕ) : (S (n+1)).val ⊆ (S n).val := (step n (S n)).choose_spec.1
  have nested : Antitone (fun n => (S n).val) := antitone_nat_of_succ_le down
  choose x hx hsize using fun n => (S n).property.1 n
  let D := {y | ∃ n, y ≤ x n}
  have hd : LargeClosed size D := by
    refine ⟨fun n => ⟨x n,⟨n,le_rfl⟩,hsize n⟩,?_⟩
    rintro y z ⟨n,hn⟩ hzy
    exact ⟨n,hzy.trans hn⟩
  obtain ⟨b,hb⟩ := supply D hd
  obtain ⟨m,hm⟩ : ∃ m, ∀ y ∈ (S (b+1)).val, out y b ≤ m := (step b (S b)).choose_spec.2
  let M := (Finset.range (b+1)).sup (fun n => out (x n) b)
  obtain ⟨y,⟨n,hn⟩,hy⟩ := hb (max m M)
  apply hy.not_ge
  apply (restrict hn b).trans
  by_cases he : n < b+1
  · exact le_max_of_le_right (Finset.le_sup (f := fun j => out (x j) b)
      (Finset.mem_range.mpr he))
  · exact le_max_of_le_left (hm _ (nested (le_of_not_gt he) (hx n)))
end Selection
section Size
variable {V : Type} (G : SimpleGraph V)
def Paint (S : Set V) (n : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ S, f x < n) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y
theorem paint_iff (S : Set V) (n : ℕ) :
    Paint G S n ↔ (G.induce S).Colorable n := by
  classical
  constructor
  · rintro ⟨f,h,p⟩
    exact ⟨Coloring.mk (fun x => ⟨f x, h x x.property⟩) fun {x y} e eq =>
      p x x.property y y.property e (congrArg Fin.val eq)⟩
  · rintro ⟨c⟩
    refine ⟨fun x => if h : x ∈ S then (c ⟨x,h⟩).val else 0,?_,?_⟩
    · intro x hx; simp [hx]
    · intro x hx y hy e
      simp only [dif_pos hx,dif_pos hy]
      exact fun eq => c.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e) (Fin.ext eq)
theorem paintUnion {S U : Set V} {n m : ℕ} (p : Paint G S n) (q : Paint G U m) :
    Paint G (S ∪ U) (n+m) := by
  classical
  obtain ⟨f,hf,pf⟩ := p
  obtain ⟨g,hg,pg⟩ := q
  refine ⟨fun x => if x ∈ S then f x else n + g x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · exact lt_of_lt_of_le (hf _ ‹_›) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (hg x (hx.resolve_left ‹_›)) n
  · intro x hx y hy e
    dsimp only
    split <;> split
    · exact pf x ‹_› y ‹_› e
    · exact ne_of_lt (lt_of_lt_of_le (hf x ‹_›) (Nat.le_add_right _ _))
    · exact ne_of_gt (lt_of_lt_of_le (hf y ‹_›) (Nat.le_add_right _ _))
    · exact fun he => pg x (hx.resolve_left ‹_›) y (hy.resolve_left ‹_›) e (Nat.add_left_cancel he)
variable [Finite V]
theorem paintExists (S : Set V) : ∃ n, Paint G S n := by
  classical
  let := Fintype.ofFinite S
  exact ⟨_, (paint_iff G S _).mpr (colorable_of_fintype _)⟩
noncomputable def χ (S : Set V) : ℕ := by
  classical
  exact Nat.find (paintExists G S)
theorem chi_le (S : Set V) (n : ℕ) : χ G S ≤ n ↔ Paint G S n := by
  classical
  constructor
  · intro h
    obtain ⟨f,hf,pf⟩ := Nat.find_spec (paintExists G S)
    exact ⟨f,fun x hx => lt_of_lt_of_le (hf x hx) h,pf⟩
  · exact Nat.find_min' (paintExists G S)
theorem chi_zero : χ G ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((chi_le G _ _).mpr ⟨fun _ => 0,by simp,by simp⟩)
theorem chi_mono {S U : Set V} (h : S ⊆ U) : χ G S ≤ χ G U := by
  obtain ⟨f,hf,pf⟩ := (chi_le G U _).mp le_rfl
  exact (chi_le G _ _).mpr ⟨f,fun x hx => hf x (h hx),fun x hx y hy => pf x (h hx) y (h hy)⟩
theorem chi_union (S U : Set V) : χ G (S ∪ U) ≤ χ G S + χ G U :=
  (chi_le G _ _).mpr (paintUnion G ((chi_le G S _).mp le_rfl) ((chi_le G U _).mp le_rfl))
theorem chi_cover {A : Type} (D : Finset A) (S : A → Set V) (b : ℕ)
    (h : ∀ a ∈ D, χ G (S a) ≤ b) :
    χ G {x | ∃ a ∈ D, x ∈ S a} ≤ D.card * b := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [chi_zero]
  | @insert a D ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
    refine le_trans (chi_mono G (U := {x | ∃ i ∈ D, x ∈ S i} ∪ S a) ?_)
      ((chi_union G _ _).trans (Nat.add_le_add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
        (h a (Finset.mem_insert_self _ _))))
    rintro x ⟨i,hi,hx⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inr hx
    · exact Or.inl ⟨i,hi,hx⟩
end Size
section Star
variable {V A : Type} (G : SimpleGraph V) (L : V → Finset A)
def Star (x : V) (d : ℕ) : Prop :=
  ∃ y : Fin d → V, Function.Injective y ∧
    (∀ i, G.Adj x (y i) ∧ Disjoint (L x) (L (y i))) ∧
    ∀ i j, i ≠ j → ¬ G.Adj (y i) (y j) ∧ Disjoint (L (y i)) (L (y j))
theorem greedy (x : V) (U : Set V) (adj : ∀ y ∈ U, G.Adj x y)
    (indep : ∀ y ∈ U, ∀ z ∈ U, ¬ G.Adj y z)
    (r : ℕ) (width : ∀ y, (L y).card ≤ r) (ne : ∀ y, (L y).Nonempty)
    (d : ℕ) (no : ¬ Star G L x d) :
    ∃ H : Finset A, H.card ≤ (d+1)*r ∧ ∀ y ∈ U, ¬ Disjoint H (L y) := by
  classical
  have aux (n : ℕ) (D : Finset A) :
      (∃ H : Finset A, H.card ≤ D.card + n*r ∧ ∀ y ∈ U, ¬ Disjoint H (L y)) ∨
      (∃ f : Fin n → V, (∀ i, f i ∈ U ∧ Disjoint D (L (f i))) ∧
        ∀ i j, i ≠ j → Disjoint (L (f i)) (L (f j))) := by
    induction n generalizing D with
    | zero => exact Or.inr ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n ih =>
      by_cases hit : ∀ y ∈ U, ¬ Disjoint D (L y)
      · exact Or.inl ⟨D,Nat.le_add_right _ _,hit⟩
      push Not at hit
      obtain ⟨y,hy,dy⟩ := hit
      rcases ih (D ∪ L y) with ⟨H,hH,hh⟩ | ⟨f,hf,pf⟩
      · left
        refine ⟨H,?_,hh⟩
        rw [Nat.succ_mul]
        have := Finset.card_union_le D (L y)
        have := width y
        omega
      · right
        simp only [Finset.disjoint_union_left] at hf
        refine ⟨Fin.cons y f,?_,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => exact ⟨hy,dy⟩
          | succ i => exact ⟨(hf i).1,(hf i).2.1⟩
        · intro i j hij
          cases i using Fin.cases <;> cases j using Fin.cases
          · exact (hij rfl).elim
          · exact (hf _).2.2
          · exact (hf _).2.2.symm
          · exact pf _ _ fun e => hij (congrArg Fin.succ e)
  rcases aux d (L x) with ⟨H,hH,hh⟩ | ⟨f,hf,pf⟩
  · exact ⟨H,by rw [Nat.succ_mul]; have := width x; omega,hh⟩
  · exfalso
    refine no ⟨f,?_,fun i => ⟨adj _ (hf i).1,(hf i).2⟩,
      fun i j ij => ⟨indep _ (hf i).1 _ (hf j).1,pf i j ij⟩⟩
    intro i j e
    by_contra h
    obtain ⟨a,ha⟩ := ne (f i)
    exact Finset.disjoint_left.mp (pf i j h) ha (e ▸ ha)
theorem hitting (r b d : ℕ) (width : ∀ y, (L y).card ≤ r)
    (ne : ∀ y, (L y).Nonempty) (localBound : ∀ x, Paint G {y | G.Adj x y} b)
    (no : ∀ x, ¬ Star G L x d) :
    ∃ H : V → Finset A, (∀ x, (H x).card ≤ b*((d+1)*r)) ∧
      ∀ x y, G.Adj x y → ¬ Disjoint (H x) (L y) := by
  classical
  suffices ∀ x, ∃ H : Finset A, H.card ≤ b*((d+1)*r) ∧
      ∀ y, G.Adj x y → ¬ Disjoint H (L y) by
    choose H hs hh using this
    exact ⟨H,hs,hh⟩
  intro x
  obtain ⟨c,hc,pc⟩ := localBound x
  let U := fun i : ℕ => {y | G.Adj x y ∧ c y = i}
  have h (i : ℕ) := greedy G L x (U i) (fun _ hy => hy.1)
    (fun y hy z hz e => pc y hy.1 z hz.1 e (hy.2.trans hz.2.symm)) r width ne d (no x)
  choose B hb hit using h
  refine ⟨(Finset.range b).biUnion B, ?_, ?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hb i)).trans
      (by simp))
  · intro y hy e
    exact hit (c y) y ⟨hy,rfl⟩ (Disjoint.mono_left
      (Finset.subset_biUnion_of_mem B (Finset.mem_range.mpr (hc y hy))) e)
end Star
def ListBound {W : Type} (T : SimpleGraph W) : Prop :=
  ∀ r b : ℕ, ∃ c : ℕ, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),
    ¬ T ⊴ G → (∀ x, (L x).card ≤ r) →
    (∀ a, χ G {x | a ∈ L x} ≤ b) →
    (∀ x y, G.Adj x y → ¬ Disjoint (L x) (L y)) → G.Colorable c
theorem restrictLists {W V A : Type} [Finite V] {T : SimpleGraph W}
    (lb : ListBound T) (G : SimpleGraph V) (free : ¬ T ⊴ G)
    (r b : ℕ) (U : Set V) (L : V → Finset A)
    (width : ∀ x, (L x).card ≤ r)
    (traces : ∀ a, χ G {x | x ∈ U ∧ a ∈ L x} ≤ b)
    (hit : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ¬ Disjoint (L x) (L y)) :
    χ G U ≤ (lb r b).choose := by
  classical
  rw [chi_le, paint_iff]
  apply (lb r b).choose_spec (G.induce U) (fun x => L x.val)
  · intro he
    exact free (he.trans ⟨⟨Function.Embedding.subtype _,Iff.rfl⟩⟩)
  · exact fun x => width x
  · intro a
    obtain ⟨f,hf,pf⟩ := (chi_le G _ _).mp (traces a)
    exact (chi_le _ _ _).mpr ⟨fun x => f x,fun x hx => hf x ⟨x.property,hx⟩,
      fun x hx y hy => pf x ⟨x.property,hx⟩ y ⟨y.property,hy⟩⟩
  · exact fun x y => hit x x.property y y.property
theorem afterErasure {W V A : Type} [Finite V] {T : SimpleGraph W}
    (lb : ListBound T) (G : SimpleGraph V) (free : ¬ T ⊴ G)
    (r b s t : ℕ) (L H : V → Finset A)
    (width : ∀ x, (L x).card ≤ r) (short : ∀ x, (H x).card ≤ s)
    (traces : ∀ a, χ G {x | a ∈ L x} ≤ b)
    (hits : ∀ x y, G.Adj x y → ¬ Disjoint (H x) (L y))
    (U : Set V) (D : Finset A) (common : ∀ x ∈ U, D ⊆ H x)
    (remTraces : ∀ a ∉ D, χ G {x | x ∈ U ∧ a ∈ H x} ≤ t) :
    χ G U ≤ (lb (s+r) (t+b)).choose + s*b := by
  classical
  by_cases empty : U = ∅
  · simp [empty,chi_zero]
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
  let B := {y | ∃ a ∈ D, a ∈ L y}
  have small : χ G B ≤ s*b := (chi_cover G D (fun a => {y | a ∈ L y}) b
    (fun a _ => traces a)).trans (Nat.mul_le_mul_right _ ((Finset.card_le_card
      (common x hx)).trans (short x)))
  refine (chi_mono G (show U ⊆ (U \ B) ∪ B from fun y hy =>
    or_iff_not_imp_right.mpr fun h => ⟨hy,h⟩)).trans ((chi_union G _ _).trans
      (Nat.add_le_add ?_ small))
  apply restrictLists lb G free (s+r) (t+b) (U \ B) (fun y => (H y \ D) ∪ L y)
  · intro y
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_le_card Finset.sdiff_subset).trans (short y)) (width y))
  · intro a
    let P := {y | y ∈ U ∧ a ∈ H y \ D}
    have hp : χ G P ≤ t := by
      by_cases ha : a ∈ D
      · have ep : P = ∅ := by ext; simp [P,ha]
        simp [ep,chi_zero]
      · exact (chi_mono G (S := P) (U := {y | y ∈ U ∧ a ∈ H y}) fun y hy => ⟨hy.1,(Finset.mem_sdiff.mp hy.2).1⟩).trans (remTraces a ha)
    refine (chi_mono G (U := P ∪ {y | a ∈ L y}) ?_).trans
      ((chi_union G _ _).trans (Nat.add_le_add hp (traces a)))
    rintro y ⟨hy,he⟩
    exact (Finset.mem_union.mp he).imp_left fun hm => ⟨hy.1,hm⟩
  · intro y _ z hz e
    obtain ⟨a,ha,hz'⟩ := Finset.not_disjoint_iff.mp (hits y z e)
    exact Finset.not_disjoint_iff.mpr ⟨a,Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨ha,fun h => hz.2 ⟨a,h,hz'⟩⟩),Finset.mem_union_right _ hz'⟩
theorem starFromLists {W : Type} {I : Type*} {T : SimpleGraph W} (lb : ListBound T)
    {V A : I → Type} [∀ i, Finite (V i)] (G : ∀ i, SimpleGraph (V i))
    (L : ∀ i, V i → Finset (A i)) (r b q d : ℕ)
    (free : ∀ i, ¬ T ⊴ G i)
    (width : ∀ i x, (L i x).card ≤ r) (ne : ∀ i x, (L i x).Nonempty)
    (traces : ∀ i a, χ (G i) {x | a ∈ L i x} ≤ b)
    (localBound : ∀ i x, Paint (G i) {y | (G i).Adj x y} q)
    (large : ∀ n, ∃ i, n < χ (G i) Set.univ) :
    ∃ i x, Star (G i) (L i) x d := by
  classical
  by_contra! no
  choose H short hits using fun i =>
    hitting (G i) (L i) r q d (width i) (ne i) (localBound i) (no i)
  let s := q*((d+1)*r)
  obtain ⟨t,ht⟩ := eraseCommon H (fun i => χ (G i)) (fun i => chi_zero _) s short large
  obtain ⟨i,U,D,hu,hd,hr⟩ := ht ((lb (s+r) (t+b)).choose + s*b)
  exact hu.not_ge (afterErasure lb (G i) (free i) r b s t (L i) (H i)
    (width i) (short i) (traces i) (hits i) U D hd hr)
structure Graph where
  V : Type
  fin : Finite V
  G : SimpleGraph V
instance graphFin (g : Graph) : Finite g.V := g.fin
def Graph.sub (g : Graph) (S : Set g.V) : Graph := ⟨S,inferInstance,g.G.induce S⟩
def Many (F : Graph → Prop) := ∀ n, ∃ g, F g ∧ n < χ g.G Set.univ
structure Normal {W : Type} (T : SimpleGraph W) (k : ℕ) (F : Graph → Prop)
    (β : ℕ → ℕ) : Prop where
  many : Many F
  hereditary : ∀ g, F g → ∀ S, F (g.sub S)
  free : ∀ g, F g → ¬ T ⊴ g.G
  clique : ∀ g, F g → g.G.cliqueNum ≤ k
  sparse : ∀ g, F g → ∀ (S : Set g.V) (t : ℕ),
    χ g.G {x | x ∉ S ∧ 1 ≤ (S ∩ g.G.neighborSet x).ncard ∧
      (S ∩ g.G.neighborSet x).ncard ≤ t} ≤ β t
theorem localFromM {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β)
    (g : Graph) (hg : F g) (x : g.V) : Paint g.G {y | g.G.Adj x y} (β 1) := by
  apply (chi_le _ _ _).mp
  refine le_trans (chi_mono _ ?_) (a.sparse g hg {x} 1)
  intro y hy
  have h : g.G.Adj x y := hy
  have e : ({x} : Set g.V) ∩ g.G.neighborSet y = {x} :=
    Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr h.symm)
  exact ⟨h.ne.symm,by simp [e],by simp [e]⟩
def Private {V A : Type} (G : SimpleGraph V) (L : V → Finset A) (d h : ℕ) : Prop :=
  ∃ f : Full d h ↪g G, ∀ x : Addr d h, x.val.length = h →
    ∀ y, x ≠ y → Disjoint (L (f x)) (L (f y))
def Vertex (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r b : ℕ, ∃ n : ℕ, ∀ g, F g → n < χ g.G Set.univ →
    ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ r) →
      (∀ a, χ g.G {x | a ∈ L x} ≤ b) → Private g.G L d h
theorem addressZero {d : ℕ} (x : Addr d 0) : x.val = [] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero x.property)
theorem point {V : Type} (G : SimpleGraph V) (v : V) (d : ℕ) :
    ∃ f : Full d 0 ↪g G, ∀ x, f x = v := by
  have all (x y : Addr d 0) : x = y :=
    Subtype.ext ((addressZero x).trans (addressZero y).symm)
  refine ⟨⟨⟨fun _ => v, fun {x y} _ => all x y⟩,?_⟩,fun _ => rfl⟩
  intro x y
  rw [all x y]
  exact iff_of_false (G.loopless.irrefl _) ((Full d 0).loopless.irrefl _)
theorem vertexZero (F : Graph → Prop) : Vertex F 0 := by
  intro d _ r b
  refine ⟨0,?_⟩
  intro g _ h A L _ _
  have hv : Nonempty g.V := by
    by_contra! he
    have e : (Set.univ : Set g.V) = ∅ := Set.eq_empty_of_forall_notMem (fun x => isEmptyElim x)
    simp [e,chi_zero] at h
  obtain ⟨v⟩ := hv
  obtain ⟨f,_⟩ := point g.G v d
  exact ⟨f,fun x _ y he => (he (Subtype.ext ((addressZero x).trans (addressZero y).symm))).elim⟩
def root (d : ℕ) : Addr d 1 := ⟨[],by simp⟩
def tip {d : ℕ} (i : Fin d) : Addr d 1 := ⟨[i],by simp⟩
theorem heightOneCases {d : ℕ} (x : Addr d 1) : x = root d ∨ ∃ i, x = tip i := by
  rcases x with ⟨_ | ⟨i,_ | ⟨j,l⟩⟩,h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
  · simp at h
theorem starPrivate {V A : Type} {G : SimpleGraph V} {L : V → Finset A}
    {d : ℕ} {x : V} (h : Star G L x d) : Private G L d 1 := by
  obtain ⟨y,inj,cen,pair⟩ := h
  let f : Addr d 1 → V := fun a => a.val.head?.elim x y
  have yn (i j : Fin d) : ¬ G.Adj (y i) (y j) := by
    by_cases e : i = j
    · subst j; simp
    · exact (pair i j e).1
  have fi : Function.Injective f := by
    intro a b e
    rcases heightOneCases a with rfl | ⟨i,rfl⟩ <;> rcases heightOneCases b with rfl | ⟨j,rfl⟩
    · rfl
    · exact ((cen j).1.ne e).elim
    · exact ((cen i).1.ne e.symm).elim
    · exact congrArg tip (inj e)
  have fa : ∀ {a b}, G.Adj (f a) (f b) ↔ (Full d 1).Adj a b := by
    intro a b
    rcases heightOneCases a with rfl | ⟨i,rfl⟩ <;> rcases heightOneCases b with rfl | ⟨j,rfl⟩
    · simp
    · exact iff_of_true (cen j).1 (Or.inr ⟨j,rfl⟩)
    · exact iff_of_true (cen i).1.symm (Or.inl ⟨i,rfl⟩)
    · exact iff_of_false (yn i j) (by simp [Full,tip])
  refine ⟨⟨⟨f,fi⟩,fa⟩,?_⟩
  intro a ha b ne
  change Disjoint (L (f a)) (L (f b))
  rcases heightOneCases a with rfl | ⟨i,rfl⟩
  · simp [root] at ha
  rcases heightOneCases b with rfl | ⟨j,rfl⟩
  · exact (cen i).2.symm
  · exact (pair i j (fun e => ne (congrArg tip e))).2
section Names
variable {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A)
noncomputable def named (x : V) : Finset (A ⊕ V) := by
  classical
  exact insert (.inr x) ((L x).map (Function.Embedding.inl))
omit [Finite V] in
theorem namedWidth {r : ℕ} (w : ∀ x, (L x).card ≤ r) (x : V) :
    (named L x).card ≤ r+1 := by
  classical
  unfold named
  exact (Finset.card_insert_le _ _).trans (by simpa using w x)
theorem nameTrace (x : V) : χ G {y | y = x} ≤ 1 := by
  refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
  intro y hy z hz e
  exact (e.ne ((show y = x from hy).trans (show z = x from hz).symm)).elim
omit [Finite V] in
theorem inlValue (a : A) : (Function.Embedding.inl : A ↪ A ⊕ V) a = Sum.inl a := rfl
theorem namedTrace {b : ℕ} (h : ∀ a, χ G {x | a ∈ L x} ≤ b) (a : A ⊕ V) :
    χ G {x | a ∈ named L x} ≤ b+1 := by
  classical
  cases a with
  | inl a =>
    simpa [named, inlValue] using (h a).trans (Nat.le_succ b)
  | inr v =>
    simpa [named, inlValue,eq_comm] using
      (nameTrace G v).trans (Nat.le_add_left 1 b)
omit [Finite V] in
theorem forgetNames {d h : ℕ} (p : Private G (named L) d h) : Private G L d h := by
  classical
  obtain ⟨f,hf⟩ := p
  refine ⟨f,fun x hx y ne => Finset.disjoint_left.mpr ?_⟩
  intro a ha hb
  have hm : Sum.inl a ∈ named L (f x) := by simp [named,ha]
  exact Finset.disjoint_left.mp (hf x hx y ne) hm (by simp [named,hb])
end Names
theorem vertexOne {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β)
    (lb : ListBound T) : Vertex F 1 := by
  classical
  intro d _ r b
  by_contra! h
  choose g hg hn A L hw ht hp using h
  obtain ⟨i,x,p⟩ := starFromLists lb (fun i => (g i).G) (fun i => named (L i))
    (r+1) (b+1) (β 1) d (fun i => a.free _ (hg i)) (fun i => namedWidth _ (hw i))
    (fun i x => ⟨Sum.inr x,by simp [named]⟩)
    (fun i => namedTrace _ _ (ht i)) (fun i => localFromM a _ (hg i))
    (fun n => ⟨n,hn n⟩)
  exact hp i (forgetNames _ _ (starPrivate p))
structure Blocks (g : Graph) (r : ℕ) where
  X : Set g.V
  B : Type
  fin : Finite B
  pos : B × Fin r ↪ g.V
  outside : ∀ p, pos p ∉ X
  independent : ∀ i a b, ¬ g.G.Adj (pos (a,i)) (pos (b,i))
  ρ : Set B → ℕ
  mono : Monotone ρ
  subadd : ∀ U W, ρ (U ∪ W) ≤ ρ U + ρ W
  card : ∀ U, ρ U ≤ U.ncard
namespace Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)
def support (x : g.V) : Set p.B := {b | ∃ i, g.G.Adj x (p.pos (b,i))}
def rows (U : Set p.B) : Set g.V := {x | x ∈ p.X ∧ ∃ b ∈ U, b ∈ p.support x}
def rowsAt (U : Set p.B) (i : Fin r) : Set g.V :=
  {x | x ∈ p.X ∧ ∃ b ∈ U, g.G.Adj x (p.pos (b,i))}
def Regular (σ : ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ x ∈ p.X, χ g.G (p.rows (p.support x)) ≤ σ) ∧
  (∀ U i, χ g.G (p.rows U \ p.rowsAt U i) ≤ σ) ∧
  ∀ t U, t < p.ρ U → ∃ D ⊆ U, Set.ncard D ≤ w t ∧ t < p.ρ D
def kept (S : Set g.V) (x : g.V) : Set p.B :=
  {b | b ∈ p.support x ∧ ∀ y ∈ S, y ≠ x → b ∉ p.support y}
def Result (d h K : ℕ) : Prop :=
  ∃ (i : Fin r) (f : Full d h ↪g g.G),
    (∀ u, f u ∈ p.X ∨ ∃ b, f u = p.pos (b,i)) ∧
    ∀ u : Addr d h, u.val.length = h →
      f u ∈ p.X ∧ K < p.ρ (p.kept (Set.range f ∩ p.X) (f u))
end Blocks
def Cover (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ (σ K : ℕ) (w : ℕ → ℕ),
    ∃ n : ℕ, ∀ g, F g → ∀ p : Blocks g r, p.Regular σ w →
      n < χ g.G p.X → (∀ x ∈ p.X, n < p.ρ (p.support x)) → p.Result d h K
theorem chi_univ {V : Type} [Finite V] (G : SimpleGraph V) (n : ℕ) :
    χ G Set.univ ≤ n ↔ G.Colorable n := by
  rw [chi_le]
  constructor
  · rintro ⟨f,hf,pf⟩
    exact ⟨Coloring.mk (fun x => ⟨f x,hf x trivial⟩) fun {x y} e he =>
      pf x trivial y trivial e (congrArg Fin.val he)⟩
  · rintro ⟨c⟩
    exact ⟨fun x => (c x).val,fun x _ => (c x).isLt,fun x _ y _ e he => c.valid e (Fin.ext he)⟩
theorem chi_sub (g : Graph) (S : Set g.V) :
    χ (g.sub S).G Set.univ = χ g.G S := by
  apply Nat.le_antisymm
  · apply (chi_univ _ _).mpr
    exact (paint_iff _ _ _).mp ((chi_le _ _ _).mp le_rfl)
  · apply (chi_le _ _ _).mpr
    exact (paint_iff _ _ _).mpr ((chi_univ _ _).mp le_rfl)
theorem chi_trace_sub (g : Graph) (S U : Set g.V) :
    χ (g.sub S).G {x : S | x.val ∈ U} ≤ χ g.G (S ∩ U) := by
  obtain ⟨f,hf,pf⟩ := (chi_le g.G (S ∩ U) _).mp le_rfl
  exact (chi_le _ _ _).mpr ⟨fun x : S => f x,fun (x : S) hx => hf x ⟨x.property,hx⟩,
    fun (x : S) hx (y : S) hy => pf x ⟨x.property,hx⟩ y ⟨y.property,hy⟩⟩
instance addrFinite (d h : ℕ) : Finite (Addr d h) := (List.finite_length_le (Fin d) h).to_subtype
theorem ramsey {V : Type} (G : SimpleGraph V) (S : Finset V) (k h : ℕ)
    (size : (k+h).choose k ≤ S.card) :
    (∃ A ⊆ S, G.IsNClique (k+1) A) ∨
    (∃ A ⊆ S, A.card = h+1 ∧ G.IsIndepSet A) := by
  classical
  induction k generalizing h S with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa using size : 0 < S.card)
    exact Or.inl ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp⟩
  | succ k ih =>
    induction h generalizing S with
    | zero =>
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa using size : 0 < S.card)
      exact Or.inr ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp,by simp⟩
    | succ h jh =>
      have pos : 0 < S.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) size
      obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
      let U := (S.erase x).filter (G.Adj x)
      let D := (S.erase x).filter (fun y => ¬ G.Adj x y)
      have split : U.card + D.card = S.card - 1 :=
        (Finset.card_filter_add_card_filter_not (G.Adj x)).trans (Finset.card_erase_of_mem hx)
      have up : U ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have down : D ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      by_cases q : (k+(h+1)).choose k ≤ U.card
      · rcases ih U (h+1) q with ⟨A,ha,hc⟩ | ⟨A,ha,hs,hc⟩
        · exact Or.inl ⟨insert x A, Finset.insert_subset hx (ha.trans up),
            hc.insert fun y hy => (Finset.mem_filter.mp (ha hy)).2⟩
        · exact Or.inr ⟨A,ha.trans up,hs,hc⟩
      · rw [show k+1+(h+1) = k+(h+1)+1 by omega,Nat.choose_succ_succ] at size
        have q' : (k+1+h).choose (k+1) ≤ D.card := by
          rw [show k+1+h = k+(h+1) by omega]
          change (k+(h+1)).choose k.succ ≤ D.card
          omega
        rcases jh D q' with ⟨A,ha,hc⟩ | ⟨A,ha,hs,hc⟩
        · exact Or.inl ⟨A,ha.trans down,hc⟩
        · have hn : x ∉ A := fun he =>
            (Finset.ne_of_mem_erase (Finset.mem_filter.mp (ha he)).1) rfl
          refine Or.inr ⟨insert x A,Finset.insert_subset hx (ha.trans down),
            by rw [Finset.card_insert_of_notMem hn,hs],?_⟩
          rw [Finset.coe_insert,SimpleGraph.isIndepSet_iff]
          let : Std.Symm (fun x y => ¬ G.Adj x y) := ⟨fun _ _ h e => h e.symm⟩
          exact (G.isIndepSet_iff.mp hc).insert_of_symm fun y hy _ => (Finset.mem_filter.mp (ha hy)).2
theorem countHits {A I : Type} (L : I → Finset A) (S : Finset I) (D : Finset A)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (L i) (L j))
    (hit : ∀ i ∈ S, ¬ Disjoint (L i) D) : S.card ≤ D.card := by
  classical
  have h (i : S) : ∃ a : D, a.val ∈ L i := by
    obtain ⟨a,ha,hd⟩ := Finset.not_disjoint_iff.mp (hit i i.property)
    exact ⟨⟨a,hd⟩,ha⟩
  choose f hf using h
  apply Finset.card_le_card_of_injective (f := f)
  intro i j e
  by_contra ne
  have hne : i.val ≠ j.val := fun eq => ne (Subtype.ext eq)
  exact Finset.disjoint_left.mp (dis i i.property j j.property hne) (hf i) (by rw [e]; exact hf j)
theorem avoidUsed {A I : Type} (L : I → Finset A) (S : Finset I) (D : Finset A)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (L i) (L j))
    (d : ℕ) (room : D.card + d ≤ S.card) :
    ∃ B ⊆ S, B.card = d ∧ ∀ i ∈ B, Disjoint (L i) D := by
  classical
  let P := fun i => Disjoint (L i) D
  have h := countHits L (S.filter fun i => ¬ P i) D
    (fun i hi j hj => dis i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have split := S.card_filter_add_card_filter_not P
  obtain ⟨B,hb,he⟩ := Finset.exists_subset_card_eq (s := S.filter P)
    (show d ≤ (S.filter P).card by omega)
  exact ⟨B,hb.trans (Finset.filter_subset _ _),he,fun i hi => (Finset.mem_filter.mp (hb hi)).2⟩
def Sparse (g : Graph) (β : ℕ → ℕ) : Prop :=
  ∀ (S : Set g.V) (t : ℕ),
    χ g.G {x | x ∉ S ∧ 1 ≤ (S ∩ g.G.neighborSet x).ncard ∧
      (S ∩ g.G.neighborSet x).ncard ≤ t} ≤ β t
theorem pullChi {g j : Graph} (f : g.G ↪g j.G) {S : Set g.V} {U : Set j.V}
    (maps : ∀ x ∈ S, f x ∈ U) : χ g.G S ≤ χ j.G U := by
  obtain ⟨c,hc,pc⟩ := (chi_le j.G U _).mp le_rfl
  exact (chi_le _ _ _).mpr ⟨fun x => c (f x),fun x hx => hc _ (maps x hx),
    fun x hx y hy e => pc _ (maps x hx) _ (maps y hy) (f.map_rel_iff.mpr e)⟩
theorem pullSparse {g j : Graph} (f : g.G ↪g j.G) {β : ℕ → ℕ}
    (a : Sparse j β) : Sparse g β := by
  intro S t
  refine le_trans (pullChi f ?_) (a (f '' S) t)
  intro x hx
  have e : f '' (S ∩ g.G.neighborSet x) = (f '' S) ∩ j.G.neighborSet (f x) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,ha⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,f.map_rel_iff.mpr ha⟩
    · rintro ⟨⟨z,hz,rfl⟩,ha⟩
      exact ⟨z,⟨hz,f.map_rel_iff.mp ha⟩,rfl⟩
  have card := Set.ncard_image_of_injective (S ∩ g.G.neighborSet x) f.injective
  rw [e] at card
  refine ⟨?_,by rw [card]; exact hx.2.1,by rw [card]; exact hx.2.2⟩
  rintro ⟨y,hy,he⟩
  exact hx.1 (f.injective he ▸ hy)
theorem subContained (g : Graph) (S : Set g.V) : (g.sub S).G ⊴ g.G :=
  ⟨⟨Function.Embedding.subtype _,Iff.rfl⟩⟩
end GS
end
section
namespace GS
open SimpleGraph
abbrev EndPt (d h : ℕ) := {x : Addr d h // x.val.length = h}
namespace Layer
variable {d h : ℕ} {V A : Type} {G : SimpleGraph V}
def up (x : Addr d h) : Addr d (h+1) := ⟨x.val,Nat.le_succ_of_le x.property⟩
def child (z : EndPt d h × Fin d) : Addr d (h+1) :=
  ⟨z.2 :: z.1.val.val, by simp [z.1.property]⟩
theorem child_depth (z : EndPt d h × Fin d) : (child z).val.length = h+1 := by
  simp [child,z.1.property]
theorem child_inj : Function.Injective (@child d h) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  exact Prod.ext (Subtype.ext (Subtype.ext (List.cons.inj (congrArg Subtype.val he)).2))
    (List.cons.inj (congrArg Subtype.val he)).1
theorem exact_depth (u : EndPt d (h+1)) : ∃ z, u.val = child z := by
  rcases u with ⟨⟨_ | ⟨a,l⟩,h⟩,hu⟩
  · simp at hu
  have e : l.length = _ := Nat.succ.inj hu
  exact ⟨(⟨⟨l,e.le⟩,e⟩,a),rfl⟩
theorem split (x : Addr d (h+1)) : (∃ y : Addr d h, x = up y) ∨ ∃ z, x = child z := by
  by_cases h' : x.val.length ≤ h
  · exact Or.inl ⟨⟨x.val,h'⟩,rfl⟩
  exact Or.inr (exact_depth ⟨x,Nat.le_antisymm x.property (Nat.lt_of_not_ge h')⟩)
theorem adj_up_child (x : Addr d h) (z : EndPt d h × Fin d) :
    (Full d (h+1)).Adj (up x) (child z) ↔ x = z.1.val := by
  constructor
  · rintro (⟨i,e⟩|⟨i,e⟩)
    · have h' := congrArg List.length e
      rw [List.length_cons,child_depth] at h'
      have := x.property
      change x.val.length = _ at h'
      omega
    · exact Subtype.ext (List.cons.inj e).2.symm
  · rintro rfl
    exact Or.inr ⟨z.2,rfl⟩
theorem child_indep (z w : EndPt d h × Fin d) :
    ¬ (Full d (h+1)).Adj (child z) (child w) := by
  rintro (⟨i,e⟩|⟨i,e⟩) <;> have el := congrArg List.length e <;>
    simp [child_depth] at el
theorem graft (f : Full d h ↪g G) (s : EndPt d h × Fin d → V)
    (inj : Function.Injective s)
    (diff : ∀ x z, f x ≠ s z)
    (attach : ∀ x z, G.Adj (f x) (s z) ↔ x = z.1.val)
    (indep : ∀ z w, ¬ G.Adj (s z) (s w)) :
    ∃ f' : Full d (h+1) ↪g G, (∀ x, f' (up x) = f x) ∧ ∀ z, f' (child z) = s z := by
  classical
  let j := fun x : Addr d (h+1) =>
    if hx : x.val.length ≤ h then f ⟨x.val,hx⟩ else
      s (exact_depth (d := d) (h := h) ⟨x,Nat.le_antisymm x.property (Nat.lt_of_not_ge hx)⟩).choose
  have old (x : Addr d h) : j (up x) = f x := by simp [j,up,x.property]
  have new (z : EndPt d h × Fin d) : j (child z) = s z := by
    unfold j
    rw [dif_neg (by rw [child_depth]; omega)]
    apply congrArg s
    apply child_inj
    exact (exact_depth ⟨child z,child_depth z⟩).choose_spec.symm
  refine ⟨⟨⟨j,?_⟩,?_⟩,old,new⟩
  · intro a b he
    rcases split a with ⟨x,rfl⟩|⟨z,rfl⟩ <;>
      rcases split b with ⟨y,rfl⟩|⟨w,rfl⟩ <;> simp only [old,new] at he
    · exact congrArg up (f.injective he)
    · exact (diff _ _ he).elim
    · exact (diff _ _ he.symm).elim
    · exact congrArg child (inj he)
  · intro a b
    change G.Adj (j a) (j b) ↔ _
    rcases split a with ⟨x,rfl⟩|⟨z,rfl⟩ <;>
      rcases split b with ⟨y,rfl⟩|⟨w,rfl⟩ <;> simp only [old,new]
    · exact f.map_rel_iff
    · exact (attach x w).trans (adj_up_child _ _).symm
    · rw [G.adj_comm,(Full d (h+1)).adj_comm]
      exact (attach y z).trans (adj_up_child _ _).symm
    · exact iff_of_false (indep _ _) (child_indep _ _)
end Layer
end GS
end
section
namespace GS
open SimpleGraph
namespace Thinning
section Ramsey
variable {X C : Type} [LinearOrder X]
def inside (S : Finset X) (L : List X) : Prop :=
  L.Pairwise (· < ·) ∧ ∀ x ∈ L, x ∈ S
theorem inside_subset {S T : Finset X} {L : List X} (h : inside S L)
    (sub : S ⊆ T) : inside T L := ⟨h.1,fun x hx => sub (h.2 x hx)⟩
def hom (k : ℕ) (S : Finset X) (c : List X → C) : Prop :=
  ∃ a, ∀ L : List X, L.length = k → inside S L → c L = a
def Arrow (C : Type) (k n m : ℕ) : Prop :=
  ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
    ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧ hom k T c
theorem leastStep (k : ℕ) (ih : ∀ n, ∃ m, Arrow C k n m) (n : ℕ) :
    ∃ m, ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
      ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧
        ∀ x : X, ∃ a : C, ∀ L : List X, x ∈ T → L.length = k → inside T L →
          (∀ y ∈ L, x < y) → c (x::L) = a := by
  classical
  induction n with
  | zero => exact ⟨0,fun S _ c => ⟨∅,Finset.empty_subset _,le_rfl,fun x => ⟨c [],by simp⟩⟩⟩
  | succ n prev =>
    obtain ⟨m,hm⟩ := prev
    obtain ⟨M,hM⟩ := ih m
    refine ⟨M+1,?_⟩
    intro X _ S hs c
    have ne := Finset.card_pos.mp (show 0 < S.card by omega)
    let x := S.min' ne
    have hx : x ∈ S := S.min'_mem ne
    obtain ⟨U,us,hu,a,ha⟩ := hM (S.erase x)
      (by rw [Finset.card_erase_of_mem hx]; omega) (fun L => c (x::L))
    obtain ⟨T,tu,ht,hh⟩ := hm U hu c
    have lt : ∀ y ∈ T, x < y := fun y hy => S.min'_lt_of_mem_erase_min' ne (us (tu hy))
    have nx : x ∉ T := fun he => (lt x he).false
    refine ⟨insert x T,Finset.insert_subset hx (tu.trans (us.trans (Finset.erase_subset _ _))),
      by rw [Finset.card_insert_of_notMem nx]; omega,?_⟩
    intro y
    by_cases e : y = x
    · subst y
      refine ⟨a,fun L _ hL hl big => ha _ hL ⟨hl.1,?_⟩⟩
      exact fun z hz => tu ((Finset.mem_insert.mp (hl.2 z hz)).resolve_left (big z hz).ne')
    obtain ⟨b,hb⟩ := hh y
    refine ⟨b,?_⟩
    intro L hy hL hl big
    have yt := (Finset.mem_insert.mp hy).resolve_left e
    apply hb L yt hL _ big
    exact ⟨hl.1,fun z hz => (Finset.mem_insert.mp (hl.2 z hz)).resolve_left
      ((lt y yt).trans (big z hz)).ne'⟩
theorem finiteRamsey [Fintype C] (k n : ℕ) : ∃ m, Arrow C k n m := by
  classical
  induction k generalizing n with
  | zero =>
    refine ⟨n,fun S h c => ⟨S,Finset.Subset.refl _,h,c [],?_⟩⟩
    intro L len _
    rw [List.length_eq_zero_iff.mp len]
  | succ k ih =>
    obtain ⟨m,hm⟩ := leastStep k ih (Fintype.card C*n + 1)
    refine ⟨m,?_⟩
    intro X _ S large c
    obtain ⟨T,sub,card,h⟩ := hm S large c
    choose g hg using h
    let B := fun a => T.filter fun x => g x = a
    have pigeon : ∃ a, n ≤ (B a).card := by
      by_contra! small
      have cov : T ⊆ Finset.univ.biUnion B :=
        fun x hx => Finset.mem_biUnion.mpr ⟨g x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
      have le : T.card ≤ Fintype.card C*n :=
        (Finset.card_le_card cov).trans (Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul _ _ _ (fun a _ => (small a).le)).trans (by simp)))
      omega
    obtain ⟨a,ha⟩ := pigeon
    refine ⟨B a,(Finset.filter_subset _ T).trans sub,ha,a,?_⟩
    rintro (_|⟨x,L⟩) len hin
    · simp at len
    obtain ⟨xt,hx⟩ := Finset.mem_filter.mp (hin.2 x (List.mem_cons_self))
    obtain ⟨big,hL⟩ := List.pairwise_cons.mp hin.1
    exact (hg x L xt (by simpa using len) ⟨hL,fun y hy =>
      (Finset.mem_filter.mp (hin.2 y (List.mem_cons_of_mem _ hy))).1⟩ big).trans hx
theorem allLengths [Fintype C] (k n : ℕ) :
    ∃ m, ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
      ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧ ∀ j ≤ k, hom j T c := by
  induction k with
  | zero =>
    obtain ⟨m,hm⟩ := finiteRamsey (C := C) 0 n
    refine ⟨m,?_⟩
    intro X _ S hs c
    obtain ⟨T,sub,card,h⟩ := hm S hs c
    exact ⟨T,sub,card,fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ h⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨M,hM⟩ := finiteRamsey (C := C) (k+1) m
    refine ⟨M,?_⟩
    intro X _ S hs c
    obtain ⟨U,us,hu,a,ha⟩ := hM S hs c
    obtain ⟨T,tu,ht,hh⟩ := hm U hu c
    refine ⟨T,tu.trans us,ht,?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl|lt
    · exact ⟨a,fun L len hL => ha L len (inside_subset hL tu)⟩
    · exact hh j (by omega)
end Ramsey
structure Lab (d h N : ℕ) (S : Finset (Fin N)) where
  f : List (Fin d) → Fin N
  mem : ∀ a : List (Fin d), a.length ≤ h → f a ∈ S
  lt : ∀ a b : List (Fin d), a.length ≤ h → b.length ≤ h → a < b → f a < f b
variable {d h N : ℕ} {S : Finset (Fin N)}
theorem labelling (d h : ℕ) (size : Nat.card (Addr d h) ≤ S.card) :
    Nonempty (Lab d h N S) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let A := (Finset.univ : Finset (Addr d h)).image Subtype.val
  have card : A.card = Nat.card (Addr d h) := by
    unfold A
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      Nat.card_eq_fintype_card]
  obtain ⟨T,sub,eq⟩ := Finset.exists_subset_card_eq (card.le.trans size)
  let g := ((A.orderIsoOfFin rfl).symm.trans (T.orderIsoOfFin eq))
  have mem (a : List (Fin d)) (ha : a.length ≤ h) : a ∈ A :=
    Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩
  let f := fun a : List (Fin d) =>
    (g (if ha : a.length ≤ h then ⟨a,mem _ ha⟩ else ⟨[],mem [] (Nat.zero_le _)⟩)).val
  refine ⟨⟨f,fun a _ => sub (g _).property,?_⟩⟩
  intro a b ha hb ab
  unfold f
  rw [dif_pos ha,dif_pos hb]
  exact g.strictMono (show (⟨a,mem _ ha⟩ : A) < ⟨b,mem _ hb⟩ from ab)
namespace Lab
variable (L : Lab d h N S)
def down (s : List (Fin d)) : List (Fin d) → List (Fin N)
  | [] => []
  | x :: t => L.f (s ++ [x]) :: down (s ++ [x]) t
theorem len (s t : List (Fin d)) : (L.down s t).length = t.length := by
  induction t generalizing s with
  | nil => rfl
  | cons x t ih => simp [down,ih]
theorem join (s a b : List (Fin d)) :
    L.down s (a ++ b) = L.down s a ++ L.down (s ++ a) b := by
  induction a generalizing s with
  | nil => simp [down]
  | cons x a ih => simp [down,ih]
theorem member {s t : List (Fin d)} {x : Fin N}
    (hx : x ∈ L.down s t) :
    ∃ y u, t = y :: u ∧ ∃ v, x = L.f (s ++ y :: v) ∧ v.length ≤ u.length := by
  induction t generalizing s with
  | nil => simp [down] at hx
  | cons y u ih =>
    refine ⟨y,u,rfl,?_⟩
    rw [down] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[],rfl,Nat.zero_le _⟩
    obtain ⟨a,b,rfl,v,rfl,hv⟩ := ih hx
    exact ⟨a::v,by simp,by simpa using hv⟩
theorem inside_down (s t : List (Fin d)) (ht : s.length + t.length ≤ h) :
    inside S (L.down s t) := by
  induction t generalizing s with
  | nil => simp [inside,down]
  | cons a t ih =>
    rw [List.length_cons] at ht
    have ha : (s ++ [a]).length ≤ h := by simp; omega
    have it := ih (s ++ [a]) (by simp;omega)
    rw [down]
    refine ⟨List.pairwise_cons.mpr ⟨?_,it.1⟩,List.forall_mem_cons.mpr ⟨L.mem _ ha,it.2⟩⟩
    intro x hx
    obtain ⟨y,u,rfl,v,rfl,hv⟩ := L.member hx
    rw [List.length_cons] at ht
    apply L.lt _ _ ha (by simp;omega)
    exact (List.lt_iff_lex_lt _ _).mpr (by
      rw [List.append_assoc]; exact List.Lex.append_left _ (.cons .nil) s)
theorem fork (s t u : List (Fin d)) (a b : Fin d) (ab : a < b)
    (ht : (s ++ a::t).length ≤ h) (hu : (s ++ b::u).length ≤ h) :
    ∀ x ∈ L.down s (a::t), ∀ y ∈ L.down s (b::u), x < y := by
  intro x hx y hy
  obtain ⟨a',t',e,v,rfl,hv⟩ := L.member hx
  obtain ⟨b',u',e',w,rfl,hw⟩ := L.member hy
  cases e
  cases e'
  apply L.lt _ _ (by simp at ht ⊢;omega) (by simp at hu ⊢;omega)
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel ab) s)
theorem monoDown (s a b : List (Fin d))
    (ha : s.length + a.length ≤ h) (hb : s.length + b.length ≤ h)
    (lt : a < b) : L.down s a < L.down s b := by
  have lex := (List.lt_iff_lex_lt a b).mp lt
  clear lt
  apply (List.lt_iff_lex_lt _ _).mpr
  induction lex generalizing s with
  | nil => simp only [down]; exact List.Lex.nil
  | rel ab =>
    simp only [List.length_cons] at ha hb
    apply List.Lex.rel
    apply L.lt _ _ (by simp;omega) (by simp;omega)
    exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel ab) s)
  | cons _ ih =>
    simp only [List.length_cons] at ha hb
    simp only [down]
    apply List.Lex.cons
    exact ih _ (by simp;omega) (by simp;omega)
theorem down_inj (s a b : List (Fin d))
    (ha : s.length + a.length ≤ h) (hb : s.length + b.length ≤ h)
    (e : L.down s a = L.down s b) : a = b := by
  induction a generalizing s b with
  | nil => cases b <;> simp_all [down]
  | cons x a ih =>
    cases b with
    | nil => simp [down] at e
    | cons y b =>
      simp only [List.length_cons] at ha hb
      rw [down,down] at e
      have head := (List.cons.inj e).1
      have eq : s ++ [x] = s ++ [y] := by
        rcases lt_trichotomy (s++[x]) (s++[y]) with lt|eq|gt
        · exact ((L.lt _ _ (by simp;omega) (by simp;omega) lt).ne head).elim
        · exact eq
        · exact ((L.lt _ _ (by simp;omega) (by simp;omega) gt).ne head.symm).elim
      have he : x = y := by simpa using eq
      subst y
      exact congrArg (x::·) (ih (s++[x]) b (by simp;omega) (by simp;omega) (List.cons.inj e).2)
def image (x : Addr d h) : Addr N h :=
  ⟨(L.down [] x.val.reverse).reverse,by simpa [len] using x.property⟩
theorem depth (x : Addr d h) : (L.image x).val.length = x.val.length := by simp [image,len]
theorem image_inj : Function.Injective L.image := by
  intro x y eq
  apply Subtype.ext
  apply List.reverse_injective
  apply L.down_inj [] _ _ (by simpa using x.property) (by simpa using y.property)
  exact List.reverse_injective (congrArg Subtype.val eq)
theorem child (x y : Addr d h) : (∃ i, (L.image x).val = i :: (L.image y).val) ↔
    (∃ j, x.val = j :: y.val) := by
  constructor
  · rintro ⟨i,e⟩
    rcases x with ⟨_ | ⟨a,t⟩,h⟩
    · simp [image,down] at e
    · change (L.down [] (a::t).reverse).reverse = i :: (L.image y).val at e
      rw [List.reverse_cons,L.join] at e
      simp only [down,List.reverse_append,List.reverse_singleton,List.singleton_append] at e
      have ht : t.length ≤ _ := Nat.le_of_succ_le h
      have he : L.image ⟨t,ht⟩ = L.image y := Subtype.ext (List.cons.inj e).2
      exact ⟨a,congrArg (fun z : Addr d _ => a :: z.val) (L.image_inj he)⟩
  · rintro ⟨a,he⟩
    refine ⟨L.f (y.val.reverse ++ [a]),?_⟩
    simp [image,he,L.join,down]
def embedding : Full d h ↪g Full N h :=
  ⟨⟨L.image,L.image_inj⟩,fun {x y} => or_congr (L.child x y) (L.child y x)⟩
end Lab
def Before (a b : List (Fin d)) : Prop :=
  a = [] ∨ b = [] ∨ ∃ i j A B, a = i::A ∧ b = j::B ∧ i < j
def Pattern (s a b : List (Fin d)) (x y : Addr d h) : Prop :=
  x.val.reverse = s ++ a ∧ y.val.reverse = s ++ b ∧ Before a b
namespace Lab
variable (L : Lab d h N S)
def triple (s a b : List (Fin d)) := (L.down [] s ++ L.down s a) ++ L.down s b
theorem sorted {s a b : List (Fin d)} {x y : Addr d h} (p : Pattern s a b x y) :
    inside S (L.triple s a b) := by
  obtain ⟨ex,ey,ord⟩ := p
  have ha : (s ++ a).length ≤ h := by rw [← ex,List.length_reverse]; exact x.property
  have hb : (s ++ b).length ≤ h := by rw [← ey,List.length_reverse]; exact y.property
  have i1 := L.inside_down [] (s++a) (by simpa using ha)
  have i2 := L.inside_down [] (s++b) (by simpa using hb)
  rw [L.join,List.nil_append] at i1 i2
  have i := List.pairwise_append.mp i2.1
  unfold triple
  refine ⟨List.pairwise_append.mpr ⟨i1.1,i.2.1,?_⟩,
    List.forall_mem_append.mpr ⟨i1.2,fun u hu => i2.2 u (List.mem_append_right _ hu)⟩⟩
  intro u hu v hv
  rcases List.mem_append.mp hu with hs|hs
  · exact i.2.2 u hs v hv
  rcases ord with rfl|rfl|⟨a,b,t,w,rfl,rfl,ab⟩
  · simp [down] at hs
  · simp [down] at hv
  · exact L.fork s t w a b ab ha hb u hs v hv
end Lab
def address (h : ℕ) (L : List (Fin N)) : Addr N h :=
  if hl : L.length ≤ h then ⟨L.reverse,by simpa using hl⟩ else ⟨[],Nat.zero_le _⟩
variable {C : Type}
def read (c : Addr N h → Addr N h → C) (L : List (Fin N)) (r t : ℕ) : C × C :=
  let x := address h (L.take (r+t))
  let y := address h (L.take r ++ L.drop (r+t))
  (c x y,c y x)
theorem read_block (c : Addr N h → Addr N h → C) (S A B : List (Fin N)) :
    read c ((S ++ A) ++ B) S.length A.length =
      (c (address h (S ++ A)) (address h (S ++ B)),
       c (address h (S ++ B)) (address h (S ++ A))) := by
  have eq : ((S ++ A) ++ B).take S.length = S := by
    rw [List.append_assoc,List.take_left]
  unfold read
  rw [eq,← List.length_append,List.take_left,List.drop_left]
theorem Lab.decode (L : Lab d h N S) (c : Addr N h → Addr N h → C)
    {s a b : List (Fin d)} {x y : Addr d h} (p : Pattern s a b x y) :
    read c (L.triple s a b) s.length a.length =
      (c (L.embedding x) (L.embedding y),c (L.embedding y) (L.embedding x)) := by
  have one (z : Addr d h) (t : List (Fin d)) (e : z.val.reverse = s ++ t) :
      address h (L.down [] s ++ L.down s t) = L.embedding z := by
    have he : L.down [] z.val.reverse = L.down [] s ++ L.down s t := by
      rw [e,L.join,List.nil_append]
    rw [← he,address,dif_pos (by simpa [len] using z.property)]
    rfl
  have block := read_block c (L.down [] s) (L.down s a) (L.down s b)
  rw [L.len,L.len,one x a p.1,one y b p.2.1] at block
  exact block
def Regular (c : Addr N h → Addr N h → C) (f : Full d h ↪g Full N h) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y → Pattern t A B u v →
    s.length = t.length → a.length = A.length → b.length = B.length →
    (c (f x) (f y),c (f y) (f x)) = (c (f u) (f v),c (f v) (f u))
theorem pairs (C : Type) [Finite C] (d h : ℕ) :
    ∃ M, ∀ N ≥ M, ∀ c : Addr N h → Addr N h → C,
      ∃ f : Full d h ↪g Full N h, (∀ x, (f x).val.length = x.val.length) ∧
        (∀ x y : Addr d h, x.val.reverse < y.val.reverse →
          (f x).val.reverse < (f y).val.reverse) ∧ Regular c f := by
  classical
  let := Fintype.ofFinite C
  obtain ⟨M,hM⟩ := allLengths (C := Fin (h+1) → Fin (h+1) → C × C)
    (2*h) (Nat.card (Addr d h))
  refine ⟨M,?_⟩
  intro N hn c
  let palette := fun L (r t : Fin (h+1)) => read c L r t
  obtain ⟨T,_,card,stable⟩ := hM (Finset.univ : Finset (Fin N)) (by simpa using hn) palette
  obtain ⟨L⟩ := labelling d h card
  refine ⟨L.embedding,L.depth,?_,?_⟩
  · intro x y lt
    change (L.down [] x.val.reverse).reverse.reverse < (L.down [] y.val.reverse).reverse.reverse
    simp only [List.reverse_reverse]
    exact L.monoDown [] _ _ (by simpa using x.property) (by simpa using y.property) lt
  · intro x y u v s a b t A B p q hs ha hb
    have hx : s.length + a.length ≤ h := by
      rw [← List.length_append,← p.1,List.length_reverse]
      exact x.property
    have hy : s.length + b.length ≤ h := by
      rw [← List.length_append,← p.2.1,List.length_reverse]
      exact y.property
    obtain ⟨z,hz⟩ := stable (s.length+a.length+b.length) (by omega)
    have eq := (hz _ (by simp [Lab.triple,Lab.len,Nat.add_assoc]) (L.sorted p)).trans
      (hz _ (by simp [Lab.triple,Lab.len,hs,ha,hb,Nat.add_assoc]) (L.sorted q)).symm
    have e := congrFun (congrFun eq ⟨s.length,by omega⟩) ⟨a.length,by omega⟩
    rw [← L.decode c p,← L.decode c q,← hs,← ha]
    exact e
end Thinning
end GS
end
section
namespace GS
open SimpleGraph
namespace Layer
variable {d h : ℕ} {V A : Type} {G : SimpleGraph V}
theorem splitShade (P : Fin (2*d) → Prop) :
    ∃ b : Prop, ∃ e : Fin d ↪ Fin (2*d), ∀ i, P (e i) ↔ b := by
  classical
  have hl : d ≤ (Finset.univ.filter P).card ∨
      d ≤ (Finset.univ.filter (fun i => ¬ P i)).card := by
    have ht := Finset.univ.card_filter_add_card_filter_not P
    rw [Finset.card_univ, Fintype.card_fin] at ht
    omega
  rcases hl with hl|hl
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) ≤ Fintype.card (Finset.univ.filter P) by simpa only [Fintype.card_fin,Fintype.card_coe] using hl)
    exact ⟨True,f.trans (Function.Embedding.subtype _),
      fun i => iff_true_intro (Finset.mem_filter.mp (f i).property).2⟩
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) ≤ Fintype.card (Finset.univ.filter fun i => ¬ P i) by simpa only [Fintype.card_fin,Fintype.card_coe] using hl)
    exact ⟨False,f.trans (Function.Embedding.subtype _),
      fun i => iff_false_intro (Finset.mem_filter.mp (f i).property).2⟩
theorem thin (P : EndPt (2*d) h → Prop) :
    ∃ (f : Full d h ↪g Full (2*d) h) (b : Prop), ∀ z : EndPt d h,
      ∃ hz : (f z.val).val.length = h, P ⟨f z.val,hz⟩ ↔ b := by
  classical
  induction h with
  | zero =>
    let x : Addr (2*d) 0 := ⟨[],by simp⟩
    obtain ⟨f,hf⟩ := point (Full (2*d) 0) x d
    refine ⟨f,P ⟨x,rfl⟩,?_⟩
    intro z
    rw [hf]
    exact ⟨rfl,Iff.rfl⟩
  | succ h ih =>
    choose shade e he using fun x : EndPt (2*d) h =>
      splitShade (d := d) fun i => P ⟨child (x,i),child_depth _⟩
    obtain ⟨f,b,hf⟩ := ih shade
    choose depth agree using hf
    let f' : Full d h ↪g Full (2*d) (h+1) :=
      ⟨⟨fun x => up (f x),fun {x y} a => f.injective (Subtype.ext (congrArg (fun w : Addr (2*d) (h+1) => w.val) a))⟩,f.map_rel_iff⟩
    let t := fun z : EndPt d h => (⟨f z.val,depth z⟩ : EndPt (2*d) h)
    let a := fun z : EndPt d h × Fin d => (t z.1,e (t z.1) z.2)
    have inj : Function.Injective a := by
      rintro ⟨x,i⟩ ⟨y,j⟩ eq
      have hxy : x = y := Subtype.ext (f.injective (congrArg Subtype.val (congrArg Prod.fst eq)))
      subst y
      exact Prod.ext rfl ((e (t x)).injective (congrArg Prod.snd eq))
    have diff (x : Addr d h) (z : EndPt d h × Fin d) : f' x ≠ child (a z) := by
      intro hx
      have he := congrArg (fun v : Addr (2*d) (h+1) => v.val.length) hx
      change (f x).val.length = (child _).val.length at he
      rw [child_depth] at he
      have := (f x).property
      omega
    have att (x : Addr d h) (z : EndPt d h × Fin d) :
        (Full (2*d) (h+1)).Adj (f' x) (child (a z)) ↔ x = z.1.val :=
      (adj_up_child (f x) (a z)).trans f.injective.eq_iff
    obtain ⟨g,_,hg⟩ := graft f' (fun z => child (a z)) (child_inj.comp inj)
      diff att (fun _ _ => child_indep _ _)
    refine ⟨g,b,?_⟩
    intro x
    obtain ⟨z,hz⟩ := exact_depth x
    rw [hz,hg]
    exact ⟨child_depth _,(he (t z.1) z.2).trans (agree z.1)⟩
theorem dropRoot {L : V → Finset A} (x : Fin d) (p : Private G L d (h+1)) :
    Private G L d h := by
  obtain ⟨f,hf⟩ := p
  let a : Addr d h → Addr d (h+1) := fun z => ⟨z.val ++ [x],by simp [z.property]⟩
  have inj : Function.Injective a := fun _ _ e =>
    Subtype.ext (List.append_cancel_right (congrArg Subtype.val e))
  have rel : ∀ z w, (Full d (h+1)).Adj (a z) (a w) ↔ (Full d h).Adj z w := by
    intro z w
    change ((∃ i,z.val ++ [x] = (i :: w.val) ++ [x]) ∨
      (∃ i,w.val ++ [x] = (i :: z.val) ++ [x])) ↔ _
    simp only [List.append_cancel_right_eq]
    exact Iff.rfl
  let j : Full d h ↪g Full d (h+1) := ⟨⟨a,inj⟩,rel _ _⟩
  exact ⟨f.comp j,fun z hz w ne => hf (a z) (by simp [a,hz]) (a w) (inj.ne ne)⟩
theorem chooseAll {I : Type} [Finite I] (L : V → Finset A)
    (pool : I → Finset V) (D : Finset A) (r : ℕ) (width : ∀ x, (L x).card ≤ r)
    (dis : ∀ i, ∀ x ∈ pool i, ∀ y ∈ pool i, x ≠ y → Disjoint (L x) (L y))
    (many : ∀ i, D.card + Nat.card I * r < (pool i).card) :
    ∃ f : I → V, (∀ i, f i ∈ pool i ∧ Disjoint (L (f i)) D) ∧
      ∀ i j, i ≠ j → Disjoint (L (f i)) (L (f j)) := by
  classical
  let := Fintype.ofFinite I
  by_cases h : Nonempty I
  · obtain ⟨i₀⟩ := h
    have aux (S : Finset I) :
        ∃ f : I → V, (∀ i ∈ S, f i ∈ pool i ∧ Disjoint (L (f i)) D) ∧
          ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (L (f i)) (L (f j)) := by
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨a,_⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (many i₀))
        exact ⟨fun _ => a,by simp,by simp⟩
      | @insert i S hi ih =>
        obtain ⟨f,hf,pf⟩ := ih
        let E := S.biUnion (fun j => L (f j))
        have small : E.card ≤ Nat.card I * r := by
          apply Finset.card_biUnion_le.trans
          apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (f j))).trans
          simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right r (Finset.card_le_univ S)
        have room : (D ∪ E).card + 1 ≤ (pool i).card :=
          lt_of_le_of_lt ((Finset.card_union_le _ _).trans (Nat.add_le_add_left small _)) (many i)
        obtain ⟨B,hB,hb,hD⟩ := avoidUsed L (pool i) (D ∪ E) (dis i) 1 room
        obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        obtain ⟨vd,ve⟩ := Finset.disjoint_union_right.mp (hD v hv)
        have vf (j : I) (hj : j ∈ S) : Disjoint (L v) (L (f j)) :=
          ve.mono_right (Finset.subset_biUnion_of_mem (fun j => L (f j)) hj)
        refine ⟨Function.update f i v,?_,?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl|h
          · rw [Function.update_self]; exact ⟨hB hv,vd⟩
          · rw [Function.update_of_ne (show j ≠ i from fun eq => hi (eq ▸ h))]; exact hf _ h
        · intro j hj k hk ne
          rcases Finset.mem_insert.mp hj with rfl|hjs
          · rw [Function.update_self,Function.update_of_ne ne.symm]
            exact vf k ((Finset.mem_insert.mp hk).resolve_left ne.symm)
          have jn : j ≠ i := fun e => hi (e ▸ hjs)
          rw [Function.update_of_ne jn]
          rcases Finset.mem_insert.mp hk with rfl|hk
          · rw [Function.update_self]; exact (vf j hjs).symm
          · rw [Function.update_of_ne (show k ≠ i from fun e => hi (e ▸ hk))]
            exact pf j hjs k hk ne
    obtain ⟨f,hf,pf⟩ := aux Finset.univ
    exact ⟨f,fun i => hf i (Finset.mem_univ _),fun i j => pf i (Finset.mem_univ _) j (Finset.mem_univ _)⟩
  · exact ⟨fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim⟩
noncomputable def Room (d h r : ℕ) := Nat.card (Addr d h) * r + Nat.card (EndPt d h × Fin d) * r
structure Frame (f : Full d h ↪g G) (S : EndPt d h → Set V) : Prop where
  outside : ∀ i, ∀ y ∈ S i, ∀ x, f x ≠ y
  contact : ∀ i, ∀ y ∈ S i, ∀ x, G.Adj (f x) y → x = i.val
  apart : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, x ≠ y ∧ ¬ G.Adj x y
def Green (G : SimpleGraph V) (L : V → Finset A) (m : ℕ) (x : V) (S : Set V) :=
  ∃ B : Finset V, m ≤ B.card ∧ (∀ y ∈ B, y ∈ S ∧ G.Adj x y) ∧
    ∀ y ∈ B, ∀ z ∈ B, y ≠ z → ¬ G.Adj y z ∧ Disjoint (L y) (L z)
theorem frameGraft (f : Full d h ↪g G) {S : EndPt d h → Set V} (frame : Frame f S)
    (y : EndPt d h → Fin d → V)
    (hits : ∀ i j, y i j ∈ S i ∧ G.Adj (f i.val) (y i j))
    (pair : ∀ i j k, j ≠ k → y i j ≠ y i k ∧ ¬ G.Adj (y i j) (y i k)) :
    ∃ f' : Full d (h+1) ↪g G, (∀ x, f' (up x) = f x) ∧ ∀ z, f' (child z) = y z.1 z.2 := by
  have diff (z w : EndPt d h × Fin d) (hne : z ≠ w) :
      y z.1 z.2 ≠ y w.1 w.2 ∧ ¬ G.Adj (y z.1 z.2) (y w.1 w.2) := by
    rcases z with ⟨i,j⟩
    rcases w with ⟨u,v⟩
    by_cases e : i = u
    · subst u; exact pair i j v (fun he => hne (Prod.ext rfl he))
    exact frame.apart i u e _ (hits i j).1 _ (hits u v).1
  apply graft f (fun z => y z.1 z.2)
  · exact fun z w e => by_contra fun hn => (diff z w hn).1 e
  · exact fun x z => frame.outside z.1 _ (hits _ _).1 x
  · exact fun x z => ⟨frame.contact _ _ (hits z.1 z.2).1 x,fun e => e.symm ▸ (hits z.1 z.2).2⟩
  · intro z w
    by_cases he : z = w
    · subst w; exact G.loopless.irrefl _
    exact (diff z w he).2
theorem completeGreen {S : EndPt d h → Set V} {L : V → Finset A} {r m : ℕ}
    (f : Full d h ↪g G) (frame : Frame f S)
    (width : ∀ x, (L x).card ≤ r) (ne : ∀ x, (L x).Nonempty)
    (room : Room d h r < m) (green : ∀ i, Green G L m (f i.val) (S i)) :
    Private G L d (h+1) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  choose B many hits pair using green
  let D := Finset.univ.biUnion fun x => L (f x)
  have small : D.card ≤ Nat.card (Addr d h) * r := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (f j))).trans
    simp [Nat.card_eq_fintype_card]
  obtain ⟨g,hg,pg⟩ := chooseAll (I := EndPt d h × Fin d) L (fun z => B z.1) D r width
    (fun z x hx y hy he => (pair z.1 x hx y hy he).2)
    (fun z => lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_right small _) room) (many z.1))
  have sep (i : EndPt d h) (j k : Fin d) (e : j ≠ k) : g (i,j) ≠ g (i,k) := by
    intro he
    obtain ⟨a,ha⟩ := ne (g (i,j))
    exact Finset.disjoint_left.mp (pg (i,j) (i,k) (fun h => e (congrArg Prod.snd h))) ha (he ▸ ha)
  obtain ⟨f',old,new⟩ := frameGraft f frame (fun i j => g (i,j))
    (fun i j => hits i _ (hg (i,j)).1)
    (fun i j k e => ⟨sep i j k e,(pair i _ (hg (i,j)).1 _ (hg (i,k)).1 (sep i j k e)).1⟩)
  refine ⟨f',?_⟩
  intro x hx y hne
  obtain ⟨z,hz⟩ := exact_depth (d := d) (h := h) ⟨x,hx⟩
  change x = child z at hz
  subst x
  rw [new]
  rcases split y with ⟨w,rfl⟩|⟨w,rfl⟩
  · rw [old]
    exact (hg z).2.mono_right (Finset.subset_biUnion_of_mem (fun j => L (f j)) (Finset.mem_univ w))
  · rw [new]; exact pg z w (fun e => hne (congrArg child e))
def Orange (G : SimpleGraph V) (L : V → Finset A) (m d : ℕ) (x : V) (S : Set V) :=
  ∃ (y : Fin d → V) (T : Fin d → Set V), (∀ j, y j ∈ S ∧ G.Adj x (y j)) ∧
    (∀ i j, i ≠ j → y i ≠ y j ∧ ¬ G.Adj (y i) (y j)) ∧
    (∀ i, Green G L m (y i) (T i)) ∧
    (∀ i, ∀ z ∈ T i, z ∈ S ∧ ¬ G.Adj x z ∧
      (∀ j, y j ≠ z ∧ (G.Adj (y j) z → j = i))) ∧
    (∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a ≠ b ∧ ¬ G.Adj a b)
theorem completeOrange {S : EndPt d h → Set V} {L : V → Finset A} {r m : ℕ}
    (f : Full d h ↪g G) (frame : Frame f S)
    (width : ∀ x, (L x).card ≤ r) (ne : ∀ x, (L x).Nonempty)
    (room : Room d (h+1) r < m) (orange : ∀ i, Orange G L m d (f i.val) (S i)) :
    Private G L d (h+2) := by
  classical
  choose y T hits pair green newInfo apart using orange
  obtain ⟨f',old,new⟩ := frameGraft f frame y hits pair
  choose a ha using (@exact_depth d h)
  have ai : Function.Injective a := fun u v e =>
    Subtype.ext ((ha u).trans ((congrArg child e).trans (ha v).symm))
  let S' := fun i : EndPt d (h+1) => T (a i).1 (a i).2
  have relation (i : EndPt d (h+1)) (w : EndPt d h × Fin d) (z : V) (hz : z ∈ S' i) :
      f' (child w) ≠ z ∧ (G.Adj (f' (child w)) z → child w = i.val) := by
    rw [new,ha i]
    have hz' := newInfo (a i).1 (a i).2 z hz
    by_cases e : w.1 = (a i).1
    · rw [e]
      exact ⟨(hz'.2.2 w.2).1,fun h => congrArg child (Prod.ext e ((hz'.2.2 w.2).2 h))⟩
    · have hp := frame.apart _ _ e _ (hits w.1 w.2).1 z hz'.1
      exact ⟨hp.1, fun h => (hp.2 h).elim⟩
  have frame' : Frame f' S' := by
    constructor
    · intro i z hz x
      rcases split x with ⟨u,rfl⟩|⟨w,rfl⟩
      · rw [old]
        exact frame.outside _ _ (newInfo _ _ z hz).1 u
      exact (relation i w z hz).1
    · intro i z hz x
      rcases split x with ⟨u,rfl⟩|⟨w,rfl⟩
      · rw [old]
        intro e
        have hz' := newInfo (a i).1 (a i).2 z hz
        exact (hz'.2.1 ((frame.contact _ _ hz'.1 _ e) ▸ e)).elim
      exact (relation i w z hz).2
    · intro i j hne x hx z hz
      by_cases he : (a i).1 = (a j).1
      · change x ∈ T (a i).1 (a i).2 at hx
        rw [he] at hx
        exact apart _ _ _ (fun e => hne (ai (Prod.ext he e))) _ hx _ hz
      · exact frame.apart _ _ he _ (newInfo _ _ x hx).1 _ (newInfo _ _ z hz).1
  refine completeGreen f' frame' width ne room ?_
  intro i
  rw [ha i,new]
  exact green _ _
theorem complete {S : EndPt (2*d) h → Set V} {L : V → Finset A} {r m : ℕ}
    (f : Full (2*d) h ↪g G) (frame : Frame f S)
    (hd : 2 ≤ d) (width : ∀ x, (L x).card ≤ r) (ne : ∀ x, (L x).Nonempty)
    (room : max (Room d h r) (Room d (h+1) r) < m)
    (eitherSide : ∀ i, Green G L m (f i.val) (S i) ∨ Orange G L m d (f i.val) (S i)) :
    Private G L d (h+1) := by
  classical
  obtain ⟨e,b,he⟩ := thin (fun i => Green G L m (f i.val) (S i))
  choose dep color using he
  let t := fun i : EndPt d h => (⟨e i.val,dep i⟩ : EndPt (2*d) h)
  have ti : Function.Injective t := fun _ _ eq =>
    Subtype.ext (e.injective (congrArg Subtype.val eq))
  have frame' : Frame (f.comp e) (S ∘ t) :=
    ⟨fun i y hy x => frame.outside _ y hy (e x),
     fun i y hy x had => e.injective (frame.contact (t i) y hy (e x) had),
     fun i j he => frame.apart (t i) (t j) (ti.ne he)⟩
  by_cases hb : b
  · exact completeGreen _ frame' width ne (lt_of_le_of_lt (le_max_left _ _) room)
      (fun i => (color i).mpr hb)
  · exact dropRoot ⟨0,by omega⟩ (completeOrange _ frame' width ne
      (lt_of_le_of_lt (le_max_right _ _) room)
      (fun i => (eitherSide (t i)).resolve_left (fun g => hb ((color i).mp g))))
structure Bricks {g : Graph} {r : ℕ} (p : Blocks g r) (L : g.V → Finset A)
    (m : ℕ) (S : p.B → Set g.V) : Prop where
  position : ∀ b i, p.pos (b,i) ∈ S b
  outside : ∀ b, ∀ x ∈ p.X, x ∉ S b
  marked : ∀ x ∈ p.X, ∀ b, ∀ y ∈ S b, g.G.Adj x y → b ∈ p.support x
  apart : ∀ b c, b ≠ c → ∀ x ∈ S b, ∀ y ∈ S c, x ≠ y ∧ ¬ g.G.Adj x y
  opposite : ∀ b, ∀ y ∈ S b, ∃ B : Finset g.V, 2*m ≤ B.card ∧
    (∀ z ∈ B, z ∈ S b ∧ g.G.Adj y z) ∧
    ∀ z ∈ B, ∀ w ∈ B, z ≠ w → ¬ g.G.Adj z w ∧ Disjoint (L z) (L w)
theorem brickColor {g : Graph} {r m : ℕ} {p : Blocks g r} {L : g.V → Finset A}
    {S : p.B → Set g.V} (br : Bricks p L m S) (x : g.V) (b : Fin d ↪ p.B)
    (touch : ∀ i, b i ∈ p.support x) :
    Green g.G L m x (⋃ i, S (b i)) ∨ Orange g.G L m d x (⋃ i, S (b i)) := by
  classical
  choose k hk using touch
  let y := fun i => p.pos (b i,k i)
  have ys (i) : y i ∈ S (b i) := br.position _ _
  choose B size side pair using fun i => br.opposite (b i) (y i) (ys i)
  let C := fun i => (B i).filter (g.G.Adj x)
  let D := fun i => (B i).filter (fun v => ¬ g.G.Adj x v)
  by_cases green : ∃ i, m ≤ (C i).card
  · obtain ⟨i,hi⟩ := green
    refine Or.inl ⟨C i,hi,?_,?_⟩
    · intro z hz
      obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hz
      exact ⟨Set.mem_iUnion.mpr ⟨i,(side i z hb).1⟩,ha⟩
    · exact fun z hz w hw => pair i z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1
  · push Not at green
    have count (i) : m ≤ (D i).card := by
      have add : (C i).card + (D i).card = (B i).card :=
        (B i).card_filter_add_card_filter_not (g.G.Adj x)
      have := size i
      have := green i
      omega
    have inside (i) (v) (hv : v ∈ D i) : v ∈ S (b i) :=
      (side i v (Finset.mem_filter.mp hv).1).1
    right
    refine ⟨y,fun i => ↑(D i),fun i => ⟨Set.mem_iUnion.mpr ⟨i,ys i⟩,hk i⟩,
      fun i j he => br.apart _ _ (b.injective.ne he) _ (ys i) _ (ys j),?_,?_,?_⟩
    · intro i
      exact ⟨D i,count i,fun v hv => ⟨hv,(side i v (Finset.mem_filter.mp hv).1).2⟩,
        fun z hz w hw => pair i z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1⟩
    · intro i v hv
      refine ⟨Set.mem_iUnion.mpr ⟨i,inside i v hv⟩,(Finset.mem_filter.mp hv).2,?_⟩
      intro j
      by_cases e : j = i
      · subst j; exact ⟨(side i v (Finset.mem_filter.mp hv).1).2.ne,fun _ => rfl⟩
      have hsep := br.apart _ _ (b.injective.ne e) _ (ys j) _ (inside i v hv)
      exact ⟨hsep.1,fun h => (hsep.2 h).elim⟩
    · exact fun i j he v hv w hw => br.apart _ _ (b.injective.ne he)
        v (inside i v hv) w (inside j w hw)
theorem fromBlocks {g : Graph} {r m t : ℕ} {p : Blocks g r} {L : g.V → Finset A}
    {S : p.B → Set g.V} (br : Bricks p L m S)
    (hd : 2 ≤ d) (width : ∀ x, (L x).card ≤ t) (ne : ∀ x, (L x).Nonempty)
    (room : max (Room d h t) (Room d (h+1) t) < m)
    (result : p.Result (2*d) h (Nat.card (Addr (2*d) h) + d)) :
    Private g.G L d (h+1) := by
  classical
  let := p.fin
  obtain ⟨k,f,verts,ends⟩ := result
  let used := {b | p.pos (b,k) ∈ Set.range f}
  have bound : used.ncard ≤ Nat.card (Addr (2*d) h) := by
    let v := fun b => p.pos (b,k)
    have vi : Function.Injective v := fun _ _ e => congrArg Prod.fst (p.pos.injective e)
    rw [← Set.ncard_image_of_injective used vi]
    exact (Set.ncard_le_ncard (show v '' used ⊆ Set.range f from by
      rintro _ ⟨b,hb,rfl⟩; exact hb)).trans (by
        rw [← Set.image_univ]; exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp))
  let avail := fun i : EndPt (2*d) h =>
    p.kept (Set.range f ∩ p.X) (f i.val) \ used
  have enough (i : EndPt (2*d) h) : d ≤ (avail i).ncard := by
    let K := p.kept (Set.range f ∩ p.X) (f i.val)
    have big : Nat.card (Addr (2*d) h) + d < K.ncard :=
      lt_of_lt_of_le (ends _ i.property).2 (p.card _)
    have cover : K ⊆ avail i ∪ used := fun b hb => or_iff_not_imp_right.mpr fun hn => ⟨hb,hn⟩
    have small := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    omega
  have pick (i : EndPt (2*d) h) : ∃ v : Fin d ↪ p.B, ∀ j, v j ∈ avail i := by
    let := Fintype.ofFinite (avail i)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) ≤ Fintype.card (avail i) by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact enough i)
    exact ⟨e.trans (Function.Embedding.subtype _),fun j => (e j).property⟩
  choose b hb using pick
  let T := fun i => ⋃ j, S (b i j)
  have unused (i j c) (u) (e : f u = p.pos (c,k)) : c ≠ b i j := by
    rintro rfl
    exact (hb i j).2 ⟨u,e⟩
  have frame : Frame f T := by
    constructor
    · intro i y hy u e
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      rcases verts u with hu|⟨c,hc⟩
      · exact br.outside _ _ hu (e.symm ▸ hj)
      · exact (br.apart _ _ (unused i j c u hc) _ (br.position c k) y hj).1 (hc.symm.trans e)
    · intro i y hy u e
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      rcases verts u with hu|⟨c,hc⟩
      · exact by_contra fun ne => (hb i j).1.2 (f u) ⟨⟨u,rfl⟩,hu⟩ (f.injective.ne ne)
          (br.marked _ hu _ y hj e)
      · rw [hc] at e
        exact ((br.apart _ _ (unused i j c u hc) _ (br.position c k) y hj).2 e).elim
    · intro i j ne x hx y hy
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hy
      refine br.apart _ _ ?_ _ ha _ hc
      intro e
      apply (hb i a).1.2 (f j.val) ⟨⟨j.val,rfl⟩,(ends _ j.property).1⟩
        (f.injective.ne (fun hj => ne (Subtype.ext hj.symm)))
      exact e.symm ▸ (hb j c).1.1
  exact complete f frame hd width ne room
    (fun i => brickColor br _ (b i) (fun j => (hb i j).1.1))
theorem discardFew {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    {g : Graph} (hg : F g) {r : ℕ} (p : Blocks g r)
    (touch : ∀ x ∈ p.X, (p.support x).Nonempty) (n : ℕ) :
    χ g.G {x | x ∈ p.X ∧ (p.support x).ncard ≤ n} ≤ β (n*r) := by
  classical
  let := p.fin
  let U := Set.range p.pos
  refine le_trans (chi_mono _ ?_) (a.sparse g hg U (n*r))
  rintro x ⟨hx,hs⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨v,rfl⟩; exact p.outside v hx
  · obtain ⟨b,i,hi⟩ := touch _ hx
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨p.pos (b,i),⟨(b,i),rfl⟩,hi⟩
  · have inc : U ∩ g.G.neighborSet x ⊆ p.pos '' (p.support x ×ˢ Set.univ) := by
      rintro _ ⟨⟨⟨b,i⟩,rfl⟩,ha⟩
      exact ⟨(b,i),⟨⟨i,ha⟩,trivial⟩,rfl⟩
    apply (Set.ncard_le_ncard inc).trans
    apply (Set.ncard_image_le (Set.toFinite _)).trans
    simpa [Set.ncard_prod] using Nat.mul_le_mul_right r hs
theorem regularExtension {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    {r σ t m : ℕ} (hd : 2 ≤ d) (hr : 0 < r)
    (room : max (Room d h t) (Room d (h+1) t) < m) (cov : Cover F h) :
    ∃ N : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
    (∀ x, (L x).Nonempty) → ∀ p : Blocks g r, p.Regular σ (fun n => n+1) →
    (∀ U, p.ρ U = U.ncard) → (∀ x ∈ p.X, (p.support x).Nonempty) →
    N < χ g.G p.X → ∀ S, Bricks p L m S → Private g.G L d (h+1) := by
  classical
  obtain ⟨n,hn⟩ := cov (2*d) (by omega) r hr σ (Nat.card (Addr (2*d) h)+d) (fun n => n+1)
  refine ⟨n + β (n*r),?_⟩
  intro g hg A L width ne p reg cnt touch many S br
  let Y := {x | x ∈ p.X ∧ n < (p.support x).ncard}
  let Z := {x | x ∈ p.X ∧ (p.support x).ncard ≤ n}
  have large : n < χ g.G Y := by
    have inc : p.X ⊆ Y ∪ Z := fun x hx => (lt_or_ge n (p.support x).ncard).imp
      (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    have small : χ g.G Z ≤ β (n*r) := discardFew a hg p touch n
    have := (chi_mono g.G inc).trans (chi_union g.G Y Z)
    omega
  let q : Blocks g r := {p with X := Y, outside := fun v h => p.outside v h.1}
  have qr : q.Regular σ (fun n => n+1) := by
    refine ⟨?_,?_,reg.2.2⟩
    · intro x hx
      apply le_trans _ (reg.1 x hx.1)
      exact chi_mono g.G fun y hy => ⟨hy.1.1,hy.2⟩
    · intro D i
      apply le_trans _ (reg.2.1 D i)
      exact chi_mono g.G fun y hy =>
        ⟨⟨hy.1.1.1,hy.1.2⟩,fun h => hy.2 ⟨hy.1.1,h.2⟩⟩
  have qb : Bricks q L m S :=
    ⟨br.position,fun b _ hx => br.outside b _ hx.1, fun x hx => br.marked x hx.1,
      br.apart,br.opposite⟩
  exact fromBlocks qb hd width ne room (hn g hg q qr large fun x hx => by
    change n < p.ρ (p.support x); rw [cnt]; exact hx.2)
def BlockSelection (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ t b m : ℕ, ∀ (g : ℕ → Graph) (A : ℕ → Type)
    (L : ∀ n, (g n).V → Finset (A n)), (∀ n, F (g n)) →
    (∀ n, n < χ (g n).G Set.univ) → (∀ n x, (L n x).card ≤ t) →
    (∀ n x, (L n x).Nonempty) → (∀ n a, χ (g n).G {x | a ∈ L n x} ≤ b) →
    (∀ n, ¬ Private (g n).G (L n) d (h+1)) →
    ∃ r σ : ℕ, 0 < r ∧ ∀ N : ℕ, ∃ n, ∃ p : Blocks (g n) r,
      p.Regular σ (fun k => k+1) ∧ (∀ U, p.ρ U = U.ncard) ∧
      (∀ x ∈ p.X, (p.support x).Nonempty) ∧ N < χ (g n).G p.X ∧
      ∃ S, Bricks p (L n) m S
theorem vertexStep {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    (sel : BlockSelection F h) (cov : Cover F h) : Vertex F (h+1) := by
  classical
  intro d hd t b
  by_contra! fail
  choose g hg large A L w tr no using fail
  let m := max (Room d h (t+1)) (Room d (h+1) (t+1)) + 1
  let J := fun n => named (L n)
  have width (n) := namedWidth (L n) (w n)
  have ne (n x) : (J n x).Nonempty := ⟨Sum.inr x,by simp [J,named]⟩
  have no' (n) : ¬ Private (g n).G (J n) d (h+1) := fun p => no n (forgetNames _ _ p)
  obtain ⟨r,σ,hr,big⟩ := sel d hd (t+1) (b+1) m g _ J hg large width ne
    (fun n => namedTrace _ _ (tr n)) no'
  obtain ⟨N,hN⟩ := regularExtension (m:=m) (t:=t+1) (σ:=σ) a hd hr (Nat.lt_succ_self _) cov
  obtain ⟨n,p,reg,cnt,touch,many,S,br⟩ := big N
  exact no' n (hN _ (hg n) _ (width n) (ne n) p reg cnt touch many S br)
end Layer
end GS
end
section
namespace GS
open SimpleGraph
namespace Sampling
variable {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}
def Near (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y
theorem near_indep {C : Finset V} (hc : G.IsIndepSet C) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (h : Near G x y) : x = y := by
  rcases h with h | h
  · exact h
  · exact ((G.isIndepSet_iff.mp hc) hx hy h.ne h).elim
def Realizes (G : SimpleGraph V) (A C : Finset V) : Prop :=
  ∀ D : Finset V, D ⊆ C → ∃ x ∈ A, ∀ y ∈ C, Near G x y ↔ y ∈ D
theorem embed_of_realizes [Fintype W] (ht : T.IsTree) {A C : Finset V}
    (ha : G.IsIndepSet A) (hc : G.IsIndepSet C) (real : Realizes G A C)
    (card : C.card = Fintype.card W + (Fintype.card W + 1)) : T ⊴ G := by
  classical
  let lab : (W ⊕ (W ⊕ Unit)) ≃ C := Fintype.equivOfCardEq (by simp [card])
  let f := fun i => (lab i).val
  have inj : Function.Injective f := fun i j he => lab.injective (Subtype.ext he)
  let p := fun w : W => f (.inl w)
  let q := fun w : W => f (.inr (.inl w))
  let z := f (.inr (.inr ()))
  have pm (w) : p w ∈ C := (lab _).property
  have qm (w) : q w ∈ C := (lab _).property
  have zm : z ∈ C := (lab _).property
  have pi : Function.Injective p := fun _ _ he => Sum.inl.inj (inj he)
  have qi : Function.Injective q := fun _ _ he => Sum.inl.inj (Sum.inr.inj (inj he))
  have pq (u v) : p u ≠ q v := fun e => by cases inj e
  have pz (u) : p u ≠ z := fun e => by cases inj e
  have qz (u) : q u ≠ z := fun e => by cases Sum.inr.inj (inj e)
  let D := fun w => C.filter fun y => y = z ∨ y = q w ∨ ∃ u, y = p u ∧ T.Adj w u
  choose r rm rh using fun w => real (D w) (Finset.filter_subset _ _)
  have rz (w) : Near G (r w) z := (rh w _ zm).mpr (Finset.mem_filter.mpr ⟨zm,Or.inl rfl⟩)
  have rq (w) : Near G (r w) (q w) :=
    (rh w _ (qm _)).mpr (Finset.mem_filter.mpr ⟨qm _,Or.inr (Or.inl rfl)⟩)
  have out (w) : r w ∉ C := fun hr => qz w ((near_indep hc hr (qm _) (rq w)).symm.trans
    (near_indep hc hr zm (rz w)))
  have ri : Function.Injective r := by
    intro u v h
    have e := rq u
    rw [h] at e
    rcases (Finset.mem_filter.mp ((rh v _ (qm _)).mp e)).2 with e|e|⟨j,e,_⟩
    · exact (qz u e).elim
    · exact qi e
    · exact (pq j u e.symm).elim
  have cross (u v) : r u ≠ p v := fun e => out u (e.symm ▸ pm v)
  have adj (u v) : G.Adj (r u) (p v) ↔ T.Adj u v := by
    constructor
    · intro h
      rcases (Finset.mem_filter.mp ((rh u _ (pm v)).mp (Or.inr h))).2 with e|e|⟨j,e,hj⟩
      · exact (pz _ e).elim
      · exact (pq _ _ e).elim
      · exact (pi e).symm ▸ hj
    · intro h
      exact ((rh u _ (pm v)).mpr (Finset.mem_filter.mpr
        ⟨pm v,Or.inr (Or.inr ⟨v,rfl,h⟩)⟩)).resolve_left (cross _ _)
  let c := ht.coloringTwo
  let g := fun w => if c w = 0 then p w else r w
  have gi : Function.Injective g := by
    intro u v eq
    unfold g at eq
    split at eq <;> split at eq
    · exact pi eq
    · exact (cross _ _ eq.symm).elim
    · exact (cross _ _ eq).elim
    · exact ri eq
  refine ⟨⟨⟨g,gi⟩,?_⟩⟩
  intro u v
  change G.Adj (g u) (g v) ↔ T.Adj u v
  unfold g
  split <;> split
  · exact iff_of_false (fun h => (G.isIndepSet_iff.mp hc) (pm _) (pm _) h.ne h)
      (fun h => c.valid h (by omega))
  · rw [G.adj_comm, adj, T.adj_comm]
  · exact adj _ _
  · exact iff_of_false (fun h => (G.isIndepSet_iff.mp ha) (rm _) (rm _) h.ne h)
      (fun h => c.valid h (by omega))
noncomputable def mass (C : Finset V) (π : V → ℕ) (S : Set V) : ℕ := by
  classical
  exact ∑ x ∈ C.filter (· ∈ S), π x
def region (G : SimpleGraph V) (P Q : Finset V) : Set V :=
  {x | (∀ v ∈ P, Near G v x) ∧ (∀ v ∈ Q, ¬ Near G v x)}
def Sampler (G : SimpleGraph V) (C : Finset V) (w : Set V → ℕ) (N n l : ℕ) : Prop :=
  ∃ π : V → ℕ, 0 < mass C π Set.univ ∧
    (∀ (P Q : Finset V), P.card + Q.card ≤ N+1 →
      mass C π Set.univ ≤ n * mass C π (region G P Q) →
      w C < (2*l)*w ((C : Set V) ∩ region G P Q)) ∧
    ∃ D : Finset V, D.card ≤ l ∧ ∀ v : V,
      mass C π Set.univ ≤ n * mass C π {x | Near G v x} → ∃ x ∈ D, Near G v x
noncomputable def trace (G : SimpleGraph V) (X : Finset V) (v : V) : Finset V := by
  classical
  exact X.filter (Near G v)
def sauer (m D : ℕ) := ∑ i ∈ Finset.range D, m.choose i
def dimBound (k N : ℕ) := (k+(N+N)).choose k
def growth (k N m : ℕ) := (k+sauer m (dimBound k N)).choose k
theorem independentTraces [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (X A : Finset V) (ha : G.IsIndepSet A) :
    (A.image (trace G X)).card ≤ sauer X.card (dimBound k (Fintype.card W)) := by
  classical
  let B := A.image (trace G X)
  let D := dimBound k (Fintype.card W)
  have small (S : Finset V) (hs : B.Shatters S) : S.card < D := by
    by_contra! h
    rcases ramsey G S k (Fintype.card W + Fintype.card W) h with ⟨K,_,hK⟩ | ⟨C,sub,card,hc⟩
    · exact (clique_iff G k).mp hk K hK
    have hc' := Finset.Shatters.mono_right sub hs
    apply free
    refine embed_of_realizes ht ha hc ?_ (by omega)
    intro Z hz
    obtain ⟨U,hu,he⟩ := hc' hz
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨U,hu,hsub⟩ := hc'.exists_superset
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨a,ha',?_⟩
    intro y hy
    have hx : y ∈ X := (Finset.filter_subset _ X) (hsub hy)
    rw [← he, Finset.mem_inter, trace, Finset.mem_filter]
    simp [hx,hy]
  have occ : B.shatterer ⊆ (Finset.range D).biUnion (fun i => X.powersetCard i) := by
    intro S hs
    have sh := Finset.mem_shatterer.mp hs
    obtain ⟨U,hu,hsub⟩ := sh.exists_superset
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (small S sh),
      Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.filter_subset _ _),rfl⟩⟩
  exact B.card_le_card_shatterer.trans ((Finset.card_le_card occ).trans
    (Finset.card_biUnion_le.trans (by simp [sauer,D])))
theorem reps {α β : Type} [DecidableEq β] (X : Finset α) (f : α → β) :
    ∃ S ⊆ X, S.card = (X.image f).card ∧ Set.InjOn f S := by
  classical
  let R := X.image f
  have pr (b : R) : ∃ a ∈ X, f a = b := Finset.mem_image.mp b.property
  choose g hg pe using pr
  have inj : Function.Injective g := fun i j e =>
    Subtype.ext ((pe i).symm.trans ((congrArg f e).trans (pe j)))
  refine ⟨Finset.univ.image g,?_,?_,?_⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg b
  · rw [Finset.card_image_of_injective _ inj]
    simp [R]
  · intro x hx y hy eq
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hy
    rw [pe,pe] at eq
    exact congrArg g (Subtype.ext eq)
theorem traceBound [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k) (X A : Finset V) :
    (A.image (trace G X)).card < growth k (Fintype.card W) X.card := by
  classical
  obtain ⟨S,_,card,inj⟩ := reps A (trace G X)
  by_contra! ge
  rw [← card] at ge
  rcases ramsey G S k (sauer X.card (dimBound k (Fintype.card W))) ge with
    ⟨K,_,hK⟩ | ⟨Y,sub,cy,hy⟩
  · exact (clique_iff G k).mp hk K hK
  · have le := independentTraces ht free hk X Y hy
    rw [Finset.card_image_iff.mpr (inj.mono (Finset.coe_subset.mpr sub))] at le
    omega
section Weights
variable {A : Type}
theorem mass_expand (C : Finset V) (f : V → ℕ) (S : Set V) [DecidablePred (· ∈ S)] :
    mass C f S = ∑ x ∈ C, if x ∈ S then f x else 0 := by
  classical
  unfold mass
  convert Finset.sum_filter (s:=C) (fun x => x ∈ S) f using 1
  congr 2
theorem total (C : Finset V) (f : V → ℕ) :
    mass C f Set.univ = ∑ x ∈ C, f x := by
  classical
  simp [mass]
theorem lowerPow (a t : ℕ) : (a+t) * a^t ≤ a * (a+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,pow_succ,← Nat.mul_assoc a]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    rw [← Nat.mul_assoc, mul_right_comm _ (a^t) a, mul_right_comm _ (a^t) (a+1)]
    apply Nat.mul_le_mul_right
    rw [← Nat.add_assoc,Nat.add_mul,one_mul,Nat.mul_add,mul_one]
    omega
theorem contraction {n : ℕ} (hn : 0 < n) (j : ℕ) :
    2^j * (2*n-1)^(2*n*j) ≤ (2*n)^(2*n*j) := by
  have h := lowerPow (2*n-1) (2*n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*n)] at h
  have b : 2 * (2*n-1)^(2*n) ≤ (2*n)^(2*n) := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < 2*n - 1)
    rw [← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) h
  rw [pow_mul _ (2*n) j,pow_mul _ (2*n) j,← mul_pow]
  exact Nat.pow_le_pow_left b j
theorem game (C : Finset V) (hc : C.Nonempty) (F : Finset A) (R : A → Set V)
    {n : ℕ} (hn : 0 < n)
    (hit : ∀ π : V → ℕ, 0 < mass C π Set.univ →
      ∃ a ∈ F, mass C π Set.univ ≤ n * mass C π (R a)) :
    ∃ f : A → ℕ, 0 < mass F f Set.univ ∧
      ∀ x ∈ C, mass F f Set.univ ≤ (4*n)*mass F f {a | x ∈ R a} := by
  classical
  let H := fun (f : A → ℕ) x => mass F f {a | x ∈ R a}
  let W := fun t (f : A → ℕ) x => 2^(t-H f x)
  have rounds (t : ℕ) : ∃ f : A → ℕ, mass F f Set.univ = t ∧
      n^t * mass C (W t f) Set.univ ≤ (2*n-1)^t * C.card := by
    induction t with
    | zero =>
      refine ⟨fun _ => 0, by simp [mass],?_⟩
      simp [W,total]
    | succ t ih =>
      obtain ⟨f,hs,hw⟩ := ih
      have hp : 0 < mass C (W t f) Set.univ := by
        rw [total]
        exact Finset.sum_pos (fun x _ => Nat.pow_pos (by decide)) hc
      obtain ⟨a,ha,hh⟩ := hit _ hp
      let g := fun i => f i + (if i = a then 1 else 0)
      have update (S : Set A) : mass F g S = mass F f S + if a ∈ S then 1 else 0 := by
        simp [mass,g,Finset.sum_add_distrib,ha]
      refine ⟨g,by rw [update,hs]; simp,?_⟩
      have eq : mass C (W (t+1) g) Set.univ + mass C (W t f) (R a) =
          2 * mass C (W t f) Set.univ := by
        rw [total,total,mass_expand,← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hle : H f x ≤ t := by
          rw [← hs,total]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have h' : H g x = H f x + if x ∈ R a then 1 else 0 := update _
        unfold W
        rw [h']
        by_cases ha' : x ∈ R a
        · simp [ha',two_mul]
        · simp [ha',show t+1-H f x = (t-H f x)+1 by omega,pow_succ,mul_comm]
      have le : n * mass C (W (t+1) g) Set.univ ≤ (2*n-1) * mass C (W t f) Set.univ := by
        have e := congrArg (n * ·) eq
        rw [Nat.mul_add, ← Nat.mul_assoc,n.mul_comm 2] at e
        rw [Nat.sub_mul,one_mul]
        omega
      rw [pow_succ,pow_succ,Nat.mul_assoc,mul_right_comm (_^_) _ _]
      exact le_trans (Nat.mul_le_mul_left _ le) (by
        rw [mul_left_comm, mul_comm (2*n-1)]
        exact Nat.mul_le_mul_right _ hw)
  let j := 2*C.card
  let t := 2*n*j
  obtain ⟨f,hs,hw⟩ := rounds t
  have pc := Finset.card_pos.mpr hc
  refine ⟨f,by rw [hs]; unfold t j; exact Nat.mul_pos (by omega) (by omega),?_⟩
  intro x hx
  rw [hs]
  change t ≤ 4*n * H f x
  suffices C.card ≤ H f x by
    rw [show t = 4*n*C.card by unfold t j; ac_rfl]
    exact Nat.mul_le_mul_left _ this
  by_contra! lt
  have ws : W t f x ≤ mass C (W t f) Set.univ := by
    rw [total]
    exact Finset.single_le_sum (f := W t f) (fun y _ => Nat.zero_le _) hx
  have le : 2^j * W t f x ≤ 2^t * C.card := by
    apply le_of_mul_le_mul_left _ (Nat.pow_pos hn : 0 < n^t)
    rw [mul_left_comm,← Nat.mul_assoc (n^t),← mul_pow,n.mul_comm 2]
    refine le_trans (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ ws).trans hw)) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (contraction hn j)
  have pl : C.card < 2^C.card := Nat.lt_two_pow_self
  have bad := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left pl (by exact Nat.pow_pos (by decide) : 0 < 2^t))
    (show 2^t * 2^C.card ≤ 2^j * W t f x by
      unfold W
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold j; omega))
  exact bad.not_ge le
end Weights
def NetBound (k N m l : ℕ) : Prop :=
  ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (r : Y → X → Prop) [∀ y, DecidablePred (r y)],
    (∀ S ⊆ A, (B.image (fun y => S.filter (r y))).card < growth k N ((N+1)*S.card)) →
    ∀ f : X → ℕ, 0 < mass A f Set.univ →
    ∃ D ⊆ A, D.card ≤ l ∧ ∀ y ∈ B, mass A f Set.univ ≤ m * mass A f {x | r y x} →
      ∃ x ∈ D, r y x
def EpsilonNet : Prop := ∀ k N m : ℕ, 0 < m → ∃ l : ℕ, 0 < l ∧ NetBound k N m l
theorem growth_mono (k N : ℕ) : Monotone (growth k N) := by
  intro a b h
  exact Nat.choose_le_choose k (Nat.add_le_add_left (Finset.sum_le_sum
    fun i _ => Nat.choose_le_choose i h) k)
abbrev Tests (V : Type) := Finset V × Finset V
def dual (G : SimpleGraph V) (x : V) (i : Tests V) := x ∈ region G i.1 i.2
theorem dualTrace [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (C : Finset V) (S : Finset (Tests V))
    (size : ∀ i ∈ S, i.1.card + i.2.card ≤ Fintype.card W+1)
    [∀ x, DecidablePred (dual G x)] :
    (C.image (fun y => S.filter (dual G y))).card <
      growth k (Fintype.card W) ((Fintype.card W+1)*S.card) := by
  classical
  let X := S.biUnion fun i => i.1 ∪ i.2
  have small : X.card ≤ (Fintype.card W + 1) * S.card := by
    apply Finset.card_biUnion_le.trans
    rw [mul_comm]
    simpa using Finset.sum_le_card_nsmul S (fun i => (i.1 ∪ i.2).card)
      (Fintype.card W+1) (fun i hi => (Finset.card_union_le _ _).trans (size i hi))
  obtain ⟨A,sub,hc,inj⟩ := reps C fun y => S.filter (dual G y)
  have hi : Set.InjOn (trace G X) A := by
    intro x hx y hy eq
    apply inj hx hy
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun h => ?_
    have test (v) (hv : v ∈ i.1 ∨ v ∈ i.2) : Near G v x ↔ Near G v y := by
      have vin : v ∈ X := Finset.mem_biUnion.mpr ⟨i,h,Finset.mem_union.mpr hv⟩
      have iff : v ∈ trace G X x ↔ v ∈ trace G X y := by rw [eq]
      simp only [trace,Finset.mem_filter,vin,true_and] at iff
      simpa only [Near,eq_comm,G.adj_comm] using iff
    unfold dual region
    simp only [Set.mem_ofPred_eq]
    exact and_congr (forall_congr' fun v => forall_congr' fun hv => test v (Or.inl hv))
      (forall_congr' fun v => forall_congr' fun hv => not_congr (test v (Or.inr hv)))
  rw [← hc,← Finset.card_image_iff.mpr hi]
  exact lt_of_lt_of_le (traceBound ht free hk X A) (growth_mono _ _ small)
theorem primalTrace [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (A X : Finset V) [∀ v, DecidablePred (Near G v)] :
    (A.image (fun v => X.filter (Near G v))).card <
      growth k (Fintype.card W) ((Fintype.card W+1)*X.card) := by
  have eq : (fun v => X.filter (Near G v)) = trace G X := by
    funext v
    unfold trace
    congr
  rw [eq]
  exact lt_of_lt_of_le (traceBound ht free hk X A)
    (growth_mono _ _ (by rw [Nat.succ_mul]; exact Nat.le_add_left _ _))
theorem cover_cost {I : Type} (C : Finset V) (D : Finset I) (R : I → Set V)
    (w : Set V → ℕ) (zero : w ∅ = 0) (mono : Monotone w)
    (sub : ∀ S T, w (S ∪ T) ≤ w S + w T)
    (cover : ∀ x ∈ C, ∃ i ∈ D, x ∈ R i) :
    w C ≤ ∑ i ∈ D, w ((C : Set V) ∩ R i) := by
  classical
  let U := fun (S : Finset I) => {x | x ∈ C ∧ ∃ i ∈ S, x ∈ R i}
  have le (S : Finset I) : w (U S) ≤ ∑ i ∈ S, w ((C : Set V) ∩ R i) := by
    induction S using Finset.induction_on with
    | empty => simp [U,zero]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      refine (mono (show U (insert i S) ⊆ ((C : Set V) ∩ R i) ∪ U S from ?_)).trans
        ((sub _ _).trans (Nat.add_le_add_left ih _))
      rintro x ⟨hx,j,hj,h⟩
      rcases Finset.mem_insert.mp hj with rfl|h'
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,j,h',h⟩
  exact (mono (show (C : Set V) ⊆ U D from fun x h => ⟨h,cover x h⟩)).trans (le D)
theorem lemma19 [Fintype W] (ht : T.IsTree) (k n : ℕ) (hn : 0 < n)
    (net : EpsilonNet) :
    ∃ l : ℕ, 0 < l ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬ T ⊴ G →
      G.cliqueNum ≤ k → ∀ (C : Finset V) (w : Set V → ℕ),
      w ∅ = 0 → Monotone w → (∀ S U, w (S ∪ U) ≤ w S + w U) →
      0 < w C → Sampler G C w (Fintype.card W) n l := by
  classical
  obtain ⟨l,hl,hit⟩ := net k (Fintype.card W) (4*n) (by omega)
  refine ⟨l,hl,?_⟩
  intro V _ G free hk C w zero mono sub pos
  let := Fintype.ofFinite V
  let small := fun i : Tests V =>
    i.1.card + i.2.card ≤ Fintype.card W + 1 ∧
      2*l*w ((C : Set V) ∩ region G i.1 i.2) ≤ w C
  let F := Finset.univ.filter small
  let R := fun i : Tests V => region G i.1 i.2
  have witness : ∃ π : V → ℕ, 0 < mass C π Set.univ ∧
      ∀ i ∈ F, n * mass C π (R i) < mass C π Set.univ := by
    by_contra! fail
    have nonempty : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      simp [zero] at pos)
    obtain ⟨f,hf,hfreq⟩ := game C nonempty F R hn fail
    obtain ⟨D,hD,hd,hmeet⟩ := hit F C (dual G)
      (fun S hS => dualTrace ht free hk C S
        (fun i hi => (Finset.mem_filter.mp (hS hi)).2.1)) f hf
    have cost := cover_cost C D R w zero mono sub (fun x hx => hmeet x hx (hfreq x hx))
    have upper : 2*l*w C ≤ l*w C := by
      apply (Nat.mul_le_mul_left (2*l) cost).trans
      rw [Finset.mul_sum]
      have le : ∀ i ∈ D, 2*l*w ((C : Set V) ∩ R i) ≤ w C :=
        fun i hi => (Finset.mem_filter.mp (hD hi)).2.2
      apply (Finset.sum_le_card_nsmul _ _ _ le).trans
      simpa using Nat.mul_le_mul_right (w C) hd
    rw [Nat.mul_assoc] at upper
    have := Nat.mul_pos hl pos
    omega
  obtain ⟨π,hπ,hs⟩ := witness
  refine ⟨π,hπ,?_,?_⟩
  · intro P Q hsize hm
    by_contra! le
    exact hm.not_gt (hs (P,Q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsize,le⟩))
  · obtain ⟨D,_,hd,hmeet⟩ := hit C Finset.univ (Near G)
      (fun X _ => primalTrace ht free hk _ X) π hπ
    exact ⟨D,hd,fun v hv => hmeet v (Finset.mem_univ _) (hv.trans
      (Nat.mul_le_mul_right _ (by omega : n ≤ 4*n)))⟩
namespace Net
variable {X Y : Type}
def wt (A : Finset X) (f : X → ℕ) (p : X → ℕ) := ∑ x ∈ A, f x * p x
def avg (A : Finset X) (f : X → ℕ) : ℕ → (List X → List X → ℕ) → ℕ
  | 0, p => p [] []
  | l+1, p => wt A f fun x => wt A f fun y => avg A f l fun u v => p (x::u) (y::v)
def flip : List X → List X → (List X → List X → ℕ) → ℕ
  | x::u, y::v, p =>
    flip u v (fun i j => p (x::i) (y::j)) + flip u v (fun i j => p (y::i) (x::j))
  | _, _, p => p [] []
variable (A : Finset X) (f : X → ℕ)
theorem wt_add (p q : X → ℕ) :
    wt A f (fun x => p x + q x) = wt A f p + wt A f q := by
  simp [wt,mul_add,Finset.sum_add_distrib]
theorem wt_mul (p : X → ℕ) (b : ℕ) :
    wt A f (fun x => b * p x) = b * wt A f p := by
  unfold wt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by dsimp; ac_rfl
theorem wt_const (b : ℕ) : wt A f (fun _ => b) = mass A f Set.univ * b := by
  rw [total,Finset.sum_mul]; rfl
theorem wt_mono (p q : X → ℕ) (hp : ∀ x ∈ A, p x ≤ q x) :
    wt A f p ≤ wt A f q :=
  Finset.sum_le_sum fun x hx => Nat.mul_le_mul_left _ (hp x hx)
theorem wt_comm (p : X → X → ℕ) :
    wt A f (fun x => wt A f (p x)) = wt A f (fun y => wt A f fun x => p x y) := by
  unfold wt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
theorem avg_wt (l : ℕ) (p : X → List X → List X → ℕ) :
    avg A f l (fun u v => wt A f fun x => p x u v) =
      wt A f (fun x => avg A f l (p x)) := by
  induction l generalizing p with
  | zero => rfl
  | succ l ih =>
    simp only [avg,ih]
    rw [wt_comm A f (fun x y => wt A f fun z => avg A f l fun u v => p x (y::u) (z::v))]
    apply congrArg (wt A f)
    funext y
    exact wt_comm _ _ _
theorem avg_add (l : ℕ) (p q : List X → List X → ℕ) :
    avg A f l (fun u v => p u v + q u v) = avg A f l p + avg A f l q := by
  induction l generalizing p q with
  | zero => rfl
  | succ l ih => simp only [avg,ih,wt_add]
theorem exchange (l : ℕ) (p : List X → List X → ℕ) :
    avg A f l (fun u v => flip u v p) = 2^l * avg A f l p := by
  induction l generalizing p with
  | zero => simp [avg,flip]
  | succ l ih =>
    simp only [avg,flip,avg_add,ih,wt_add,wt_mul]
    let q := fun x y => avg A f l fun u v => p (x::u) (y::v)
    rw [← wt_comm A f q,pow_succ,mul_assoc, two_mul,Nat.mul_add]
theorem avg_le (l b : ℕ) (p : List X → List X → ℕ)
    (h : ∀ u v, List.length u = l → List.length v = l →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → p u v ≤ b) :
    avg A f l p ≤ (mass A f Set.univ)^(2*l) * b := by
  induction l generalizing p with
  | zero => simpa [avg] using h [] [] rfl rfl (by simp) (by simp)
  | succ l ih =>
    rw [avg, Nat.mul_succ, pow_add,pow_two, mul_comm (_^_),mul_assoc,mul_assoc,
      ← wt_const, ← wt_const]
    apply wt_mono
    intro x hx
    apply wt_mono
    intro y hy
    apply ih
    exact fun u v hu hv au av => h _ _ (by simp [hu]) (by simp [hv]) (by simp [hx]; exact au)
      (by simp [hy]; exact av)
def reward (r : X → Prop) [DecidablePred r] : List X → ℕ
  | [] => 1
  | x::u => (if r x then 2 else 1) * reward r u
theorem wt_reward (r : X → Prop) [DecidablePred r] (v : List X) :
    wt A f (fun y => reward r (y::v)) =
    (mass A f Set.univ + mass A f {y | r y}) * reward r v := by
  rw [total,mass_expand,← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : r y <;> simp [reward,h,mul_add,add_mul,two_mul]
theorem avg_low {m l : ℕ} (p : List X → List X → ℕ) (a b : ℕ)
    (rules : Y → X → Prop) [∀ y, DecidablePred (rules y)]
    (h : ∀ u : List X, u.length = l → (∀ x ∈ u, x ∈ A) →
      ∃ y, mass A f Set.univ ≤ m * mass A f {x | rules y x} ∧
      ∀ v, a * reward (rules y) v ≤ b * p u v) :
    (m+1)^l * (mass A f Set.univ)^(2*l) * a ≤ m^l * b * avg A f l p := by
  induction l generalizing p a b with
  | zero =>
    obtain ⟨y,_,le⟩ := h [] rfl (by simp)
    simpa [avg,reward] using le []
  | succ l ih =>
    let W := mass A f Set.univ
    let p' := fun x u v => wt A f fun y => p (x::u) (y::v)
    have bound (x : X) (hx : x ∈ A) :
        (m+1)^l * W^(2*l) * ((m+1)*W*a) ≤ m^l*(m*b)*avg A f l (p' x) := by
      apply ih
      intro u hu au
      obtain ⟨y,hy,le⟩ := h (x::u) (by simp [hu]) (by simp [hx]; exact au)
      refine ⟨y,hy,?_⟩
      intro v
      have ineq := wt_mono A f _ _ (fun z _ => le (z::v))
      rw [wt_mul, wt_mul, wt_reward] at ineq
      have small : (m+1)*W ≤ m*(W+mass A f {x | rules y x}) := by
        rw [Nat.add_mul,Nat.mul_add,one_mul]
        exact Nat.add_le_add_left hy _
      rw [Nat.mul_assoc m b]
      apply le_trans _ (Nat.mul_le_mul_left m ineq)
      apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right a small))
      exact le_of_eq (by unfold W; ac_rfl)
    have all := wt_mono A f _ _ bound
    rw [wt_const,wt_mul] at all
    have en : avg A f (l+1) p = wt A f (fun x => avg A f l (p' x)) := by
      simp only [p',avg,avg_wt]
    rw [en,pow_succ,Nat.mul_succ 2 l,pow_add _ (2*l) 2,pow_two,pow_succ m]
    unfold W at all
    apply le_trans _ (all.trans (le_of_eq (by ac_rfl)))
    exact le_of_eq (by ac_rfl)
theorem flip_sum (u v : List X) (D : Finset Y) (p : Y → List X → List X → ℕ) :
    flip u v (fun i j => ∑ y ∈ D, p y i j) = ∑ y ∈ D, flip u v (p y) := by
  induction u generalizing v p with
  | nil => simp [flip]
  | cons x u ih =>
    cases v <;> simp only [flip,ih,Finset.sum_add_distrib]
theorem flip_mul (u v : List X) (a : ℕ) (p : List X → List X → ℕ) :
    flip u v (fun i j => a * p i j) = a * flip u v p := by
  induction u generalizing v p with
  | nil => simp [flip]
  | cons x u ih =>
    cases v <;> simp only [flip,ih,mul_add]
variable [DecidableEq X]
def score (S : Finset X) (i j : List X) : ℕ :=
  if ∀ x ∈ i, x ∉ S then reward (· ∈ S) j else 0
theorem score_step (S : Finset X) (x y : X) (i j : List X) :
    score S (x::i) (y::j) =
      (if x ∈ S then 0 else if y ∈ S then 2 else 1) * score S i j := by
  unfold score
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    by_cases h : ∀ a ∈ i, a ∉ S <;> simp [reward,hx,hy,h]
theorem flip_score (S : Finset X) (u v : List X) (len : v.length = u.length) :
    flip u v (score S) ≤ 2^u.length := by
  induction u generalizing v with
  | nil => simp [flip,score,reward]
  | cons x u ih =>
    cases v with
    | nil => simp at len
    | cons y v =>
      simp only [flip,score_step,flip_mul,List.length_cons,pow_succ]
      have := ih v (by simpa using len)
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx,hy] <;> omega
omit [DecidableEq X] in
theorem flip_mono (S : Finset X) (u v : List X) (same : u.length = v.length)
    (hu : ∀ x ∈ u, x ∈ S) (hv : ∀ x ∈ v, x ∈ S)
    (p q : List X → List X → ℕ)
    (h : ∀ i j : List X, i.length = u.length → (∀ x ∈ i, x ∈ S) →
      (∀ x ∈ j, x ∈ S) → p i j ≤ q i j) : flip u v p ≤ flip u v q := by
  induction u generalizing v p q with
  | nil => exact h [] [] rfl (by simp) (by simp)
  | cons x u ih =>
    cases v with
    | nil => simp at same
    | cons y v =>
      simp only [List.forall_mem_cons] at hu hv
      rw [flip,flip]
      apply Nat.add_le_add
      · exact ih v (by simpa using same) hu.2 hv.2 _ _ fun i j hi si sj => h _ _ (by simp [hi])
          (List.forall_mem_cons.mpr ⟨hu.1,si⟩) (List.forall_mem_cons.mpr ⟨hv.1,sj⟩)
      · exact ih v (by simpa using same) hu.2 hv.2 _ _ fun i j hi si sj => h _ _ (by simp [hi])
          (List.forall_mem_cons.mpr ⟨hv.1,si⟩) (List.forall_mem_cons.mpr ⟨hu.1,sj⟩)
theorem reward_restrict (S : Finset X) (r : X → Prop) [DecidablePred r]
    (j : List X) (hj : ∀ x ∈ j, x ∈ S) :
    reward r j = reward (· ∈ S.filter r) j := by
  induction j with
  | nil => rfl
  | cons x j ih =>
    rw [reward,reward,ih (List.forall_mem_cons.mp hj).2]
    simp [Finset.mem_filter,(List.forall_mem_cons.mp hj).1]
theorem flip_bound [DecidableEq Y] (B : Finset Y) (r : Y → X → Prop)
    [∀ y, DecidablePred (r y)] (k N l : ℕ)
    (tr : ∀ S ⊆ A, (B.image (fun y => S.filter (r y))).card < growth k N ((N+1)*S.card))
    (p : List X → List X → ℕ)
    (miss : ∀ i : List X, i.length = l → (∀ x ∈ i, x ∈ A) →
      ∃ y ∈ B, (∀ x ∈ i, ¬ r y x) ∧ ∀ j, p i j = reward (r y) j)
    (u v : List X) (hu : u.length = l) (hv : v.length = l)
    (au : ∀ x ∈ u, x ∈ A) (av : ∀ x ∈ v, x ∈ A) :
    flip u v p ≤ growth k N ((N+1)*(2*l)) * 2^l := by
  let S := u.toFinset ∪ v.toFinset
  let D := B.image (fun y => S.filter (r y))
  have sub : S ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact au x (List.mem_toFinset.mp h)
    · exact av x (List.mem_toFinset.mp h)
  have card : S.card ≤ 2*l := by
    have h := (Finset.card_union_le u.toFinset v.toFinset).trans
      (Nat.add_le_add u.toFinset_card_le v.toFinset_card_le)
    exact h.trans (by omega)
  have d : D.card ≤ growth k N ((N+1)*(2*l)) := (tr _ sub).le.trans
    (growth_mono _ _ (Nat.mul_le_mul_left _ card))
  apply le_trans (flip_mono S u v (hu.trans hv.symm) (fun _ hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
    (fun _ hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
    p (fun i j => ∑ a ∈ D, score a i j) ?_)
  · rw [flip_sum]
    have h := Finset.sum_le_card_nsmul D (fun a => flip u v (score a)) (2^l)
      (fun a _ => hu ▸ flip_score a u v (hv.trans hu.symm))
    exact h.trans (by simpa using Nat.mul_le_mul_right (2^l) d)
  · intro i j hi si sj
    obtain ⟨y,hy,hm,he⟩ := miss i (hi.trans hu) (fun x hx => sub (si x hx))
    have hn : ∀ x ∈ i, x ∉ S.filter (r y) := fun x hx h => hm x hx (Finset.mem_filter.mp h).2
    apply le_trans _ (Finset.single_le_sum (f:= fun a => score a i j) (fun _ _ => Nat.zero_le _)
      (show S.filter (r y) ∈ D from Finset.mem_image_of_mem _ hy))
    rw [he,score,if_pos hn,reward_restrict S _ j sj]
theorem enough (k N m l : ℕ)
    (room : m^l * growth k N ((N+1)*(2*l)) < (m+1)^l) :
    NetBound k N m l := by
  classical
  intro X Y _ _ A B r _ tr f pos
  by_contra! hn
  have bad (i : List X) : ∃ y ∈ B, mass A f Set.univ ≤ m * mass A f {x | r y x} ∧
      ∀ x ∈ i, ¬ r y x ∨ x ∉ A ∨ i.length ≠ l := by
    let S := if i.length = l then i.toFinset ∩ A else ∅
    have sub : S ⊆ A := by unfold S; split; exact Finset.inter_subset_right; exact Finset.empty_subset _
    have len : S.card ≤ l := by
      unfold S; split
      · exact (Finset.card_le_card Finset.inter_subset_left).trans (i.toFinset_card_le.trans
          (by omega))
      · simp
    obtain ⟨y,hy,hm,h⟩ := hn S sub len
    refine ⟨y,hy,hm,fun x hx => ?_⟩
    by_cases ax : x ∈ A
    · by_cases hi : i.length = l
      · exact Or.inl (h x (by simp [S,hi,hx,ax]))
      exact Or.inr (Or.inr hi)
    exact Or.inr (Or.inl ax)
  choose y hb hm miss using bad
  let p := fun i => reward (r (y i))
  have upper := avg_le A f l (growth k N ((N+1)*(2*l)) * 2^l) (fun u v => flip u v p)
    (flip_bound A B r k N l tr p (fun i hi si =>
      ⟨y i,hb i,fun x hx => (miss i x hx).resolve_right
        (not_or.mpr ⟨not_not.mpr (si x hx),not_not.mpr hi⟩),fun _ => rfl⟩))
  have lower := avg_low A f (m := m) (l := l) p 1 1 r (fun i _ _ => ⟨y i,hm i,fun _ => le_rfl⟩)
  rw [exchange,mul_comm _ (2^l),← mul_assoc,mul_comm _ (2^l),mul_assoc] at upper
  have cap := le_of_mul_le_mul_left upper (Nat.pow_pos (by decide : 0 < 2))
  rw [mul_one,mul_one] at lower
  have end' := lower.trans (Nat.mul_le_mul_left _ cap)
  rw [mul_comm (mass A f Set.univ ^ _),← mul_assoc] at end'
  exact (Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos pos : 0 < mass A f Set.univ ^ (2*l))).not_ge end'
theorem chooseBound (a r : ℕ) : a.choose r ≤ (a+1)^r := by
  induction a generalizing r with
  | zero => cases r <;> simp
  | succ a ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ,pow_succ (a+1+1), Nat.mul_succ, add_comm]
      apply Nat.add_le_add
      · exact (ih (r+1)).trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r))
      · exact (ih r).trans (Nat.pow_le_pow_left (by omega) r)
theorem exp_big (c b z : ℕ) : ∃ j ≥ z, c*j^b < 2^j := by
  induction b generalizing z with
  | zero =>
    refine ⟨c+z,by omega,?_⟩
    rw [pow_zero,mul_one]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self
  | succ b ih =>
    obtain ⟨j,hj,h⟩ := ih (z + b + 1)
    refine ⟨4*j,by omega,?_⟩
    rw [mul_pow,pow_succ j,show 4 = 2^2 by decide,← pow_mul]
    calc
      _ = (c*j^b)*j * 2^(2*(b+1)) := by ac_rfl
      _ < 2^j*2^j * 2^(2*(b+1)) := by
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_lt_of_le h Nat.lt_two_pow_self.le (by omega)) (Nat.pow_pos (by decide))
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
theorem majorant (k N m : ℕ) :
    ∃ c b : ℕ, ∀ j : ℕ, 0 < j → growth k N ((N+1)*(2*(m*j))) ≤ c * j^b := by
  let D := dimBound k N
  let u := (N+1)*(2*m)
  let d := (u+1)^D
  refine ⟨(k+D*d+1)^k,D*k,?_⟩
  intro j hj
  have sum : sauer ((N+1)*(2*(m*j))) D ≤ D * (d * j^D) := by
    rw [show (N+1)*(2*(m*j))=u*j by unfold u; ac_rfl]
    have ub (i : ℕ) (hi : i ∈ Finset.range D) : (u*j).choose i ≤ d*j^D := by
      have h := Finset.mem_range.mp hi
      apply (chooseBound (u*j) i).trans
      unfold d
      rw [← mul_pow]
      apply (Nat.pow_le_pow_left (show u*j+1 ≤ (u+1)*j by rw [Nat.succ_mul]; omega) i).trans
      exact Nat.pow_le_pow_right (by exact Nat.mul_pos (Nat.succ_pos _) hj) h.le
    simpa [sauer] using Finset.sum_le_card_nsmul _ _ _ ub
  unfold growth
  apply (chooseBound _ _).trans
  rw [pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  have h1 : 1 ≤ j^D := Nat.pow_pos hj
  have h2 := Nat.mul_le_mul_left k h1
  rw [Nat.add_mul (k+D*d) 1, Nat.add_mul k (D*d),Nat.mul_assoc D,one_mul]
  unfold D at *
  omega
end Net
theorem epsilonNet : EpsilonNet := by
  intro k N m hm
  obtain ⟨c,b,h⟩ := Net.majorant k N m
  obtain ⟨j,hj,hj'⟩ := Net.exp_big c b 1
  have pw : 2*m^m ≤ (m+1)^m := by
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc,mul_comm m 2,two_mul]
    exact lowerPow m m
  refine ⟨m*j,Nat.mul_pos hm hj,Net.enough _ _ _ _ ?_⟩
  have le := Nat.pow_le_pow_left pw j
  rw [mul_pow,← pow_mul,← pow_mul] at le
  rw [mul_comm]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (h j hj) hj')
    (Nat.pow_pos hm)) le
end Sampling
end GS
end
section
namespace GS
namespace Shadow
open SimpleGraph Sampling
variable {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}
inductive Plan (T : SimpleGraph W) : W → Set W → Prop
| point (x : W) : Plan T x {x}
| join {x y : W} {S U : Set W} (left : Plan T x S) (right : Plan T y U)
    (dis : Disjoint S U)
    (cross : ∀ u ∈ S, ∀ v ∈ U, T.Adj u v ↔ u = x ∧ v = y) :
    Plan T x (S ∪ U)
theorem root_mem {x : W} {S : Set W} (t : Plan T x S) : x ∈ S := by
  induction t with
  | point => exact rfl
  | join _ _ _ _ a _ => exact Or.inl a
theorem cut {x y : W} (ht : T.IsAcyclic) (h : T.Adj x y) :
    ∃ A : Set W, x ∈ A ∧ y ∉ A ∧ ∀ u ∈ A, ∀ v ∉ A, T.Adj u v ↔ u = x ∧ v = y := by
  let H := T.deleteEdges {s(x,y)}
  let A := {z | H.Reachable x z}
  have ax : x ∈ A := Reachable.rfl
  have ay : y ∉ A := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht h)
  refine ⟨A,ax,ay,?_⟩
  intro u hu v hv
  constructor
  · intro e
    have eq : s(u,v) = s(x,y) := by
      by_contra ne
      exact hv ((show H.Reachable x u from hu).trans
        (show H.Adj u v from deleteEdges_adj.mpr ⟨e,ne⟩).reachable)
    rcases Sym2.eq_iff.mp eq with a | a
    · exact a
    · exact (ay (a.1 ▸ hu)).elim
  · rintro ⟨rfl,rfl⟩
    exact h
theorem component [Finite W] (ht : T.IsAcyclic) (S : Set W) (x : W) (hx : x ∈ S) :
    ∃ A ⊆ S, Plan T x A ∧ ∀ u ∈ A, ∀ v ∈ S, T.Adj u v → v ∈ A := by
  classical
  by_cases a : ∃ y ∈ S, T.Adj x y
  · obtain ⟨y,hy,h⟩ := a
    obtain ⟨C,cx,cy,cc⟩ := cut ht h
    have sa : (S ∩ C).ncard < S.ncard := Set.ncard_lt_ncard
      ⟨Set.inter_subset_left, fun e => cy (e hy).2⟩
    have sb : (S \ C).ncard < S.ncard := Set.ncard_lt_ncard
      ⟨Set.sdiff_subset, fun e => (e hx).2 cx⟩
    obtain ⟨A,ha,pa,ea⟩ := component ht (S ∩ C) x ⟨hx,cx⟩
    obtain ⟨B,hb,pb,eb⟩ := component ht (S \ C) y ⟨hy,cy⟩
    refine ⟨A ∪ B,Set.union_subset (ha.trans Set.inter_subset_left)
      (hb.trans Set.sdiff_subset),Plan.join pa pb
      (Set.disjoint_left.mpr fun u ua ub => (hb ub).2 (ha ua).2)
      (fun u hu v hv => cc u (ha hu).2 v (hb hv).2),?_⟩
    rintro u (hu|hu) v hv e
    · by_cases cv : v ∈ C
      · exact Or.inl (ea u hu v ⟨hv,cv⟩ e)
      · exact Or.inr (((cc u (ha hu).2 v cv).mp e).2.symm ▸ root_mem pb)
    · by_cases cv : v ∈ C
      · exact Or.inl (((cc v cv u (hb hu).2).mp e.symm).1.symm ▸ root_mem pa)
      · exact Or.inr (eb u hu v ⟨hv,cv⟩ e)
  · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, .point x, ?_⟩
    rintro u (rfl : u = x) v hv e
    exact (a ⟨v,hv,e⟩).elim
termination_by S.ncard
theorem plan_all [Finite W] (ht : T.IsTree) (x : W) : Plan T x Set.univ := by
  obtain ⟨A,_,p,cl⟩ := component ht.isAcyclic Set.univ x trivial
  have aux {u v : W} (w : T.Walk u v) (hu : u ∈ A) : v ∈ A := by
    induction w with
    | nil => exact hu
    | cons h _ ih => exact ih (cl _ hu _ trivial h)
  have eq : A = Set.univ := Set.eq_univ_of_forall fun y =>
    (ht.connected x y).elim fun w => aux w (root_mem p)
  exact eq ▸ p
structure CopyOn (T : SimpleGraph W) (G : SimpleGraph V) (S : Set W) (f : W → V) : Prop where
  inj : Set.InjOn f S
  adj : ∀ u ∈ S, ∀ v ∈ S, G.Adj (f u) (f v) ↔ T.Adj u v
def Far (G : SimpleGraph V) (E : Set V) (x : V) := ∀ y ∈ E, ¬ Near G y x
theorem glue {S U : Set W} {x y : W} {f g : W → V}
    (ha : CopyOn T G S f) (hb : CopyOn T G U g)
    (dis : Disjoint S U) (cross : ∀ u ∈ S, ∀ v ∈ U, T.Adj u v ↔ u = x ∧ v = y)
    (edge : G.Adj (f x) (g y))
    (miss : ∀ u ∈ S, ∀ v ∈ U, u ≠ x ∨ v ≠ y → ¬ Near G (f u) (g v)) :
    ∃ j, CopyOn T G (S ∪ U) j ∧ Set.EqOn j f S ∧ Set.EqOn j g U := by
  classical
  let j := fun u => if u ∈ S then f u else g u
  have a : Set.EqOn j f S := fun _ hu => if_pos hu
  have b : Set.EqOn j g U := fun _ hu => if_neg (Set.disjoint_right.mp dis hu)
  have c (u) (hu : u ∈ S) (v) (hv : v ∈ U) :
      j u ≠ j v ∧ (G.Adj (j u) (j v) ↔ T.Adj u v) := by
    rw [a hu,b hv,cross u hu v hv]
    by_cases h : u = x ∧ v = y
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨edge.ne,iff_of_true edge ⟨rfl,rfl⟩⟩
    have m := miss u hu v hv (by tauto)
    exact ⟨fun e => m (Or.inl e),iff_of_false (fun e => m (Or.inr e)) h⟩
  refine ⟨j,⟨?_,?_⟩,a,b⟩
  · rintro u (hu|hu) v (hv|hv) e
    · rw [a hu,a hv] at e; exact ha.inj hu hv e
    · exact ((c u hu v hv).1 e).elim
    · exact ((c v hv u hu).1 e.symm).elim
    · rw [b hu,b hv] at e; exact hb.inj hu hv e
  · rintro u (hu|hu) v (hv|hv)
    · rw [a hu,a hv]; exact ha.adj u hu v hv
    · exact (c u hu v hv).2
    · rw [G.adj_comm,T.adj_comm]; exact (c v hv u hu).2
    · rw [b hu,b hv]; exact hb.adj u hu v hv
theorem singletonCopy (T : SimpleGraph W) (G : SimpleGraph V) (x : W) (p : V) :
    CopyOn T G {x} (fun _ => p) := by
  constructor
  · exact fun _ h _ h' _ => (show _ = x from h).trans (show _ = x from h').symm
  · rintro _ (rfl : _ = x) _ (rfl : _ = _); simp
theorem assemble [Finite W] [Finite V] {y : W} {U : Set W} (t : Plan T y U)
    (q : V) (good : V → Prop) (E : Set V) (N : ℕ) (room : E.ncard + U.ncard ≤ N)
    (put : ∀ z B, Plan T z B → B.ncard < U.ncard →
      ∀ D : Set V, D.ncard ≤ N → (∀ v ∈ D, good v) →
      ∃ g, CopyOn T G B g ∧ G.Adj q (g z) ∧
        (∀ v ∈ B, good (g v) ∧ Far G D (g v)) ∧
        ∀ v ∈ B, v ≠ z → ¬ Near G q (g v))
    (ge : ∀ v ∈ E, good v) :
    ∃ f, CopyOn T G U f ∧ f y = q ∧ ∀ v ∈ U, v ≠ y → good (f v) ∧ Far G E (f v) := by
  classical
  induction t with
  | point y => exact ⟨_,singletonCopy T G y q,rfl,fun _ h ne => (ne h).elim⟩
  | @join y z A B ta tb dis cross ih _ =>
    have ca := Set.ncard_lt_ncard (show A ⊂ A ∪ B from
      ⟨Set.subset_union_left,fun he => Set.disjoint_left.mp dis
        (he (Or.inr (root_mem tb))) (root_mem tb)⟩)
    have cb := Set.ncard_lt_ncard (show B ⊂ A ∪ B from
      ⟨Set.subset_union_right,fun he => Set.disjoint_left.mp dis
        (root_mem ta) (he (Or.inl (root_mem ta)))⟩)
    obtain ⟨f,hf,eq,hg⟩ := ih (by omega) (fun z B t h => put z B t (h.trans ca))
    let D := E ∪ f '' (A \ {y})
    have dn : D.ncard ≤ N := by
      have hd : (f '' (A \ {y})).ncard ≤ A.ncard :=
        (Set.ncard_image_le (s := A \ {y}) (f := f)).trans (Set.ncard_le_ncard Set.sdiff_subset)
      exact (Set.ncard_union_le _ _).trans (by omega)
    have gd : ∀ v ∈ D, good v := by
      rintro v (h|⟨u,hu,rfl⟩)
      · exact ge v h
      · exact (hg u hu.1 hu.2).1
    obtain ⟨g,hg',edge,safe,away⟩ := put z B tb cb D dn gd
    have miss : ∀ u ∈ A, ∀ v ∈ B, u ≠ y ∨ v ≠ z → ¬ Near G (f u) (g v) := by
      intro u hu v hv h
      by_cases he : u = y
      · rw [he,eq]; exact away v hv (h.resolve_left (not_not.mpr he))
      exact (safe v hv).2 _ (Or.inr ⟨u,⟨hu,he⟩,rfl⟩)
    obtain ⟨j,hj,ja,jb⟩ := glue hf hg' dis cross (by rw [eq]; exact edge) miss
    refine ⟨j,hj,(ja (root_mem ta)).trans eq,?_⟩
    rintro v (hv|hv) ne
    · rw [ja hv]; exact hg v hv ne
    · rw [jb hv]; exact ⟨(safe v hv).1,fun a ha => (safe v hv).2 a (Or.inl ha)⟩
structure Pair (G : SimpleGraph V) where
  C : Set V
  D : Set V
  mu : Set V → Set V → ℕ
  empty : ∀ Z, mu ∅ Z = 0
  empty' : ∀ Q, mu Q ∅ = 0
  mono : ∀ {Q Q' Z Z'}, Q ⊆ Q' → Z ⊆ Z' → mu Q Z ≤ mu Q' Z'
  sub : ∀ Q A B, mu Q (A ∪ B) ≤ mu Q A + mu Q B
  sub' : ∀ A B Z, mu (A ∪ B) Z ≤ mu A Z + mu B Z
  sep : Disjoint C D
  indep : G.IsIndepSet C
def Pair.trim (p : Pair G) (Q Z : Set V) (hq : Q ⊆ p.C) (hz : Z ⊆ p.D) : Pair G :=
  { p with
    C := Q
    D := Z
    sep := p.sep.mono hq hz
    indep := G.isIndepSet_iff.mpr ((G.isIndepSet_iff.mp p.indep).mono hq) }
def Pair.total (p : Pair G) := p.mu p.C p.D
def Pair.atRow (p : Pair G) (x : V) := p.C ∩ G.neighborSet x
def Pair.value (p : Pair G) (x : V) := p.mu (p.atRow x) p.D
structure World (G : SimpleGraph V) (a : ℕ) where
  ok : Pair G → Prop
  trim : ∀ p, ok p → ∀ Q Z hq hz, ok (p.trim Q Z hq hz)
  point : ∀ p, ok p → ∀ x ∈ p.C, p.mu {x} p.D ≤ a
  cost : ∀ p, ok p → ∀ F : Set V, p.mu p.C {y | y ∈ p.D ∧ ¬ Far G F y} ≤ F.ncard * a
structure System (T : SimpleGraph W) (a : ℕ) where
  I : Type
  g : I → Graph
  free : ∀ i, ¬ T ⊴ (g i).G
  w : ∀ i, World (g i).G a
  large : ∀ m, ∃ i p, (w i).ok p ∧ m < p.total
  second : ∀ b m : ℕ, ∃ n : ℕ, ∀ i p, (w i).ok p → n < p.total →
    ∀ F : Set (g i).V, F.ncard ≤ b →
      ∃ q, (w i).ok q ∧ m < q.total ∧ q.D ⊆ p.D ∧
        (∀ y ∈ q.C, y ∉ p.C ∧ Far (g i).G F y) ∧
        (∀ Z ⊆ q.D, q.mu q.C Z ≤ p.mu p.C Z)
variable {a : ℕ}
def Conclusion (L : System T a) : Prop :=
  ∃ b, ∀ m, ∃ i p, (L.w i).ok p ∧ m < p.total ∧ ∀ x ∈ p.D, p.value x ≤ b
theorem light (L : System T a) (bad : ¬ Conclusion L) (b : ℕ) :
    ∃ m, ∀ i p, (L.w i).ok p →
      p.mu p.C {x | x ∈ p.D ∧ p.value x ≤ b} ≤ m := by
  classical
  unfold Conclusion at bad
  push Not at bad
  obtain ⟨m,hm⟩ := bad b
  refine ⟨m,?_⟩
  intro i p hp
  let Z := {x | x ∈ p.D ∧ p.value x ≤ b}
  have hz : Z ⊆ p.D := fun _ h => h.1
  by_contra! h
  obtain ⟨x,hx,e⟩ := hm i _ ((L.w i).trim p hp p.C Z (Set.Subset.refl _) hz) h
  exact e.not_ge ((p.mono (Set.Subset.refl _) hz).trans hx.2)
theorem doubleRows (L : System T a) (bad : ¬ Conclusion L) (b m : ℕ) :
    ∃ n, ∀ i p, (L.w i).ok p → n < p.total → ∀ F : Set (L.g i).V, F.ncard ≤ b →
      ∃ x P Q, (L.w i).ok P ∧ (L.w i).ok Q ∧ m < P.total ∧ m < Q.total ∧
        Far (L.g i).G F x ∧ P.C ⊆ p.C ∧
        (∀ u ∈ P.C, (L.g i).G.Adj x u) ∧
        (∀ v ∈ Q.C, (L.g i).G.Adj x v ∧ v ∉ p.C ∧ Far (L.g i).G F v) := by
  classical
  obtain ⟨t,ht⟩ := light L bad m
  obtain ⟨n,hn⟩ := L.second b (t+t+b*a)
  refine ⟨n,?_⟩
  intro i p hp size F hf
  obtain ⟨q,hq,large,sub,sep,dom⟩ := hn i p hp size F hf
  have ex : ∃ x ∈ q.D, Far (L.g i).G F x ∧ m < p.value x ∧ m < q.value x := by
    let A := {x | x ∈ q.D ∧ p.value x ≤ m}
    let B := {x | x ∈ q.D ∧ q.value x ≤ m}
    let R := {x | x ∈ q.D ∧ ¬ Far (L.g i).G F x}
    have ca : q.mu q.C A ≤ t := (dom A fun _ h => h.1).trans
      ((p.mono (Set.Subset.refl _) (show A ⊆ {x | x ∈ p.D ∧ p.value x ≤ m} from
        fun _ h => ⟨sub h.1,h.2⟩)).trans (ht i p hp))
    have cb : q.mu q.C B ≤ t := ht i q hq
    have cr : q.mu q.C R ≤ b*a := ((L.w i).cost q hq F).trans (Nat.mul_le_mul_right _ hf)
    by_contra! no
    have cover : q.D ⊆ (A ∪ B) ∪ R := by
      intro x hx
      by_cases h : Far (L.g i).G F x
      · by_cases h' : m < p.value x
        · exact Or.inl (Or.inr ⟨hx,no x hx h h'⟩)
        · exact Or.inl (Or.inl ⟨hx,le_of_not_gt h'⟩)
      · exact Or.inr ⟨hx,h⟩
    exact large.not_ge ((q.mono (Set.Subset.refl _) cover).trans ((q.sub _ _ _).trans
      (Nat.add_le_add ((q.sub _ _ _).trans (Nat.add_le_add ca cb)) cr)))
  obtain ⟨x,_,xf,xp,xq⟩ := ex
  exact ⟨x,_,_,(L.w i).trim p hp (p.atRow x) p.D Set.inter_subset_left (Set.Subset.refl _),
    (L.w i).trim q hq (q.atRow x) q.D Set.inter_subset_left (Set.Subset.refl _),
    xp,xq,xf,Set.inter_subset_left,fun _ h => h.2,fun v h => ⟨h.2,sep v h.1⟩⟩
def Samples [Finite W] (L : System T a) (l : ℕ) : Prop :=
  ∀ i p, (L.w i).ok p → 0 < p.total →
    ∀ C : Finset (L.g i).V, ↑C = p.C →
    Sampler (L.g i).G C (fun S => p.mu S p.D) (Nat.card W) (4*(Nat.card W+1)) l
theorem near_symm {x y : V} (h : Near G x y) : Near G y x := h.imp Eq.symm Adj.symm
theorem mass_sub (C : Finset V) (π : V → ℕ) {S U : Set V} (sub : S ⊆ U) :
    mass C π S ≤ mass C π U := by
  classical
  apply Finset.sum_le_sum_of_subset
  intro x hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,sub (Finset.mem_filter.mp hx).2⟩
theorem mass_union (C : Finset V) (π : V → ℕ) (S U : Set V) :
    mass C π (S ∪ U) ≤ mass C π S + mass C π U := by
  classical
  unfold mass
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> simp_all
theorem mass_avoid [Finite V] (G : SimpleGraph V) (C : Finset V) (π : V → ℕ)
    (n : ℕ) (E : Set V)
    (thin : ∀ x ∈ E, n * mass C π {v | Near G x v} < mass C π Set.univ) :
    n * mass C π {v | ¬ Far G E v} ≤ E.ncard * mass C π Set.univ := by
  classical
  have hfin := Set.toFinite E
  induction E, hfin using Set.Finite.induction_on with
  | empty => simp [Far,mass]
  | @insert x E hx _ ih =>
    rw [Set.ncard_insert_of_notMem hx, Nat.succ_mul]
    have su : {v | ¬ Far G (insert x E) v} ⊆ {v | ¬ Far G E v} ∪ {v | Near G x v} := by
      intro v h
      exact or_iff_not_imp_right.mpr fun hn he => h (by
        rintro y (rfl | hy)
        · exact hn
        · exact he y hy)
    refine (Nat.mul_le_mul_left _ ((mass_sub _ _ su).trans (mass_union _ _ _ _))).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (ih fun y hy => thin y (Or.inr hy)) (thin x (Or.inl rfl)).le
theorem robust [Finite W] (L : System T a) {l : ℕ} (sam : Samples L l)
    (i : L.I) (p : Pair (L.g i).G) (hp : (L.w i).ok p)
    (m : ℕ) (big : (2*l)*(m+a) < p.total) :
    ∃ D : Set (L.g i).V, D.ncard ≤ l ∧
      ∃ good : (L.g i).V → Prop, (∀ v ∈ p.C, good v) ∧
        (∀ v, Far (L.g i).G D v → good v) ∧
        ∀ u, ∃ side : Prop, ∀ E : Set (L.g i).V, E.ncard ≤ Nat.card W →
          (∀ v ∈ E, good v) → ∃ A ⊆ p.C, m < p.mu A p.D ∧
            ∀ v ∈ A, Far (L.g i).G E v ∧ (Near (L.g i).G u v ↔ side) := by
  classical
  let G := (L.g i).G
  let C := (Set.toFinite p.C).toFinset
  have ec : (C : Set (L.g i).V) = p.C := Set.Finite.coe_toFinset _
  obtain ⟨π,pos,high,D,hd,cover⟩ := sam i p hp (Nat.zero_lt_of_lt big) C ec
  rw [ec] at high
  let N := Nat.card W
  let n := 4*(N+1)
  let M := mass C π Set.univ
  let good := fun v => n * mass C π {x | Near G v x} < M
  refine ⟨D,by simpa using hd,good,?_,?_,?_⟩
  · intro v hv
    by_contra hn
    have hh := high {v} ∅ (by simp)
    have eq : region G {v} ∅ = {x | Near G v x} := by ext; simp [region]
    rw [eq] at hh
    have sub : p.C ∩ {x | Near G v x} ⊆ {v} := by
      rintro y ⟨hy,h⟩
      exact (near_indep (G := G) (C := C) (by rw [ec];exact p.indep)
        (by exact_mod_cast (show v ∈ (C : Set _) by rw [ec]; exact hv))
        (by exact_mod_cast (show y ∈ (C : Set _) by rw [ec]; exact hy)) h).symm
    have le := (p.mono sub (Set.Subset.refl p.D)).trans ((L.w i).point p hp v hv)
    exact big.not_ge ((hh (le_of_not_gt hn)).le.trans
      (Nat.mul_le_mul_left _ (le.trans (Nat.le_add_left _ _))))
  · intro v hv
    by_contra hn
    obtain ⟨x,hx,h⟩ := cover v (le_of_not_gt hn)
    exact hv x hx (near_symm h)
  · intro u
    have part : ∃ s : Prop, M ≤ 2 * mass C π {v | Near G u v ↔ s} := by
      have sub : (Set.univ : Set (L.g i).V) ⊆
          {v | Near G u v ↔ True} ∪ {v | Near G u v ↔ False} := by
        intro v _; simp; tauto
      have le : M ≤ _ := (mass_sub C π sub).trans (mass_union _ _ _ _)
      by_cases h : M ≤ 2 * mass C π {v | Near G u v ↔ True}
      · exact ⟨True,h⟩
      exact ⟨False,by omega⟩
    obtain ⟨s,hs⟩ := part
    refine ⟨s,?_⟩
    intro E he hg
    let R := {v | Far G E v ∧ (Near G u v ↔ s)}
    have heavy : M ≤ n * mass C π R := by
      have sub : {v | Near G u v ↔ s} ⊆ R ∪ {v | ¬ Far G E v} :=
        fun v hv => or_iff_not_imp_right.mpr fun h => ⟨not_not.mp h,hv⟩
      have le := Nat.mul_le_mul_left n ((mass_sub C π sub).trans (mass_union _ _ _ _))
      rw [Nat.mul_add] at le
      have err : n * mass C π {v | ¬ Far G E v} ≤ N*M :=
        (mass_avoid G C π n E hg).trans (Nat.mul_le_mul_right _ he)
      have mul := Nat.mul_le_mul_left n hs
      rw [← Nat.mul_assoc n 2, Nat.mul_comm n 2, Nat.mul_assoc 2 n] at mul
      have eq : n*M = 4*(N*M+M) := by unfold n; rw [Nat.mul_assoc 4, Nat.succ_mul N]
      omega
    have rep : ∃ P Q : Finset (L.g i).V, P.card + Q.card ≤ N+1 ∧ region G P Q = R := by
      let A := (Set.toFinite E).toFinset
      have ca : A.card ≤ N := by simpa [A,Set.ncard_eq_toFinset_card E (Set.toFinite E)] using he
      by_cases h : s
      · exact ⟨{u},A,by simp; omega,by ext; simp [region,R,Far,A,h,and_comm]⟩
      refine ⟨∅,insert u A,by simp; exact (Finset.card_insert_le _ _).trans (by omega),?_⟩
      ext; simp [region,R,Far,A,h,and_comm]
    obtain ⟨P,Q,hcard,eq⟩ := rep
    have bound := high P Q hcard
    rw [eq] at bound
    refine ⟨p.C ∩ R,Set.inter_subset_left,?_,fun _ h => h.2⟩
    exact lt_of_not_ge fun h => big.not_ge ((bound heavy).le.trans
      (Nat.mul_le_mul_left _ (h.trans (Nat.le_add_right _ _))))
def Force (L : System T a) (n b m : ℕ) : Prop :=
  ∀ x S, Plan T x S → S.ncard ≤ n → ∀ i p, (L.w i).ok p → m < p.total →
    ∀ F : Set (L.g i).V, F.ncard ≤ b → ∃ f, CopyOn T (L.g i).G S f ∧ f x ∈ p.C ∧
      ∀ v ∈ S, v ≠ x → Far (L.g i).G F (f v)
theorem force [Finite W] (L : System T a) (bad : ¬ Conclusion L)
    {l : ℕ} (sam : Samples L l) (n b : ℕ) : ∃ m, Force L n b m := by
  classical
  induction n generalizing b with
  | zero =>
    refine ⟨0,?_⟩
    intro x S tree size
    exact (((Set.ncard_pos (Set.toFinite _)).mpr ⟨x,root_mem tree⟩).not_ge size).elim
  | succ n ih =>
    let N := Nat.card W
    obtain ⟨m,hm⟩ := ih (b+l+1+N+1)
    obtain ⟨t,ht⟩ := doubleRows L bad b (max m (2*l*(m+a)))
    refine ⟨t,?_⟩
    intro x S tree size i p hp total F hf
    cases tree with
    | point x =>
      have ne : p.C.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
        intro he
        unfold Pair.total at total
        rw [he,p.empty] at total
        omega)
      obtain ⟨u,hu⟩ := ne
      exact ⟨_,singletonCopy T _ x u,hu,fun v hv h => (h hv).elim⟩
    | @join x y A B ta tb dis cross =>
      have sz := Set.ncard_union_eq dis
      have na : 0 < A.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,root_mem ta⟩
      have nb : 0 < B.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y,root_mem tb⟩
      have bound : (A ∪ B).ncard ≤ N := Set.ncard_le_card _
      obtain ⟨q,P,Q,okP,okQ,sp,sq,qf,sub,ap,aq⟩ := ht i p hp total F hf
      obtain ⟨D,hd,good,gq,gd,split⟩ := robust L sam i Q okQ m
        (lt_of_le_of_lt (le_max_right _ _) sq)
      let G := (L.g i).G
      let U := insert q (F ∪ D)
      have cu : U.ncard ≤ b+l+1 := (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans (Nat.add_le_add hf hd)) _)
      obtain ⟨f,cf,fx,away⟩ := hm x A ta (by omega) i P okP
        (lt_of_le_of_lt (le_max_left _ _) sp) U (by omega)
      let E := f '' (A \ {x})
      have ce : E.ncard ≤ A.ncard := (Set.ncard_image_le (s := A \ {x}) (f := f)).trans
        (Set.ncard_le_ncard Set.sdiff_subset)
      have farE : ∀ v ∈ E, Far G U v := by
        rintro v ⟨u,hu,rfl⟩
        exact away u hu.1 hu.2
      have safeE : ∀ v ∈ E, good v :=
        fun v hv => gd v fun w hw => farE v hv w (Or.inr (Or.inr hw))
      obtain ⟨side,rich⟩ := split (f x)
      have pick (z : W) (R : Set W) (tr : Plan T z R) (cr : R.ncard ≤ n)
          (J : Set (L.g i).V) (cj : J.ncard ≤ N) (gj : ∀ v ∈ J, good v) :
          ∃ g, CopyOn T G R g ∧ G.Adj q (g z) ∧ (G.Adj (f x) (g z) ↔ side) ∧
            f x ≠ g z ∧
            (∀ v ∈ R, good (g v) ∧ Far G F (g v) ∧ Far G J (g v)) ∧
            ∀ v ∈ R, v ≠ z → ¬ Near G q (g v) ∧ ¬ Near G (f x) (g v) := by
        obtain ⟨H,hs,hbig,hr⟩ := rich J cj gj
        let Z := insert (f x) (U ∪ J)
        have cz : Z.ncard ≤ b+l+1+N+1 := (Set.ncard_insert_le _ _).trans
          (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans (Nat.add_le_add cu cj)) _)
        obtain ⟨g,cg,hz,hg⟩ := hm z R tr cr i _
          ((L.w i).trim Q okQ H Q.D hs (Set.Subset.refl _)) hbig Z cz
        have mz := aq _ (hs hz)
        have ne : f x ≠ g z := fun e => mz.2.1 (e ▸ sub fx)
        have test := (hr _ hz).2
        refine ⟨g,cg,mz.1,⟨fun e => test.mp (Or.inr e),
          fun h => (test.mpr h).resolve_left ne⟩,ne,?_,?_⟩
        · intro v hv
          by_cases e : v = z
          · subst v; exact ⟨gq _ (hs hz),mz.2.2,(hr _ hz).1⟩
          have saf := hg v hv e
          exact ⟨gd _ (fun u hu => saf u (Or.inr (Or.inl (Or.inr (Or.inr hu))))),
            fun u hu => saf u (Or.inr (Or.inl (Or.inr (Or.inl hu)))),
            fun u hu => saf u (Or.inr (Or.inr hu))⟩
        · intro v hv ne'
          exact ⟨hg v hv ne' q (Or.inr (Or.inl (Or.inl rfl))),
            hg v hv ne' (f x) (Or.inl rfl)⟩
      have graft : ∃ g, CopyOn T G B g ∧ G.Adj (f x) (g y) ∧
          (∀ v ∈ B, Far G F (g v) ∧ Far G E (g v)) ∧
          ∀ v ∈ B, v ≠ y → ¬ Near G (f x) (g v) := by
        by_cases hs : side
        · obtain ⟨g,cg,_,test,_,hg,extra⟩ := pick y B tb (by omega) E (by omega) safeE
          exact ⟨g,cg,test.mpr hs,fun v hv => (hg v hv).2,fun v hv ne => (extra v hv ne).2⟩
        · let ok := fun v => good v ∧ Far G F v ∧ ¬ Near G (f x) v
          have make : ∀ z R, Plan T z R → R.ncard < B.ncard →
              ∀ J : Set (L.g i).V, J.ncard ≤ N → (∀ v ∈ J, ok v ∨ v ∈ E) →
              ∃ g, CopyOn T G R g ∧ G.Adj q (g z) ∧
              (∀ v ∈ R, (ok (g v) ∨ g v ∈ E) ∧ Far G J (g v)) ∧
              ∀ v ∈ R, v ≠ z → ¬ Near G q (g v) := by
            intro z R tr cr J cj gj
            obtain ⟨g,cg,e,test,ne,hg,extra⟩ := pick z R tr (by omega) J cj
              (fun v hv => (gj v hv).elim And.left (safeE v))
            refine ⟨g,cg,e,?_,fun v hv nv => (extra v hv nv).1⟩
            intro v hv
            obtain ⟨gv,fv,jv⟩ := hg v hv
            refine ⟨Or.inl ⟨gv,fv,?_⟩,jv⟩
            by_cases eq : v = z
            · subst v; exact fun e => hs (test.mp (e.resolve_left ne))
            exact (extra v hv eq).2
          obtain ⟨g,cg,gy,hg⟩ := assemble tb q (fun v => ok v ∨ v ∈ E) E N
            (by omega) make (fun _ h => Or.inr h)
          have clean (v) (hv : v ∈ B) (nv : v ≠ y) : ok (g v) :=
            (hg v hv nv).1.resolve_right fun he => (hg v hv nv).2 _ he (Or.inl rfl)
          refine ⟨g,cg,by rw [gy]; exact (ap _ fx).symm,?_,fun v hv nv => (clean v hv nv).2.2⟩
          intro v hv
          by_cases eq : v = y
          · rw [eq,gy]
            exact ⟨qf,fun u hu h => farE u hu q (Or.inl rfl) (near_symm h)⟩
          exact ⟨(clean v hv eq).2.1,(hg v hv eq).2⟩
      obtain ⟨g,cg,edge,safe,extra⟩ := graft
      have miss : ∀ u ∈ A, ∀ v ∈ B, u ≠ x ∨ v ≠ y → ¬ Near G (f u) (g v) := by
        intro u hu v hv h
        by_cases e : u = x
        · rw [e]; exact extra v hv (h.resolve_left (not_not.mpr e))
        exact (safe v hv).2 _ ⟨u,⟨hu,e⟩,rfl⟩
      obtain ⟨j,cj,ja,jb⟩ := glue cf cg dis cross edge miss
      refine ⟨j,cj,by rw [ja (root_mem ta)]; exact sub fx,?_⟩
      rintro v (hv|hv) ne
      · rw [ja hv]; exact fun w hw => away v hv ne w (Or.inr (Or.inl hw))
      · rw [jb hv]; exact (safe v hv).1
theorem lemma6 [Finite W] (ht : T.IsTree) (L : System T a) (k : ℕ)
    (clique : ∀ i, (L.g i).G.cliqueNum ≤ k) (net : EpsilonNet) : Conclusion L := by
  classical
  let := Fintype.ofFinite W
  obtain ⟨l,_,hs⟩ := lemma19 ht k (4*(Nat.card W+1)) (by omega) net
  have sam : Samples L l := by
    intro i p hp pos C eq
    have result := hs (L.g i).G (L.free i) (clique i) C (fun S => p.mu S p.D)
      (p.empty _) (fun _ _ h => p.mono h (Set.Subset.refl _)) (fun _ _ => p.sub' _ _ _)
      (by rw [eq]; exact pos)
    rw [Nat.card_eq_fintype_card] at result ⊢
    exact result
  by_contra bad
  obtain ⟨m,hm⟩ := force L bad sam (Nat.card W) 0
  obtain ⟨i,p,hp,large⟩ := L.large m
  obtain ⟨x⟩ := ht.connected.nonempty
  obtain ⟨f,hf,_,_⟩ := hm x _ (plan_all ht x) (Set.ncard_le_card _) i p hp large ∅ (by simp)
  exact L.free i ⟨⟨⟨f,fun _ _ e => hf.inj trivial trivial e⟩,fun {u v} => hf.adj u trivial v trivial⟩⟩
end Shadow
end GS
end
section
namespace GS
namespace Layer
open SimpleGraph Shadow Sampling
variable {W A : Type} {T : SimpleGraph W} {F : Graph → Prop} {k : ℕ} {β : ℕ → ℕ} {g : Graph} {r m : ℕ}
def hit (G : SimpleGraph A) (C D : Set A) := {x | x ∈ D ∧ ∃ y ∈ C, G.Adj x y}
def col (p : Blocks g r) (i : Fin r) := {y | ∃ b, y = p.pos (b,i)}
def shadow (G : SimpleGraph A) (C X : Set A) (x : A) := hit G (C ∩ G.neighborSet x) X
structure Ready (L : g.V → Finset A) (m : ℕ) (U : Set g.V)
    (J : Finset (Fin r)) (b : ℕ) (p : Blocks g r) : Prop where
  bricks : ∃ S, Bricks p L m S ∧ ∀ i, S i ⊆ U
  rows : p.X ⊆ U
  cnt : ∀ D, p.ρ D = D.ncard
  touch : ∀ x ∈ p.X, (p.support x).Nonempty
  low : ∀ i ∈ J, ∀ x ∈ p.X, χ g.G (shadow g.G (col p i) p.X x) ≤ b
theorem extendReady {L : g.V → Finset A} {U U' : Set g.V}
    {J : Finset (Fin r)} {b b' : ℕ} {p : Blocks g r}
    (hp : Ready L m U J b p) (hu : U ⊆ U') (hb : b ≤ b') :
    Ready L m U' J b' p := by
  obtain ⟨S,br,inc⟩ := hp.bricks
  exact ⟨⟨S,br,fun i => (inc i).trans hu⟩,hp.rows.trans hu,hp.cnt,hp.touch,
    fun i hi x hx => (hp.low i hi x hx).trans hb⟩
theorem restrictReady {L : g.V → Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready L m U J b p)
    (D : Set p.B) (Y : Set g.V) (sub : Y ⊆ p.X)
    {s : ℕ} (f : Fin s ↪ Fin r)
    (preserve : ∀ x ∈ Y, ∀ j ∈ D ∩ p.support x, ∃ i, g.G.Adj x (p.pos (j,f i)))
    (touch : ∀ x ∈ Y, ∃ j ∈ D, j ∈ p.support x) :
    ∃ q : Blocks g s, q.X = Y ∧ Ready L m U ∅ 0 q ∧
      ∀ i, col q i = {y | ∃ j ∈ D, y = p.pos (j,f i)} := by
  classical
  let := p.fin
  obtain ⟨S,br,inc⟩ := hp.bricks
  let pos : D × Fin s ↪ g.V :=
    ⟨fun z => p.pos (z.1.val,f z.2),fun _ _ e =>
      Prod.ext (Subtype.ext (congrArg Prod.fst (p.pos.injective e)))
        (f.injective (congrArg Prod.snd (p.pos.injective e)))⟩
  let q : Blocks g s :=
    ⟨Y,D,inferInstance,pos,fun _ he => p.outside _ (sub he),
      fun i x y => p.independent (f i) x y, Set.ncard,
      fun _ _ h => Set.ncard_le_ncard h, Set.ncard_union_le, fun _ => le_rfl⟩
  have bq : Bricks q L m (fun j => S j.val) :=
    ⟨fun j i => br.position _ _, fun j x hx => br.outside _ _ (sub hx),
      fun x hx j y hy e => preserve x hx _ ⟨j.property,br.marked x (sub hx) _ y hy e⟩,
      fun j l ne => br.apart j.val l.val (fun e => ne (Subtype.ext e)),fun j => br.opposite _⟩
  refine ⟨q,rfl,⟨⟨_,bq,fun j => inc j.val⟩,sub.trans hp.rows,fun _ => rfl,?_,by simp⟩,?_⟩
  · intro x hx
    obtain ⟨j,hj,hxj⟩ := touch x hx
    exact ⟨(⟨j,hj⟩ : D),preserve x hx _ ⟨hj,hxj⟩⟩
  · intro i
    ext y
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨j.val,j.property,rfl⟩
    · rintro ⟨j,hj,rfl⟩; exact ⟨(⟨j,hj⟩ : D),rfl⟩
theorem smallPositions {L : g.V → Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready L m U J b p)
    (i : Fin r) (D : Set p.B) :
    ∃ q : Blocks g (r-1), q.X = p.rows D \ p.rowsAt D i ∧ Ready L m U ∅ 0 q := by
  classical
  let H := Finset.univ.erase i
  let e := Fintype.equivFinOfCardEq (α := H) (n:=r-1) (by simp [H])
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let Y := p.rows D \ p.rowsAt D i
  have keep (x) (hx : x ∈ Y) (j) (hj : j ∈ D ∩ p.support x) :
      ∃ v, g.G.Adj x (p.pos (j,f v)) := by
    obtain ⟨v,hv⟩ := hj.2
    have hv' : v ∈ H := Finset.mem_erase.mpr ⟨fun he => hx.2 ⟨hx.1.1,j,hj.1,he ▸ hv⟩,
      Finset.mem_univ _⟩
    refine ⟨e ⟨v,hv'⟩,?_⟩
    change g.G.Adj x (p.pos (j,(e.symm (e ⟨v,hv'⟩)).val))
    rwa [e.symm_apply_apply]
  obtain ⟨q,eq,ok,_⟩ := restrictReady hp D Y (fun _ h => h.1.1) f keep (fun _ h => h.1.2)
  exact ⟨q,eq,ok⟩
structure Zone (g : ℕ → Graph) where
  i : ℕ
  U : Set (g i).V
namespace Zone
variable {g : ℕ → Graph}
instance : Preorder (Zone g) where
  le x y := ∃ e : x.i = y.i, ∀ v ∈ x.U, e ▸ v ∈ y.U
  le_refl x := ⟨rfl,fun _ h => h⟩
  le_trans := by
    rintro ⟨i,U⟩ ⟨j,Y⟩ ⟨k,Z⟩ ⟨e,h⟩ ⟨e',h'⟩
    dsimp at e e'
    subst j k
    exact ⟨rfl,fun v hv => h' _ (h _ hv)⟩
noncomputable def size (x : Zone g) := χ (g x.i).G x.U
theorem smaller (x : Zone g) (D : Set (g x.i).V) (hd : D ⊆ x.U) :
    (⟨x.i,D⟩ : Zone g) ≤ x := ⟨rfl,fun _ h => hd h⟩
variable {A : ℕ → Type} (L : ∀ i, (g i).V → Finset (A i)) (m : ℕ)
noncomputable def out (J : Finset (Fin r)) (x : Zone g) (b : ℕ) :=
  sSup {n : ℕ | ∃ p : Blocks (g x.i) r, Ready (L x.i) m x.U J b p ∧
    n = χ (g x.i).G p.X}
theorem exceeds {J : Finset (Fin r)} {x : Zone g} {n b : ℕ} :
    n < out L m J x b ↔ ∃ p : Blocks (g x.i) r, Ready (L x.i) m x.U J b p ∧
      n < χ (g x.i).G p.X := by
  unfold out
  constructor
  · intro h; by_contra! bad
    apply h.not_ge; apply csSup_le'; rintro _ ⟨p,hp,rfl⟩; exact bad p hp
  · rintro ⟨p,hp,h⟩
    apply lt_of_lt_of_le h
    refine le_csSup (s := {n : ℕ | ∃ p : Blocks (g x.i) r, Ready (L x.i) m x.U J b p ∧ n = χ (g x.i).G p.X}) ?_ ⟨p,hp,rfl⟩
    refine ⟨x.size,?_⟩
    rintro _ ⟨q,hq,rfl⟩; exact chi_mono _ hq.rows
theorem out_mono (J : Finset (Fin r)) {x y : Zone g} (h : x ≤ y) (b : ℕ) :
    out L m J x b ≤ out L m J y b := by
  rcases x with ⟨i,U⟩
  rcases y with ⟨j,Y⟩
  rcases h with ⟨e,he⟩
  change i = j at e
  subst j
  by_contra! bad
  obtain ⟨p,hp,gt⟩ := (exceeds L m).mp bad
  exact (lt_irrefl _ ((exceeds L m (x:=⟨i,Y⟩) (J:=J) (b:=b)).mpr ⟨p,extendReady hp (U' := Y) (fun _ h => he _ h) le_rfl,gt⟩))
def Attain (r : ℕ) : Prop :=
  ∃ S : Set (Zone g), LargeClosed size S ∧ Unavoidable size S (out L m (∅ : Finset (Fin r))) 0
theorem minimum {u : ℕ} (hu : Attain L m u) :
    ∃ r a : ℕ, 0 < r ∧ ∃ S : Set (Zone g), LargeClosed size S ∧
      Unavoidable size S (out L m (∅ : Finset (Fin r))) 0 ∧
      ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a := by
  classical
  have ex : ∃ r, Attain L m r := ⟨u,hu⟩
  let r := Nat.find ex
  obtain ⟨S,hs,un⟩ := (Nat.find_spec ex : Attain L m r)
  have hr : 0 < r := by
    obtain ⟨n,h⟩ := un 0
    obtain ⟨x,hx,hn⟩ := hs.1 n
    obtain ⟨p,hp,big⟩ := (exceeds L m).mp (h x hx hn)
    have hn : p.X.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e; rw [e,chi_zero] at big; exact Nat.lt_irrefl _ big)
    obtain ⟨y,hy⟩ := hn
    obtain ⟨b,i,_⟩ := hp.touch y hy
    exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have bad : ¬Unavoidable size S (out L m (∅ : Finset (Fin (r-1)))) 0 :=
    fun h => (Nat.find_min ex (show r-1 < r by omega)) ⟨S,hs,h⟩
  unfold Unavoidable at bad
  push Not at bad
  obtain ⟨a,ha⟩ := bad
  let R := {x ∈ S | out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a}
  refine ⟨r,a,hr,R,⟨?_,?_⟩,?_,fun _ h => h.2⟩
  · intro n
    obtain ⟨x,hx,hg,hb⟩ := ha n
    exact ⟨x,⟨hx,hb⟩,hg⟩
  · intro x y hx he
    exact ⟨hs.2 hx.1 he,(out_mono L m _ he 0).trans hx.2⟩
  · intro m'
    obtain ⟨n,hn⟩ := un m'
    exact ⟨n,fun x hx => hn x hx.1⟩
theorem defect {S : Set (Zone g)} {a : ℕ}
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a)
    {x : Zone g} (hx : x ∈ S) {p : Blocks (g x.i) r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready (L x.i) m x.U J b p)
    (D : Set p.B) (i : Fin r) :
    χ (g x.i).G (p.rows D \ p.rowsAt D i) ≤ a := by
  obtain ⟨q,eq,ok⟩ := smallPositions hp i D
  rw [← eq]
  exact le_of_not_gt fun h => (less x hx).not_gt ((exceeds L m).mpr ⟨q,ok,h⟩)
end Zone
theorem costFar (a : Normal T k F β) (hg : F g) (E : Set g.V) :
    χ g.G {y | ¬ Far g.G E y} ≤ E.ncard * (β 1 + 1) := by
  classical
  let N := fun x => {y | g.G.Adj x y} ∪ {y | y = x}
  have ne (x) : χ g.G (N x) ≤ β 1 + 1 :=
    (chi_union _ _ _).trans (Nat.add_le_add ((chi_le _ _ _).mpr (localFromM a _ hg x))
      (nameTrace _ _))
  let := Fintype.ofFinite E
  have inc : {y | ¬ Far g.G E y} ⊆ {y | ∃ x ∈ E.toFinset, y ∈ N x} := by
    intro y hy
    by_contra hn
    apply hy
    intro x hx h
    exact hn ⟨x,Set.mem_toFinset.mpr hx,Or.symm (h.imp Eq.symm id)⟩
  exact (chi_mono _ inc).trans ((chi_cover _ _ N _ (fun x _ => ne x)).trans (by simp))
noncomputable def canon (p : Blocks g r) (i : Fin r) : Pair g.G where
  C := col p i
  D := p.X
  mu Q Z := χ g.G (hit g.G Q Z)
  empty Z := by simp [hit,chi_zero]
  empty' Q := by simp [hit,chi_zero]
  mono hq hz := by
    apply chi_mono
    rintro x ⟨hx,y,hy,e⟩
    exact ⟨hz hx,y,hq hy,e⟩
  sub Q A B := by
    refine le_trans (chi_mono _ (U := hit g.G Q A ∪ hit g.G Q B) ?_) (chi_union _ _ _)
    rintro x ⟨hx,h⟩
    exact hx.imp (fun h' => ⟨h',h⟩) (fun h' => ⟨h',h⟩)
  sub' A B Z := by
    refine le_trans (chi_mono _ (U := hit g.G A Z ∪ hit g.G B Z) ?_) (chi_union _ _ _)
    rintro x ⟨hx,y,hy,e⟩
    exact hy.imp (fun h => ⟨hx,y,h,e⟩) (fun h => ⟨hx,y,h,e⟩)
  sep := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨b,rfl⟩ h
    exact p.outside _ h
  indep := by
    apply g.G.isIndepSet_iff.mpr
    rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _
    exact p.independent _ _ _
def ambient (a : Normal T k F β) (hg : F g) (L : g.V → Finset A)
    (m : ℕ) (U : Set g.V) (J : Finset (Fin r)) (b : ℕ) (i : Fin r) : World g.G (β 1 + 1) where
  ok q := ∃ p, Ready L m U J b p ∧ q.C ⊆ col p i ∧ q.D ⊆ p.X ∧
    ∀ Q Z, q.mu Q Z = χ g.G (hit g.G Q Z)
  trim := by
    rintro q ⟨p,hp,hc,hd,hm⟩ Q Z hq hz
    exact ⟨p,hp,hq.trans hc,hz.trans hd,hm⟩
  point := by
    rintro q ⟨p,hp,hc,hd,hm⟩ x _
    rw [hm]
    apply le_trans _ (Nat.le_succ _)
    apply le_trans _ ((chi_le _ _ _).mpr (localFromM a _ hg x))
    apply chi_mono
    rintro _ ⟨_,_,(rfl : _ = x),e⟩
    exact e.symm
  cost := by
    rintro q ⟨p,hp,hc,hd,hm⟩ E
    rw [hm]
    refine le_trans (chi_mono _ ?_) (costFar a hg E)
    exact fun _ h => h.1.2
theorem improveReady {L : g.V → Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b b' : ℕ} (hp : Ready L m U J b p)
    (q : Pair g.G) (i : Fin r) (hc : q.C ⊆ col p i) (hd : q.D ⊆ p.X)
    (hm : ∀ Q Z, q.mu Q Z = χ g.G (hit g.G Q Z))
    (low : ∀ x ∈ q.D, q.value x ≤ b') :
    ∃ z : Blocks g r, Ready L m U (insert i J) (max b' b) z ∧ q.total = χ g.G z.X := by
  classical
  let D := {j | p.pos (j,i) ∈ q.C}
  let Y := hit g.G q.C q.D
  have sub : Y ⊆ p.X := fun _ h => hd h.1
  have touch : ∀ x ∈ Y, ∃ j ∈ D, j ∈ p.support x := by
    rintro x ⟨_,y,hy,e⟩
    obtain ⟨j,rfl⟩ := hc hy
    exact ⟨j,hy,i,e⟩
  obtain ⟨z,ex,hz,ec⟩ := restrictReady hp D Y sub (Function.Embedding.refl (Fin r))
    (fun _ _ _ h => h.2) touch
  have sub' : z.X ⊆ q.D := by rw [ex]; exact fun _ h => h.1
  refine ⟨z,⟨hz.bricks,hz.rows,hz.cnt,hz.touch,?_⟩,?_⟩
  · intro j hj x hx
    rw [ec]
    rcases Finset.mem_insert.mp hj with rfl | h
    · have hlow := low x (sub' hx)
      unfold Pair.value at hlow
      rw [hm] at hlow
      apply le_trans _ (le_max_of_le_left hlow)
      apply chi_mono
      rintro _ ⟨hy,_,⟨⟨k,hk,rfl⟩,he⟩,ha⟩
      exact ⟨sub' hy,_,⟨hk,he⟩,ha⟩
    · apply le_trans _ (le_max_of_le_right (hp.low j h x (hd (sub' hx))))
      apply chi_mono
      rintro _ ⟨hy,_,⟨⟨k,_,rfl⟩,he⟩,ha⟩
      exact ⟨hd (sub' hy),_,⟨⟨k,rfl⟩,he⟩,ha⟩
  · unfold Pair.total; rw [hm,ex]
namespace Zone
variable {g : ℕ → Graph} {A : ℕ → Type} (L : ∀ i, (g i).V → Finset (A i)) (m : ℕ)
variable (a : Normal T k F β) (hg : ∀ i, F (g i)) (lemma6 : ∀ a (S : Shadow.System T a), (∀ i, (S.g i).G.cliqueNum ≤ k) → Shadow.Conclusion S)
theorem total {x : Zone g} {p : Blocks (g x.i) r} {J : Finset (Fin r)} {b c : ℕ}
    (hp : Ready (L x.i) m x.U J b p) (i : Fin r)
    (hd : χ (g x.i).G (p.rows Set.univ \ p.rowsAt Set.univ i) ≤ c) :
    χ (g x.i).G p.X ≤ (canon p i).total + c := by
  refine le_trans (chi_mono _ (U := hit (g x.i).G (col p i) p.X ∪
    (p.rows Set.univ \ p.rowsAt Set.univ i)) ?_)
    ((chi_union _ _ _).trans (Nat.add_le_add le_rfl hd))
  intro y hy
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨j,hj⟩ := hp.touch _ hy
  refine ⟨⟨hy,j,trivial,hj⟩,?_⟩
  rintro ⟨_,l,_,e⟩
  exact hn ⟨hy,_,⟨l,rfl⟩,e⟩
include a hg lemma6 in
theorem supply {S : Set (Zone g)} (hs : LargeClosed size S)
    {J : Finset (Fin r)} {b c : ℕ} (un : Unavoidable size S (out L m J) b)
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ c)
    (i : Fin r) :
    ∃ w : ℕ, ∀ n, ∃ x ∈ S, n < out L m (insert i J) x w := by
  classical
  let w := fun x : S => ambient a (hg x.val.i) (L x.val.i) m x.val.U J b i
  have large : ∀ l, ∃ x : S, ∃ q, (w x).ok q ∧ l < q.total := by
    intro l
    obtain ⟨n,hn⟩ := un (l+c)
    obtain ⟨x,hx,gt⟩ := hs.1 n
    obtain ⟨p,hp,big⟩ := (exceeds L m).mp (hn x hx gt)
    have := total L m hp i (defect L m less hx hp Set.univ i)
    refine ⟨⟨x,hx⟩,canon p i,⟨p,hp,Set.Subset.refl _,Set.Subset.refl _,fun _ _ => rfl⟩,?_⟩
    omega
  have ex : ∃ R : Shadow.System T (β 1+1), R.I = S ∧
      ((∀ i, (R.g i).G.cliqueNum ≤ k) ∧ (Shadow.Conclusion R →
        ∃ w : ℕ, ∀ n, ∃ x ∈ S, n < out L m (insert i J) x w)) := by
    refine ⟨⟨S,fun x => g x.val.i,fun _ => a.free _ (hg _),w,large,?_⟩,rfl,
      (fun x => a.clique _ (hg x.val.i)),?_⟩
    · intro t l
      obtain ⟨n,hn⟩ := un (l+c)
      refine ⟨n+t*(β 1+1),?_⟩
      rintro x q ⟨p,hp,hc,hd,hm⟩ big E he
      let G := (g x.val.i).G
      let Y := {y | y ∈ hit G q.C q.D ∧ Far G E y}
      have hY : Y ⊆ x.val.U := fun y hy => hp.rows (hd hy.1.1)
      have ylarge : n < χ G Y := by
        have inc : hit G q.C q.D ⊆ Y ∪ {y | ¬ Far G E y} :=
          fun y hy => (em (Far G E y)).imp_left (fun h => ⟨hy,h⟩)
        have cc := (costFar a (hg x.val.i) E).trans (Nat.mul_le_mul_right (β 1+1) he)
        have calc' : q.total ≤ χ G Y + t*(β 1+1) := by
          unfold Pair.total; rw [hm]
          exact (chi_mono _ inc).trans ((chi_union _ _ _).trans (Nat.add_le_add le_rfl cc))
        exact Nat.lt_of_add_lt_add_right (big.trans_le calc')
      let z : Zone g := ⟨x.val.i,Y⟩
      have hz : z ∈ S := hs.2 x.property (smaller _ _ hY)
      obtain ⟨q',hq,gt⟩ := (exceeds L m).mp (hn z hz ylarge)
      have hh := total L m hq i (defect L m less hz hq Set.univ i)
      refine ⟨canon q' i,⟨q',extendReady hq hY le_rfl,Set.Subset.refl _,Set.Subset.refl _,
        fun _ _ => rfl⟩,?_,(fun _ h => (hq.rows h).1.1),?_,?_⟩
      · exact Nat.lt_of_add_lt_add_right (gt.trans_le hh)
      · rintro y ⟨j,rfl⟩
        obtain ⟨B,br,inside⟩ := hq.bricks
        have mem : q'.pos (j,i) ∈ Y := inside j (br.position _ _)
        exact ⟨fun h => Set.disjoint_left.mp q.sep h mem.1.1,mem.2⟩
      · intro Z hz'
        rw [hm]
        apply chi_mono
        exact fun y hy => ⟨hy.1,(hq.rows (hz' hy.1)).1.2⟩
    · rintro ⟨v,hv⟩
      refine ⟨max v b,?_⟩
      intro l
      obtain ⟨x,q,⟨p,hp,hc,hd,hm⟩,gt,low⟩ := hv l
      obtain ⟨z,hz,eq⟩ := improveReady hp q i hc hd hm low
      exact ⟨x.val,x.property,(exceeds L m).mpr ⟨z,hz,gt.trans_eq eq⟩⟩
  obtain ⟨R,_,hr,final⟩ := ex
  exact final (lemma6 _ R hr)
include a hg lemma6 in
theorem impose (J : Finset (Fin r)) {S : Set (Zone g)} (hs : LargeClosed size S)
    {c : ℕ} (un : Unavoidable size S (out L m (∅ : Finset (Fin r))) 0)
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ c) :
    ∃ R ⊆ S, LargeClosed size R ∧ ∃ b, Unavoidable size R (out L m J) b := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨S,Set.Subset.refl _,hs,0,un⟩
  | @insert i J _ ih =>
    obtain ⟨R,sub,hr,b,hb⟩ := ih
    let sz := fun x : R => size x.val
    have lift (D : Set R) (hd : LargeClosed sz D) :
        LargeClosed size (Subtype.val '' D) := by
      constructor
      · intro n
        obtain ⟨x,hx,h⟩ := hd.1 n
        exact ⟨x.val,⟨x,hx,rfl⟩,h⟩
      · rintro _ y ⟨x,hx,rfl⟩ hy
        exact ⟨⟨y,hr.2 x.property hy⟩,hd.2 hx hy,rfl⟩
    let out' := fun x : R => out L m (insert i J) x.val
    have give (D : Set R) (hd : LargeClosed sz D) :
        ∃ w, ∀ n, ∃ x ∈ D, n < out' x w := by
      have sub' : Subtype.val '' D ⊆ R := Set.image_subset_iff.mpr fun x _ => x.property
      have hu : Unavoidable size (Subtype.val '' D) (out L m J) b := by
        intro l
        obtain ⟨n,hn⟩ := hb l
        exact ⟨n,fun x hx => hn x (sub' hx)⟩
      obtain ⟨w,hw⟩ := supply L m a hg lemma6 (lift D hd) hu
        (fun x hx => less x (sub (sub' hx))) i
      refine ⟨w,?_⟩
      intro n
      obtain ⟨_,⟨x,hx,rfl⟩,gt⟩ := hw n
      exact ⟨x,hx,gt⟩
    obtain ⟨D,hd,w,hw⟩ := selection sz out' (fun {x y} h => out_mono L m (insert i J) (x:=x.val) (y:=y.val) h)
      (fun n => by obtain ⟨x,hx,gt⟩ := hr.1 n; exact ⟨⟨x,hx⟩,gt⟩) give
    refine ⟨Subtype.val '' D,Set.image_subset_iff.mpr (fun x _ => sub x.property),
      lift _ hd,w,?_⟩
    intro l
    obtain ⟨n,hn⟩ := hw l
    refine ⟨n,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
theorem regular {S : Set (Zone g)} {a : ℕ}
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a)
    {x : Zone g} (hx : x ∈ S) {p : Blocks (g x.i) r}
    {b : ℕ} (hp : Ready (L x.i) m x.U Finset.univ b p) :
    p.Regular (r*(a+b)+a) (fun t => t+1) := by
  classical
  let := p.fin
  refine ⟨?_,fun D i => (defect L m less hx hp D i).trans (Nat.le_add_left _ _),?_⟩
  · intro y hy
    let D := fun i => {j | (g x.i).G.Adj y (p.pos (j,i))}
    have cost (i) : χ (g x.i).G (p.rows (D i)) ≤ a+b := by
      have inc : p.rows (D i) ⊆ (p.rows (D i) \ p.rowsAt (D i) i) ∪
          shadow (g x.i).G (col p i) p.X y := by
        intro z hz
        apply or_iff_not_imp_left.mpr
        intro hn
        obtain ⟨_,j,hj,he⟩ : z ∈ p.rowsAt (D i) i :=
          by_contra fun h => hn ⟨hz,h⟩
        exact ⟨hz.1,_,⟨⟨j,rfl⟩,hj⟩,he⟩
      exact (chi_mono _ inc).trans ((chi_union _ _ _).trans
        (Nat.add_le_add (defect L m less hx hp _ i) (hp.low i (Finset.mem_univ _) y hy)))
    have inc : p.rows (p.support y) ⊆ {z | ∃ i ∈ Finset.univ, z ∈ p.rows (D i)} := by
      rintro z ⟨hz,j,⟨i,hi⟩,hj⟩
      exact ⟨i,Finset.mem_univ _,hz,j,hi,hj⟩
    apply (chi_mono _ inc).trans
    apply (chi_cover _ _ _ (a+b) (fun i _ => cost i)).trans
    simp
  · intro t U ht
    rw [hp.cnt] at ht
    obtain ⟨D,hd,eq⟩ := Set.exists_subset_card_eq (s:=U) (show t+1 ≤ U.ncard from ht)
    exact ⟨D,hd,eq.le,by rw [hp.cnt,eq]; omega⟩
end Zone
def Packing (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ t b m : ℕ, ∀ (g : ℕ → Graph) (A : ℕ → Type)
    (L : ∀ n, (g n).V → Finset (A n)), (∀ n, F (g n)) →
    (∀ n, n < χ (g n).G Set.univ) → (∀ n x, (L n x).card ≤ t) →
    (∀ n x, (L n x).Nonempty) → (∀ n a, χ (g n).G {x | a ∈ L n x} ≤ b) →
    (∀ n, ¬ Private (g n).G (L n) d (h+1)) →
    ∃ u : ℕ, Zone.Attain L m u
theorem fromPacking {h : ℕ} (a : Normal T k F β)
    (lemma6 : ∀ a (S : Shadow.System T a), (∀ i, (S.g i).G.cliqueNum ≤ k) → Shadow.Conclusion S)
    (pack : Packing F h) : BlockSelection F h := by
  classical
  intro d hd t b m g A L hg big width ne tr bad
  obtain ⟨u,hu⟩ := pack d hd t b m g A L hg big width ne tr bad
  obtain ⟨r,c,hr,S,hs,un,less⟩ := Zone.minimum L m hu
  obtain ⟨R,sub,hl,w,hu⟩ := Zone.impose L m a hg lemma6 Finset.univ hs un less
  refine ⟨r,r*(c+w)+c,hr,?_⟩
  intro N
  obtain ⟨n,hn⟩ := hu N
  obtain ⟨x,hx,gt⟩ := hl.1 n
  obtain ⟨p,hp,large⟩ := (Zone.exceeds L m).mp (hn x hx gt)
  obtain ⟨D,br,_⟩ := hp.bricks
  exact ⟨x.i,p,Zone.regular L m less (sub hx) hp,hp.cnt,hp.touch,large,D,br⟩
def Single (g : Graph) (L : g.V → Finset A) (m : ℕ) (v : Fin r → g.V) : Prop :=
  Function.Injective v ∧
  ∀ y ∈ Set.range v, ∃ B : Finset g.V, 2*m ≤ B.card ∧
    (∀ z ∈ B, z ∈ Set.range v ∧ g.G.Adj y z) ∧
    ∀ z ∈ B, ∀ w ∈ B, z ≠ w → ¬ g.G.Adj z w ∧ Disjoint (L z) (L w)
theorem maximalPack {u n : ℕ} (hu : 0 < u) (L : g.V → Finset A) (m : ℕ)
    (U : Set g.V) (claim : ∀ Y ⊆ U, n < χ g.G Y →
      ∃ v : Fin u → g.V, Set.range v ⊆ Y ∧ Single g L m v) :
    ∃ p : Blocks g u, Ready L m U ∅ 0 p ∧ χ g.G U ≤ u + χ g.G p.X + n := by
  classical
  let apart := fun (v w : Fin u → g.V) =>
    ∀ i j, v i ≠ w j ∧ ¬ g.G.Adj (v i) (w j)
  let : Std.Symm apart := ⟨fun v w h i j => ⟨(h j i).1.symm,fun e => (h j i).2 e.symm⟩⟩
  let M := {H : Set (Fin u → g.V) | H.Pairwise apart ∧
    ∀ v ∈ H, Set.range v ⊆ U ∧ Single g L m v}
  obtain ⟨H,good,maximal⟩ := (Set.toFinite M).exists_maximal
    (show M.Nonempty from ⟨∅,by simp [M]⟩)
  let Z := {x | ∃ v ∈ H, ∃ i, v i = x}
  let X := {x | x ∈ U ∧ x ∉ Z ∧ ∃ y ∈ Z, g.G.Adj x y}
  let Y := {x | x ∈ U ∧ x ∉ Z ∧ ∀ y ∈ Z, ¬ g.G.Adj x y}
  have residual : χ g.G Y ≤ n := by
    by_contra! hc
    obtain ⟨v,inc,sv⟩ := claim Y (fun _ h => h.1) hc
    have ins : insert v H ∈ M := by
      refine ⟨Set.pairwise_insert_of_symm.mpr ⟨good.1,?_⟩,?_⟩
      · intro w hw _ i j
        have h := inc (Set.mem_range_self i)
        have z : w j ∈ Z := ⟨w,hw,j,rfl⟩
        exact ⟨fun e => h.2.1 (e.symm ▸ z),h.2.2 _ z⟩
      · rintro w (rfl|hw)
        · exact ⟨fun _ h => (inc h).1,sv⟩
        · exact good.2 _ hw
    have hv := maximal ins (show H ⊆ insert v H from Set.subset_insert _ _)
    exact (inc (Set.mem_range_self ⟨0,hu⟩)).2.1 ⟨v,hv (Set.mem_insert _ _),_,rfl⟩
  have cost : χ g.G Z ≤ u := by
    let P := fun i => {x | ∃ v ∈ H, v i = x}
    have one (i : Fin u) : χ g.G (P i) ≤ 1 := by
      refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
      rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ e
      exact ((good.1 hv hw (fun a => e.ne (congrFun a i)) i i).2 e).elim
    have inc : Z ⊆ {x | ∃ i ∈ Finset.univ, x ∈ P i} := by
      rintro _ ⟨v,hv,i,rfl⟩
      exact ⟨i,Finset.mem_univ _,v,hv,rfl⟩
    exact (chi_mono _ inc).trans ((chi_cover _ _ P 1 (fun i _ => one i)).trans (by simp))
  let pos : H × Fin u ↪ g.V := by
    refine ⟨fun z => z.1.val z.2,?_⟩
    rintro ⟨⟨v,hv⟩,i⟩ ⟨⟨w,hw⟩,j⟩ (e : v i = w j)
    have eq : v = w := by_contra fun ne => (good.1 hv hw ne i j).1 e
    subst w
    exact Prod.ext rfl ((good.2 v hv).2.1 e)
  let p : Blocks g u :=
    ⟨X,H,inferInstance,pos,fun z hx => hx.2.1 ⟨_,z.1.property,z.2,rfl⟩,
      fun i a b e => (good.1 a.property b.property
        (fun h => e.ne (congrFun h i)) i i).2 e, Set.ncard,
      fun _ _ h => Set.ncard_le_ncard h,Set.ncard_union_le,fun _ => le_rfl⟩
  have br : Bricks p L m (fun j => Set.range j.val) := by
    refine ⟨fun j i => ⟨i,rfl⟩,?_,?_,?_,fun j => (good.2 _ j.property).2.2⟩
    · rintro j _ hx ⟨i,rfl⟩
      exact hx.2.1 ⟨_,j.property,i,rfl⟩
    · rintro x hx j _ ⟨i,rfl⟩ e; exact ⟨i,e⟩
    · rintro j l ne _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
      exact good.1 j.property l.property (fun e => ne (Subtype.ext e)) i k
  refine ⟨p,⟨⟨_,br,fun j => (good.2 _ j.property).1⟩,fun _ h => h.1,
    fun _ => rfl,?_,by simp⟩,?_⟩
  · rintro x ⟨_,_,_,⟨v,hv,i,rfl⟩,he⟩
    exact ⟨(⟨v,hv⟩ : H),i,he⟩
  · have inc : U ⊆ (Z ∪ X) ∪ Y := by
      intro x hx
      by_cases hz : x ∈ Z
      · exact Or.inl (Or.inl hz)
      by_cases hn : ∃ y ∈ Z, g.G.Adj x y
      · exact Or.inl (Or.inr ⟨hx,hz,hn⟩)
      exact Or.inr ⟨hx,hz,fun y hy e => hn ⟨y,hy,e⟩⟩
    exact (chi_mono _ inc).trans ((chi_union _ _ _).trans (Nat.add_le_add
      ((chi_union _ _ _).trans (Nat.add_le_add cost le_rfl)) residual))
def Claim7 (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ t b m : ℕ, ∃ u n : ℕ, 0 < u ∧
    ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
    (∀ x, (L x).Nonempty) → (∀ a, χ g.G {x | a ∈ L x} ≤ b) →
    ¬ Private g.G L d (h+1) → ∀ Y : Set g.V, n < χ g.G Y →
      ∃ v : Fin u → g.V, Set.range v ⊆ Y ∧ Single g L m v
theorem packingOfClaim7 {h : ℕ} (cl : Claim7 F h) : Packing F h := by
  intro d hd t b m g A L hg big width ne tr bad
  obtain ⟨u,n,hu,claim⟩ := cl d hd t b m
  refine ⟨u,Set.univ,⟨fun i => ⟨⟨i,Set.univ⟩,trivial,big i⟩,fun _ _ _ _ => trivial⟩,?_⟩
  intro l
  refine ⟨u+l+n,?_⟩
  intro x _ hx
  obtain ⟨p,hp,cost⟩ := maximalPack (n:=n) hu (L x.i) m x.U
    (fun Y _ => claim _ (hg _) _ (width _) (ne _) (tr _) (bad x.i) Y)
  refine (Zone.exceeds L m).mpr ⟨p,hp,?_⟩
  unfold Zone.size at hx
  omega
theorem fromClaim7 {h : ℕ} (a : Normal T k F β)
    (lemma6 : ∀ a (S : Shadow.System T a), (∀ i, (S.g i).G.cliqueNum ≤ k) → Shadow.Conclusion S)
    (cl : Claim7 F h) : BlockSelection F h :=
  fromPacking a lemma6 (packingOfClaim7 cl)
end Layer
end GS
end
section
namespace GS
theorem depthPath (a j H : ℕ) (big : (a+1)^j < H) (rel : ℕ → ℕ → Prop)
    (consec : ∀ i, i < H → rel i (i+1))
    (few : ∀ i, i ≤ H → ∀ X : Finset ℕ, (∀ x ∈ X, x < i ∧ rel x i) → X.card ≤ a) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ p j ≤ H ∧
      ∀ i k, i < k → k ≤ j → (rel (p i) (p k) ↔ k = i+1) := by
  classical
  let N := fun i => insert i ((Finset.range i).filter (fun x => rel x i))
  let B : ℕ → Finset ℕ := Nat.rec {H} (fun _ S => S.biUnion N)
  have step (x n : ℕ) : x ∈ B (n+1) ↔ ∃ y ∈ B n, x = y ∨ x < y ∧ rel x y := by
    change x ∈ (B n).biUnion N ↔ _
    simp [N]
  have mono : Monotone B := monotone_nat_of_le_succ fun n x hx =>
    (step x n).mpr ⟨x,hx,Or.inl rfl⟩
  have bound (n x : ℕ) (hx : x ∈ B n) : x ≤ H := by
    induction n generalizing x with
    | zero => exact le_of_eq (Finset.mem_singleton.mp hx)
    | succ n ih =>
      obtain ⟨y,hy,e⟩ := (step _ _).mp hx
      exact le_trans (e.elim le_of_eq (fun e => e.1.le)) (ih _ hy)
  have card (n : ℕ) : (B n).card ≤ (a+1)^n := by
    induction n with
    | zero => change ({H} : Finset ℕ).card ≤ _; simp
    | succ n ih =>
      rw [pow_succ]
      refine le_trans (Finset.card_biUnion_le_card_mul (B n) N (a+1) ?_)
        (Nat.mul_le_mul_right _ ih)
      intro i hi
      refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
        (few i (bound n i hi) _ ?_) _)
      intro x hx
      simpa using hx
  have far : ∃ x, x < H ∧ x ∉ B j := by
    apply Classical.byContradiction
    intro bad
    push Not at bad
    have sub : Finset.range H ⊆ B j := fun x hx => bad x (Finset.mem_range.mp hx)
    have sz := (Finset.card_le_card sub).trans (card j)
    rw [Finset.card_range] at sz
    exact big.not_ge sz
  have reach (x : ℕ) (hx : x ≤ H) : ∃ n, x ∈ B n := by
    induction hx using Nat.decreasingInduction with
    | self => exact ⟨0,Finset.mem_singleton.mpr rfl⟩
    | of_succ x hx ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,(step _ _).mpr ⟨x+1,hn,Or.inr ⟨by omega,consec x hx⟩⟩⟩
  have build (n x : ℕ) (hx : x ∈ B n) (minim : ∀ m, x ∈ B m → n ≤ m) :
      ∃ p : ℕ → ℕ, StrictMono p ∧ p 0 = x ∧
        (∀ i, i ≤ n → p i ∈ B (n-i)) ∧
        ∀ i k, i < k → k ≤ n → (rel (p i) (p k) ↔ k = i+1) := by
    induction n generalizing x with
    | zero =>
      refine ⟨fun i => x+i,fun i k lt => by dsimp; omega,rfl,?_,fun i k lt le => by omega⟩
      intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact hx
    | succ n ih =>
      obtain ⟨y,hy,hxy⟩ := (step _ _).mp hx
      rcases hxy with e | ⟨lt,ed⟩
      · subst y
        exact False.elim (Nat.not_succ_le_self _ (minim n hy))
      have ym (m : ℕ) (hm : y ∈ B m) : n ≤ m :=
        Nat.le_of_succ_le_succ (minim (m+1) ((step _ _).mpr ⟨y,hm,Or.inr ⟨lt,ed⟩⟩))
      obtain ⟨q,hq,qy,qB,qrel⟩ := ih y hy ym
      let p : ℕ → ℕ := fun i => Nat.casesOn (motive := fun _ => ℕ) i x q
      have hp : StrictMono p := by
        apply strictMono_nat_of_lt_succ
        rintro (_|i)
        · change x < q 0
          rwa [qy]
        · exact hq (Nat.lt_succ_self i)
      refine ⟨p,hp,rfl,?_,?_⟩
      · rintro (_|i) hi
        · exact hx
        · simpa [p] using qB i (by omega)
      · rintro (_|i) (_|k) hik hk
        · omega
        · change rel x (q k) ↔ _
          constructor
          · intro e
            have lt' : x < q k := lt.trans_le (qy ▸ hq.monotone (Nat.zero_le k))
            have low := minim (n-k+1) ((step _ _).mpr
              ⟨q k,qB k (by omega),Or.inr ⟨lt',e⟩⟩)
            omega
          · intro e
            have : k = 0 := by omega
            rwa [this,qy]
        · omega
        · exact (qrel i k (by omega) (by omega)).trans (by omega)
  obtain ⟨x,hx,farx⟩ := far
  have least (P : ℕ → Prop) (ex : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m :=
    ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  obtain ⟨n,hn,hm⟩ := least (fun i => x ∈ B i) (reach x hx.le)
  obtain ⟨p,hp,_,pB,pe⟩ := build n x hn hm
  have large : j ≤ n := by
    by_contra! lt
    exact farx (mono lt.le hn)
  exact ⟨p,hp,bound _ _ (pB j large),fun i k h h' => pe i k h (h'.trans large)⟩
end GS
end
section
namespace GS
open SimpleGraph
namespace Layer
variable {d h k b t q m : ℕ} {W : Type} {T : SimpleGraph W} {F β} {g : Graph} {A : Type} {L : g.V → Finset A} {Y : Set g.V}
theorem pruneBad (a : Normal T k F β) (lb : ListBound T) (q b t : ℕ) (hq : 2 ≤ q) :
    ∃ n : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
    (∀ c, χ g.G {x | c ∈ L x} ≤ b) → ∀ Y, χ g.G {x | x ∈ Y ∧ ¬ Green g.G L q x Y} ≤ n := by
  classical
  obtain ⟨n,v⟩ := vertexOne a lb q hq t b
  refine ⟨n,?_⟩
  intro g hg A L width tr Y
  let S := {x | x ∈ Y ∧ ¬ Green g.G L q x Y}
  by_contra! large
  obtain ⟨f,hf⟩ := v (g.sub S) (a.hereditary _ hg S)
    (by rw [chi_sub]; exact large) (fun x : S => L x.val) (fun x => width x.val)
    (fun c => (chi_trace_sub g S {x | c ∈ L x}).trans
      ((chi_mono _ Set.inter_subset_right).trans (tr c)))
  let z := fun u => (show S from f u).val
  let y := fun i : Fin q => z (tip i)
  have inj : Function.Injective y := by
    intro i j e
    have e' : tip i = tip j := f.injective (Subtype.ext e)
    exact (List.cons.inj (congrArg Subtype.val e')).1
  apply (show S from f (root q)).property.2
  refine ⟨Finset.univ.image y,by rw [Finset.card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(show S from f (tip i)).property.1,
      f.map_rel_iff.mpr (show (Full q 1).Adj (root q) (tip i) from Or.inr ⟨i,rfl⟩)⟩
  · intro u hu w hw e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    refine ⟨fun he => ?_,hf (tip i) rfl (tip j) (fun h => e (congrArg z h))⟩
    have edge : (Full q 1).Adj (tip i) (tip j) := f.map_rel_iff.mp he
    simp [Full,tip] at edge
structure Weak (g : Graph) (L : g.V → Finset A) (Y : Set g.V) (d h : ℕ) where
  f : Addr d h → g.V
  mem : ∀ x, f x ∈ Y
  edge : ∀ x y, (Full d h).Adj x y → g.G.Adj (f x) (f y)
  sep : ∀ x y, x ≠ y → Disjoint (L (f x)) (L (f y))
theorem growStep (width : ∀ x, (L x).card ≤ t) (room : Room d h t < q)
    (w : Weak g L {x | x ∈ Y ∧ Green g.G L q x Y} d h) :
    Nonempty (Weak g L Y d (h+1)) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  choose B many hits pair using fun x : EndPt d h => (w.mem x.val).2
  let D := Finset.univ.biUnion fun x => L (w.f x)
  have small : D.card ≤ Nat.card (Addr d h) * t := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (w.f j))).trans
    simp [Nat.card_eq_fintype_card]
  obtain ⟨s,hs,ps⟩ := chooseAll (I := EndPt d h × Fin d) L (fun z => B z.1) D t width
    (fun z x hx y hy he => (pair z.1 x hx y hy he).2)
    (fun z => lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_right small _) room) (many z.1))
  let j := fun x : Addr d (h+1) =>
    if hx : x.val.length ≤ h then w.f ⟨x.val,hx⟩ else
      s (exact_depth (d := d) (h := h) ⟨x,Nat.le_antisymm x.property (Nat.lt_of_not_ge hx)⟩).choose
  have old (x : Addr d h) : j (up x) = w.f x := by simp [j,up,x.property]
  have new (z : EndPt d h × Fin d) : j (child z) = s z := by
    unfold j
    rw [dif_neg (by rw [child_depth]; omega)]
    apply congrArg s
    apply child_inj
    exact (exact_depth ⟨child z,child_depth z⟩).choose_spec.symm
  have sep (z : EndPt d h × Fin d) (x : Addr d h) : Disjoint (L (s z)) (L (w.f x)) :=
    (hs z).2.mono_right (Finset.subset_biUnion_of_mem (fun u => L (w.f u)) (Finset.mem_univ x))
  refine ⟨j,?_,?_,?_⟩
  · intro x
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩
    · rw [old]; exact (w.mem u).1
    · rw [new]; exact (hits z.1 _ (hs z).1).1
  · intro x y e
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩ <;>
      rcases split y with ⟨v,rfl⟩|⟨r,rfl⟩ <;> simp only [old,new]
    · exact w.edge u v e
    · rw [(adj_up_child _ _).mp e]; exact (hits r.1 _ (hs r).1).2
    · rw [(adj_up_child _ _).mp e.symm]; exact (hits z.1 _ (hs z).1).2.symm
    · exact (child_indep _ _ e).elim
  · intro x y ne
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩ <;>
      rcases split y with ⟨v,rfl⟩|⟨r,rfl⟩ <;> simp only [old,new]
    · exact w.sep u v (fun e => ne (congrArg up e))
    · exact (sep _ _).symm
    · exact sep _ _
    · exact ps z r (fun e => ne (congrArg child e))
theorem grow (a : Normal T k F β) (lb : ListBound T) (d h b t : ℕ) :
    ∃ n : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
      (∀ c, χ g.G {x | c ∈ L x} ≤ b) → ∀ Y, n < χ g.G Y → Nonempty (Weak g L Y d h) := by
  classical
  induction h with
  | zero =>
    refine ⟨0,?_⟩
    intro g hg A L _ _ Y big
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (show Y ≠ ∅ by
      rintro rfl; rw [chi_zero] at big; omega)
    obtain ⟨f,hf⟩ := point g.G x d
    exact ⟨f,fun z => (hf z).symm ▸ hx,fun _ _ => f.map_rel_iff.mpr,
      fun u v h => (h (f.injective ((hf u).trans (hf v).symm))).elim⟩
  | succ h ih =>
    obtain ⟨n,build⟩ := ih
    let q := Room d h t + 2
    obtain ⟨l,prune⟩ := pruneBad a lb q b t (by unfold q; omega)
    refine ⟨n+l,?_⟩
    intro g hg A L width tr Y big
    let S := {x | x ∈ Y ∧ Green g.G L q x Y}
    let R := {x | x ∈ Y ∧ ¬ Green g.G L q x Y}
    have inc : Y ⊆ S ∪ R := fun x hx => (em (Green g.G L q x Y)).imp
      (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    have cost := (chi_mono g.G inc).trans
      ((chi_union _ _ _).trans (Nat.add_le_add_left (prune _ hg _ width tr Y) _))
    obtain ⟨w⟩ := build _ hg _ width tr S (by omega)
    exact growStep width (by unfold q; omega) w
open Thinning
def Weak.Uniform (w : Weak g L Y d h) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y → Pattern t A B u v →
    s.length = t.length → a.length = A.length → b.length = B.length →
    (g.G.Adj (w.f x) (w.f y) ↔ g.G.Adj (w.f u) (w.f v))
theorem growUniform (a : Normal T k F β) (lb : ListBound T) (d h b t : ℕ) :
    ∃ n : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
      (∀ c, χ g.G {x | c ∈ L x} ≤ b) → ∀ Y, n < χ g.G Y → ∃ w : Weak g L Y d h, w.Uniform := by
  classical
  obtain ⟨D,thin⟩ := pairs Prop d h
  obtain ⟨n,build⟩ := grow a lb D h b t
  refine ⟨n,?_⟩
  intro g hg A L width tr Y big
  obtain ⟨w⟩ := build _ hg _ width tr Y big
  obtain ⟨f,_,_,hf⟩ := thin D le_rfl (fun x y => g.G.Adj (w.f x) (w.f y))
  refine ⟨⟨w.f ∘ f,fun x => w.mem (f x),fun x y e => w.edge _ _ (f.map_rel_iff.mpr e),
    fun x y ne => w.sep _ _ (f.injective.ne ne)⟩,?_⟩
  intro x y u v s a b t A B p r hs ha hb
  exact Iff.of_eq (congrArg Prod.fst (hf p r hs ha hb))
def Obtained (g : Graph) (L : g.V → Finset A) (Y : Set g.V) (m : ℕ) : Prop :=
  ∃ v : Fin ((2*m+1)+(2*m+1)) → g.V, Set.range v ⊆ Y ∧ Single g L m v
theorem Weak.inj (w : Weak g L Y d h) (ne : ∀ x, (L x).Nonempty) :
    Function.Injective w.f := by
  intro x y e
  by_contra hn
  obtain ⟨c,hc⟩ := ne (w.f x)
  exact Finset.disjoint_left.mp (w.sep _ _ hn) hc (e ▸ hc)
def number (k m : ℕ) := (k+2*m).choose k
theorem Weak.cross (w : Weak g L Y d h) (ne : ∀ x, (L x).Nonempty)
    (hk : g.G.cliqueNum ≤ k) (X Z : Fin (number k m) → Addr d h)
    (hx : Function.Injective X) (hz : Function.Injective Z)
    (adj : ∀ i j, g.G.Adj (w.f (X i)) (w.f (Z j))) :
    Obtained g L Y m := by
  classical
  have one (U : Fin (number k m) → Addr d h) (hu : Function.Injective U) :
      ∃ B : Finset g.V, B.card = 2*m+1 ∧ g.G.IsIndepSet B ∧
        ∀ x ∈ B, ∃ i, w.f (U i) = x := by
    let S := Finset.univ.image (w.f ∘ U)
    have size : (k+2*m).choose k ≤ S.card := by
      unfold S
      rw [Finset.card_image_of_injective _ ((w.inj ne).comp hu)]
      rw [Finset.card_univ,Fintype.card_fin]; exact le_rfl
    rcases ramsey g.G S k (2*m) size with ⟨B,_,hc⟩|⟨B,sub,hc,hi⟩
    · exact (((clique_iff g.G k).mp hk) B hc).elim
    refine ⟨B,hc,hi,?_⟩
    intro x hx
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (sub hx)
    exact ⟨i,eq⟩
  obtain ⟨P,pc,pii,ph⟩ := one X hx
  obtain ⟨Q,qc,qi,qh⟩ := one Z hz
  have complete : ∀ x ∈ P, ∀ y ∈ Q, g.G.Adj x y := by
    intro x px y qy
    obtain ⟨i,rfl⟩ := ph _ px
    obtain ⟨j,rfl⟩ := qh _ qy
    exact adj i j
  have card : (P ∪ Q).card = (2*m+1)+(2*m+1) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun _ hp hq => (complete _ hp _ hq).ne rfl)),pc,qc]
  let e : ↥(P ∪ Q : Finset g.V) ≃ Fin ((2*m+1)+(2*m+1)) :=
    Fintype.equivFinOfCardEq (by simpa using card)
  let v := fun i => (e.symm i).val
  have vr (x : g.V) : x ∈ Set.range v ↔ x ∈ P ∪ Q := by
    constructor
    · rintro ⟨i,rfl⟩; exact (e.symm i).property
    · intro hx
      exact ⟨e ⟨x,hx⟩,by simp [v]⟩
  have src {x} (hx : x ∈ P ∪ Q) : ∃ u, w.f u = x := by
    rcases Finset.mem_union.mp hx with hp|hq
    · obtain ⟨i,hi⟩ := ph x hp
      exact ⟨X i,hi⟩
    obtain ⟨i,hi⟩ := qh x hq
    exact ⟨Z i,hi⟩
  have sep {x y} (hx : x ∈ P ∪ Q) (hy : y ∈ P ∪ Q) (hxy : x ≠ y) : Disjoint (L x) (L y) := by
    obtain ⟨i,rfl⟩ := src hx
    obtain ⟨j,rfl⟩ := src hy
    exact w.sep _ _ (fun e => hxy (congrArg w.f e))
  refine ⟨v,?_,fun i j he => e.symm.injective (Subtype.ext he),?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := src ((vr x).mp hx)
    exact w.mem _
  intro x hx
  rcases Finset.mem_union.mp ((vr x).mp hx) with px|qx
  · have inc : Q ⊆ P ∪ Q := Finset.subset_union_right
    exact ⟨Q,by omega,fun y hy => ⟨(vr y).mpr (inc hy),complete _ px y hy⟩,
      fun _ hy _ hz n => ⟨(g.G.isIndepSet_iff.mp qi) hy hz n,sep (inc hy) (inc hz) n⟩⟩
  have inc : P ⊆ P ∪ Q := Finset.subset_union_left
  exact ⟨P,by omega,fun y hy => ⟨(vr y).mpr (inc hy),(complete y hy _ qx).symm⟩,
    fun _ hy _ hz n => ⟨(g.G.isIndepSet_iff.mp pii) hy hz n,sep (inc hy) (inc hz) n⟩⟩
def forked (x y : List (Fin d)) : Prop :=
  ∃ s i j a b, x = s ++ i::a ∧ y = s ++ j::b ∧ i < j
theorem wordCases (x y : List (Fin d)) : x <+: y ∨ y <+: x ∨ forked x y ∨ forked y x := by
  induction x generalizing y with
  | nil => exact Or.inl List.nil_prefix
  | cons i x ih =>
    cases y with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons j y =>
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact Or.inr (Or.inr (Or.inl ⟨[],i,j,x,y,rfl,rfl,lt⟩))
      · rcases ih y with ⟨a,e⟩|⟨a,e⟩|⟨s,u,v,a,b,e,f,l⟩|⟨s,u,v,a,b,e,f,l⟩
        · exact Or.inl ⟨a,congrArg (i :: ·) e⟩
        · exact Or.inr (Or.inl ⟨a,congrArg (i :: ·) e⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨i::s,u,v,a,b,congrArg (i :: ·) e,congrArg (i :: ·) f,l⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨i::s,u,v,a,b,congrArg (i :: ·) e,congrArg (i :: ·) f,l⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨[],j,i,y,x,rfl,rfl,gt⟩))
def word (h : ℕ) (l : List (Fin d)) (hl : l.length ≤ h) : Addr d h :=
  ⟨l.reverse,by simpa using hl⟩
@[simp] theorem word_rev {l : List (Fin d)} {hl : l.length ≤ h} :
    (word h l hl).val.reverse = l := List.reverse_reverse l
@[simp] theorem word_len {l : List (Fin d)} {hl : l.length ≤ h} :
    (word h l hl).val.length = l.length := List.length_reverse
theorem Weak.comparable (w : Weak g L Y d h) (uni : w.Uniform)
    (ne : ∀ x, (L x).Nonempty) (hk : g.G.cliqueNum ≤ k)
    (hd : 2*number k m ≤ d) (no : ¬ Obtained g L Y m)
    (x y : Addr d h) (e : g.G.Adj (w.f x) (w.f y)) :
    x.val.reverse <+: y.val.reverse ∨ y.val.reverse <+: x.val.reverse := by
  have fork {u v : Addr d h} (f : forked u.val.reverse v.val.reverse)
      (edge : g.G.Adj (w.f u) (w.f v)) : False := by
    obtain ⟨s,i,j,a,b,eu,ev,lt⟩ := f
    have bound (l : List (Fin d)) (p : Fin d) (z : Addr d h)
        (eq : z.val.reverse = s ++ p::l) (r : Fin d) : (s ++ r::l).length ≤ h := by
      have hs : z.val.reverse.length ≤ h := by simpa using z.property
      rw [eq] at hs
      simpa using hs
    let early : Fin (number k m) → Fin d := fun n => ⟨n,by omega⟩
    let late : Fin (number k m) → Fin d := fun n => ⟨number k m + n,by omega⟩
    let X := fun n => word h _ (bound a i u eu (early n))
    let Z := fun n => word h _ (bound b j v ev (late n))
    apply no
    apply w.cross ne hk X Z
    · intro n r he
      have e' := congrArg (fun z : Addr d h => z.val.reverse) he
      simp only [X,word_rev] at e'
      exact Fin.ext (congrArg (@Fin.val d) (List.cons.inj (List.append_cancel_left e')).1)
    · intro n r he
      have e' := congrArg (fun z : Addr d h => z.val.reverse) he
      simp only [Z,word_rev] at e'
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val
        (List.cons.inj (List.append_cancel_left e')).1))
    · intro n r
      have src : Pattern s (i::a) (j::b) u v :=
        ⟨eu,ev,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,lt⟩)⟩
      have tgt : Pattern s (early n :: a) (late r :: b) (X n) (Z r) :=
        ⟨word_rev,word_rev,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,by
          change n.val < number k m + r.val
          omega⟩)⟩
      exact (uni src tgt rfl rfl rfl).mp edge
  rcases wordCases x.val.reverse y.val.reverse with p|p|p|p
  · exact Or.inl p
  · exact Or.inr p
  · exact (fork p e).elim
  · exact (fork p e.symm).elim
def Weak.links (w : Weak g L Y d h) (i j : ℕ) : Prop :=
  ∃ x y, x.val.length = i ∧ y.val.length = j ∧ x.val.reverse <+: y.val.reverse ∧
    g.G.Adj (w.f x) (w.f y)
theorem Weak.link_iff (w : Weak g L Y d h) (uni : w.Uniform)
    {x y : Addr d h} (p : x.val.reverse <+: y.val.reverse) :
    w.links x.val.length y.val.length ↔ g.G.Adj (w.f x) (w.f y) := by
  refine ⟨?_,fun e => ⟨x,y,rfl,rfl,p,e⟩⟩
  rintro ⟨u,v,hu,hv,⟨r,hr⟩,e⟩
  obtain ⟨t,ht⟩ := p
  have src : Pattern u.val.reverse [] r u v :=
    ⟨by simp,hr.symm,Or.inl rfl⟩
  have tgt : Pattern x.val.reverse [] t x y :=
    ⟨by simp,ht.symm,Or.inl rfl⟩
  have eq : r.length = t.length := by
    have a := congrArg List.length hr
    have b := congrArg List.length ht
    simp only [List.length_append,List.length_reverse] at a b
    omega
  exact (uni src tgt (by simpa using hu) rfl eq).mp e
theorem Weak.consec (w : Weak g L Y d h) (c : Fin d) (i : ℕ) (hi : i < h) :
    w.links i (i+1) := by
  let x : Addr d h := ⟨List.replicate i c,by simp; omega⟩
  let y : Addr d h := ⟨c :: x.val,by simp [x]; omega⟩
  exact ⟨x,y,by simp [x],by simp [x,y],by simp [y],
    w.edge _ _ (Or.inr ⟨c,rfl⟩)⟩
theorem Weak.few (w : Weak g L Y d h) (uni : w.Uniform)
    (ne : ∀ x, (L x).Nonempty) (hk : g.G.cliqueNum ≤ k)
    (hd : number k m ≤ d) (no : ¬ Obtained g L Y m)
    (c : Fin d) (j : ℕ) (hj : j ≤ h) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < j ∧ w.links i j) : S.card ≤ number k m := by
  classical
  by_contra! thick
  have pos : 0 < j := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt thick)
    exact Nat.zero_lt_of_lt (hs i hi).1
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (number k m)) ≤ Fintype.card S by
      rw [Fintype.card_fin,Fintype.card_coe]; exact thick.le)
  let X := fun i => word h (List.replicate (e i).val c)
    (by rw [List.length_replicate]; exact (hs _ (e i).property).1.le.trans hj)
  let Z := fun i : Fin (number k m) => word h (List.replicate (j-1) c ++ [i.castLE hd])
    (by simp; omega)
  have lenX (i) : (X i).val.length = (e i).val := by simp [X]
  have lenZ (i) : (Z i).val.length = j := by simp [Z]; omega
  apply no
  apply w.cross ne hk X Z
  · intro i l eq
    apply e.injective
    apply Subtype.ext
    rw [← lenX,← lenX,eq]
  · intro i l eq
    have eq' := congrArg (fun z : Addr d h => z.val.reverse) eq
    simp only [Z,word_rev] at eq'
    exact Fin.ext (congrArg (@Fin.val d) (List.cons.inj (List.append_cancel_left eq')).1)
  · intro i l
    obtain ⟨lt,link⟩ := hs _ (e i).property
    have pre : (X i).val.reverse <+: (Z l).val.reverse := by
      simp only [X,Z,word_rev]
      refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
      refine ⟨List.replicate (j-1-(e i).val) c,?_⟩
      rw [← List.replicate_add, Nat.add_sub_of_le (by omega)]
    apply (w.link_iff uni pre).mp
    rw [lenX,lenZ]
    exact link
section Skip
variable {D j : ℕ} (hd : d ≤ D) (c : Fin D) (p : ℕ → ℕ)
def expand : List (Fin d) → List (Fin D)
  | [] => List.replicate (p 0) c
  | i::x => expand x ++ i.castLE hd :: List.replicate (p (x.length+1) - (p x.length+1)) c
theorem expand_len (hp : StrictMono p) (x : List (Fin d)) :
    (expand hd c p x).length = p x.length := by
  induction x with
  | nil => simp [expand]
  | cons i x ih =>
    have lt : p x.length < p (x.length + 1) := hp (Nat.lt_succ_self x.length)
    simp only [expand,List.length_append,List.length_cons,List.length_replicate,ih]
    omega
theorem expand_inj (hp : StrictMono p) : Function.Injective (expand hd c p) := by
  intro x y eq
  have len := hp.injective (show p x.length = p y.length by rw [← expand_len hd c p hp,eq,
    expand_len hd c p hp])
  induction x generalizing y with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons i x ih =>
    cases y with
    | nil => simp at len
    | cons r y =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [expand] at eq
      obtain ⟨hx,hi⟩ := List.append_inj eq (by rw [expand_len hd c p hp,expand_len hd c p hp,len])
      rw [Fin.castLE_injective _ (List.cons.inj hi).1,ih hx len]
theorem expand_parent (hp : StrictMono p) (x y : List (Fin d)) (len : y.length = x.length+1)
    (pre : expand hd c p x <+: expand hd c p y) : ∃ i, y = i::x := by
  cases y with
  | nil => simp at len
  | cons i y =>
    simp only [List.length_cons,Nat.succ.injEq] at len
    have hp' : expand hd c p y <+: expand hd c p (i::y) := List.prefix_append _ _
    have eq := List.prefix_iff_eq_take.mp pre
    rw [show (expand hd c p x).length = (expand hd c p y).length by
      rw [expand_len hd c p hp,expand_len hd c p hp,len],
      ← List.prefix_iff_eq_take.mp hp'] at eq
    exact ⟨i,congrArg (i :: ·) (expand_inj hd c p hp eq).symm⟩
include hd c in
theorem Weak.extract (w : Weak g L Y D h) (uni : w.Uniform)
    (ne : ∀ x, (L x).Nonempty)
    (chain : ∀ x y, g.G.Adj (w.f x) (w.f y) →
      x.val.reverse <+: y.val.reverse ∨ y.val.reverse <+: x.val.reverse)
    (hp : StrictMono p) (bound : p j ≤ h)
    (path : ∀ i r, i < r → r ≤ j → (w.links (p i) (p r) ↔ r = i+1)) :
    Private g.G L d j := by
  let u := fun x : Addr d j => word h (expand hd c p x.val)
    (by rw [expand_len hd c p hp]; exact (hp.monotone x.property).trans bound)
  have rev (x) : (u x).val.reverse = expand hd c p x.val := word_rev
  have len (x) : (u x).val.length = p x.val.length := word_len.trans (expand_len hd c p hp _)
  have inj : Function.Injective u := by
    intro x y e
    apply Subtype.ext
    apply expand_inj hd c p hp
    rw [← rev,← rev,e]
  have down {x y : Addr d j} (e : g.G.Adj (w.f (u x)) (w.f (u y)))
      (pre : (u x).val.reverse <+: (u y).val.reverse) : ∃ i, y.val = i::x.val := by
    have le := pre.length_le
    rw [List.length_reverse,List.length_reverse,len,len] at le
    have lt : x.val.length < y.val.length := by
      apply hp.lt_iff_lt.mp
      apply lt_of_le_of_ne le
      intro eq
      have eq' := pre.eq_of_length (by rw [List.length_reverse,List.length_reverse,len,len,eq])
      exact e.ne (congrArg w.f (Subtype.ext (List.reverse_injective eq')))
    have link := (w.link_iff uni pre).mpr e
    rw [len,len] at link
    rw [rev,rev] at pre
    exact expand_parent hd c p hp _ _ ((path _ _ lt y.property).mp link) pre
  have edge {x y : Addr d j} (step : ∃ i, y.val = i::x.val) :
      g.G.Adj (w.f (u x)) (w.f (u y)) := by
    obtain ⟨i,hi⟩ := step
    have pre : (u x).val.reverse <+: (u y).val.reverse := by
      rw [rev,rev,hi]; exact List.prefix_append _ _
    apply (w.link_iff uni pre).mp
    rw [len,len]
    have eq : y.val.length = x.val.length+1 := by rw [hi]; rfl
    exact (path _ _ (by omega) y.property).mpr eq
  refine ⟨⟨⟨w.f ∘ u,(w.inj ne).comp inj⟩,?_⟩,fun x _ y n => w.sep _ _ (inj.ne n)⟩
  intro x y
  change g.G.Adj (w.f (u x)) (w.f (u y)) ↔ _
  constructor
  · intro e
    rcases chain _ _ e with pre|pre
    · exact Or.inr (down e pre)
    · exact Or.inl (down e.symm pre)
  · rintro (step|step)
    · exact (edge step).symm
    · exact edge step
end Skip
theorem claim7 (a : Normal T k F β) (lb : ListBound T) : Claim7 F h := by
  classical
  intro d hd t b m
  let D := d + 2 * number k m
  let H := (number k m + 1)^(h+1) + 1
  let c : Fin D := ⟨0,by unfold D; omega⟩
  obtain ⟨n,grow'⟩ := growUniform a lb D H b t
  refine ⟨(2*m+1)+(2*m+1),n,by omega,?_⟩
  intro g hg A L width ne tr bad Y big
  obtain ⟨w,uni⟩ := grow' _ hg _ width tr Y big
  change Obtained g L Y m
  by_contra no
  have comp := w.comparable uni ne (a.clique g hg) (by unfold D; omega) no
  have few := w.few uni ne (a.clique g hg) (by unfold D; omega) no c
  obtain ⟨p,hp,bound,path⟩ := depthPath (number k m) (h+1) H (Nat.lt_succ_self _)
    w.links (w.consec c) few
  exact bad (w.extract (by unfold D; omega) c p uni ne comp hp bound path)
end Layer
end GS
end
section
namespace GS
open SimpleGraph
variable {W : Type} [Finite W] {T : SimpleGraph W}
theorem lemma6 (ht : T.IsTree) (k a : ℕ) (s : Shadow.System T a)
    (clique : ∀ i, (s.g i).G.cliqueNum ≤ k) : Shadow.Conclusion s :=
  Shadow.lemma6 ht s k clique Sampling.epsilonNet
end GS
end

/-! Bridge for step H3 of GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R2.
Roots in the port: `GS.vertexZero`, `GS.Layer.vertexStep`, `GS.Layer.fromClaim7`, `GS.Layer.claim7`,
`GS.lemma6`. -/

namespace GSBridge
open SimpleGraph GS

theorem colorable_iff {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) (n : ℕ) :
    (G.induce S).Colorable n ↔ χ G S ≤ n := by
  rw [chi_le, paint_iff]

theorem full_eq (d h : ℕ) :
    fromRel (fun x y : {l : List (Fin (d + 2)) // l.length ≤ h} ↦ x.1.tail = y.1) =
      Full (d + 2) h := by
  have key : ∀ x y : Addr (d + 2) h, x ≠ y → x.1.tail = y.1 → ∃ a, x.1 = a :: y.1 := by
    rintro ⟨_ | ⟨a, l⟩, hx⟩ y ne e
    · exact absurd (Subtype.ext e) ne
    · exact ⟨a, congrArg (a :: ·) e⟩
  ext x y
  rw [fromRel_adj]
  constructor
  · rintro ⟨ne, e | e⟩
    · exact Or.inl (key x y ne e)
    · exact Or.inr (key y x ne.symm e)
  · intro e
    refine ⟨(Full (d + 2) h).ne_of_adj e, ?_⟩
    rcases e with ⟨a, e⟩ | ⟨a, e⟩
    · exact Or.inl (by rw [e]; rfl)
    · exact Or.inr (by rw [e]; rfl)

/-- The class `C` of the steps, on bundled graphs. -/
def Cls {W : Type} (T : SimpleGraph W) (k : ℕ) (β : ℕ → ℕ) (g : Graph) : Prop :=
  ¬T ⊴ g.G ∧ g.G.CliqueFree k ∧ ∀ (S : Set g.V) t,
    (g.G.induce {x | x ∉ S ∧ (S ∩ g.G.neighborSet x).ncard ∈ Set.Icc 1 t}).Colorable (β t)

variable {W : Type} {T : SimpleGraph W} {k : ℕ} {β : ℕ → ℕ}

theorem normal (many : Many (Cls T k β)) : Normal T (k - 1) (Cls T k β) β := by
  have hk : 0 < k := by
    obtain ⟨g, hg, _⟩ := many 0
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd hg.2.1 (by simp [CliqueFree, isNClique_zero])
    · exact hk
  refine ⟨many, fun g hg S => ?_, fun g hg => hg.1, fun g hg => ?_, fun g hg S t => ?_⟩
  · have inc := subContained g S
    refine ⟨fun h => hg.1 (h.trans inc), hg.2.1.comap inc.isContained, fun U t => ?_⟩
    have sp : Sparse g β := fun U t => (colorable_iff _ _ _).mp (hg.2.2 U t)
    exact (colorable_iff _ _ _).mpr (pullSparse (Classical.choice inc) sp U t)
  · exact (clique_iff _ _).mpr (by rw [Nat.sub_add_cancel hk]; exact hg.2.1)
  · exact (colorable_iff _ _ _).mp (hg.2.2 S t)

section Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)

/-- The conclusion of the cover property for a block system. -/
theorem result_iff {d h K : ℕ} {R : SimpleGraph (Addr (d + 2) h)} (e : R = Full (d + 2) h) :
    p.Result (d + 2) h K ↔
    ∃ i, ∃ f : R ↪g g.G, (∀ u, f u ∈ p.X ∨ ∃ b, f u = p.pos (b, i)) ∧ ∀ u, u.1.length = h →
      f u ∈ p.X ∧ K < p.ρ {b ∈ p.support (f u) | ∀ v ≠ u, f v ∈ p.X → b ∉ p.support (f v)} := by
  subst e
  have key : ∀ (f : Full (d + 2) h ↪g g.G) u, p.kept (Set.range f ∩ p.X) (f u) =
      {b ∈ p.support (f u) | ∀ v ≠ u, f v ∈ p.X → b ∉ p.support (f v)} := by
    intro f u
    ext b
    refine and_congr_right fun _ => ⟨fun q v ne hv => q _ ⟨⟨v, rfl⟩, hv⟩ (f.injective.ne ne), ?_⟩
    rintro q _ ⟨⟨v, rfl⟩, hv⟩ ne
    exact q v (fun e => ne (congrArg f e)) hv
  unfold Blocks.Result
  simp only [key]

theorem support_eq (x : g.V) : p.support x = ⋃ i, {b | g.G.Adj x (p.pos (b, i))} := by
  ext b
  simp [Blocks.support]

theorem rows_eq (U : Set p.B) : p.rows U = {y ∈ p.X | ¬Disjoint U (p.support y)} := by
  ext y
  simp [Blocks.rows, Set.not_disjoint_iff]

theorem lost_eq (U : Set p.B) (i : Fin r) : p.rows U \ p.rowsAt U i =
    {x ∈ p.X | ¬Disjoint U (p.support x) ∧ Disjoint U {b | g.G.Adj x (p.pos (b, i))}} := by
  rw [rows_eq]
  ext y
  simp only [Blocks.rowsAt, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hy, a⟩, b⟩
    exact ⟨hy, a, Set.disjoint_left.mpr fun c hc e => b ⟨hy, c, hc, e⟩⟩
  · rintro ⟨hy, a, b⟩
    exact ⟨⟨hy, a⟩, fun ⟨_, c, hc, e⟩ => Set.disjoint_left.mp b hc e⟩

theorem regular_iff {σ : ℕ} {w : ℕ → ℕ} : p.Regular σ w ↔
    (∀ x ∈ p.X, (g.G.induce {y ∈ p.X | ¬Disjoint (p.support x) (p.support y)}).Colorable σ) ∧
    (∀ U i, (g.G.induce {x ∈ p.X | ¬Disjoint U (p.support x) ∧
      Disjoint U {b | g.G.Adj x (p.pos (b, i))}}).Colorable σ) ∧
    ∀ U, ∀ t < p.ρ U, ∃ D ⊆ U, D.ncard ≤ w t ∧ t < p.ρ D := by
  unfold Blocks.Regular
  simp only [colorable_iff, lost_eq]
  simp only [rows_eq]
  exact and_congr_right fun _ => and_congr_right fun _ => forall_comm

theorem rho_empty : p.ρ ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((p.card ∅).trans (by simp))

end Blocks

/-- The covering property as it stands in the steps, with a marking if `z` holds. -/
def Q (T : SimpleGraph W) (k : ℕ) (β : ℕ → ℕ) (z : Prop) (h : ℕ) : Prop :=
  ∀ d r s (w : ℕ → ℕ), ∃ n, ∀ {V B : Type} [Finite V] (G : SimpleGraph V)
  (X : Set V) (p : B × Fin r ↪ V) (ρ : Set B → ℕ),
  let c {V : Type} (G : SimpleGraph V) n Y := (G.induce Y).Colorable n
  let e i x := {b | G.Adj x (p (b, i))}
  let N x := ⋃ i, e i x
  (¬T ⊴ G ∧ G.CliqueFree k ∧
    ∀ S t, c G (β t) {x | x ∉ S ∧ (S ∩ G.neighborSet x).ncard ∈ Set.Icc 1 t}) →
  (∀ j, p j ∉ X) → (∀ i b, e i (p (b, i)) = ∅) →
  (ρ ∅ = 0 ∧ Monotone ρ ∧ ∀ U W, ρ (U ∪ W) ≤ ρ U + ρ W) →
  (∀ U, ρ U ≤ U.ncard ∧ ∀ t < ρ U, ∃ D ⊆ U, D.ncard ≤ w t ∧ t < ρ D) →
  (∀ x ∈ X, c G s {y ∈ X | ¬Disjoint (N x) (N y)}) →
  (∀ U i, c G s {x ∈ X | ¬Disjoint U (N x) ∧ Disjoint U (e i x)}) →
  ¬c G n X → (∀ x ∈ X, n < ρ (N x)) →
  (z → ∃ J : B → Finset ℕ, let κ E Y := c G s {x ∈ Y | s < ρ (E ∩ N x)}
   (∀ b, (J b).card ∈ Set.Icc 1 s) ∧ (∀ q, κ {b | q ∈ J b} X) ∧
   ∀ i E, ∀ S ⊆ X, G.IsIndepSet S →
    (∀ x ∈ S, ∃ D ⊆ E ∩ e i x, D.ncard = s ∧ D.PairwiseDisjoint J) →
    κ (⋃ x ∈ S, e i x) {y ∈ X | (∀ x ∈ S, ¬G.Adj x y) ∧ Disjoint E (e i y)}) →
  ∃ i, ∃ f : fromRel (fun x y : {l : List (Fin (d + 2)) // l.length ≤ h} ↦ x.1.tail = y.1) ↪g G,
   (∀ u, f u ∈ X ∨ ∃ b, f u = p (b, i)) ∧ ∀ u, u.1.length = h →
   f u ∈ X ∧ s < ρ {b ∈ N (f u) | ∀ v ≠ u, f v ∈ X → b ∉ N (f v)}

/-- A block system in the sense of the steps gives a `Blocks`. -/
def mk {V B : Type} [fV : Finite V] (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) (X : Set V)
    (p : B × Fin r ↪ V) (ρ : Set B → ℕ) (out : ∀ j, p j ∉ X)
    (ind : ∀ i b, {a | G.Adj (p (b, i)) (p (a, i))} = ∅)
    (mono : Monotone ρ) (sub : ∀ U W, ρ (U ∪ W) ≤ ρ U + ρ W) (card : ∀ U, ρ U ≤ U.ncard) :
    Blocks ⟨V, fV, G⟩ r where
  X := X
  B := B
  fin := Finite.of_injective (fun b => p (b, ⟨0, hr⟩)) fun _ _ e =>
    congrArg Prod.fst (p.injective e)
  pos := p
  outside := out
  independent i a b e := Set.eq_empty_iff_forall_notMem.mp (ind i a) b e
  ρ := ρ
  mono := mono
  subadd := sub
  card := card

/-- `Cover` gives the covering property, whatever the markings. -/
theorem ofCover {z : Prop} {h : ℕ} (c : Cover (Cls T k β) h) : Q T k β z h := by
  intro d r s w
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨0, ?_⟩
    intro V B _ G X p ρ c' e N _ _ _ hM _ _ _ big hρ _
    exfalso
    apply big
    have : X = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
      have := hρ x hx
      have hN : N x = ∅ := by simp [N]
      rw [hN, hM.1] at this
      exact lt_irrefl _ this
    subst this
    exact (colorable_iff _ _ _).mpr (chi_zero G).le
  · obtain ⟨n, hn⟩ := c (d + 2) (by omega) r hr s s w
    refine ⟨n, ?_⟩
    intro V B fV G X p ρ c' e N hC out ind hM hc h1 h2 big hρ _
    let b := mk G hr X p ρ out ind hM.2.1 hM.2.2 fun U => (hc U).1
    have hN : b.support = N := funext (support_eq b)
    have res := hn ⟨V, fV, G⟩ hC b ((regular_iff b).mpr ⟨by rw [hN]; exact h1,
      by rw [hN]; exact h2, fun U => (hc U).2⟩)
      (lt_of_not_ge fun q => big ((colorable_iff _ _ _).mpr q)) (by rw [hN]; exact hρ)
    have res := (result_iff b (full_eq d h)).mp res
    rw [hN] at res
    exact res

/-- The covering property without markings gives `Cover`. -/
theorem toCover {h : ℕ} (q : Q T k β False h) : Cover (Cls T k β) h := by
  intro d hd r hr σ K w
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨n, hn⟩ := q d r (max σ K) w
  refine ⟨n, fun g hC p reg big hρ => ?_⟩
  have := g.fin
  obtain ⟨h1, h2, h3⟩ := (regular_iff p).mp reg
  have hN := funext (support_eq p)
  rw [hN] at h1 h2 hρ
  obtain ⟨i, f, a, b⟩ := hn g.G p.X p.pos p.ρ hC p.outside
    (fun i b => Set.eq_empty_iff_forall_notMem.mpr fun a e => p.independent i b a e)
    ⟨rho_empty p, p.mono, p.subadd⟩ (fun U => ⟨p.card U, h3 U⟩)
    (fun x hx => (h1 x hx).mono (le_max_left _ _)) (fun U i => (h2 U i).mono (le_max_left _ _))
    (fun c => big.not_ge ((colorable_iff _ _ _).mp c)) hρ False.elim
  refine (result_iff p (full_eq d h)).mpr ⟨i, f, a, fun u hu => ⟨(b u hu).1, ?_⟩⟩
  rw [hN]
  exact (le_max_right _ _).trans_lt (b u hu).2

/-- The vertex property as it stands in the steps. -/
def P (T : SimpleGraph W) (k : ℕ) (β : ℕ → ℕ) (h : ℕ) : Prop :=
  ∀ d b, ∃ n, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),
  (¬T ⊴ G ∧ G.CliqueFree k ∧
    ∀ S t, (G.induce {x | x ∉ S ∧ (S ∩ G.neighborSet x).ncard ∈ Set.Icc 1 t}).Colorable (β t)) →
  ¬G.Colorable n → (∀ x, (L x).card ≤ b) → (∀ a, (G.induce {x | a ∈ L x}).Colorable b) →
  ∃ f : fromRel (fun x y : {l : List (Fin (d + 2)) // l.length ≤ h} ↦ x.1.tail = y.1) ↪g G,
    ∀ x y, x.1.length = h → x ≠ y → Disjoint (L (f x)) (L (f y))

theorem ofVertex {h : ℕ} (v : Vertex (Cls T k β) h) : P T k β h := by
  intro d b
  obtain ⟨n, hn⟩ := v (d + 2) (by omega) b b
  refine ⟨n, ?_⟩
  intro V A fV G L hC big width tr
  obtain ⟨f, hf⟩ := hn ⟨V, fV, G⟩ hC (lt_of_not_ge fun c => big ((chi_univ G n).mp c)) L width
    fun a => (colorable_iff _ _ _).mp (tr a)
  rw [full_eq]
  exact ⟨f, fun x y hx ne => hf x hx y ne⟩

end GSBridge

open SimpleGraph GS GSBridge in
theorem OMA.solution : OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R2.H3 := by
  classical
  intro W _ T k β ht lists c M C R P' Q' h below
  have lb : ListBound T := by
    intro r b
    obtain ⟨n, hn⟩ := lists r b
    exact ⟨n, fun G L free width tr hit =>
      hn G L free width (fun a => (colorable_iff _ _ _).mpr (tr a)) hit⟩
  suffices v : Vertex (Cls T k β) h from ofVertex v
  by_cases many : Many (Cls T k β)
  · cases h with
    | zero => exact vertexZero _
    | succ h =>
      have norm := normal many
      refine Layer.vertexStep norm
        (Layer.fromClaim7 norm (lemma6 ht (k - 1)) (Layer.claim7 norm lb)) (toCover ?_)
      intro d r s w
      obtain ⟨n, hn⟩ := below h (Nat.lt_succ_self h) d r s w
      exact ⟨n, fun G X p ρ a b c d e f g i j _ => hn G X p ρ a b c d e f g i j⟩
  · unfold Many at many
    push Not at many
    obtain ⟨n, hn⟩ := many
    exact fun d _ r b => ⟨n, fun g hg big => absurd big (hn g hg).not_gt⟩
