import FormalConjectures.ErdosProblems.«1013»
import Mathlib

/-!
# An asymptotic equivalent by square samples of a signed cover polynomial
Erdős Problem 1013, part i. https://www.erdosproblems.com/1013
Proof by @asieke with GPT-6.3 Astra.

For K ≥ 2, evaluate the following integer products at orders N = t²
for t = 0,1,... . Let s be the number of nonzero products before the
first zero. The loop has a preset cutoff of 2^⌈K/2⌉, by Mycielski's
construction. We prove

    (s − 1)² < h₃(K) ≤ s²,

and h₃(K) is asymptotic to the arithmetic function s². Thus one only
samples about √h₃(K) orders. Each product is quite costly. The formula
does not give a simple elementary growth law or settle the consecutive
ratio in part ii.

Split the ordered positions in half. In each half, take binary upper
triangular masks free of triples. For each pair of masks, crossing cells
conflict if they share a row and their columns are linked or conversely.
Branch on a smallest closed neighborhood, deleting a chosen cell and
its neighbors as in the Moon–Moser argument. This covers every maximal
conflict-free crossing and suffices by monotonicity. The factor count F
satisfies

    F³ ≤ 2^(3(⌊a²/2⌋ + ⌊b²/2⌋)) 3^(ab)

for half sizes a,b. In particular F^15 ≤ 2^(23 r²) at N = 2r, giving
a leading binary exponent at most (23/60) N² for the number of factors.
This bounds the number of factors, not bit complexity.

For each resulting mask, let d(T) count submasks of the complement
of T with no linked pair. The factor in the product is the integer

    Σ_T (−1)^|T| d(T)^(K−1).

It counts ordered covers by unlinked sets by inclusion-exclusion.
Its vanishing eliminates the variables for color assignments. Finally,
the maximal colorable induced part of any obstruction can be increased
by one vertex, at which point exactly K colors are needed.
-/

open Finset
namespace Cross1013
variable {V : Type} [LinearOrder V]
variable (r : V → V → Bool)

def block (s : Finset V) (x : V) := s.filter fun y => y = x ∨ r x y

def pivots (s : Finset V) :=
  s.filter fun x => ∀ y ∈ s, (block r s x).card ≤ (block r s y).card

lemma pivot_nonempty {s : Finset V} (hs : s.Nonempty) : (pivots r s).Nonempty := by
  obtain ⟨x,hx,h⟩ := s.exists_min_image (fun y => (block r s y).card) hs
  exact ⟨x,mem_filter.mpr ⟨hx,h⟩⟩

def branches (s : Finset V) :=
  if h : (pivots r s).Nonempty then block r s ((pivots r s).min' h) else ∅

lemma branches_subset (s : Finset V) : branches r s ⊆ s := by
  unfold branches
  split
  · exact filter_subset _ _
  · exact empty_subset _

lemma branch_min {s : Finset V} {x : V} (hx : x ∈ s) :
    (branches r s).card ≤ (block r s x).card := by
  have h := pivot_nonempty r (s := s) ⟨x,hx⟩
  rw [branches,dif_pos h]
  exact (mem_filter.mp (min'_mem _ h)).2 x hx

def listings : ℕ → Finset V → Finset (Finset V)
  | 0, _ => {∅}
  | k + 1, s =>
    if s = ∅ then {∅} else
      (branches r s).biUnion fun x =>
        (listings k (s \ block r s x)).image (insert x)

lemma self_block {s : Finset V} {x : V} (hx : x ∈ s) : x ∈ block r s x :=
  mem_filter.mpr ⟨hx,Or.inl rfl⟩

lemma smaller {s : Finset V} {x : V} (hx : x ∈ s) :
    (s \ block r s x).card < s.card := by
  apply card_lt_card
  exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 (self_block r hx)⟩

def Tight (s t : Finset V) : Prop :=
  t ⊆ s ∧ (∀ x ∈ t, ∀ y ∈ t, r x y = false) ∧
    ∀ x ∈ s, ∃ y ∈ t, y = x ∨ r x y = true

lemma complete (sym : ∀ x y, r x y = r y x) {s t : Finset V} {k : ℕ}
    (h : Tight r s t) (hs : s.card ≤ k) : t ∈ listings r k s := by
  induction k generalizing s t with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    have ht := subset_empty.mp (he ▸ h.1 : t ⊆ ∅)
    simp [listings,ht]
  | succ k ih =>
    by_cases he : s = ∅
    · have ht := subset_empty.mp (he ▸ h.1 : t ⊆ ∅)
      simp [listings,he,ht]
    rw [listings,if_neg he]
    have hp := pivot_nonempty r (nonempty_iff_ne_empty.mpr he)
    obtain ⟨x,hx,hit⟩ := h.2.2 _ (mem_filter.mp (min'_mem _ hp)).1
    have hbr : x ∈ branches r s := by
      rw [branches, dif_pos hp]
      exact mem_filter.mpr ⟨h.1 hx,hit⟩
    refine mem_biUnion.mpr ⟨x,hbr,mem_image.mpr ⟨t.erase x,?_,insert_erase hx⟩⟩
    apply ih _ (Nat.le_of_lt_succ ((smaller r (h.1 hx)).trans_le hs))
    refine ⟨?_,?_,?_⟩
    · intro y hy
      obtain ⟨hne,hy'⟩ := mem_erase.mp hy
      exact mem_sdiff.mpr ⟨h.1 hy',fun hyb => by
        have := (mem_filter.mp hyb).2.resolve_left hne
        simp [h.2.1 x hx y hy'] at this⟩
    · exact fun a ha b hb => h.2.1 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
    · intro a ha
      obtain ⟨ha',hno⟩ := mem_sdiff.mp ha
      obtain ⟨b,hb,hrel⟩ := h.2.2 _ ha'
      refine ⟨b,mem_erase.mpr ⟨?_,hb⟩,hrel⟩
      intro e
      subst b
      exact hno (mem_filter.mpr ⟨ha',by simpa [eq_comm (a := x) (b := a),sym x a] using hrel⟩)

lemma branch_ineq (d : ℕ) : d ^ 3 ≤ 3 ^ d := by
  by_cases hd : d < 3
  · interval_cases d <;> decide
  push Not at hd
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ 3 d]
    have h : (d+1)^3 ≤ 3*d^3 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
      nlinarith [Nat.zero_le (a^3)]
    exact h.trans (by simpa [mul_comm] using Nat.mul_le_mul_left 3 ih)

lemma leaf_bound (s : Finset V) (k : ℕ) : (listings r k s).card^3 ≤ 3^s.card := by
  induction k generalizing s with
  | zero => simp only [listings,card_singleton,one_pow]; exact Nat.one_le_pow _ _ (by decide)
  | succ k ih =>
    by_cases he : s = ∅
    · simp [listings,he]
    rw [listings, if_neg he]
    let d := (branches r s).card
    let cost := fun x => (listings r k (s \ block r s x)).card
    have hb : (branches r s).Nonempty := by
      have hp := pivot_nonempty r (nonempty_iff_ne_empty.mpr he)
      rw [branches, dif_pos hp]
      exact ⟨_,self_block r (mem_filter.mp (min'_mem _ hp)).1⟩
    obtain ⟨x,hx,hm⟩ := exists_max_image _ cost hb
    have b : d + (s \ block r s x).card ≤ s.card := by
      have h := branch_min r (branches_subset r s hx)
      rw [card_sdiff_of_subset (show block r s x ⊆ s from filter_subset _ _)]
      have := card_le_card (show block r s x ⊆ s from filter_subset _ _)
      unfold d
      omega
    apply le_trans (b := (d * cost x)^3)
    · apply Nat.pow_le_pow_left
      apply card_biUnion_le.trans
      simpa [d] using sum_le_sum (s := branches r s)
        (f := fun y => ((listings r k (s \ block r s y)).image (insert y)).card)
        (g := fun _ => cost x) (fun y hy => card_image_le.trans (hm y hy))
    · rw [mul_pow]
      exact (Nat.mul_le_mul (branch_ineq d) (ih _)).trans (by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) b)

end Cross1013

open Finset SimpleGraph
namespace Cross1013

abbrev Layer (n : ℕ) := Finset (Fin n × Fin n)
abbrev Cell (a b : ℕ) := Fin a ×ₗ Fin b
abbrev Vertex (a b : ℕ) := Fin a ⊕ Fin b

variable {a b : ℕ}

def inside (A : Layer a) (x y : Fin a) : Prop :=
  x ≠ y ∧ ((x,y) ∈ A ∨ (y,x) ∈ A)

instance (A : Layer a) (x y : Fin a) : Decidable (inside A x y) := by
  unfold inside
  infer_instance

lemma flip {A : Layer a} {x y : Fin a} : inside A x y ↔ inside A y x := by
  simp only [inside, ne_comm (a := x) (b := y), or_comm (a := (x,y) ∈ A)]

def clash (A : Layer a) (B : Layer b) (p q : Cell a b) : Bool :=
  decide (((ofLex p).1 = (ofLex q).1 ∧ inside B (ofLex p).2 (ofLex q).2) ∨
    ((ofLex p).2 = (ofLex q).2 ∧ inside A (ofLex p).1 (ofLex q).1))

lemma clash_swap (A : Layer a) (B : Layer b) (p q : Cell a b) :
    clash A B p q = clash A B q p := by
  unfold clash
  simp only [inside]
  grind

def RowFree (A : Layer a) : Prop :=
  ∀ i j k, inside A i j → inside A i k → ¬ inside A j k

instance (A : Layer a) : Decidable (RowFree A) := by
  unfold RowFree
  infer_instance

def fits (A : Layer a) (B : Layer b) (T : Finset (Cell a b)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, clash A B x y = false

instance (A : Layer a) (B : Layer b) (T : Finset (Cell a b)) : Decidable (fits A B T) := by
  unfold fits
  infer_instance

def bit (A : Layer a) (B : Layer b) (T : Finset (Cell a b)) :
    Vertex a b → Vertex a b → Bool
  | .inl x, .inl y => decide (inside A x y)
  | .inr x, .inr y => decide (inside B x y)
  | .inl x, .inr y => decide (toLex (x,y) ∈ T)
  | .inr y, .inl x => decide (toLex (x,y) ∈ T)

def joinRows (A : Layer a) (B : Layer b) (T : Finset (Cell a b)) : SimpleGraph (Vertex a b) where
  Adj x y := bit A B T x y = true
  symm := by
    constructor
    rintro (x|x) (y|y) <;> simp [bit]
    all_goals exact flip.mp
  loopless := by
    constructor
    rintro (x|x) <;> simp [bit,inside]

lemma clean {A : Layer a} {B : Layer b} {T : Finset (Cell a b)}
    (hA : RowFree A) (hB : RowFree B) (ht : fits A B T) :
    (joinRows A B T).CliqueFree 3 := by
  have h₁ (i j : Fin a) (k : Fin b) (hij : inside A i j)
      (hi : toLex (i,k) ∈ T) (hj : toLex (j,k) ∈ T) : False := by
    have := ht _ hi _ hj
    simp [clash,hij] at this
  have h₂ (i : Fin a) (j k : Fin b) (hjk : inside B j k)
      (hj : toLex (i,j) ∈ T) (hk : toLex (i,k) ∈ T) : False := by
    have := ht _ hj _ hk
    simp [clash,hjk] at this
  intro s hs
  obtain ⟨x,y,z,p,q,r,_⟩ := is3Clique_iff.mp hs
  rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z <;>
    simp only [joinRows,bit,decide_eq_true_eq] at p q r
  · exact hA x y z p q r
  · exact h₁ x y z p q r
  · exact h₁ x z y q p r
  · exact h₂ x y z r p q
  · exact h₁ y z x r p q
  · exact h₂ y x z q p r
  · exact h₂ z x y p q r
  · exact hB x y z p q r

lemma saturate {A : Layer a} {B : Layer b} {T : Finset (Cell a b)} (ht : fits A B T) :
    ∃ U ∈ listings (clash A B) (a*b) univ, T ⊆ U ∧ fits A B U := by
  let F := univ.filter (fun U : Finset (Cell a b) => T ⊆ U ∧ fits A B U)
  obtain ⟨U,hU,hmax⟩ := exists_max_image F card
    ⟨T,mem_filter.mpr ⟨mem_univ _,by rfl,ht⟩⟩
  obtain ⟨sub,hf⟩ := (mem_filter.mp hU).2
  refine ⟨U,complete _ (clash_swap A B) ⟨subset_univ _,hf,?_⟩ ?_,sub,hf⟩
  · intro x _
    by_contra! h
    have hx : x ∉ U := fun hmem => (h x hmem).1 rfl
    have hi : fits A B (insert x U) := by
      intro p hp q hq
      rcases mem_insert.mp hp with ep|hp' <;> rcases mem_insert.mp hq with eq|hq' 
      · rw [ep,eq]; simp [clash,inside]
      · rw [ep]; simpa using (h _ hq').2
      · rw [eq,clash_swap]; simpa using (h _ hp').2
      · exact hf _ hp' _ hq'
    have u := hmax (insert x U)
      (mem_filter.mpr ⟨mem_univ _,sub.trans (subset_insert _ _),hi⟩)
    rw [card_insert_of_notMem hx] at u
    omega
  · rw [card_univ]
    exact le_of_eq ((Fintype.card_congr (ofLex : Cell a b ≃ Fin a × Fin b)).trans (by simp))

end Cross1013

open Finset SimpleGraph
namespace Cross1013
variable {a b : ℕ}

def half (a : ℕ) : Layer a := univ.filter fun p => p.1 < p.2

lemma size_half (a : ℕ) : 2 * (half a).card ≤ a*a := by
  let D : Layer a := univ.filter fun p => p.2 < p.1
  have he : (half a).card = D.card :=
    card_equiv (Equiv.prodComm _ _) (by intro i; simp [D,half])
  have hd : Disjoint (half a) D := by
    rw [Finset.disjoint_left]
    intro p hp hn
    exact (mem_filter.mp hp).2.not_gt (mem_filter.mp hn).2
  have h := card_le_univ (half a ∪ D)
  rw [card_union_of_disjoint hd, ← he, Fintype.card_prod, Fintype.card_fin] at h
  omega

def layers (a : ℕ) := (half a).powerset.filter RowFree

def masks (A : Layer a) (B : Layer b) :=
  (listings (clash A B) (a*b) univ).filter (fits A B)

lemma size_masks (A : Layer a) (B : Layer b) :
    (masks A B).card ^ 3 ≤ 3^(a*b) := by
  have h := leaf_bound (clash A B) univ (a*b)
  rw [card_univ, Fintype.card_congr (ofLex : Cell a b ≃ Fin a × Fin b),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact (Nat.pow_le_pow_left (card_filter_le _ _) _).trans h

lemma no_triangle {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {x y z : V} (h₁ : G.Adj x y) (h₂ : G.Adj x z) (h₃ : G.Adj y z) : False := by
  classical
  exact hG _ (is3Clique_triple_iff.mpr ⟨h₁,h₂,h₃⟩)

open scoped Classical in
noncomputable def encode {V : Type} (G : SimpleGraph V) (f : Fin a → V) :=
  (half a).filter (fun p => G.Adj (f p.1) (f p.2))

lemma decode {V : Type} (G : SimpleGraph V) (f : Fin a → V) (i j : Fin a) :
    inside (encode G f) i j ↔ G.Adj (f i) (f j) := by
  simp only [inside,encode,half,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨_,h⟩|⟨_,h⟩⟩
    · exact h
    · exact h.symm
  intro h
  have hij : i ≠ j := fun e => h.ne (congrArg f e)
  exact ⟨hij, (lt_or_gt_of_ne hij).imp (fun h' => ⟨h',h⟩) (fun h' => ⟨h',h.symm⟩)⟩

lemma valid_layer {V : Type} (G : SimpleGraph V) (hG : G.CliqueFree 3) (f : Fin a → V) :
    encode G f ∈ layers a := by
  classical
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
  intro i j k hij hik hjk
  exact no_triangle hG ((decode G f i j).mp hij) ((decode G f i k).mp hik)
    ((decode G f j k).mp hjk)

lemma extend (G : SimpleGraph (Vertex a b)) (hG : G.CliqueFree 3) :
    ∃ A ∈ layers a, ∃ B ∈ layers b, ∃ U ∈ masks A B, G ≤ joinRows A B U := by
  classical
  let A := encode G Sum.inl
  let B := encode G Sum.inr
  let T := (univ : Finset (Cell a b)).filter fun p =>
    G.Adj (.inl (ofLex p).1) (.inr (ofLex p).2)
  have ht : fits A B T := by
    intro p hp q hq
    have h₁ := (mem_filter.mp hp).2
    have h₂ := (mem_filter.mp hq).2
    rw [clash, decide_eq_false_iff_not]
    rintro (⟨e,h⟩|⟨e,h⟩)
    · rw [e] at h₁
      exact no_triangle hG h₁ h₂ ((decode G Sum.inr _ _).mp h)
    · rw [e] at h₁
      exact no_triangle hG h₁.symm h₂.symm ((decode G Sum.inl _ _).mp h)
  obtain ⟨U,hU,sub,hfit⟩ := saturate ht
  refine ⟨A,valid_layer G hG _,B,valid_layer G hG _,U,mem_filter.mpr ⟨hU,hfit⟩,?_⟩
  rintro (x|x) (y|y) h <;> simp only [joinRows, bit, decide_eq_true_eq]
  · exact (decode G _ _ _).mpr h
  · exact sub (mem_filter.mpr ⟨mem_univ _,h⟩)
  · exact sub (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
  · exact (decode G _ _ _).mpr h

lemma valid {A : Layer a} {B : Layer b} {U : Finset (Cell a b)}
    (ha : A ∈ layers a) (hb : B ∈ layers b) (hu : U ∈ masks A B) :
    (joinRows A B U).CliqueFree 3 :=
  clean (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hu).2

end Cross1013

open Finset SimpleGraph
namespace Cross1013

variable {V : Type} [Fintype V] [DecidableEq V]

def stable (p : V → V → Bool) :=
  (univ : Finset (Finset V)).filter fun s => ∀ x ∈ s, ∀ y ∈ s, p x y = false

def submask (I : Finset (Finset V)) (t : Finset V) :=
  I.filter fun s => Disjoint s t

def sieved (I : Finset (Finset V)) (k : ℕ) : ℤ :=
  ∑ t : Finset V, (-1:ℤ)^t.card * ((submask I t).card : ℤ)^k

def gaps {I : Finset (Finset V)} {k : ℕ} (f : Fin k → ↥I) :=
  (univ : Finset V) \ (univ.biUnion fun i => (f i).val)

lemma avoid_count (I : Finset (Finset V)) (t : Finset V) (k : ℕ) :
    (univ.filter (fun f : Fin k → ↥I => t ⊆ gaps f)).card = (submask I t).card^k := by
  let F := univ.filter fun f : Fin k → ↥I => t ⊆ gaps f
  let g : (Fin k → ↥(submask I t)) → Fin k → ↥I :=
    fun a i => ⟨(a i).val,(mem_filter.mp (a i).property).1⟩
  have inj : Function.Injective g := by
    intro u v e
    funext i
    exact Subtype.ext (congrArg (fun f : Fin k → ↥I => (f i).val) e)
  have eq : F = univ.image g := by
    ext f
    constructor
    · intro h
      have hsub := (mem_filter.mp h).2
      have hd (i : Fin k) : Disjoint (f i).val t := by
        rw [Finset.disjoint_left]
        intro x hx hxt
        exact (mem_sdiff.mp (hsub hxt)).2 (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
      let a : Fin k → ↥(submask I t) :=
        fun i => ⟨(f i).val,mem_filter.mpr ⟨(f i).property,hd i⟩⟩
      exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
    · intro h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hh
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hh
      exact Finset.disjoint_left.mp (mem_filter.mp (a i).property).2 hi hx
  change F.card = _
  rw [eq,card_image_of_injective _ inj]
  simp

lemma cover_formula (I : Finset (Finset V)) (k : ℕ) :
    sieved I k = ((univ : Finset (Fin k → ↥I)).filter fun f => gaps f = ∅).card := by
  have per (t : Finset V) :
      (-1:ℤ)^t.card * ((submask I t).card : ℤ)^k =
        ∑ f : Fin k → ↥I, if t ⊆ gaps f then (-1:ℤ)^t.card else 0 := by
    rw [← sum_filter,sum_const,avoid_count,nsmul_eq_mul,Nat.cast_pow,mul_comm]
  have cancel (f : Fin k → ↥I) :
      (∑ t : Finset V, if t ⊆ gaps f then (-1:ℤ)^t.card else 0) =
        if gaps f = ∅ then 1 else 0 := by
    have e : univ.filter (fun t => t ⊆ gaps f) = (gaps f).powerset := by
      ext; simp
    rw [← sum_filter,e,sum_powerset_neg_one_pow_card]
  unfold sieved
  simp_rw [per]
  rw [sum_comm]
  simp_rw [cancel]
  rw [sum_boole]

lemma coloring_test (p : V → V → Bool) (G : SimpleGraph V)
    (e : ∀ x y, p x y = true ↔ G.Adj x y) (k : ℕ) :
    sieved (stable p) k ≠ 0 ↔ G.Colorable k := by
  classical
  rw [cover_formula,Ne,Nat.cast_eq_zero,← ne_eq,← Nat.pos_iff_ne_zero, card_pos]
  constructor
  · rintro ⟨f,hf⟩
    have hcov := (mem_filter.mp hf).2
    have all (x : V) : ∃ i : Fin k, x ∈ (f i).val := by
      by_contra! ht
      have h : x ∈ gaps f :=
        mem_sdiff.mpr ⟨mem_univ _,fun hx => by
          obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
          exact ht i hi⟩
      simp [hcov] at h
    choose c hc using all
    refine ⟨Coloring.mk c ?_⟩
    intro x y hxy he
    have hx := hc x
    rw [he] at hx
    have ht := (mem_filter.mp (f (c y)).property).2 x hx y (hc y)
    exact Bool.false_ne_true (ht.symm.trans ((e x y).mpr hxy))
  · rintro ⟨c⟩
    let part := fun i => univ.filter fun x => c x = i
    have mem (i : Fin k) : part i ∈ stable p := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx y hy
      have en := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      by_contra! hn
      exact c.valid ((e x y).mp (by simpa using hn)) en
    let f : Fin k → ↥(stable p) := fun i => ⟨part i,mem i⟩
    refine ⟨f,mem_filter.mpr ⟨mem_univ _,eq_empty_of_forall_notMem ?_⟩⟩
    intro x h
    exact (mem_sdiff.mp h).2 (mem_biUnion.mpr
      ⟨c x,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

end Cross1013

open Finset SimpleGraph
namespace Cross1013

def score (k a b : ℕ) : ℤ :=
  ∏ A ∈ layers a, ∏ B ∈ layers b, ∏ U ∈ masks A B, sieved (stable (bit A B U)) k

lemma score_test (k a b : ℕ) :
    score k a b ≠ 0 ↔ ∀ G : SimpleGraph (Vertex a b), G.CliqueFree 3 → G.Colorable k := by
  simp only [score,prod_ne_zero_iff]
  constructor
  · intro h G hG
    obtain ⟨A,ha,B,hb,U,hu,hle⟩ := extend G hG
    exact Colorable.mono_left hle
      ((coloring_test _ (joinRows A B U) (fun _ _ => Iff.rfl) k).mp (h A ha B hb U hu))
  · intro h A ha B hb U hu
    exact (coloring_test _ (joinRows A B U) (fun _ _ => Iff.rfl) k).mpr
      (h _ (valid ha hb hu))

lemma layer_cost (a : ℕ) : (layers a).card ≤ 2^(a*a/2) := by
  unfold layers
  refine (card_filter_le _ _).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (by have := size_half a; omega)

lemma factor_bound (a b : ℕ) :
    (∑ A ∈ layers a, ∑ B ∈ layers b, (masks A B).card)^3 ≤
      2^(3*(a*a/2+b*b/2)) * 3^(a*b) := by
  let s := (layers a) ×ˢ (layers b)
  let f := fun p : Layer a × Layer b => (masks p.1 p.2).card
  rw [← sum_product']
  change (∑ p ∈ s, f p)^3 ≤ _
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨p,hp,hmax⟩ := exists_max_image s f h
  have h₁ : ∑ p ∈ s, f p ≤ 2^(a*a/2+b*b/2) * f p := by
    refine (sum_le_sum (fun q hq => hmax q hq)).trans ?_
    rw [sum_const,smul_eq_mul,pow_add]
    apply Nat.mul_le_mul_right
    unfold s; rw [card_product]
    exact Nat.mul_le_mul (layer_cost a) (layer_cost b)
  refine (Nat.pow_le_pow_left h₁ 3).trans ?_
  rw [mul_pow, ← pow_mul, mul_comm _ 3]
  exact Nat.mul_le_mul_left _ (size_masks p.1 p.2)

end Cross1013

open Finset
namespace Cross1013

lemma balanced_bound (r : ℕ) :
    (∑ A ∈ layers r, ∑ B ∈ layers r, (masks A B).card)^15 ≤ 2^(23*(r*r)) := by
  rw [show 15 = 3*5 from rfl, pow_mul]
  apply (Nat.pow_le_pow_left (factor_bound r r) 5).trans
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (r*r) 5, pow_mul 3]
  have h : (3^5)^ (r*r) ≤ (2^8)^(r*r) := Nat.pow_le_pow_left (by decide) _
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Cross1013

open Finset SimpleGraph
open scoped ENat
namespace Cross1013

variable {V : Type} [Fintype V]

def trim (G : SimpleGraph V) (s : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ s ∧ y ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma carve {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {k : ℕ} (hk : 0 < k) (hn : ¬G.Colorable k) :
    ∃ H : SimpleGraph V, H.CliqueFree 3 ∧ H.chromaticNumber = (↑(k+1:ℕ) : ℕ∞) := by
  classical
  let sets := (univ : Finset (Finset V)).filter fun s => (trim G s).Colorable k
  have empty : ∅ ∈ sets := by
    refine mem_filter.mpr ⟨mem_univ _,⟨Coloring.mk (fun _ => ⟨0,hk⟩) ?_⟩⟩
    intro _ _ h
    exact (notMem_empty _ h.2.1).elim
  obtain ⟨s,hs,hmax⟩ := exists_max_image sets card ⟨_,empty⟩
  obtain ⟨c⟩ := (mem_filter.mp hs).2
  obtain ⟨x,hx⟩ : ∃ x, x ∉ s := by
    by_contra! hall
    exact hn ⟨Coloring.mk c (fun {u v} h => c.valid ⟨h,hall u,hall v⟩)⟩
  refine ⟨trim G (insert x s),?_,?_⟩
  · intro t ht
    obtain ⟨a,b,d,p,q,r,_⟩ := is3Clique_iff.mp ht
    exact no_triangle hG p.1 q.1 r.1
  rw [Nat.cast_succ,chromaticNumber_eq_iff_colorable_not_colorable]
  constructor
  · refine ⟨Coloring.mk (fun y => if y = x then Fin.last k else (c y).castSucc) ?_⟩
    intro u v h
    by_cases hu : u = x
    · have hv := h.1.ne.symm
      rw [hu] at hv
      rw [if_pos hu,if_neg hv]
      exact (Fin.castSucc_ne_last _).symm
    rw [if_neg hu]
    by_cases hv : v = x
    · rw [if_pos hv]; exact Fin.castSucc_ne_last _
    rw [if_neg hv]
    exact (Fin.castSucc_injective _).ne (c.valid
      ⟨h.1,(mem_insert.mp h.2.1).resolve_left hu,(mem_insert.mp h.2.2).resolve_left hv⟩)
  · intro hc
    have bad := hmax _ (mem_filter.mpr ⟨mem_univ _,hc⟩)
    rw [card_insert_of_notMem hx] at bad
    omega

end Cross1013

open Finset SimpleGraph
open scoped ENat
namespace Cross1013

lemma lift_fin {V : Type} [Fintype V] {k : ℕ} (hk : 0 < k) {G : SimpleGraph V}
    (hG : G.CliqueFree 3) (hc : G.chromaticNumber = ↑k) :
    ∃ H : SimpleGraph (Fin (Fintype.card V)), H.CliqueFree 3 ∧ H.chromaticNumber = ↑k := by
  have h : k ≤ Fintype.card V := by
    have h := G.chromaticNumber_le_card
    rw [hc] at h
    exact_mod_cast h
  let : Nonempty V := Fintype.card_pos_iff.mp (hk.trans_le h)
  let e := Fintype.equivFin V
  exact ⟨G.map e, (cliqueFree_map_iff (f := e.toEmbedding)).mpr hG,
    (G.chromaticNumber_map_equiv e).trans hc⟩

lemma build (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.CliqueFree 3 ∧
      G.chromaticNumber = (↑(k+1:ℕ) : ℕ∞) ∧ Fintype.card V + 1 ≤ 2^(k+1) := by
  induction k with
  | zero =>
    refine ⟨Fin 1,inferInstance,⊥,cliqueFree_bot (by decide),?_,by simp⟩
    simpa using (chromaticNumber_bot (V := Fin 1))
  | succ k ih =>
    obtain ⟨V,f,G,hG,hc,hs⟩ := ih
    refine ⟨Option (V ⊕ V),inferInstance,G.mycielski,hG.mycielski,
      chromaticNumber_mycielski hc,?_⟩
    rw [Fintype.card_option, Fintype.card_sum, pow_succ 2 (k+1)]
    omega

lemma bounds (k : ℕ) :
    (∃ G : SimpleGraph (Fin (Erdos1013.h3 (k+1))), G.CliqueFree 3 ∧
      G.chromaticNumber = (↑(k+1:ℕ) : ℕ∞)) ∧
    k+1 ≤ Erdos1013.h3 (k+1) ∧ Erdos1013.h3 (k+1) < 2^(k+1) := by
  obtain ⟨V,f,G,hG,hc,hs⟩ := build k
  obtain ⟨H,hH,hcH⟩ := lift_fin (Nat.succ_pos k) hG hc
  have ex : ∃ J : SimpleGraph (Fin (Erdos1013.h3 (k+1))), J.CliqueFree 3 ∧
      J.chromaticNumber = (↑(k+1:ℕ) : ℕ∞) :=
    Nat.sInf_mem (s := {n : ℕ | ∃ Q : SimpleGraph (Fin n), Q.CliqueFree 3 ∧
        Q.chromaticNumber = (↑(k+1:ℕ) : ℕ∞)}) ⟨_,H,hH,hcH⟩
  refine ⟨ex,?_, lt_of_le_of_lt (Erdos1013.h3_le H hH hcH) hs⟩
  obtain ⟨J,_,hJ⟩ := ex
  have h := J.chromaticNumber_le_card
  rw [Fintype.card_fin,hJ] at h
  exact_mod_cast h

lemma detect (k a b : ℕ) (hk : 0 < k) :
    score k a b ≠ 0 ↔ a+b < Erdos1013.h3 (k+1) := by
  rw [score_test]
  have card : Fintype.card (Vertex a b) = a+b := by simp [Vertex]
  constructor
  · intro all
    by_contra! hn
    obtain ⟨⟨G,hG,hc⟩,hl,_⟩ := bounds k
    let : NeZero (Erdos1013.h3 (k+1)) := ⟨by omega⟩
    let e := (Fin.castLEEmb (show Erdos1013.h3 (k+1) ≤ Fintype.card (Vertex a b) by omega)).trans
      (Fintype.equivFin (Vertex a b)).symm.toEmbedding
    obtain ⟨c⟩ := all (G.map e) (cliqueFree_map_iff.mpr hG)
    have he : G.Colorable k :=
      ⟨Coloring.mk (fun x => c (e x)) (fun h => c.valid (map_adj_apply.mpr h))⟩
    rw [Nat.cast_succ] at hc
    exact (chromaticNumber_eq_iff_colorable_not_colorable.mp hc).2 he
  · intro h G hG
    by_contra hc
    obtain ⟨H,hH,hχ⟩ := carve hG hk hc
    obtain ⟨J,hJ,he⟩ := lift_fin (Nat.succ_pos k) hH hχ
    exact h.not_ge ((Erdos1013.h3_le J hJ he).trans_eq card)

end Cross1013

open Finset SimpleGraph Filter Asymptotics
namespace Cross1013

def evalAt (K t : ℕ) := score (K - 1) (t*t/2) (t*t - t*t/2)

/-- Work left to right on the squares. Stop at the first vanishing product. -/
def count (K : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, t => if evalAt K t = 0 then 0 else count K r (t+1) + 1

def samples (K : ℕ) := count K (2^((K+1)/2)) 0

lemma sample_test {K : ℕ} (hK : 2 ≤ K) (t : ℕ) :
    evalAt K t ≠ 0 ↔ t*t < Erdos1013.h3 K := by
  rw [evalAt, detect _ _ _ (by omega), Nat.add_sub_of_le (Nat.div_le_self _ _),
    Nat.sub_add_cancel (by omega)]

lemma count_eq {K : ℕ} (hK : 2 ≤ K) (r t : ℕ) :
    count K r t = min r (((Erdos1013.h3 K - 1).sqrt + 1) - t) := by
  induction r generalizing t with
  | zero => simp [count]
  | succ r ih =>
    have hs : evalAt K t ≠ 0 ↔ t ≤ (Erdos1013.h3 K - 1).sqrt := by
      have hl := (bounds (K-1)).2.1
      rw [Nat.sub_add_cancel (by omega)] at hl
      rw [sample_test hK,Nat.le_sqrt]
      omega
    rw [count]
    split
    · rename_i he
      have : ¬ t ≤ (Erdos1013.h3 K - 1).sqrt := fun ht => (hs.mpr ht) he
      omega
    · rename_i he
      have := hs.mp he
      rw [ih]
      omega

lemma sandwich {K : ℕ} (hK : 2 ≤ K) :
    (samples K - 1)^2 < Erdos1013.h3 K ∧ Erdos1013.h3 K ≤ (samples K)^2 ∧ K ≤ Erdos1013.h3 K := by
  obtain ⟨hl,hu⟩ := (bounds (K-1)).2
  rw [Nat.sub_add_cancel (by omega)] at hl hu
  have hpow : 2^K ≤ 2^((K+1)/2) * 2^((K+1)/2) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlt := Nat.sqrt_lt.mpr (lt_of_le_of_lt (Nat.sub_le (Erdos1013.h3 K) 1) (hu.trans_le hpow))
  rw [samples,count_eq hK, Nat.sub_zero, min_eq_right hlt]
  have hlo := Nat.sqrt_le (Erdos1013.h3 K - 1)
  have hhi := Nat.sqrt_lt.mp (Nat.lt_succ_self (Erdos1013.h3 K - 1).sqrt)
  rw [Nat.succ_eq_add_one] at hhi
  simp only [sq, Nat.add_sub_cancel]
  omega

end Cross1013

open Filter Asymptotics
open scoped Topology
namespace Cross1013

lemma grows : Tendsto (fun k => (samples k : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (b^2)] with k hk hb
  have he := (sandwich hk).2
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (hb.trans (he.2.trans he.1))

lemma asymptotic :
    (fun k => (Erdos1013.h3 k : ℝ)) ~[atTop] (fun k => ((samples k : ℝ)^2)) := by
  have ht : Tendsto (fun k => 2 / (samples k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grows
  apply isEquivalent_of_tendsto_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun k => (1:ℝ) - 2 / samples k) (h := fun _ => (1:ℝ))
    (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, grows.eventually (eventually_gt_atTop 1)] with k hk hs
    change 1 < (samples k : ℝ) at hs
    have hp : 1 ≤ samples k := by exact_mod_cast hs.le
    have he : ((samples k : ℝ) - 1)^2 < Erdos1013.h3 k := by
      have h₁ : (↑((samples k - 1)^2 : ℕ) : ℝ) < Erdos1013.h3 k := by
        exact_mod_cast (sandwich hk).1
      rwa [Nat.cast_pow, Nat.cast_sub hp, Nat.cast_one] at h₁
    change 1 - 2 / (samples k : ℝ) ≤ Erdos1013.h3 k / ((samples k : ℝ)^2)
    have hs' : 0 < (samples k : ℝ) := by linarith
    field_simp
    nlinarith
  · filter_upwards [eventually_ge_atTop 2, grows.eventually (eventually_gt_atTop 0)] with k hk hs
    change 0 < (samples k : ℝ) at hs
    change (Erdos1013.h3 k : ℝ) / (samples k : ℝ)^2 ≤ 1
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (sandwich hk).2.1

end Cross1013

noncomputable def OMA.answer (k : ℕ) : ℝ := (Cross1013.samples k : ℝ)^2

theorem OMA.solution : Erdos1013.erdos_1013.parts.i.answer = OMA.answer →
    type_of% @Erdos1013.erdos_1013.parts.i := by
  intro h
  rw [h]
  exact Cross1013.asymptotic
