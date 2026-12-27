import OMAReductions.R_arxiv_2108_02185_R1_H3_R1
import Mathlib

/-!
# Small balls or a short cycle with many outside contacts

Credit: @mjkang-estrella

This is step H4 in @dzako's reduction
https://lefttosolve.com/r/126531#reductions/arxiv-2108.02185.R1.H3.R1.lean
of the sparse induced-subgraph assertion in
https://lefttosolve.com/r/91278#reductions/arxiv-2108.02185.R1.lean .
The root by @OriRune https://lefttosolve.com/p/arxiv-2108.02185
formalizes Conjecture 2.4 of Bernstein, Dewar, Gortler, Nixon, Sitharam and Theran,
https://arxiv.org/pdf/2108.02185v3 . We prove only the stated intermediate result.

For local sparsity, compare Krivelevich, Finding and using expanders in locally
sparse graphs, Proposition 1, https://arxiv.org/pdf/1704.00465 . Here logarithmic
size suffices, so a coarser first moment estimate with powers in place of binomial
coefficients works. For a related proof of normalization see @charlesbreeze,
https://github.com/lefttosolve2/open-math-agents/pull/338123 . We count completions
of an arbitrary set of prescribed edges directly.

The deterministic argument works inside any vertex set. A small minimal induced
subgraph with at least as many low-low edges as vertices is 2-regular. Orient it
by matching its vertices to incident edges. Local sparsity applied after adjoining
the outside stressed neighbors gives the required strict inequality. Otherwise
each internal edge of a ball is a parent edge, by applying the forest inequality
to the union of two paths to its center. Charge the boundary to the next layer.
-/

namespace SparseBalls
open Finset Filter Topology OMA.S_arxiv_2108_02185
open scoped Classical
noncomputable section
def stressed {n : ℕ} (G : Graph n) (d : ℕ) (u v : Fin n) : Prop :=
  ∃ (x : Fin n × Fin d → ℝ) (w : Fin n → Fin n → ℝ),
    AlgebraicIndependent ℚ x ∧ w u v ≠ 0 ∧
    (∀ i j, w i j = w j i) ∧ (∀ i j, ¬ G.Adj i j → w i j = 0) ∧
    ∀ i k, ∑ j, w i j * (x (j,k) - x (i,k)) = 0

noncomputable def low {n : ℕ} (G : Graph n) (d : ℕ) (u : Fin n) : Prop := by
  classical
  exact #{v | stressed G d u v} = d + 1

noncomputable def edges {n : ℕ} (G : Graph n) (d : ℕ)
    (U : Finset (Fin n)) : ℝ := by
  classical
  exact ↑((U ×ˢ U).filter fun z =>
    z.1 < z.2 ∧ low G d z.1 ∧ low G d z.2 ∧ stressed G d z.1 z.2).card

def smallBalls {n : ℕ} (e : Finset (Fin n) → ℝ) (δ D : ℝ) : Prop :=
  ∃ r : ℕ, (n:ℝ) < (1 + δ/D)^r ∧
    ∀ U : Finset (Fin n), U.Nonempty → ∃ B : ℕ → Finset (Fin n),
      (B 0).Nonempty ∧ ∀ i < r, B i ⊆ U ∧
        e U - e (U \ B i) ≤ ((B i).card:ℝ) + D * (((B (i+1)).card:ℝ) - (B i).card)

noncomputable def mass (n : ℕ) (p : ℝ) (A : Graph n → Prop) : ℝ := by
  classical
  exact ∑ G : Graph n, if A G then graphWeight p G else 0

def cycleData {n : ℕ} (G : Graph n) (d s : ℕ)
    (f : Fin s × Fin (d-1) → Fin n) : Prop :=
  ∃ (v : Fin s → Fin n) (next : Equiv.Perm (Fin s)),
    3 ≤ s ∧ Function.Injective v ∧
    (∀ i, low G d (v i) ∧ stressed G d (v i) (v (next i)) ∧ next (next i) ≠ i) ∧
    (∀ i, Function.Injective (fun j => f (i,j))) ∧
    (∀ i, ∀ j, f (i,j) ∉ Set.range v ∧ stressed G d (v i) (f (i,j)))

def manyBalls {n : ℕ} (G : Graph n) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ m →
    smallBalls (edges G d) δ (m+1) ∨ ∃ (s : ℕ) (f : Fin s × Fin (d-1) → Fin n),
      cycleData G d s f ∧ 4 * (s*d) < 5 * (s + (univ.image f).card)


variable {n : ℕ}

abbrev Vert (n : ℕ) := Fin n
abbrev Link (n : ℕ) := Vert n × Vert n

def es (R : Vert n → Vert n → Prop) (S : Finset (Vert n)) : Finset (Link n) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ R p.1 p.2

def incident (e : Link n) (x : Vert n) := x = e.1 ∨ x = e.2

def inc (A : Finset (Link n)) (x : Vert n) : Finset (Link n) :=
  A.filter fun p => incident p x

def nbr (R : Vert n → Vert n → Prop) (S : Finset (Vert n)) (x : Vert n) :=
  S.filter (R x)

def link (x y : Vert n) : Link n := (min x y, max x y)

lemma mem_es {R : Vert n → Vert n → Prop} {S : Finset (Vert n)} {e : Link n} :
    e ∈ es R S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 ∧ R e.1 e.2 := by
  simp [es, and_assoc]

lemma es_mono {R : Vert n → Vert n → Prop} {A B : Finset (Vert n)} (h : A ⊆ B) :
    es R A ⊆ es R B := by
  intro p hp
  obtain ⟨a,b,c⟩ := mem_es.mp hp
  exact mem_es.mpr ⟨h a,h b,c⟩

lemma link_eq {x y u v : Vert n} :
    link x y = link u v ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  simp only [link, Prod.mk.injEq]
  simp only [min_def,max_def]
  unfold Vert at *
  split_ifs <;> omega

lemma inc_eq {R : Vert n → Vert n → Prop} (sym : Std.Symm R) (irr : Std.Irrefl R)
    {S : Finset (Vert n)} {x : Vert n} (hx : x ∈ S) :
    inc (es R S) x = (nbr R S x).image (link x) := by
  ext1 e
  rcases e with ⟨u,v⟩
  rw [inc,Finset.mem_filter,mem_es,Finset.mem_image]
  simp only [incident,nbr,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hu,hv,hlt,h⟩, rfl|rfl⟩
    · exact ⟨v,⟨hv,h⟩,by simp [link,min_eq_left hlt.le,max_eq_right hlt.le]⟩
    · exact ⟨u,⟨hu,sym.symm _ _ h⟩,by simp [link,min_eq_right hlt.le,max_eq_left hlt.le]⟩
  · rintro ⟨y,⟨hy,h⟩,e⟩
    rcases lt_trichotomy x y with l|rfl|l
    · simp only [link,min_eq_left l.le,max_eq_right l.le,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨⟨hx,hy,l,h⟩,.inl rfl⟩
    · exact (irr.irrefl x h).elim
    · simp only [link,min_eq_right l.le,max_eq_left l.le,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨⟨hy,hx,l,sym.symm _ _ h⟩,.inr rfl⟩

lemma count_inc {R : Vert n → Vert n → Prop} (sym : Std.Symm R) (irr : Std.Irrefl R)
    {S : Finset (Vert n)} {x : Vert n} (hx : x ∈ S) :
    (inc (es R S) x).card = (nbr R S x).card := by
  rw [inc_eq sym irr hx,card_image_of_injective]
  intro y z eq
  rcases link_eq.mp eq with ⟨_,h⟩ | ⟨rfl,rfl⟩
  · exact h
  · rfl

lemma inc_sum (R : Vert n → Vert n → Prop) (S : Finset (Vert n)) :
    ∑ x ∈ S, (inc (es R S) x).card = 2 * (es R S).card := by
  unfold inc
  simp only [card_filter]
  rw [sum_comm]
  have counts (e : Link n) (he : e ∈ es R S) :
      (∑ x ∈ S, if incident e x then 1 else 0) = 2 := by
    rw [← card_filter]
    obtain ⟨hu,hv,hlt,_⟩ := mem_es.mp he
    have eq : S.filter (incident e) = {e.1,e.2} := by
      ext1 x
      simp only [mem_filter,incident,mem_insert,mem_singleton]
      aesop
    rw [eq,card_pair hlt.ne]
  rw [sum_congr rfl counts, sum_const,smul_eq_mul,mul_comm]

lemma es_erase (R : Vert n → Vert n → Prop) (S : Finset (Vert n)) (x : Vert n) :
    (es R (S.erase x)).card + (inc (es R S) x).card = (es R S).card := by
  have eq : es R (S.erase x) = es R S \ inc (es R S) x := by
    ext1 e
    rw [Finset.mem_sdiff,inc,Finset.mem_filter,mem_es,mem_es,mem_erase,mem_erase]
    unfold incident
    tauto
  rw [eq,inc,card_sdiff_add_card_eq_card (filter_subset _ _)]

lemma es_small {R : Vert n → Vert n → Prop} {S : Finset (Vert n)} (small : S.card ≤ 2) :
    (es R S).card < S.card ∨ S = ∅ := by
  by_cases h : S = ∅
  · exact .inr h
  left
  by_cases g : (es R S) = ∅
  · simpa [g] using card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr g
  obtain ⟨hu,hv,lt,_⟩ := mem_es.mp he
  have eq : S = {e.1,e.2} := by
    apply Eq.symm
    refine eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv)) ?_
    rwa [card_pair lt.ne]
  have sub : es R S ⊆ {e} := by
    intro z hz
    obtain ⟨a,b,c,_⟩ := mem_es.mp hz
    rw [eq] at a b
    simp only [mem_insert,mem_singleton] at a b
    rw [mem_singleton]
    rcases a with a|a <;> rcases b with b|b <;> rw [a,b] at c <;> first | exact Prod.ext a b | exact (lt_irrefl _ c).elim | exact (lt_asymm lt c).elim
  have l := card_le_card sub
  rw [card_singleton] at l
  exact lt_of_le_of_lt l (by rw [eq,card_pair lt.ne]; decide)

def Minimal (R : Vert n → Vert n → Prop) (S : Finset (Vert n)) : Prop :=
  S.Nonempty ∧ S.card ≤ (es R S).card ∧
    ∀ T ⊂ S, T.Nonempty → (es R T).card < T.card

lemma regular {R : Vert n → Vert n → Prop} {S : Finset (Vert n)} (h : Minimal R S) :
    3 ≤ S.card ∧ (es R S).card = S.card ∧ ∀ x ∈ S, (inc (es R S) x).card = 2 := by
  have h3 : 3 ≤ S.card := by
    by_contra! l
    exact (es_small (R := R) (show S.card ≤ 2 by omega)).elim
      (not_lt_of_ge h.2.1) h.1.ne_empty
  have lo (x) (hx : x ∈ S) : (es R S).card + 2 ≤ (inc (es R S) x).card + S.card := by
    have sum := es_erase R S x
    have he := card_erase_of_mem hx
    have lt := h.2.2 _ (erase_ssubset hx) (card_pos.mp (by omega))
    omega
  have lower := sum_le_sum lo
  rw [sum_add_distrib,sum_add_distrib, inc_sum, sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul] at lower
  have eq : (es R S).card = S.card := by
    have le := h.2.1
    nlinarith
  refine ⟨h3,eq,?_⟩
  have lower' (x) (hx : x ∈ S) : 2 ≤ (inc (es R S) x).card := by
    have := lo x hx
    omega
  have total : (∑ _ ∈ S, (2 : ℕ)) = ∑ x ∈ S, (inc (es R S) x).card := by
    rw [inc_sum,eq,sum_const,smul_eq_mul,mul_comm]
  exact fun x hx => ((sum_eq_sum_iff_of_le lower').mp total x hx).symm

lemma orient {R : Vert n → Vert n → Prop} {S : Finset (Vert n)}
    (h : Minimal R S) :
    ∃ f : S → Link n, Function.Injective f ∧ ∀ i, f i ∈ inc (es R S) i.val := by
  let t (i : S) := inc (es R S) i.val
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp
  intro A
  let B := A.image (fun x : S => x.val)
  have cb : B.card = A.card := card_image_of_injective _ Subtype.val_injective
  have sub : B ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact i.prop
  have residual : (es R (S \ B)).card ≤ (S \ B).card := by
    by_cases empty : A = ∅
    · simp [B,empty,(regular h).2.1]
    by_cases eq : S \ B = ∅
    · simp [eq,es]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
    have proper : S \ B ⊂ S := by
      refine ⟨sdiff_subset, ?_⟩
      intro a
      exact (mem_sdiff.mp (a i.prop)).2 (mem_image_of_mem _ hi)
    exact (h.2.2 _ proper (nonempty_iff_ne_empty.mpr eq)).le
  have cover : es R S ⊆ A.biUnion t ∪ es R (S \ B) := by
    intro e he
    obtain ⟨a,b,c⟩ := mem_es.mp he
    by_cases l : e.1 ∈ B
    · obtain ⟨i,hi,eq⟩ := mem_image.mp l
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨he,.inl eq⟩⟩)
    by_cases r : e.2 ∈ B
    · obtain ⟨i,hi,eq⟩ := mem_image.mp r
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨he,.inr eq⟩⟩)
    exact mem_union_right _ (mem_es.mpr ⟨mem_sdiff.mpr ⟨a,l⟩,mem_sdiff.mpr ⟨b,r⟩,c⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have subcard := card_sdiff_add_card_eq_card sub
  have eq := (regular h).2.1
  omega

lemma successor {R : Vert n → Vert n → Prop} (sym : Std.Symm R) (irr : Std.Irrefl R)
    {S : Finset (Vert n)} (h : Minimal R S) :
    ∃ g : Equiv.Perm S, ∀ i : S, R i.val (g i).val ∧ g (g i) ≠ i := by
  obtain ⟨f,hf,incf⟩ := orient h
  have other (i : S) : ∃ j : S, R i.val j.val ∧ link i.val j.val = f i := by
    have e := incf i
    rw [inc_eq sym irr i.prop] at e
    obtain ⟨y,hy,eq⟩ := mem_image.mp e
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    exact ⟨⟨y,h1⟩,h2,eq⟩
  choose g ag fe using other
  have surj : Function.Surjective g := by
    intro j
    by_contra avoid
    let A := Finset.univ.erase j
    let B := A.image (fun i : S => i.val)
    have card : B.card = A.card := card_image_of_injective _ Subtype.val_injective
    have sub : B ⊂ S := by
      constructor
      · intro y hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        exact i.prop
      · intro rev
        obtain ⟨i,hi,eq⟩ := mem_image.mp (rev j.prop)
        exact (mem_erase.mp hi).1 (Subtype.ext eq)
    have closed (i : S) : g i ∈ A :=
      mem_erase.mpr ⟨fun e => avoid ⟨i,e⟩, mem_univ _⟩
    have nonempty : B.Nonempty := ⟨_,mem_image_of_mem _ (closed j)⟩
    have enough : A.card ≤ (es R B).card := by
      apply card_le_card_of_injOn f _ hf.injOn
      intro i hi
      rw [← fe i]
      have m : i.val ∈ B := mem_image_of_mem _ hi
      have n' : (g i).val ∈ B := mem_image_of_mem _ (closed i)
      have em : link i.val (g i).val ∈ inc (es R B) i.val := by
        rw [inc_eq sym irr m]
        exact mem_image_of_mem _ (mem_filter.mpr ⟨n',ag i⟩)
      exact (mem_filter.mp em).1
    exact (h.2.2 B sub nonempty).not_ge (card ▸ enough)
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨surj,rfl⟩)
  refine ⟨e,fun i => ⟨ag i,?_⟩⟩
  change g (g i) ≠ i
  intro bad
  have eq : g i = i := by
    apply hf
    rw [← fe,← fe,bad]
    exact link_eq.mpr (.inr ⟨rfl,rfl⟩)
  have adj := ag i
  rw [eq] at adj
  exact irr.irrefl _ adj

variable {G : Graph n} {d : ℕ}

def Rlow (G : Graph n) (d : ℕ) (x y : Fin n) :=
  low G d x ∧ low G d y ∧ stressed G d x y

lemma stressSym {x y : Fin n} (h : stressed G d x y) : stressed G d y x := by
  obtain ⟨p,w,i,t,s,k⟩ := h
  exact ⟨p,w,i,by rw [s];exact t,s,k⟩

lemma stressAdj {x y : Fin n} (h : stressed G d x y) : G.Adj x y := by
  obtain ⟨p,w,i,t,s,k,_⟩ := h
  exact by_contra fun h => t (k x y h)

lemma lowSym (G : Graph n) (d : ℕ) : Std.Symm (Rlow G d) :=
  ⟨fun _ _ h => ⟨h.2.1,h.1,stressSym h.2.2⟩⟩

lemma lowIrr (G : Graph n) (d : ℕ) : Std.Irrefl (Rlow G d) :=
  ⟨fun _ h => G.irrefl (stressAdj h.2.2)⟩

lemma lowDegree (G : Graph n) (d : ℕ) (S : Finset (Vert n)) (x : Fin n) :
    (nbr (Rlow G d) S x).card ≤ d+1 := by
  by_cases e : low G d x
  · have sub : nbr (Rlow G d) S x ⊆ univ.filter (stressed G d x) := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.2.2⟩
    exact (card_le_card sub).trans (le_of_eq e)
  · have eq : nbr (Rlow G d) S x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun _ hy => e (mem_filter.mp hy).2.1
    simp [eq]

lemma contact {S : Finset (Vert n)} (h : Minimal (Rlow G d) S) :
    ∃ f : Fin S.card × Fin (d-1) → Fin n,
       cycleData G d S.card f ∧
       ∀ i j, f (i,j) ∉ S ∧ G.Adj (S.equivFin.symm i).val (f (i,j)) := by
  obtain ⟨g,hg⟩ := successor (lowSym G d) (lowIrr G d) h
  obtain ⟨h3,_,count⟩ := regular h
  let p := S.equivFin
  let v (i : Fin S.card) := (p.symm i).val
  have iv : Function.Injective v := Subtype.val_injective.comp p.symm.injective
  have lv (x : S) : low G d x.val := (hg x).1.1
  let T (x : S) := univ.filter (stressed G d x.val) \ S
  have out (x : S) : (T x).card = d-1 := by
    let E := univ.filter (stressed G d x.val)
    have eq : E ∩ S = nbr (Rlow G d) S x.val := by
      ext1 y
      rw [mem_inter,mem_filter,nbr,mem_filter]
      constructor
      · exact fun a => ⟨a.2,lv x,lv ⟨y,a.2⟩,a.1.2⟩
      exact fun a => ⟨⟨mem_univ _,a.2.2.2⟩,a.1⟩
    have eq' : T x = E \ (E ∩ S) := by
      change E \ S = _
      ext1 y
      simp only [Finset.mem_sdiff,mem_inter]
      tauto
    have fin := count x.val x.prop
    rw [count_inc (lowSym G d) (lowIrr G d) x.prop] at fin
    have deg : E.card = d+1 := lv x
    rw [eq',card_sdiff_of_subset inter_subset_left,eq,deg,fin]
    omega
  let a (i : Fin S.card) := (Fintype.equivFinOfCardEq
    (show Fintype.card (T (p.symm i)) = d-1 by rw [Fintype.card_coe,out])).symm
  let f (z : Fin S.card × Fin (d-1)) := (a z.1 z.2).val
  have hf (i j) : f (i,j) ∉ S ∧ stressed G d (v i) (f (i,j)) := by
    have e := mem_sdiff.mp (a i j).prop
    exact ⟨e.2,(mem_filter.mp e.1).2⟩
  refine ⟨f, ⟨v,p.permCongr g,h3,iv,?_,?_,?_⟩,
    fun i j => ⟨(hf i j).1,stressAdj (hf i j).2⟩⟩
  · intro i
    refine ⟨lv _,?_,?_⟩
    · change stressed G d _ (p.symm (p (g (p.symm i)))).val
      rw [p.symm_apply_apply]
      exact (hg _).1.2.2
    · intro eq
      have e := congrArg p.symm eq
      change p.symm (p (g (p.symm (p (g (p.symm i)))))) = p.symm i at e
      simp only [Equiv.symm_apply_apply] at e
      exact (hg _).2 e
  · intro i
    exact Subtype.val_injective.comp (a i).injective
  · intro i j
    refine ⟨?_,(hf i j).2⟩
    rintro ⟨x,hx⟩
    exact (hf i j).1 (hx ▸ (show v x ∈ S from (p.symm x).prop))

def Sparse (G : Graph n) (K : ℕ) : Prop :=
  ∀ U : Finset (Vert n), U.Nonempty → U.card ≤ K → 4 * (es G.Adj U).card < 5 * U.card

lemma link_mem {R : Vert n → Vert n → Prop} (sym : Std.Symm R) (irr : Std.Irrefl R)
    {S : Finset (Vert n)} {x y : Vert n} (hx : x ∈ S) (hy : y ∈ S) (h : R x y) :
    link x y ∈ es R S := by
  have hi : link x y ∈ inc (es R S) x := by
    rw [inc_eq sym irr hx]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,h⟩)
  exact (mem_filter.mp hi).1

lemma link_end {x y : Vert n} : incident (link x y) y := by
  unfold incident link
  rcases le_total x y with l|l
  · exact .inr (max_eq_right l).symm
  · exact .inl (min_eq_right l).symm

lemma link_mem_right {x y : Vert n} {R : Vert n → Vert n → Prop} {S : Finset (Vert n)}
    (h : link x y ∈ es R S) : y ∈ S := by
  obtain ⟨l,r,_⟩ := mem_es.mp h
  rcases link_end (x := x) (y := y) with e|e
  · exact e.symm ▸ l
  · exact e.symm ▸ r

def Exception (G : Graph n) (d : ℕ) : Prop :=
  ∃ (s : ℕ) (f : Fin s × Fin (d-1) → Fin n),
    cycleData G d s f ∧ 4 * (s*d) < 5 * (s + (univ.image f).card)

lemma dense_exception {K : ℕ} (sp : Sparse G K) (hd : 2 ≤ d) {S : Finset (Vert n)}
    (h : Minimal (Rlow G d) S) (hs : S.card * d ≤ K) : Exception G d := by
  obtain ⟨f,cyc,prop⟩ := contact h
  refine ⟨S.card,f,cyc,?_⟩
  have inj := cyc
  obtain ⟨v,g,_,_,_,injf,_⟩ := inj
  let U := S ∪ univ.image f
  have dis : Disjoint S (univ.image f) := by
    apply disjoint_left.mpr
    intro y hy he
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
    exact (prop i j).1 hy
  have size : U.card = S.card + (univ.image f).card := card_union_of_disjoint dis
  have ub : U.card ≤ K := by
    have aux := card_image_le (s := univ) (f := f)
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at aux
    have k : S.card * (d-1) + S.card = S.card * d := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ d)]
    omega
  have sp' := sp U (h.1.mono subset_union_left) ub
  rw [size] at sp'
  let e (z : Fin S.card × Fin (d-1)) :=
    link (S.equivFin.symm z.1).val (f z)
  have ei : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    rcases link_eq.mp he with ⟨a,b⟩|⟨a,_⟩
    · have eq : i = k := S.equivFin.symm.injective (Subtype.ext a)
      subst k
      exact Prod.ext rfl (injf i b)
    exact ((prop k l).1 (a ▸ (S.equivFin.symm i).prop)).elim
  let F := univ.image e
  have ef : F.card = S.card * (d-1) := by
    unfold F
    rw [card_image_of_injective _ ei]
    simp
  have ds : Disjoint (es (Rlow G d) S) F := by
    apply disjoint_left.mpr
    intro z hz hf
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hf
    exact (prop i j).1 (link_mem_right hz)
  have both : es (Rlow G d) S ∪ F ⊆ es G.Adj U := by
    apply union_subset
    · intro z hz
      obtain ⟨a,b,lt,h'⟩ := mem_es.mp hz
      exact mem_es.mpr ⟨mem_union_left _ a,mem_union_left _ b,lt,stressAdj h'.2.2⟩
    · intro z hz
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
      exact link_mem G.symm G.loopless
        (mem_union_left _ (S.equivFin.symm i).prop)
        (mem_union_right _ (mem_image_of_mem f (mem_univ _))) (prop i j).2
  have enough := card_le_card both
  rw [card_union_of_disjoint ds, (regular h).2.1, ef, add_comm, ← Nat.mul_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (by omega : 1 ≤ d)] at enough
  omega

variable (R : Vert n → Vert n → Prop) (U : Finset (Vert n)) (o : Vert n)

def grow (B : Finset (Vert n)) : Finset (Vert n) :=
  B ∪ U.filter fun x => ∃ y ∈ B, R x y

def ball : ℕ → Finset (Vert n)
  | 0 => {o}
  | i+1 => grow R U (ball i)

def TreeData (S : Finset (Vert n)) (i : ℕ) (p : Vert n → Vert n) : Prop :=
  (∀ x ∈ S, p x ∈ S) ∧
  (∀ x ∈ S, x ≠ o → R x (p x) ∧ p (p x) ≠ x) ∧
  ∀ x ∈ S, ∃ T ⊆ S, o ∈ T ∧ x ∈ T ∧ T.card ≤ i+1 ∧ ∀ y ∈ T, p y ∈ T

lemma tree (i : ℕ) : ∃ p, TreeData R o (ball R U o i) i p := by
  induction i with
  | zero =>
    refine ⟨id,?_,?_,?_⟩
    · exact fun _ h => h
    · intro x hx ne
      exact (ne (mem_singleton.mp hx)).elim
    · intro x hx
      exact ⟨_,Subset.rfl,mem_singleton_self _,hx,by simp [ball],fun _ h => h⟩
  | succ i ih =>
    obtain ⟨p,close,adj,trace⟩ := ih
    let S := ball R U o i
    let B := grow R U S
    have sub : S ⊆ B := subset_union_left
    have pick (x) (h : x ∈ B) : ∃ y ∈ S,
        (x ∈ S → y = p x) ∧ (x ∉ S → R x y) := by
      by_cases hx : x ∈ S
      · exact ⟨_,close x hx,fun _ => rfl,fun z => (z hx).elim⟩
      obtain ⟨y,hy,hr⟩ := (mem_filter.mp ((mem_union.mp h).resolve_left hx)).2
      exact ⟨y,hy,fun z => (hx z).elim, fun _ => hr⟩
    choose! q hq using pick
    have save (x) (hx : x ∈ S) : q x = p x := (hq x (sub hx)).2.1 hx
    refine ⟨q,?_,?_,?_⟩
    · intro x hx
      exact sub (hq x hx).1
    · intro x hx ne
      by_cases hi : x ∈ S
      · rw [save x hi,save (p x) (close x hi)]
        exact adj _ hi ne
      · refine ⟨(hq x hx).2.2 hi,?_⟩
        have mem := (hq (q x) (sub (hq x hx).1)).1
        exact fun e => hi (e ▸ mem)
    · intro x hx
      by_cases hi : x ∈ S
      · obtain ⟨T,st,ho,ht,sz,cl⟩ := trace x hi
        exact ⟨T,st.trans sub,ho,ht,by omega,
          fun y hy => by rw [save _ (st hy)]; exact cl _ hy⟩
      obtain ⟨T,st,ho,ht,sz,cl⟩ := trace (q x) (hq x hx).1
      refine ⟨insert x T, insert_subset hx (st.trans sub), mem_insert_of_mem ho,
        mem_insert_self _ _, (card_insert_le _ _).trans (by omega),?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact mem_insert_of_mem ht
      · rw [save _ (st h)]
        exact mem_insert_of_mem (cl _ h)

lemma ball_sub (ho : o ∈ U) (i : ℕ) : ball R U o i ⊆ U := by
  induction i with
  | zero => exact singleton_subset_iff.mpr ho
  | succ i ih => exact union_subset ih (filter_subset _ _)

lemma short_forest {r K : ℕ} (sp : Sparse G K) (hd : 2 ≤ d)
    (kr : (2*r+2)*d ≤ K) (no : ¬ Exception G d) (T : Finset (Vert n))
    (ne : T.Nonempty) (sz : T.card ≤ 2*r+2) : (es (Rlow G d) T).card < T.card := by
  by_contra! bad
  let F := T.powerset.filter fun S => S.Nonempty ∧ S.card ≤ (es (Rlow G d) S).card
  have h : T ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ne,bad⟩
  obtain ⟨S,hs,least⟩ := exists_min_image F Finset.card ⟨_,h⟩
  obtain ⟨st,a,b⟩ := mem_filter.mp hs
  have s := mem_powerset.mp st
  apply no
  apply dense_exception (S := S) sp hd _ ((Nat.mul_le_mul_right _ ((card_le_card s).trans sz)).trans kr)
  refine ⟨a,b,?_⟩
  intro V lt v
  by_contra! large
  have mem : V ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (lt.1.trans s),v,large⟩
  exact (card_lt_card lt).not_ge (least _ mem)

lemma treeBound (sym : Std.Symm R) (irr : Std.Irrefl R) {r i : ℕ} (hi : i ≤ r)
    (forest : ∀ T : Finset (Vert n), T.Nonempty → T.card ≤ 2*r+2 →
      (es R T).card < T.card) :
    (es R (ball R U o i)).card ≤ (ball R U o i).card := by
  let S := ball R U o i
  obtain ⟨p,_,adj,trace⟩ := tree R U o i
  let f (x : Vert n) := link x (p x)
  have sub : es R S ⊆ S.image f := by
    intro e he
    obtain ⟨a,b,_⟩ := mem_es.mp he
    obtain ⟨A,as',ao,ae,sa,ca⟩ := trace _ a
    obtain ⟨B,bs,_,be,sb,cb⟩ := trace _ b
    let T := A ∪ B
    have ts : T ⊆ S := union_subset as' bs
    have ot : o ∈ T := mem_union_left _ ao
    have st : T.card ≤ 2*r+2 := (card_union_le A B).trans (by omega)
    have dense := forest T ⟨o,ot⟩ st
    have eq : es R T = (T.erase o).image f := by
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        obtain ⟨ne,xt⟩ := mem_erase.mp hx
        have pt : p x ∈ T := by
          rcases mem_union.mp xt with h|h
          · exact mem_union_left _ (ca _ h)
          · exact mem_union_right _ (cb _ h)
        exact link_mem sym irr xt pt (adj _ (ts xt) ne).1
      · have inj : Set.InjOn f (T.erase o : Finset (Vert n)) := by
          intro x hx y hy e
          obtain ⟨ne,xt⟩ := mem_erase.mp hx
          rcases link_eq.mp e with h | ⟨l,nx⟩
          · exact h.1
          · exact ((adj _ (ts xt) ne).2 (by rw [nx,l])).elim
        rw [card_image_of_injOn inj,card_erase_of_mem ot]
        omega
    have mem : e ∈ es R T := mem_es.mpr
      ⟨mem_union_left _ ae,mem_union_right _ be,(mem_es.mp he).2.2⟩
    rw [eq] at mem
    exact image_subset_image (Subset.trans (erase_subset _ _) ts) mem
  exact (card_le_card sub).trans card_image_le

lemma growthBound (sym : Std.Symm R) (irr : Std.Irrefl R)
    {m : ℕ} (deg : ∀ x, (nbr R U x).card ≤ m)
    (B : Finset (Vert n)) (forest : (es R B).card ≤ B.card) :
    (es R U).card ≤ (es R (U \ B)).card + B.card + m * ((grow R U B).card - B.card) := by
  let D := grow R U B \ B
  let E := D.biUnion (inc (es R U))
  have cover : es R U ⊆ es R (U \ B) ∪ es R B ∪ E := by
    intro z hz
    obtain ⟨x,y,l,h⟩ := mem_es.mp hz
    by_cases a : z.1 ∈ B <;> by_cases b : z.2 ∈ B
    · exact mem_union_left _ (mem_union_right _ (mem_es.mpr ⟨a,b,l,h⟩))
    · have dd : z.2 ∈ D := Finset.mem_sdiff.mpr ⟨mem_union_right _
        (mem_filter.mpr ⟨y,z.1,a,sym.symm _ _ h⟩),b⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,dd,mem_filter.mpr ⟨hz,.inr rfl⟩⟩)
    · have dd : z.1 ∈ D := Finset.mem_sdiff.mpr ⟨mem_union_right _
        (mem_filter.mpr ⟨x,z.2,b,h⟩),a⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,dd,mem_filter.mpr ⟨hz,.inl rfl⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_es.mpr
      ⟨Finset.mem_sdiff.mpr ⟨x,a⟩,Finset.mem_sdiff.mpr ⟨y,b⟩,l,h⟩))
  have extBound : E.card ≤ m * ((grow R U B).card - B.card) := by
    have le (x) (hx : x ∈ D) : (inc (es R U) x).card ≤ m := by
      obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hx
      have xu := (mem_filter.mp ((mem_union.mp mem).resolve_left out)).1
      rw [count_inc sym irr xu]
      exact deg _
    have e := card_biUnion_le.trans (sum_le_sum le)
    rw [sum_const,smul_eq_mul,mul_comm] at e
    have cd : D.card = (grow R U B).card - B.card := card_sdiff_of_subset subset_union_left
    rw [← cd]
    exact e
  have b := (card_le_card cover).trans (card_union_le _ _)
  have a := card_union_le (es R (U \ B)) (es R B)
  omega

lemma deterministic {m r K : ℕ} {δ : ℝ} (sp : Sparse G K)
    (hK : (2*r + 2)*m ≤ K) (hn : (n:ℝ) < (1 + δ/((m:ℝ)+1))^r) :
    manyBalls G m δ := by
  intro d lo hi
  by_cases ex : Exception G d
  · exact .inr ex
  left
  refine ⟨r,hn,?_⟩
  intro U hU
  obtain ⟨o,ho⟩ := hU
  let L := Rlow G d
  refine ⟨ball L U o,⟨o,mem_singleton_self _⟩,?_⟩
  intro i h
  refine ⟨ball_sub _ _ _ ho i,?_⟩
  have sparse := short_forest sp lo ((Nat.mul_le_mul_left _ hi).trans hK) ex
  have f := treeBound L U o (lowSym G d) (lowIrr G d) h.le sparse
  have b := growthBound L U (lowSym G d) (lowIrr G d)
    (m := m+1) (fun x => (lowDegree G d U x).trans (by omega)) _ f
  have sub : ball L U o i ⊆ grow L U (ball L U o i) := subset_union_left
  have br := Nat.cast_le (α := ℝ) |>.mpr b
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (card_le_card sub)] at br
  rw [sub_le_iff_le_add]
  rw [add_assoc,add_comm] at br
  have eq (S : Finset (Vert n)) : edges G d S = ((es L S).card : ℝ) := by
    unfold edges es
    congr 2
    ext1 e
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  rw [eq,eq,ball]
  exact br

def pairs (G : Graph n) := es G.Adj univ

def allPairs (n : ℕ) := pairs (⊤ : Graph n)

lemma within (G : Graph n) : pairs G ⊆ allPairs n := by
  intro e he
  obtain ⟨x,y,l,_⟩ := mem_es.mp he
  exact mem_es.mpr ⟨x,y,l,(SimpleGraph.top_adj _ _).mpr l.ne⟩

def packEdge (e : Link n) := s(e.1,e.2)

lemma pack_eq (G : Graph n) : (pairs G).image packEdge = G.edgeFinset := by
  ext1 e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [Finset.mem_image,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨⟨u,v⟩,h,eq⟩
      have adj : G.Adj u v := (mem_es.mp h).2.2.2
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact adj
      exact adj.symm
    intro h
    rcases lt_or_gt_of_ne h.ne with lt|gt
    · exact ⟨(x,y),mem_es.mpr ⟨mem_univ _,mem_univ _,lt,h⟩,rfl⟩
    exact ⟨(y,x),mem_es.mpr ⟨mem_univ _,mem_univ _,gt,h.symm⟩,Sym2.eq_swap⟩

lemma pairsInj : Function.Injective (pairs (n := n)) := by
  intro G H eq
  apply SimpleGraph.edgeFinset_inj.mp
  rw [← pack_eq,← pack_eq,eq]

lemma pairCard (G : Graph n) : (pairs G).card = edgeCount G := by
  unfold edgeCount
  rw [← pack_eq]
  symm
  apply card_image_of_injOn
  intro x hx y hy eq
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
  · exact Prod.ext a b
  have l := (mem_es.mp hx).2.2.1
  rw [a,b] at l
  exact (lt_asymm l (mem_es.mp hy).2.2.1).elim

lemma allCard (n : ℕ) : (allPairs n).card = n.choose 2 := by
  rw [allPairs,pairCard,edgeCount]
  convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n) using 1
  · congr 2
    all_goals apply Subsingleton.elim
  · rw [Fintype.card_fin]

lemma hasPairs {A : Finset (Link n)} (h : A ⊆ allPairs n) :
    ∃ G : Graph n, pairs G = A := by
  refine ⟨SimpleGraph.fromRel (fun i j => (i,j) ∈ A),?_⟩
  ext1 e
  rcases e with ⟨x,y⟩
  rw [pairs,mem_es,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,_,l,_,good|rev⟩
    · exact good
    exact (lt_asymm l (mem_es.mp (h rev)).2.2.1).elim
  intro hk
  have lt := (mem_es.mp (h hk)).2.2.1
  exact ⟨mem_univ _,mem_univ _,lt,lt.ne,.inl hk⟩

lemma mass_filter (p : ℝ) (P : Graph n → Prop) [DecidablePred P] :
    mass n p P = ∑ G ∈ univ.filter P, graphWeight p G := by
  rw [mass,sum_filter]
  apply sum_congr rfl
  intro G _
  by_cases h : P G <;> simp [h]

lemma prescribed {A : Finset (Link n)} (h : A ⊆ allPairs n) (p : ℝ) :
    mass n p (fun G => A ⊆ pairs G) = p^A.card := by
  let F := allPairs n \ A
  suffices claim : mass n p (fun G => A ⊆ pairs G) =
      p ^ A.card * ∑ t ∈ F.powerset, p ^ t.card * (1-p) ^ (F.card - t.card) by
    rw [claim,sum_pow_mul_eq_add_pow,add_sub_cancel,one_pow,mul_one]
  rw [mass_filter,mul_sum]
  apply sum_bij (fun G _ => pairs G \ A)
  · intro G _
    exact mem_powerset.mpr (sdiff_subset_sdiff (within _) Subset.rfl)
  · intro G hG H hH eq
    apply pairsInj
    rw [← union_sdiff_of_subset (mem_filter.mp hG).2,
      ← union_sdiff_of_subset (mem_filter.mp hH).2,eq]
  · intro B hB
    have bf := mem_powerset.mp hB
    have ds : Disjoint A B := by
      exact disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp (bf hb)).2 ha
    obtain ⟨G,hG⟩ := hasPairs (union_subset h (bf.trans sdiff_subset))
    refine ⟨G,mem_filter.mpr ⟨mem_univ _,by rw [hG]; exact subset_union_left⟩,?_⟩
    rw [hG,union_sdiff_cancel_left ds]
  intro G hG
  have le := card_le_card (mem_filter.mp hG).2
  change A.card ≤ (pairs G).card at le
  unfold graphWeight
  rw [← pairCard,← allCard,← mul_assoc,← pow_add,card_sdiff_of_subset (mem_filter.mp hG).2,
    Nat.add_sub_of_le le]
  have size : F.card = (allPairs n).card - A.card := card_sdiff_of_subset h
  rw [size,show (allPairs n).card - A.card - ((pairs G).card - A.card) =
      (allPairs n).card - (pairs G).card by omega]

lemma weightNN (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (G : Graph n) : 0 ≤ graphWeight p G := by
  unfold graphWeight
  have : 0 ≤ 1-p := by linarith
  positivity

lemma unionBound {α : Type} {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (A : Graph n → Prop) (s : Finset α) (B : α → Graph n → Prop)
    (h : ∀ G, A G → ∃ i ∈ s, B i G) :
    mass n p A ≤ ∑ i ∈ s, mass n p (B i) := by
  unfold mass
  rw [sum_comm (s := s)]
  apply sum_le_sum
  intro G _
  have nn (i : α) (_ : i ∈ s) : 0 ≤ if B i G then graphWeight p G else 0 := by
    split
    · exact weightNN _ hp h1 _
    exact le_rfl
  by_cases b : A G
  · obtain ⟨i,hi,bg⟩ := h G b
    rw [if_pos b]
    exact (le_of_eq (if_pos bg).symm).trans (single_le_sum nn hi)
  rw [if_neg b]
  exact sum_nonneg nn

def Dense (U : Finset (Vert n)) (G : Graph n) :=
  5 * U.card ≤ 4 * (es G.Adj U).card

def cut (t : ℕ) := (5*t + 3)/4

lemma localBound {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) {t K : ℕ} (U : Finset (Vert n))
    (ht : U.card = t) (hk : t ≤ K) :
    mass n p (Dense U) ≤ ((K:ℝ)^2)^(cut t) * p^(cut t) := by
  let s := es (⊤ : Graph n).Adj U
  let B := powersetCard (cut t) s
  have sub (G : Graph n) : es G.Adj U ⊆ s := by
    intro e he
    obtain ⟨x,y,l,_⟩ := mem_es.mp he
    exact mem_es.mpr ⟨x,y,l,(SimpleGraph.top_adj _ _).mpr l.ne⟩
  have cover (G : Graph n) (h : Dense U G) : ∃ E ∈ B, E ⊆ pairs G := by
    unfold Dense at h
    have le : cut t ≤ (es G.Adj U).card := by unfold cut; omega
    obtain ⟨E,hE,card⟩ := le_card_iff_exists_subset_card.mp le
    exact ⟨E,mem_powersetCard.mpr ⟨hE.trans (sub G),card⟩,hE.trans (es_mono (subset_univ _))⟩
  apply (unionBound hp h1 (Dense U) B (fun E G => E ⊆ pairs G) cover).trans
  have bound : B.card ≤ (K^2)^(cut t) := by
    have le : s.card ≤ K^2 := by
      have sb : s ⊆ U ×ˢ U := fun _ h => mem_product.mpr ⟨(mem_es.mp h).1,(mem_es.mp h).2.1⟩
      apply (card_le_card sb).trans
      rw [card_product,ht,sq]
      exact Nat.mul_le_mul hk hk
    rw [show B = powersetCard (cut t) s from rfl, card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left le _)
  calc
    _ = ∑ _ ∈ B, p^cut t := by
      apply sum_congr rfl
      intro E hE
      obtain ⟨a,b⟩ := mem_powersetCard.mp hE
      have w : E ⊆ allPairs n := a.trans (es_mono (subset_univ _))
      rw [prescribed w, b]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast bound

def AtSize (n t : ℕ) (G : Graph n) := ∃ U : Finset (Vert n), U.card = t ∧ Dense U G

lemma sizeBound {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) {t K : ℕ} (hk : t ≤ K) :
    mass n p (AtSize n t) ≤ (n:ℝ)^t * (((K:ℝ)^2)^(cut t) * p^(cut t)) := by
  let B := powersetCard t (univ : Finset (Vert n))
  have cover (G : Graph n) (h : AtSize n t G) : ∃ U ∈ B, Dense U G := by
    obtain ⟨U,e,b⟩ := h
    exact ⟨U,mem_powersetCard.mpr ⟨subset_univ U,e⟩,b⟩
  apply (unionBound hp h1 _ B Dense cover).trans
  apply (sum_le_sum (fun U hU => localBound hp h1 U (mem_powersetCard.mp hU).2 hk)).trans
  rw [sum_const,nsmul_eq_mul]
  have bound : B.card ≤ n^t := by
    rw [show B = powersetCard t (univ : Finset (Vert n)) from rfl,card_powersetCard,
      card_univ,Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  gcongr
  exact_mod_cast bound

lemma decay {t : ℕ} {K N C p : ℝ} (hk : 1 ≤ K) (hn : 0 < N) (hc : 1 ≤ C)
    (hp : 0 ≤ p) (hpc : p ≤ C/N) (ht : 1 ≤ t) (big : (C*K^4)^5 ≤ N) :
    N^t * ((K^2)^(cut t) * p^(cut t)) ≤ 1 / K^2 := by
  have hk0 : 0 < K := by linarith
  have hc0 : 0 < C := by linarith
  have hcut : 1 ≤ cut t := by unfold cut; omega
  have hd : cut t ≤ 5*(cut t-t) := by unfold cut; omega
  have add : t + (cut t - t) = cut t := by unfold cut; omega
  have base : 1 ≤ C*K^4 := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hk)
  apply (le_div_iff₀ (by positivity : 0 < K^2)).mpr
  calc
    _ ≤ N^t * ((K^2)^(cut t) * (C/N)^(cut t)) * (K^2)^(cut t) := by
      have k : K^2 ≤ (K^2)^(cut t) :=
        by simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ (n := 2) hk) hcut
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpc _) (by positivity)) (by positivity))
          k (by positivity) (by positivity)
    _ = N^t * (C*K^4)^(cut t) / N^(cut t) := by
      rw [div_pow,mul_pow,show K^4 = K^2*K^2 by ring,mul_pow]
      ring
    _ ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      calc
        _ ≤ N^t * (C*K^4)^(5*(cut t-t)) := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base hd) (by positivity)
        _ ≤ N^t * N^(cut t-t) := by
          rw [pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) big _) (by positivity)
        _ = _ := by rw [← pow_add,add]

lemma sparseBound {K : ℕ} {p C : ℝ} (hk : 1 ≤ K) (hn : 0 < (n : ℝ)) (hc : 1 ≤ C)
    (hp : 0 ≤ p) (h1 : p ≤ 1) (hpc : p ≤ C/n) (big : (C*(K:ℝ)^4)^5 ≤ n) :
    mass n p (fun G => ¬ Sparse G K) ≤ 1 / (K:ℝ) := by
  have cover (G : Graph n) (h : ¬ Sparse G K) : ∃ t ∈ Icc 1 K, AtSize n t G := by
    unfold Sparse at h
    push Not at h
    obtain ⟨U,hU,k,e⟩ := h
    exact ⟨U.card,mem_Icc.mpr ⟨card_pos.mpr hU,k⟩,U,rfl,e⟩
  apply (unionBound hp h1 _ _ _ cover).trans
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (K:ℝ) := by linarith
  calc
    _ ≤ ∑ _ ∈ Icc 1 K, 1/(K:ℝ)^2 := by
      apply sum_le_sum
      intro t ht
      obtain ⟨lo,hi⟩ := mem_Icc.mp ht
      exact (sizeBound hp h1 hi).trans (decay hk' hn hc hp hpc lo big)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      field_simp

lemma massComplement (A : Graph n → Prop) (p : ℝ) :
    mass n p A + mass n p (fun G => ¬ A G) = 1 := by
  have eq := prescribed (empty_subset (allPairs n)) p
  rw [card_empty,pow_zero] at eq
  rw [← eq,mass,mass,mass,← sum_add_distrib]
  apply sum_congr rfl
  intro G _
  by_cases h : A G <;> simp [h]

lemma massMono {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) {A B : Graph n → Prop}
    (h : ∀ G, A G → B G) : mass n p A ≤ mass n p B := by
  unfold mass
  apply sum_le_sum
  intro G _
  by_cases ha : A G
  · rw [if_pos ha,if_pos (h _ ha)]
  rw [if_neg ha]
  split
  · exact weightNN _ hp h1 _
  exact le_rfl

lemma threshold {b C : ℝ} (hb : 1 < b) (hc : 1 ≤ C) (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ r K : ℕ, 1 ≤ K ∧ (2*r+2)*m ≤ K ∧
      (n : ℝ) < b^r ∧ (C*(K:ℝ)^4)^5 ≤ n ∧ 1/(K:ℝ) < ε := by
  let D := 6 * (m+1)
  have d1 : 1 ≤ D := by unfold D; omega
  have d0 : 0 < (D:ℝ) := by exact_mod_cast d1
  have c0 : 0 < C := by linarith
  have b0 : 0 < b := by linarith
  have main : ∀ᶠ r : ℕ in atTop, (C*((D*r:ℕ):ℝ)^4)^5 ≤ b^r := by
    have lim := (tendsto_pow_const_div_const_pow_of_one_lt 20 hb).const_mul
      (C^5 * (D:ℝ)^20)
    rw [mul_zero] at lim
    filter_upwards [lim.eventually_le_const zero_lt_one] with r h
    rw [← mul_div_assoc,div_le_iff₀ (by positivity), one_mul] at h
    push_cast
    convert h using 1
    · rfl
    ring
  obtain ⟨R,hR⟩ := eventually_atTop.1 main
  obtain ⟨L,hL⟩ := exists_nat_gt (1/ε)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (b^(R+L+1)))] with n hn
  have one : 1 ≤ (n:ℝ) := (one_le_pow₀ hb.le).trans hn
  obtain ⟨r,lower,upper⟩ := exists_nat_pow_near one hb
  have rr : R+L+1 ≤ r := by
    by_contra! h
    exact upper.not_ge ((pow_le_pow_right₀ hb.le h).trans hn)
  have rd : r ≤ D*r := Nat.le_mul_of_pos_left r d1
  have le : (2*(r+1)+2)*m ≤ D*r := by
    have l : 2*(r+1)+2 ≤ 6*r := by omega
    apply (Nat.mul_le_mul_right _ l).trans
    unfold D
    nlinarith
  refine ⟨r+1,D*r,by omega,le,upper,(hR r (by omega)).trans lower,?_⟩
  have hk : 0 < ((D*r:ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_iff₀ hk,mul_comm,← div_lt_iff₀ he]
  exact hL.trans_le (by exact_mod_cast (show L ≤ D*r by omega))

theorem result : ∀ c : ℝ, 0 < c → ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => mass n (min 1 (c / (n:ℝ))) (fun G => manyBalls G m δ)) atTop (𝓝 1) := by
  intro c hc m δ hd
  let b := 1 + δ/((m:ℝ)+1)
  have hb : 1 < b := lt_add_of_pos_right _ (by positivity)
  let C := max 1 c
  have hC : 1 ≤ C := le_max_left _ _
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [threshold hb hC m he,eventually_gt_atTop 0] with n h hpos
  obtain ⟨r,K,hk,hK,hn,big,small⟩ := h
  have npos : 0 < (n:ℝ) := by exact_mod_cast hpos
  let p := min 1 (c/(n:ℝ))
  have hp : 0 ≤ p := le_min zero_le_one (by positivity)
  have h1 : p ≤ 1 := min_le_left _ _
  have hpc : p ≤ C/n := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) npos.le)
  let A := fun G : Graph n => manyBalls G m δ
  have bad := sparseBound hk npos hC hp h1 hpc big
  have bound : mass n p (fun G => ¬ A G) ≤ 1/(K:ℝ) := by
    apply le_trans _ bad
    exact massMono hp h1 (fun _ h g => h (deterministic g hK hn))
  have nn : 0 ≤ mass n p (fun G => ¬ A G) := by
    apply sum_nonneg
    intro G _
    split
    · exact weightNN _ hp h1 _
    exact le_rfl
  change dist (mass n p A) 1 < ε
  rw [dist_comm,Real.dist_eq,show 1 - mass n p A = mass n p (fun G => ¬ A G)
    from by linarith [massComplement A p],abs_of_nonneg nn]
  exact bound.trans_lt small

end
end SparseBalls

theorem OMA.solution : OMA.R_arxiv_2108_02185_R1_H3_R1.H4 :=
  SparseBalls.result
