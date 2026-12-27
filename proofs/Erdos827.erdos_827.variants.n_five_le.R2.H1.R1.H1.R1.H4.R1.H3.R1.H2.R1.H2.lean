import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1

/-!
# A matching of clean replacements outside a quartet

The direction of the complex product (x-u)(x-v) controls one of the six
possible radius collisions. Its fibres lie on rectangular conics containing
u and v. Count the remaining five exceptional chords separately.

The bounds follow the outline in cubeysoft's reduction.
-/

namespace RadiusPack
open Finset EuclideanGeometry Erdos827 OMA.CircumradiusHyperbola
open scoped Classical

private noncomputable def direction (a b : ℝ) : Option ℝ :=
  if a = 0 then none else some (b / a)

private theorem eq_direction {a b c d : ℝ} (h : a^2+b^2 ≠ 0) (k : c^2+d^2 ≠ 0) :
    direction a b = direction c d ↔ a*d-b*c=0 := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by intro e; simp [e] at h
    by_cases hc : c = 0 <;> simp [direction,hc,hb]
  by_cases hc : c = 0
  · subst c
    have hd : d ≠ 0 := by intro e; simp [e] at k
    simp [direction,ha,hd]
  simp only [direction, if_neg ha, if_neg hc, Option.some.injEq, div_eq_div_iff ha hc]
  constructor <;> intro he <;> linarith

private def Capped (X : Finset ℝ²) (n : ℕ) : Prop :=
  ∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
    ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) →
    S.card ≤ n

set_option maxHeartbeats 1000000 in
private theorem classify (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (u v : ℝ²) (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v)
    (N : ℕ) (cap : Capped X (N+2)) :
    ∃ f : ℝ² → Option ℝ, ∀ W ⊆ (X.erase u).erase v,
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ t : ℝ, OnCircleOfRadius {u,x,y} t →
        OnCircleOfRadius {v,x,y} t → f x = f y) ∧
      (∀ x ∈ W, (W.filter fun y => f x = f y).card ≤ N) := by
  let a (x : ℝ²) := (x 0-u 0)*(x 0-v 0)-(x 1-u 1)*(x 1-v 1)
  let b (x : ℝ²) := (x 0-u 0)*(x 1-v 1)+(x 1-u 1)*(x 0-v 0)
  let f := fun x => direction (a x) (b x)
  refine ⟨f, ?_⟩
  intro W sub
  have mem {x : ℝ²} (hx : x ∈ W) : x ≠ v ∧ x ≠ u ∧ x ∈ X := by
    simpa only [mem_erase] using sub hx
  have nz {x : ℝ²} (hx : x ∈ W) : a x ^ 2 + b x ^ 2 ≠ 0 :=
    quad_nz (mem hx).2.1 (mem hx).1
  constructor
  · intro x hx y hy ne t h1 h2
    apply (eq_direction (nz hx) (nz hy)).mpr
    have h4 : ({u,v,x,y} : Finset ℝ²).card = 4 := by
      simp [card_insert_of_notMem, hne, (mem hx).2.1.symm, (mem hx).1.symm,
        (mem hy).2.1.symm, (mem hy).1.symm, ne]
    exact type2_hyperbola gp hu hv (mem hx).2.2 (mem hy).2.2 h4 h1 h2
  intro x hx
  let S := W.filter fun y => f x = f y
  let T := insert u (insert v S)
  have nt (y : ℝ²) (hy : y ∈ S) := mem (mem_filter.mp hy).1
  have hu' : u ∉ S := fun h => (nt u h).2.1 rfl
  have hv' : v ∉ S := fun h => (nt v h).1 rfl
  have ht : T.card = S.card + 2 := by
    simp [T, card_insert_of_notMem, hne, hu', hv']
  have subT : T ⊆ X := by
    intro y hy
    simp only [T, mem_insert] at hy
    rcases hy with rfl|rfl|h
    · exact hu
    · exact hv
    · exact (nt y h).2.2
  have rel (y : ℝ²) (hy : y ∈ T) : a x*b y-b x*a y=0 := by
    simp only [T, mem_insert] at hy
    rcases hy with rfl|rfl|h
    · simp [a,b]
    · simp [a,b]
    · exact (eq_direction (nz hx) (nz (mem_filter.mp h).1)).mp (mem_filter.mp h).2
  have q : T.card ≤ N+2 := by
    apply cap T subT
    let M : ℝ² := 2 • (u + v)
    let A := -b x
    let B := a x
    refine ⟨M,A,B,A*((4*u 0-M 0)^2-(4*u 1-M 1)^2)+B*(2*(4*u 0-M 0)*(4*u 1-M 1)), ?_, ?_⟩
    · simpa only [A,B,neg_sq, add_comm] using nz hx
    intro y hy
    have hr := rel y hy
    simp only [M, A, B, two_smul, PiLp.add_apply]
    dsimp only [a,b] at hr ⊢
    linear_combination 16 * hr
  change S.card ≤ N
  omega
end RadiusPack


/-
# Five exceptional pairs per point

Each collision in a quartet occurs on one of its six chords. The chord
opposite the specified pair is treated by the class function f. Each of
the other five contributes at most |W| occurrences by radius_coloring.
-/

namespace RadiusPack

open Finset EuclideanGeometry Erdos827
open scoped Classical

variable {u a b c : ℝ²}

-- Face enumeration from @SeokhunEom's proof of
-- Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1.R1.H1
-- Git blob d712fcd494d7e7561db1dacd9507cee2f4aaaeb5.
private lemma subface (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b)
    {T : Finset ℝ²} (h : T ⊆ ({u,a,b,c} : Finset ℝ²)) (h3 : T.card = 3) :
    T = {a,b,c} ∨ T = {u,a,b} ∨ T = {u,a,c} ∨ T = {u,b,c} := by
  have eq (x y z w : ℝ²) (hw : w ∉ T) (sub : T ⊆ ({w,x,y,z} : Finset ℝ²)) : T = {x,y,z} := by
    apply eq_of_subset_of_card_le _ (card_le_three.trans h3.ge)
    intro v hv
    exact (mem_insert.mp (sub hv)).resolve_left (by rintro rfl; exact hw hv)
  by_cases hu : u ∈ T
  · by_cases ha : a ∈ T
    · by_cases hb : b ∈ T
      · exact Or.inr (Or.inl (eq_of_subset_of_card_le
          (insert_subset hu (insert_subset ha (singleton_subset_iff.mpr hb)))
          (by simp [h3,hua,hub,hab]) |>.symm))
      · exact Or.inr (Or.inr (Or.inl (eq u a c b hb
          (by rw [insert_comm b u,insert_comm b a]; exact h))))
    · exact Or.inr (Or.inr (Or.inr (eq u b c a ha (by rw [insert_comm a u]; exact h))))
  · exact Or.inl (eq a b c u hu h)

private def atChord (g : Finset ℝ² → ℝ) (p q z w : ℝ²) : Prop :=
  w ≠ z ∧ w ≠ p ∧ w ≠ q ∧ g {p,q,z} = g {p,q,w}

private lemma rotate (p q w : ℝ²) : ({w,p,q} : Finset ℝ²) = {p,q,w} := by
  rw [insert_comm w p,pair_comm w q]

private lemma chord_cap {X W : Finset ℝ²} {g : Finset ℝ² → ℝ}
    (bound : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun t => g (insert t B) = r).card ≤ 2)
    (sub : W ⊆ X) {p q z : ℝ²} (hp : p ∈ X) (hq : q ∈ X) (hz : z ∈ X)
    (pq : p ≠ q) (zp : z ≠ p) (zq : z ≠ q) :
    (W.filter (atChord g p q z)).card ≤ 1 := by
  let A := (X \ {p,q}).filter fun w => g (insert w {p,q}) = g {p,q,z}
  have ha : A.card ≤ 2 := bound {p,q} (insert_subset hp (singleton_subset_iff.mpr hq))
    (card_pair pq) _
  have mem : z ∈ A := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz,by simp [zp,zq]⟩,by rw [rotate]⟩
  have inc : W.filter (atChord g p q z) ⊆ A.erase z := by
    intro w hw
    obtain ⟨hw,wz,wp,wq,eq⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨wz,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨sub hw,by simp [wp,wq]⟩,by rw [rotate];exact eq.symm⟩⟩
  exact (card_le_card inc).trans (by rw [card_erase_of_mem mem];omega)

private lemma outside_chords {X : Finset ℝ²} {g : Finset ℝ² → ℝ}
    (hc : ∀ T ⊆ X, T.card = 3 → ∀ r, g T = r ↔ OnCircleOfRadius T r)
    {u v x y : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (uv : u ≠ v) (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) (xy : x ≠ y)
    (no : ∀ t, OnCircleOfRadius {u,x,y} t → ¬ OnCircleOfRadius {v,x,y} t)
    (h0 : ¬ atChord g u v x y) (h1 : ¬ atChord g u x v y) (h2 : ¬ atChord g v x u y)
    (h3 : ¬ atChord g u y v x) (h4 : ¬ atChord g v y u x) :
    HasDistinctCircumradii {u,v,x,y} := by
  have s : ({u,v,x,y} : Finset ℝ²) ⊆ X := by simp [insert_subset_iff,hu,hv,hx,hy]
  have ab : g {u,v,x} ≠ g {u,v,y} := fun e => h0 ⟨xy.symm,yu,yv,e⟩
  have ac : g {u,v,x} ≠ g {u,x,y} := fun e => h1 ⟨yv,yu,xy.symm,by rwa [pair_comm x v]⟩
  have ad : g {u,v,x} ≠ g {v,x,y} := fun e =>
    h2 ⟨yu,yv,xy.symm,by rwa [←rotate v x u]⟩
  have bc : g {u,v,y} ≠ g {u,x,y} := fun e =>
    h3 ⟨xv,xu,xy,by rwa [pair_comm y v,pair_comm y x]⟩
  have bd : g {u,v,y} ≠ g {v,x,y} := fun e =>
    h4 ⟨xu,xv,xy,by rwa [←rotate v y u,pair_comm y x]⟩
  have cd : g {u,x,y} ≠ g {v,x,y} := fun e =>
    no _ ((hc _ (by simp [insert_subset_iff,hu,hx,hy]) (by simp [xu.symm,yu.symm,xy]) _).mp e)
      ((hc _ (by simp [insert_subset_iff,hv,hx,hy]) (by simp [xv.symm,yv.symm,xy]) _).mp rfl)
  intro S hS T hT sc tc st r a b
  have e := ((hc _ (hS.trans s) sc r).mpr a).trans ((hc _ (hT.trans s) tc r).mpr b).symm
  rcases subface uv xu.symm xv.symm hS sc with rfl|rfl|rfl|rfl <;>
    rcases subface uv xu.symm xv.symm hT tc with rfl|rfl|rfl|rfl <;>
      grind only

private theorem add_rows {α : Type} (W : Finset α) (A B C D E : α → α → Prop)
    [DecidableRel A] [DecidableRel B] [DecidableRel C] [DecidableRel D] [DecidableRel E]
    (cover : ∀ x ∈ W, ∀ y ∈ W, A x y ∨ B x y ∨ C x y ∨ D x y ∨ E x y ∨ D y x ∨ E y x)
    (c : ∀ x ∈ W, (W.filter (C x)).card ≤ 1)
    (d : ∀ x ∈ W, (W.filter (D x)).card ≤ 1)
    (e : ∀ x ∈ W, (W.filter (E x)).card ≤ 1) :
    W.card^2 ≤ (∑ x ∈ W, (W.filter (A x)).card) +
      (∑ x ∈ W, (W.filter (B x)).card) + 5*W.card := by
  have bound (P : α → α → Prop) [DecidableRel P] (h : ∀ x ∈ W, (W.filter (P x)).card ≤ 1) :
      (∑ x ∈ W, (W.filter (P x)).card) ≤ W.card := by
    simpa using sum_le_sum h
  have all : W.card^2 ≤ (∑ x ∈ W, (W.filter (A x)).card) +
      (∑ x ∈ W, (W.filter (B x)).card) + (∑ x ∈ W, (W.filter (C x)).card) +
      (∑ x ∈ W, (W.filter (D x)).card) + (∑ x ∈ W, (W.filter (E x)).card) +
      (∑ x ∈ W, (W.filter fun y => D y x).card) +
      (∑ x ∈ W, (W.filter fun y => E y x).card) := by
    simp only [card_filter,←sum_add_distrib]
    rw [show W.card^2 = ∑ _x ∈ W, ∑ _y ∈ W, (1:ℕ) by simp [sq]]
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    rcases cover x hx y hy with h|h|h|h|h|h|h <;> rw [if_pos h] <;> omega
  rw [← OMA.CircumradiusOverlap.exchange W W D,← OMA.CircumradiusOverlap.exchange W W E] at all
  have co := bound C c
  have do' := bound D d
  have eo := bound E e
  omega

theorem completions {β : Type} [DecidableEq β] (X W : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²)) (u v : ℝ²)
    (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) (sub : W ⊆ (X.erase u).erase v)
    (f : ℝ² → β)
    (hf : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ t : ℝ, OnCircleOfRadius {u,x,y} t →
      OnCircleOfRadius {v,x,y} t → f x = f y) :
    W.card ^ 2 ≤ (∑ x ∈ W, (W.filter fun y =>
        y ≠ x ∧ HasDistinctCircumradii (insert u (insert v ({x,y} : Finset ℝ²)))).card) +
      (∑ x ∈ W, (W.filter fun y => f x = f y).card) + 5 * W.card := by
  obtain ⟨g,hg,hd⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  have mem (x) (hx : x ∈ W) : x ≠ v ∧ x ≠ u ∧ x ∈ X := by
    simpa only [mem_erase] using sub hx
  have wx : W ⊆ X := fun x hx => (mem x hx).2.2
  refine add_rows W (fun x y => y ≠ x ∧ HasDistinctCircumradii {u,v,x,y})
    (fun x y => f x = f y) (atChord g u v)
    (fun x => atChord g u x v) (fun x => atChord g v x u) ?_ ?_ ?_ ?_
  · intro x hx y hy
    by_contra! h
    obtain ⟨bad,ne,c0,c1,c2,c3,c4⟩ := h
    obtain ⟨xv,xu,mx⟩ := mem x hx
    obtain ⟨yv,yu,my⟩ := mem y hy
    have xy : x ≠ y := fun e => ne (congrArg f e)
    exact bad xy.symm (outside_chords hg hu hv mx my hne xu xv yu yv xy
      (fun t a b => ne (hf x hx y hy xy t a b)) c0 c1 c2 c3 c4)
  · intro x hx
    obtain ⟨xv,xu,mx⟩ := mem x hx
    exact chord_cap hd wx hu hv mx hne xu xv
  · intro x hx
    obtain ⟨xv,xu,mx⟩ := mem x hx
    exact chord_cap hd wx hu mx hv xu.symm hne.symm xv.symm
  · intro x hx
    obtain ⟨xv,xu,mx⟩ := mem x hx
    exact chord_cap hd wx hv mx hu xv.symm hne xu.symm

end RadiusPack


/-
# Packing the direction classes

If every class has size at most N, the sum of their squared sizes is
bounded by filling classes to size N before starting another class.
The constants here are for the two conic caps in the reductions by
@cubeysoft.
-/

namespace RadiusPack
open Finset
open scoped Classical

private theorem pack {α β : Type} [DecidableEq α] [DecidableEq β]
    (W : Finset α) (f : α → β) (N : ℕ)
    (cap : ∀ x ∈ W, (W.filter fun y => f x = f y).card ≤ N) :
    ∃ q r : ℕ, W.card = q * N + r ∧ r ≤ N ∧
      (∑ x ∈ W, (W.filter fun y => f x = f y).card) ≤ q * N ^ 2 + r ^ 2 := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases h : W.Nonempty
    · obtain ⟨x, hx⟩ := h
      let A := W.filter fun y => f x = f y
      have hA : A ⊆ W := filter_subset _ _
      have hN : A.card ≤ N := cap x hx
      have hne : A.Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
      have hrest (y : α) (hy : y ∈ W \ A) :
          ((W \ A).filter fun z => f y = f z) = (W.filter fun z => f y = f z) := by
        ext z
        simp only [mem_filter, mem_sdiff]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · rintro ⟨hz, he⟩
          refine ⟨⟨hz, ?_⟩, he⟩
          intro hzA
          have hxy := (mem_filter.mp hzA).2.trans he.symm
          exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hxy⟩)
      have hsum : (∑ y ∈ A, (W.filter fun z => f y = f z).card) = A.card * A.card := by
        apply sum_const_nat
        intro y hy
        rw [← (mem_filter.mp hy).2]
      obtain ⟨q, r, hq, hr, hs⟩ := ih (W \ A) (sdiff_ssubset hA hne) (by
        intro y hy
        rw [hrest y hy]
        exact cap y (mem_sdiff.mp hy).1)
      have he : W.card = q * N + r + A.card := by
        rw [← hq, card_sdiff_add_card_eq_card hA]
      have hb : (∑ y ∈ W, (W.filter fun z => f y = f z).card) ≤
          q * N ^ 2 + r ^ 2 + A.card ^ 2 := by
        rw [← sum_sdiff hA, hsum, sq A.card]
        apply Nat.add_le_add_right
        rw [← sum_congr (rfl : W \ A = W \ A) (fun y hy => congrArg Finset.card (hrest y hy))]
        exact hs
      by_cases hfill : r + A.card ≤ N
      · refine ⟨q, r + A.card, by omega, hfill, hb.trans ?_⟩
        nlinarith
      · refine ⟨q + 1, r + A.card - N, ?_, by omega, hb.trans ?_⟩
        · rw [Nat.add_mul, one_mul]
          omega
        · have hle : N ≤ r + A.card := by omega
          zify [hle] at hr hN ⊢
          nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hN)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨0, 0, by simp⟩

theorem mass {α β : Type} [DecidableEq α] [DecidableEq β]
    (W : Finset α) (f : α → β) (N : ℕ)
    (cap : ∀ x ∈ W, (W.filter fun y => f x = f y).card ≤ N) :
    let s := ∑ x ∈ W, (W.filter fun y => f x = f y).card
    (W.card = 35 → N = 14 → s ≤ 441) ∧
    (W.card = 31 → N = 22 → s ≤ 565) ∧
    (26 ≤ W.card → W.card ≤ 31 → N = 22 → 30 + s + 5 * W.card < W.card ^ 2) := by
  dsimp only
  obtain ⟨q, r, hq, hr, hs⟩ := pack W f N cap
  refine ⟨?_, ?_, ?_⟩
  · rintro hw rfl
    have hq' : q = 2 := by omega
    have hr' : r = 7 := by omega
    rw [hq', hr'] at hs
    exact hs
  · rintro hw rfl
    have hq' : q = 1 := by omega
    have hr' : r = 9 := by omega
    rw [hq', hr'] at hs
    exact hs
  · rintro lo hi rfl
    have hq' : q = 1 := by omega
    rw [hq'] at hs hq
    have hr' : 4 ≤ r := by omega
    rw [hq]
    nlinarith only [hs, hr']

end RadiusPack


namespace RadiusPack

open Finset
open scoped Classical

variable {α : Type} [DecidableEq α]

private def Pack (S : Finset α) (P : Finset α → Prop) (M : Finset (Finset α)) : Prop :=
  (∀ e ∈ M, e ⊆ S ∧ e.card = 2 ∧ P e) ∧ (M : Set (Finset α)).Pairwise Disjoint

omit [DecidableEq α] in
private lemma pack_max (S : Finset α) (P : Finset α → Prop) :
    ∃ M : Finset (Finset α), Pack S P M ∧ ∀ N, Pack S P N → N.card ≤ M.card := by
  let A := S.powerset.powerset.filter (Pack S P)
  have eq : ∀ M, M ∈ A ↔ Pack S P M := by
    intro M
    refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr fun e he => mem_powerset.mpr (h.1 e he).1, h⟩
  have ne : A.Nonempty := ⟨∅, (eq _).mpr (by simp [Pack])⟩
  obtain ⟨M, hM, hm⟩ := exists_max_image A card ne
  exact ⟨M, (eq M).mp hM, fun N hN => hm N ((eq N).mpr hN)⟩

variable {S : Finset α} {P : Finset α → Prop} {M : Finset (Finset α)}

omit [DecidableEq α] in
private lemma Pack.restrict (h : Pack S P M) {N : Finset (Finset α)} (sub : N ⊆ M) :
    Pack S P N :=
  ⟨fun e he => h.1 e (sub he), h.2.mono sub⟩

private lemma Pack.adjoin (h : Pack S P M) {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) (hp : P {a,b})
    (fa : ∀ e ∈ M, a ∉ e) (fb : ∀ e ∈ M, b ∉ e) :
    Pack S P (insert {a,b} M) ∧ (insert {a,b} M).card = M.card + 1 := by
  have hn : ({a,b} : Finset α) ∉ M := fun t => fa _ t (by simp)
  refine ⟨⟨?_, ?_⟩, card_insert_of_notMem hn⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact ⟨insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩, card_pair hne, hp⟩
    exact h.1 e he
  · rw [coe_insert, Set.pairwise_insert_of_symm]
    refine ⟨h.2, fun e he _ => ?_⟩
    exact disjoint_left.mpr fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact fa e he
      rw [mem_singleton.mp hx]
      exact fb e he

private lemma free_out {x : α} (hx : x ∈ S \ M.biUnion id) : ∀ e ∈ M, x ∉ e :=
  fun e he h => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨e,he,h⟩)

private lemma no_free_edge (h : Pack S P M) (hm : ∀ N, Pack S P N → N.card ≤ M.card)
    {x y : α} (hx : x ∈ S \ M.biUnion id) (hy : y ∈ S \ M.biUnion id)
    (hne : y ≠ x) : ¬ P {x,y} := by
  intro hp
  obtain ⟨h', he⟩ := h.adjoin (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hne.symm hp
    (free_out hx) (free_out hy)
  have := hm _ h'
  omega

/-- A two-edge augmentation is impossible. -/
private lemma cannot_swap (h : Pack S P M) (hm : ∀ N, Pack S P N → N.card ≤ M.card)
    {a b x y : α} (he : ({a,b} : Finset α) ∈ M) (hab : a ≠ b)
    (hx : x ∈ S \ M.biUnion id) (hy : y ∈ S \ M.biUnion id)
    (hax : P {a,x}) (hby : P {b,y}) : x = y := by
  by_contra hxy
  have ha : a ∈ S := (h.1 _ he).1 (by simp)
  have hb : b ∈ S := (h.1 _ he).1 (by simp)
  have hxa : x ≠ a := fun ha' => free_out hx _ he (by simp [ha'])
  have hxb : x ≠ b := fun hb' => free_out hx _ he (by simp [hb'])
  have hya : y ≠ a := fun ha' => free_out hy _ he (by simp [ha'])
  have hyb : y ≠ b := fun hb' => free_out hy _ he (by simp [hb'])
  have hold : ∀ e ∈ M.erase {a,b}, ∀ z ∈ ({a,b} : Finset α), z ∉ e := by
    intro e he' z hz
    obtain ⟨hne, hme⟩ := mem_erase.mp he'
    exact disjoint_left.mp (h.2 he hme hne.symm) hz
  obtain ⟨h₁,c₁⟩ := (h.restrict (erase_subset {a,b} M)).adjoin ha (mem_sdiff.mp hx).1
    hxa.symm hax (fun e h' => hold e h' a (by simp))
      (fun e h' => free_out hx e (mem_erase.mp h').2)
  obtain ⟨h₂,c₂⟩ := h₁.adjoin hb (mem_sdiff.mp hy).1 hyb.symm hby (by
    intro e he'
    rcases mem_insert.mp he' with rfl | he'
    · simp [hab.symm, hxb.symm]
    exact hold e he' b (by simp)) (by
    intro e he'
    rcases mem_insert.mp he' with rfl | he'
    · simp [hya, Ne.symm hxy]
    exact free_out hy e (mem_erase.mp he').2)
  have := hm _ h₂
  have := card_erase_add_one he
  omega

/-- Keep just one endpoint of each edge, with at most one unmatched neighbour. -/
private lemma low_end (h : Pack S P M) (hm : ∀ N, Pack S P N → N.card ≤ M.card) :
    ∀ e ∈ M, ∃ x ∈ e, ((S \ M.biUnion id).filter fun y => y ≠ x ∧ P {x,y}).card ≤ 1 := by
  intro e he
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (h.1 _ he).2.1
  by_cases ha : ((S \ M.biUnion id).filter fun y => y ≠ a ∧ P {a,y}).card ≤ 1
  · exact ⟨a, by simp, ha⟩
  obtain ⟨x,hx,x',hx',hne⟩ := one_lt_card.mp (lt_of_not_ge ha)
  refine ⟨b, by simp, card_le_one.mpr fun y hy _z _hz => ?_⟩
  obtain ⟨hy',_,hby⟩ := mem_filter.mp hy
  obtain ⟨u,_,v⟩ := mem_filter.mp hx
  obtain ⟨u',_,v'⟩ := mem_filter.mp hx'
  exact (hne ((cannot_swap h hm he hab u hy' v hby).trans
    (cannot_swap h hm he hab u' hy' v' hby).symm)).elim

private noncomputable def edges (P : Finset α → Prop) (A B : Finset α) : ℕ :=
  ∑ x ∈ A, (B.filter fun y => y ≠ x ∧ P {x,y}).card

private lemma edges_symm (P : Finset α → Prop) (A B : Finset α) :
    edges P A B = edges P B A := by
  unfold edges
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [ne_comm, pair_comm]

private lemma edges_split (P : Finset α → Prop) (A B C : Finset α) (hd : Disjoint A B) :
    edges P (A ∪ B) C = edges P A C + edges P B C :=
  sum_union hd

private lemma edges_small (P : Finset α → Prop) (A : Finset α) (ha : A.card ≤ 5) :
    edges P A A ≤ 20 := by
  calc
    edges P A A ≤ ∑ _x ∈ A, 4 := by
      refine sum_le_sum fun x hx => ?_
      have hsub : (A.filter fun y => y ≠ x ∧ P {x,y}) ⊆ A.erase x :=
        fun y hy => mem_erase.mpr ⟨(mem_filter.mp hy).2.1, (mem_filter.mp hy).1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hx]; omega)
    _ = A.card * 4 := by simp
    _ ≤ 20 := by omega

private lemma sparse (P : Finset α → Prop) (A B : Finset α) (hd : Disjoint A B)
    (ha : A.card ≤ 5)
    (hl : ∀ x ∈ A, (B.filter fun y => y ≠ x ∧ P {x,y}).card ≤ 1)
    (hz : ∀ x ∈ B, ∀ y ∈ B, y ≠ x → ¬P {x,y}) :
    edges P (A ∪ B) (A ∪ B) ≤ 30 := by
  have he : edges P A B ≤ 5 := calc
    edges P A B ≤ ∑ _x ∈ A, 1 := sum_le_sum hl
    _ = A.card := by simp
    _ ≤ 5 := ha
  have hz' : edges P B B = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have eq : (B.filter fun y => y ≠ x ∧ P {x,y}) = ∅ := by
      ext y
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun h => hz x hx y h.1 h.2.1 h.2.2
    rw [eq,card_empty]
  rw [edges_split P A B _ hd, edges_symm P A (A ∪ B), edges_symm P B (A ∪ B),
    edges_split P A B _ hd, edges_split P A B _ hd, edges_symm P B A]
  have := edges_small P A ha
  omega

theorem matching (S : Finset α) (hs : S.card = 31) (P : Finset α → Prop)
    (dense : ∀ W ⊆ S, 26 ≤ W.card → 30 < ∑ x ∈ W, (W.filter fun y => y ≠ x ∧ P {x,y}).card) :
    ∃ M : Finset (Finset α), ((∀ e ∈ M, e ⊆ S ∧ e.card = 2 ∧ P e) ∧
      (M : Set (Finset α)).Pairwise Disjoint) ∧ M.card = 6 := by
  obtain ⟨M,h,hm⟩ := pack_max S P
  by_cases h6 : 6 ≤ M.card
  · obtain ⟨N,sub,hn⟩ := exists_subset_card_eq h6
    exact ⟨N, h.restrict sub, hn⟩
  obtain ⟨a, _ha⟩ := card_pos.mp (show 0 < S.card by omega)
  let : Nonempty α := ⟨a⟩
  choose! g hg hl using low_end h hm
  let A := M.image g
  let B := S \ M.biUnion id
  have aeq : A.card = M.card := by
    refine card_image_iff.mpr fun e he f hf heq => ?_
    by_contra hne
    exact disjoint_left.mp (h.2 he hf hne) (hg e he) (heq.symm ▸ hg f hf)
  have sub : A ⊆ S := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (h.1 e he).1 (hg e he)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hb => ?_
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact free_out hb e he (hg e he)
  have hb : 31 - 2*M.card ≤ B.card := by
    have hu : (M.biUnion id).card ≤ 2 * M.card := calc
      _ ≤ ∑ e ∈ M, (id e).card := card_biUnion_le
      _ = ∑ _e ∈ M, 2 := sum_congr rfl fun e he => (h.1 e he).2.1
      _ = 2 * M.card := by simp [Nat.mul_comm]
    have := le_card_sdiff (M.biUnion id) S
    unfold B
    omega
  have hc : 26 ≤ (A ∪ B).card := by
    rw [card_union_of_disjoint hd]
    omega
  have he : edges P (A ∪ B) (A ∪ B) ≤ 30 := by
    refine sparse P A B hd (by omega) ?_ (fun _ hx _ hy => no_free_edge h hm hx hy)
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact hl e he
  exact (not_lt_of_ge he (dense _ (union_subset sub sdiff_subset) hc)).elim

end RadiusPack


/- Count ordered extensions of a fixed pair by incidences with four-element sets. -/

namespace RadiusPack
open Finset
open scoped Classical

theorem four {α : Type} [DecidableEq α] (B : Finset α) (u v : α)
    (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (P : Finset α → Prop) :
    let W := (B.erase u).erase v
    (∑ x ∈ W, (W.filter fun y => y ≠ x ∧ P (insert u (insert v ({x,y} : Finset α)))).card) ≤
      2 * ((B.powersetCard 4).filter fun Q => u ∈ Q ∧ v ∈ Q ∧ P Q).card := by
  intro W
  let T := (B.powersetCard 4).filter fun Q => u ∈ Q ∧ v ∈ Q ∧ P Q
  have spec (x : α) (hx : x ∈ W) : x ≠ v ∧ x ≠ u ∧ x ∈ B := by
    simpa only [W, mem_erase] using hx
  refine le_trans (b := ∑ x ∈ W, (T.filter fun Q => x ∈ Q).card) ?_ ?_
  · apply sum_le_sum
    intro x hx
    obtain ⟨hxv, hxu, hxb⟩ := spec x hx
    apply card_le_card_of_injOn (fun y => insert u (insert v ({x,y} : Finset α)))
    · intro y hy
      obtain ⟨hyw, hyx, hP⟩ := mem_filter.mp hy
      obtain ⟨hyv, hyu, hyb⟩ := spec y hyw
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
        by simp, by simp, hP⟩, by simp⟩
      · intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp [hne, hxu.symm, hyu.symm]),
          card_insert_of_notMem (by simp [hxv.symm, hyv.symm]), card_pair hyx.symm]
    · intro y hy z _ heq
      obtain ⟨hyw, hyx, _⟩ := mem_filter.mp hy
      obtain ⟨hyv, hyu, _⟩ := spec y hyw
      dsimp only at heq
      have hy' : y ∈ insert u (insert v ({x,z} : Finset α)) := by
        rw [← heq]
        simp
      simpa [hyu, hyv, hyx] using hy'
  · change _ ≤ 2 * T.card
    simp_rw [card_filter]
    rw [sum_comm]
    rw [Nat.mul_comm]
    refine le_of_eq (sum_const_nat ?_)
    intro Q hQ
    obtain ⟨hB, huQ, hvQ, _⟩ := mem_filter.mp hQ
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hB
    have he : (W.filter fun x => x ∈ Q) = (Q.erase u).erase v := by
      ext x
      simp only [mem_filter, W, mem_erase]
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, hsub h.2.2⟩, h.2.2⟩⟩
    rw [← card_filter, he, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hvQ⟩),
      card_erase_of_mem huQ, hsize]

end RadiusPack

namespace RadiusPack
open Finset EuclideanGeometry Erdos827
open scoped Classical

theorem quartet : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro X n gp cap Q sq size u hu v hv ne
  let B := X \ Q
  let S := (B.erase u).erase v
  have small : B ⊆ X := sdiff_subset
  have sb : B.card = 33 := by simp only [B, card_sdiff_of_subset sq, size, n]
  have hs : S.card = 31 := by
    have hv' : v ∈ B.erase u := mem_erase.mpr ⟨ne.symm,hv⟩
    unfold S
    rw [card_erase_of_mem hv', card_erase_of_mem (show u ∈ B from hu), sb]
  have sub : S ⊆ (X.erase u).erase v := by
    intro x hx
    simp only [S, mem_erase] at hx ⊢
    exact ⟨hx.1, hx.2.1, small hx.2.2⟩
  obtain ⟨f, good⟩ := classify X gp u v (small hu) (small hv) ne 22 cap
  constructor
  · obtain ⟨hf,hcap⟩ := good S sub
    have hi := completions X S gp u v (small hu) (small hv) ne sub f hf
    have hm := (mass S f 22 hcap).2.1 hs rfl
    have ord := four B u v hu hv ne HasDistinctCircumradii
    rw [hs] at hi
    dsimp only [S, B] at hi hm ord
    omega
  · apply matching S hs (fun e => HasDistinctCircumradii (insert u (insert v e)))
    intro W sw nW
    have sw' := Subset.trans sw sub
    obtain ⟨hf,hcap⟩ := good W sw'
    have hi := completions X W gp u v (small hu) (small hv) ne sw' f hf
    have hm := (mass W f 22 hcap).2.2 nW ((card_le_card sw).trans hs.le) rfl
    omega
end RadiusPack

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 :=
  RadiusPack.quartet
