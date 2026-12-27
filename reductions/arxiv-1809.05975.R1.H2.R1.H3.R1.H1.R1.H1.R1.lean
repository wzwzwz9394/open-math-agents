import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H1_R1

open SimpleGraph OMA.S_arxiv_1809_05975

private def SmallerMinorsColorable {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    Fintype.card W < Fintype.card V →
    (∃ B : W → Set V,
      (∀ w, (B w).Nonempty ∧ (G.induce (B w)).Connected) ∧
      (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
      (∀ u v, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)) →
    H.Colorable 5

private def Apex {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ v : V, let D := G.induce {u | u ≠ v}
    ¬ HasCompleteMinor D 5 ∧
    ¬ (∃ B : Fin 3 ⊕ Fin 3 → Set ↥{u : V | u ≠ v},
      (∀ w, (B w).Nonempty ∧ (D.induce (B w)).Connected) ∧
      (∀ u w, u ≠ w → Disjoint (B u) (B w)) ∧
      (∀ i j : Fin 3, ∃ x ∈ B (Sum.inl i), ∃ y ∈ B (Sum.inr j), D.Adj x y))

private def InFourClique {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ S : Finset V, S.card = 4 ∧ v ∈ S ∧ G.IsClique (S : Set V)

private def CommonNeighbors {V : Type} (G : SimpleGraph V) (a b : V) : Set V :=
  {x | G.Adj a x ∧ G.Adj b x}

-- The three configurations of Robertson, Seymour and Thomas, (13.1).
private def SquareCase {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ a b c d, Function.Injective (![a, b, d, c] : Fin 4 → V) ∧
    G.Adj a b ∧ G.Adj b d ∧ G.Adj d c ∧ G.Adj c a ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧
    (CommonNeighbors G a b).ncard = 2 ∧ (CommonNeighbors G a c).ncard = 2 ∧
    G.degree a = 7 ∧ G.degree b = 7 ∧ G.degree c = 7 ∧
    ¬ InFourClique G a ∧ ¬ InFourClique G b ∧ ¬ InFourClique G c ∧
    (G.degree d = 7 ∨ (G.degree d = 8 ∧ ¬ InFourClique G d))

private def Configurations {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∃ a b, G.Adj a b ∧ (CommonNeighbors G a b).ncard = 3 ∧
    G.degree a = 7 ∧ G.degree b = 8 ∧ ¬ InFourClique G a ∧ ¬ InFourClique G b) ∨
  (∃ a b, G.Adj a b ∧ (CommonNeighbors G a b).ncard = 3 ∧
    G.degree a = 7 ∧ G.degree b = 7 ∧ ¬ InFourClique G a) ∨
  SquareCase G

private def Square : SimpleGraph (Fin 4) where
  Adj i j := i.val % 2 ≠ j.val % 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

-- Removing the vertices d leaves an exterior colored through a smaller minor.
-- Each exterior edge projects to two distinct branch sets. The budget bounds
-- the number of branch sets seen by each removed vertex.
private def Contraction {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (K : SimpleGraph (Fin k)) (budget : Fin k → ℕ) : Prop :=
  ∃ (d : Fin k → V) (m : ℕ), Function.Injective d ∧ m < Fintype.card V ∧
    (∀ i j, G.Adj (d i) (d j) → K.Adj i j) ∧
    ∃ (B : Fin m → Set V) (f : ↥(Set.range d)ᶜ → Fin m),
      (∀ w, (B w).Nonempty ∧ (G.induce (B w)).Connected) ∧
      (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
      (∀ x, x.val ∈ B (f x)) ∧
      (∀ x y, G.Adj x.val y.val → f x ≠ f y) ∧
      (∀ i, ({w | ∃ x, G.Adj (d i) x.val ∧ f x = w} : Set (Fin m)).ncard ≤ budget i)

-- The configuration existence argument, through (13.1).
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ HasCompleteMinor G 6 → ¬ G.Colorable 5 → SmallerMinorsColorable G →
    ¬ Apex G → Configurations G

-- The square preparation in (13.6), up to choosing the lists.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ HasCompleteMinor G 6 → ¬ G.Colorable 5 → SmallerMinorsColorable G →
    ¬ Apex G → SquareCase G → Contraction G Square (fun _ => 3)

-- The coloring step, including the four-cycle list argument of (13.5).
def H3 : Prop :=
  (∀ A B : Finset (Fin 5), 1 ≤ A.card → 2 ≤ B.card →
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b) ∧
  (∀ A B C D : Finset (Fin 5), 2 ≤ A.card → 2 ≤ B.card → 2 ≤ C.card → 2 ≤ D.card →
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a)

-- The spare leaf in the degree-seven and degree-eight case, from (13.2).
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ HasCompleteMinor G 6 → ¬ G.Colorable 5 → SmallerMinorsColorable G → ¬ Apex G →
    ∀ a b, G.Adj a b → (CommonNeighbors G a b).ncard = 3 →
    G.degree a = 7 → G.degree b = 8 → ¬ InFourClique G a → ¬ InFourClique G b →
    ∃ z, z ≠ a ∧ G.Adj b z ∧ ¬ G.Adj a z ∧ ∀ x ∈ CommonNeighbors G a b, ¬ G.Adj z x

theorem extend {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {K : SimpleGraph (Fin k)} {budget : Fin k → ℕ}
    (hsmall : SmallerMinorsColorable G) (hcontract : Contraction G K budget)
    (hlist : ∀ L : Fin k → Finset (Fin 5), (∀ i, 5 ≤ budget i + (L i).card) →
      ∃ g : Fin k → Fin 5, (∀ i, g i ∈ L i) ∧ (∀ i j, K.Adj i j → g i ≠ g j)) :
    G.Colorable 5 := by
  classical
  obtain ⟨d, m, hd, hm, hK, B, f, hB, hdisj, hmem, hne, hbound⟩ := hcontract
  let H : SimpleGraph (Fin m) :=
    { Adj := fun i j => i ≠ j ∧ ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y
      symm := ⟨by
        rintro i j ⟨hne, x, hx, y, hy, hadj⟩
        exact ⟨hne.symm, y, hy, x, hx, hadj.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  obtain ⟨c⟩ := hsmall (Fin m) H (by simpa using hm)
    ⟨B, hB, hdisj, fun _ _ h => h.2⟩
  have hc (x y : ↥(Set.range d)ᶜ) (h : G.Adj x.val y.val) : c (f x) ≠ c (f y) :=
    c.valid (show H.Adj (f x) (f y) from ⟨hne x y h, x.val, hmem x, y.val, hmem y, h⟩)
  let seen (i : Fin k) : Set (Fin m) := {w | ∃ x, G.Adj (d i) x.val ∧ f x = w}
  let used (i : Fin k) : Finset (Fin 5) := (seen i).toFinite.toFinset.image c
  let L (i : Fin k) : Finset (Fin 5) := Finset.univ \ used i
  have hused (i : Fin k) : (used i).card ≤ budget i := by
    have himage : (used i).card ≤ (seen i).toFinite.toFinset.card := Finset.card_image_le
    rw [← Set.ncard_eq_toFinset_card (seen i) (seen i).toFinite] at himage
    exact himage.trans (hbound i)
  obtain ⟨g, hg, hvalid⟩ := hlist L (fun i => by
    have ht : (L i).card + (used i).card = 5 := by
      simpa only [Fintype.card_fin, Finset.card_univ] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used i))
    have hb := hused i
    omega)
  have hcross (i : Fin k) (x : ↥(Set.range d)ᶜ) (h : G.Adj (d i) x.val) : g i ≠ c (f x) := by
    intro heq
    apply (Finset.mem_sdiff.mp (hg i)).2
    rw [heq]
    exact Finset.mem_image.mpr ⟨f x, (Set.Finite.mem_toFinset (seen i).toFinite).mpr ⟨x, h, rfl⟩, rfl⟩
  let col (v : V) : Fin 5 :=
    if h : v ∈ Set.range d then g h.choose else c (f ⟨v, h⟩)
  have inside (i : Fin k) : col (d i) = g i := by
    have hi : d i ∈ Set.range d := ⟨i, rfl⟩
    simpa only [col, dif_pos hi] using congrArg g (hd hi.choose_spec)
  have outside (x : ↥(Set.range d)ᶜ) : col x.val = c (f x) := by
    exact dif_neg x.property
  have casesVertex (v : V) : (∃ i, d i = v) ∨ (∃ x : ↥(Set.range d)ᶜ, x.val = v) := by
    by_cases hv : v ∈ Set.range d
    · exact Or.inl hv
    · exact Or.inr ⟨⟨v, hv⟩, rfl⟩
  refine ⟨Coloring.mk col ?_⟩
  intro x y hxy
  rcases casesVertex x with ⟨i, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases casesVertex y with ⟨j, rfl⟩ | ⟨y, rfl⟩
  · simpa only [inside] using hvalid i j (hK i j hxy)
  · simpa only [inside, outside] using hcross i y hxy
  · simpa only [inside, outside] using (hcross j x hxy.symm).symm
  · simpa only [outside] using hc x y hxy

private theorem edgeLists (h : H3) (L : Fin 2 → Finset (Fin 5))
    (hL : ∀ i, 5 ≤ (![4, 3] : Fin 2 → ℕ) i + (L i).card) :
    ∃ g : Fin 2 → Fin 5, (∀ i, g i ∈ L i) ∧
      (∀ i j, (⊤ : SimpleGraph (Fin 2)).Adj i j → g i ≠ g j) := by
  have h0 : 1 ≤ (L 0).card := by
    have hh := hL 0
    change 5 ≤ 4 + (L 0).card at hh
    omega
  have h1 : 2 ≤ (L 1).card := by
    have hh := hL 1
    change 5 ≤ 3 + (L 1).card at hh
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := h.1 (L 0) (L 1) h0 h1
  refine ⟨![a, b], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hab
    · exact hab.symm
    · exact False.elim (hij rfl)

private theorem squareLists (hl : H3) (L : Fin 4 → Finset (Fin 5))
    (hL : ∀ i, 5 ≤ 3 + (L i).card) :
    ∃ g : Fin 4 → Fin 5, (∀ i, g i ∈ L i) ∧ (∀ i j, Square.Adj i j → g i ≠ g j) := by
  have h (i) : 2 ≤ (L i).card := by have := hL i; omega
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hbc, hcd, hda⟩ :=
    hl.2 (L 0) (L 1) (L 2) (L 3) (h 0) (h 1) (h 2) (h 3)
  refine ⟨![a, b, c, d], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (hij rfl) | exact hab | exact hab.symm |
        exact hbc | exact hbc.symm | exact hcd | exact hcd.symm | exact hda | exact hda.symm

-- Contract two stars centered on the endpoints of the edge. Their leaves are
-- stable, and the leaves of the star at a avoid the neighborhood of b.
private theorem pairContraction {V : Type} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (A B : Set V)
    (hA : ∀ x ∈ A, G.Adj a x ∧ x ≠ b ∧ ¬ G.Adj b x)
    (hB : ∀ x ∈ B, G.Adj b x ∧ x ≠ a)
    (hsA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hsB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hex : A.Nonempty)
    (ha : (G.neighborSet a \ insert b (A ∪ B)).ncard ≤ 1)
    (hb : (G.neighborSet b \ insert a B).ncard ≤ 3) :
    Contraction G (⊤ : SimpleGraph (Fin 2)) ![4, 3] := by
  classical
  have haA : a ∉ A := fun h => (hA a h).1.ne rfl
  have hbA : b ∉ A := fun h => (hA b h).2.1 rfl
  have haB : a ∉ B := fun h => (hB a h).2 rfl
  have hbB : b ∉ B := fun h => (hB b h).1.ne rfl
  let p (x : V) := if x ∈ A then a else if x ∈ B then b else x
  have pa : p a = a := by simp [p, haA, haB]
  have pb : p b = b := by simp [p, hbA, hbB]
  have pA (x) (hx : x ∈ A) : p x = a := if_pos hx
  have pB (x) (hx : x ∈ B) : p x = b := by
    have hn : x ∉ A := fun h => (hA x h).2.2 (hB x hx).1
    simp [p, hn, hx]
  have pOther (x) (hx : x ∉ A) (hy : x ∉ B) : p x = x := by simp [p, hx, hy]
  have hp (x : V) : p (p x) = p x ∧ (p x = x ∨ G.Adj (p x) x) := by
    by_cases hx : x ∈ A
    · rw [pA x hx]
      exact ⟨pa, Or.inr (hA x hx).1⟩
    by_cases hy : x ∈ B
    · rw [pB x hy]
      exact ⟨pb, Or.inr (hB x hy).1⟩
    have hh := pOther x hx hy
    rw [hh, hh]
    exact ⟨rfl, Or.inl rfl⟩
  let : Fintype ↥(Set.range p) := Fintype.ofFinite _
  let m := Fintype.card ↥(Set.range p)
  let e : ↥(Set.range p) ≃ Fin m := Fintype.equivFin _
  let f (x : V) : Fin m := e ⟨p x, Set.mem_range_self x⟩
  have feq (x y : V) (h : p x = p y) : f x = f y := congrArg e (Subtype.ext h)
  let d : Fin 2 → V := ![b, a]
  have hd : Function.Injective d := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab.ne h.symm).elim
    · exact (hab.ne h).elim
    · rfl
  have outside (x : ↥(Set.range d)ᶜ) : x.val ≠ a ∧ x.val ≠ b := by
    refine ⟨fun h => x.property ?_, fun h => x.property ?_⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨0, h.symm⟩
  have hlt : m < Fintype.card V := by
    obtain ⟨x, hx⟩ := hex
    refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := x) ?_
    rintro ⟨q, hqx⟩
    obtain ⟨y, hyq⟩ := q.property
    have hy : p y = x := hyq.trans hqx
    by_cases hyA : y ∈ A
    · rw [pA y hyA] at hy
      exact haA (hy.symm ▸ hx)
    by_cases hyB : y ∈ B
    · rw [pB y hyB] at hy
      exact hbA (hy.symm ▸ hx)
    rw [pOther y hyA hyB] at hy
    exact hyA (hy.symm ▸ hx)
  let branch (i : Fin m) : Set V := {x | p x = (e.symm i).val}
  refine ⟨d, m, hd, hlt, fun i j h => fun heq => h.ne (congrArg d heq),
    branch, fun x => f x.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    let r := e.symm i
    obtain ⟨x, hx⟩ := r.property
    have hr : p r.val = r.val := by rw [← hx]; exact (hp x).1
    let center : ↥(branch i) := ⟨r.val, hr⟩
    have reach (y : ↥(branch i)) : (G.induce (branch i)).Reachable center y := by
      have hh : p y.val = r.val := y.property
      rcases (hp y.val).2 with h | h
      · have hy : center = y := Subtype.ext (hh.symm.trans h)
        rw [hy]
      · have ha' : (G.induce (branch i)).Adj center y := show G.Adj center.val y.val from hh ▸ h
        exact ha'.reachable
    have : Nonempty ↥(branch i) := ⟨center⟩
    exact ⟨⟨r.val, hr⟩, ⟨fun x y => (reach x).symm.trans (reach y)⟩⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hij
    exact e.symm.injective (Subtype.ext (hx.symm.trans hy))
  · intro x
    change p x.val = (e.symm (f x.val)).val
    simp [f]
  · intro x y hxy hf
    have h : p x.val = p y.val := congrArg Subtype.val (e.injective hf)
    have ae (z : ↥(Set.range d)ᶜ) : p z.val = a ↔ z.val ∈ A := by
      refine ⟨fun hz => ?_, pA z.val⟩
      by_contra hn
      by_cases hm : z.val ∈ B
      · exact hab.ne (hz.symm.trans (pB z.val hm))
      · exact (outside z).1 ((pOther z.val hn hm).symm.trans hz)
    have be (z : ↥(Set.range d)ᶜ) : p z.val = b ↔ z.val ∈ B := by
      refine ⟨fun hz => ?_, pB z.val⟩
      by_contra hn
      by_cases hm : z.val ∈ A
      · exact hab.ne ((pA z.val hm).symm.trans hz)
      · exact (outside z).2 ((pOther z.val hm hn).symm.trans hz)
    by_cases hx : x.val ∈ A
    · exact hsA _ hx _ ((ae y).1 (h.symm.trans (pA _ hx))) hxy
    by_cases hy : x.val ∈ B
    · exact hsB _ hy _ ((be y).1 (h.symm.trans (pB _ hy))) hxy
    have hyA : y.val ∉ A := fun hn => hx ((ae x).1 (h.trans (pA _ hn)))
    have hyB : y.val ∉ B := fun hn => hy ((be x).1 (h.trans (pB _ hn)))
    exact hxy.ne ((pOther _ hx hy).symm.trans (h.trans (pOther _ hyA hyB)))
  · intro i
    fin_cases i
    · let R := G.neighborSet b \ insert a B
      have hs : {w | ∃ x : ↥(Set.range d)ᶜ, G.Adj b x.val ∧ f x.val = w} ⊆
          insert (f b) (f '' R) := by
        rintro w ⟨x, hadj, rfl⟩
        by_cases hx : x.val ∈ B
        · exact Set.mem_insert_iff.mpr (Or.inl (feq _ _ ((pB _ hx).trans pb.symm)))
        · exact Set.mem_insert_iff.mpr (Or.inr ⟨x.val,
            ⟨hadj, fun h => (Set.mem_insert_iff.mp h).elim (outside x).1 hx⟩, rfl⟩)
      have h1 := Set.ncard_image_le (f := f) (s := R)
      have h2 := Set.ncard_insert_le (f b) (f '' R)
      have h3 := Set.ncard_le_ncard hs
      change ({w | ∃ x : ↥(Set.range d)ᶜ, G.Adj b x.val ∧ f x.val = w} : Set (Fin m)).ncard ≤ 4
      change R.ncard ≤ 3 at hb
      omega
    · let R := G.neighborSet a \ insert b (A ∪ B)
      have hs : {w | ∃ x : ↥(Set.range d)ᶜ, G.Adj a x.val ∧ f x.val = w} ⊆
          insert (f a) (insert (f b) (f '' R)) := by
        rintro w ⟨x, hadj, rfl⟩
        by_cases hx : x.val ∈ A
        · exact Set.mem_insert_iff.mpr (Or.inl (feq _ _ ((pA _ hx).trans pa.symm)))
        by_cases hy : x.val ∈ B
        · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr
            (Or.inl (feq _ _ ((pB _ hy).trans pb.symm)))))
        exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr ⟨x.val,
          ⟨hadj, fun h => (Set.mem_insert_iff.mp h).elim (outside x).2
            (fun hu => hu.elim hx hy)⟩, rfl⟩)))
      have h1 := Set.ncard_image_le (f := f) (s := R)
      have h2 := Set.ncard_insert_le (f b) (f '' R)
      have h3 := Set.ncard_insert_le (f a) (insert (f b) (f '' R))
      have h4 := Set.ncard_le_ncard hs
      change ({w | ∃ x : ↥(Set.range d)ᶜ, G.Adj a x.val ∧ f x.val = w} : Set (Fin m)).ncard ≤ 3
      change R.ncard ≤ 1 at ha
      omega

private theorem prepareEdge {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b) (hcommon : (CommonNeighbors G a b).ncard = 3)
    (hdegree : G.degree a = 7) (hnoclique : ¬ InFourClique G a)
    (B : Finset V) (hB : ∀ x ∈ B, G.Adj b x ∧ x ≠ a)
    (hBc : ∀ x ∈ CommonNeighbors G a b, x ∈ B)
    (hBs : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hbudget : G.degree b ≤ B.card + 4) :
    Contraction G (⊤ : SimpleGraph (Fin 2)) ![4, 3] := by
  classical
  let C := G.neighborFinset a ∩ G.neighborFinset b
  have memC (x) : x ∈ C ↔ G.Adj a x ∧ G.Adj b x := by simp [C]
  have setC : (C : Set V) = CommonNeighbors G a b := Set.ext memC
  have hCcard : C.card = 3 := by
    rw [← Set.ncard_coe_finset, setC, hcommon]
  have hbC : b ∉ C := fun h => (memC b).1 h |>.2.ne rfl
  have hCsub : insert b C ⊆ G.neighborFinset a := by
    intro x hx
    rw [mem_neighborFinset]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hab
    · exact ((memC x).1 hx).1
  let R := G.neighborFinset a \ insert b C
  have hR (x) (hx : x ∈ R) : G.Adj a x ∧ x ≠ b ∧ ¬ G.Adj b x := by
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    have hh := (G.mem_neighborFinset a x).mp hx1
    exact ⟨hh, fun h => hx2 (Finset.mem_insert.mpr (Or.inl h)),
      fun h => hx2 (Finset.mem_insert_of_mem ((memC x).2 ⟨hh, h⟩))⟩
  have hRcard : R.card = 3 := by
    change (G.neighborFinset a \ insert b C).card = 3
    rw [Finset.card_sdiff_of_subset hCsub, Finset.card_insert_of_notMem hbC, hCcard,
      card_neighborFinset_eq_degree, hdegree]
  have haR : a ∉ R := fun hx => (hR a hx).1.ne rfl
  have hnot : ¬ G.IsClique (R : Set V) := by
    intro hclique
    apply hnoclique
    refine ⟨insert a R, by rw [Finset.card_insert_of_notMem haR, hRcard],
      Finset.mem_insert_self _ _, ?_⟩
    rw [Finset.coe_insert]
    exact hclique.insert (fun x hx _ => (hR x hx).1)
  obtain ⟨x, hx, y, hy, hxy, hbadxy⟩ :
      ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! hn
    apply hnot
    intro x hx y hy hxy
    exact hn x hx y hy hxy
  let A : Set V := {x, y}
  have hA (z : V) (hz : z ∈ A) : z ∈ R := by
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hx
    · simpa using (Set.mem_singleton_iff.mp hz) ▸ hy
  have hsA (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ A) : ¬ G.Adj u v := by
    have hu' : u = x ∨ u = y := by simpa [A] using hu
    have hv' : v = x ∨ v = y := by simpa [A] using hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact G.irrefl
    · exact hbadxy
    · exact fun h => hbadxy h.symm
    · exact G.irrefl
  refine pairContraction hab A (B : Set V) (fun z hz => hR z (hA z hz)) hB
    hsA hBs ⟨x, by simp [A]⟩ ?_ ?_
  · have hsub : ({x, y} : Finset V) ⊆ R := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have hs : G.neighborSet a \ insert b (A ∪ (B : Set V)) ⊆
        (↑(R \ ({x, y} : Finset V)) : Set V) := by
      rintro z ⟨hz, hn⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a z).mpr hz, ?_⟩, ?_⟩
      · intro hc
        apply hn
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Or.inr (hBc _ ((memC z).1 hc)))
      · intro hx
        exact hn (Set.mem_insert_of_mem _ (Or.inl (by simpa [A] using hx)))
    refine (Set.ncard_le_ncard hs).trans ?_
    rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset hsub, hRcard,
      Finset.card_insert_of_notMem (by simpa using hxy), Finset.card_singleton]
  · have hBsub : insert a B ⊆ G.neighborFinset b := by
      intro z hz
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hab.symm
      · exact (hB _ hz).1
    have haB : a ∉ B := fun haB => (hB a haB).2 rfl
    rw [← coe_neighborFinset, ← Finset.coe_insert, ← Finset.coe_sdiff, Set.ncard_coe_finset,
      Finset.card_sdiff_of_subset hBsub, Finset.card_insert_of_notMem haB, card_neighborFinset_eq_degree]
    omega

private theorem commonStable {V : Type} {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (hnoclique : ¬ InFourClique G a) :
    ∀ x ∈ CommonNeighbors G a b, ∀ y ∈ CommonNeighbors G a b, ¬ G.Adj x y := by
  classical
  rintro x ⟨hax, hbx⟩ y ⟨hay, hby⟩ hxy
  apply hnoclique
  refine ⟨{a, b, x, y}, ?_, by simp, ?_⟩
  · have ha : a ∉ ({b, x, y} : Finset V) := by
      simp [hab.ne, hax.ne, hay.ne]
    have hb : b ∉ ({x, y} : Finset V) := by simp [hbx.ne, hby.ne]
    have hx : x ∉ ({y} : Finset V) := by simpa using hxy.ne
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hx, Finset.card_singleton]
  · simp only [Finset.coe_insert, Finset.coe_singleton]
    apply IsClique.insert
    · apply IsClique.insert
      · apply IsClique.insert
        · exact isClique_singleton _
        · intro v hv _
          obtain rfl := Set.mem_singleton_iff.mp hv
          exact hxy
      · intro v hv _
        rcases Set.mem_insert_iff.mp hv with rfl | hv
        · exact hbx
        · obtain rfl := Set.mem_singleton_iff.mp hv
          exact hby
    · intro v hv _
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact hab
      · rcases Set.mem_insert_iff.mp hv with rfl | hv
        · exact hax
        · obtain rfl := Set.mem_singleton_iff.mp hv
          exact hay

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro configurations prepareSquare color spareLeaf V _ G _ hfree hbad hsmall _ _ _ _
  classical
  by_contra hn
  apply hbad
  rcases configurations V G hfree hbad hsmall hn with
    ⟨a, b, hab, hcommon, hda, hdb, hca, hcb⟩ | ⟨a, b, hab, hcommon, hda, hdb, hca⟩ | hs
  · obtain ⟨z, hza, hbz, hnaz, havoid⟩ :=
      spareLeaf V G hfree hbad hsmall hn a b hab hcommon hda hdb hca hcb
    let C := (CommonNeighbors G a b).toFinite.toFinset
    have hmem (x) : x ∈ C ↔ x ∈ CommonNeighbors G a b := Set.Finite.mem_toFinset _
    have hc : C.card = 3 := by rwa [← Set.ncard_eq_toFinset_card]
    have hzC : z ∉ C := fun h => hnaz ((hmem z).1 h).1
    have hB (x) (hx : x ∈ insert z C) : G.Adj b x ∧ x ≠ a := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hbz, hza⟩
      · exact ⟨((hmem x).1 hx).2, ((hmem x).1 hx).1.ne.symm⟩
    have hBs (x) (hx : x ∈ insert z C) (y) (hy : y ∈ insert z C) : ¬ G.Adj x y := by
      rcases Finset.mem_insert.mp hx with hxe | hxC
      · subst x
        rcases Finset.mem_insert.mp hy with hye | hyC
        · subst y
          exact G.irrefl
        · exact havoid _ ((hmem _).1 hyC)
      · rcases Finset.mem_insert.mp hy with hye | hyC
        · subst y
          exact fun h => havoid _ ((hmem _).1 hxC) h.symm
        · exact commonStable hab hca _ ((hmem _).1 hxC) _ ((hmem _).1 hyC)
    refine extend hsmall (prepareEdge hab hcommon hda hca (insert z C) hB
      (fun x hx => Finset.mem_insert_of_mem ((hmem x).2 hx)) hBs ?_) (edgeLists color)
    rw [Finset.card_insert_of_notMem hzC, hc, hdb]
  · let C := (CommonNeighbors G a b).toFinite.toFinset
    have hmem (x) : x ∈ C ↔ x ∈ CommonNeighbors G a b := Set.Finite.mem_toFinset _
    have hc : C.card = 3 := by rwa [← Set.ncard_eq_toFinset_card]
    have hB (x) (hx : x ∈ C) : G.Adj b x ∧ x ≠ a :=
      ⟨((hmem x).1 hx).2, ((hmem x).1 hx).1.ne.symm⟩
    refine extend hsmall (prepareEdge hab hcommon hda hca C hB (fun x => (hmem x).2)
      (fun x hx y hy => commonStable hab hca x ((hmem x).1 hx) y ((hmem y).1 hy)) ?_)
      (edgeLists color)
    rw [hc, hdb]
  · exact extend hsmall (prepareSquare V G hfree hbad hsmall hn hs) (squareLists color)

end OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H1_R1
