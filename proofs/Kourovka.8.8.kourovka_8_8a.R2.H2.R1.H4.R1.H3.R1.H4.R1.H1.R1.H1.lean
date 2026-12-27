import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

open private SignedWord word area Letters W₃ tripleLetter baseLetter presentation from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open private eval_comp triple_word_surjective from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private evalGLetter evalG relDist Geod walkVerts Chain1 edge walkChain Cell bdryEdge bdry Thin LinearCycleFilling from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1

noncomputable section

open Classical OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

private def invWord {α : Type*} (l : List (α × Bool)) : List (α × Bool) :=
  (l.map fun p => (p.1, !p.2)).reverse

private lemma evalG_cons {G : Type} [Group G] {A : Type} (X : A → G)
    (a : (A) × Bool) (rest : List ((A) × Bool)) :
    evalG X (a :: rest) = evalGLetter X a * evalG X rest := by
  simp [evalG]

private lemma evalG_append {G : Type} [Group G] {A : Type} (X : A → G)
    (l₁ l₂ : List ((A) × Bool)) :
    evalG X (l₁ ++ l₂) = evalG X l₁ * evalG X l₂ := by
  simp [evalG, List.prod_append]

private lemma invWord_length {α : Type*} (l : List (α × Bool)) :
    (invWord l).length = l.length := by
  simp [invWord]

private lemma evalGLetter_not {G : Type} [Group G] {A : Type} (X : A → G)
    (a : (A) × Bool) : evalGLetter X (a.1, !a.2) = (evalGLetter X a)⁻¹ := by
  rcases a with ⟨s, b⟩
  cases b <;> simp [evalGLetter]

private lemma evalG_invWord {G : Type} [Group G] {A : Type} (X : A → G) :
    ∀ l : List ((A) × Bool), evalG X (invWord l) = (evalG X l)⁻¹
  | [] => by simp [invWord, evalG]
  | a :: rest => by
    have ih := evalG_invWord X rest
    have hinv : invWord (a :: rest) = invWord rest ++ [(a.1, !a.2)] := by
      simp [invWord]
    rw [hinv, evalG_append, ih]
    conv_rhs => rw [evalG_cons, mul_inv_rev]
    simp [evalG, evalGLetter_not]

private lemma relDist_le_length {G : Type} [Group G] {A : Type} (X : A → G)
    {x y : G} {l : List ((A) × Bool)} (hl : x * evalG X l = y) :
    relDist X x y ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl⟩

private lemma relDist_symm {G : Type} [Group G] {A : Type} (X : A → G) (x y : G) :
    relDist X x y = relDist X y x := by
  dsimp only [relDist]
  congr 1
  ext k
  constructor
  · rintro ⟨l, rfl, hl⟩
    exact ⟨invWord l, invWord_length l, by rw [evalG_invWord, ← hl, mul_inv_cancel_right]⟩
  · rintro ⟨l, rfl, hl⟩
    exact ⟨invWord l, invWord_length l, by rw [evalG_invWord, ← hl, mul_inv_cancel_right]⟩

private lemma head_mem_walkVerts {G : Type} [Group G] {A : Type} (X : A → G)
    (g : G) (l : List ((A) × Bool)) : g ∈ walkVerts X g l := by
  cases l <;> simp [walkVerts]

private lemma walkVerts_append_subset {G : Type} [Group G] {A : Type} (X : A → G)
    (g : G) (l₁ l₂ : List ((A) × Bool)) (v : G) :
    v ∈ walkVerts X g (l₁ ++ l₂) ↔
      v ∈ walkVerts X g l₁ ∨ v ∈ walkVerts X (g * evalG X l₁) l₂ := by
  induction l₁ generalizing g with
  | nil =>
    simp only [List.nil_append, walkVerts, evalG, List.map_nil, List.prod_nil, mul_one,
      List.mem_singleton]
    constructor
    · intro hv; exact Or.inr hv
    · rintro (rfl | hv)
      · exact head_mem_walkVerts X _ l₂
      · exact hv
  | cons a rest ih =>
    simp only [List.cons_append, walkVerts, List.mem_cons, evalG_cons, ← mul_assoc]
    rw [ih (g * evalGLetter X a)]
    tauto

private lemma walkVerts_invWord {G : Type} [Group G] {A : Type} (X : A → G)
    (g : G) (l : List ((A) × Bool)) (z : G) :
    z ∈ walkVerts X (g * evalG X l) (invWord l) → z ∈ walkVerts X g l := by
  induction l generalizing g with
  | nil => intro hz; simpa [invWord, walkVerts, evalG] using hz
  | cons s rest ih =>
    intro hz
    have hinv : invWord (s :: rest) = invWord rest ++ [(s.1, !s.2)] := by simp [invWord]
    rw [hinv, evalG_cons, ← mul_assoc, walkVerts_append_subset] at hz
    rcases hz with hrest | hlast
    · exact List.mem_cons_of_mem _ (ih (g * evalGLetter X s) hrest)
    · have heval : (g * evalGLetter X s * evalG X rest) * evalG X (invWord rest) =
          g * evalGLetter X s := by
        rw [evalG_invWord, mul_inv_cancel_right]
      rw [heval] at hlast
      simp only [walkVerts, List.mem_cons, List.not_mem_nil, or_false, evalGLetter_not,
        mul_inv_cancel_right] at hlast
      rcases hlast with rfl | rfl
      · exact List.mem_cons_of_mem _ (head_mem_walkVerts X _ _)
      · exact List.mem_cons_self

private lemma mem_walkVerts_iff_take {G : Type} [Group G] {A : Type} (X : A → G)
    (g : G) (l : List ((A) × Bool)) (z : G) :
    z ∈ walkVerts X g l ↔ ∃ k ≤ l.length, z = g * evalG X (l.take k) := by
  induction l generalizing g with
  | nil =>
    simp only [walkVerts, List.mem_singleton, List.length_nil]
    constructor
    · rintro rfl; exact ⟨0, le_refl _, by simp [evalG]⟩
    · rintro ⟨k, hk, rfl⟩; simp [evalG]
  | cons a rest ih =>
    simp only [walkVerts, List.mem_cons, List.length_cons]
    rw [ih (g * evalGLetter X a)]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, Nat.zero_le _, by simp [evalG]⟩
      · exact ⟨k + 1, by omega, by rw [List.take_succ_cons, evalG_cons, mul_assoc]⟩
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl (by simp [evalG])
      | succ j =>
        right
        exact ⟨j, by omega, by rw [List.take_succ_cons, evalG_cons, mul_assoc]⟩

private lemma walkVerts_dist_le_len {G : Type} [Group G] {A : Type} (X : A → G)
    (g : G) (l : List ((A) × Bool)) :
    ∀ u ∈ walkVerts X g l, ∀ v ∈ walkVerts X g l, relDist X u v ≤ l.length := by
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := (mem_walkVerts_iff_take X g l u).mp hu
  obtain ⟨j, hj, rfl⟩ := (mem_walkVerts_iff_take X g l v).mp hv
  have haux : ∀ a b, a ≤ b → b ≤ l.length →
      relDist X (g * evalG X (l.take a)) (g * evalG X (l.take b)) ≤ l.length := by
    intro a b hab hb
    have hsplit : l.take b = l.take a ++ (l.drop a).take (b - a) := by
      have h1 := List.take_append_drop a (l.take b)
      rw [List.take_take, Nat.min_eq_left hab, List.drop_take] at h1
      exact h1.symm
    have hmul : (g * evalG X (l.take a)) * evalG X ((l.drop a).take (b - a)) =
        g * evalG X (l.take b) := by
      rw [mul_assoc, ← evalG_append, ← hsplit]
    calc relDist X (g * evalG X (l.take a)) (g * evalG X (l.take b))
        ≤ ((l.drop a).take (b - a)).length := relDist_le_length X hmul
      _ ≤ b - a := List.length_take_le _ _
      _ ≤ l.length := by omega
  rcases le_total i j with hij | hji
  · exact haux i j hij hj
  · rw [relDist_symm]
    exact haux j i hji hi

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma chain1_add_self {G : Type} (c : G →₀ ZMod 2) : c + c = 0 := by
  ext e
  simp [zmod2_add_self]

private lemma chain1_add_cancel_right {G : Type} (a b : Chain1 G) : a + b + b = a := by
  rw [add_assoc, chain1_add_self, add_zero]

private lemma edge_symm {G : Type} (u v : G) : edge u v = edge v u := by
  by_cases h : u = v
  · subst h; rfl
  · have h' : v ≠ u := Ne.symm h
    simp [edge, h, h', Sym2.eq_swap]

private lemma bdry_zero {G : Type} : bdry (0 : Chain1 G) = 0 := by
  simp [bdry]

private lemma bdry_add {G : Type} (c₁ c₂ : Chain1 G) : bdry (c₁ + c₂) = bdry c₁ + bdry c₂ := by
  dsimp only [bdry]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private lemma bdry_edge {G : Type} (u v : G) :
    bdry (edge u v) = Finsupp.single u (1 : ZMod 2) + Finsupp.single v 1 := by
  by_cases h : u = v
  · subst h
    simp only [edge, ↓reduceIte, bdry_zero]
    ext x
    simp [zmod2_add_self]
  · simp [edge, h, bdry, bdryEdge, Finsupp.sum_single_index]

private lemma bdry_list_sum {G : Type} (L : List (Chain1 G)) :
    bdry L.sum = (L.map bdry).sum := by
  induction L with
  | nil => simp [bdry_zero]
  | cons c rest ih => simp [bdry_add, ih]

private lemma walkChain_append {G : Type} [Group G] {A : Type}
    (X : A → G) (g : G) (l₁ l₂ : List ((A) × Bool)) :
    walkChain X g (l₁ ++ l₂) = walkChain X g l₁ + walkChain X (g * evalG X l₁) l₂ := by
  induction l₁ generalizing g with
  | nil => simp [walkChain, evalG]
  | cons a rest ih =>
    simp only [List.cons_append, walkChain, evalG_cons, ← mul_assoc]
    rw [ih (g * evalGLetter X a), add_assoc]

private lemma bdry_walkChain {G : Type} [Group G] {A : Type}
    (X : A → G) (g : G) (l : List ((A) × Bool)) :
    bdry (walkChain X g l) = Finsupp.single g (1 : ZMod 2) + Finsupp.single (g * evalG X l) 1 := by
  induction l generalizing g with
  | nil =>
    simp only [walkChain, bdry_zero, evalG, List.map_nil, List.prod_nil, mul_one]
    ext x
    simp [zmod2_add_self]
  | cons a rest ih =>
    simp only [walkChain, bdry_add, bdry_edge, evalG_cons, ← mul_assoc]
    rw [ih (g * evalGLetter X a)]
    ext x
    simp only [Finsupp.coe_add, Pi.add_apply]
    have hcancel : ∀ u v w : ZMod 2, (u + v) + (v + w) = u + w := by
      intro u v w
      rw [add_assoc, ← add_assoc v v w, zmod2_add_self, zero_add]
    exact hcancel _ _ _

private lemma walkChain_support_card_le {G : Type} [Group G]
    {A : Type} (X : A → G) (g : G) (l : List ((A) × Bool)) :
    (walkChain X g l).support.card ≤ l.length := by
  induction l generalizing g with
  | nil => simp [walkChain]
  | cons a rest ih =>
    simp only [walkChain, List.length_cons]
    have h1 : (edge g (g * evalGLetter X a) + walkChain X (g * evalGLetter X a) rest).support ⊆
        (edge g (g * evalGLetter X a)).support ∪ (walkChain X (g * evalGLetter X a) rest).support :=
      Finsupp.support_add
    have h2 : (edge g (g * evalGLetter X a)).support.card ≤ 1 := by
      dsimp only [edge]
      split_ifs
      · simp
      · exact le_trans (Finset.card_le_card Finsupp.support_single_subset) (by simp)
    calc (edge g (g * evalGLetter X a) + walkChain X (g * evalGLetter X a) rest).support.card
        ≤ ((edge g (g * evalGLetter X a)).support ∪
            (walkChain X (g * evalGLetter X a) rest).support).card := Finset.card_le_card h1
      _ ≤ (edge g (g * evalGLetter X a)).support.card +
            (walkChain X (g * evalGLetter X a) rest).support.card := Finset.card_union_le _ _
      _ ≤ 1 + rest.length := Nat.add_le_add h2 (ih _)
      _ = rest.length + 1 := Nat.add_comm _ _

private lemma walkChain_support_verts {G : Type} [Group G]
    {A : Type} (X : A → G) (g : G) (l : List ((A) × Bool)) :
    ∀ e ∈ (walkChain X g l).support,
      (∀ u ∈ e, u ∈ walkVerts X g l) ∧
      ∃ u v, e = s(u, v) ∧ relDist X u v ≤ 1 := by
  induction l generalizing g with
  | nil => simp [walkChain]
  | cons a rest ih =>
    intro e he
    have hmem := Finsupp.support_add he
    rcases Finset.mem_union.mp hmem with h1 | h2
    · dsimp only [edge] at h1
      split_ifs at h1 with hEq
      · simp at h1
      · have heq : e = s(g, g * evalGLetter X a) := by
          simpa using Finsupp.support_single_subset h1
        subst heq
        refine ⟨?_, g, g * evalGLetter X a, rfl, ?_⟩
        · intro u hu
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (head_mem_walkVerts X _ _)
        · exact relDist_le_length X (l := [a]) (by simp [evalG])
    · obtain ⟨hv, u, v, rfl, hd⟩ := ih (g * evalGLetter X a) e h2
      exact ⟨fun w hw => List.mem_cons_of_mem _ (hv w hw), u, v, rfl, hd⟩

/- Left action on 1-chains and semidirect product -/

/-!
Lift each peripheral edge through a vertex for its left coset.
The two edges through this vertex cancel across a product in the same peripheral subgroup.
Project that vertex to a coset representative to recover bounded cycles in the relative graph.
-/

private abbrev Vertex {G : Type} [Group G] (P : Fin 3 → Subgroup G) :=
  G ⊕ (Σ i, G ⧸ P i)

private def translate {G : Type} [Group G] {P : Fin 3 → Subgroup G}
    (g : G) : Vertex P → Vertex P
  | Sum.inl v => Sum.inl (g * v)
  | Sum.inr ⟨i, q⟩ => Sum.inr ⟨i, Quotient.map' (g * ·) (by
      intro a b h
      rw [QuotientGroup.leftRel_apply] at h ⊢
      convert h using 1
      group) q⟩

private def apex {G : Type} [Group G] (P : Fin 3 → Subgroup G) (i : Fin 3) (g : G) :
    Vertex P := Sum.inr ⟨i, QuotientGroup.mk g⟩

private lemma translate_inl {G : Type} [Group G] {P : Fin 3 → Subgroup G}
    (g u : G) : translate (P := P) g (Sum.inl u) = Sum.inl (g * u) := rfl

private lemma translate_apex {G : Type} [Group G] (P : Fin 3 → Subgroup G)
    (g v : G) (i : Fin 3) : translate g (apex P i v) = apex P i (g * v) := rfl

private lemma translate_one {G : Type} [Group G] {P : Fin 3 → Subgroup G} (v : Vertex P) :
    translate (1 : G) v = v := by
  rcases v with g | ⟨i, q⟩
  · simp [translate]
  · induction q using Quotient.inductionOn'
    simp [apex, translate, one_mul]

private lemma translate_mul {G : Type} [Group G] {P : Fin 3 → Subgroup G}
    (g h : G) (v : Vertex P) : translate (g * h) v = translate g (translate h v) := by
  rcases v with u | ⟨i, q⟩
  · simp [translate, mul_assoc]
  · induction q using Quotient.inductionOn'
    simp [translate, mul_assoc]

private def leftEdges {G : Type} [Group G] (P : Fin 3 → Subgroup G) (g : G) :
    Sym2 (Vertex P) ≃ Sym2 (Vertex P) where
  toFun := Sym2.map (translate g)
  invFun := Sym2.map (translate g⁻¹)
  left_inv := Sym2.ind fun u v => by
    simp only [Sym2.map_mk, ← translate_mul, inv_mul_cancel, translate_one]
  right_inv := Sym2.ind fun u v => by
    simp only [Sym2.map_mk, ← translate_mul, mul_inv_cancel, translate_one]

private def actChain {G : Type} [Group G] {P : Fin 3 → Subgroup G} (g : G)
    (c : Chain1 (Vertex P)) : Chain1 (Vertex P) :=
  Finsupp.equivMapDomain (leftEdges P g) c

private lemma actChain_apply {G : Type} [Group G] {P : Fin 3 → Subgroup G} (g : G)
    (c : Chain1 (Vertex P)) (e : Sym2 (Vertex P)) :
    actChain g c e = c (leftEdges P g⁻¹ e) := by
  rw [actChain, Finsupp.equivMapDomain_apply]
  rfl

private lemma actChain_zero {G : Type} [Group G] {P : Fin 3 → Subgroup G} (g : G) :
    actChain (P := P) g 0 = 0 := by
  ext e
  simp [actChain_apply]

private lemma actChain_add {G : Type} [Group G] {P : Fin 3 → Subgroup G}
    (g : G) (a b : Chain1 (Vertex P)) : actChain g (a + b) = actChain g a + actChain g b := by
  ext e
  simp [actChain_apply]

private lemma actChain_one {G : Type} [Group G] {P : Fin 3 → Subgroup G}
    (a : Chain1 (Vertex P)) : actChain 1 a = a := by
  ext e
  rw [actChain_apply]
  congr 1
  induction e using Sym2.ind with
  | _ u v => simp [leftEdges, Sym2.map_mk, translate_one]

private lemma actChain_mul {G : Type} [Group G] {P : Fin 3 → Subgroup G}
    (g h : G) (a : Chain1 (Vertex P)) : actChain (g * h) a = actChain g (actChain h a) := by
  ext e
  rw [actChain_apply, actChain_apply, actChain_apply]
  congr 1
  induction e using Sym2.ind with
  | _ u v => simp [leftEdges, Sym2.map_mk, mul_inv_rev, translate_mul]

private lemma actChain_edge {G : Type} [Group G] {P : Fin 3 → Subgroup G} (g : G)
    (u v : Vertex P) : actChain g (edge u v) = edge (translate g u) (translate g v) := by
  have hinj : Function.Injective (translate (P := P) g) := by
    intro a b hab
    have h := congrArg (translate g⁻¹) hab
    simpa only [← translate_mul, inv_mul_cancel, translate_one] using h
  by_cases h : u = v
  · subst v
    simp [edge, actChain_zero]
  · simp only [edge, h, hinj.ne h, ↓reduceIte, actChain]
    rw [Finsupp.equivMapDomain_single]
    rfl

private structure Semi {G : Type} [Group G] (P : Fin 3 → Subgroup G) where
  fst : G
  snd : Chain1 (Vertex P)

private lemma Semi.ext {G : Type} [Group G] {P : Fin 3 → Subgroup G} {x y : Semi P}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x
  cases y
  congr

private instance instGroupSemi {G : Type} [Group G] {P : Fin 3 → Subgroup G} :
    Group (Semi P) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.fst * y.fst, x.snd + actChain x.fst y.snd⟩
  inv x := ⟨x.fst⁻¹, actChain x.fst⁻¹ x.snd⟩
  mul_assoc x y z := Semi.ext (mul_assoc _ _ _)
    (by change x.snd + actChain x.fst y.snd + actChain (x.fst * y.fst) z.snd =
          x.snd + actChain x.fst (y.snd + actChain y.fst z.snd)
        rw [actChain_mul, actChain_add, add_assoc])
  one_mul x := Semi.ext (one_mul _)
    (by change 0 + actChain 1 x.snd = x.snd; rw [zero_add, actChain_one])
  mul_one x := Semi.ext (mul_one _)
    (by change x.snd + actChain x.fst 0 = x.snd; rw [actChain_zero, add_zero])
  inv_mul_cancel x := Semi.ext (inv_mul_cancel _)
    (by change actChain x.fst⁻¹ x.snd + actChain x.fst⁻¹ x.snd = 0
        exact chain1_add_self _)

private def Semi.forget {G : Type} [Group G] {P : Fin 3 → Subgroup G} : Semi P →* G :=
  { toFun := Semi.fst
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

set_option maxHeartbeats 1200000 in
private def peripheralLift {G : Type} [Group G] (P : Fin 3 → Subgroup G) (i : Fin 3) :
    P i →* Semi P where
  toFun u := ⟨u, edge (Sum.inl 1) (apex P i 1) + edge (apex P i 1) (Sum.inl u)⟩
  map_one' := Semi.ext rfl (by rw [edge_symm]; exact chain1_add_self _)
  map_mul' u v := by
    have ha : apex P i (u : G) = apex P i 1 := by
      have h : (QuotientGroup.mk (u : G) : G ⧸ P i) = QuotientGroup.mk 1 :=
        (QuotientGroup.eq.mpr (by simpa using (P i).inv_mem u.property))
      simp [apex, h]
    refine Semi.ext (by rfl) ?_
    change edge (Sum.inl 1) (apex P i 1) + edge (apex P i 1) (Sum.inl (↑u * ↑v)) =
      (edge (Sum.inl 1) (apex P i 1) + edge (apex P i 1) (Sum.inl (u : G))) +
        actChain (u : G) (edge (Sum.inl 1) (apex P i 1) + edge (apex P i 1) (Sum.inl (v : G)))
    rw [actChain_add, actChain_edge, actChain_edge]
    rw [translate_inl, translate_inl, translate_apex, mul_one, ha,
      edge_symm (Sum.inl (u : G)) (apex P i 1)]
    symm
    calc
      _ = (edge (apex P i 1) (Sum.inl (u : G)) +
           edge (apex P i 1) (Sum.inl (u : G))) +
          (edge (Sum.inl 1) (apex P i 1) + edge (apex P i 1) (Sum.inl (↑u * ↑v))) := by ac_rfl
      _ = _ := by rw [chain1_add_self, zero_add]

private def projectVertex {G : Type} [Group G] {P : Fin 3 → Subgroup G} : Vertex P → G
  | Sum.inl g => g
  | Sum.inr ⟨_, q⟩ => q.out

private def projectEdge {G : Type} [Group G] {P : Fin 3 → Subgroup G} :
    Sym2 (Vertex P) → Chain1 G :=
  Sym2.lift ⟨fun u v => edge (projectVertex u) (projectVertex v),
    fun _ _ => edge_symm _ _⟩

private def project {G : Type} [Group G] {P : Fin 3 → Subgroup G} :
    Chain1 (Vertex P) →+ Chain1 G where
  toFun c := c.sum fun e a => a • projectEdge e
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private lemma project_edge {G : Type} [Group G] {P : Fin 3 → Subgroup G} (u v : Vertex P) :
    project (edge u v) = edge (projectVertex u) (projectVertex v) := by
  by_cases h : u = v
  · subst v
    simp [edge]
  · change (Finsupp.sum (edge u v) (fun e a => a • projectEdge e)) = _
    rw [edge, if_neg h]
    have hs := Finsupp.sum_single_index
      (a := s(u, v)) (b := (1 : ZMod 2))
      (h := fun e a => a • (projectEdge e : Chain1 G)) (zero_smul _ _)
    rw [hs, one_smul]
    rfl

private lemma projected_apex {G : Type} [Group G] (P : Fin 3 → Subgroup G) (i : Fin 3)
    (g : G) : g⁻¹ * projectVertex (apex P i g) ∈ P i := by
  change g⁻¹ * (QuotientGroup.mk g : G ⧸ P i).out ∈ P i
  exact QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm

private lemma apex_mul_of_mem {G : Type} [Group G] (P : Fin 3 → Subgroup G) (i : Fin 3)
    (g : G) (u : P i) : apex P i (g * u) = apex P i g := by
  have h : (QuotientGroup.mk (g * u : G) : G ⧸ P i) = QuotientGroup.mk g :=
    QuotientGroup.eq.mpr (by simpa using (P i).inv_mem u.property)
  simp [apex, h]

private def peripherals {G : Type} [Group G] (H : Subgroup G) (x y : G) : Fin 3 → Subgroup G :=
  Fin.cases H (Fin.cases (Subgroup.zpowers x) (fun _ => Subgroup.zpowers y))

private def liftPresentation {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) : W₃ m H x y →* Semi (peripherals H x y) :=
  let P := peripherals H x y
  Monoid.Coprod.lift (Monoid.Coprod.lift (Monoid.Coprod.lift
    (FreeGroup.lift fun i => ⟨X i, edge (Sum.inl 1) (Sum.inl (X i))⟩)
    (peripheralLift P 0)) (peripheralLift P 1)) (peripheralLift P 2)

private theorem liftPresentation_fst {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) :
    Semi.forget.comp (liftPresentation H x y X) = presentation H x y X := by
  apply Monoid.Coprod.hom_ext
  · apply Monoid.Coprod.hom_ext
    · apply Monoid.Coprod.hom_ext
      · apply FreeGroup.ext_hom
        intro i
        let g : Fin m → Semi (peripherals H x y) :=
          fun j => ⟨X j, edge (Sum.inl 1) (Sum.inl (X j))⟩
        change ((FreeGroup.lift g) (FreeGroup.of i)).fst =
          (FreeGroup.lift X) (FreeGroup.of i)
        rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      · ext i
        rfl
    · ext i
      rfl
  · ext i
    rfl

private abbrev liftStep {G W A : Type} [Group G] [Group W] {P : Fin 3 → Subgroup G}
    (f : W →* Semi P) (a : A → W) (z : A × Bool) : Semi P :=
  f (cond z.2 (a z.1) (a z.1)⁻¹)

private lemma step_fst {G W A : Type} [Group G] [Group W] {P : Fin 3 → Subgroup G}
    (f : W →* Semi P) (a : A → W) (z : A × Bool) :
    (liftStep f a z).fst = evalGLetter (fun i => (f (a i)).fst) z := by
  obtain ⟨i, b⟩ := z
  cases b
  · change (f (a i)⁻¹).fst = (f (a i)).fst⁻¹
    rw [map_inv]
    rfl
  · rfl

private lemma evalG_lift {G W A : Type} [Group G] [Group W] {P : Fin 3 → Subgroup G}
    (f : W →* Semi P) (a : A → W) (l : SignedWord A) :
    (f (word a l)).fst = evalG (fun i => (f (a i)).fst) l := by
  exact (eval_comp (Semi.forget.comp f) a l).symm

private def loopCell {G A : Type} [Group G] (Y : A → G) (g : G) (l : SignedWord A) : Cell G :=
  ⟨walkChain Y g l, walkVerts Y g l⟩

private def GoodCell {G A : Type} [Group G] (Y : A → G) (M : ℕ) (c : Cell G) : Prop :=
  bdry c.1 = 0 ∧ c.1.support.card ≤ M ∧
    (∀ u ∈ c.2, ∀ v ∈ c.2, relDist Y u v ≤ M) ∧
    (∀ e ∈ c.1.support,
      (∀ v ∈ e, v ∈ c.2) ∧ ∃ u v, e = s(u, v) ∧ relDist Y u v ≤ 1)

private lemma loopCell_good {G A : Type} [Group G] (Y : A → G)
    (g : G) {l : SignedWord A} {M : ℕ} (hl : l.length ≤ M) (he : evalG Y l = 1) :
    GoodCell Y M (loopCell Y g l) := by
  refine ⟨?_, (walkChain_support_card_le Y g l).trans hl, ?_, walkChain_support_verts Y g l⟩
  · change bdry (walkChain Y g l) = 0
    rw [bdry_walkChain, he, mul_one]
    exact chain1_add_self _
  · intro u hu v hv
    exact (walkVerts_dist_le_len Y g l u hu v hv).trans hl

private lemma expansion_ordinary {G W A : Type} [Group G] [Group W] {P : Fin 3 → Subgroup G}
    (f : W →* Semi P) (a : A → W) (i : A) (b : Bool) (g : G) (v : G)
    (h : f (a i) = ⟨v, edge (Sum.inl 1) (Sum.inl v)⟩) :
    let Y := fun j => (f (a j)).fst
    ∃ l : SignedWord A, l.length ≤ 2 ∧
      evalG Y l = evalGLetter Y (i, b) ∧
      project (actChain g (liftStep f a (i, b)).snd) = walkChain Y g l := by
  dsimp only
  refine ⟨[(i, b)], by simp, by simp [evalG], ?_⟩
  have hi : (f (a i)).fst = v := congrArg Semi.fst h
  cases b
  · change project (actChain g (f (a i)⁻¹).snd) =
      edge g (g * (f (a i)).fst⁻¹) + 0
    rw [map_inv, h]
    change project (actChain g (actChain v⁻¹ (edge (Sum.inl 1) (Sum.inl v)))) =
      edge g (g * v⁻¹) + 0
    rw [← actChain_mul, actChain_edge, project_edge]
    simp [translate, projectVertex, mul_assoc, edge_symm (g * v⁻¹) g]
  · change project (actChain g (f (a i)).snd) = edge g (g * (f (a i)).fst) + 0
    rw [h]
    change project (actChain g (edge (Sum.inl 1) (Sum.inl v))) = edge g (g * v) + 0
    rw [actChain_edge, project_edge]
    simp [translate, projectVertex]

private lemma expansion_peripheral {G W A : Type} [Group G] [Group W]
    {P : Fin 3 → Subgroup G} (f : W →* Semi P) (a : A → W) (i : Fin 3)
    (inc : P i → A) (hinc : ∀ u, f (a (inc u)) = peripheralLift P i u)
    (u : P i) (b : Bool) (g : G) :
    let Y := fun j => (f (a j)).fst
    ∃ l : SignedWord A, l.length ≤ 2 ∧
      evalG Y l = evalGLetter Y (inc u, b) ∧
      project (actChain g (liftStep f a (inc u, b)).snd) = walkChain Y g l := by
  dsimp only
  let u' : P i := cond b u u⁻¹
  have hu' : liftStep f a (inc u, b) = peripheralLift P i u' := by
    cases b
    · change f ((a (inc u))⁻¹) = peripheralLift P i u⁻¹
      rw [map_inv, map_inv, hinc]
    · exact hinc u
  have hy : ∀ v : P i, (f (a (inc v))).fst = v := fun v => congrArg Semi.fst (hinc v)
  let v := projectVertex (apex P i g)
  let left : P i := ⟨g⁻¹ * v, projected_apex P i g⟩
  let right : P i := left⁻¹ * u'
  have hleft : g * (left : G) = v := by simp [left]
  have hprod : (left : G) * (right : G) = (u' : G) := by simp [right]
  have hright : v * (right : G) = g * (u' : G) := by rw [← hleft, mul_assoc, hprod]
  refine ⟨[(inc left, true), (inc right, true)], by simp, ?_, ?_⟩
  · rw [← step_fst f a (inc u, b), hu']
    change (f (a (inc left))).fst * ((f (a (inc right))).fst * 1) = (u' : G)
    rw [mul_one, hy, hy, hprod]
  · rw [hu']
    change project (actChain g
      (edge (Sum.inl 1) (apex P i 1) + edge (apex P i 1) (Sum.inl (u' : G)))) =
      edge g (g * (f (a (inc left))).fst) +
      (edge (g * (f (a (inc left))).fst) (g * (f (a (inc left))).fst * (f (a (inc right))).fst) + 0)
    rw [actChain_add, map_add, actChain_edge, actChain_edge, project_edge, project_edge]
    rw [translate_inl, translate_inl, translate_apex, mul_one, hy, hy, hleft, hright, add_zero]
    rfl

private lemma expansion_step {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (z : Letters m H x y × Bool) (g : G) :
    let f := liftPresentation H x y X
    let a := tripleLetter m H x y
    let Y := fun j => (f (a j)).fst
    ∃ l : SignedWord (Letters m H x y), l.length ≤ 2 ∧
      evalG Y l = evalGLetter Y z ∧
      project (actChain g (liftStep f a z).snd) = walkChain Y g l := by
  dsimp only
  rcases z with ⟨(((i | i) | i) | i), b⟩
  · apply expansion_ordinary (liftPresentation H x y X) (tripleLetter m H x y) _ _ _ (X i)
    let ordinary : Fin m → Semi (peripherals H x y) :=
      fun j => ⟨X j, edge (Sum.inl 1) (Sum.inl (X j))⟩
    change (FreeGroup.lift ordinary) (FreeGroup.of i) = ordinary i
    exact FreeGroup.lift_apply_of
  · apply expansion_peripheral (liftPresentation H x y X) (tripleLetter m H x y)
      0 (fun u => Sum.inl (Sum.inl (Sum.inr u))) ?_ i b g
    intro u
    rfl
  · apply expansion_peripheral (liftPresentation H x y X) (tripleLetter m H x y)
      1 (fun u => Sum.inl (Sum.inr u)) ?_ i b g
    intro u
    rfl
  · apply expansion_peripheral (liftPresentation H x y X) (tripleLetter m H x y)
      2 Sum.inr ?_ i b g
    intro u
    rfl

private lemma goodCell_mono {G A : Type} [Group G] {Y : A → G} {M N : ℕ}
    {c : Cell G} (h : GoodCell Y M c) (hle : M ≤ N) : GoodCell Y N c :=
  ⟨h.1, h.2.1.trans hle, fun u hu v hv => (h.2.2.1 u hu v hv).trans hle, h.2.2.2⟩

private lemma expansion_word {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (l : SignedWord (Letters m H x y)) (g : G) :
    let f := liftPresentation H x y X
    let a := tripleLetter m H x y
    let Y := fun j => (f (a j)).fst
    ∃ (l' : SignedWord (Letters m H x y)) (cells : List (Cell G)),
      l'.length ≤ 2 * l.length ∧ cells.length ≤ l.length ∧
      evalG Y l' = evalG Y l ∧
      project (actChain g (f (word a l)).snd) = walkChain Y g l' ∧
      walkChain Y g l = walkChain Y g l' + (cells.map Prod.fst).sum ∧
      ∀ c ∈ cells, GoodCell Y 3 c := by
  let f := liftPresentation H x y X
  let a := tripleLetter m H x y
  let Y := fun j => (f (a j)).fst
  change ∃ (l' : SignedWord (Letters m H x y)) (cells : List (Cell G)), l'.length ≤ 2 * l.length ∧ cells.length ≤ l.length ∧
    evalG Y l' = evalG Y l ∧
    project (actChain g (f (word a l)).snd) = walkChain Y g l' ∧
    walkChain Y g l = walkChain Y g l' + (cells.map Prod.fst).sum ∧
    ∀ c ∈ cells, GoodCell Y 3 c
  induction l generalizing g with
  | nil =>
    refine ⟨[], [], by simp, by simp, rfl, ?_, by simp [walkChain], by simp⟩
    change project (actChain g (f 1).snd) = 0
    rw [map_one]
    change project (actChain g 0) = 0
    rw [actChain_zero, map_zero]
  | cons z l ih =>
    let v := evalGLetter Y z
    obtain ⟨short, hshort, he, hg⟩ := expansion_step H x y X z g
    change evalG Y short = v at he
    change project (actChain g (liftStep f a z).snd) = walkChain Y g short at hg
    obtain ⟨l', cells, hlen, hc, he', hg', hcorr, hgood⟩ := ih (g * v)
    let flip := (z.1, !z.2)
    have hflip : evalGLetter Y flip = v⁻¹ := evalGLetter_not Y z
    let cell := loopCell Y g (short ++ [flip])
    have hcell : GoodCell Y 3 cell := by
      apply loopCell_good
      · simp only [List.length_append, List.length_singleton]
        omega
      · rw [evalG_append, he]
        simp [evalG, hflip]
    have hcval : cell.1 = walkChain Y g short + edge g (g * v) := by
      change walkChain Y g (short ++ [flip]) = _
      rw [walkChain_append, he]
      simp only [walkChain, add_zero, hflip, mul_inv_cancel_right]
      rw [edge_symm (g * v) g]
    refine ⟨short ++ l', cell :: cells, ?_, by simpa using Nat.succ_le_succ hc,
      ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · rw [evalG_append, evalG_cons, he, he']
    · have hw : word a (z :: l) = cond z.2 (a z.1) (a z.1)⁻¹ * word a l := by
        cases z
        rfl
      rw [hw, map_mul]
      change project (actChain g
        ((liftStep f a z).snd + actChain (liftStep f a z).fst (f (word a l)).snd)) = _
      rw [actChain_add, map_add, ← actChain_mul, step_fst, hg, hg', walkChain_append, he]
    · change edge g (g * v) + walkChain Y (g * v) l = _
      rw [hcorr, walkChain_append, he]
      simp only [List.map_cons, List.sum_cons, hcval]
      calc
        _ = (walkChain Y g short + walkChain Y g short) +
            (edge g (g * v) + (walkChain Y (g * v) l' + (cells.map Prod.fst).sum)) := by
              rw [chain1_add_self, zero_add]
        _ = _ := by ac_rfl
    · intro c hc'
      rcases List.mem_cons.mp hc' with rfl | hm
      · exact hcell
      · exact hgood c hm

private lemma lift_conjugate {G W : Type} [Group G] [Group W] {P : Fin 3 → Subgroup G}
    (f : W →* Semi P) (u r : W) (hr : (f r).fst = 1) :
    f (u * r * u⁻¹) = ⟨1, actChain (f u).fst (f r).snd⟩ := by
  rw [map_mul, map_mul, map_inv]
  apply Semi.ext
  · change (f u).fst * (f r).fst * (f u).fst⁻¹ = 1
    rw [hr, mul_one, mul_inv_cancel]
  · change ((f u).snd + actChain (f u).fst (f r).snd) +
      actChain ((f u).fst * (f r).fst) (actChain (f u).fst⁻¹ (f u).snd) = _
    rw [hr, mul_one, ← actChain_mul, mul_inv_cancel, actChain_one,
      add_comm (f u).snd, chain1_add_cancel_right]

private lemma lift_relators {G W : Type} [Group G] [Group W] {P : Fin 3 → Subgroup G}
    (f : W →* Semi P) (L : List (W × W)) (g : G) (hL : ∀ q ∈ L, (f q.2).fst = 1) :
    project (actChain g (f (L.map fun (u, r) => u * r * u⁻¹).prod).snd) =
      (L.map fun (u, r) => project (actChain (g * (f u).fst) (f r).snd)).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one]
    change project (actChain g 0) = 0
    rw [actChain_zero, map_zero]
  | cons q L ih =>
    have hq := hL q List.mem_cons_self
    have hL' := fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')
    simp only [List.map_cons, List.prod_cons, map_mul, lift_conjugate f q.1 q.2 hq, List.sum_cons]
    change project (actChain g (actChain (f q.1).fst (f q.2).snd +
      actChain 1 (f (L.map fun (u, r) => u * r * u⁻¹).prod).snd)) = _
    rw [actChain_one, actChain_add, map_add, ← actChain_mul, ih hL']

set_option maxHeartbeats 1800000 in
theorem filling_of_area : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro G inst H x y m X
  dsimp only
  intro ha
  let p := presentation H x y X
  let a := tripleLetter m H x y
  let f := liftPresentation H x y X
  have hp (u : W₃ m H x y) : (f u).fst = p u :=
    DFunLike.congr_fun (liftPresentation_fst H x y X) u
  let Y := fun i => (f (a i)).fst
  have hY : Y = p ∘ a := funext (fun i => hp (a i))
  change LinearCycleFilling (p ∘ a)
  rw [← hY]
  change area p a at ha
  obtain ⟨R, C, _, hfin, hrel, hfill⟩ := ha
  let S := R ∪ Inv.inv '' R
  have hS : S.Finite := hfin.union (hfin.image Inv.inv)
  let encode : W₃ m H x y → SignedWord (Letters m H x y) :=
    fun w => Classical.choose (triple_word_surjective H x y m w)
  have hencode (w : W₃ m H x y) : word a (encode w) = w :=
    Classical.choose_spec (triple_word_surjective H x y m w)
  let M := max 3 (2 * hS.toFinset.sup (fun w => (encode w).length))
  refine ⟨C + 1, M, (by exact le_trans (by decide) (le_max_left _ _)), ?_⟩
  intro g l hl
  have he : p (word a l) = 1 := by
    exact (hp _).symm.trans ((evalG_lift f a l).trans hl)
  obtain ⟨L, hLlen, hLmem, hLprod⟩ := hfill l he
  have hL (q : W₃ m H x y × W₃ m H x y) (hq : q ∈ L) : (f q.2).fst = 1 := by
    rw [hp]
    rcases hLmem q hq with hm | hm
    · exact hrel q.2 hm
    · have hh := hrel q.2⁻¹ hm
      rwa [map_inv p q.2, inv_eq_one] at hh
  have cell_exists (q : W₃ m H x y × W₃ m H x y) (hq : q ∈ L) :
      ∃ cell : Cell G, GoodCell Y M cell ∧
        cell.1 = project (actChain (g * (f q.1).fst) (f q.2).snd) := by
    let start := g * (f q.1).fst
    obtain ⟨l', _, hlen, _, heval, hproj, _, _⟩ :=
      expansion_word H x y X (encode q.2) start
    rw [hencode] at hproj
    have hm : q.2 ∈ S := by
      rcases hLmem q hq with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨q.2⁻¹, hm, inv_inv q.2⟩
    have hbound : (encode q.2).length ≤ hS.toFinset.sup (fun w => (encode w).length) :=
      Finset.le_sup (f := fun w => (encode w).length) (hS.mem_toFinset.mpr hm)
    have hlen' : l'.length ≤ M :=
      hlen.trans ((Nat.mul_le_mul_left _ hbound).trans (le_max_right _ _))
    have heval' : evalG Y l' = 1 := by
      rw [heval, ← evalG_lift f a (encode q.2), hencode, hL q hq]
    exact ⟨loopCell Y start l', loopCell_good Y start hlen' heval', hproj.symm⟩
  choose cell hcell using cell_exists
  let relCells := L.attach.map (fun q => cell q.1 q.2)
  have relCells_good (c : Cell G) (hc : c ∈ relCells) : GoodCell Y M c := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
    exact (hcell q.1 q.2).1
  have hchains : (relCells.map Prod.fst).sum =
      (L.map fun (u, r) => project (actChain (g * (f u).fst) (f r).snd)).sum := by
    simp only [relCells, List.map_map]
    congr 1
    rw [← List.attach_map_val (l := L)]
    apply List.map_congr_left
    intro q _
    exact (hcell q.1 q.2).2
  obtain ⟨l', cells, _, hcells, _, hproj, hcorr, hgood⟩ := expansion_word H x y X l g
  rw [hcorr, ← hproj, hLprod, lift_relators f L g hL, ← hchains]
  refine ⟨relCells ++ cells, ?_, by simp [List.map_append, List.sum_append], ?_⟩
  · have hlenRel : relCells.length = L.length := by simp [relCells]
    simp only [List.length_append, hlenRel, Nat.add_mul, one_mul]
    exact Nat.add_le_add hLlen hcells
  · intro c hc
    exact (List.mem_append.mp hc).elim (relCells_good c) (fun hc' =>
      goodCell_mono (hgood c hc') (le_max_left _ _))

end
end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1.filling_of_area
