import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

open private evalGLetter evalG relDist Geod walkVerts Chain1 edge walkChain Cell bdryEdge bdry Thin LinearCycleFilling from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

-- Credit: @bigdegenenergy
-- The thin triangle argument uses the bounds from the sibling relative presentation proof.

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2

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

private lemma relDist_self {G : Type} [Group G] {A : Type} (X : A → G) (x : G) :
    relDist X x x = 0 :=
  Nat.eq_zero_of_le_zero (relDist_le_length X (l := []) (by simp [evalG]))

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

private lemma relDist_tri {G : Type} [Group G] {A : Type} (X : A → G)
    (hsurj : Function.Surjective (evalG X))
    (x y z : G) : relDist X x z ≤ relDist X x y + relDist X y z := by
  obtain ⟨l₁, hl₁_len, hl₁⟩ := relDist_exists_word X hsurj x y
  obtain ⟨l₂, hl₂_len, hl₂⟩ := relDist_exists_word X hsurj y z
  calc relDist X x z ≤ (l₁ ++ l₂).length :=
        relDist_le_length X (by rw [evalG_append, ← mul_assoc, hl₁, hl₂])
    _ = relDist X x y + relDist X y z := by rw [List.length_append, hl₁_len, hl₂_len]

private lemma relDist_bot_step {G A : Type} [Group G] (X : A → G)
    {x y : G} (h : x⁻¹ * y ∈ (⊥ : Subgroup G)) : relDist X x y ≤ 1 := by
  have hxy : x = y := inv_mul_eq_one.mp (Subgroup.mem_bot.mp h)
  subst y
  simp [relDist_self]

private lemma relDist_exists_geod {G : Type} [Group G] {A : Type} (X : A → G)
    (hsurj : Function.Surjective (evalG X))
    (u v : G) : ∃ γ, Geod (relDist X) u v γ := by
  obtain ⟨l, hlen, hl⟩ := relDist_exists_word X hsurj u v
  let γ : Fin ((relDist X) u v + 1) → G := fun i => u * evalG X (l.take i.1)
  have hle : ∀ i j : Fin ((relDist X) u v + 1), i.1 ≤ j.1 → (relDist X) (γ i) (γ j) ≤ j.1 - i.1 := by
    intro i j hij
    have hsplit : l.take j.1 = l.take i.1 ++ (l.drop i.1).take (j.1 - i.1) := by
      have h1 := List.take_append_drop i.1 (l.take j.1)
      rw [List.take_take, Nat.min_eq_left hij, List.drop_take] at h1
      exact h1.symm
    have hmul : γ i * evalG X ((l.drop i.1).take (j.1 - i.1)) = γ j := by
      dsimp only [γ]
      rw [mul_assoc, ← evalG_append, ← hsplit]
    exact le_trans (relDist_le_length X hmul) (List.length_take_le _ _)
  have h0 : γ 0 = u := by simp [γ, evalG]
  have hlast : γ (Fin.last _) = v := by
    dsimp only [γ, Fin.val_last]
    rw [List.take_of_length_le (le_of_eq hlen)]
    exact hl
  refine ⟨γ, h0, hlast, ?_⟩
  have heq : ∀ i j : Fin ((relDist X) u v + 1), i.1 ≤ j.1 → (relDist X) (γ i) (γ j) = j.1 - i.1 := by
    intro i j hij
    have hup := hle i j hij
    have h1 : (relDist X) u (γ i) ≤ i.1 := by simpa [h0] using hle 0 i (Nat.zero_le _)
    have h2 : (relDist X) (γ j) v ≤ (relDist X) u v - j.1 := by
      simpa [hlast] using hle j (Fin.last _) (Nat.le_of_lt_succ j.2)
    have ht1 : (relDist X) u v ≤ (relDist X) u (γ i) + (relDist X) (γ i) v := relDist_tri X hsurj u (γ i) v
    have ht2 : (relDist X) (γ i) v ≤ (relDist X) (γ i) (γ j) + (relDist X) (γ j) v := relDist_tri X hsurj (γ i) (γ j) v
    have hj := Nat.le_of_lt_succ j.2
    omega
  intro i j
  rcases le_total i.1 j.1 with hij | hji
  · rw [heq i j hij]; omega
  · have hsym : (relDist X) (γ i) (γ j) = (relDist X) (γ j) (γ i) := relDist_symm X (γ i) (γ j)
    rw [hsym, heq j i hji]; omega

/- Walk vertices along a word -/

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

private lemma geod_to_word {G : Type} [Group G] {A : Type} (X : A → G)
    (hsurj : Function.Surjective (evalG X))
    {u v : G} {γ : Fin (relDist X u v + 1) → G} (hγ : Geod (relDist X) u v γ) :
    ∃ l : List ((A) × Bool), l.length = relDist X u v ∧
      ∀ k : Fin (relDist X u v + 1), u * evalG X (l.take k.1) = γ k := by
  have hstep : ∀ i : Fin ((relDist X) u v), ∃ a : (A) × Bool,
      γ ⟨i.1, Nat.lt_succ_of_lt i.2⟩ * evalGLetter X a = γ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
    intro i
    have hd1 : relDist X (γ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (γ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) = 1 := by
      have h := hγ.2.2 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      rw [h]; simp
    obtain ⟨w, hw_len, hw⟩ := relDist_exists_word X hsurj
      (γ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (γ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    change w.length = (relDist X) (γ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (γ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) at hw_len
    rw [hd1] at hw_len
    cases w with
    | nil => simp at hw_len
    | cons a rest =>
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hw_len)
      subst hrest
      exact ⟨a, by simpa [evalG] using hw⟩
  choose f hf using hstep
  let l : List ((A) × Bool) := List.ofFn f
  refine ⟨l, by simp [l], ?_⟩
  intro k
  induction hk : k.1 generalizing k with
  | zero =>
    have hk0 : k = 0 := Fin.ext hk
    subst hk0
    simp [evalG, hγ.1]
  | succ j ih =>
    have hj_lt : j < (relDist X) u v := by have := k.2; omega
    have htake : l.take (j + 1) = l.take j ++ [f ⟨j, hj_lt⟩] := by
      have hj_len : j < l.length := by simp [l, hj_lt]
      rw [List.take_succ_eq_append_getElem hj_len]
      simp [l]
    rw [htake, evalG_append, ← mul_assoc]
    have hprev := ih ⟨j, Nat.lt_succ_of_lt hj_lt⟩ rfl
    rw [hprev]
    have hfin : (⟨j + 1, Nat.succ_lt_succ hj_lt⟩ : Fin ((relDist X) u v + 1)) = k := Fin.ext hk.symm
    rw [← hfin]
    simpa [evalG] using hf ⟨j, hj_lt⟩

private lemma geod_word_end {G : Type} [Group G] {A : Type} (X : A → G)
    {u v : G} {γ : Fin (relDist X u v + 1) → G} (hγ : Geod (relDist X) u v γ)
    {l : List ((A) × Bool)} (hlen : l.length = relDist X u v)
    (hpref : ∀ k : Fin (relDist X u v + 1), u * evalG X (l.take k.1) = γ k) :
    u * evalG X l = v := by
  have h := hpref (Fin.last _)
  rw [hγ.2.1, Fin.val_last, ← hlen, List.take_length] at h
  exact h

private lemma geod_word_verts {G : Type} [Group G] {A : Type} (X : A → G)
    {u v : G} {γ : Fin (relDist X u v + 1) → G} {l : List ((A) × Bool)}
    (hlen : l.length = relDist X u v)
    (hpref : ∀ k : Fin (relDist X u v + 1), u * evalG X (l.take k.1) = γ k) :
    ∀ x, x ∈ walkVerts X u l ↔ ∃ k : Fin (relDist X u v + 1), x = γ k := by
  intro x
  rw [mem_walkVerts_iff_take]
  constructor
  · rintro ⟨k, hk, rfl⟩
    let k' : Fin (relDist X u v + 1) := ⟨k, by omega⟩
    exact ⟨k', by simpa [k'] using hpref k'⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, by have := k.2; omega, (hpref k).symm⟩

/- Part 2: ZMod 2 1-chains and semidirect product decomposition -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma chain1_add_self {G : Type} (c : Chain1 G) : c + c = 0 := by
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

private def isHEdge {G : Type} [Group G] (H : Subgroup G) (e : Sym2 G) : Prop :=
  Sym2.lift ⟨fun u v => u⁻¹ * v ∈ H, fun u v => propext (by
    dsimp only
    have h : (u⁻¹ * v)⁻¹ = v⁻¹ * u := by group
    rw [← h, H.inv_mem_iff])⟩ e

private def pairSum {G : Type} (P : G → Prop) (b : G →₀ ZMod 2) : ZMod 2 :=
  b.sum fun v a => if P v then a else 0

private lemma pairSum_zero {G : Type} (P : G → Prop) :
    pairSum P (0 : G →₀ ZMod 2) = 0 := by
  simp [pairSum]

private lemma pairSum_add {G : Type} (P : G → Prop) (b₁ b₂ : G →₀ ZMod 2) :
    pairSum P (b₁ + b₂) = pairSum P b₁ + pairSum P b₂ := by
  dsimp only [pairSum]
  exact Finsupp.sum_add_index' (fun _ => by split_ifs <;> rfl)
    (fun _ _ _ => by split_ifs <;> simp)

private lemma pairSum_single {G : Type} (P : G → Prop) (v : G) (a : ZMod 2) :
    pairSum P (Finsupp.single v a) = if P v then a else 0 := by
  dsimp only [pairSum]
  exact Finsupp.sum_single_index (by split_ifs <;> rfl)

private lemma pairSum_smul {G : Type} (P : G → Prop) (a : ZMod 2) (b : G →₀ ZMod 2) :
    pairSum P (a • b) = a * pairSum P b := by
  fin_cases a
  · change pairSum P ((0 : ZMod 2) • b) = 0 * pairSum P b
    simp [pairSum_zero]
  · change pairSum P ((1 : ZMod 2) • b) = 1 * pairSum P b
    simp

private lemma pairSum_bdry_eq_zero {G : Type} (P : G → Prop) (c : Chain1 G)
    (hP : ∀ e ∈ c.support, ∀ u v, e = s(u, v) → (P u ↔ P v)) :
    pairSum P (bdry c) = 0 := by
  dsimp only [bdry]
  rw [Finsupp.sum]
  have hsum : ∀ (S : Finset (Sym2 G)), (∀ e ∈ S, ∀ u v, e = s(u, v) → (P u ↔ P v)) →
      pairSum P (S.sum fun e => c e • bdryEdge e) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [pairSum_zero]
    | insert e s he ih =>
      intro hs
      rw [Finset.sum_insert he, pairSum_add, pairSum_smul,
        ih (fun e' he' => hs e' (Finset.mem_insert_of_mem he')), add_zero]
      induction e using Sym2.ind with
      | _ u v =>
        have hiff := hs s(u, v) (Finset.mem_insert_self _ _) u v rfl
        simp only [bdryEdge, Sym2.lift_mk, pairSum_add, pairSum_single]
        by_cases hu : P u
        · simp [hu, hiff.mp hu, zmod2_add_self]
        · simp [hu, mt hiff.mpr hu]
  exact hsum c.support hP

private inductive Reach {G : Type} (E : Finset (Sym2 G)) : G → G → Prop
  | refl (x : G) : Reach E x x
  | step {x y z : G} : s(x, y) ∈ E → Reach E y z → Reach E x z

private lemma reach_symm_step {G : Type} {E : Finset (Sym2 G)} {x y z : G}
    (h : s(x, y) ∈ E) (hy : Reach E z y) : Reach E z x := by
  induction hy with
  | refl => exact Reach.step (by rwa [Sym2.eq_swap]) (Reach.refl _)
  | step h1 _ ih => exact Reach.step h1 (ih h)

private lemma reach_iff_of_edge {G : Type} {E : Finset (Sym2 G)} {x u v : G}
    (he : s(u, v) ∈ E) : Reach E x u ↔ Reach E x v :=
  ⟨fun hu => reach_symm_step (by rwa [Sym2.eq_swap]) hu, fun hv => reach_symm_step he hv⟩

private lemma reach_of_bdry_pair {G : Type} (w : Chain1 G) (x y : G)
    (hbd : bdry w = Finsupp.single x (1 : ZMod 2) + Finsupp.single y 1) :
    Reach w.support x y := by
  have h0 : pairSum (Reach w.support x) (bdry w) = 0 := by
    apply pairSum_bdry_eq_zero
    intro e he u v rfl
    exact reach_iff_of_edge he
  rw [hbd, pairSum_add, pairSum_single, pairSum_single] at h0
  have hx : Reach w.support x x := Reach.refl x
  simp only [hx, ↓reduceIte] at h0
  by_contra hny
  simp only [hny, ↓reduceIte, add_zero] at h0
  exact absurd h0 (by decide)

private inductive ModHWalk {G : Type} [Group G] (H : Subgroup G) (E : Finset (Sym2 G)) :
    G → G → List G → Prop
  | nil (x : G) : ModHWalk H E x x []
  | consH {x y z : G} {vs : List G} : x⁻¹ * y ∈ H → ModHWalk H E y z vs →
      ModHWalk H E x z (y :: vs)
  | consE {x y z : G} {vs : List G} : s(x, y) ∈ E → ModHWalk H E y z vs →
      ModHWalk H E x z (y :: vs)

private lemma modHWalk_of_reach {G : Type} [Group G] (H : Subgroup G)
    {E E_bad : Finset (Sym2 G)}
    (hsub : ∀ e ∈ E, e ∈ E_bad ∨ isHEdge H e)
    {x y : G} (hr : Reach E x y) : ∃ vs, ModHWalk H E_bad x y vs := by
  induction hr with
  | refl z => exact ⟨[], ModHWalk.nil z⟩
  | step he _ ih =>
    obtain ⟨vs, hvs⟩ := ih
    rcases hsub _ he with hbad | hH
    · exact ⟨_ :: vs, ModHWalk.consE hbad hvs⟩
    · exact ⟨_ :: vs, ModHWalk.consH (by simpa [isHEdge] using hH) hvs⟩

private lemma modHWalk_split_last {G : Type} [Group G] (H : Subgroup G)
    {E : Finset (Sym2 G)} (e : Sym2 G) {x y : G} {vs : List G}
    (hw : ModHWalk H E x y vs) :
    ModHWalk H (E.erase e) x y vs ∨
      ∃ u v vs', e = s(u, v) ∧ ModHWalk H (E.erase e) v y vs' := by
  induction hw with
  | nil z => exact Or.inl (ModHWalk.nil z)
  | @consH a b c vs hH _ ih =>
    rcases ih with hno | ⟨u, v, vs', heq, hsuf⟩
    · exact Or.inl (ModHWalk.consH hH hno)
    · exact Or.inr ⟨u, v, vs', heq, hsuf⟩
  | @consE a b c vs he _ ih =>
    rcases ih with hno | ⟨u, v, vs', heq, hsuf⟩
    · by_cases hEq : s(a, b) = e
      · exact Or.inr ⟨a, b, vs, hEq.symm, hno⟩
      · exact Or.inl (ModHWalk.consE (Finset.mem_erase.mpr ⟨hEq, he⟩) hno)
    · exact Or.inr ⟨u, v, vs', heq, hsuf⟩

private lemma modHWalk_first_edge {G : Type} [Group G] (H : Subgroup G)
    {E : Finset (Sym2 G)} {x y : G} {vs : List G}
    (hw : ModHWalk H E x y vs) :
    x⁻¹ * y ∈ H ∨ ∃ u v, x⁻¹ * u ∈ H ∧ s(u, v) ∈ E := by
  induction hw with
  | nil z => exact Or.inl (by simpa using H.one_mem)
  | @consH a b c vs hH _ ih =>
    rcases ih with h1 | ⟨u, v, hbu, huv⟩
    · left
      have : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
      rw [this]; exact H.mul_mem hH h1
    · right
      refine ⟨u, v, ?_, huv⟩
      have : a⁻¹ * u = (a⁻¹ * b) * (b⁻¹ * u) := by group
      rw [this]; exact H.mul_mem hH hbu
  | @consE a b c vs he _ _ =>
    exact Or.inr ⟨a, b, by simpa using H.one_mem, he⟩

private lemma dist_le_of_modHWalk {G : Type} [Group G]
    {A : Type} (X : A → G)
    (hsurj : Function.Surjective (evalG X))
    (E : Finset (Sym2 G))
    (hE : ∀ e ∈ E, ∀ u v, e = s(u, v) → relDist X u v ≤ 1) :
    ∀ x y vs, ModHWalk (⊥ : Subgroup G) E x y vs → relDist X x y ≤ 2 * E.card + 1 := by
  induction E using Finset.strongInduction with
  | H E ih =>
    intro x y vs hw
    rcases modHWalk_first_edge (⊥ : Subgroup G) hw with hxy | ⟨u, v, hxu, huv⟩
    · exact le_trans (relDist_bot_step X hxy) (by omega)
    · have hss : E.erase s(u, v) ⊂ E := Finset.erase_ssubset huv
      have hE' : ∀ e ∈ E.erase s(u, v), ∀ a b, e = s(a, b) → relDist X a b ≤ 1 :=
        fun e he => hE e (Finset.mem_of_mem_erase he)
      have hcard : (E.erase s(u, v)).card + 1 = E.card := Finset.card_erase_add_one huv
      have hxu_d : relDist X x u ≤ 1 := relDist_bot_step X hxu
      have huv_d : relDist X u v ≤ 1 := hE s(u, v) huv u v rfl
      have hxv_d : relDist X x v ≤ 2 :=
        le_trans (relDist_tri X hsurj x u v) (by omega)
      rcases modHWalk_split_last (⊥ : Subgroup G) s(u, v) hw with hno | ⟨u', v', vs', heq, hsuf⟩
      · have hle := ih (E.erase s(u, v)) hss hE' x y vs hno
        omega
      · have hv'_eq : v' = u ∨ v' = v := by
          have : v' ∈ s(u, v) := by rw [heq]; exact Sym2.mem_mk_right _ _
          exact Sym2.mem_iff.mp this
        have hxv' : relDist X x v' ≤ 2 := by
          rcases hv'_eq with rfl | rfl <;> omega
        have hv'y := ih (E.erase s(u, v)) hss hE' v' y vs' hsuf
        have htri := relDist_tri X hsurj x v' y
        omega

/- Part 4: Coset-filtered H-cycles have zero boundary -/

private def cosetTouches {G : Type} [Group G] (H : Subgroup G) (S : G → Prop) (e : Sym2 G) : Prop :=
  ∃ u ∈ e, ∃ h : H, S (u * h.1)

private lemma cosetTouches_iff_of_isHEdge {G : Type} [Group G] (H : Subgroup G) (S : G → Prop)
    {u v : G} (hH : isHEdge H s(u, v)) :
    cosetTouches H S s(u, v) ↔ ∃ h : H, S (u * h.1) := by
  have huv : u⁻¹ * v ∈ H := by simpa [isHEdge] using hH
  constructor
  · rintro ⟨w, hw, h, hS⟩
    rcases Sym2.mem_iff.mp hw with hwu | hwv
    · rw [hwu] at hS; exact ⟨h, hS⟩
    · rw [hwv] at hS; refine ⟨⟨u⁻¹ * v, huv⟩ * h, ?_⟩; simpa [mul_assoc] using hS
  · rintro ⟨h, hS⟩
    exact ⟨u, Sym2.mem_mk_left _ _, h, hS⟩

private lemma bdry_filter_cosetTouches {G : Type} [Group G] (H : Subgroup G) (S : G → Prop)
    (η : Chain1 G) (hbd : bdry η = 0) (hH : ∀ e ∈ η.support, isHEdge H e) :
    bdry (η.filter (cosetTouches H S)) = 0 := by
  ext v
  have hv0 : (bdry η) v = 0 := by rw [hbd]; rfl
  have heval : ∀ c : Chain1 G, (bdry c) v = c.support.sum fun e => c e * (bdryEdge e) v := by
    intro c
    dsimp only [bdry]
    rw [Finsupp.sum, Finsupp.finset_sum_apply]
    simp [Finsupp.smul_apply]
  rw [heval] at hv0 ⊢
  have hsub : (η.filter (cosetTouches H S)).support ⊆ η.support := by rw [Finsupp.support_filter]; exact Finset.filter_subset _ _
  rw [Finset.sum_subset hsub (fun e _ hnot => by
    have h0 : (η.filter (cosetTouches H S)) e = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [h0])]
  have hterm : ∀ e ∈ η.support,
      (η.filter (cosetTouches H S)) e * (bdryEdge e) v =
        (if ∃ h : H, S (v * h.1) then (1 : ZMod 2) else 0) * (η e * (bdryEdge e) v) := by
    intro e he
    rw [Finsupp.filter_apply]
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hvx : v = x
      · subst hvx
        have hiff := cosetTouches_iff_of_isHEdge H S (hH _ he)
        by_cases hct : ∃ h : H, S (v * h.1)
        · simp [hct, hiff.mpr hct]
        · simp [hct, mt hiff.mp hct]
      · by_cases hvy : v = y
        · subst hvy
          rw [Sym2.eq_swap] at he ⊢
          have hiff := cosetTouches_iff_of_isHEdge H S (hH _ he)
          by_cases hct : ∃ h : H, S (v * h.1)
          · simp [hct, hiff.mpr hct]
          · simp [hct, mt hiff.mp hct]
        · have h0 : (bdryEdge s(x, y)) v = 0 := by
            simp [bdryEdge, Finsupp.single_apply, Ne.symm hvx, Ne.symm hvy]
          simp [h0]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hv0, mul_zero]
  rfl

private lemma annulus_count_bound {G : Type} [Group G]
    {A : Type} (X : A → G) (M : ℕ)
    (hsurj : Function.Surjective (evalG X))
    {u v : G} {γ : Fin (relDist X u v + 1) → G} (hγ : Geod (relDist X) u v γ)
    {l_α l_β : List ((A) × Bool)}
    (hlα_len : l_α.length = relDist X u v)
    (hlα_pref : ∀ k : Fin (relDist X u v + 1), u * evalG X (l_α.take k.1) = γ k)
    {cells : List (Cell G)} {η : Chain1 G}
    (hdecomp : walkChain X u (l_α ++ l_β) = (cells.map Prod.fst).sum + η)
    (hη_bd : bdry η = 0) (hη_H : ∀ e ∈ η.support, isHEdge (⊥ : Subgroup G) e)
    (hcells : ∀ c ∈ cells,
      bdry c.1 = 0 ∧
      c.1.support.card ≤ M ∧
      (∀ x ∈ c.2, ∀ y ∈ c.2, relDist X x y ≤ M) ∧
      (∀ e ∈ c.1.support,
        (∀ x ∈ e, x ∈ c.2) ∧ ∃ x y, e = s(x, y) ∧ relDist X x y ≤ 1))
    {t₀ r D : ℕ} (ht₀_le : t₀ ≤ relDist X u v)
    (hr1 : 1 ≤ r) (hrD : r < D) (hrt : r ≤ t₀) (hrt2 : t₀ + r ≤ relDist X u v)
    (hβ_far : ∀ w ∈ walkVerts X v l_β, D ≤ relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) w) :
    r ≤ M * ((Finset.univ : Finset (Fin cells.length)).filter fun k =>
      (∃ x ∈ cells[k].2, relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) x ≤ r) ∧
      (∃ y ∈ cells[k].2, r ≤ relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) y)).card := by
  let p : G := γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩
  let S_r : G → Prop := fun x => (relDist X) p x ≤ r
  let S_rm1 : G → Prop := fun x => (relDist X) p x ≤ r - 1
  let edgeTouches (S : G → Prop) (e : Sym2 G) : Prop := ∃ x ∈ e, S x
  let touchesSr (c : Cell G) : Prop := ∃ x ∈ c.2, S_r x
  let idxIn : Finset (Fin cells.length) := Finset.univ.filter fun k => touchesSr cells[k]
  let idxOut : Finset (Fin cells.length) := Finset.univ.filter fun k => ¬ touchesSr cells[k]
  let idxAnn : Finset (Fin cells.length) := Finset.univ.filter fun k =>
    (∃ x ∈ cells[k].2, (relDist X) p x ≤ r) ∧ (∃ y ∈ cells[k].2, r ≤ (relDist X) p y)
  let cIn : Chain1 G := idxIn.sum fun k => cells[k].1
  let cOut : Chain1 G := idxOut.sum fun k => cells[k].1
  have hsum_cells : (cells.map Prod.fst).sum = cIn + cOut := by
    have hfin : (cells.map Prod.fst).sum = Finset.univ.sum fun k : Fin cells.length => cells[k].1 := by
      rw [← Fin.sum_univ_getElem (cells.map Prod.fst)]
      refine Finset.sum_bij (fun i _ => ⟨i.1, by simpa using i.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by simpa using j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp)
    rw [hfin]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => touchesSr cells[k]) _).symm
  let ηIn : Chain1 G := η.filter (cosetTouches (⊥ : Subgroup G) S_r)
  let ηOut : Chain1 G := η.filter (fun e => ¬ cosetTouches (⊥ : Subgroup G) S_r e)
  have hη_split : η = ηIn + ηOut := by
    ext e
    by_cases h : cosetTouches (⊥ : Subgroup G) S_r e <;> simp [ηIn, ηOut, Finsupp.filter_apply, h]
  let z_r : Chain1 G := cIn + ηIn
  have hz_bd : bdry z_r = 0 := by
    have hbd_cIn : bdry cIn = 0 := by
      dsimp only [cIn]
      induction idxIn using Finset.induction_on with
      | empty => simp [bdry_zero]
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, bdry_add, ih, add_zero]
        exact (hcells cells[k] (List.getElem_mem _)).1
    rw [bdry_add, hbd_cIn, bdry_filter_cosetTouches (⊥ : Subgroup G) S_r η hη_bd hη_H, add_zero]
  let l1 := l_α.take (t₀ - r)
  let l2 := (l_α.drop (t₀ - r)).take (2 * r)
  let l3 := l_α.drop (t₀ + r)
  have hlα_split : l_α = l1 ++ l2 ++ l3 := by
    have h1 : l_α = l1 ++ l_α.drop (t₀ - r) := (List.take_append_drop (t₀ - r) l_α).symm
    have h2 : l_α.drop (t₀ - r) = l2 ++ (l_α.drop (t₀ - r)).drop (2 * r) :=
      (List.take_append_drop (2 * r) (l_α.drop (t₀ - r))).symm
    have h3 : (l_α.drop (t₀ - r)).drop (2 * r) = l3 := by
      rw [List.drop_drop]; congr 1; omega
    rw [h3] at h2
    conv_lhs => rw [h1, h2]
    simp [List.append_assoc]
  have hxr_eq : u * evalG X l1 = γ ⟨t₀ - r, by omega⟩ := hlα_pref ⟨t₀ - r, by omega⟩
  have hyr_eq : u * evalG X (l1 ++ l2) = γ ⟨t₀ + r, by omega⟩ := by
    have htake : l_α.take (t₀ + r) = l1 ++ l2 := by
      have hlen12 : (l1 ++ l2).length = t₀ + r := by
        simp only [List.length_append, l1, l2, List.length_take, List.length_drop, hlα_len]
        omega
      conv_lhs => rw [hlα_split]
      exact List.take_left' hlen12
    rw [← htake]
    exact hlα_pref ⟨t₀ + r, by omega⟩
  have hv_eq : u * evalG X l_α = v := geod_word_end X hγ hlα_len hlα_pref
  let x_r : G := γ ⟨t₀ - r, by omega⟩
  let y_r : G := γ ⟨t₀ + r, by omega⟩
  let α_1 : Chain1 G := walkChain X u l1
  let α_r : Chain1 G := walkChain X x_r l2
  let α_3 : Chain1 G := walkChain X y_r l3
  let β_c : Chain1 G := walkChain X v l_β
  have hwalk_eq : walkChain X u (l_α ++ l_β) = α_1 + α_r + α_3 + β_c := by
    rw [walkChain_append, hv_eq]
    conv_lhs => rw [hlα_split]
    rw [walkChain_append, walkChain_append, hxr_eq, hyr_eq]
  let w_r : Chain1 G := z_r + α_r
  have hw_bd : bdry w_r = Finsupp.single x_r (1 : ZMod 2) + Finsupp.single y_r 1 := by
    dsimp only [w_r, α_r]
    rw [bdry_add, hz_bd, zero_add, bdry_walkChain]
    have hmul : x_r * evalG X l2 = y_r := by
      dsimp only [x_r, y_r]
      rw [← hxr_eq, ← hyr_eq, evalG_append, mul_assoc]
    rw [hmul]
  have hα1_verts : ∀ w ∈ walkVerts X u l1, r ≤ (relDist X) p w := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := (mem_walkVerts_iff_take X u l1 w).mp hw
    have hk_le : k ≤ t₀ - r := le_trans hk (List.length_take_le _ _)
    have htake : l1.take k = l_α.take k := by
      dsimp only [l1]; rw [List.take_take, Nat.min_eq_left hk_le]
    rw [htake, hlα_pref ⟨k, by omega⟩]
    have hd := hγ.2.2 ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩ ⟨k, by omega⟩
    simp only [Fin.val_mk] at hd
    dsimp only [p]
    omega
  have hα3_verts : ∀ w ∈ walkVerts X y_r l3, r ≤ (relDist X) p w := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := (mem_walkVerts_iff_take X y_r l3 w).mp hw
    have hk_le : t₀ + r + k ≤ (relDist X) u v := by
      have : l3.length = (relDist X) u v - (t₀ + r) := by simp [l3, hlα_len]
      omega
    have htake : l_α.take (t₀ + r + k) = l_α.take (t₀ + r) ++ l3.take k := by
      have h1 := List.take_append_drop (t₀ + r) (l_α.take (t₀ + r + k))
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at h1
      have : t₀ + r + k - (t₀ + r) = k := by omega
      rw [this] at h1
      exact h1.symm
    have heq : y_r * evalG X (l3.take k) = γ ⟨t₀ + r + k, by omega⟩ := by
      rw [← hlα_pref ⟨t₀ + r + k, by omega⟩, htake, evalG_append, ← mul_assoc]
      congr 1
      exact (hlα_pref ⟨t₀ + r, by omega⟩).symm
    rw [heq]
    have hd := hγ.2.2 ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩ ⟨t₀ + r + k, by omega⟩
    simp only [Fin.val_mk] at hd
    dsimp only [p]
    omega
  have hw_no_rm1 : ∀ e ∈ w_r.support, ¬ edgeTouches S_rm1 e := by
    intro e he htouch
    have htouchSr : edgeTouches S_r e := by
      obtain ⟨w, hw, hdw⟩ := htouch
      exact ⟨w, hw, by dsimp only [S_r, S_rm1] at *; omega⟩
    have hcOut0 : cOut e = 0 := by
      dsimp only [cOut]
      rw [Finsupp.finset_sum_apply]
      apply Finset.sum_eq_zero
      intro k hk
      by_contra hne
      have hek : e ∈ cells[k].1.support := Finsupp.mem_support_iff.mpr hne
      have hnot := (Finset.mem_filter.mp hk).2
      obtain ⟨w, hw, hdw⟩ := htouchSr
      exact hnot ⟨w, (hcells cells[k] (List.getElem_mem _)).2.2.2 e hek |>.1 w hw, hdw⟩
    have hηOut0 : ηOut e = 0 := by
      dsimp only [ηOut]
      rw [Finsupp.filter_apply]
      have hct : cosetTouches (⊥ : Subgroup G) S_r e := by
        obtain ⟨w, hw, hdw⟩ := htouchSr
        exact ⟨w, hw, 1, by simpa using hdw⟩
      simp [hct]
    have hα1_0 : α_1 e = 0 := by
      by_contra hne
      have he1 := Finsupp.mem_support_iff.mpr hne
      obtain ⟨w, hw, hdw⟩ := htouch
      have hwv := (walkChain_support_verts X u l1 e he1).1 w hw
      have := hα1_verts w hwv
      dsimp only [S_rm1] at hdw; omega
    have hα3_0 : α_3 e = 0 := by
      by_contra hne
      have he3 := Finsupp.mem_support_iff.mpr hne
      obtain ⟨w, hw, hdw⟩ := htouch
      have hwv := (walkChain_support_verts X y_r l3 e he3).1 w hw
      have := hα3_verts w hwv
      dsimp only [S_rm1] at hdw; omega
    have hβ_0 : β_c e = 0 := by
      by_contra hne
      have heβ := Finsupp.mem_support_iff.mpr hne
      obtain ⟨w, hw, hdw⟩ := htouchSr
      have hwv := (walkChain_support_verts X v l_β e heβ).1 w hw
      have := hβ_far w hwv
      dsimp only [S_r, p] at hdw ⊢; omega
    have hrel : walkChain X u (l_α ++ l_β) e = (cIn + cOut + (ηIn + ηOut)) e := by
      rw [hdecomp, hsum_cells, ← hη_split]
    rw [hwalk_eq] at hrel
    simp only [Finsupp.coe_add, Pi.add_apply, hα1_0, hα3_0, hβ_0, hcOut0, hηOut0,
      zero_add, add_zero] at hrel
    have hw0 : w_r e = 0 := by
      dsimp only [w_r, z_r]
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [← hrel]
      exact zmod2_add_self _
    exact (Finsupp.mem_support_iff.mp he) hw0
  have hαr_touches : ∀ e ∈ α_r.support, edgeTouches S_rm1 e := by
    have hstep_touches : ∀ (k : ℕ) (hk : k < 2 * r),
        (relDist X) p (γ ⟨t₀ - r + k, by omega⟩) ≤ r - 1 ∨
        (relDist X) p (γ ⟨t₀ - r + (k + 1), by omega⟩) ≤ r - 1 := by
      intro k hk
      have h1 := hγ.2.2 ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩ ⟨t₀ - r + k, by omega⟩
      have h2 := hγ.2.2 ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩ ⟨t₀ - r + (k + 1), by omega⟩
      simp only [Fin.val_mk] at h1 h2
      dsimp only [p]
      omega
    have hgen : ∀ (rem k : ℕ) (hk : k ≤ 2 * r) (hrem : 2 * r - k = rem) (e : Sym2 G),
        e ∈ (walkChain X (γ ⟨t₀ - r + k, by omega⟩) (l2.drop k)).support →
        edgeTouches S_rm1 e := by
      intro rem
      induction rem with
      | zero =>
        intro k hk hrem e he
        have hl2len : l2.length = 2 * r := by
          simp only [l2, List.length_take, List.length_drop, hlα_len]; omega
        have hnil : l2.drop k = [] := List.drop_eq_nil_of_le (by omega)
        simp [hnil, walkChain] at he
      | succ rem ih =>
        intro k hk hrem e he
        have hklt : k < 2 * r := by omega
        have hl2len : l2.length = 2 * r := by
          simp only [l2, List.length_take, List.length_drop, hlα_len]; omega
        have hdrop : l2.drop k = l2[k]'(by omega) :: l2.drop (k + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hstep_val : γ ⟨t₀ - r + k, by omega⟩ * evalGLetter X (l2[k]'(by omega)) =
            γ ⟨t₀ - r + (k + 1), by omega⟩ := by
          have hget : l2[k]'(by omega) = l_α[t₀ - r + k]'(by omega) := by
            simp only [l2, List.getElem_take, List.getElem_drop]
          rw [hget]
          have htake : l_α.take (t₀ - r + (k + 1)) =
              l_α.take (t₀ - r + k) ++ [l_α[t₀ - r + k]'(by omega)] := by
            have heq : t₀ - r + (k + 1) = (t₀ - r + k) + 1 := by omega
            rw [heq]
            exact List.take_succ_eq_append_getElem (by omega)
          rw [← hlα_pref ⟨t₀ - r + (k + 1), by omega⟩, htake, evalG_append, ← mul_assoc,
            hlα_pref ⟨t₀ - r + k, by omega⟩]
          simp [evalG]
        rw [hdrop, walkChain, hstep_val] at he
        rcases Finset.mem_union.mp (Finsupp.support_add he) with h1 | h2
        · dsimp only [edge] at h1
          split_ifs at h1 with hEq
          · simp at h1
          · have heq : e = s(γ ⟨t₀ - r + k, by omega⟩, γ ⟨t₀ - r + (k + 1), by omega⟩) := by
              simpa using Finsupp.support_single_subset h1
            subst heq
            rcases hstep_touches k hklt with hL | hR
            · exact ⟨_, Sym2.mem_mk_left _ _, hL⟩
            · exact ⟨_, Sym2.mem_mk_right _ _, hR⟩
        · exact ih (k + 1) (by omega) (by omega) e h2
    intro e he
    exact hgen (2 * r) 0 (Nat.zero_le _) (by omega) e (by simpa [α_r, x_r] using he)
  let E_bad : Finset (Sym2 G) := idxAnn.biUnion fun k => cells[k].1.support
  have hE_bad_dist : ∀ e ∈ E_bad, ∀ a b, e = s(a, b) → (relDist X) a b ≤ 1 := by
    intro e he a b hab
    obtain ⟨k, _, hek⟩ := Finset.mem_biUnion.mp he
    obtain ⟨x, y, heq, hxy⟩ := (hcells cells[k] (List.getElem_mem _)).2.2.2 e hek |>.2
    have hxy' : s(a, b) = s(x, y) := hab.symm.trans heq
    rcases Sym2.eq_iff.mp hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · rw [relDist_symm]; exact hxy
  have hw_sub : ∀ e ∈ w_r.support, e ∈ E_bad ∨ isHEdge (⊥ : Subgroup G) e := by
    intro e he
    have hno := hw_no_rm1 e he
    have hαr0 : α_r e = 0 := by
      by_contra hne
      exact hno (hαr_touches e (Finsupp.mem_support_iff.mpr hne))
    have hz_ne : z_r e ≠ 0 := by
      intro hz0
      apply Finsupp.mem_support_iff.mp he
      dsimp only [w_r]
      simp [hz0, hαr0]
    by_cases hcIn0 : cIn e = 0
    · right
      have hηIn_ne : ηIn e ≠ 0 := by
        intro h0
        apply hz_ne
        dsimp only [z_r]
        simp [hcIn0, h0]
      have hη_ne : η e ≠ 0 := by
        dsimp only [ηIn] at hηIn_ne
        rw [Finsupp.filter_apply] at hηIn_ne
        split_ifs at hηIn_ne with h
        · exact hηIn_ne
        · exact absurd rfl hηIn_ne
      exact hη_H e (Finsupp.mem_support_iff.mpr hη_ne)
    · left
      have hex : ∃ k ∈ idxIn, cells[k].1 e ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hcIn0
        dsimp only [cIn]
        rw [Finsupp.finset_sum_apply]
        exact Finset.sum_eq_zero hall
      obtain ⟨k, hkIn, hkne⟩ := hex
      have hek : e ∈ cells[k].1.support := Finsupp.mem_support_iff.mpr hkne
      have hkAnn : k ∈ idxAnn := by
        simp only [idxAnn, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(Finset.mem_filter.mp hkIn).2, ?_⟩
        obtain ⟨x, y, heq, _⟩ := (hcells cells[k] (List.getElem_mem _)).2.2.2 e hek |>.2
        have hxmem : x ∈ e := by rw [heq]; exact Sym2.mem_mk_left _ _
        refine ⟨x, (hcells cells[k] (List.getElem_mem _)).2.2.2 e hek |>.1 x hxmem, ?_⟩
        by_contra hlt
        exact hno ⟨x, hxmem, by dsimp only [S_rm1]; omega⟩
      exact Finset.mem_biUnion.mpr ⟨k, hkAnn, hek⟩
  have hreach : Reach w_r.support x_r y_r := reach_of_bdry_pair w_r x_r y_r hw_bd
  obtain ⟨vs, hwalk⟩ := modHWalk_of_reach (⊥ : Subgroup G) hw_sub hreach
  have hdist_le : (relDist X) x_r y_r ≤ 2 * E_bad.card + 1 :=
    dist_le_of_modHWalk X hsurj E_bad hE_bad_dist x_r y_r vs hwalk
  have hd_xy : (relDist X) x_r y_r = 2 * r := by
    have h := hγ.2.2 ⟨t₀ - r, by omega⟩ ⟨t₀ + r, by omega⟩
    simp only [Fin.val_mk] at h
    dsimp only [x_r, y_r]
    omega
  have hE_card : E_bad.card ≤ M * idxAnn.card := by
    calc E_bad.card ≤ idxAnn.sum (fun k => cells[k].1.support.card) := Finset.card_biUnion_le
      _ ≤ idxAnn.sum (fun _ => M) :=
          Finset.sum_le_sum fun k _ => (hcells cells[k] (List.getElem_mem _)).2.1
      _ = idxAnn.card * M := by simp
      _ = M * idxAnn.card := Nat.mul_comm _ _
  have hidx_eq : idxAnn.card = ((Finset.univ : Finset (Fin cells.length)).filter fun k =>
      (∃ x ∈ cells[k].2, relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) x ≤ r) ∧
      (∃ y ∈ cells[k].2, r ≤ relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) y)).card := by
    congr 1; ext k; simp [idxAnn, p]
  rw [hidx_eq] at hE_card
  omega

private lemma ball_count_bound {G : Type} [Group G]
    {A : Type} (X : A → G) (M : ℕ) (hM1 : 1 ≤ M)
    (hsurj : Function.Surjective (evalG X))
    {u v : G} {γ : Fin (relDist X u v + 1) → G} (hγ : Geod (relDist X) u v γ)
    {l_α l_β : List ((A) × Bool)}
    (hlα_len : l_α.length = relDist X u v)
    (hlα_pref : ∀ k : Fin (relDist X u v + 1), u * evalG X (l_α.take k.1) = γ k)
    {cells : List (Cell G)} {η : Chain1 G}
    (hdecomp : walkChain X u (l_α ++ l_β) = (cells.map Prod.fst).sum + η)
    (hη_bd : bdry η = 0) (hη_H : ∀ e ∈ η.support, isHEdge (⊥ : Subgroup G) e)
    (hcells : ∀ c ∈ cells,
      bdry c.1 = 0 ∧
      c.1.support.card ≤ M ∧
      (∀ x ∈ c.2, ∀ y ∈ c.2, relDist X x y ≤ M) ∧
      (∀ e ∈ c.1.support,
        (∀ x ∈ e, x ∈ c.2) ∧ ∃ x y, e = s(x, y) ∧ relDist X x y ≤ 1))
    {t₀ D : ℕ} (ht₀_le : t₀ ≤ relDist X u v)
    (hDt1 : D ≤ t₀) (hDt2 : t₀ + D ≤ relDist X u v)
    (hβ_far : ∀ w ∈ walkVerts X v l_β, D ≤ relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) w) :
    let J := D / (M + 1)
    J * (J + 1) ≤ 2 * ((Finset.univ : Finset (Fin cells.length)).filter fun k =>
      ∃ x ∈ cells[k].2, relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) x < D).card := by
  intro J
  let p : G := γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩
  let r_of (j : ℕ) : ℕ := (j + 1) * (M + 1) - 1
  let Ann (j : ℕ) : Finset (Fin cells.length) := Finset.univ.filter fun k =>
    (∃ x ∈ cells[k].2, (relDist X) p x ≤ r_of j) ∧ (∃ y ∈ cells[k].2, r_of j ≤ (relDist X) p y)
  let Ball : Finset (Fin cells.length) := Finset.univ.filter fun k =>
    ∃ x ∈ cells[k].2, (relDist X) p x < D
  have hr_lt : ∀ j ∈ Finset.range J, r_of j < D := by
    intro j hj
    have hj_lt : j < D / (M + 1) := Finset.mem_range.mp hj
    have hmul : (j + 1) * (M + 1) ≤ D :=
      le_trans (Nat.mul_le_mul_right _ hj_lt) (Nat.div_mul_le_self D (M + 1))
    have hpos : 1 ≤ (j + 1) * (M + 1) := Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos M)
    dsimp only [r_of]; omega
  have hr_ge : ∀ j : ℕ, (j + 1) * M ≤ r_of j := by
    intro j
    dsimp only [r_of]
    have : (j + 1) * (M + 1) = (j + 1) * M + (j + 1) := by ring
    omega
  have hstep : ∀ j ∈ Finset.range J, (j + 1) * M ≤ M * (Ann j).card := by
    intro j hj
    have hlt := hr_lt j hj
    have h1 : 1 ≤ r_of j := by
      have hge := hr_ge j
      have : 1 ≤ (j + 1) * M := Nat.mul_pos (Nat.succ_pos j) (by omega)
      omega
    have hann := annulus_count_bound X M hsurj hγ hlα_len hlα_pref hdecomp hη_bd hη_H hcells
      ht₀_le h1 hlt (by omega) (by omega) hβ_far
    have hcard_eq : ((Finset.univ : Finset (Fin cells.length)).filter fun k =>
        (∃ x ∈ cells[k].2, relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) x ≤ r_of j) ∧
        (∃ y ∈ cells[k].2, r_of j ≤ relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) y)).card =
        (Ann j).card := by
      congr 1; ext k; simp [Ann, p]
    rw [hcard_eq] at hann
    exact le_trans (hr_ge j) hann
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) Ann := by
    intro j₁ _ j₂ _ hne
    change Disjoint (Ann j₁) (Ann j₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Ann, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    obtain ⟨⟨x₁, hx₁, hdx₁⟩, ⟨y₁, hy₁, hdy₁⟩⟩ := hk₁
    obtain ⟨⟨x₂, hx₂, hdx₂⟩, ⟨y₂, hy₂, hdy₂⟩⟩ := hk₂
    have hdiam := (hcells cells[k] (List.getElem_mem _)).2.2.1
    have h12 : (relDist X) y₁ x₂ ≤ M := hdiam y₁ hy₁ x₂ hx₂
    have h21 : (relDist X) y₂ x₁ ≤ M := hdiam y₂ hy₂ x₁ hx₁
    have ht1 : (relDist X) p y₁ ≤ (relDist X) p x₂ + (relDist X) x₂ y₁ := relDist_tri X hsurj p x₂ y₁
    have ht2 : (relDist X) p y₂ ≤ (relDist X) p x₁ + (relDist X) x₁ y₂ := relDist_tri X hsurj p x₁ y₂
    have hs1 : (relDist X) x₂ y₁ = (relDist X) y₁ x₂ := relDist_symm X x₂ y₁
    have hs2 : (relDist X) x₁ y₂ = (relDist X) y₂ x₁ := relDist_symm X x₁ y₂
    dsimp only [r_of] at hdx₁ hdy₁ hdx₂ hdy₂
    have hp1 : 1 ≤ (j₁ + 1) * (M + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hp2 : 1 ≤ (j₂ + 1) * (M + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * (M + 1) + (M + 1) ≤ (j₂ + 1) * (M + 1) := by
        have : j₁ + 2 ≤ j₂ + 1 := by omega
        calc (j₁ + 1) * (M + 1) + (M + 1) = (j₁ + 2) * (M + 1) := by ring
          _ ≤ (j₂ + 1) * (M + 1) := Nat.mul_le_mul_right _ this
      omega
    · have : (j₂ + 1) * (M + 1) + (M + 1) ≤ (j₁ + 1) * (M + 1) := by
        have : j₂ + 2 ≤ j₁ + 1 := by omega
        calc (j₂ + 1) * (M + 1) + (M + 1) = (j₂ + 2) * (M + 1) := by ring
          _ ≤ (j₁ + 1) * (M + 1) := Nat.mul_le_mul_right _ this
      omega
  have hsub : (Finset.range J).biUnion Ann ⊆ Ball := by
    intro k hk
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    simp only [Ann, Finset.mem_filter, Finset.mem_univ, true_and] at hkj
    obtain ⟨⟨x, hx, hdx⟩, _⟩ := hkj
    simp only [Ball, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hx, lt_of_le_of_lt hdx (hr_lt j hj)⟩
  have hsum_card : (Finset.range J).sum (fun j => (Ann j).card) ≤ Ball.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have htri_sum : 2 * (Finset.range J).sum (fun j => j + 1) = J * (J + 1) := by
    induction J with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hsum_ineq : (Finset.range J).sum (fun j => (j + 1) * M) ≤
      M * (Finset.range J).sum (fun j => (Ann j).card) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hstep
  rw [← Finset.sum_mul] at hsum_ineq
  have hmul : 2 * ((Finset.range J).sum (fun j => j + 1) * M) ≤ 2 * (M * Ball.card) :=
    Nat.mul_le_mul_left 2 (le_trans hsum_ineq (Nat.mul_le_mul_left M hsum_card))
  have hleft : 2 * ((Finset.range J).sum (fun j => j + 1) * M) = M * (J * (J + 1)) := by
    rw [← htri_sum]; ring
  rw [hleft] at hmul
  have hright : 2 * (M * Ball.card) = M * (2 * Ball.card) := by ring
  rw [hright] at hmul
  have hres := Nat.le_of_mul_le_mul_left hmul (Nat.lt_of_lt_of_le Nat.zero_lt_one hM1)
  have hbeq : Ball.card = ((Finset.univ : Finset (Fin cells.length)).filter fun k =>
      ∃ x ∈ cells[k].2, relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) x < D).card := by
    congr 1; ext k; simp [Ball, p]
  rw [← hbeq]
  exact hres

/- Part 6: Main triangle hyperbolicity theorem -/

private lemma single_ball_D_bound {G : Type} [Group G]
    {A : Type} (X : A → G) (C M : ℕ) (hM1 : 1 ≤ M)
    (hsurj : Function.Surjective (evalG X))
    (hloop : ∀ (g₀ : G) (l : List ((A) × Bool)), evalG X l = 1 →
      ∃ (cells : List (Cell G)) (η : Chain1 G),
        cells.length ≤ C * l.length ∧
        walkChain X g₀ l = (cells.map Prod.fst).sum + η ∧
        bdry η = 0 ∧ (∀ e ∈ η.support, isHEdge (⊥ : Subgroup G) e) ∧
        ∀ c ∈ cells,
          bdry c.1 = 0 ∧
          c.1.support.card ≤ M ∧
          (∀ x ∈ c.2, ∀ y ∈ c.2, relDist X x y ≤ M) ∧
          (∀ e ∈ c.1.support,
            (∀ x ∈ e, x ∈ c.2) ∧ ∃ x y, e = s(x, y) ∧ relDist X x y ≤ 1))
    {u v : G} {γ : Fin (relDist X u v + 1) → G} (hγ : Geod (relDist X) u v γ)
    {l_β : List ((A) × Bool)} (hβ_end : v * evalG X l_β = u)
    {t₀ D K : ℕ} (ht₀_le : t₀ ≤ relDist X u v)
    (hDt1 : D ≤ t₀) (hDt2 : t₀ + D ≤ relDist X u v)
    (hβ_far : ∀ w ∈ walkVerts X v l_β, D ≤ relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) w)
    (hperim : relDist X u v + l_β.length ≤ K * D) :
    D / (M + 1) ≤ 2 * K * C * (M + 1) := by
  obtain ⟨l_α, hlα_len, hlα_pref⟩ := geod_to_word X hsurj hγ
  have hlα_end : u * evalG X l_α = v := geod_word_end X hγ hlα_len hlα_pref
  have hloop1 : evalG X (l_α ++ l_β) = 1 := by
    rw [evalG_append]
    apply mul_left_cancel (a := u)
    rw [← mul_assoc, hlα_end, hβ_end, mul_one]
  obtain ⟨cells, η, hclen, hdecomp, hη_bd, hη_H, hcells⟩ := hloop u (l_α ++ l_β) hloop1
  have hball := ball_count_bound X M hM1 hsurj hγ hlα_len hlα_pref hdecomp hη_bd hη_H hcells
    ht₀_le hDt1 hDt2 hβ_far
  set J := D / (M + 1)
  have hcard_le : ((Finset.univ : Finset (Fin cells.length)).filter fun k =>
      ∃ x ∈ cells[k].2, relDist X (γ ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩) x < D).card ≤
      cells.length := by
    calc _ ≤ (Finset.univ : Finset (Fin cells.length)).card := Finset.card_filter_le _ _
      _ = cells.length := by simp
  have hlen_tot : (l_α ++ l_β).length ≤ K * D := by
    rw [List.length_append, hlα_len]; exact hperim
  have hD_lt : D < (J + 1) * (M + 1) := by
    have h1 : D < J * (M + 1) + (M + 1) := Nat.lt_div_mul_add (a := D) (b := M + 1) (Nat.succ_pos M)
    have h2 : (J + 1) * (M + 1) = J * (M + 1) + (M + 1) := by ring
    omega
  have h1 : J * (J + 1) ≤ 2 * (C * (K * D)) :=
    le_trans hball (Nat.mul_le_mul_left 2 (le_trans hcard_le (le_trans hclen (Nat.mul_le_mul_left C hlen_tot))))
  have h2 : J * (J + 1) ≤ (2 * K * C * (M + 1)) * (J + 1) := by
    calc J * (J + 1) ≤ 2 * (C * (K * D)) := h1
      _ ≤ 2 * (C * (K * ((J + 1) * (M + 1)))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C (Nat.mul_le_mul_left K hD_lt.le))
      _ = (2 * K * C * (M + 1)) * (J + 1) := by ring
  exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos J)

private lemma narrow_base_triangle_bound {G : Type} [Group G]
    {A : Type} (X : A → G) (C M : ℕ) (hM1 : 1 ≤ M)
    (hsurj : Function.Surjective (evalG X))
    (hloop : ∀ (g₀ : G) (l : List ((A) × Bool)), evalG X l = 1 →
      ∃ (cells : List (Cell G)) (η : Chain1 G),
        cells.length ≤ C * l.length ∧
        walkChain X g₀ l = (cells.map Prod.fst).sum + η ∧
        bdry η = 0 ∧ (∀ e ∈ η.support, isHEdge (⊥ : Subgroup G) e) ∧
        ∀ c ∈ cells,
          bdry c.1 = 0 ∧
          c.1.support.card ≤ M ∧
          (∀ x ∈ c.2, ∀ y ∈ c.2, relDist X x y ≤ M) ∧
          (∀ e ∈ c.1.support,
            (∀ x ∈ e, x ∈ c.2) ∧ ∃ x y, e = s(x, y) ∧ relDist X x y ≤ 1))
    {a b c : G} {γ_ab : Fin (relDist X a b + 1) → G}
    {γ_ac : Fin (relDist X a c + 1) → G} {γ_bc : Fin (relDist X b c + 1) → G}
    (hγ_ab : Geod (relDist X) a b γ_ab)
    (hγ_ac : Geod (relDist X) a c γ_ac)
    (hγ_bc : Geod (relDist X) b c γ_bc)
    {D : ℕ} (hD_pos : 1 ≤ D) (hbase : relDist X a b ≤ 18 * D)
    {q_idx : Fin (relDist X a b + 1)}
    (hq_ac : ∀ j : Fin (relDist X a c + 1), D ≤ relDist X (γ_ab q_idx) (γ_ac j))
    (hq_bc : ∀ j : Fin (relDist X b c + 1), D ≤ relDist X (γ_ab q_idx) (γ_bc j)) :
    D / (M + 1) ≤ 500 * C * (M + 1) := by
  have hq_left : D ≤ q_idx.1 := by
    have h1 := hq_ac 0
    rw [hγ_ac.1] at h1
    have h2 := hγ_ab.2.2 0 q_idx
    have hsym : (relDist X) a (γ_ab q_idx) = (relDist X) (γ_ab q_idx) a := relDist_symm X a (γ_ab q_idx)
    rw [hγ_ab.1, hsym] at h2
    simp only [Fin.val_zero] at h2
    omega
  have hq_right : q_idx.1 + D ≤ (relDist X) a b := by
    have h1 := hq_bc 0
    rw [hγ_bc.1] at h1
    have h2 := hγ_ab.2.2 q_idx (Fin.last _)
    rw [hγ_ab.2.1, Fin.val_last] at h2
    have hle := Nat.le_of_lt_succ q_idx.2
    omega
  let mLen : ℕ := min ((relDist X) a c) ((relDist X) b c)
  by_cases hm_small : mLen < 40 * D
  · obtain ⟨l_bc, hlbc_len, hlbc_pref⟩ := geod_to_word X hsurj hγ_bc
    obtain ⟨l_ac, hlac_len, hlac_pref⟩ := geod_to_word X hsurj hγ_ac
    let l_β := l_bc ++ invWord l_ac
    have hlbc_end : b * evalG X l_bc = c := geod_word_end X hγ_bc hlbc_len hlbc_pref
    have hlac_end : a * evalG X l_ac = c := geod_word_end X hγ_ac hlac_len hlac_pref
    have hβ_end : b * evalG X l_β = a := by
      dsimp only [l_β]
      rw [evalG_append, ← mul_assoc, hlbc_end, evalG_invWord, ← hlac_end, mul_inv_cancel_right]
    have hβ_far : ∀ w ∈ walkVerts X b l_β, D ≤ (relDist X) (γ_ab q_idx) w := by
      intro w hw
      rw [walkVerts_append_subset, hlbc_end] at hw
      rcases hw with h1 | h2
      · obtain ⟨j, rfl⟩ := (geod_word_verts X hlbc_len hlbc_pref w).mp h1
        exact hq_bc j
      · have hw_ac : w ∈ walkVerts X a l_ac := walkVerts_invWord X a l_ac w (hlac_end ▸ h2)
        obtain ⟨j, rfl⟩ := (geod_word_verts X hlac_len hlac_pref w).mp hw_ac
        exact hq_ac j
    have htri_diff1 : (relDist X) a c ≤ (relDist X) a b + (relDist X) b c := relDist_tri X hsurj a b c
    have htri_diff2 : (relDist X) b c ≤ (relDist X) b a + (relDist X) a c := relDist_tri X hsurj b a c
    have hsym_ab : (relDist X) b a = (relDist X) a b := relDist_symm X b a
    have hperim : (relDist X) a b + l_β.length ≤ 116 * D := by
      dsimp only [l_β, mLen] at hm_small ⊢
      rw [List.length_append, invWord_length, hlbc_len, hlac_len]
      omega
    have hbd := single_ball_D_bound X C M hM1 hsurj hloop hγ_ab hβ_end
      (Nat.le_of_lt_succ q_idx.2) hq_left hq_right hβ_far hperim
    exact le_trans hbd (by nlinarith)
  · push Not at hm_small
    have hm_close : (relDist X) (γ_ac ⟨mLen, by dsimp only [mLen]; omega⟩)
        (γ_bc ⟨mLen, by dsimp only [mLen]; omega⟩) ≤ 20 * D := by
      have htri1 : (relDist X) a c ≤ (relDist X) a b + (relDist X) b c := relDist_tri X hsurj a b c
      have htri2 : (relDist X) b c ≤ (relDist X) b a + (relDist X) a c := relDist_tri X hsurj b a c
      have hsym_ab : (relDist X) b a = (relDist X) a b := relDist_symm X b a
      rcases le_total ((relDist X) a c) ((relDist X) b c) with hle | hge
      · have hm : mLen = (relDist X) a c := Nat.min_eq_left hle
        have hac_c : γ_ac ⟨mLen, by dsimp only [mLen]; omega⟩ = c := by
          have : (⟨mLen, by dsimp only [mLen]; omega⟩ : Fin ((relDist X) a c + 1)) = Fin.last _ :=
            Fin.ext hm
          rw [this, hγ_ac.2.1]
        have hsym_c : (relDist X) c (γ_bc ⟨mLen, by dsimp only [mLen]; omega⟩) =
            (relDist X) (γ_bc ⟨mLen, by dsimp only [mLen]; omega⟩) c := relDist_symm X _ _
        rw [hac_c, hsym_c]
        have hbc_c := hγ_bc.2.2 ⟨mLen, by dsimp only [mLen]; omega⟩ (Fin.last _)
        rw [hγ_bc.2.1, Fin.val_mk, Fin.val_last] at hbc_c
        omega
      · have hm : mLen = (relDist X) b c := Nat.min_eq_right hge
        have hbc_c : γ_bc ⟨mLen, by dsimp only [mLen]; omega⟩ = c := by
          have : (⟨mLen, by dsimp only [mLen]; omega⟩ : Fin ((relDist X) b c + 1)) = Fin.last _ :=
            Fin.ext hm
          rw [this, hγ_bc.2.1]
        rw [hbc_c]
        have hac_c := hγ_ac.2.2 ⟨mLen, by dsimp only [mLen]; omega⟩ (Fin.last _)
        rw [hγ_ac.2.1, Fin.val_mk, Fin.val_last] at hac_c
        omega
    let P_T : ℕ → Prop := fun t =>
      ∃ ht : t ≤ mLen, 40 * D ≤ t ∧
        (relDist X) (γ_ac ⟨t, by dsimp only [mLen] at ht; omega⟩)
          (γ_bc ⟨t, by dsimp only [mLen] at ht; omega⟩) ≤ 20 * D
    have hP_ex : ∃ t, P_T t := ⟨mLen, le_refl _, hm_small, hm_close⟩
    let T : ℕ := Nat.find hP_ex
    obtain ⟨hT_le, hT_ge, hT_close⟩ := Nat.find_spec hP_ex
    have hT_min : ∀ (t : ℕ) (_ : 40 * D ≤ t) (ht : t < T),
        20 * D < (relDist X) (γ_ac ⟨t, by dsimp only [T, mLen] at ht hT_le ⊢; omega⟩)
          (γ_bc ⟨t, by dsimp only [T, mLen] at ht hT_le ⊢; omega⟩) := by
      intro t ht1 ht2
      by_contra hle
      push Not at hle
      exact Nat.find_min hP_ex ht2 ⟨le_trans ht2.le hT_le, ht1, hle⟩
    let aT : G := γ_ac ⟨T, by dsimp only [mLen] at hT_le; omega⟩
    let bT : G := γ_bc ⟨T, by dsimp only [mLen] at hT_le; omega⟩
    obtain ⟨γ_top, hγ_top⟩ := relDist_exists_geod X hsurj bT aT
    have htop_len : (relDist X) bT aT ≤ 20 * D := by
      have hsym : (relDist X) bT aT = (relDist X) aT bT := relDist_symm X bT aT
      rw [hsym]; exact hT_close
    have hd_a_aT : (relDist X) a aT = T := by
      have h := hγ_ac.2.2 0 ⟨T, by dsimp only [mLen] at hT_le; omega⟩
      rw [hγ_ac.1, Fin.val_zero, Fin.val_mk] at h; simpa using h
    have hd_b_bT : (relDist X) b bT = T := by
      have h := hγ_bc.2.2 0 ⟨T, by dsimp only [mLen] at hT_le; omega⟩
      rw [hγ_bc.1, Fin.val_zero, Fin.val_mk] at h; simpa using h
    let γ_acT : Fin ((relDist X) a aT + 1) → G := fun i =>
      γ_ac ⟨i.1, by have := i.2; dsimp only [mLen] at hT_le; omega⟩
    have hγ_acT : Geod (relDist X) a aT γ_acT := by
      refine ⟨hγ_ac.1, ?_, fun i j => hγ_ac.2.2 _ _⟩
      dsimp only [γ_acT, aT]; congr 1; apply Fin.ext; rw [Fin.val_last, hd_a_aT]
    let γ_bcT : Fin ((relDist X) b bT + 1) → G := fun i =>
      γ_bc ⟨i.1, by have := i.2; dsimp only [mLen] at hT_le; omega⟩
    have hγ_bcT : Geod (relDist X) b bT γ_bcT := by
      refine ⟨hγ_bc.1, ?_, fun i j => hγ_bc.2.2 _ _⟩
      dsimp only [γ_bcT, bT]; congr 1; apply Fin.ext; rw [Fin.val_last, hd_b_bT]
    obtain ⟨l_bcT, hlbcT_len, hlbcT_pref⟩ := geod_to_word X hsurj hγ_bcT
    obtain ⟨l_top, hltop_len, hltop_pref⟩ := geod_to_word X hsurj hγ_top
    obtain ⟨l_acT, hlacT_len, hlacT_pref⟩ := geod_to_word X hsurj hγ_acT
    have hlbcT_end : b * evalG X l_bcT = bT := geod_word_end X hγ_bcT hlbcT_len hlbcT_pref
    have hltop_end : bT * evalG X l_top = aT := geod_word_end X hγ_top hltop_len hltop_pref
    have hlacT_end : a * evalG X l_acT = aT := geod_word_end X hγ_acT hlacT_len hlacT_pref
    by_cases hT_small : T < 84 * D
    · let l_β := l_bcT ++ l_top ++ invWord l_acT
      have hβ_end : b * evalG X l_β = a := by
        dsimp only [l_β]
        rw [evalG_append, evalG_append, ← mul_assoc, ← mul_assoc, hlbcT_end, hltop_end,
          evalG_invWord, ← hlacT_end, mul_inv_cancel_right]
      have hβ_far : ∀ w ∈ walkVerts X b l_β, D ≤ (relDist X) (γ_ab q_idx) w := by
        intro w hw
        dsimp only [l_β] at hw
        rw [walkVerts_append_subset, walkVerts_append_subset, hlbcT_end, evalG_append,
          ← mul_assoc, hlbcT_end, hltop_end] at hw
        rcases hw with (h1 | h2) | h3
        · obtain ⟨j, rfl⟩ := (geod_word_verts X hlbcT_len hlbcT_pref w).mp h1
          exact hq_bc _
        · obtain ⟨j, rfl⟩ := (geod_word_verts X hltop_len hltop_pref w).mp h2
          have h1 : (relDist X) (γ_top j) aT ≤ 20 * D := by
            have h := hγ_top.2.2 j (Fin.last _)
            rw [hγ_top.2.1, Fin.val_last] at h
            have hj := Nat.le_of_lt_succ j.2
            omega
          have h2 : (relDist X) a (γ_ab q_idx) ≤ 18 * D := by
            have h := hγ_ab.2.2 0 q_idx
            rw [hγ_ab.1, Fin.val_zero] at h
            have hq := Nat.le_of_lt_succ q_idx.2
            omega
          have ht1 : (relDist X) a aT ≤ (relDist X) a (γ_ab q_idx) + (relDist X) (γ_ab q_idx) aT :=
            relDist_tri X hsurj a (γ_ab q_idx) aT
          have ht2 : (relDist X) (γ_ab q_idx) aT ≤ (relDist X) (γ_ab q_idx) (γ_top j) + (relDist X) (γ_top j) aT :=
            relDist_tri X hsurj (γ_ab q_idx) (γ_top j) aT
          omega
        · have hw_ac : w ∈ walkVerts X a l_acT := walkVerts_invWord X a l_acT w (hlacT_end ▸ h3)
          obtain ⟨j, rfl⟩ := (geod_word_verts X hlacT_len hlacT_pref w).mp hw_ac
          exact hq_ac _
      have hperim : (relDist X) a b + l_β.length ≤ 206 * D := by
        dsimp only [l_β]
        rw [List.length_append, List.length_append, invWord_length,
          hlbcT_len, hltop_len, hlacT_len]
        change (relDist X) a b + ((relDist X) b bT + (relDist X) bT aT + (relDist X) a aT) ≤ 206 * D
        omega
      have hbd := single_ball_D_bound X C M hM1 hsurj hloop hγ_ab hβ_end
        (Nat.le_of_lt_succ q_idx.2) hq_left hq_right hβ_far hperim
      exact le_trans hbd (by nlinarith)
    · push Not at hT_small
      obtain ⟨l_ab, hlab_len, hlab_pref⟩ := geod_to_word X hsurj hγ_ab
      have hlab_end : a * evalG X l_ab = b := geod_word_end X hγ_ab hlab_len hlab_pref
      let l_β := invWord l_top ++ invWord l_bcT ++ invWord l_ab
      have hβ_end : aT * evalG X l_β = a := by
        dsimp only [l_β]
        rw [evalG_append, evalG_append, evalG_invWord, evalG_invWord, evalG_invWord,
          ← mul_assoc, ← mul_assoc, ← hltop_end, mul_inv_cancel_right,
          ← hlbcT_end, mul_inv_cancel_right, ← hlab_end, mul_inv_cancel_right]
      have hloop1 : evalG X (l_acT ++ l_β) = 1 := by
        rw [evalG_append]
        apply mul_left_cancel (a := a)
        rw [← mul_assoc, hlacT_end, hβ_end, mul_one]
      obtain ⟨cells, η, hclen, hdecomp, hη_bd, hη_H, hcells⟩ := hloop a (l_acT ++ l_β) hloop1
      have hfar_t : ∀ (t : ℕ) (ht1 : 40 * D ≤ t) (ht2 : t + 22 * D ≤ T),
          ∀ w ∈ walkVerts X aT l_β, D ≤ (relDist X) (γ_acT ⟨t, by omega⟩) w := by
        intro t ht1 ht2 w hw
        dsimp only [l_β] at hw
        have hstep1 : aT * evalG X (invWord l_top) = bT := by
          rw [evalG_invWord, ← hltop_end, mul_inv_cancel_right]
        have hstep2 : bT * evalG X (invWord l_bcT) = b := by
          rw [evalG_invWord, ← hlbcT_end, mul_inv_cancel_right]
        rw [walkVerts_append_subset, walkVerts_append_subset, hstep1, evalG_append,
          ← mul_assoc, hstep1, hstep2] at hw
        rcases hw with (h1 | h2) | h3
        · have hw_top : w ∈ walkVerts X bT l_top := walkVerts_invWord X bT l_top w (hltop_end ▸ h1)
          obtain ⟨j, rfl⟩ := (geod_word_verts X hltop_len hltop_pref w).mp hw_top
          have hja : (relDist X) (γ_top j) aT ≤ 20 * D := by
            have h := hγ_top.2.2 j (Fin.last _); rw [hγ_top.2.1, Fin.val_last] at h
            have hj := Nat.le_of_lt_succ j.2; omega
          have hta : (relDist X) (γ_acT ⟨t, by omega⟩) aT = T - t := by
            have h := hγ_acT.2.2 ⟨t, by omega⟩ (Fin.last _)
            rw [hγ_acT.2.1, Fin.val_mk, Fin.val_last] at h; omega
          have htri : (relDist X) (γ_acT ⟨t, by omega⟩) aT ≤ (relDist X) (γ_acT ⟨t, by omega⟩) (γ_top j) + (relDist X) (γ_top j) aT :=
            relDist_tri X hsurj (γ_acT ⟨t, by omega⟩) (γ_top j) aT
          omega
        · have hw_bc : w ∈ walkVerts X b l_bcT := walkVerts_invWord X b l_bcT w (hlbcT_end ▸ h2)
          obtain ⟨j, rfl⟩ := (geod_word_verts X hlbcT_len hlbcT_pref w).mp hw_bc
          have hmin := hT_min t ht1 (by omega)
          have hda_t : (relDist X) a (γ_acT ⟨t, by omega⟩) = t := by
            have h := hγ_acT.2.2 0 ⟨t, by omega⟩
            rw [hγ_acT.1, Fin.val_zero, Fin.val_mk] at h; simpa using h
          have hdb_j : (relDist X) b (γ_bcT j) = j.1 := by
            have h := hγ_bcT.2.2 0 j
            rw [hγ_bcT.1, Fin.val_zero] at h; simpa using h
          have hdj_t : (relDist X) (γ_bcT j) (γ_bc ⟨t, by dsimp only [mLen] at hT_le; omega⟩) =
              Int.natAbs ((j.1 : ℤ) - (t : ℤ)) := by
            have h := hγ_bc.2.2 ⟨j.1, by have := j.2; dsimp only [mLen] at hT_le; omega⟩
              ⟨t, by dsimp only [mLen] at hT_le; omega⟩
            simpa [γ_bcT] using h
          have ht1' : (relDist X) a (γ_bcT j) ≤ (relDist X) a b + (relDist X) b (γ_bcT j) := relDist_tri X hsurj a b (γ_bcT j)
          have ht2' : (relDist X) a (γ_acT ⟨t, by omega⟩) ≤ (relDist X) a (γ_bcT j) + (relDist X) (γ_bcT j) (γ_acT ⟨t, by omega⟩) :=
            relDist_tri X hsurj a (γ_bcT j) (γ_acT ⟨t, by omega⟩)
          have ht3' : (relDist X) b (γ_acT ⟨t, by omega⟩) ≤ (relDist X) b a + (relDist X) a (γ_acT ⟨t, by omega⟩) :=
            relDist_tri X hsurj b a (γ_acT ⟨t, by omega⟩)
          have ht4' : (relDist X) b (γ_bcT j) ≤ (relDist X) b (γ_acT ⟨t, by omega⟩) + (relDist X) (γ_acT ⟨t, by omega⟩) (γ_bcT j) :=
            relDist_tri X hsurj b (γ_acT ⟨t, by omega⟩) (γ_bcT j)
          have ht5' : (relDist X) (γ_acT ⟨t, by omega⟩) (γ_bc ⟨t, by dsimp only [mLen] at hT_le; omega⟩) ≤
              (relDist X) (γ_acT ⟨t, by omega⟩) (γ_bcT j) +
                (relDist X) (γ_bcT j) (γ_bc ⟨t, by dsimp only [mLen] at hT_le; omega⟩) :=
            relDist_tri X hsurj (γ_acT ⟨t, by omega⟩) (γ_bcT j)
              (γ_bc ⟨t, by dsimp only [mLen] at hT_le; omega⟩)
          have hsym_ba : (relDist X) b a = (relDist X) a b := relDist_symm X b a
          have hsym_jt : (relDist X) (γ_bcT j) (γ_acT ⟨t, by omega⟩) = (relDist X) (γ_acT ⟨t, by omega⟩) (γ_bcT j) :=
            relDist_symm X _ _
          change (relDist X) (γ_acT ⟨t, by omega⟩) (γ_bc ⟨t, _⟩) > 20 * D at hmin
          omega
        · have hw_ab : w ∈ walkVerts X a l_ab := walkVerts_invWord X a l_ab w (hlab_end ▸ h3)
          obtain ⟨j, rfl⟩ := (geod_word_verts X hlab_len hlab_pref w).mp hw_ab
          have hda_j : (relDist X) a (γ_ab j) ≤ 18 * D := by
            have h := hγ_ab.2.2 0 j; rw [hγ_ab.1, Fin.val_zero] at h
            have hj := Nat.le_of_lt_succ j.2; omega
          have hda_t : (relDist X) a (γ_acT ⟨t, by omega⟩) = t := by
            have h := hγ_acT.2.2 0 ⟨t, by omega⟩
            rw [hγ_acT.1, Fin.val_zero, Fin.val_mk] at h; simpa using h
          have htri : (relDist X) a (γ_acT ⟨t, by omega⟩) ≤ (relDist X) a (γ_ab j) + (relDist X) (γ_ab j) (γ_acT ⟨t, by omega⟩) :=
            relDist_tri X hsurj a (γ_ab j) (γ_acT ⟨t, by omega⟩)
          have hsym_jt : (relDist X) (γ_ab j) (γ_acT ⟨t, by omega⟩) = (relDist X) (γ_acT ⟨t, by omega⟩) (γ_ab j) :=
            relDist_symm X _ _
          omega
      let step : ℕ := 2 * D + M + 1
      let B : ℕ := (T - 62 * D) / step + 1
      let tOf (i : ℕ) : ℕ := 40 * D + i * step
      have htOf_le : ∀ i ∈ Finset.range B, tOf i + 22 * D ≤ T := by
        intro i hi
        have hi_lt : i < B := Finset.mem_range.mp hi
        have hi_le : i ≤ (T - 62 * D) / step := Nat.lt_succ_iff.mp hi_lt
        have hmul : i * step ≤ T - 62 * D :=
          le_trans (Nat.mul_le_mul_right step hi_le) (Nat.div_mul_le_self _ _)
        dsimp only [tOf]; omega
      let BallOf (i : ℕ) : Finset (Fin cells.length) := Finset.univ.filter fun k =>
        ∃ x ∈ cells[k].2, (relDist X) (γ_acT ⟨min (tOf i) ((relDist X) a aT), by omega⟩) x < D
      set J := D / (M + 1)
      have hball_i : ∀ i ∈ Finset.range B, J * (J + 1) ≤ 2 * (BallOf i).card := by
        intro i hi
        have ht2 := htOf_le i hi
        have hmin : min (tOf i) ((relDist X) a aT) = tOf i := Nat.min_eq_left (by omega)
        have hbd := ball_count_bound X M hM1 hsurj hγ_acT hlacT_len hlacT_pref hdecomp
          hη_bd hη_H hcells (t₀ := tOf i) (D := D) (by omega) (by dsimp only [tOf]; omega)
          (by omega) (hfar_t (tOf i) (by dsimp only [tOf]; omega) ht2)
        dsimp only at hbd
        have heq : (BallOf i).card = ((Finset.univ : Finset (Fin cells.length)).filter (fun k =>
            ∃ x ∈ cells[k].2, relDist X (γ_acT ⟨tOf i, by omega⟩) x < D)).card := by
          congr 1; ext k; simp [BallOf, hmin]
        rw [heq]; exact hbd
      have hdisj : Set.PairwiseDisjoint (Finset.range B : Set ℕ) BallOf := by
        intro i₁ hi₁ i₂ hi₂ hne
        change Disjoint (BallOf i₁) (BallOf i₂)
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        simp only [BallOf, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        obtain ⟨x₁, hx₁, hdx₁⟩ := hk₁
        obtain ⟨x₂, hx₂, hdx₂⟩ := hk₂
        have hm1 : min (tOf i₁) ((relDist X) a aT) = tOf i₁ := Nat.min_eq_left (by have := htOf_le i₁ hi₁; omega)
        have hm2 : min (tOf i₂) ((relDist X) a aT) = tOf i₂ := Nat.min_eq_left (by have := htOf_le i₂ hi₂; omega)
        have hdiam : (relDist X) x₁ x₂ ≤ M := (hcells cells[k] (List.getElem_mem _)).2.2.1 x₁ hx₁ x₂ hx₂
        have hd_centers : (relDist X) (γ_acT ⟨min (tOf i₁) ((relDist X) a aT), by omega⟩)
            (γ_acT ⟨min (tOf i₂) ((relDist X) a aT), by omega⟩) =
            Int.natAbs ((tOf i₁ : ℤ) - (tOf i₂ : ℤ)) := by
          have h := hγ_acT.2.2 ⟨min (tOf i₁) ((relDist X) a aT), by omega⟩ ⟨min (tOf i₂) ((relDist X) a aT), by omega⟩
          simpa [hm1, hm2] using h
        have ht1 : (relDist X) (γ_acT ⟨min (tOf i₁) ((relDist X) a aT), by omega⟩)
            (γ_acT ⟨min (tOf i₂) ((relDist X) a aT), by omega⟩) ≤
            (relDist X) (γ_acT ⟨min (tOf i₁) ((relDist X) a aT), by omega⟩) x₁ +
              (relDist X) x₁ (γ_acT ⟨min (tOf i₂) ((relDist X) a aT), by omega⟩) :=
          relDist_tri X hsurj _ x₁ _
        have ht2 : (relDist X) x₁ (γ_acT ⟨min (tOf i₂) ((relDist X) a aT), by omega⟩) ≤
            (relDist X) x₁ x₂ + (relDist X) x₂ (γ_acT ⟨min (tOf i₂) ((relDist X) a aT), by omega⟩) :=
          relDist_tri X hsurj x₁ x₂ _
        have hsym2 : (relDist X) x₂ (γ_acT ⟨min (tOf i₂) ((relDist X) a aT), by omega⟩) =
            (relDist X) (γ_acT ⟨min (tOf i₂) ((relDist X) a aT), by omega⟩) x₂ := relDist_symm X _ _
        have hdiff_ge : 2 * D + M + 1 ≤ Int.natAbs ((tOf i₁ : ℤ) - (tOf i₂ : ℤ)) := by
          dsimp only [tOf, step]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmul : i₁ * (2 * D + M + 1) + (2 * D + M + 1) ≤ i₂ * (2 * D + M + 1) := by
              calc i₁ * (2 * D + M + 1) + (2 * D + M + 1) = (i₁ + 1) * (2 * D + M + 1) := by ring
                _ ≤ i₂ * (2 * D + M + 1) := Nat.mul_le_mul_right _ hlt
            omega
          · have hmul : i₂ * (2 * D + M + 1) + (2 * D + M + 1) ≤ i₁ * (2 * D + M + 1) := by
              calc i₂ * (2 * D + M + 1) + (2 * D + M + 1) = (i₂ + 1) * (2 * D + M + 1) := by ring
                _ ≤ i₁ * (2 * D + M + 1) := Nat.mul_le_mul_right _ hgt
            omega
        omega
      have htot_cards : (Finset.range B).sum (fun i => (BallOf i).card) ≤ cells.length := by
        rw [← Finset.card_biUnion hdisj]
        calc ((Finset.range B).biUnion BallOf).card ≤ (Finset.univ : Finset (Fin cells.length)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = cells.length := by simp
      have hsum_balls : B * (J * (J + 1)) ≤ 2 * cells.length := by
        calc B * (J * (J + 1)) = (Finset.range B).sum (fun _ => J * (J + 1)) := by simp
          _ ≤ (Finset.range B).sum (fun i => 2 * (BallOf i).card) := Finset.sum_le_sum hball_i
          _ = 2 * (Finset.range B).sum (fun i => (BallOf i).card) := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * cells.length := Nat.mul_le_mul_left 2 htot_cards
      have hperim_T : (l_acT ++ l_β).length ≤ 3 * T := by
        dsimp only [l_β]
        rw [List.length_append, List.length_append, List.length_append,
          invWord_length, invWord_length, invWord_length,
          hlacT_len, hltop_len, hlbcT_len, hlab_len]
        change (relDist X) a aT + ((relDist X) bT aT + (relDist X) b bT + (relDist X) a b) ≤ 3 * T
        omega
      have hT_le_B : T ≤ 4 * (B * step) := by
        have h1 : T - 62 * D < B * step := by
          have := Nat.lt_div_mul_add (a := T - 62 * D) (b := step) (by dsimp only [step]; omega)
          have : B * step = ((T - 62 * D) / step) * step + step := by dsimp only [B]; ring
          omega
        omega
      have hD_lt : D < (J + 1) * (M + 1) := by
        have h1 : D < J * (M + 1) + (M + 1) := Nat.lt_div_mul_add (a := D) (b := M + 1) (Nat.succ_pos M)
        have h2 : (J + 1) * (M + 1) = J * (M + 1) + (M + 1) := by ring
        omega
      have hstep_le : step ≤ 3 * ((J + 1) * (M + 1)) := by
        dsimp only [step]
        have : M + 1 ≤ (J + 1) * (M + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos J)
        omega
      have hB_pos : 0 < B := Nat.succ_pos _
      have hineq : B * (J * (J + 1)) ≤ B * (72 * C * (M + 1) * (J + 1)) := by
        calc B * (J * (J + 1)) ≤ 2 * cells.length := hsum_balls
          _ ≤ 2 * (C * (l_acT ++ l_β).length) := Nat.mul_le_mul_left 2 hclen
          _ ≤ 2 * (C * (3 * T)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C hperim_T)
          _ ≤ 2 * (C * (3 * (4 * (B * step)))) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C (Nat.mul_le_mul_left 3 hT_le_B))
          _ ≤ 2 * (C * (3 * (4 * (B * (3 * ((J + 1) * (M + 1))))))) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C (Nat.mul_le_mul_left 3
                (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left B hstep_le))))
          _ = B * (72 * C * (M + 1) * (J + 1)) := by ring
      have hcancelB := Nat.le_of_mul_le_mul_left hineq hB_pos
      have hcancelJ := Nat.le_of_mul_le_mul_right hcancelB (Nat.succ_pos J)
      exact le_trans hcancelJ (by nlinarith)


set_option maxHeartbeats 4000000 in
theorem thin_of_filling : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro A G inst X hsurj hfill
  obtain ⟨C, M, hM1, hfill⟩ := hfill
  have hloop : ∀ (g₀ : G) (l : List (A × Bool)), evalG X l = 1 →
      ∃ (cells : List (Cell G)) (η : Chain1 G), cells.length ≤ C * l.length ∧
        walkChain X g₀ l = (cells.map Prod.fst).sum + η ∧
        bdry η = 0 ∧ (∀ e ∈ η.support, isHEdge (⊥ : Subgroup G) e) ∧
        ∀ c ∈ cells,
          bdry c.1 = 0 ∧
          c.1.support.card ≤ M ∧
          (∀ u ∈ c.2, ∀ v ∈ c.2, relDist X u v ≤ M) ∧
          (∀ e ∈ c.1.support,
            (∀ u ∈ e, u ∈ c.2) ∧ ∃ u v, e = s(u, v) ∧ relDist X u v ≤ 1) := by
    intro g₀ l hl
    obtain ⟨cells, hcount, hsum, hcells⟩ := hfill g₀ l hl
    exact ⟨cells, 0, hcount, by simpa using hsum, bdry_zero, by simp, hcells⟩
  let δ₀ : ℕ := 2 * ((500 * C * (M + 1) + 1) * (M + 1)) + 1
  refine ⟨δ₀, ?_⟩
  intro a b c γ_ab γ_ac γ_bc hγ_ab hγ_ac hγ_bc i₀
  let distAC (x : G) : ℕ :=
    (Finset.univ.image fun j : Fin ((relDist X) a c + 1) => (relDist X) x (γ_ac j)).min'
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
  let distBC (x : G) : ℕ :=
    (Finset.univ.image fun j : Fin ((relDist X) b c + 1) => (relDist X) x (γ_bc j)).min'
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
  let distSide (x : G) : ℕ := min (distAC x) (distBC x)
  have hdistAC_ex : ∀ x, ∃ j : Fin ((relDist X) a c + 1), (relDist X) x (γ_ac j) = distAC x := by
    intro x
    have hmem := Finset.min'_mem (Finset.univ.image fun j : Fin ((relDist X) a c + 1) => (relDist X) x (γ_ac j))
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, hj⟩
  have hdistBC_ex : ∀ x, ∃ j : Fin ((relDist X) b c + 1), (relDist X) x (γ_bc j) = distBC x := by
    intro x
    have hmem := Finset.min'_mem (Finset.univ.image fun j : Fin ((relDist X) b c + 1) => (relDist X) x (γ_bc j))
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, hj⟩
  have hdistAC_le : ∀ x (j : Fin ((relDist X) a c + 1)), distAC x ≤ (relDist X) x (γ_ac j) := by
    intro x j
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hdistBC_le : ∀ x (j : Fin ((relDist X) b c + 1)), distBC x ≤ (relDist X) x (γ_bc j) := by
    intro x j
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  let S_ab : Finset ℕ := Finset.univ.image fun i : Fin ((relDist X) a b + 1) => distSide (γ_ab i)
  let D : ℕ := S_ab.max' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hD_ge : ∀ i : Fin ((relDist X) a b + 1), distSide (γ_ab i) ≤ D := fun i =>
    Finset.le_max' S_ab _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨t_idx, _, ht_eq⟩ := Finset.mem_image.mp
    (Finset.max'_mem S_ab (Finset.image_nonempty.mpr Finset.univ_nonempty))
  suffices hD_le : D ≤ δ₀ by
    have hi := le_trans (hD_ge i₀) hD_le
    dsimp only [distSide] at hi
    rcases le_total (distAC (γ_ab i₀)) (distBC (γ_ab i₀)) with hle | hge
    · left
      rw [min_eq_left hle] at hi
      obtain ⟨j, hj⟩ := hdistAC_ex (γ_ab i₀)
      exact ⟨j, by omega⟩
    · right
      rw [min_eq_right hge] at hi
      obtain ⟨j, hj⟩ := hdistBC_ex (γ_ab i₀)
      exact ⟨j, by omega⟩
  by_cases hD_small : D ≤ 1
  · dsimp only [δ₀]; omega
  have hD2 : 2 ≤ D := by omega
  let p : G := γ_ab t_idx
  have hp_ac : ∀ j : Fin ((relDist X) a c + 1), D ≤ (relDist X) p (γ_ac j) := by
    intro j
    have h1 : D ≤ distAC p := by
      have hD : distSide p = D := ht_eq
      rw [← hD]; exact min_le_left _ _
    exact le_trans h1 (hdistAC_le p j)
  have hp_bc : ∀ j : Fin ((relDist X) b c + 1), D ≤ (relDist X) p (γ_bc j) := by
    intro j
    have h1 : D ≤ distBC p := by
      have hD : distSide p = D := ht_eq
      rw [← hD]; exact min_le_right _ _
    exact le_trans h1 (hdistBC_le p j)
  have ht_left : D ≤ t_idx.1 := by
    have h1 := hp_ac 0; rw [hγ_ac.1] at h1
    have h2 := hγ_ab.2.2 0 t_idx
    have hsym : (relDist X) a p = (relDist X) p a := relDist_symm X a p
    rw [hγ_ab.1, Fin.val_zero] at h2
    dsimp only [p] at h1 hsym
    omega
  have ht_right : t_idx.1 + D ≤ (relDist X) a b := by
    have h1 := hp_bc 0; rw [hγ_bc.1] at h1
    have h2 := hγ_ab.2.2 t_idx (Fin.last _)
    rw [hγ_ab.2.1, Fin.val_last] at h2
    have hle := Nat.le_of_lt_succ t_idx.2
    dsimp only [p] at h1
    omega
  let ix : ℕ := t_idx.1 - min t_idx.1 (2 * D)
  let iy : ℕ := t_idx.1 + min ((relDist X) a b - t_idx.1) (2 * D)
  have hix_le : ix ≤ t_idx.1 := Nat.sub_le _ _
  have hiy_le : iy ≤ (relDist X) a b := by dsimp only [iy]; omega
  let x : G := γ_ab ⟨ix, by omega⟩
  let y : G := γ_ab ⟨iy, by omega⟩
  have hxy_d : (relDist X) x y = iy - ix := by
    have h := hγ_ab.2.2 ⟨ix, by omega⟩ ⟨iy, by omega⟩
    simp only [Fin.val_mk] at h; dsimp only [x, y]; omega
  have hxy_le : (relDist X) x y ≤ 4 * D := by dsimp only [ix, iy] at hxy_d ⊢; omega
  let γ_xy : Fin ((relDist X) x y + 1) → G := fun k => γ_ab ⟨ix + k.1, by have := k.2; omega⟩
  have hγ_xy : Geod (relDist X) x y γ_xy := by
    refine ⟨by simp [γ_xy, x], ?_, fun i j => ?_⟩
    · dsimp only [γ_xy, y]; congr 1; apply Fin.ext
      change ix + (Fin.last (relDist X x y)).1 = iy
      rw [Fin.val_last, hxy_d]; omega
    · change relDist X (γ_ab ⟨ix + i.1, _⟩) (γ_ab ⟨ix + j.1, _⟩) = _
      rw [hγ_ab.2.2]; simp
  have hp_on_xy : γ_xy ⟨t_idx.1 - ix, by omega⟩ = p := by
    dsimp only [γ_xy, p]; congr 1; apply Fin.ext; simp; omega
  have hex_x' : ∃ (onAC : Bool) (x' : G),
      ((onAC = true ∧ ∃ j : Fin ((relDist X) a c + 1), x' = γ_ac j) ∨
       (onAC = false ∧ ∃ j : Fin ((relDist X) b c + 1), x' = γ_bc j)) ∧
      (relDist X) x x' ≤ D ∧
      ∃ γ_xx', Geod (relDist X) x x' γ_xx' ∧ ∀ k, D ≤ (relDist X) p (γ_xx' k) := by
    by_cases hshort : t_idx.1 < 2 * D
    · have hxa : x = a := by
        dsimp only [x, ix]
        have h0 : (⟨t_idx.1 - min t_idx.1 (2 * D), by omega⟩ : Fin ((relDist X) a b + 1)) = 0 :=
          Fin.ext (by simp; omega)
        rw [h0, hγ_ab.1]
      obtain ⟨γ_xx', hγ_xx'⟩ := relDist_exists_geod X hsurj x a
      have h0 : (relDist X) x a = 0 := by rw [hxa]; exact relDist_self X a
      refine ⟨true, a, Or.inl ⟨rfl, 0, hγ_ac.1.symm⟩, by omega,
        γ_xx', hγ_xx', fun k => ?_⟩
      have hk0 : k = 0 := Fin.ext (by have := k.2; omega)
      rw [hk0, hγ_xx'.1, hxa, ← hγ_ac.1]
      exact hp_ac 0
    · push Not at hshort
      have hpx : (relDist X) p x = 2 * D := by
        have h := hγ_ab.2.2 ⟨ix, by omega⟩ t_idx
        have hsym : (relDist X) x p = (relDist X) p x := relDist_symm X x p
        simp only [Fin.val_mk] at h
        dsimp only [x, p, ix] at h hsym ⊢; omega
      have hx_le := hD_ge ⟨ix, by omega⟩
      dsimp only [distSide] at hx_le
      rcases le_total (distAC x) (distBC x) with hle | hge
      · rw [min_eq_left hle] at hx_le
        obtain ⟨j, hj⟩ := hdistAC_ex x
        have hdx : (relDist X) x (γ_ac j) ≤ D := by dsimp only [x] at *; omega
        obtain ⟨γ_xx', hγ_xx'⟩ := relDist_exists_geod X hsurj x (γ_ac j)
        refine ⟨true, γ_ac j, Or.inl ⟨rfl, j, rfl⟩, hdx, γ_xx', hγ_xx', fun k => ?_⟩
        have hxk : (relDist X) x (γ_xx' k) ≤ D := by
          have h := hγ_xx'.2.2 0 k; rw [hγ_xx'.1, Fin.val_zero] at h
          have hk := Nat.le_of_lt_succ k.2; omega
        have htri : (relDist X) p x ≤ (relDist X) p (γ_xx' k) + (relDist X) (γ_xx' k) x := relDist_tri X hsurj p (γ_xx' k) x
        have hsym : (relDist X) (γ_xx' k) x = (relDist X) x (γ_xx' k) := relDist_symm X _ _
        omega
      · rw [min_eq_right hge] at hx_le
        obtain ⟨j, hj⟩ := hdistBC_ex x
        have hdx : (relDist X) x (γ_bc j) ≤ D := by dsimp only [x] at *; omega
        obtain ⟨γ_xx', hγ_xx'⟩ := relDist_exists_geod X hsurj x (γ_bc j)
        refine ⟨false, γ_bc j, Or.inr ⟨rfl, j, rfl⟩, hdx, γ_xx', hγ_xx', fun k => ?_⟩
        have hxk : (relDist X) x (γ_xx' k) ≤ D := by
          have h := hγ_xx'.2.2 0 k; rw [hγ_xx'.1, Fin.val_zero] at h
          have hk := Nat.le_of_lt_succ k.2; omega
        have htri : (relDist X) p x ≤ (relDist X) p (γ_xx' k) + (relDist X) (γ_xx' k) x := relDist_tri X hsurj p (γ_xx' k) x
        have hsym : (relDist X) (γ_xx' k) x = (relDist X) x (γ_xx' k) := relDist_symm X _ _
        omega
  have hex_y' : ∃ (onAC : Bool) (y' : G),
      ((onAC = true ∧ ∃ j : Fin ((relDist X) a c + 1), y' = γ_ac j) ∨
       (onAC = false ∧ ∃ j : Fin ((relDist X) b c + 1), y' = γ_bc j)) ∧
      (relDist X) y y' ≤ D ∧
      ∃ γ_yy', Geod (relDist X) y y' γ_yy' ∧ ∀ k, D ≤ (relDist X) p (γ_yy' k) := by
    by_cases hshort : (relDist X) a b - t_idx.1 < 2 * D
    · have hyb : y = b := by
        dsimp only [y, iy]
        have hlast : (⟨t_idx.1 + min ((relDist X) a b - t_idx.1) (2 * D), by omega⟩ : Fin ((relDist X) a b + 1)) =
            Fin.last _ := Fin.ext (by simp; omega)
        rw [hlast, hγ_ab.2.1]
      obtain ⟨γ_yy', hγ_yy'⟩ := relDist_exists_geod X hsurj y b
      have h0 : (relDist X) y b = 0 := by rw [hyb]; exact relDist_self X b
      refine ⟨false, b, Or.inr ⟨rfl, 0, hγ_bc.1.symm⟩, by omega,
        γ_yy', hγ_yy', fun k => ?_⟩
      have hk0 : k = 0 := Fin.ext (by have := k.2; omega)
      rw [hk0, hγ_yy'.1, hyb, ← hγ_bc.1]
      exact hp_bc 0
    · push Not at hshort
      have hpy : (relDist X) p y = 2 * D := by
        have h := hγ_ab.2.2 t_idx ⟨iy, by omega⟩
        simp only [Fin.val_mk] at h
        dsimp only [y, p, iy] at h ⊢; omega
      have hy_le := hD_ge ⟨iy, by omega⟩
      dsimp only [distSide] at hy_le
      rcases le_total (distAC y) (distBC y) with hle | hge
      · rw [min_eq_left hle] at hy_le
        obtain ⟨j, hj⟩ := hdistAC_ex y
        have hdy : (relDist X) y (γ_ac j) ≤ D := by dsimp only [y] at *; omega
        obtain ⟨γ_yy', hγ_yy'⟩ := relDist_exists_geod X hsurj y (γ_ac j)
        refine ⟨true, γ_ac j, Or.inl ⟨rfl, j, rfl⟩, hdy, γ_yy', hγ_yy', fun k => ?_⟩
        have hyk : (relDist X) y (γ_yy' k) ≤ D := by
          have h := hγ_yy'.2.2 0 k; rw [hγ_yy'.1, Fin.val_zero] at h
          have hk := Nat.le_of_lt_succ k.2; omega
        have htri : (relDist X) p y ≤ (relDist X) p (γ_yy' k) + (relDist X) (γ_yy' k) y := relDist_tri X hsurj p (γ_yy' k) y
        have hsym : (relDist X) (γ_yy' k) y = (relDist X) y (γ_yy' k) := relDist_symm X _ _
        omega
      · rw [min_eq_right hge] at hy_le
        obtain ⟨j, hj⟩ := hdistBC_ex y
        have hdy : (relDist X) y (γ_bc j) ≤ D := by dsimp only [y] at *; omega
        obtain ⟨γ_yy', hγ_yy'⟩ := relDist_exists_geod X hsurj y (γ_bc j)
        refine ⟨false, γ_bc j, Or.inr ⟨rfl, j, rfl⟩, hdy, γ_yy', hγ_yy', fun k => ?_⟩
        have hyk : (relDist X) y (γ_yy' k) ≤ D := by
          have h := hγ_yy'.2.2 0 k; rw [hγ_yy'.1, Fin.val_zero] at h
          have hk := Nat.le_of_lt_succ k.2; omega
        have htri : (relDist X) p y ≤ (relDist X) p (γ_yy' k) + (relDist X) (γ_yy' k) y := relDist_tri X hsurj p (γ_yy' k) y
        have hsym : (relDist X) (γ_yy' k) y = (relDist X) y (γ_yy' k) := relDist_symm X _ _
        omega
  obtain ⟨onAC_x, x', hx'_mem, hdx', γ_xx', hγ_xx', hpxx'⟩ := hex_x'
  obtain ⟨onAC_y, y', hy'_mem, hdy', γ_yy', hγ_yy', hpyy'⟩ := hex_y'
  have hx'y'_le : (relDist X) x' y' ≤ 6 * D := by
    have ht1 : (relDist X) x' y' ≤ (relDist X) x' x + (relDist X) x y' := relDist_tri X hsurj x' x y'
    have ht2 : (relDist X) x y' ≤ (relDist X) x y + (relDist X) y y' := relDist_tri X hsurj x y y'
    have hsym : (relDist X) x' x = (relDist X) x x' := relDist_symm X x' x
    omega
  set D' : ℕ := D / 2
  have hD'1 : 1 ≤ D' := by dsimp only [D']; omega
  have hD'le : D' ≤ D := Nat.div_le_self D 2
  have hD_le_3D' : D ≤ 3 * D' := by dsimp only [D']; omega
  have hloop_bound : (∃ γ_mid, Geod (relDist X) y' x' γ_mid ∧ ∀ k, D' ≤ (relDist X) p (γ_mid k)) →
      D' / (M + 1) ≤ 500 * C * (M + 1) := by
    intro ⟨γ_mid, hγ_mid, hpmid⟩
    obtain ⟨l_yy', hlyy'_len, hlyy'_pref⟩ := geod_to_word X hsurj hγ_yy'
    obtain ⟨l_mid, hlmid_len, hlmid_pref⟩ := geod_to_word X hsurj hγ_mid
    obtain ⟨l_xx', hlxx'_len, hlxx'_pref⟩ := geod_to_word X hsurj hγ_xx'
    have hlyy'_end : y * evalG X l_yy' = y' := geod_word_end X hγ_yy' hlyy'_len hlyy'_pref
    have hlmid_end : y' * evalG X l_mid = x' := geod_word_end X hγ_mid hlmid_len hlmid_pref
    have hlxx'_end : x * evalG X l_xx' = x' := geod_word_end X hγ_xx' hlxx'_len hlxx'_pref
    let l_β := l_yy' ++ l_mid ++ invWord l_xx'
    have hβ_end : y * evalG X l_β = x := by
      dsimp only [l_β]
      rw [evalG_append, evalG_append, ← mul_assoc, ← mul_assoc, hlyy'_end, hlmid_end,
        evalG_invWord, ← hlxx'_end, mul_inv_cancel_right]
    have hβ_far : ∀ w ∈ walkVerts X y l_β, D' ≤ (relDist X) (γ_xy ⟨t_idx.1 - ix, by omega⟩) w := by
      rw [hp_on_xy]
      intro w hw
      dsimp only [l_β] at hw
      rw [walkVerts_append_subset, walkVerts_append_subset, hlyy'_end, evalG_append,
        ← mul_assoc, hlyy'_end, hlmid_end] at hw
      rcases hw with (h1 | h2) | h3
      · obtain ⟨k, rfl⟩ := (geod_word_verts X hlyy'_len hlyy'_pref w).mp h1
        exact le_trans hD'le (hpyy' k)
      · obtain ⟨k, rfl⟩ := (geod_word_verts X hlmid_len hlmid_pref w).mp h2
        exact hpmid k
      · have hw_xx' : w ∈ walkVerts X x l_xx' := walkVerts_invWord X x l_xx' w (hlxx'_end ▸ h3)
        obtain ⟨k, rfl⟩ := (geod_word_verts X hlxx'_len hlxx'_pref w).mp hw_xx'
        exact le_trans hD'le (hpxx' k)
    have hperim : (relDist X) x y + l_β.length ≤ 36 * D' := by
      dsimp only [l_β]
      rw [List.length_append, List.length_append, invWord_length, hlyy'_len, hlmid_len, hlxx'_len]
      have hsym : (relDist X) y' x' = (relDist X) x' y' := relDist_symm X y' x'
      change (relDist X) x y + ((relDist X) y y' + (relDist X) y' x' + (relDist X) x x') ≤ 36 * D'
      omega
    have hbd := single_ball_D_bound X C M hM1 hsurj hloop hγ_xy hβ_end
      (t₀ := t_idx.1 - ix) (D := D') (K := 36) (by omega)
      (by dsimp only [ix]; omega) (by dsimp only [ix, iy] at hxy_d ⊢; omega) hβ_far hperim
    exact le_trans hbd (by nlinarith)
  suffices hD'_div : D' / (M + 1) ≤ 500 * C * (M + 1) by
    have hlt : D' < (D' / (M + 1) + 1) * (M + 1) := by
      have := Nat.lt_div_mul_add (a := D') (b := M + 1) (Nat.succ_pos M)
      have : (D' / (M + 1) + 1) * (M + 1) = (D' / (M + 1)) * (M + 1) + (M + 1) := by ring
      omega
    have hle1 : (D' / (M + 1) + 1) * (M + 1) ≤ (500 * C * (M + 1) + 1) * (M + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ hD'_div)
    dsimp only [δ₀, D'] at hlt hle1 ⊢
    omega
  have sub_geod : ∀ {u v : G} {γ : Fin ((relDist X) u v + 1) → G}, Geod (relDist X) u v γ →
      ∀ (i j : Fin ((relDist X) u v + 1)),
        ∃ σ, Geod (relDist X) (γ i) (γ j) σ ∧ ∀ k, ∃ r : Fin ((relDist X) u v + 1), σ k = γ r := by
    intro u v γ hγ i j
    have hdij : (relDist X) (γ i) (γ j) = Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := hγ.2.2 i j
    rcases le_total i.1 j.1 with hij | hji
    · let σ : Fin ((relDist X) (γ i) (γ j) + 1) → G := fun k => γ ⟨i.1 + k.1, by have := k.2; have := j.2; omega⟩
      refine ⟨σ, ⟨by simp [σ], ?_, fun r s => ?_⟩, fun k => ⟨⟨i.1 + k.1, by have := k.2; have := j.2; omega⟩, rfl⟩⟩
      · dsimp only [σ]; congr 1; apply Fin.ext; rw [Fin.val_mk, Fin.val_last, hdij]; omega
      · change relDist X (γ ⟨i.1 + r.1, _⟩) (γ ⟨i.1 + s.1, _⟩) = _
        rw [hγ.2.2]; simp
    · let σ : Fin ((relDist X) (γ i) (γ j) + 1) → G := fun k => γ ⟨i.1 - k.1, by have := i.2; omega⟩
      refine ⟨σ, ⟨by simp [σ], ?_, fun r s => ?_⟩, fun k => ⟨⟨i.1 - k.1, by have := i.2; omega⟩, rfl⟩⟩
      · dsimp only [σ]; congr 1; apply Fin.ext; rw [Fin.val_mk, Fin.val_last, hdij]; omega
      · change relDist X (γ ⟨i.1 - r.1, _⟩) (γ ⟨i.1 - s.1, _⟩) = _
        rw [hγ.2.2]
        have hr := Nat.le_of_lt_succ r.2
        have hs := Nat.le_of_lt_succ s.2
        simp; omega
  have sub_geod_end : ∀ {u v : G} {γ : Fin (relDist X u v + 1) → G}, Geod (relDist X) u v γ →
      ∀ (i : Fin (relDist X u v + 1)),
        ∃ σ, Geod (relDist X) (γ i) v σ ∧ ∀ k, ∃ r : Fin (relDist X u v + 1), σ k = γ r := by
    intro u v γ hγ i
    have h := sub_geod hγ i (Fin.last _)
    rw [hγ.2.1] at h
    exact h
  rcases hx'_mem with ⟨_, jx, rfl⟩ | ⟨_, jx, rfl⟩
  · rcases hy'_mem with ⟨_, jy, rfl⟩ | ⟨_, jy, rfl⟩
    · obtain ⟨σ, hσ, hσ_mem⟩ := sub_geod hγ_ac jy jx
      apply hloop_bound
      refine ⟨σ, hσ, fun k => ?_⟩
      obtain ⟨r, hr⟩ := hσ_mem k
      rw [hr]
      exact le_trans hD'le (hp_ac r)
    · obtain ⟨σ, hσ⟩ := relDist_exists_geod X hsurj (γ_bc jy) (γ_ac jx)
      by_cases hfar : ∀ k, D' ≤ (relDist X) p (σ k)
      · exact hloop_bound ⟨σ, hσ, hfar⟩
      · push Not at hfar
        obtain ⟨k_q, hkq⟩ := hfar
        obtain ⟨σ_ac, hσ_ac, hσ_ac_mem⟩ := sub_geod_end hγ_ac jx
        obtain ⟨σ_bc, hσ_bc, hσ_bc_mem⟩ := sub_geod_end hγ_bc jy
        have hsym_yx : (relDist X) (γ_bc jy) (γ_ac jx) = (relDist X) (γ_ac jx) (γ_bc jy) := relDist_symm X _ _
        refine narrow_base_triangle_bound X C M hM1 hsurj hloop hσ hσ_bc hσ_ac hD'1
          (by omega) (q_idx := k_q) ?_ ?_
        · intro j
          obtain ⟨r, hr⟩ := hσ_bc_mem j
          have h1 := hp_bc r
          have h2 : (relDist X) p (γ_bc r) ≤ (relDist X) p (σ k_q) + (relDist X) (σ k_q) (γ_bc r) :=
            relDist_tri X hsurj p (σ k_q) (γ_bc r)
          rw [hr]; omega
        · intro j
          obtain ⟨r, hr⟩ := hσ_ac_mem j
          have h1 := hp_ac r
          have h2 : (relDist X) p (γ_ac r) ≤ (relDist X) p (σ k_q) + (relDist X) (σ k_q) (γ_ac r) :=
            relDist_tri X hsurj p (σ k_q) (γ_ac r)
          rw [hr]; omega
  · rcases hy'_mem with ⟨_, jy, rfl⟩ | ⟨_, jy, rfl⟩
    · obtain ⟨σ, hσ⟩ := relDist_exists_geod X hsurj (γ_ac jy) (γ_bc jx)
      by_cases hfar : ∀ k, D' ≤ (relDist X) p (σ k)
      · exact hloop_bound ⟨σ, hσ, hfar⟩
      · push Not at hfar
        obtain ⟨k_q, hkq⟩ := hfar
        obtain ⟨σ_ac, hσ_ac, hσ_ac_mem⟩ := sub_geod_end hγ_ac jy
        obtain ⟨σ_bc, hσ_bc, hσ_bc_mem⟩ := sub_geod_end hγ_bc jx
        have hsym_yx : (relDist X) (γ_ac jy) (γ_bc jx) = (relDist X) (γ_bc jx) (γ_ac jy) := relDist_symm X _ _
        refine narrow_base_triangle_bound X C M hM1 hsurj hloop hσ hσ_ac hσ_bc hD'1
          (by omega) (q_idx := k_q) ?_ ?_
        · intro j
          obtain ⟨r, hr⟩ := hσ_ac_mem j
          have h1 := hp_ac r
          have h2 : (relDist X) p (γ_ac r) ≤ (relDist X) p (σ k_q) + (relDist X) (σ k_q) (γ_ac r) :=
            relDist_tri X hsurj p (σ k_q) (γ_ac r)
          rw [hr]; omega
        · intro j
          obtain ⟨r, hr⟩ := hσ_bc_mem j
          have h1 := hp_bc r
          have h2 : (relDist X) p (γ_bc r) ≤ (relDist X) p (σ k_q) + (relDist X) (σ k_q) (γ_bc r) :=
            relDist_tri X hsurj p (σ k_q) (γ_bc r)
          rw [hr]; omega
    · obtain ⟨σ, hσ, hσ_mem⟩ := sub_geod hγ_bc jy jx
      apply hloop_bound
      refine ⟨σ, hσ, fun k => ?_⟩
      obtain ⟨r, hr⟩ := hσ_mem k
      rw [hr]
      exact le_trans hD'le (hp_bc r)


end

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2.thin_of_filling
