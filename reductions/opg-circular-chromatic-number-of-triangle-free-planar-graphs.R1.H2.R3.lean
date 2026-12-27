import OMAReductions.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1

/-!
# Two halves of the color circle

At height k the circle has two intervals of length 3k + 4. A crossing edge
allows offsets to differ by at most k + 1. Inside a half the gap must be at
least 2k + 3, so each internal edge goes from a low tail to a high head.
A head cannot cross directly to a tail. Two crossing steps from a head to
another tail force a strict increase between the tails.

Conversely, propagate the required head offsets along crossing edges,
losing k + 1 at every step. After three steps the lower bound is zero.
This gives an exact criterion at every height, including height two.

The first question asks for acyclic transitions. The second asks to reduce
the number of top vertices in a ranking where every positive level is
forced by the preceding one. It allows the partition to change.
-/

namespace OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H2_R3

open SimpleGraph Finset
open OMA.S_opg_circular_chromatic_number_of_triangle_free_planar_graphs

variable {V : Type} (G : SimpleGraph V) (b t : V → Bool)

private def Across (x y : V) := G.Adj x y ∧ b x ≠ b y
private def Arc (a x : V) := G.Adj a x ∧ b a = b x ∧ t a = false ∧ t x = true

private def Valid : Prop :=
  (∀ x y, G.Adj x y → b x = b y → t x ≠ t y) ∧
    ∀ a x c y, Arc G b t a x → Arc G b t c y → ¬ Across G b x c

private def Link (a c : V) : Prop :=
  ∃ x z y, Arc G b t a x ∧ Across G b x z ∧ Across G b z c ∧ Arc G b t c y

private def Ranked (k : ℕ) (r : V → ℕ) : Prop :=
  Valid G b t ∧ (∀ v, r v ≤ k) ∧ ∀ a c, Link G b t a c → r a < r c

private def Offers (k : ℕ) (r : V → ℕ) (v : V) : Set ℕ :=
  {d | d = 0 ∨ ∃ a x, Arc G b t a x ∧
    ((x = v ∧ d = r a + 2*k + 3) ∨
     (Across G b x v ∧ d = r a + k + 2) ∨
     ((∃ z, Across G b x z ∧ Across G b z v) ∧ d = r a + 1))}

private theorem realize {k : ℕ} {r : V → ℕ} (hr : Ranked G b t k r) :
    ∃ c, IsCircularColoring G (2*(3*k+4)) (2*k+3) c := by
  let s := Offers G b t k r
  let f (v : V) := sSup (s v)
  have bound (v : V) : 3*k+3 ∈ upperBounds (s v) := by
    intro d hd
    rcases hd with h | ⟨a,x,_,h⟩
    · omega
    have := hr.2.1 a
    rcases h with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> omega
  have top (v : V) : f v ∈ s v :=
    Nat.sSup_mem ⟨0, Or.inl rfl⟩ ⟨_, bound v⟩
  have take (v : V) (d : ℕ) (hd : d ∈ s v) : d ≤ f v :=
    le_csSup ⟨_, bound v⟩ hd
  have limit (v : V) : f v ≤ 3*k+3 := bound v (top v)
  have slope (u v : V) (h : Across G b u v) : f u ≤ f v + k + 1 := by
    rcases top u with hz | ⟨a,x,ha,hx⟩
    · omega
    rcases hx with ⟨rfl,he⟩ | ⟨hxu,he⟩ | ⟨_,he⟩
    · have := take v (r a + k + 2) (Or.inr ⟨a,x,ha,Or.inr (Or.inl ⟨h,rfl⟩)⟩)
      omega
    · have := take v (r a + 1) (Or.inr ⟨a,x,ha,Or.inr (Or.inr ⟨⟨u,hxu,h⟩,rfl⟩)⟩)
      omega
    · have := hr.2.1 a
      omega
  have gap (a x : V) (ha : Arc G b t a x) : f a + 2*k + 3 ≤ f x := by
    have hh := take x (r a + 2*k + 3) (Or.inr ⟨a,x,ha,Or.inl ⟨rfl,rfl⟩⟩)
    rcases top a with hz | ⟨c,y,hc,hy⟩
    · omega
    rcases hy with ⟨rfl,_⟩ | ⟨hya,_⟩ | ⟨⟨z,hyz,hza⟩,he⟩
    · exact (Bool.false_ne_true (ha.2.2.1.symm.trans hc.2.2.2)).elim
    · exact (hr.1.2 c y a x hc ha hya).elim
    · have := hr.2.2 c a ⟨y,z,x,hc,hyz,hza,ha⟩
      omega
  refine ⟨fun v => if b v then f v + (3*k+4) else f v, ?_, ?_⟩
  · intro v
    have := limit v
    dsimp only
    split <;> omega
  intro u v huv
  have hu := limit u
  have hv := limit v
  dsimp only
  rw [abs_eq_max_neg]
  by_cases e : b u = b v
  · have hne := hr.1.1 u v huv e
    have diff : f u + 2*k + 3 ≤ f v ∨ f v + 2*k + 3 ≤ f u := by
      cases h : t u <;> cases h' : t v
      · exact (hne (h.trans h'.symm)).elim
      · exact Or.inl (gap u v ⟨huv,e,h,h'⟩)
      · exact Or.inr (gap v u ⟨huv.symm,e.symm,h',h⟩)
      · exact (hne (h.trans h'.symm)).elim
    rw [e]
    split <;> omega
  · have h₁ := slope u v ⟨huv,e⟩
    have h₂ := slope v u ⟨huv.symm,Ne.symm e⟩
    cases hu' : b u <;> cases hv' : b v <;> simp [hu',hv'] at e ⊢ <;> omega

private theorem extract {k : ℕ} {c : V → ℕ}
    (hc : IsCircularColoring G (2*(3*k+4)) (2*k+3) c) :
    ∃ b t r, Ranked G b t k r := by
  let side (v : V) := decide (3*k+4 ≤ c v)
  let f (v : V) := if side v then c v - (3*k+4) else c v
  let tag (v : V) := decide (k < f v)
  have bounds (v : V) : f v ≤ 3*k+3 ∧
      c v = (if side v then f v + (3*k+4) else f v) := by
    have := hc.1 v
    simp only [f,side,decide_eq_true_eq]
    split <;> omega
  have diff (x y : V) (h : G.Adj x y) (e : side x = side y) :
      f x + 2*k+3 ≤ f y ∨ f y + 2*k+3 ≤ f x := by
    have he := (hc.2 x y h).1
    rw [abs_eq_max_neg, (bounds x).2, (bounds y).2, e] at he
    split at he <;> omega
  have slope (x y : V) (h : Across G side x y) : f x ≤ f y + k + 1 := by
    have he := hc.2 x y h.1
    rw [abs_eq_max_neg, (bounds x).2, (bounds y).2] at he
    have hfx := (bounds x).1
    have hfy := (bounds y).1
    have hn := h.2
    cases hx : side x <;> cases hy : side y <;> simp [hx,hy] at hn he <;> omega
  have gap (a x : V) (ha : Arc G side tag a x) : f a + 2*k+3 ≤ f x := by
    have h := diff a x ha.1 ha.2.1
    have ht := ha.2.2.1
    simp [tag] at ht
    omega
  refine ⟨side,tag,fun v => min (f v) k, ⟨?_,?_⟩,fun v => min_le_right _ _,?_⟩
  · intro x y hxy e
    have := diff x y hxy e
    have hx := (bounds x).1
    have hy := (bounds y).1
    simp [tag]
    omega
  · intro a x d y ha hd h
    have h₁ := gap a x ha
    have h₂ := gap d y hd
    have h₃ := slope x d h
    have := (bounds y).1
    omega
  · rintro a d ⟨x,z,y,ha,hx,hz,hd⟩
    have h₁ := gap a x ha
    have h₂ := gap d y hd
    have h₃ := slope x z hx
    dsimp only
    have h₄ := slope z d hz
    have := (bounds y).1
    omega

theorem half_circle_criterion (k : ℕ) :
    (∃ c, IsCircularColoring G (2*(3*k+4)) (2*k+3) c) ↔
    ∃ b t r, Ranked G b t k r := by
  constructor
  · rintro ⟨c,hc⟩
    exact extract G hc
  · rintro ⟨b,t,r,hr⟩
    exact realize G b t hr

variable [Fintype V]

private theorem ranked_of_acyclic (hv : Valid G b t)
    (ha : ∀ x, ¬ Relation.TransGen (Link G b t) x x) :
    ∃ k r, Ranked G b t k r := by
  classical
  let pred (v : V) := univ.filter fun u => Relation.TransGen (Link G b t) u v
  refine ⟨Fintype.card V, fun v => (pred v).card, hv, fun v => card_le_univ _, ?_⟩
  intro a c h
  apply card_lt_card
  constructor
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.tail h⟩
  · intro sub
    exact ha a (mem_filter.mp (sub (show a ∈ pred c from
      mem_filter.mpr ⟨mem_univ _,Relation.TransGen.single h⟩))).2

/-- With fixed sides and tags, pushing each loose rank down leaves a
tight predecessor at every positive vertex and creates no new maxima. -/
private theorem tighten {k : ℕ} {r : V → ℕ} (hr : Ranked G b t k r) :
    ∃ q, Ranked G b t k q ∧ (∀ v, q v ≤ r v) ∧
      ∀ v, 0 < q v → ∃ u, Link G b t u v ∧ q u + 1 = q v := by
  classical
  let P (n : ℕ) := ∃ q, Ranked G b t k q ∧ (∀ v, q v ≤ r v) ∧ ∑ x, q x = n
  have ex : ∃ n, P n := ⟨_,r,hr,fun _ => le_rfl,rfl⟩
  obtain ⟨q,hq,leq,eq⟩ := Nat.find_spec ex
  refine ⟨q,hq,leq,?_⟩
  intro v hv
  by_contra hn
  let p (x : V) := if x = v then q x - 1 else q x
  have le (x) : p x ≤ q x := by unfold p; split <;> omega
  have lt : p v < q v := by simp [p,hv]
  have hp : Ranked G b t k p := by
    refine ⟨hq.1,fun x => (le x).trans (hq.2.1 x),?_⟩
    intro a c h
    have hlt := hq.2.2 a c h
    by_cases hc : c = v
    · subst c
      have hne : q a + 1 ≠ q v := fun he => hn ⟨a,h,he⟩
      have hpc : p v = q v - 1 := if_pos rfl
      have := le a
      omega
    · exact lt_of_le_of_lt (le a) (by rwa [show p c = q c from if_neg hc])
  have hsum : ∑ x, p x < ∑ x, q x :=
    sum_lt_sum (fun x _ => le x) ⟨v,mem_univ _,lt⟩
  have hm := Nat.find_min' ex (m := ∑ x, p x)
    ⟨p,hp,fun x => (le x).trans (leq x),rfl⟩
  omega

private theorem descend
    (initial : ∃ k b t r, Ranked G b t k r)
    (improve : ∀ k, 3 ≤ k → ∀ b t r, Ranked G b t k r →
      (∀ v, 0 < r v → ∃ u, Link G b t u v ∧ r u + 1 = r v) →
      (∃ v, r v = k) →
      ∃ b' t' r', Ranked G b' t' k r' ∧
        (univ.filter fun v => r' v = k).card < (univ.filter fun v => r v = k).card) :
    ∃ b t r, Ranked G b t 2 r := by
  classical
  let k := Nat.find initial
  obtain ⟨b,t,r,hr⟩ := Nat.find_spec initial
  change Ranked G b t k r at hr
  by_cases hk : k ≤ 2
  · exact ⟨b,t,r,hr.1,fun v => (hr.2.1 v).trans hk,hr.2.2⟩
  let P (m : ℕ) := ∃ b t r, Ranked G b t k r ∧ (univ.filter fun v => r v = k).card = m
  have ex : ∃ m, P m := ⟨_,b,t,r,hr,rfl⟩
  obtain ⟨a,d,f,hf,he⟩ := Nat.find_spec ex
  obtain ⟨q,hq,leq,force⟩ := tighten G a d hf
  have top : ∃ v, q v = k := by
    by_contra hn
    have lower : Ranked G a d (k-1) q := by
      refine ⟨hq.1,fun v => ?_,hq.2.2⟩
      have hne : q v ≠ k := fun h => hn ⟨v,h⟩
      have := hq.2.1 v
      omega
    have hmin : k ≤ k-1 := Nat.find_min' initial ⟨a,d,q,lower⟩
    omega
  obtain ⟨a',d',q',hq',hlt⟩ := improve k (by omega) a d q hq force top
  have cmp : (univ.filter fun v => q v = k).card ≤ (univ.filter fun v => f v = k).card := by
    apply card_le_card
    intro v hv
    have := (mem_filter.mp hv).2
    have := leq v
    have := hf.2.1 v
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hmin := Nat.find_min' ex (m := (univ.filter fun v => q' v = k).card)
    ⟨a',d',q',hq',rfl⟩
  omega

/-- Find a partition and tags avoiding cyclic sequences of transitions.
There is no bound on the lengths of open sequences here. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) → (∃ v, G.degree v ≤ 2) →
    let cross := fun (b : Fin n → Bool) x y => G.Adj x y ∧ b x ≠ b y
    let arc := fun (b t : Fin n → Bool) a x =>
      G.Adj a x ∧ b a = b x ∧ t a = false ∧ t x = true
    let valid := fun (b t : Fin n → Bool) =>
      (∀ x y, G.Adj x y → b x = b y → t x ≠ t y) ∧
      ∀ a x c y, arc b t a x → arc b t c y → ¬ cross b x c
    let link := fun (b t : Fin n → Bool) a c =>
      ∃ x z y, arc b t a x ∧ cross b x z ∧ cross b z c ∧ arc b t c y
    ∃ b t, valid b t ∧ ∀ x, ¬ Relation.TransGen (link b t) x x

/-- At a tight ranking of height at least three, reduce the population
of the last level without increasing the height. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) → (∃ v, G.degree v ≤ 2) →
    let cross := fun (b : Fin n → Bool) x y => G.Adj x y ∧ b x ≠ b y
    let arc := fun (b t : Fin n → Bool) a x =>
      G.Adj a x ∧ b a = b x ∧ t a = false ∧ t x = true
    let valid := fun (b t : Fin n → Bool) =>
      (∀ x y, G.Adj x y → b x = b y → t x ≠ t y) ∧
      ∀ a x c y, arc b t a x → arc b t c y → ¬ cross b x c
    let link := fun (b t : Fin n → Bool) a c =>
      ∃ x z y, arc b t a x ∧ cross b x z ∧ cross b z c ∧ arc b t c y
    ∀ k : ℕ, 3 ≤ k →
    let ranked := fun b t (r : Fin n → ℕ) =>
      valid b t ∧ (∀ v, r v ≤ k) ∧ ∀ a c, link b t a c → r a < r c
    ∀ b t r, ranked b t r →
      (∀ v, 0 < r v → ∃ u, link b t u v ∧ r u + 1 = r v) →
      (∃ v, r v = k) →
      ∃ b' t' r', ranked b' t' r' ∧
        (univ.filter fun v => r' v = k).card < (univ.filter fun v => r v = k).card

theorem main : H1 → H2 →
    OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1.H2 := by
  intro h₁ h₂ n G _ conn nb pl tf deg low
  obtain ⟨b,t,hv,ha⟩ := h₁ n G conn nb pl tf deg low
  obtain ⟨k,r,hr⟩ := ranked_of_acyclic G b t hv ha
  exact (half_circle_criterion G 2).mpr
    (descend G ⟨k,b,t,r,hr⟩ (h₂ n G conn nb pl tf deg low))

end OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H2_R3
