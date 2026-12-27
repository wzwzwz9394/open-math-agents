import OMAReductions.R_Erdos23_erdos_23_R1_H1_R1

/-!
# A finite transfer with isolated padding for the sparse range of Erdős 23

-- Credit: @kumagi
The asymptotic input is motivated by Balogh, Clemen and Lidický, Max Cuts in
Triangle-free Graphs, Theorem 2(c), arXiv:2103.14179. Compare the use of
blow-up integrality in Ferudun, arXiv:2606.28041 (withdrawn; we use no
certificate or result from it). We use only density at most 0.24
and allow vanishing error. Adding 2t isolated vertices to nt clones of each
original vertex absorbs the additive two edges even for small n.
-/

namespace OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R2

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_R1 (same_mk)

variable {V : Type} [Fintype V]

lemma ordered (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x, ∑ y, if G.Adj x y then 1 else 0) = 2 * G.edgeFinset.card := by
  rw [G.two_mul_card_edgeFinset, ← Nat.cast_id
    ((univ : Finset (V × V)).filter (fun (x,y) => G.Adj x y)).card,
    ← sum_boole, Fintype.sum_prod_type]

lemma ordered_cut (G : SimpleGraph V) (c : V → Bool) :
    let S := univ.filter (fun v => c v = true)
    (∑ x, ∑ y, if c x = c y then (if G.Adj x y then 1 else 0) else 0) =
      2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
  intro S
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ c x = c y
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have h : H.edgeFinset = G.edgeFinset.filter
      (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_filter, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet, same_mk]
      change G.Adj x y ∧ c x = c y ↔ _
      unfold S
      cases hx : c x <;> cases hy : c y <;> simp [hx, hy]
  rw [← h, ← ordered H]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change _ = if G.Adj x y ∧ c x = c y then 1 else 0
  by_cases e : c x = c y <;> simp [e]

/-- Swap two prescribed coordinates with two extra, independent indices. -/
lemma two_coordinates {k : ℕ} (x y : V) (h : x ≠ y) (f : Fin k → Fin k → ℕ) :
    k^2 * (∑ g : V → Fin k, f (g x) (g y)) =
      Fintype.card (V → Fin k) * ∑ a, ∑ b, f a b := by
  let T := (V → Fin k) × Fin k × Fin k
  let swap : T → T := fun p =>
    ((fun v => if v = x then p.2.1 else if v = y then p.2.2 else p.1 v), p.1 x, p.1 y)
  have inv : Function.Involutive swap := by
    rintro ⟨g,a,b⟩
    refine Prod.ext ?_ ?_
    · funext v
      by_cases vx : v = x
      · simp [swap, vx]
      by_cases vy : v = y <;> simp [swap, vx, vy, h.symm]
    · simp [swap, h.symm]
  have eq := (show T ≃ T from ⟨swap,swap,inv,inv⟩).sum_comp (fun p => f p.2.1 p.2.2)
  change (∑ p : (V → Fin k) × Fin k × Fin k, f (p.1 x) (p.1 y)) =
    ∑ p : (V → Fin k) × Fin k × Fin k, f p.2.1 p.2.2 at eq
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul, ← mul_sum] at eq
  simpa only [sq, mul_assoc] using eq

/-- If every transversal exceeds the bound, every clone cut does as well. -/
lemma lower {k : ℕ} (hk : 0 < k) (G : SimpleGraph V) (m : ℕ)
    (bad : ∀ S : Finset V, m ≤
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card)
    (c : V → Fin k → Bool) :
    k^2 * (2*m) ≤ ∑ x, ∑ y, ∑ a, ∑ b,
      if c x a = c y b then (if G.Adj x y then 1 else 0) else 0 := by
  let F := fun x y a b => if c x a = c y b then (if G.Adj x y then 1 else 0) else (0:ℕ)
  let L := V → Fin k
  have pos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,hk⟩⟩
  have one (g : V → Fin k) : 2*m ≤ ∑ x, ∑ y, F x y (g x) (g y) := by
    have e := ordered_cut G (fun x => c x (g x))
    exact (Nat.mul_le_mul_left 2 (bad _)).trans_eq e.symm
  have pair (x y : V) : k^2 * (∑ g : V → Fin k, F x y (g x) (g y)) =
      Fintype.card L * ∑ a, ∑ b, F x y a b := by
    by_cases h : x = y
    · subst y; simp [F]
    exact two_coordinates x y h (F x y)
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = k^2 * (∑ _g : V → Fin k, 2*m) := by
      rw [sum_const, card_univ, smul_eq_mul]; unfold L; ring
    _ ≤ k^2 * (∑ g : V → Fin k, ∑ x, ∑ y, F x y (g x) (g y)) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun g _ => one g)
    _ = Fintype.card L * (∑ x, ∑ y, ∑ a, ∑ b, F x y a b) := by
      rw [sum_comm, mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm, mul_sum, mul_sum]
      exact sum_congr rfl fun y _ => pair x y

/-- Sum a weight supported on pairs of clones, omitting all isolates. -/
lemma padded_sum {k l : ℕ} (F : V → V → Fin k → Fin k → ℕ)
    (P : ((V × Fin k) ⊕ Fin l) → ((V × Fin k) ⊕ Fin l) → ℕ)
    (mainpart : ∀ x y a b, P (.inl (x,a)) (.inl (y,b)) = F x y a b)
    (row : ∀ a v, P (.inr a) v = 0) (col : ∀ v b, P v (.inr b) = 0) :
    (∑ x, ∑ y, P x y) = ∑ x, ∑ y, ∑ a, ∑ b, F x y a b := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, mainpart, row, col, sum_const_zero,
    add_zero]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The parameters have slack in both inequalities. Counts here are ordered. -/
lemma parameters (n t m : ℕ) (hn : 0 < n) (ht : 0 < t) (hm : m ≤ 3*n^2+2) :
    let a := 5*n^2+2
    25*((n*t)^2*(2*m)) ≤ 6*(a*t)^2 ∧
      (2*a^2+1)*(a*t)^2 < 25*a^2*((n*t)^2*(2*(n^2+1))) := by
  intro a
  constructor
  · calc
      _ ≤ 25*((n*t)^2*(2*(3*n^2+2))) := by gcongr
      _ ≤ 6*(a*t)^2 := by unfold a; ring_nf; omega
  · have h : 2*a^2+1 < 50*n^2*(n^2+1) := by
      unfold a
      nlinarith [show 1 ≤ n^2 by exact Nat.one_le_pow _ _ hn]
    have hf := Nat.mul_lt_mul_of_pos_right h (by unfold a; positivity : 0 < (a*t)^2)
    exact hf.trans_eq (by ring)

/- Both inputs concern large symmetric zero-one matrices with no supported
   triangle. Only an asymptotic estimate is needed: the additive error in
   the ordered monochromatic count is N²/(25c). In particular, no strict
   numerical margin or finite threshold from the certificate is needed. -/

def H1 : Prop :=
  ∀ c : ℕ, 0 < c → ∃ N₀ : ℕ, ∀ (W : Type) [Fintype W] (A : W → W → ℕ),
    N₀ ≤ Fintype.card W →
    (∀ u v, A u v ≤ 1) → (∀ u v, A u v = A v u) →
    (∀ u v w, A u v = 1 → A u w = 1 → A v w ≠ 1) →
    5 * (∑ u, ∑ v, A u v) ≤ (Fintype.card W)^2 →
    ∃ f : W → Bool, 25*c*(∑ u, ∑ v, if f u = f v then A u v else 0) ≤
      (2*c+1)*(Fintype.card W)^2

def H2 : Prop :=
  ∀ c : ℕ, 0 < c → ∃ N₀ : ℕ, ∀ (W : Type) [Fintype W] (A : W → W → ℕ),
    N₀ ≤ Fintype.card W →
    (∀ u v, A u v ≤ 1) → (∀ u v, A u v = A v u) →
    (∀ u v w, A u v = 1 → A u w = 1 → A v w ≠ 1) →
    (Fintype.card W)^2 < 5 * (∑ u, ∑ v, A u v) →
    25 * (∑ u, ∑ v, A u v) ≤ 6 * (Fintype.card W)^2 →
    ∃ f : W → Bool, 25*c*(∑ u, ∑ v, if f u = f v then A u v else 0) ≤
      (2*c+1)*(Fintype.card W)^2

/-- The transfer has no maximality, chromatic number or lower density hypothesis. -/
lemma finite_sparse (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n)
    (size : Fintype.card V = 5*n) (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (hm : G.edgeFinset.card ≤ 3*n^2+2) :
    ∃ S : Finset V, (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n^2 := by
  let a := 5*n^2+2
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨p,hp⟩ := h1 (a^2) (by positivity)
  obtain ⟨q,hq⟩ := h2 (a^2) (by positivity)
  let t := p+q+1
  let k := n*t
  have pt : 0 < t := by unfold t; omega
  have pk : 0 < k := Nat.mul_pos hn pt
  let W := (V × Fin k) ⊕ Fin (2*t)
  let A : W → W → ℕ := fun u v => match u,v with
    | .inl (x,_), .inl (y,_) => if G.Adj x y then 1 else 0
    | _, _ => 0
  have card : Fintype.card W = a*t := by
    unfold W
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, size]
    unfold a k
    ring
  have ht : t ≤ Fintype.card W := by rw [card]; exact Nat.le_mul_of_pos_left t pa
  have binary : ∀ u v, A u v ≤ 1 := by
    rintro (⟨x,i⟩|i) (⟨y,j⟩|j) <;> simp [A]
    split <;> omega
  have symm : ∀ u v, A u v = A v u := by
    rintro (⟨x,i⟩|i) (⟨y,j⟩|j) <;> simp [A, adj_comm]
  have tri : ∀ u v w, A u v = 1 → A u w = 1 → A v w ≠ 1 := by
    rintro (⟨x,i⟩|i) (⟨y,j⟩|j) (⟨z,l⟩|l) <;> simp [A]
    intro hxy hxz hyz
    exact htf {x,y,z} (is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)
  have mass : (∑ u, ∑ v, A u v) = k^2 * (2 * G.edgeFinset.card) := by
    rw [padded_sum (fun x y (_ _ : Fin k) => if G.Adj x y then 1 else 0)
      A (by intros; rfl) (by intros; rfl) (by intro u b; cases u <;> rfl)]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, ordered,
      sq, mul_assoc]
  obtain ⟨density,gap⟩ := parameters n t G.edgeFinset.card hn pt hm
  have cut : ∃ f : W → Bool, 25*a^2*(∑ u, ∑ v, if f u = f v then A u v else 0) ≤
      (2*a^2+1)*(Fintype.card W)^2 := by
    rcases le_or_gt (5*(∑ u, ∑ v, A u v)) ((Fintype.card W)^2) with h|h
    · exact hp W A (le_trans (by unfold t; omega) ht) binary symm tri h
    · apply hq W A (le_trans (by unfold t; omega) ht) binary symm tri h
      rw [mass, card]
      exact density
  obtain ⟨f,hf⟩ := cut
  let col := fun (x : V) (i : Fin k) => f (.inl (x,i))
  have he := padded_sum (fun x y i j =>
      if col x i = col y j then (if G.Adj x y then 1 else 0) else 0)
    (fun u v => if f u = f v then A u v else 0) (by intros; rfl)
    (by intros; simp [A]) (by intro u b; cases u <;> simp [A])
  rw [he,card] at hf
  by_contra! bad
  have lb := lower pk G (n^2+1) bad col
  exact gap.not_ge ((Nat.mul_le_mul_left (25*a^2) lb).trans hf)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R1_H1_R1.H1 := by
  intro h1 h2 n V inst size G htf _ _ hm hnc
  rcases Nat.eq_zero_or_pos n with h | h
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    exact (hnc ⟨fun _ => 0, fun x => isEmptyElim x⟩).elim
  exact finite_sparse h1 h2 n h size G htf hm

end OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R2
