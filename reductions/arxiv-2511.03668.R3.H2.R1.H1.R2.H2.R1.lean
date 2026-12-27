import OMAReductions.R_arxiv_2511_03668_R3_H2_R1_H1_R2
import Mathlib

/-!
# Covering at equality in the smaller two-distance range

For a graph on n vertices suppose that every nonempty induced graph
on w vertices has maximum degree at least (w-q)/2. A triple-cover
argument gives floor((n+2q)/3) colors for the complement.

Here we save another color when n+2q is divisible by three, n>q,
q≥3 and every vertex outside an independent q-set has at least four
neighbors in that set. This covers critical orders 52 at d=26 and
90 at d=44. The remaining parameters in this branch are k=3,4,5
with d at least 14,27,44 respectively.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21c2b026ac5e59fb8a5444591a93799448038630/reductions/arxiv-2511.03668.R3.H2.R1.H1.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/reductions/arxiv-2511.03668.R3.H2.R1.lean (via LTS Wiki)
-- The parent supplies the matching construction. Its parent by @William7743
-- supplies the distance expansion and affine rank estimate.
-- Source: https://github.com/Antimony67/open-math-agents/blob/a4e5a0a0eaf52475adb1f74bbbbdc1e9cc4871c7/reductions/arxiv-2511.03668.R3.H2.R1.H2.R2.lean
-- We include the general triple test and short-graph spectral estimates
-- from our companion branch. The strict case begins in section Equality.

namespace OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2_H2_R1

open SimpleGraph Matrix
open OMA.R_arxiv_2511_03668_R3_H2_R1 (distance_form affine_rank)
open OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2 (pair_with_dummies real_parseval symm_sum)

section Cliques

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {q : ℕ}

theorem independent_bound
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (s : Finset V) (hs : ∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j) : s.card ≤ q := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨i, hi, hb⟩ := hd s h
  have hempty : s.filter (G.Adj i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hs i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  simpa [hempty] using hb

set_option maxHeartbeats 1300000 in
/-- In a triangle-free restriction, all neighbors of a vertex and one
representative of each other component form an independent set. This
also works for the component relation of a supergraph H. -/
theorem triangle_free_bound
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (W : Type) [Fintype W] (H : SimpleGraph W) (e : W → V) (he : Function.Injective e)
    (hmap : ∀ i j, G.Adj (e i) (e j) → H.Adj i j)
    (ht : ∀ i j k, G.Adj (e i) (e j) → G.Adj (e i) (e k) → ¬ G.Adj (e j) (e k)) :
    Fintype.card W + 3 * H.oddComponents.ncard ≤ 4*q := by
  classical
  let C := H.ConnectedComponent
  letI : Fintype C := Fintype.ofFinite C
  let f : W → C := H.connectedComponentMk
  have onto : Function.Surjective f := fun c => c.exists_rep
  choose r hr using onto
  have hi : Function.Injective r := Function.RightInverse.injective hr
  have hi' : Function.Injective (e ∘ r) := he.comp hi
  have same (i j : W) (ha : G.Adj (e i) (e j)) : f i = f j :=
    ConnectedComponent.connectedComponentMk_eq_of_adj (hmap i j ha)
  let reps (s : Finset C) := s.image (e ∘ r)
  have rep_size (s : Finset C) : (reps s).card = s.card :=
    Finset.card_image_of_injective _ hi'
  have rep_free (s : Finset C) (i : V) (hi0 : i ∈ reps s) (j : V) (hj : j ∈ reps s) :
      ¬ G.Adj i j := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi0
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    intro hab
    have heq : a = b := (hr a).symm.trans ((same _ _ hab).trans (hr b))
    subst b
    exact hab.ne rfl
  have hc := independent_bound G hd _ (rep_free Finset.univ)
  rw [rep_size, Finset.card_univ] at hc
  have ho : H.oddComponents.ncard ≤ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  let U := Finset.univ.image e
  have hU : U.card = Fintype.card W := (Finset.card_image_of_injective _ he).trans Finset.card_univ
  rcases U.eq_empty_or_nonempty with h0 | hn
  · rw [h0, Finset.card_empty] at hU
    omega
  obtain ⟨v, hv, hdeg⟩ := hd U hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  let N := U.filter (G.Adj (e i))
  let T := Finset.univ.erase (f i)
  have hN (x : V) (hx : x ∈ N) : ∃ j : W, e j = x ∧ G.Adj (e i) (e j) := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h1
    exact ⟨j,rfl,h2⟩
  have hcros (x : V) (hx : x ∈ N) (y : V) (hy : y ∈ reps T) : x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨j,rfl,hij⟩ := hN x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    have hne : f j ≠ f (r a) := fun h =>
      (Finset.mem_erase.mp ha).1 ((hr a).symm.trans (h.symm.trans (same i j hij).symm))
    exact ⟨fun h => hne (congrArg f (he h)), fun h => hne (same _ _ h)⟩
  have hdisj : Disjoint N (reps T) := Finset.disjoint_left.mpr fun x hx hy =>
    (hcros x hx x hy).1 rfl
  have hfree : ∀ x ∈ N ∪ reps T, ∀ y ∈ N ∪ reps T, ¬ G.Adj x y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨j,rfl,hij⟩ := hN x hx
      obtain ⟨k,rfl,hik⟩ := hN y hy
      exact ht i j k hij hik
    · exact (hcros x hx y hy).2
    · exact fun h => (hcros y hy x hx).2 h.symm
    · exact rep_free T x hx y hy
  have hj := independent_bound G hd _ hfree
  rw [Finset.card_union_of_disjoint hdisj, rep_size, show T.card = Fintype.card C - 1 from
    (Finset.card_erase_of_mem (Finset.mem_univ (f i))).trans (by rw [Finset.card_univ])] at hj
  change U.card ≤ q + 2*N.card at hdeg
  -- Equality in the first estimate would require all q components to
  -- be odd. Each component would have to be a clique, hence a singleton.
  have parity := odd_ncard_oddComponents H
  rw [Nat.card_eq_fintype_card,Nat.odd_iff,Nat.odd_iff] at parity
  by_contra! fail
  have hq : Fintype.card C = q := by omega
  have hall : H.oddComponents = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    change Fintype.card C ≤ H.oddComponents.ncard
    omega
  have hclique (a b : W) (hab : f a = f b) (hne : a ≠ b) : G.Adj (e a) (e b) := by
    by_contra no
    let R := Finset.univ.erase (f a)
    let P : Finset V := {e a,e b}
    have hp (x : V) (hx : x ∈ P) : ∃ w : W, e w = x ∧ f w = f a := by
      simp only [P,Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨a,rfl,rfl⟩
      · exact ⟨b,rfl,hab.symm⟩
    have hR (x : V) (hx : x ∈ P) (y : V) (hy : y ∈ reps R) :
        x ≠ y ∧ ¬ G.Adj x y := by
      obtain ⟨w,rfl,hw⟩ := hp _ hx
      obtain ⟨c,hc',rfl⟩ := Finset.mem_image.mp hy
      have hn' : f w ≠ f (r c) := fun h =>
        (Finset.mem_erase.mp hc').1 ((hr c).symm.trans (h.symm.trans hw))
      exact ⟨fun h => hn' (congrArg f (he h)), fun h => hn' (same _ _ h)⟩
    have hd' : Disjoint P (reps R) := Finset.disjoint_left.mpr fun x hx hy =>
      (hR x hx x hy).1 rfl
    have hI : ∀ x ∈ P ∪ reps R, ∀ y ∈ P ∪ reps R, ¬ G.Adj x y := by
      intro x hx y hy
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · simp only [P,Finset.mem_insert,Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact fun h => h.ne rfl
        · exact no
        · exact fun h => no h.symm
        · exact fun h => h.ne rfl
      · exact (hR _ hx _ hy).2
      · exact fun h => (hR _ hy _ hx).2 h.symm
      · exact rep_free R x hx y hy
    have hcard := independent_bound G hd _ hI
    rw [Finset.card_union_of_disjoint hd',rep_size,show P.card = 2 by simp [P,he.ne hne],
      show R.card = Fintype.card C - 1 from
        (Finset.card_erase_of_mem (Finset.mem_univ (f a))).trans (by rw [Finset.card_univ])] at hcard
    omega
  have hf : Function.Injective f := by
    intro a b hab
    by_contra hne
    have ha : f a ∈ H.oddComponents := by rw [hall]; exact Set.mem_univ _
    change Odd (f a).supp.ncard at ha
    have hpair : (f a).supp = {a,b} := by
      ext y
      change f y = f a ↔ y = a ∨ y = b
      constructor
      · intro hy
        by_cases hya : y = a
        · exact .inl hya
        by_cases hyb : y = b
        · exact .inr hyb
        exact (ht y a b (hclique y a hy hya) (hclique y b (hy.trans hab) hyb)
          (hclique a b hab hne)).elim
      · rintro (rfl|rfl)
        · rfl
        · exact hab.symm
    rw [hpair,Set.ncard_pair hne,Nat.odd_iff] at ha
    omega
  have := Fintype.card_le_of_injective f hf
  omega

set_option maxHeartbeats 650000 in
theorem finish_pairs
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (s : Finset V) (m : ℕ) (hm : 2*s.card + 4*q ≤ 6*m+5)
    (ht : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G.Adj i j → G.Adj i k → ¬ G.Adj j k) :
    ∃ c : s → Fin m, ∀ x y, x ≠ y → c x = c y → G.Adj x.val y.val := by
  classical
  let T := G.comap (fun i : s => i.val)
  have bound (W : Type) [Fintype W] (H : SimpleGraph W) (u : W → s)
      (hu : Function.Injective u) (hmap : ∀ i j, T.Adj (u i) (u j) → H.Adj i j) :
      Fintype.card W + H.oddComponents.ncard ≤ 2*m := by
    let e := fun i => (u i).val
    have he : Function.Injective e := Subtype.val_injective.comp hu
    have hb := triangle_free_bound G hd W H e he hmap
      (fun i j k => ht _ (u i).property _ (u j).property _ (u k).property)
    have hn : Fintype.card W ≤ s.card := by
      simpa using Fintype.card_le_of_injective u hu
    have parity := odd_ncard_oddComponents H
    rw [Nat.card_eq_fintype_card, Nat.odd_iff, Nat.odd_iff] at parity
    omega
  have hb := bound s T id Function.injective_id (fun _ _ h => h)
  obtain ⟨c, hc, _⟩ := pair_with_dummies T m (by omega) bound
  exact ⟨c, hc⟩

set_option maxHeartbeats 900000 in
/-- Remove a triangle for the price of one color. The numerical
condition is invariant under this operation. -/
theorem cover_subset
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (s : Finset V) (m : ℕ) (hm : 2*s.card + 4*q ≤ 6*m+5) :
    ∃ c : V → ℕ, (∀ x ∈ s, c x < m) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → G.Adj x y := by
  classical
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases ht : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G.Adj i j → G.Adj i k → ¬ G.Adj j k
    · obtain ⟨c,hc⟩ := finish_pairs G hd s m hm ht
      refine ⟨fun x => if hx : x ∈ s then (c ⟨x,hx⟩).val else 0, ?_, ?_⟩
      · intro x hx
        simp only [dif_pos hx]
        exact (c _).isLt
      · intro x hx y hy hxy he
        simp only [dif_pos hx,dif_pos hy] at he
        exact hc ⟨x,hx⟩ ⟨y,hy⟩ (fun h => hxy (congrArg Subtype.val h)) (Fin.ext he)
    push Not at ht
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := ht
    let L : Finset V := {i,j,k}
    have hL : L ⊆ s := by
      intro x hx
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have size : L.card = 3 := by simp [L,hij.ne,hik.ne,hjk.ne]
    have hfree (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (hne : x ≠ y) : G.Adj x y := by
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | exact hij | exact hik | exact hjk |
          exact hij.symm | exact hik.symm | exact hjk.symm
    have hw := Finset.card_sdiff_add_card_eq_card hL
    obtain ⟨c,hc,hcol⟩ := ih (m-1) (by omega) (s \ L) (by omega)
    refine ⟨fun x => if x ∈ L then m-1 else c x, ?_, ?_⟩
    · intro x hx
      dsimp only
      split
      · omega
      · have := hc x (Finset.mem_sdiff.mpr ⟨hx, by assumption⟩)
        omega
    · intro x hx y hy hxy he
      dsimp only at he
      by_cases hxl : x ∈ L
      · rw [if_pos hxl] at he
        by_cases hyl : y ∈ L
        · exact hfree x hxl y hyl hxy
        rw [if_neg hyl] at he
        exact ((hc y (Finset.mem_sdiff.mpr ⟨hy,hyl⟩)).ne he.symm).elim
      rw [if_neg hxl] at he
      have hx' := Finset.mem_sdiff.mpr (show x ∈ s ∧ x ∉ L from ⟨hx,hxl⟩)
      by_cases hyl : y ∈ L
      · rw [if_pos hyl] at he
        exact ((hc x hx').ne he).elim
      rw [if_neg hyl] at he
      exact hcol x hx' y (Finset.mem_sdiff.mpr ⟨hy,hyl⟩) hxy he

/-- A bound on the number of disjoint cliques needed to cover a graph
from a lower bound on maximum degrees in its induced subgraphs. -/
theorem triple_cover [Fintype V]
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (m : ℕ) (hm : 2*Fintype.card V + 4*q ≤ 6*m+5) :
    ∃ c : V → Fin m, ∀ i j, i ≠ j → c i = c j → G.Adj i j := by
  obtain ⟨c,hc,hcol⟩ := cover_subset G hd Finset.univ m (by simpa using hm)
  exact ⟨fun x => ⟨c x,hc x (Finset.mem_univ _)⟩, fun x y he h =>
    hcol x (Finset.mem_univ _) y (Finset.mem_univ _) he (congrArg Fin.val h)⟩

end Cliques

section Signs
variable {V : Type} [Fintype V] [DecidableEq V]

lemma lower_rayleigh {M : Matrix V V ℝ} (h : M.IsHermitian) (w : V → ℝ) (b : ℝ)
    (hm : ∀ i, b ≤ h.eigenvalues i) : b * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w) := by
  have hs : Mᵀ = M := by simpa [IsHermitian] using h
  calc
    _ = ∑ i, b * (((h.eigenvectorBasis i : V → ℝ) ⬝ᵥ w) *
        (w ⬝ᵥ (h.eigenvectorBasis i : V → ℝ))) := by rw [← Finset.mul_sum, real_parseval]
    _ ≤ ∑ i, ((h.eigenvectorBasis i : V → ℝ) ⬝ᵥ (M *ᵥ w)) *
        (w ⬝ᵥ (h.eigenvectorBasis i : V → ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      let v : V → ℝ := h.eigenvectorBasis i
      have hi : v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) := symm_sum M hs v w
      rw [hi,h.mulVec_eigenvectorBasis, dotProduct_smul,smul_eq_mul,
        dotProduct_comm (h.eigenvectorBasis i : V → ℝ) w, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm i) (mul_self_nonneg _)
    _ = _ := real_parseval h _ _

set_option maxHeartbeats 600000 in
/-- The presence of a negative eigenvalue leaves at most d+1 positive
ones. For each positive eigenvalue, complete a square about t. -/
theorem negative_budget (S : Matrix V V ℝ) (h : S.IsHermitian)
    (d : ℕ) (hr : S.rank ≤ d+2) (t : ℝ) (ht : 0 ≤ t)
    (i : V) (hi : h.eigenvalues i < 0) :
    h.eigenvalues i ^ 2 - 2*t*h.eigenvalues i ≤
      (S*S).trace - 2*t*S.trace + t^2*((d : ℝ)+1) := by
  classical
  let p (j : V) : ℝ := if 0 < h.eigenvalues j then 1 else 0
  have hs : (S*S).trace = ∑ j, h.eigenvalues j ^ 2 := by
    conv_lhs => rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    simp [Matrix.trace_diagonal,sq]
  have hlt : (Finset.univ.filter (fun j => 0 < h.eigenvalues j)).card < S.rank := by
    rw [h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    apply Finset.card_lt_card
    constructor
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt (Finset.mem_filter.mp hj).2⟩
    · intro hsub
      have hh := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi.ne⟩)
      exact hi.not_ge (Finset.mem_filter.mp hh).2.le
  have hp : ∑ j, p j ≤ (d : ℝ) + 1 := by
    simp only [p, Finset.sum_boole]
    exact_mod_cast (show (Finset.univ.filter (fun j => 0 < h.eigenvalues j)).card ≤ d+1 by omega)
  let E := fun j => h.eigenvalues j ^ 2 - 2*t*h.eigenvalues j + t^2*p j
  have hn (j : V) (_ : j ∈ Finset.univ) : 0 ≤ E j := by
    dsimp only [E,p]
    split
    · nlinarith only [sq_nonneg (h.eigenvalues j - t)]
    · rename_i hj
      nlinarith only [sq_nonneg (h.eigenvalues j), mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp hj)]
  have hsum : E i ≤ ∑ j, E j := Finset.single_le_sum hn (Finset.mem_univ i)
  have hei : E i = h.eigenvalues i ^ 2 - 2*t*h.eigenvalues i := by
    simp [E,p,hi.not_gt]
  rw [hei] at hsum
  refine hsum.trans ?_
  dsimp only [E]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hs, h.trace_eq_sum_eigenvalues]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (sq_nonneg _))

lemma sign_moments (S : Matrix V V ℝ) (h : S.IsHermitian) (z : ℝ)
    (hd : ∀ i, S i i = z) (ho : ∀ i j, i ≠ j → S i j ^ 2 = 1) :
    S.trace = (Fintype.card V : ℝ) * z ∧
    (S*S).trace = (Fintype.card V : ℝ)*(z^2+(Fintype.card V : ℝ)-1) := by
  constructor
  · simp [Matrix.trace,hd]
  have he (i j : V) : S i j * S j i = (if i = j then z^2-1 else 0) + 1 := by
    have hij : S j i = S i j := by simpa using congrArg (fun N => N i j) h.eq
    rw [hij, ← sq]
    split
    · subst j; rw [hd]; ring
    · rw [ho i j (by assumption),zero_add]
  have he' (i : V) : (S*S) i i = z^2 + (Fintype.card V : ℝ) - 1 := by
    simp [Matrix.mul_apply,he,Finset.sum_add_distrib]
    ring
  simp [Matrix.trace,he']
  ring

set_option maxHeartbeats 800000 in
/-- Applying the Rayleigh bound to indicator vectors forces a high
degree vertex in every induced subgraph. -/
theorem degree_bound (S : Matrix V V ℝ) (h : S.IsHermitian)
    (G : SimpleGraph V) [DecidableRel G.Adj] (z u : ℝ) (q : ℕ)
    (hp : z+1+u < (q : ℝ)+1)
    (hd : ∀ i, S i i = z) (ho : ∀ i j, i ≠ j → S i j = if G.Adj i j then 1 else -1)
    (heig : ∀ i, -u ≤ h.eigenvalues i) (s : Finset V) (hne : s.Nonempty) :
    ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card := by
  classical
  let w : V → ℝ := fun i => if i ∈ s then 1 else 0
  have dot (v : V → ℝ) : w ⬝ᵥ v = ∑ i ∈ s, v i := by
    simp only [dotProduct,w,ite_mul,one_mul,zero_mul,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
  have norm : w ⬝ᵥ w = (s.card : ℝ) := by
    rw [dot]
    have hw (i : V) (hi : i ∈ s) : w i = 1 := if_pos hi
    rw [Finset.sum_congr rfl hw]
    simp
  have form (i j : V) : S i j = (if j = i then z+1 else 0) +
      2*(if G.Adj i j then (1 : ℝ) else 0) - 1 := by
    by_cases hij : j = i
    · subst j
      simp [hd]
    rw [ho i j (Ne.symm hij), if_neg hij]
    split <;> norm_num
  have row (i : V) (hi : i ∈ s) :
      (S *ᵥ w) i = z+1+2*((s.filter (G.Adj i)).card : ℝ) - (s.card : ℝ) := by
    change (S i) ⬝ᵥ w = _
    rw [dotProduct_comm, dot]
    simp_rw [form]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_boole]
    simp [hi]
  by_contra! bad
  have hb := lower_rayleigh h w (-u) heig
  rw [norm,dot] at hb
  have hl : (∑ i ∈ s, (S *ᵥ w) i) < ∑ _i ∈ s, (-u) := by
    refine Finset.sum_lt_sum_of_nonempty hne (fun i hi => ?_)
    rw [row i hi]
    have hh : (q : ℝ)+2*((s.filter (G.Adj i)).card : ℝ)+1 ≤ (s.card : ℝ) := by
      exact_mod_cast (show q+2*(s.filter (G.Adj i)).card+1 ≤ s.card from bad i hi)
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hl
  exact (not_lt_of_ge hb) hl

/-- A real-valued test, valid for every order and rank. No assumption
on sphericity or regularity is needed. -/
theorem sign_cover (S : Matrix V V ℝ) (h : S.IsHermitian)
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hr : S.rank ≤ d+2)
    (z : ℝ) (hd : ∀ i, S i i = z) (ho : ∀ i j, i ≠ j → S i j = if G.Adj i j then 1 else -1)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (q m : ℕ) (hp : z+1+u < (q : ℝ)+1)
    (hm : 2*Fintype.card V + 4*q ≤ 6*m+5)
    (hb : let n : ℝ := Fintype.card V
          n*(z^2+n-1) - 2*t*(n*z) + t^2*((d : ℝ)+1) ≤ u^2 + 2*t*u) :
    ∃ c : V → Fin m, ∀ i j, i ≠ j → c i = c j → G.Adj i j := by
  obtain ⟨h1,h2⟩ := sign_moments S h z hd (fun i j hij => by
    rw [ho i j hij]
    split <;> norm_num)
  refine triple_cover G (q := q) ?_ m hm
  apply degree_bound S h G z u q hp hd ho
  intro i
  by_contra! hi
  have hl := negative_budget S h d hr t ht i (by linarith)
  rw [h1,h2] at hl
  have hlt : u^2 + 2*t*u < h.eigenvalues i ^ 2 - 2*t*h.eigenvalues i := by
    nlinarith only [mul_pos (show 0 < -h.eigenvalues i - u by linarith)
      (show 0 < -h.eigenvalues i + u + 2*t by linarith)]
  exact hlt.not_ge (hl.trans hb)

end Signs

section Geometry

set_option maxHeartbeats 700000 in
/-- Colorability from a scalar inequality involving only the dimension,
the cardinality and the two-distance parameter. The auxiliary variables
t and u choose the square center and a lower spectral bound. -/
theorem geometric_cover {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hrel : (k : ℝ) * a^2 + b^2 = k * b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (q : ℕ)
    (hp : 2*(k : ℝ)+u < (q : ℝ)+1)
    (hm : 2*X.card + 4*q ≤ 6*(d+1)+5)
    (hb : let n : ℝ := X.card
          let z : ℝ := 2*(k : ℝ)-1
          n*(z^2+n-1) - 2*t*(n*z) + t^2*((d : ℝ)+1) ≤ u^2 + 2*t*u) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  classical
  let z : ℝ := 2*k-1
  let G : SimpleGraph X :=
    { Adj := fun i j => dist i.val j.val = a
      symm := ⟨fun i j h => (_root_.dist_comm j.val i.val).trans h⟩
      loopless := ⟨fun i h => ha.ne (by simpa using h)⟩ }
  let S : Matrix X X ℝ := Matrix.of fun i j =>
    z - 2 / (b^2-a^2) * dist i.val j.val ^ 2
  have hS : S.IsHermitian := by
    ext i j
    simp [S, _root_.dist_comm j.val i.val]
  obtain ⟨l,r,v,w,hform⟩ := distance_form (fun i : X => i.val) z (2/(b^2-a^2))
  have hr : S.rank ≤ d+2 := affine_rank S l r v w hform
  have hz : z+1+u < (q : ℝ)+1 := by dsimp [z]; linarith
  have ho (i j : X) (hij : i ≠ j) :
      S i j = if G.Adj i j then 1 else -1 := by
    have hg : 0 < b^2 - a^2 := by nlinarith
    have hratio : (k : ℝ) * (b^2-a^2) = b^2 := by linarith
    have hk : (k : ℝ) = b^2 / (b^2-a^2) := (eq_div_iff hg.ne').mpr hratio
    rcases he i.val i.property j.val j.property (fun h => hij (Subtype.ext h)) with h | h
    · rw [if_pos (show G.Adj i j from h)]
      simp only [S,Matrix.of_apply,h,z,hk]
      field_simp
      ring
    · rw [if_neg (show ¬ G.Adj i j from fun ha' => hab.ne ((show dist i.val j.val = a from ha').symm.trans h))]
      simp only [S,Matrix.of_apply,h,z,hk]
      ring
  obtain ⟨c,hc⟩ := sign_cover S hS G d hr z (by simp [S]) ho t u ht hu q (d+1) hz
    (by simpa using hm) (by simpa only [Fintype.card_coe] using hb)
  refine ⟨c, fun i j h heq => ?_⟩
  have hij : i ≠ j := by
    rintro rfl
    rw [_root_.dist_self] at h
    exact (ha.trans hab).ne h
  exact hab.ne ((show dist i.val j.val = a from hc i j hij heq).symm.trans h)

/-- A one-variable test obtained by taking t = 2(2k-1). -/
theorem square_test {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (hk : 0 < k) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hrel : (k : ℝ)*a^2+b^2 = k*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b)
    (u : ℕ) (hm : 2*X.card + 4*(2*k+u) ≤ 6*(d+1)+5)
    (hb : let n : ℝ := X.card
          let z : ℝ := 2*(k : ℝ)-1
          n*(n-1-3*z^2) + 4*z^2*((d : ℝ)+1) ≤ (u : ℝ)^2 + 4*z*u) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  refine geometric_cover X k a b ha hab hrel he (2*(2*(k:ℝ)-1)) u
    (by linarith) (by positivity) (2*k+u) (by push_cast; linarith) hm ?_
  dsimp only at hb ⊢
  linarith only [hb]

/-- This additionally treats the smaller cardinalities at or above the
first order not covered by the pairing theorem for k = 6. -/
theorem cover_six_small {d : ℕ} (hd : d ≤ 63) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hl : 124 ≤ X.card) (hu : X.card ≤ 2*d+2)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 6*a^2+b^2 = 6*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  have hl' : (124:ℝ) ≤ X.card := by exact_mod_cast hl
  have hu' : (X.card:ℝ) ≤ 128 := by exact_mod_cast (show X.card ≤ 128 by omega)
  have hdec := mul_nonneg (sub_nonneg.mpr hl') (show 0 ≤ 240-(X.card:ℝ) by linarith)
  by_cases h : d = 63
  · subst d
    refine square_test X 6 (by decide) a b ha hab (by norm_num; exact hrel) he 20 (by omega) ?_
    norm_num
    linarith only [hdec]
  · have hd' : (d:ℝ) ≤ 62 := by exact_mod_cast (show d ≤ 62 by omega)
    refine square_test X 6 (by decide) a b ha hab (by norm_num; exact hrel) he 13 (by omega) ?_
    norm_num
    linarith only [hdec,hd']

end Geometry

/-- The first possible order 28 for k=3 is also covered at d=13. -/
theorem cover_three_28 (X : Finset (EuclideanSpace ℝ (Fin 13))) (hx : X.card = 28)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 3*a^2+b^2 = 3*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (13+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  refine geometric_cover X 3 a b ha hab (by norm_num; exact hrel) he
    10 (5/2) (by norm_num) (by norm_num) 8 (by norm_num) (by omega) ?_
  norm_num [hx]

/-- For k=4 this covers the first dimension and all but one order
in the second dimension in the smaller cardinality range. -/
theorem cover_four_small {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hl : 52 ≤ X.card) (hu : X.card ≤ 2*d+2) (hd : d ≤ 26)
    (hn : d = 26 → X.card ≠ 52)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 4*a^2+b^2 = 4*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  rcases (show d = 25 ∨ d = 26 by omega) with h | h
  · subst d
    have hx : X.card = 52 := by omega
    refine square_test X 4 (by decide) a b ha hab (by norm_num; exact hrel) he
      4 (by omega) ?_
    norm_num [hx]
  · subst d
    rcases (show X.card = 53 ∨ X.card = 54 by have := hn rfl; omega) with hx | hx
    · refine geometric_cover X 4 a b ha hab (by norm_num; exact hrel) he
        14 (15/2) (by norm_num) (by norm_num) 15 (by norm_num) (by omega) ?_
      norm_num [hx]
    · refine geometric_cover X 4 a b ha hab (by norm_num; exact hrel) he
        14 (13/2) (by norm_num) (by norm_num) 14 (by norm_num) (by omega) ?_
      norm_num [hx]

/-- At k=5 the same method includes the whole smaller range up to d=43. -/
theorem cover_five_small {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hl : 84 ≤ X.card) (hu : X.card ≤ 2*d+2) (hd : d ≤ 43)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 5*a^2+b^2 = 5*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  let q := 3*d-(20+X.card)
  have hq : (q:ℝ)+20+X.card = 3*d := by
    exact_mod_cast (show q+20+X.card = 3*d by dsimp [q]; omega)
  have hlo : (41:ℝ) ≤ d := by exact_mod_cast (show 41 ≤ d by omega)
  have hhi : (d:ℝ) ≤ 43 := by exact_mod_cast hd
  have hn : (84:ℝ) ≤ X.card := by exact_mod_cast hl
  have hn' : (X.card:ℝ) ≤ 88 := by exact_mod_cast (show X.card ≤ 88 by omega)
  refine geometric_cover X 5 a b ha hab (by norm_num; exact hrel) he
    18 (3*(d:ℝ)-291/10-X.card) (by norm_num) (by linarith) q
    (by norm_num; linarith) (by dsimp [q]; omega) ?_
  norm_num
  nlinarith only [mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ (1331:ℝ)/5-6*d by linarith),
    mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ (2538:ℝ)/5-9*d by linarith)]

/-- Optimizing the square center in the spectral estimate gives a
necessary condition on the order of any counterexample. -/
theorem obstruction {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (hk : 0 < k) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hrel : (k : ℝ) * a^2 + b^2 = k * b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b)
    (bad : ¬ ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y)
    (q : ℕ) (u : ℝ) (hu : 0 ≤ u) (hp : 2*(k:ℝ)+u < (q:ℝ)+1)
    (hm : 2*X.card + 4*q ≤ 6*(d+1)+5) :
    let n : ℝ := X.card
    let z : ℝ := 2*(k:ℝ)-1
    (n*z+u)^2 + ((d:ℝ)+1)*u^2 < ((d:ℝ)+1)*n*(z^2+n-1) := by
  let n : ℝ := X.card
  let z : ℝ := 2*(k:ℝ)-1
  let t := (n*z+u)/((d:ℝ)+1)
  have hd : 0 < (d:ℝ)+1 := by positivity
  have ht : t*((d:ℝ)+1) = n*z+u := div_mul_cancel₀ _ hd.ne'
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hn : 0 ≤ n := by dsimp [n]; positivity
  change (n*z+u)^2 + ((d:ℝ)+1)*u^2 < ((d:ℝ)+1)*n*(z^2+n-1)
  by_contra! hb
  apply bad
  refine geometric_cover X k a b ha hab hrel he t u (by unfold t; positivity) hu q hp hm ?_
  change n*(z^2+n-1) - 2*t*(n*z) + t^2*((d:ℝ)+1) ≤ u^2 + 2*t*u
  apply le_of_mul_le_mul_left _ hd
  have hid : ((d:ℝ)+1)*(n*(z^2+n-1) - 2*t*(n*z) + t^2*((d:ℝ)+1)) -
      ((d:ℝ)+1)*(u^2+2*t*u) =
      ((d:ℝ)+1)*n*(z^2+n-1) - (n*z+u)^2 - ((d:ℝ)+1)*u^2 +
        (t*((d:ℝ)+1) - (n*z+u))^2 := by ring
  rw [ht,sub_self] at hid
  linarith only [hid,hb]

/-!
## Equality case of the clique-cover estimate
All graph bounds in this section are independent of Euclidean geometry.
We improve the bound by one color in the divisible case when every
point outside a maximum independent set sees four of its vertices.
-/
section Equality
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {q : ℕ}

omit [DecidableRel G.Adj] in
lemma singletons (s : Finset V) (m : ℕ) (h : s.card ≤ m) : (∃ c : V → ℕ, (∀ x ∈ s, c x < m) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → G.Adj x y) := by
  classical
  let c := s.equivFin
  refine ⟨fun x => if hx : x ∈ s then (c ⟨x,hx⟩).val else 0, ?_, ?_⟩
  · intro x hx
    simp only [dif_pos hx]
    exact (c _).isLt.trans_le h
  · intro x hx y hy hne he
    simp only [dif_pos hx,dif_pos hy] at he
    exact (hne (congrArg Subtype.val (c.injective (Fin.ext he)))).elim

omit [DecidableRel G.Adj] in
lemma restore (s L : Finset V) (m : ℕ) (hm : 0 < m)
    (hf : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → G.Adj x y)
    (hc : (∃ c : V → ℕ, (∀ x ∈ (s \ L), c x < (m-1)) ∧
      ∀ x ∈ (s \ L), ∀ y ∈ (s \ L), x ≠ y → c x = c y → G.Adj x y)) : (∃ c : V → ℕ, (∀ x ∈ s, c x < m) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → G.Adj x y) := by
  obtain ⟨c,hc,hcol⟩ := hc
  refine ⟨fun x => if x ∈ L then m-1 else c x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · omega
    · have := hc x (Finset.mem_sdiff.mpr ⟨hx, by assumption⟩)
      omega
  · intro x hx y hy hxy he
    dsimp only at he
    by_cases hxl : x ∈ L
    · rw [if_pos hxl] at he
      by_cases hyl : y ∈ L
      · exact hf x hxl y hyl hxy
      rw [if_neg hyl] at he
      exact ((hc y (Finset.mem_sdiff.mpr ⟨hy,hyl⟩)).ne he.symm).elim
    rw [if_neg hxl] at he
    have hx' := Finset.mem_sdiff.mpr (show x ∈ s ∧ x ∉ L from ⟨hx,hxl⟩)
    by_cases hyl : y ∈ L
    · rw [if_pos hyl] at he
      exact ((hc x hx').ne he).elim
    rw [if_neg hyl] at he
    exact hcol x hx' y (Finset.mem_sdiff.mpr ⟨hy,hyl⟩) hxy he

omit [DecidableRel G.Adj] in
lemma restore_pair (s : Finset V) (m : ℕ) (hm : 0 < m) (i j : V)
    (hi : i ∈ s) (hj : j ∈ s) (hij : G.Adj i j)
    (hc : (∃ c : V → ℕ, (∀ x ∈ (s \ {i,j}), c x < (m-1)) ∧
      ∀ x ∈ (s \ {i,j}), ∀ y ∈ (s \ {i,j}), x ≠ y → c x = c y → G.Adj x y)) : (∃ c : V → ℕ, (∀ x ∈ s, c x < m) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → G.Adj x y) := by
  refine restore G s {i,j} m hm ?_ hc
  intro x hx y hy hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hne rfl).elim
  · exact hij
  · exact hij.symm
  · exact (hne rfl).elim

omit [DecidableRel G.Adj] in
lemma remove_pair_size (s : Finset V) (i j : V)
    (hi : i ∈ s) (hj : j ∈ s) (hij : G.Adj i j) :
    (s \ {i,j}).card + 2 = s.card := by
  have hs : ({i,j} : Finset V) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  simpa [hij.ne] using Finset.card_sdiff_add_card_eq_card hs

lemma choose_neighbor (h : (∀ I : Finset V, I.card = q → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
    ∀ v, v ∉ I → 4 ≤ (I.filter (G.Adj v)).card)) (I : Finset V) (hi : I.card = q)
    (hi' : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (v : V) (hv : v ∉ I)
    (S : Finset V) (hs : S.card < 4) :
    ∃ x ∈ I, G.Adj v x ∧ x ∉ S := by
  obtain ⟨x,hx,hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (hs.trans_le (h I hi hi' v hv))
  exact ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2,hx'⟩

set_option maxHeartbeats 550000 in
/-- In the last step either we can match a pair outside the triangle,
or its complement is independent and the triangle can be rewired to
three disjoint pairs. -/
lemma last_triangle (h : (∀ I : Finset V, I.card = q → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
    ∀ v, v ∉ I → 4 ≤ (I.filter (G.Adj v)).card)) (hq : 3 ≤ q) (s : Finset V)
    (hsize : s.card = q+3) (i j k : V) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (hij : G.Adj i j) (hik : G.Adj i k) (hjk : G.Adj j k) : (∃ c : V → ℕ, (∀ x ∈ s, c x < q) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → G.Adj x y) := by
  classical
  let L : Finset V := {i,j,k}
  let I := s \ L
  have hL : L ⊆ s := by
    intro x hx
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have size : L.card = 3 := by simp [L,hij.ne,hik.ne,hjk.ne]
  have hI : I.card = q := by
    have hw := Finset.card_sdiff_add_card_eq_card hL
    unfold I
    omega
  by_cases hi' : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y
  · have hnone (x : V) (hx : x ∈ L) : x ∉ I := fun h => (Finset.mem_sdiff.mp h).2 hx
    obtain ⟨a,ha,hia,_⟩ := choose_neighbor G h I hI hi' i (hnone i (by simp [L])) ∅ (by simp)
    obtain ⟨b,hb,hjb,hba⟩ := choose_neighbor G h I hI hi' j (hnone j (by simp [L])) {a} (by simp)
    obtain ⟨c,hc,hkc,hcab⟩ := choose_neighbor G h I hI hi' k (hnone k (by simp [L])) {a,b}
      (by have := Finset.card_insert_le a ({b} : Finset V); simp only [Finset.card_singleton] at this; omega)
    have hb' : b ∈ s ∧ b ≠ i ∧ b ≠ j ∧ b ≠ k := by simpa [I,L] using hb
    have hc' : c ∈ s ∧ c ≠ i ∧ c ≠ j ∧ c ≠ k := by simpa [I,L] using hc
    have ha' : a ∈ s ∧ a ≠ i ∧ a ≠ j ∧ a ≠ k := by simpa [I,L] using ha
    simp only [Finset.mem_singleton] at hba
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hcab
    let T := s \ {i,a}
    let U := T \ {j,b}
    have hj' : j ∈ T := by simp [T,hj,hij.ne.symm,ha'.2.2.1.symm]
    have hbT : b ∈ T := by simp [T,hb'.1,hb'.2.1,hba]
    have hkU : k ∈ U := by simp [U,T,hk,hik.ne.symm,hjk.ne.symm,ha'.2.2.2.symm,hb'.2.2.2.symm]
    have hcU : c ∈ U := by simp [U,T,hc'.1,hc'.2.1,hc'.2.2.1,hcab.1,hcab.2]
    refine restore_pair G s q (by omega) i a hi ha'.1 hia ?_
    refine restore_pair G T (q-1) (by omega) j b hj' hbT hjb ?_
    refine restore_pair G U (q-1-1) (by omega) k c hkU hcU hkc ?_
    apply singletons
    have h1 : T.card + 2 = s.card := remove_pair_size G s i a hi ha'.1 hia
    have h2 : U.card + 2 = T.card := remove_pair_size G T j b hj' hbT hjb
    have h3 := remove_pair_size G U k c hkU hcU hkc
    omega
  push Not at hi'
  obtain ⟨v,hv,w,hw,hvw⟩ := hi'
  have hfree (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (hne : x ≠ y) : G.Adj x y := by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | exact hij | exact hik | exact hjk |
        exact hij.symm | exact hik.symm | exact hjk.symm
  refine restore G s L q (by omega) hfree ?_
  refine restore_pair G I (q-1) (by omega) v w hv hw hvw ?_
  apply singletons
  have := remove_pair_size G I v w hv hw hvw
  omega

set_option maxHeartbeats 1300000 in
/-- In a triangle-free restriction, all neighbors of a vertex and one
representative of each other component form an independent set. This
also works for the component relation of a supergraph H. -/
theorem strict_remainder (hnear : (∀ I : Finset V, I.card = q → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
    ∀ v, v ∉ I → 4 ≤ (I.filter (G.Adj v)).card))
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (W : Type) [Fintype W] (H : SimpleGraph W) (e : W → V) (he : Function.Injective e)
    (hmap : ∀ i j, G.Adj (e i) (e j) → H.Adj i j)
    (ht : ∀ i j k, G.Adj (e i) (e j) → G.Adj (e i) (e k) → ¬ G.Adj (e j) (e k)) :
    q < Fintype.card W → Fintype.card W + 3 * H.oddComponents.ncard < 4*q := by
  intro hw
  classical
  let C := H.ConnectedComponent
  letI : Fintype C := Fintype.ofFinite C
  let f : W → C := H.connectedComponentMk
  have onto : Function.Surjective f := fun c => c.exists_rep
  choose r hr using onto
  have hi : Function.Injective r := Function.RightInverse.injective hr
  have hi' : Function.Injective (e ∘ r) := he.comp hi
  have same (i j : W) (ha : G.Adj (e i) (e j)) : f i = f j :=
    ConnectedComponent.connectedComponentMk_eq_of_adj (hmap i j ha)
  let reps (s : Finset C) := s.image (e ∘ r)
  have rep_size (s : Finset C) : (reps s).card = s.card :=
    Finset.card_image_of_injective _ hi'
  have rep_free (s : Finset C) (i : V) (hi0 : i ∈ reps s) (j : V) (hj : j ∈ reps s) :
      ¬ G.Adj i j := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi0
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    intro hab
    have heq : a = b := (hr a).symm.trans ((same _ _ hab).trans (hr b))
    subst b
    exact hab.ne rfl
  have hc := independent_bound G hd _ (rep_free Finset.univ)
  rw [rep_size, Finset.card_univ] at hc
  have ho : H.oddComponents.ncard ≤ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  let U := Finset.univ.image e
  have hU : U.card = Fintype.card W := (Finset.card_image_of_injective _ he).trans Finset.card_univ
  rcases U.eq_empty_or_nonempty with h0 | hn
  · rw [h0, Finset.card_empty] at hU
    omega
  obtain ⟨v, hv, hdeg⟩ := hd U hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  let N := U.filter (G.Adj (e i))
  let T := Finset.univ.erase (f i)
  have hN (x : V) (hx : x ∈ N) : ∃ j : W, e j = x ∧ G.Adj (e i) (e j) := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h1
    exact ⟨j,rfl,h2⟩
  have hcros (x : V) (hx : x ∈ N) (y : V) (hy : y ∈ reps T) : x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨j,rfl,hij⟩ := hN x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    have hne : f j ≠ f (r a) := fun h =>
      (Finset.mem_erase.mp ha).1 ((hr a).symm.trans (h.symm.trans (same i j hij).symm))
    exact ⟨fun h => hne (congrArg f (he h)), fun h => hne (same _ _ h)⟩
  have hdisj : Disjoint N (reps T) := Finset.disjoint_left.mpr fun x hx hy =>
    (hcros x hx x hy).1 rfl
  have hfree : ∀ x ∈ N ∪ reps T, ∀ y ∈ N ∪ reps T, ¬ G.Adj x y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨j,rfl,hij⟩ := hN x hx
      obtain ⟨k,rfl,hik⟩ := hN y hy
      exact ht i j k hij hik
    · exact (hcros x hx y hy).2
    · exact fun h => (hcros y hy x hx).2 h.symm
    · exact rep_free T x hx y hy
  have hj := independent_bound G hd _ hfree
  have hJ : (N ∪ reps T).card = N.card + (Fintype.card C - 1) := by
    rw [Finset.card_union_of_disjoint hdisj, rep_size]
    dsimp only [T]
    rw [Finset.card_erase_of_mem (Finset.mem_univ (f i)), Finset.card_univ]
  change U.card ≤ q + 2*N.card at hdeg
  by_contra! fail
  have hq : (N ∪ reps T).card = q := by omega
  have hnot : e i ∉ N ∪ reps T := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_filter.mp h).2.ne rfl
    · obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp h
      exact (Finset.mem_erase.mp ha).1 ((hr a).symm.trans (congrArg f (he heq)))
  have hsub : (N ∪ reps T).filter (G.Adj (e i)) ⊆ N := by
    intro y hy
    obtain ⟨hy',hadj⟩ := Finset.mem_filter.mp hy
    rcases Finset.mem_union.mp hy' with hy' | hy'
    · exact hy'
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy'
      exact ((Finset.mem_erase.mp ha).1 ((hr a).symm.trans (same _ _ hadj).symm)).elim
  have := (hnear _ hq hfree (e i) hnot).trans (Finset.card_le_card hsub)
  omega

set_option maxHeartbeats 700000 in
theorem strict_pairs
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (hnear : (∀ I : Finset V, I.card = q → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
    ∀ v, v ∉ I → 4 ≤ (I.filter (G.Adj v)).card)) (s : Finset V) (m : ℕ)
    (hm : s.card+2*q = 3*m+3) (hs : q < s.card)
    (ht : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G.Adj i j → G.Adj i k → ¬ G.Adj j k) :
    (∃ c : V → ℕ, (∀ x ∈ s, c x < m) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → G.Adj x y) := by
  classical
  let T := G.comap (fun i : s => i.val)
  have bound (W : Type) [Fintype W] (H : SimpleGraph W) (u : W → s)
      (hu : Function.Injective u) (hmap : ∀ i j, T.Adj (u i) (u j) → H.Adj i j) :
      Fintype.card W + H.oddComponents.ncard ≤ 2*m := by
    let e := fun i => (u i).val
    have he : Function.Injective e := Subtype.val_injective.comp hu
    have htri (i j k : W) := ht _ (u i).property _ (u j).property _ (u k).property
    have hb := triangle_free_bound G hd W H e he hmap htri
    have hb' := strict_remainder G hnear hd W H e he hmap htri
    have hn : Fintype.card W ≤ s.card := by
      simpa using Fintype.card_le_of_injective u hu
    have parity := odd_ncard_oddComponents H
    rw [Nat.card_eq_fintype_card,Nat.odd_iff,Nat.odd_iff] at parity
    omega
  have hb := bound s T id Function.injective_id (fun _ _ h => h)
  obtain ⟨c,hc,_⟩ := pair_with_dummies T m (by omega) bound
  refine ⟨fun x => if hx : x ∈ s then (c ⟨x,hx⟩).val else 0, ?_, ?_⟩
  · intro x hx
    simp only [dif_pos hx]
    exact (c _).isLt
  · intro x hx y hy hxy he
    simp only [dif_pos hx,dif_pos hy] at he
    exact hc ⟨x,hx⟩ ⟨y,hy⟩ (fun h => hxy (congrArg Subtype.val h)) (Fin.ext he)

theorem strict_subset
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (hnear : (∀ I : Finset V, I.card = q → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
    ∀ v, v ∉ I → 4 ≤ (I.filter (G.Adj v)).card)) (hq : 3 ≤ q)
    (s : Finset V) (m : ℕ) (hm : s.card+2*q = 3*m+3) (hs : q < s.card) :
    (∃ c : V → ℕ, (∀ x ∈ s, c x < m) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → G.Adj x y) := by
  classical
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases ht : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G.Adj i j → G.Adj i k → ¬ G.Adj j k
    · exact strict_pairs G hd hnear s m hm hs ht
    push Not at ht
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := ht
    by_cases he : s.card = q+3
    · have : m = q := by omega
      subst m
      exact last_triangle G hnear hq s he i j k hi hj hk hij hik hjk
    let L : Finset V := {i,j,k}
    have hL : L ⊆ s := by
      intro x hx
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have size : L.card = 3 := by simp [L,hij.ne,hik.ne,hjk.ne]
    have hfree (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (hne : x ≠ y) : G.Adj x y := by
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | exact hij | exact hik | exact hjk |
          exact hij.symm | exact hik.symm | exact hjk.symm
    have hw := Finset.card_sdiff_add_card_eq_card hL
    exact restore G s L m (by omega) hfree
      (ih (m-1) (by omega) (s \ L) (by omega) (by omega))

theorem strict_cover [Fintype V]
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (hnear : (∀ I : Finset V, I.card = q → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
    ∀ v, v ∉ I → 4 ≤ (I.filter (G.Adj v)).card)) (hq : 3 ≤ q) (m : ℕ)
    (hm : Fintype.card V+2*q = 3*m+3) (hs : q < Fintype.card V) :
    ∃ c : V → Fin m, ∀ i j, i ≠ j → c i = c j → G.Adj i j := by
  obtain ⟨c,hc,hcol⟩ := strict_subset G hd hnear hq Finset.univ m
    (by simpa using hm) (by simpa using hs)
  exact ⟨fun x => ⟨c x,hc x (Finset.mem_univ _)⟩, fun x y he h =>
    hcol x (Finset.mem_univ _) y (Finset.mem_univ _) he (congrArg Fin.val h)⟩

end Equality

section Near
variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 600000 in
/-- Test the Rayleigh quotient on the union of a q-point independent
set and a single outside vertex. Every incident short edge contributes
four more to the quadratic form than a long pair. -/
theorem independent_extension (S : Matrix V V ℝ) (h : S.IsHermitian)
    (G : SimpleGraph V) [DecidableRel G.Adj] (z u : ℝ) (q : ℕ)
    (hd : ∀ i, S i i = z) (ho : ∀ i j, i ≠ j → S i j = if G.Adj i j then 1 else -1)
    (heig : ∀ i, -u ≤ h.eigenvalues i)
    (gap : 12 < ((q:ℝ)+1)*(q-z-u)) : (∀ I : Finset V, I.card = q → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
    ∀ v, v ∉ I → 4 ≤ (I.filter (G.Adj v)).card) := by
  classical
  intro I hI hfree v hv
  let J := insert v I
  let w : V → ℝ := fun i => if i ∈ J then 1 else 0
  have dot (b : V → ℝ) : w ⬝ᵥ b = ∑ i ∈ J, b i := by
    simp only [dotProduct,w,ite_mul,one_mul,zero_mul,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
  have norm : w ⬝ᵥ w = (q:ℝ)+1 := by
    rw [dot]
    have hw (i : V) (hi : i ∈ J) : w i = 1 := if_pos hi
    rw [Finset.sum_congr rfl hw]
    simp [J,Finset.card_insert_of_notMem hv,hI]
  have row (i : V) : (S *ᵥ w) i = ∑ j ∈ J, S i j := by
    change S i ⬝ᵥ w = _
    rw [dotProduct_comm, dot]
  have hdiag (i : V) (hi : i ∈ I) : ∑ j ∈ I, S i j = z+1-(q:ℝ) := by
    have form (j : V) (hj : j ∈ I) : S i j = (if j=i then z+1 else 0) - 1 := by
      by_cases hij : j = i
      · subst j
        simp [hd]
      rw [ho i j (Ne.symm hij),if_neg (hfree i hi j hj),if_neg hij]
      norm_num
    rw [Finset.sum_congr rfl form,Finset.sum_sub_distrib]
    simp [hi,hI]
  have hcross : ∑ j ∈ I, S v j = 2*((I.filter (G.Adj v)).card:ℝ) - q := by
    have form (j : V) (hj : j ∈ I) :
        S v j = 2*(if G.Adj v j then (1:ℝ) else 0)-1 := by
      rw [ho v j (fun he => hv (he.symm ▸ hj))]
      split <;> norm_num
    rw [Finset.sum_congr rfl form,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole]
    simp [hI]
  have hquad : w ⬝ᵥ (S *ᵥ w) = ((q:ℝ)+1)*(z-(q:ℝ)) +
      4*((I.filter (G.Adj v)).card:ℝ) := by
    rw [dot]
    simp_rw [row]
    have hs (i) : S i v = S v i := by simpa using congrArg (fun N => N v i) h.eq
    dsimp only [J]
    rw [Finset.sum_insert hv,Finset.sum_insert hv,hd,hcross]
    simp_rw [Finset.sum_insert hv,hs]
    rw [Finset.sum_add_distrib,hcross, Finset.sum_congr rfl hdiag,Finset.sum_const,
      nsmul_eq_mul,hI]
    ring
  have hb := lower_rayleigh h w (-u) heig
  rw [norm,hquad] at hb
  by_contra! hlt
  have hh : ((I.filter (G.Adj v)).card:ℝ) ≤ 3 := by
    exact_mod_cast (show (I.filter (G.Adj v)).card ≤ 3 by omega)
  linarith only [hb,hh,gap]

theorem strict_sign (S : Matrix V V ℝ) (h : S.IsHermitian)
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hr : S.rank ≤ d+2)
    (z : ℝ) (hd : ∀ i, S i i = z) (ho : ∀ i j, i ≠ j → S i j = if G.Adj i j then 1 else -1)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (q : ℕ) (hq : 3 ≤ q)
    (hp : z+1+u < (q : ℝ)+1)
    (gap : 12 < ((q:ℝ)+1)*(q-z-u))
    (hm : Fintype.card V + 2*q = 3*(d+1)+3) (hs : q < Fintype.card V)
    (hb : let n : ℝ := Fintype.card V
          n*(z^2+n-1) - 2*t*(n*z) + t^2*((d : ℝ)+1) ≤ u^2 + 2*t*u) :
    ∃ c : V → Fin (d+1), ∀ i j, i ≠ j → c i = c j → G.Adj i j := by
  obtain ⟨h1,h2⟩ := sign_moments S h z hd (fun i j hij => by
    rw [ho i j hij]
    split <;> norm_num)
  have heig (i : V) : -u ≤ h.eigenvalues i := by
    by_contra! hi
    have hl := negative_budget S h d hr t ht i (by linarith)
    rw [h1,h2] at hl
    have hlt : u^2 + 2*t*u < h.eigenvalues i ^ 2 - 2*t*h.eigenvalues i := by
      nlinarith only [mul_pos (show 0 < -h.eigenvalues i - u by linarith)
        (show 0 < -h.eigenvalues i + u + 2*t by linarith)]
    exact hlt.not_ge (hl.trans hb)
  exact strict_cover G (degree_bound S h G z u q hp hd ho heig)
    (independent_extension S h G z u q hd ho heig gap) hq _ hm hs
end Near

set_option maxHeartbeats 700000 in
/-- One fewer color at the equality boundary. -/
theorem strict_geometric {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hrel : (k : ℝ) * a^2 + b^2 = k * b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (q : ℕ)
    (hp : 2*(k : ℝ)+u < (q : ℝ)+1)
    (hq : 3 ≤ q) (hs : q < X.card) (gap : 12 < ((q:ℝ)+1)*(q-(2*(k:ℝ)-1)-u))
    (hm : X.card + 2*q = 3*(d+1)+3)
    (hb : let n : ℝ := X.card
          let z : ℝ := 2*(k : ℝ)-1
          n*(z^2+n-1) - 2*t*(n*z) + t^2*((d : ℝ)+1) ≤ u^2 + 2*t*u) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  classical
  let z : ℝ := 2*k-1
  let G : SimpleGraph X :=
    { Adj := fun i j => dist i.val j.val = a
      symm := ⟨fun i j h => (_root_.dist_comm j.val i.val).trans h⟩
      loopless := ⟨fun i h => ha.ne (by simpa using h)⟩ }
  let S : Matrix X X ℝ := Matrix.of fun i j =>
    z - 2 / (b^2-a^2) * dist i.val j.val ^ 2
  have hS : S.IsHermitian := by
    ext i j
    simp [S, _root_.dist_comm j.val i.val]
  obtain ⟨l,r,v,w,hform⟩ := distance_form (fun i : X => i.val) z (2/(b^2-a^2))
  have hr : S.rank ≤ d+2 := affine_rank S l r v w hform
  have hz : z+1+u < (q : ℝ)+1 := by dsimp [z]; linarith
  have ho (i j : X) (hij : i ≠ j) :
      S i j = if G.Adj i j then 1 else -1 := by
    have hg : 0 < b^2 - a^2 := by nlinarith
    have hratio : (k : ℝ) * (b^2-a^2) = b^2 := by linarith
    have hk : (k : ℝ) = b^2 / (b^2-a^2) := (eq_div_iff hg.ne').mpr hratio
    rcases he i.val i.property j.val j.property (fun h => hij (Subtype.ext h)) with h | h
    · rw [if_pos (show G.Adj i j from h)]
      simp only [S,Matrix.of_apply,h,z,hk]
      field_simp
      ring
    · rw [if_neg (show ¬ G.Adj i j from fun ha' => hab.ne ((show dist i.val j.val = a from ha').symm.trans h))]
      simp only [S,Matrix.of_apply,h,z,hk]
      ring
  obtain ⟨c,hc⟩ := strict_sign S hS G d hr z (by simp [S]) ho t u ht hu q hq hz gap
    (by simpa using hm) (by simpa using hs) (by simpa only [Fintype.card_coe] using hb)
  refine ⟨c, fun i j h heq => ?_⟩
  have hij : i ≠ j := by
    rintro rfl
    rw [_root_.dist_self] at h
    exact (ha.trans hab).ne h
  exact hab.ne ((show dist i.val j.val = a from hc i j hij heq).symm.trans h)

/-- The remaining k=4 order in dimension 26. -/
theorem four_boundary (X : Finset (EuclideanSpace ℝ (Fin 26))) (hx : X.card = 52)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 4*a^2+b^2 = 4*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (26+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  refine strict_geometric X 4 a b ha hab (by norm_num; exact hrel) he 14 (207/25)
    (by norm_num) (by norm_num) 16 (by norm_num) (by decide)
    (by omega) (by norm_num) (by omega) ?_
  norm_num [hx]

/-- The order 90 in dimension 44. -/
theorem five_boundary (X : Finset (EuclideanSpace ℝ (Fin 44))) (hx : X.card = 90)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 5*a^2+b^2 = 5*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (44+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  refine strict_geometric X 5 a b ha hab (by norm_num; exact hrel) he 18 (72/5)
    (by norm_num) (by norm_num) 24 (by norm_num) (by decide)
    (by omega) (by norm_num) (by omega) ?_
  norm_num [hx]


/-- The parameter k=3, starting at dimension 14. -/
def H1 : Prop :=
  ∀ d : ℕ, 14 ≤ d → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    d+2 ≤ X.card → X.card ≤ 2*d+2 → 28 ≤ X.card →
    (∀ (q : ℕ) (u : ℝ), 0 ≤ u → 6+u < (q:ℝ)+1 → 2*X.card+4*q ≤ 6*(d+1)+5 →
      let n : ℝ := X.card
      (n*5+u)^2 + ((d:ℝ)+1)*u^2 < ((d:ℝ)+1)*n*(5^2+n-1)) →
    ∀ a b : ℝ, 0 < a → a < b → 3*a^2+b^2 = 3*b^2 →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      let A : X → X → ℝ := fun i j => if dist i.val j.val = a then 1 else 0
      54 ≤ (∑ i, ∑ j, ∑ l, A i j * A j l * A l i) →
      ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y

/-- k=4 or k=5, starting at dimensions 27 and 44 respectively. -/
def H2 : Prop :=
  ∀ d : ℕ, 27 ≤ d → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    d+2 ≤ X.card → X.card ≤ 2*d+2 →
    ∀ k : ℕ, 4 ≤ k → k ≤ 5 → (k = 5 → 44 ≤ d) →
      (k = 5 → d = 44 → X.card ≤ 89) → 4*k*(k-1)+4 ≤ X.card →
    (∀ (q : ℕ) (u : ℝ), 0 ≤ u → 2*(k:ℝ)+u < (q:ℝ)+1 → 2*X.card+4*q ≤ 6*(d+1)+5 →
      let n : ℝ := X.card
      let z : ℝ := 2*(k:ℝ)-1
      (n*z+u)^2 + ((d:ℝ)+1)*u^2 < ((d:ℝ)+1)*n*(z^2+n-1)) →
    ∀ a b : ℝ, 0 < a → a < b → (k:ℝ)*a^2+b^2 = k*b^2 →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      let A : X → X → ℝ := fun i j => if dist i.val j.val = a then 1 else 0
      2*(k:ℝ)^3 ≤ (∑ i, ∑ j, ∑ l, A i j * A j l * A l i) →
      ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y

theorem necessary (h : OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro d hd hu X hx hy hn _ a b ha hab hrel he
    have hh := h d (by omega) hu X hx hy 3 (by decide) (by decide) hn a b ha hab
      (by norm_num; exact hrel) he
    norm_num at hh ⊢
    exact hh
  intro d hd hu X hx hy k hk hk' _ _ hn _
  exact h d (by omega) hu X hx hy k (by omega) (by omega) hn

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2.H2 := by
  intro first rest d hd hu X hx hy k hk hk' hn a b ha hab hrel he
  dsimp only
  intro ht
  by_contra bad
  have hob := obstruction X k (by omega) a b ha hab hrel he bad
  by_cases h6 : k = 6
  · subst k
    norm_num at hn hrel
    exact bad (cover_six_small hu X hn hy a b ha hab hrel he)
  by_cases h3 : k = 3
  · subst k
    norm_num at hn hrel hob ht
    by_cases low : d ≤ 13
    · have h : d = 13 := by omega
      subst d
      exact bad (cover_three_28 X (by omega) a b ha hab hrel he)
    apply bad
    refine first d (by omega) hu X hx hy hn ?_ a b ha hab hrel he ?_
    · norm_num
      exact hob
    · norm_num
      exact ht
  have h4 : k = 4 → 27 ≤ d := by
    rintro rfl
    norm_num at hn hrel
    by_contra! low
    by_cases h : d = 26 ∧ X.card = 52
    · obtain ⟨rfl,hh⟩ := h
      exact bad (four_boundary X hh a b ha hab hrel he)
    exact bad (cover_four_small X hn hy (by omega) (by omega) a b ha hab hrel he)
  have h5 : k = 5 → 44 ≤ d := by
    rintro rfl
    norm_num at hn hrel
    by_contra! low
    exact bad (cover_five_small X hn hy (by omega) a b ha hab hrel he)
  have h90 : k = 5 → d = 44 → X.card ≤ 89 := by
    rintro rfl rfl
    norm_num at hrel
    by_contra! low
    exact bad (five_boundary X (by omega) a b ha hab hrel he)
  exact bad (rest d (by omega) hu X hx hy k (by omega) (by omega) h5 h90 hn hob
    a b ha hab hrel he ht)

theorem characterization : OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2.H2 ↔ H1 ∧ H2 :=
  ⟨necessary, fun h => main h.1 h.2⟩

end OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2_H2_R1
