import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2
import Mathlib

/-!
Reduce absorption for oriented families of orders to weighted half-coverage
and a local rounding problem for two nested samples in one color.

Double the weight of each missed vertex at every step. Eight rounds per
vertex plus eight extra suffice for a uniform quarter-coverage guarantee. Refine by a
frequent color and keep the sample witnessing that frequency. Once a
color repeats, the older sample covers every member of every set in
the newer sample frequently in that same color. Thus rounding is needed
only on the resulting class, with both samples available. A greedy
argument using vertex multiplicities in the second sample settles
the case when its average set size is at most the number of colors.
-/

namespace OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2_H1_R3

open Finset
open scoped Classical

variable {V : Type} {k : ℕ}

private def Joint (R : Fin k → V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ c, ¬ R c x y

private def Hit (R : Fin k → V → V → Prop) (c : Fin k) (x : V) (S : Finset V) : Prop :=
  ∃ y ∈ S, x = y ∨ R c x y

private def Oriented (R : Fin k → V → V → Prop) : Prop :=
  (∀ c x y z, R c x y → R c y z → R c x z) ∧
  ∀ c d x y, R c x y → ¬ R d y x

private noncomputable def countHits (p : Finset V → Prop) (L : List (Finset V)) : ℕ :=
  L.countP (fun S => decide (p S))

private lemma count_cons (p : Finset V → Prop) (S : Finset V) (L : List (Finset V)) :
    countHits p (S :: L) = (if p S then 1 else 0) + countHits p L := by
  simp [countHits, List.countP_cons, add_comm]

private def Frequent (R : Fin k → V → V → Prop) (c : Fin k) (L : List (Finset V)) (x : V) : Prop :=
  L.length ≤ 4 * k * countHits (Hit R c x) L

private def Covered (R : Fin k → V → V → Prop) (n : ℕ) (U : Finset V) : Prop :=
  ∃ I : Fin n → Finset V, (∀ i, Joint R (I i)) ∧ ∀ x ∈ U, ∃ i c, Hit R c x (I i)

/-- A joint antichain catching half of any given integral weight. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ (V : Type) [Fintype V] (R : Fin k → V → V → Prop),
    Oriented R → ∀ (U : Finset V) (w : V → ℕ),
    ∃ S ⊆ U, Joint R S ∧
      (∑ x ∈ U, w x) ≤ 2 * ∑ x ∈ U, if ∃ c, Hit R c x S then w x else 0

/-- Round a single color with two successive frequency certificates.
The second list consists entirely of frequent vertices of the first,
and its average set size exceeds the number of colors. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, ∀ (V : Type) [Fintype V] (R : Fin k → V → V → Prop),
    Oriented R → ∀ (c : Fin k) (A B : List (Finset V)),
    0 < A.length → 0 < B.length →
    (∀ S ∈ A, Joint R S) → (∀ S ∈ B, Joint R S ∧ ∀ y ∈ S, Frequent R c A y) →
    k * B.length < (∑ y : V, countHits (fun S => y ∈ S) B) →
    ∀ U : Finset V, (∀ x ∈ U, Frequent R c A x ∧ Frequent R c B x) → Covered R n U

section Sampling

private noncomputable def weight (R : Fin k → V → V → Prop)
    (L : List (Finset V)) (x : V) : ℕ :=
  2 ^ (L.length - countHits (fun S => ∃ c, Hit R c x S) L)

private lemma hits_le (p : Finset V → Prop) (L : List (Finset V)) :
    countHits p L ≤ L.length := by
  induction L with
  | nil => simp [countHits]
  | cons S L ih =>
    rw [count_cons, List.length_cons]
    split <;> omega

private lemma update (R : Fin k → V → V → Prop) (L : List (Finset V))
    (S : Finset V) (x : V) :
    weight R (S :: L) x + (if ∃ c, Hit R c x S then weight R L x else 0) =
      2 * weight R L x := by
  have h := hits_le (fun T => ∃ c, Hit R c x T) L
  unfold weight
  rw [count_cons, List.length_cons]
  by_cases hx : ∃ c, Hit R c x S
  · simp only [if_pos hx, Nat.add_comm 1, Nat.add_sub_add_right]
    omega
  · simp only [if_neg hx, zero_add, add_zero]
    rw [show L.length + 1 - countHits (fun T => ∃ c, Hit R c x T) L =
      L.length - countHits (fun T => ∃ c, Hit R c x T) L + 1 by omega, pow_succ, mul_comm]

private lemma build [Fintype V] (h : H1) (hk : 3 ≤ k)
    (R : Fin k → V → V → Prop) (hr : Oriented R) (U : Finset V) (t : ℕ) :
    ∃ L : List (Finset V), L.length = t ∧ (∀ S ∈ L, Joint R S ∧ S ⊆ U) ∧
      2 ^ t * (∑ x ∈ U, weight R L x) ≤ 3 ^ t * U.card := by
  induction t with
  | zero => exact ⟨[], rfl, by simp, by simp [weight]⟩
  | succ t ih =>
    obtain ⟨L, hl, hj, hw⟩ := ih
    obtain ⟨S, hs, hsj, hhalf⟩ := h k hk V R hr U (weight R L)
    refine ⟨S :: L, by simp [hl], ?_, ?_⟩
    · intro T ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hsj, hs⟩
      · exact hj T ht
    have e := Finset.sum_congr (s₁ := U) rfl (fun x _ => update R L S x)
    rw [sum_add_distrib, ← mul_sum] at e
    have step : 2 * (∑ x ∈ U, weight R (S :: L) x) ≤ 3 * (∑ x ∈ U, weight R L x) := by
      omega
    rw [pow_succ, pow_succ, mul_assoc]
    refine (Nat.mul_le_mul_left _ step).trans ?_
    rw [← mul_assoc, mul_comm (2 ^ t), mul_assoc, mul_comm (3 ^ t), mul_assoc]
    exact Nat.mul_le_mul_left _ hw

private lemma coverage [Fintype V] (h : H1) (hk : 3 ≤ k)
    (R : Fin k → V → V → Prop) (hr : Oriented R) (U : Finset V) :
    ∃ L : List (Finset V), 0 < L.length ∧ (∀ S ∈ L, Joint R S ∧ S ⊆ U) ∧
      ∀ x ∈ U, L.length ≤ 4 * countHits (fun T => ∃ c, Hit R c x T) L := by
  let m := U.card + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨L, hl, hj, hw⟩ := build h hk R hr U (8 * m)
  refine ⟨L, by omega, hj, ?_⟩
  intro x hx
  by_contra hbad
  have hlo : 2 ^ (6 * m) ≤ weight R L x := by
    unfold weight
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hcard : U.card ≤ 2 ^ m := by
    have := Nat.lt_two_pow_self (n := m)
    omega
  have hh : (2 ^ 14 : ℕ) ^ m ≤ (3 ^ 8 * 2 : ℕ) ^ m := by
    calc
      _ = 2 ^ (8 * m) * 2 ^ (6 * m) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (8 * m) * (∑ y ∈ U, weight R L y) :=
        Nat.mul_le_mul_left _ (hlo.trans (single_le_sum (fun _ _ => Nat.zero_le _) hx))
      _ ≤ 3 ^ (8 * m) * U.card := hw
      _ ≤ 3 ^ (8 * m) * 2 ^ m := Nat.mul_le_mul_left _ hcard
      _ = _ := by rw [mul_pow, ← pow_mul]
  exact (not_le_of_gt (Nat.pow_lt_pow_left (by decide : 3 ^ 8 * 2 < 2 ^ 14) hm.ne')) hh

private lemma union_bound (R : Fin k → V → V → Prop) (x : V) (L : List (Finset V)) :
    countHits (fun S => ∃ c, Hit R c x S) L ≤ ∑ c, countHits (Hit R c x) L := by
  induction L with
  | nil => simp [countHits]
  | cons S L ih =>
    simp only [count_cons, sum_add_distrib]
    apply Nat.add_le_add _ ih
    split
    · rename_i e
      obtain ⟨c, hc⟩ := e
      have hu := single_le_sum (s := (univ : Finset (Fin k)))
        (f := fun i => if Hit R i x S then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ c)
      simpa only [if_pos hc] using hu
    · exact Nat.zero_le _

private lemma some_color (R : Fin k → V → V → Prop) (x : V) (L : List (Finset V))
    (h : L.length ≤ 4 * countHits (fun S => ∃ c, Hit R c x S) L) (hk : 3 ≤ k) :
    ∃ c, Frequent R c L x := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨c, _, hc⟩ := exists_max_image (univ : Finset (Fin k))
    (fun i => countHits (Hit R i x) L) univ_nonempty
  refine ⟨c, ?_⟩
  unfold Frequent
  rw [mul_assoc]
  apply h.trans
  apply Nat.mul_le_mul_left
  apply (union_bound R x L).trans
  simpa using (sum_le_sum hc : ∑ i, countHits (Hit R i x) L ≤ ∑ _i : Fin k, countHits (Hit R c x) L)

private lemma pad {R : Fin k → V → V → Prop} {m n : ℕ} {U : Finset V}
    (hm : m ≤ n) (h : Covered R m U) : Covered R n U := by
  obtain ⟨I, hj, hd⟩ := h
  refine ⟨fun i => if hi : i.val < m then I ⟨i.val, hi⟩ else ∅, ?_, ?_⟩
  · intro i
    dsimp
    split
    · exact hj _
    · simp [Joint]
  · intro x hx
    obtain ⟨i,c,hit⟩ := hd x hx
    refine ⟨Fin.castLE hm i,c,?_⟩
    simpa only [Fin.val_castLE, dif_pos i.isLt, Fin.eta] using hit

private lemma best_sample (R : Fin k → V → V → Prop) (c : Fin k)
    (A : List (Finset V)) (ha : 0 < A.length) (U : Finset V)
    (hf : ∀ y ∈ U, Frequent R c A y) (w : V → ℕ) :
    ∃ S ∈ A, (∑ y ∈ U, w y) ≤ 4 * k * ∑ y ∈ U.filter (fun y => Hit R c y S), w y := by
  let score (S : Finset V) := ∑ y ∈ U.filter (fun y => Hit R c y S), w y
  obtain ⟨T, ht⟩ := List.exists_mem_of_ne_nil A (show A ≠ [] by intro e; simp [e] at ha)
  obtain ⟨S,hs,hm⟩ := exists_max_image A.toFinset score ⟨T, List.mem_toFinset.mpr ht⟩
  refine ⟨S,List.mem_toFinset.mp hs,?_⟩
  have aux (L : List (Finset V)) (hl : ∀ T ∈ L, T ∈ A) :
      (∑ y ∈ U, countHits (Hit R c y) L * w y) ≤ L.length * score S := by
    induction L with
    | nil => simp [countHits]
    | cons T L ih =>
      simp only [count_cons, add_mul, sum_add_distrib, List.length_cons, Nat.succ_mul]
      rw [add_comm (L.length * score S)]
      apply Nat.add_le_add _ (ih (fun X hx => hl X (List.mem_cons_of_mem T hx)))
      have hh := hm T (List.mem_toFinset.mpr (hl T List.mem_cons_self))
      simpa only [score, sum_filter, ite_mul, one_mul, zero_mul, zero_add] using hh
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = ∑ y ∈ U, A.length * w y := mul_sum _ _ _
    _ ≤ ∑ y ∈ U, 4 * k * (countHits (Hit R c y) A * w y) := by
      apply sum_le_sum
      intro y hy
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (hf y hy)
    _ ≤ 4 * k * (A.length * score S) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (aux A (fun _ h => h))
    _ = _ := by rw [mul_left_comm]

/-- Greedily chosen samples leave at most the fraction D/(D+t) of
the original weight uncovered, where D is the inverse frequency. -/
private lemma greedy (R : Fin k → V → V → Prop) (c : Fin k)
    (A : List (Finset V)) (ha : 0 < A.length) (w : V → ℕ)
    (t : ℕ) (U : Finset V) (hf : ∀ y ∈ U, Frequent R c A y) :
    ∃ (I : Fin t → Finset V) (E : Finset V), (∀ i, I i ∈ A) ∧
      (∀ y ∈ U, y ∈ E ∨ ∃ i, Hit R c y (I i)) ∧
      (4*k+t) * (∑ y ∈ E, w y) ≤ 4*k * (∑ y ∈ U, w y) := by
  induction t generalizing U with
  | zero =>
    exact ⟨Fin.elim0, U, fun i => Fin.elim0 i, fun _ hy => Or.inl hy, le_rfl⟩
  | succ t ih =>
    obtain ⟨S,hs,hh⟩ := best_sample R c A ha U hf w
    let P := fun y => Hit R c y S
    let W := U.filter (fun y => ¬ P y)
    obtain ⟨I,E,hi,he,hw⟩ := ih W (fun y hy => hf y (mem_filter.mp hy).1)
    refine ⟨Fin.cons S I,E,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hs
      | succ j => simpa using hi j
    · intro y hy
      by_cases h : P y
      · exact Or.inr ⟨0,by simpa using h⟩
      rcases he y (mem_filter.mpr ⟨hy,h⟩) with e | ⟨i,h⟩
      · exact Or.inl e
      · exact Or.inr ⟨i.succ,by simpa using h⟩
    · have splitSum : (∑ y ∈ U.filter P, w y) + (∑ y ∈ W, w y) = ∑ y ∈ U, w y :=
        sum_filter_add_sum_filter_not U P w
      change (∑ y ∈ U, w y) ≤ 4*k * ∑ y ∈ U.filter P, w y at hh
      have hle : (∑ y ∈ E, w y) ≤ ∑ y ∈ U, w y := by
        by_cases hk : k = 0
        · subst k; exact Fin.elim0 c
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*k by omega)
        exact (Nat.mul_le_mul_right _ (Nat.le_add_right (4*k) t)).trans
          (hw.trans (Nat.mul_le_mul_left _ (by omega)))
      have eq := congrArg (fun n => 4*k*n) splitSum
      rw [mul_add] at eq
      rw [← Nat.add_assoc, Nat.succ_mul]
      omega

private lemma small_samples [Fintype V] (R : Fin k → V → V → Prop) (hr : Oriented R)
    (c : Fin k) (A B : List (Finset V)) (ha : 0 < A.length) (hb : 0 < B.length)
    (hj : ∀ S ∈ A, Joint R S) (hf : ∀ S ∈ B, Joint R S ∧ ∀ y ∈ S, Frequent R c A y)
    (small : (∑ y : V, countHits (fun S => y ∈ S) B) ≤ k * B.length)
    (U : Finset V) (hu : ∀ x ∈ U, Frequent R c A x ∧ Frequent R c B x) :
    Covered R (4*k*(4*k)*k) U := by
  let w (y : V) := countHits (fun S => y ∈ S) B
  let T := univ.filter (Frequent R c A)
  let t := 4*k*(4*k)*k
  obtain ⟨I,E,hi,he,hw⟩ := greedy R c A ha w t T (fun _ hy => (mem_filter.mp hy).2)
  refine ⟨I,fun i => hj _ (hi i),?_⟩
  intro x hx
  by_contra bad
  have bound (L : List (Finset V)) (hl : ∀ S ∈ L, S ∈ B) :
      countHits (Hit R c x) L ≤ ∑ y ∈ E, countHits (fun S => y ∈ S) L := by
    induction L with
    | nil => simp [countHits]
    | cons S L ih =>
      simp only [count_cons, sum_add_distrib]
      apply Nat.add_le_add _ (ih fun Z hz => hl Z (List.mem_cons_of_mem S hz))
      split
      · rename_i h
        obtain ⟨y,hy,hxy⟩ := h
        have hT : y ∈ T := mem_filter.mpr ⟨mem_univ _,(hf S (hl S List.mem_cons_self)).2 y hy⟩
        rcases he y hT with e | ⟨i,z,hz,hyz⟩
        · refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) e)
          split
          · exact le_rfl
          · rename_i hno
            exact (hno hy).elim
        · apply False.elim
          apply bad
          refine ⟨i,c,z,hz,?_⟩
          rcases hxy with rfl | hxy
          · exact hyz
          rcases hyz with rfl | hyz
          · exact Or.inr hxy
          exact Or.inr (hr.1 c x y z hxy hyz)
      · exact Nat.zero_le _
  have lo : B.length ≤ 4*k * ∑ y ∈ E, w y :=
    (hu x hx).2.trans (Nat.mul_le_mul_left _ (bound B (fun _ h => h)))
  have up : (∑ y ∈ T, w y) ≤ k * B.length :=
    (sum_le_sum_of_subset (subset_univ T)).trans small
  have hk : 0 < 4*k := by have := c.isLt; omega
  have hp : 0 < ∑ y ∈ E, w y := Nat.pos_of_mul_pos_left (hb.trans_le lo)
  have final : (4*k+t) * (∑ y ∈ E, w y) ≤ t * (∑ y ∈ E, w y) := by
    refine hw.trans ((Nat.mul_le_mul_left _ (up.trans (Nat.mul_le_mul_left _ lo))).trans ?_)
    unfold t
    exact le_of_eq (by ring)
  rw [add_mul] at final
  exact (Nat.not_lt_of_ge final) (Nat.lt_add_of_pos_left (Nat.mul_pos hk hp))

private lemma combine {R : Fin k → V → V → Prop} {n : ℕ} {U : Finset V}
    (T : Fin k → Finset V) (hu : ∀ x ∈ U, ∃ c, x ∈ T c) (h : ∀ c, Covered R n (T c)) :
    Covered R (k * n) U := by
  unfold Covered at h
  choose I hj hd using h
  let e : Fin k × Fin n ≃ Fin (k * n) := finProdFinEquiv
  refine ⟨fun i => I (e.symm i).1 (e.symm i).2, fun _ => hj _ _, ?_⟩
  intro x hx
  obtain ⟨c,hc⟩ := hu x hx
  obtain ⟨i,j,hij⟩ := hd c x hc
  exact ⟨e (c,i), j, by simpa only [Equiv.symm_apply_apply] using hij⟩

private def budget (k n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => k * (n + budget k n d)

/-- The colors outside D already have a sample certifying every vertex in U.
Each descent removes one fresh color, so every branch rounds within k+1 levels. -/
private lemma refine_classes [Fintype V] (h : H1) (hk : 3 ≤ k)
    (R : Fin k → V → V → Prop) (hr : Oriented R) (n : ℕ)
    (rounding : ∀ (c : Fin k) (A B : List (Finset V)),
      0 < A.length → 0 < B.length →
      (∀ S ∈ A, Joint R S) → (∀ S ∈ B, Joint R S ∧ ∀ y ∈ S, Frequent R c A y) →
      ∀ U : Finset V, (∀ x ∈ U, Frequent R c A x ∧ Frequent R c B x) → Covered R n U)
    (d : ℕ) (D : Finset (Fin k)) (hd : D.card < d) (U : Finset V)
    (past : ∀ c ∉ D, ∃ A : List (Finset V), 0 < A.length ∧
      (∀ S ∈ A, Joint R S) ∧ ∀ x ∈ U, Frequent R c A x) :
    Covered R (budget k n d) U := by
  induction d generalizing D U with
  | zero => omega
  | succ d ih =>
    obtain ⟨B,hb,hj,hf⟩ := coverage h hk R hr U
    let T := fun c => U.filter (Frequent R c B)
    rw [budget]
    apply combine T
    · intro x hx
      obtain ⟨c,hc⟩ := some_color R x B (hf x hx) hk
      exact ⟨c, mem_filter.mpr ⟨hx,hc⟩⟩
    intro c
    have sub : T c ⊆ U := filter_subset _ _
    have freq (x) (hx : x ∈ T c) : Frequent R c B x := (mem_filter.mp hx).2
    by_cases hc : c ∈ D
    · apply pad (Nat.le_add_left _ _)
      apply ih (D.erase c) (by rw [card_erase_of_mem hc]; have := card_pos.mpr ⟨c,hc⟩; omega)
      intro i hi
      by_cases eq : i = c
      · subst i
        exact ⟨B,hb,fun S hs => (hj S hs).1,freq⟩
      obtain ⟨A,ha,hs,hy⟩ := past i (fun hi' => hi (mem_erase.mpr ⟨eq,hi'⟩))
      exact ⟨A,ha,hs, fun x hx => hy x (sub hx)⟩
    · obtain ⟨A,ha,hs,hy⟩ := past c hc
      apply pad (Nat.le_add_right _ _)
      exact rounding c A B ha hb hs
        (fun S hS => ⟨(hj S hS).1, fun y hY => hy y ((hj S hS).2 hY)⟩)
        (T c) (fun x hx => ⟨hy x (sub hx),freq x hx⟩)

end Sampling

theorem main : H1 → H2 → OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2.H1 := by
  intro h1 h2 k hk
  obtain ⟨n, hn⟩ := h2 k hk
  refine ⟨budget k (n + 4*k*(4*k)*k) (k+1), ?_⟩
  intro V _ A _ _ noOpp
  let R := fun i => Relation.TransGen (A i)
  have hr : Oriented R :=
    ⟨fun _ _ _ _ hxy hyz => hxy.trans hyz,
     fun i j x y hxy hyx => noOpp ⟨i,j,x,y,hxy,hyx⟩⟩
  have cover : Covered R (budget k (n + 4*k*(4*k)*k) (k+1)) univ := by
    refine refine_classes h1 hk R hr _ ?_ (k+1) univ (by simp) univ (by simp)
    intro c A B ha hb hj hf U hu
    by_cases big : k * B.length < (∑ y : V, countHits (fun S => y ∈ S) B)
    · exact pad (Nat.le_add_right _ _) (hn V R hr c A B ha hb hj hf big U hu)
    · exact pad (Nat.le_add_left _ _) (small_samples R hr c A B ha hb hj hf (le_of_not_gt big) U hu)
  obtain ⟨I,hj,hd⟩ := cover
  refine ⟨fun i => (I i : Set V),fun i => hj i,?_⟩
  intro x
  obtain ⟨i,c,y,hy,hxy⟩ := hd x (mem_univ _)
  have hm : y ∈ ⋃ i, (I i : Set V) := Set.mem_iUnion.mpr ⟨i,hy⟩
  rcases hxy with rfl | e
  · exact Or.inl hm
  · exact Or.inr ⟨y,hm,c,e⟩

end OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2_H1_R3
