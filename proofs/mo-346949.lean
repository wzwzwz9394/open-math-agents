import OMAStatements.S_mo_346949
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

namespace MO346949Proof

open OMA.S_mo_346949
open scoped BigOperators

/-! ### Part 1: General Root-System Machinery -/

inductive IsMatRoot {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℤ) :
    (α → ℤ) → Prop
  | simple (i : α) : IsMatRoot A (Pi.single i 1)
  | refl (i : α) {v : α → ℤ} (hv : IsMatRoot A v) : IsMatRoot A (simpleRefl A i v)

def matPosRoots {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℤ) : Set (α → ℤ) :=
  {v | IsMatRoot A v ∧ (∀ k, 0 ≤ v k) ∧ v ≠ 0}

lemma isRoot_support (T : SimpleType) (J : Finset (Fin (T.rank + 1))) {v}
    (hv : IsRoot T J v) : ∀ k, k ∉ J → v k = 0 := by
  induction hv with
  | @simple i hi =>
      intro k hk
      exact Pi.single_eq_of_ne (fun h : k = i => hk (h ▸ hi)) 1
  | @refl i hi v _ ih =>
      intro k hk
      simp only [simpleRefl, Function.update_of_ne (fun h : k = i => hk (h ▸ hi))]
      exact ih k hk

lemma isRoot_mono (T : SimpleType) {J₁ J₂ : Finset (Fin (T.rank + 1))} (h : J₁ ⊆ J₂) {v}
    (hv : IsRoot T J₁ v) : IsRoot T J₂ v := by
  induction hv with
  | simple hi => exact IsRoot.simple (h hi)
  | refl hi _ ih => exact IsRoot.refl (h hi) ih

lemma posRoots_mono (T : SimpleType) {J₁ J₂ : Finset (Fin (T.rank + 1))} (h : J₁ ⊆ J₂) :
    posRoots T J₁ ⊆ posRoots T J₂ :=
  fun _ ⟨hr, hpos, hne⟩ => ⟨isRoot_mono T h hr, hpos, hne⟩

lemma posRoots_ncard_le (T : SimpleType) {J₁ J₂ : Finset (Fin (T.rank + 1))} (h : J₁ ⊆ J₂)
    (hfin : (posRoots T J₂).Finite) :
    (posRoots T J₁).Finite ∧ (posRoots T J₁).ncard ≤ (posRoots T J₂).ncard :=
  ⟨hfin.subset (posRoots_mono T h), Set.ncard_le_ncard (posRoots_mono T h) hfin⟩

lemma posRoots_ncard_lt (T : SimpleType) {J₁ J₂ : Finset (Fin (T.rank + 1))} (h : J₁ ⊂ J₂)
    (hfin : (posRoots T J₂).Finite) :
    (posRoots T J₁).Finite ∧ (posRoots T J₁).ncard < (posRoots T J₂).ncard := by
  have hsub := posRoots_mono T h.subset
  refine ⟨hfin.subset hsub, Set.ncard_lt_ncard ?_ hfin⟩
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨hsub, fun heq => ?_⟩
  obtain ⟨i, hi₂, hi₁⟩ := Finset.exists_of_ssubset h
  have hmem : Pi.single i (1 : ℤ) ∈ posRoots T J₂ := by
    refine ⟨IsRoot.simple hi₂, fun k => ?_, ?_⟩
    · by_cases hk : k = i <;> simp [hk]
    · intro h0
      have := congrFun h0 i
      simp at this
  rw [← heq] at hmem
  have h0 := isRoot_support T J₁ hmem.1 i hi₁
  simp at h0

private def extendJ {n : ℕ} (J : Finset (Fin n)) (w : J → ℤ) : Fin n → ℤ :=
  fun k => if h : k ∈ J then w ⟨k, h⟩ else 0

private lemma extendJ_zero {n : ℕ} (J : Finset (Fin n)) : extendJ J 0 = 0 := by
  funext k; simp [extendJ]

private lemma extendJ_injective {n : ℕ} (J : Finset (Fin n)) :
    Function.Injective (extendJ J) := by
  intro w₁ w₂ h
  funext j
  have hj := congrFun h j.1
  simpa [extendJ, j.2] using hj

private lemma extendJ_single {n : ℕ} (J : Finset (Fin n)) (i : J) :
    extendJ J (Pi.single i (1 : ℤ)) = Pi.single i.1 (1 : ℤ) := by
  funext k
  by_cases hk : k ∈ J
  · simp only [extendJ, hk, ↓reduceDIte]
    by_cases hki : k = i.1
    · subst k; simp
    · have hne : (⟨k, hk⟩ : J) ≠ i := fun h => hki (congrArg Subtype.val h)
      simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hki]
  · have hki : k ≠ i.1 := fun h => hk (h ▸ i.2)
    simp [extendJ, hk, Pi.single_eq_of_ne hki]

private lemma extendJ_simpleRefl (T : SimpleType) (J : Finset (Fin (T.rank + 1)))
    (i : J) (w : J → ℤ) :
    extendJ J (simpleRefl (leviCartan T J) i w) =
      simpleRefl (affineCartan T) i.1 (extendJ J w) := by
  have hsum : ∑ j : Fin (T.rank + 1), affineCartan T i.1 j * extendJ J w j =
      ∑ j : J, leviCartan T J i j * w j := by
    rw [← Finset.sum_subset (Finset.subset_univ J)]
    · rw [← Finset.sum_coe_sort J (fun j => affineCartan T i.1 j * extendJ J w j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [extendJ, j.2, leviCartan]
    · intro k _ hk
      simp [extendJ, hk]
  funext k
  by_cases hki : k = i.1
  · subst k
    simp only [extendJ, i.2, ↓reduceDIte, simpleRefl, Function.update_self]
    rw [← hsum]
    rfl
  · by_cases hk : k ∈ J
    · have hne : (⟨k, hk⟩ : J) ≠ i := fun h => hki (congrArg Subtype.val h)
      simp [extendJ, hk, simpleRefl, hki, hne]
    · simp [extendJ, hk, simpleRefl, hki]

private lemma isRoot_restrict (T : SimpleType) (J : Finset (Fin (T.rank + 1))) {u}
    (hu : IsRoot T J u) : IsMatRoot (leviCartan T J) (fun j => u j.1) := by
  induction hu with
  | @simple i hi =>
      have : (fun j : J => (Pi.single i (1 : ℤ) : Fin (T.rank + 1) → ℤ) j.1) =
          Pi.single ⟨i, hi⟩ 1 := by
        funext j
        by_cases hji : j.1 = i
        · have hj : j = ⟨i, hi⟩ := Subtype.ext hji
          subst hj; simp
        · have hj : j ≠ ⟨i, hi⟩ := fun h => hji (congrArg Subtype.val h)
          simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hj]
      rw [this]
      exact IsMatRoot.simple (⟨i, hi⟩ : J)
  | @refl i hi u hu ih =>
      have hext : extendJ J (fun j => u j.1) = u := by
        funext k
        by_cases hk : k ∈ J
        · simp [extendJ, hk]
        · simp [extendJ, hk, isRoot_support T J hu k hk]
      have hstep := extendJ_simpleRefl T J ⟨i, hi⟩ (fun j => u j.1)
      rw [hext] at hstep
      have : (fun j : J => simpleRefl (affineCartan T) i u j.1) =
          simpleRefl (leviCartan T J) ⟨i, hi⟩ (fun j => u j.1) := by
        funext j
        have := congrFun hstep j.1
        simpa [extendJ, j.2] using this.symm
      rw [this]
      exact IsMatRoot.refl ⟨i, hi⟩ ih

private lemma isMatRoot_extend (T : SimpleType) (J : Finset (Fin (T.rank + 1))) {w}
    (hw : IsMatRoot (leviCartan T J) w) : IsRoot T J (extendJ J w) := by
  induction hw with
  | simple i => rw [extendJ_single]; exact IsRoot.simple i.2
  | refl i _ ih => rw [extendJ_simpleRefl]; exact IsRoot.refl i.2 ih

lemma posRoots_eq_image_matPosRoots (T : SimpleType) (J : Finset (Fin (T.rank + 1))) :
    posRoots T J = extendJ J '' matPosRoots (leviCartan T J) := by
  ext v
  constructor
  · intro ⟨hr, hpos, hne⟩
    refine ⟨fun j => v j.1, ⟨isRoot_restrict T J hr, fun j => hpos j.1, ?_⟩, ?_⟩
    · intro h0; apply hne; funext k
      by_cases hk : k ∈ J
      · exact congrFun h0 ⟨k, hk⟩
      · exact isRoot_support T J hr k hk
    · funext k
      by_cases hk : k ∈ J
      · simp [extendJ, hk]
      · simp [extendJ, hk, isRoot_support T J hr k hk]
  · rintro ⟨w, ⟨hw, hwpos, hwne⟩, rfl⟩
    refine ⟨isMatRoot_extend T J hw, ?_, ?_⟩
    · intro k
      by_cases hk : k ∈ J
      · simp [extendJ, hk, hwpos ⟨k, hk⟩]
      · simp [extendJ, hk]
    · intro h0
      apply hwne
      exact extendJ_injective J (h0.trans (extendJ_zero J).symm)

lemma posRoots_iff_matPosRoots (T : SimpleType) (J : Finset (Fin (T.rank + 1))) :
    ((posRoots T J).Finite ↔ (matPosRoots (leviCartan T J)).Finite) ∧
    (posRoots T J).ncard = (matPosRoots (leviCartan T J)).ncard := by
  rw [posRoots_eq_image_matPosRoots]
  exact ⟨⟨fun h => h.of_finite_image (extendJ_injective J).injOn, fun h => h.image _⟩,
    Set.ncard_image_of_injective _ (extendJ_injective J)⟩

private lemma isMatRoot_map_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {M : Matrix α α ℤ} {N : Matrix β β ℤ}
    (e : α ≃ β) (he : ∀ i j, M i j = N (e i) (e j)) {v : α → ℤ} (hv : IsMatRoot M v) :
    IsMatRoot N (fun b => v (e.symm b)) := by
  have hf_single : ∀ i : α,
      (fun b => (Pi.single i (1 : ℤ) : α → ℤ) (e.symm b)) = Pi.single (e i) 1 := by
    intro i; funext b
    by_cases hb : b = e i
    · subst b; simp
    · have hne : e.symm b ≠ i := fun h => hb (by rw [← h, e.apply_symm_apply])
      simp [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hne]
  have hf_refl : ∀ (i : α) (u : α → ℤ),
      (fun b => simpleRefl M i u (e.symm b)) = simpleRefl N (e i) (fun b => u (e.symm b)) := by
    intro i u
    have hsum : ∑ j : α, M i j * u j = ∑ b : β, N (e i) b * u (e.symm b) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [he i j]
    funext b
    by_cases hb : b = e i
    · subst b; simp [simpleRefl, hsum]
    · have hne : e.symm b ≠ i := fun h => hb (by rw [← h, e.apply_symm_apply])
      simp [simpleRefl, hb, hne]
  induction hv with
  | simple i => rw [hf_single]; exact IsMatRoot.simple (e i)
  | refl i _ ih => rw [hf_refl]; exact IsMatRoot.refl (e i) ih

lemma cartanIso_matPosRoots {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {M : Matrix α α ℤ} {N : Matrix β β ℤ} (hiso : CartanIso M N) :
    ((matPosRoots M).Finite ↔ (matPosRoots N).Finite) ∧
    (matPosRoots M).ncard = (matPosRoots N).ncard := by
  obtain ⟨e, he⟩ := hiso
  have he' : ∀ b₁ b₂, N b₁ b₂ = M (e.symm b₁) (e.symm b₂) := by
    intro b₁ b₂
    have := he (e.symm b₁) (e.symm b₂)
    simpa using this.symm
  let f : (α → ℤ) → (β → ℤ) := fun v b => v (e.symm b)
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ h; funext a
    have := congrFun h (e a); simpa [f] using this
  have himg : f '' matPosRoots M = matPosRoots N := by
    ext w
    constructor
    · rintro ⟨v, ⟨hv, hpos, hne⟩, rfl⟩
      refine ⟨isMatRoot_map_equiv e he hv, fun b => hpos (e.symm b), ?_⟩
      intro h0; apply hne; funext a
      have := congrFun h0 (e a); simpa [f] using this
    · intro ⟨hw, hpos, hne⟩
      refine ⟨fun a => w (e a), ⟨?_, fun a => hpos (e a), ?_⟩, ?_⟩
      · simpa using isMatRoot_map_equiv e.symm he' hw
      · intro h0; apply hne; funext b
        have := congrFun h0 (e.symm b); simpa using this
      · funext b; simp [f]
  rw [← himg]
  exact ⟨⟨fun h => h.image f, fun h => h.of_finite_image hf_inj.injOn⟩,
    (Set.ncard_image_of_injective _ hf_inj).symm⟩

lemma posRoots_of_cartanIso (T : SimpleType) (J : Finset (Fin (T.rank + 1)))
    {β : Type*} [Fintype β] [DecidableEq β] {N : Matrix β β ℤ}
    (hiso : CartanIso (leviCartan T J) N) :
    ((posRoots T J).Finite ↔ (matPosRoots N).Finite) ∧
    (posRoots T J).ncard = (matPosRoots N).ncard := by
  have h1 := posRoots_iff_matPosRoots T J
  have h2 := cartanIso_matPosRoots hiso
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private lemma isRoot_union_orth_split (T : SimpleType) {J₁ J₂ : Finset (Fin (T.rank + 1))}
    (horth : ∀ i ∈ J₁, ∀ j ∈ J₂, affineCartan T i j = 0 ∧ affineCartan T j i = 0)
    {v} (hr : IsRoot T (J₁ ∪ J₂) v) : IsRoot T J₁ v ∨ IsRoot T J₂ v := by
  induction hr with
  | @simple i hi =>
      rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · exact Or.inl (IsRoot.simple hi₁)
      · exact Or.inr (IsRoot.simple hi₂)
  | @refl i hi u _ ih =>
      rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · rcases ih with hu₁ | hu₂
        · exact Or.inl (IsRoot.refl hi₁ hu₁)
        · have hsum : ∑ j, affineCartan T i j * u j = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : j ∈ J₂
            · rw [(horth i hi₁ j hj).1, zero_mul]
            · rw [isRoot_support T J₂ hu₂ j hj, mul_zero]
          have hfix : simpleRefl (affineCartan T) i u = u := by
            simp [simpleRefl, hsum]
          rw [hfix]; exact Or.inr hu₂
      · rcases ih with hu₁ | hu₂
        · have hsum : ∑ j, affineCartan T i j * u j = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : j ∈ J₁
            · rw [(horth j hj i hi₂).2, zero_mul]
            · rw [isRoot_support T J₁ hu₁ j hj, mul_zero]
          have hfix : simpleRefl (affineCartan T) i u = u := by
            simp [simpleRefl, hsum]
          rw [hfix]; exact Or.inl hu₁
        · exact Or.inr (IsRoot.refl hi₂ hu₂)

lemma posRoots_union_orth (T : SimpleType) {J₁ J₂ : Finset (Fin (T.rank + 1))}
    (hdisj : Disjoint J₁ J₂)
    (horth : ∀ i ∈ J₁, ∀ j ∈ J₂, affineCartan T i j = 0 ∧ affineCartan T j i = 0)
    (hf₁ : (posRoots T J₁).Finite) (hf₂ : (posRoots T J₂).Finite) :
    (posRoots T (J₁ ∪ J₂)).Finite ∧
    (posRoots T (J₁ ∪ J₂)).ncard = (posRoots T J₁).ncard + (posRoots T J₂).ncard := by
  have hunion : posRoots T (J₁ ∪ J₂) = posRoots T J₁ ∪ posRoots T J₂ := by
    ext v
    constructor
    · intro ⟨hr, hpos, hne⟩
      rcases isRoot_union_orth_split T horth hr with hr₁ | hr₂
      · exact Or.inl ⟨hr₁, hpos, hne⟩
      · exact Or.inr ⟨hr₂, hpos, hne⟩
    · rintro (h₁ | h₂)
      · exact posRoots_mono T Finset.subset_union_left h₁
      · exact posRoots_mono T Finset.subset_union_right h₂
  have hpd : Disjoint (posRoots T J₁) (posRoots T J₂) := by
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    apply hv₁.2.2
    funext k
    by_cases hk : k ∈ J₁
    · exact isRoot_support T J₂ hv₂.1 k (Finset.disjoint_left.mp hdisj hk)
    · exact isRoot_support T J₁ hv₁.1 k hk
  rw [hunion]
  exact ⟨hf₁.union hf₂, Set.ncard_union_eq hpd hf₁ hf₂⟩

lemma simpleRefl_neg {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℤ) (i : α) (v : α → ℤ) :
    simpleRefl A i (-v) = -simpleRefl A i v := by
  funext k
  by_cases hki : k = i
  · subst k
    simp only [simpleRefl, Function.update_self, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  · simp [simpleRefl, Function.update_of_ne hki]

lemma isMatRoot_neg {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℤ) (hdiag : ∀ i, A i i = 2) {v : α → ℤ} (hv : IsMatRoot A v) :
    IsMatRoot A (-v) := by
  induction hv with
  | simple i =>
      have h : simpleRefl A i (Pi.single i (1 : ℤ)) = -Pi.single i 1 := by
        funext k
        by_cases hki : k = i
        · subst k
          simp only [simpleRefl, Function.update_self, Pi.single_eq_same, Pi.neg_apply]
          have hsum : ∑ j, A i j * (Pi.single i (1 : ℤ) : α → ℤ) j = A i i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Pi.single_eq_of_ne hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hsum, hdiag i]; ring
        · simp [simpleRefl, hki]
      rw [← h]
      exact IsMatRoot.refl i (IsMatRoot.simple i)
  | refl i _ ih =>
      rw [← simpleRefl_neg]
      exact IsMatRoot.refl i ih

lemma matPosRoots_of_embed {α β : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℤ) (φ : (α → ℤ) → (β → ℤ)) (hφ : Function.Injective φ)
    (R S : Finset (β → ℤ))
    (hsimple : ∀ i, φ (Pi.single i 1) ∈ R)
    (hrefl : ∀ i v, φ v ∈ R → φ (simpleRefl A i v) ∈ R)
    (hpos_sub : ∀ v, φ v ∈ R → (∀ k, 0 ≤ v k) → v ≠ 0 → φ v ∈ S)
    (hS_reach : ∀ w ∈ S, ∃ v, φ v = w ∧ IsMatRoot A v ∧ (∀ k, 0 ≤ v k) ∧ v ≠ 0) :
    (matPosRoots A).Finite ∧ (matPosRoots A).ncard = S.card := by
  have hR : ∀ v, IsMatRoot A v → φ v ∈ R := by
    intro v hv
    induction hv with
    | simple i => exact hsimple i
    | refl i _ ih => exact hrefl i _ ih
  have himg : φ '' matPosRoots A = (S : Set (β → ℤ)) := by
    ext w
    constructor
    · rintro ⟨v, ⟨hv, hpos, hne⟩, rfl⟩
      exact Finset.mem_coe.mpr (hpos_sub v (hR v hv) hpos hne)
    · intro hw
      obtain ⟨v, hvw, hvr, hvpos, hvne⟩ := hS_reach w (Finset.mem_coe.mp hw)
      exact ⟨v, ⟨hvr, hvpos, hvne⟩, hvw⟩
  have hfin : (matPosRoots A).Finite := by
    refine Set.Finite.of_finite_image ?_ hφ.injOn
    rw [himg]
    exact S.finite_toSet
  refine ⟨hfin, ?_⟩
  rw [← Set.ncard_image_of_injective (matPosRoots A) hφ, himg, Set.ncard_coe_finset]

/-! ### Part 2: Classical Root Counts (`A_m`, `B_m`, `C_m`, `D_m`) -/

private lemma card_pairs_le (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m => p.1.val ≤ p.2.val)).card =
      m * (m + 1) / 2 := by
  let pairs := Finset.univ.filter (fun p : Fin m × Fin m => p.1.val ≤ p.2.val)
  have hbi : pairs = Finset.univ.biUnion (fun b : Fin m =>
      (Finset.univ.filter (fun a : Fin m => a.val ≤ b.val)).map
        ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩) := by
    ext ⟨a, b⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map]
    constructor
    · intro h; exact ⟨b, a, h, rfl⟩
    · rintro ⟨b', a', h, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact h
  have hcard : pairs.card = ∑ j : Fin m, (j.val + 1) := by
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_map]
      have hbij : (Finset.univ.filter (fun a : Fin m => a.val ≤ b.val)).card =
          (Finset.range (b.val + 1)).card := by
        refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact Finset.mem_range.mpr (by omega)
        · intro a₁ _ a₂ _ h; exact Fin.ext h
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Finset.card_range]
    · intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).2.symm
  rw [hcard, Fin.sum_univ_eq_sum_range (fun j => j + 1)]
  clear hbi hcard pairs
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : k * (k + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self k)
      have heq : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [heq]; omega

private lemma card_pairs_lt (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m => p.1.val < p.2.val)).card =
      m * (m - 1) / 2 := by
  let ltSet := Finset.univ.filter (fun p : Fin m × Fin m => p.1.val < p.2.val)
  let eqSet := Finset.univ.filter (fun p : Fin m × Fin m => p.1.val = p.2.val)
  let leSet := Finset.univ.filter (fun p : Fin m × Fin m => p.1.val ≤ p.2.val)
  have hu : leSet = ltSet ∪ eqSet := by
    ext ⟨a, b⟩; simp only [leSet, ltSet, eqSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]; omega
  have hd : Disjoint ltSet eqSet := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [ltSet, eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have heq_card : eqSet.card = m := by
    have hbij : eqSet.card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (Fin.ext (by rw [← hp₁, ← hp₂, h]))
      · intro a _; exact ⟨(a, a), by simp [eqSet], rfl⟩
    rw [hbij, Finset.card_fin]
  have hle_card : leSet.card = m * (m + 1) / 2 := card_pairs_le m
  rw [hu, Finset.card_union_of_disjoint hd, heq_card] at hle_card
  cases m with
  | zero => simp
  | succ k =>
      have heq1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      have heq2 : (k + 1) * (k + 1 - 1) = k * (k + 1) := by simp; ring
      have h2 : k * (k + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self k)
      have hdiv : (k * (k + 1) + 2 * (k + 1)) / 2 = k * (k + 1) / 2 + (k + 1) := by
        rw [Nat.add_mul_div_left _ _ (by omega)]
      rw [heq1, hdiv] at hle_card
      rw [heq2]
      exact Nat.add_right_cancel hle_card

private def segVec (m : ℕ) (a b : Fin m) : Fin m → ℤ :=
  fun k => if a.val ≤ k.val ∧ k.val ≤ b.val then 1 else 0

lemma cartanA_apply (m : ℕ) (i j : Fin m) :
    cartanA m i j =
      if i = j then 2
      else if j.val = i.val + 1 ∨ i.val = j.val + 1 then -1
      else 0 := rfl

private lemma simpleRefl_cartanA_apply (m : ℕ) (i : Fin m) (v : Fin m → ℤ) :
    simpleRefl (cartanA m) i v =
      Function.update v i
        (-v i + (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) +
          (if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else 0)) := by
  have hsum : ∑ j : Fin m, cartanA m i j * v j =
      2 * v i - (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) -
        (if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else 0) := by
    let p₁ : Fin m → ℤ := fun j => if j = i then 2 * v i else 0
    let p₂ : Fin m → ℤ := fun j => if j.val + 1 = i.val then -(v j) else 0
    let p₃ : Fin m → ℤ := fun j => if j.val = i.val + 1 then -(v j) else 0
    have hpt : ∀ j : Fin m, cartanA m i j * v j = p₁ j + p₂ j + p₃ j := by
      intro j
      simp only [p₁, p₂, p₃, cartanA_apply]
      by_cases hji : j = i
      · subst j
        simp
      · have hij : i ≠ j := Ne.symm hji
        by_cases h1 : j.val + 1 = i.val
        · have h2 : ¬(j.val = i.val + 1) := by omega
          have h3 : i.val = j.val + 1 := h1.symm
          rw [if_neg hij, if_pos (Or.inr h3), if_neg hji, if_pos h1, if_neg h2]; ring
        · by_cases h2 : j.val = i.val + 1
          · rw [if_neg hij, if_pos (Or.inl h2), if_neg hji, if_neg h1, if_pos h2]; ring
          · have h3 : ¬(j.val = i.val + 1 ∨ i.val = j.val + 1) := by omega
            rw [if_neg hij, if_neg h3, if_neg hji, if_neg h1, if_neg h2]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have s1 : ∑ j : Fin m, p₁ j = 2 * v i := by simp [p₁]
    have s2 : ∑ j : Fin m, p₂ j =
        -(if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) := by
      by_cases h : 0 < i.val
      · simp only [h, ↓reduceDIte, p₂]
        have : ∀ j : Fin m, (if j.val + 1 = i.val then -v j else 0) =
            if j = ⟨i.val - 1, by omega⟩ then -v ⟨i.val - 1, by omega⟩ else 0 := by
          intro j
          by_cases hj : j = ⟨i.val - 1, by omega⟩
          · subst j; simp [show i.val - 1 + 1 = i.val by omega]
          · have : j.val + 1 ≠ i.val := fun heq => hj (Fin.ext (by dsimp; omega))
            simp [hj, this]
        simp_rw [this]; simp
      · simp only [h, ↓reduceDIte, p₂, neg_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : j.val + 1 ≠ i.val := by omega
        simp [this]
    have s3 : ∑ j : Fin m, p₃ j =
        -(if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else 0) := by
      by_cases h : i.val + 1 < m
      · simp only [h, ↓reduceDIte, p₃]
        have : ∀ j : Fin m, (if j.val = i.val + 1 then -v j else 0) =
            if j = ⟨i.val + 1, h⟩ then -v ⟨i.val + 1, h⟩ else 0 := by
          intro j
          by_cases hj : j = ⟨i.val + 1, h⟩
          · subst j; simp
          · have : j.val ≠ i.val + 1 := fun heq => hj (Fin.ext heq)
            simp [hj, this]
        simp_rw [this]; simp
      · simp only [h, ↓reduceDIte, p₃, neg_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : j.val ≠ i.val + 1 := by omega
        simp [this]
    rw [s1, s2, s3]; ring
  simp only [simpleRefl, hsum]
  congr 1; ring

private lemma simpleRefl_cartanA_segVec (m : ℕ) (i a b : Fin m) (hab : a.val ≤ b.val) :
    (simpleRefl (cartanA m) i (segVec m a b) = -segVec m a b ∧ i = a ∧ i = b) ∨
    ∃ a' b' : Fin m, a'.val ≤ b'.val ∧
      simpleRefl (cartanA m) i (segVec m a b) = segVec m a' b' := by
  rw [simpleRefl_cartanA_apply]
  by_cases h1 : i = a ∧ i = b
  · left
    refine ⟨?_, h1.1, h1.2⟩
    rcases h1 with ⟨rfl, rfl⟩
    funext k
    by_cases hki : k = i
    · subst k
      simp only [Function.update_self, Pi.neg_apply, segVec]
      split_ifs <;> omega
    · simp only [Function.update_of_ne hki, Pi.neg_apply, segVec]
      have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      split_ifs <;> omega
  · right
    by_cases ha : i.val + 1 = a.val
    · refine ⟨i, b, by omega, ?_⟩
      funext k
      by_cases hki : k = i
      · subst k
        simp only [Function.update_self, segVec]
        split_ifs <;> omega
      · simp only [Function.update_of_ne hki, segVec]
        have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
        split_ifs <;> omega
    · by_cases hb : i.val = b.val + 1
      · refine ⟨a, i, by omega, ?_⟩
        funext k
        by_cases hki : k = i
        · subst k
          simp only [Function.update_self, segVec]
          split_ifs <;> omega
        · simp only [Function.update_of_ne hki, segVec]
          have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
          split_ifs <;> omega
      · by_cases hia : i = a
        · subst i
          have hltb : a.val < b.val := by
            by_contra h; apply h1; exact ⟨rfl, Fin.ext (by omega)⟩
          have hlt : a.val + 1 < m := by omega
          refine ⟨⟨a.val + 1, hlt⟩, b, by dsimp; omega, ?_⟩
          funext k
          by_cases hka : k = a
          · subst k
            simp only [Function.update_self, segVec]
            split_ifs <;> omega
          · simp only [Function.update_of_ne hka, segVec]
            have hne : k.val ≠ a.val := fun h => hka (Fin.ext h)
            split_ifs <;> omega
        · by_cases hib : i = b
          · subst i
            have hlt : a.val < b.val := by
              by_contra h; apply hia; exact Fin.ext (by omega)
            refine ⟨a, ⟨b.val - 1, by omega⟩, by dsimp; omega, ?_⟩
            funext k
            by_cases hkb : k = b
            · subst k
              simp only [Function.update_self, segVec]
              split_ifs <;> omega
            · simp only [Function.update_of_ne hkb, segVec]
              have hne : k.val ≠ b.val := fun h => hkb (Fin.ext h)
              split_ifs <;> omega
          · refine ⟨a, b, hab, ?_⟩
            funext k
            by_cases hki : k = i
            · subst k
              simp only [Function.update_self, segVec]
              have hna : i.val ≠ a.val := fun h => hia (Fin.ext h)
              have hnb : i.val ≠ b.val := fun h => hib (Fin.ext h)
              split_ifs <;> omega
            · simp [Function.update_of_ne hki]

private lemma isMatRoot_cartanA_segVec (m : ℕ) (a b : Fin m) (hab : a.val ≤ b.val) :
    IsMatRoot (cartanA m) (segVec m a b) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
      have hba : b = a := Fin.ext (by omega)
      subst b
      have hsingle : segVec m a a = Pi.single a (1 : ℤ) := by
        funext k
        by_cases hka : k = a
        · subst k; simp [segVec]
        · simp only [segVec, Pi.single_eq_of_ne hka]
          have hne : k.val ≠ a.val := fun h => hka (Fin.ext h)
          split_ifs <;> omega
      rw [hsingle]
      exact IsMatRoot.simple a
  | succ d ih =>
      have hpos : 0 < b.val := by omega
      let b' : Fin m := ⟨b.val - 1, by omega⟩
      have hb' : a.val ≤ b'.val := by dsimp [b']; omega
      have hprev := ih b' hb' (by dsimp [b']; omega)
      have hstep : simpleRefl (cartanA m) b (segVec m a b') = segVec m a b := by
        rw [simpleRefl_cartanA_apply]
        funext k
        by_cases hkb : k = b
        · subst k
          simp only [Function.update_self, hpos, ↓reduceDIte, segVec, b']
          split_ifs <;> omega
        · simp only [Function.update_of_ne hkb, segVec, b']
          have hne : k.val ≠ b.val := fun h => hkb (Fin.ext h)
          split_ifs <;> omega
      rw [← hstep]
      exact IsMatRoot.refl b hprev

lemma matPosRoots_cartanA (m : ℕ) :
    (matPosRoots (cartanA m)).Finite ∧ (matPosRoots (cartanA m)).ncard = m * (m + 1) / 2 := by
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1.val ≤ p.2.val)
  let S : Finset (Fin m → ℤ) := pairs.image (fun p => segVec m p.1 p.2)
  let R : Finset (Fin m → ℤ) := S ∪ S.image (fun v => -v)
  have hinj : Set.InjOn (fun p : Fin m × Fin m => segVec m p.1 p.2) pairs := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have ha : p₁.1 = p₂.1 := by
      apply Fin.ext; apply le_antisymm
      · have h := congrFun heq p₂.1
        simp only [segVec] at h
        split_ifs at h <;> omega
      · have h := congrFun heq p₁.1
        simp only [segVec] at h
        split_ifs at h <;> omega
    have hb : p₁.2 = p₂.2 := by
      apply Fin.ext; apply le_antisymm
      · have h := congrFun heq p₁.2
        simp only [segVec] at h
        split_ifs at h <;> omega
      · have h := congrFun heq p₂.2
        simp only [segVec] at h
        split_ifs at h <;> omega
    exact Prod.ext ha hb
  have hS_card : S.card = m * (m + 1) / 2 := by
    rw [Finset.card_image_of_injOn hinj]
    exact card_pairs_le m
  have hmain := matPosRoots_of_embed (cartanA m) id Function.injective_id R S
    (by
      intro i
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, i), ?_, ?_⟩)
      · simp [pairs]
      · funext k
        by_cases hki : k = i
        · subst k; simp [segVec]
        · simp only [id_eq, segVec, Pi.single_eq_of_ne hki]
          have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
          split_ifs <;> omega)
    (by
      intro i v hv
      simp only [id_eq, R, Finset.mem_union, Finset.mem_image] at hv ⊢
      rcases hv with hS | ⟨u, hu, rfl⟩
      · simp only [S, Finset.mem_image] at hS
        rcases hS with ⟨⟨a, b⟩, hab, rfl⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        rcases simpleRefl_cartanA_segVec m i a b hab with ⟨heq, _, _⟩ | ⟨a', b', hab', heq⟩
        · right
          exact ⟨segVec m a b, Finset.mem_image.mpr ⟨(a, b),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩, heq.symm⟩
        · left
          exact Finset.mem_image.mpr ⟨(a', b'),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab'⟩, heq.symm⟩
      · simp only [S, Finset.mem_image] at hu
        rcases hu with ⟨⟨a, b⟩, hab, rfl⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        rw [simpleRefl_neg]
        rcases simpleRefl_cartanA_segVec m i a b hab with ⟨heq, _, _⟩ | ⟨a', b', hab', heq⟩
        · left
          refine Finset.mem_image.mpr ⟨(a, b),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, ?_⟩
          rw [heq, neg_neg]
        · right
          refine ⟨segVec m a' b', Finset.mem_image.mpr ⟨(a', b'),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab'⟩, rfl⟩, ?_⟩
          rw [heq])
    (by
      intro v hv hpos _
      simp only [id_eq, R, Finset.mem_union, Finset.mem_image] at hv
      rcases hv with hS | ⟨u, hu, rfl⟩
      · exact hS
      · exfalso
        simp only [S, Finset.mem_image] at hu
        rcases hu with ⟨⟨a, b⟩, hab, rfl⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        have h := hpos a
        simp only [Pi.neg_apply, segVec] at h
        split_ifs at h <;> omega)
    (by
      intro w hw
      simp only [S, Finset.mem_image] at hw
      rcases hw with ⟨⟨a, b⟩, hab, rfl⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      refine ⟨segVec m a b, rfl, isMatRoot_cartanA_segVec m a b hab, fun k => ?_, ?_⟩
      · simp only [segVec]; split_ifs <;> omega
      · intro h0
        have h := congrFun h0 a
        simp only [segVec, Pi.zero_apply] at h
        split_ifs at h <;> omega)
  rw [hS_card] at hmain
  exact hmain

/-- Standard finite type `B_m` Cartan matrix on `Fin m` (`m ≥ 2`), short root at `m - 1`. -/
def cartanB (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j =>
    if i = j then 2
    else if i.val + 2 = m ∧ j.val + 1 = m then -1
    else if i.val + 1 = m ∧ j.val + 2 = m then -2
    else if (i.val + 2 < m ∧ j.val = i.val + 1) ∨ (j.val + 2 < m ∧ i.val = j.val + 1) then -1
    else 0

/-- Standard finite type `C_m` Cartan matrix on `Fin m` (`m ≥ 2`), long root at `m - 1`. -/
def cartanC (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j =>
    if i = j then 2
    else if i.val + 2 = m ∧ j.val + 1 = m then -2
    else if i.val + 1 = m ∧ j.val + 2 = m then -1
    else if (i.val + 2 < m ∧ j.val = i.val + 1) ∨ (j.val + 2 < m ∧ i.val = j.val + 1) then -1
    else 0

private def swapCoord {m : ℕ} (i : Fin m) (h : i.val + 1 < m) (w : Fin m → ℤ) : Fin m → ℤ :=
  fun k => w (Equiv.swap i ⟨i.val + 1, h⟩ k)

private def negLast {m : ℕ} (hm : 0 < m) (w : Fin m → ℤ) : Fin m → ℤ :=
  Function.update w ⟨m - 1, by omega⟩ (-w ⟨m - 1, by omega⟩)

private def singleVec {m : ℕ} (c : ℤ) (i : Fin m) : Fin m → ℤ :=
  fun k => if k = i then c else 0

private def pairVec {m : ℕ} (s₁ s₂ : ℤ) (i j : Fin m) : Fin m → ℤ :=
  fun k => if k = i then s₁ else if k = j then s₂ else 0

private def phiB (m : ℕ) (v : Fin m → ℤ) : Fin m → ℤ :=
  fun k => v k - (if h : 0 < k.val then v ⟨k.val - 1, by omega⟩ else 0)

private def psiB (m : ℕ) (w : Fin m → ℤ) : Fin m → ℤ :=
  fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ k.val), w j

private lemma psiB_phiB (m : ℕ) (v : Fin m → ℤ) : psiB m (phiB m v) = v := by
  funext k
  dsimp [psiB, phiB]
  obtain ⟨r, hr⟩ : ∃ r, k.val = r := ⟨k.val, rfl⟩
  induction r generalizing k with
  | zero =>
      have hfilt : Finset.univ.filter (fun j : Fin m => j.val ≤ k.val) = {k} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Fin.ext (by omega), fun h => h ▸ le_refl _⟩
      rw [hfilt, Finset.sum_singleton]
      simp [hr]
  | succ r ih =>
      have hkpos : 0 < k.val := by omega
      let k' : Fin m := ⟨r, by omega⟩
      have hsplit : Finset.univ.filter (fun j : Fin m => j.val ≤ k.val) =
          insert k (Finset.univ.filter (fun j : Fin m => j.val ≤ k'.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k']
        constructor
        · intro h
          by_cases hjk : j.val = r + 1
          · left; exact Fin.ext (by omega)
          · right; omega
        · rintro (rfl | h) <;> omega
      have hnotin : k ∉ Finset.univ.filter (fun j : Fin m => j.val ≤ k'.val) := by
        simp [k']; omega
      rw [hsplit, Finset.sum_insert hnotin, ih k' rfl]
      simp only [hkpos, ↓reduceDIte]
      have hkm : (⟨k.val - 1, by omega⟩ : Fin m) = k' := Fin.ext (by dsimp [k']; omega)
      rw [hkm]; ring

private lemma phiB_injective (m : ℕ) : Function.Injective (phiB m) :=
  Function.LeftInverse.injective (psiB_phiB m)

private lemma phiB_single (m : ℕ) (i : Fin m) :
    phiB m (Pi.single i (1 : ℤ)) =
      if h : i.val + 1 < m then pairVec 1 (-1) i ⟨i.val + 1, h⟩
      else singleVec 1 i := by
  funext k
  by_cases h : i.val + 1 < m
  · simp only [phiB, h, ↓reduceDIte, pairVec]
    by_cases hki : k = i
    · subst k
      by_cases h0 : 0 < i.val
      · have hne : (⟨i.val - 1, by omega⟩ : Fin m) ≠ i := fun heq => by
          have := congrArg Fin.val heq; dsimp at this; omega
        simp [h0, Pi.single_eq_of_ne hne]
      · simp [h0]
    · by_cases hk1 : k = ⟨i.val + 1, h⟩
      · subst k
        have hpos : 0 < i.val + 1 := by omega
        have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
        simp only [hki, ↓reduceIte, hpos, ↓reduceDIte, heq, Pi.single_eq_same,
          Pi.single_eq_of_ne hki]; ring
      · simp only [hki, hk1, ↓reduceIte, Pi.single_eq_of_ne hki]
        by_cases h0 : 0 < k.val
        · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ i := fun heq => by
            apply hk1; apply Fin.ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega
          simp [h0, Pi.single_eq_of_ne hne]
        · simp [h0]
  · simp only [phiB, h, ↓reduceDIte, singleVec]
    by_cases hki : k = i
    · subst k
      by_cases h0 : 0 < i.val
      · have hne : (⟨i.val - 1, by omega⟩ : Fin m) ≠ i := fun heq => by
          have := congrArg Fin.val heq; dsimp at this; omega
        simp [h0, Pi.single_eq_of_ne hne]
      · simp [h0]
    · simp only [hki, ↓reduceIte, Pi.single_eq_of_ne hki]
      by_cases h0 : 0 < k.val
      · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ i := fun heq => by
          have := congrArg Fin.val heq; dsimp at this; omega
        simp [h0, Pi.single_eq_of_ne hne]
      · simp [h0]

private lemma simpleRefl_cartanB_apply (m : ℕ) (hm : 2 ≤ m) (i : Fin m) (v : Fin m → ℤ) :
    simpleRefl (cartanB m) i v =
      if h : i.val + 1 < m then
        Function.update v i
          (-v i + (if h0 : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) + v ⟨i.val + 1, h⟩)
      else
        Function.update v i (-v i + 2 * v ⟨m - 2, by omega⟩) := by
  by_cases h : i.val + 1 < m
  · simp only [h, ↓reduceDIte, simpleRefl]
    have hsum : ∑ j : Fin m, cartanB m i j * v j =
        2 * v i - (if h0 : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) - v ⟨i.val + 1, h⟩ := by
      let p₁ : Fin m → ℤ := fun j => if j = i then 2 * v i else 0
      let p₂ : Fin m → ℤ := fun j => if j.val + 1 = i.val then -v j else 0
      let p₃ : Fin m → ℤ := fun j => if j = ⟨i.val + 1, h⟩ then -v j else 0
      have hpt : ∀ j : Fin m, cartanB m i j * v j = p₁ j + p₂ j + p₃ j := by
        intro j
        simp only [p₁, p₂, p₃, cartanB]
        by_cases hji : j = i
        · subst j
          have h2 : i ≠ ⟨i.val + 1, h⟩ := fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega
          simp [h2]
        · have hij : i ≠ j := Ne.symm hji
          by_cases h1 : j.val + 1 = i.val
          · have h2 : j ≠ ⟨i.val + 1, h⟩ := fun heq => by
              have := congrArg Fin.val heq; dsimp at this; omega
            have ha : ¬(i.val + 2 = m ∧ j.val + 1 = m) := by omega
            have hb : ¬(i.val + 1 = m ∧ j.val + 2 = m) := by omega
            have hc : (i.val + 2 < m ∧ j.val = i.val + 1) ∨ (j.val + 2 < m ∧ i.val = j.val + 1) :=
              Or.inr ⟨by omega, h1.symm⟩
            rw [if_neg hij, if_neg ha, if_neg hb, if_pos hc, if_neg hji, if_pos h1, if_neg h2]; ring
          · by_cases h2 : j = ⟨i.val + 1, h⟩
            · subst j
              by_cases him : i.val + 2 = m
              · have ha : i.val + 2 = m ∧ i.val + 1 + 1 = m := ⟨him, by omega⟩
                rw [if_neg hij, if_pos ha, if_neg hji, if_neg h1, if_pos rfl]; ring
              · have ha : ¬(i.val + 2 = m ∧ i.val + 1 + 1 = m) := by omega
                have hb : ¬(i.val + 1 = m ∧ i.val + 1 + 2 = m) := by omega
                have hc : (i.val + 2 < m ∧ i.val + 1 = i.val + 1) ∨
                    (i.val + 1 + 2 < m ∧ i.val = i.val + 1 + 1) := Or.inl ⟨by omega, rfl⟩
                rw [if_neg hij, if_neg ha, if_neg hb, if_pos hc, if_neg hji, if_neg h1,
                  if_pos rfl]
                ring
            · have hjv : j.val ≠ i.val + 1 := fun heq => h2 (Fin.ext heq)
              have ha : ¬(i.val + 2 = m ∧ j.val + 1 = m) := by omega
              have hb : ¬(i.val + 1 = m ∧ j.val + 2 = m) := by omega
              have hc : ¬((i.val + 2 < m ∧ j.val = i.val + 1) ∨
                  (j.val + 2 < m ∧ i.val = j.val + 1)) := by omega
              rw [if_neg hij, if_neg ha, if_neg hb, if_neg hc, if_neg hji, if_neg h1, if_neg h2]
              ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have s1 : ∑ j : Fin m, p₁ j = 2 * v i := by simp [p₁]
      have s3 : ∑ j : Fin m, p₃ j = -v ⟨i.val + 1, h⟩ := by simp [p₃]
      have s2 : ∑ j : Fin m, p₂ j =
          -(if h0 : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) := by
        by_cases h0 : 0 < i.val
        · simp only [h0, ↓reduceDIte, p₂]
          have : ∀ j : Fin m, (if j.val + 1 = i.val then -v j else 0) =
              if j = ⟨i.val - 1, by omega⟩ then -v ⟨i.val - 1, by omega⟩ else 0 := by
            intro j
            by_cases hj : j = ⟨i.val - 1, by omega⟩
            · subst j; simp [show i.val - 1 + 1 = i.val by omega]
            · have : j.val + 1 ≠ i.val := fun heq => hj (Fin.ext (by dsimp; omega))
              simp [hj, this]
          simp_rw [this]; simp
        · simp only [h0, ↓reduceDIte, p₂, neg_zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : j.val + 1 ≠ i.val := by omega
          simp [this]
      rw [s1, s2, s3]; ring
    rw [hsum]; congr 1; ring
  · simp only [h, ↓reduceDIte, simpleRefl]
    have him : i.val + 1 = m := by omega
    have hsum : ∑ j : Fin m, cartanB m i j * v j = 2 * v i - 2 * v ⟨m - 2, by omega⟩ := by
      let p₁ : Fin m → ℤ := fun j => if j = i then 2 * v i else 0
      let p₂ : Fin m → ℤ := fun j => if j = ⟨m - 2, by omega⟩ then -2 * v j else 0
      have hpt : ∀ j : Fin m, cartanB m i j * v j = p₁ j + p₂ j := by
        intro j
        simp only [p₁, p₂, cartanB]
        by_cases hji : j = i
        · subst j
          have h2 : i ≠ ⟨m - 2, by omega⟩ := fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega
          simp [h2]
        · have hij : i ≠ j := Ne.symm hji
          by_cases h2 : j = ⟨m - 2, by omega⟩
          · subst j
            have ha : ¬(i.val + 2 = m ∧ m - 2 + 1 = m) := by omega
            have hb : i.val + 1 = m ∧ m - 2 + 2 = m := ⟨him, by omega⟩
            rw [if_neg hij, if_neg ha, if_pos hb, if_neg hji, if_pos rfl]; ring
          · have hjv : j.val ≠ m - 2 := fun heq => h2 (Fin.ext heq)
            have ha : ¬(i.val + 2 = m ∧ j.val + 1 = m) := by omega
            have hb : ¬(i.val + 1 = m ∧ j.val + 2 = m) := by omega
            have hc : ¬((i.val + 2 < m ∧ j.val = i.val + 1) ∨
                (j.val + 2 < m ∧ i.val = j.val + 1)) := by omega
            rw [if_neg hij, if_neg ha, if_neg hb, if_neg hc, if_neg hji, if_neg h2]; ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have s1 : ∑ j : Fin m, p₁ j = 2 * v i := by simp [p₁]
      have s2 : ∑ j : Fin m, p₂ j = -2 * v ⟨m - 2, by omega⟩ := by simp [p₂]
      rw [s1, s2]; ring
    rw [hsum]; congr 1; ring

private lemma phiB_simpleRefl (m : ℕ) (hm : 2 ≤ m) (i : Fin m) (v : Fin m → ℤ) :
    phiB m (simpleRefl (cartanB m) i v) =
      if h : i.val + 1 < m then swapCoord i h (phiB m v)
      else negLast (by omega) (phiB m v) := by
  rw [simpleRefl_cartanB_apply m hm i v]
  by_cases h : i.val + 1 < m
  · simp only [h, ↓reduceDIte]
    funext k
    dsimp [phiB, swapCoord]
    by_cases hki : k = i
    · subst k
      simp only [Function.update_self, Equiv.swap_apply_left]
      have hpos1 : 0 < i.val + 1 := by omega
      have heq1 : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
      simp only [hpos1, ↓reduceDIte, heq1]
      by_cases h0 : 0 < i.val
      · have hne0 : (⟨i.val - 1, by omega⟩ : Fin m) ≠ i := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        simp only [h0, ↓reduceDIte, Function.update_of_ne hne0]; ring
      · simp only [h0, ↓reduceDIte]; ring
    · by_cases hk1 : k = ⟨i.val + 1, h⟩
      · subst k
        have hpos1 : 0 < i.val + 1 := by omega
        have heq1 : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
        simp only [Function.update_of_ne hki, hpos1, ↓reduceDIte, heq1, Function.update_self,
          Equiv.swap_apply_right]
        ring
      · simp only [Function.update_of_ne hki, Equiv.swap_apply_of_ne_of_ne hki hk1]
        by_cases h0 : 0 < k.val
        · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ i := by
            intro heq; apply hk1; apply Fin.ext
            have := congrArg Fin.val heq; dsimp at this ⊢; omega
          simp [h0, Function.update_of_ne hne]
        · simp [h0]
  · simp only [h, ↓reduceDIte]
    have hm1 : m - 1 < m := by omega
    have him : i = ⟨m - 1, hm1⟩ := Fin.ext (by dsimp; omega)
    funext k
    dsimp [phiB, negLast]
    simp only [him]
    by_cases hki : k = ⟨m - 1, hm1⟩
    · subst k
      have hpos : 0 < m - 1 := by omega
      have heq : (⟨m - 1 - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hne : (⟨m - 2, by omega⟩ : Fin m) ≠ ⟨m - 1, hm1⟩ := by
        intro h'; have := congrArg Fin.val h'; dsimp at this; omega
      simp only [Function.update_self, hpos, ↓reduceDIte, heq, Function.update_of_ne hne]; ring
    · simp only [Function.update_of_ne hki]
      by_cases h0 : 0 < k.val
      · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ ⟨m - 1, hm1⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        simp [phiB, h0, Function.update_of_ne hne]
      · simp [phiB, h0]

/-- Shared reachability/cardinality lemma for signed-permutation root systems (`B_m` and `C_m`). -/
private lemma signedPerm_matPosRoots {m : ℕ} (hm : 2 ≤ m) (A : Matrix (Fin m) (Fin m) ℤ)
    (c : ℤ) (hc : 0 < c)
    (φ : (Fin m → ℤ) → (Fin m → ℤ)) (hφ : Function.Injective φ) (hφ0 : φ 0 = 0)
    (hsingle : ∀ i : Fin m, φ (Pi.single i 1) =
      if h : i.val + 1 < m then pairVec 1 (-1) i ⟨i.val + 1, h⟩ else singleVec c i)
    (hrefl : ∀ (i : Fin m) (v : Fin m → ℤ), φ (simpleRefl A i v) =
      if h : i.val + 1 < m then swapCoord i h (φ v) else negLast (by omega) (φ v))
    (hpos_single : ∀ (v : Fin m → ℤ) (s : ℤ) (i : Fin m),
      φ v = singleVec (s * c) i → s ∈ ({-1, 1} : Finset ℤ) →
      ((∀ k, 0 ≤ v k) ↔ s = 1))
    (hpos_pair : ∀ (v : Fin m → ℤ) (s₁ s₂ : ℤ) (i j : Fin m),
      i.val < j.val → φ v = pairVec s₁ s₂ i j →
      s₁ ∈ ({-1, 1} : Finset ℤ) → s₂ ∈ ({-1, 1} : Finset ℤ) →
      ((∀ k, 0 ≤ v k) ↔ s₁ = 1)) :
    (matPosRoots A).Finite ∧ (matPosRoots A).ncard = m * m := by
  let signs : Finset ℤ := {-1, 1}
  let R1 : Finset (Fin m → ℤ) :=
    (signs ×ˢ Finset.univ).image (fun p => singleVec (p.1 * c) p.2)
  let ltPairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1.val < p.2.val)
  let R2 : Finset (Fin m → ℤ) :=
    ((signs ×ˢ signs) ×ˢ ltPairs).image (fun p => pairVec p.1.1 p.1.2 p.2.1 p.2.2)
  let R : Finset (Fin m → ℤ) := R1 ∪ R2
  let S1 : Finset (Fin m → ℤ) := Finset.univ.image (fun i : Fin m => singleVec c i)
  let S2 : Finset (Fin m → ℤ) :=
    (signs ×ˢ ltPairs).image (fun p => pairVec 1 p.1 p.2.1 p.2.2)
  let S : Finset (Fin m → ℤ) := S1 ∪ S2
  -- Closure of R under swapCoord and negLast
  have hswap_R1 : ∀ (i : Fin m) (h : i.val + 1 < m) (s : ℤ) (hs : s ∈ signs) (a : Fin m),
      swapCoord i h (singleVec (s * c) a) =
        singleVec (s * c) (Equiv.swap i ⟨i.val + 1, h⟩ a) := by
    intro i h s _ a; funext k
    simp only [swapCoord, singleVec]
    have : Equiv.swap i ⟨i.val + 1, h⟩ k = a ↔ k = Equiv.swap i ⟨i.val + 1, h⟩ a := by
      constructor
      · intro heq; rw [← heq, Equiv.swap_apply_self]
      · intro heq; rw [heq, Equiv.swap_apply_self]
    simp [this]
  have hswap_R2 : ∀ (i : Fin m) (h : i.val + 1 < m) (s₁ s₂ : ℤ) (a b : Fin m) (hab : a ≠ b),
      swapCoord i h (pairVec s₁ s₂ a b) =
        pairVec s₁ s₂ (Equiv.swap i ⟨i.val + 1, h⟩ a) (Equiv.swap i ⟨i.val + 1, h⟩ b) := by
    intro i h s₁ s₂ a b _; funext k
    simp only [swapCoord, pairVec]
    have ha : Equiv.swap i ⟨i.val + 1, h⟩ k = a ↔ k = Equiv.swap i ⟨i.val + 1, h⟩ a :=
      ⟨fun heq => by rw [← heq, Equiv.swap_apply_self],
       fun heq => by rw [heq, Equiv.swap_apply_self]⟩
    have hb : Equiv.swap i ⟨i.val + 1, h⟩ k = b ↔ k = Equiv.swap i ⟨i.val + 1, h⟩ b :=
      ⟨fun heq => by rw [← heq, Equiv.swap_apply_self],
       fun heq => by rw [heq, Equiv.swap_apply_self]⟩
    simp [ha, hb]
  have hpair_symm : ∀ (s₁ s₂ : ℤ) (a b : Fin m), a ≠ b → pairVec s₁ s₂ a b = pairVec s₂ s₁ b a := by
    intro s₁ s₂ a b hab; funext k; simp only [pairVec]
    by_cases hka : k = a
    · subst k; simp [hab]
    · by_cases hkb : k = b
      · subst k; simp [hka]
      · simp [hka, hkb]
  -- Reachability of all elements of S via IsMatRoot A
  have hreach_single_last : ∃ v, φ v = singleVec c ⟨m - 1, by omega⟩ ∧ IsMatRoot A v := by
    let last : Fin m := ⟨m - 1, by omega⟩
    refine ⟨Pi.single last 1, ?_, IsMatRoot.simple last⟩
    rw [hsingle]
    have : ¬(last.val + 1 < m) := by dsimp [last]; omega
    simp [this, last]
  have hreach_swap : ∀ (i : Fin m) (h : i.val + 1 < m) (w : Fin m → ℤ),
      (∃ v, φ v = w ∧ IsMatRoot A v) → (∃ v, φ v = swapCoord i h w ∧ IsMatRoot A v) := by
    rintro i h w ⟨v, rfl, hv⟩
    exact ⟨simpleRefl A i v, by rw [hrefl, dif_pos h], IsMatRoot.refl i hv⟩
  have hreach_negLast : ∀ (w : Fin m → ℤ),
      (∃ v, φ v = w ∧ IsMatRoot A v) →
      (∃ v, φ v = negLast (by omega) w ∧ IsMatRoot A v) := by
    rintro w ⟨v, rfl, hv⟩
    have hnot : ¬((⟨m - 1, by omega⟩ : Fin m).val + 1 < m) := by dsimp; omega
    exact ⟨simpleRefl A ⟨m - 1, by omega⟩ v, by rw [hrefl, dif_neg hnot],
      IsMatRoot.refl ⟨m - 1, by omega⟩ hv⟩
  have hreach_single : ∀ i : Fin m, ∃ v, φ v = singleVec c i ∧ IsMatRoot A v := by
    intro i
    obtain ⟨d, hd⟩ : ∃ d, m - 1 - i.val = d := ⟨_, rfl⟩
    induction d generalizing i with
    | zero =>
        have hi : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi]; exact hreach_single_last
    | succ d ih =>
        have hlt : i.val + 1 < m := by omega
        have hprev := ih ⟨i.val + 1, hlt⟩ (by dsimp; omega)
        have hsw := hreach_swap i hlt _ hprev
        have heq : swapCoord i hlt (singleVec c ⟨i.val + 1, hlt⟩) = singleVec c i := by
          have := hswap_R1 i hlt 1 (by simp [signs]) ⟨i.val + 1, hlt⟩
          simpa using this
        rwa [heq] at hsw
  have hreach_pair_adj : ∀ (i : Fin m) (h : i.val + 1 < m),
      ∃ v, φ v = pairVec 1 (-1) i ⟨i.val + 1, h⟩ ∧ IsMatRoot A v := by
    intro i h
    exact ⟨Pi.single i 1, by rw [hsingle, dif_pos h], IsMatRoot.simple i⟩
  have hreach_pair_neg : ∀ (a b : Fin m), a.val < b.val →
      ∃ v, φ v = pairVec 1 (-1) a b ∧ IsMatRoot A v := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d, b.val - a.val - 1 = d := ⟨_, rfl⟩
    induction d generalizing b with
    | zero =>
        have hlt : a.val + 1 < m := by omega
        have hb : b = ⟨a.val + 1, hlt⟩ := Fin.ext (by dsimp; omega)
        subst b; exact hreach_pair_adj a hlt
    | succ d ih =>
        have hpos : 0 < b.val := by omega
        let b' : Fin m := ⟨b.val - 1, by omega⟩
        have hab' : a.val < b'.val := by dsimp [b']; omega
        have hlt : b'.val + 1 < m := by dsimp [b']; omega
        have hb : b = ⟨b'.val + 1, hlt⟩ := Fin.ext (by dsimp [b']; omega)
        have hprev := ih b' hab' (by dsimp [b']; omega)
        have hsw := hreach_swap b' hlt _ hprev
        have hab'_ne : a ≠ b' := fun h => by have := congrArg Fin.val h; omega
        have hab_ne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
        have h1 : Equiv.swap b' ⟨b'.val + 1, hlt⟩ a = a := by
          rw [Equiv.swap_apply_of_ne_of_ne hab'_ne (hb ▸ hab_ne)]
        have h2 : Equiv.swap b' ⟨b'.val + 1, hlt⟩ b' = b := by
          rw [Equiv.swap_apply_left, ← hb]
        rw [hswap_R2 b' hlt 1 (-1) a b' hab'_ne, h1, h2] at hsw
        exact hsw
  have hreach_pair_pos : ∀ (a b : Fin m), a.val < b.val →
      ∃ v, φ v = pairVec 1 1 a b ∧ IsMatRoot A v := by
    -- First reach pairVec 1 1 a (m - 1) by negLast on pairVec 1 (-1) a (m - 1)
    have hlast : ∀ (a : Fin m), a.val < m - 1 →
        ∃ v, φ v = pairVec 1 1 a ⟨m - 1, by omega⟩ ∧ IsMatRoot A v := by
      intro a ha
      have hprev := hreach_pair_neg a ⟨m - 1, by omega⟩ ha
      have hnl := hreach_negLast _ hprev
      have heq : negLast (by omega) (pairVec 1 (-1) a ⟨m - 1, by omega⟩) =
          pairVec 1 1 a ⟨m - 1, by omega⟩ := by
        funext k; simp only [negLast, pairVec]
        by_cases hkm : k = ⟨m - 1, by omega⟩
        · subst k
          have hne : (⟨m - 1, by omega⟩ : Fin m) ≠ a := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        · simp only [Function.update_of_ne hkm, pairVec, hkm, ↓reduceIte]
      rwa [heq] at hnl
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d, m - 1 - b.val = d := ⟨_, rfl⟩
    induction d generalizing b with
    | zero =>
        have hb : b = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hb]; exact hlast a (by omega)
    | succ d ih =>
        have hlt : b.val + 1 < m := by omega
        let b' : Fin m := ⟨b.val + 1, hlt⟩
        have hab' : a.val < b'.val := by dsimp [b']; omega
        have hprev := ih b' hab' (by dsimp [b']; omega)
        have hsw := hreach_swap b hlt _ hprev
        have hab_ne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
        have hab'_ne : a ≠ b' := fun h => by have := congrArg Fin.val h; omega
        rw [hswap_R2 b hlt 1 1 a b' hab'_ne,
          Equiv.swap_apply_of_ne_of_ne hab_ne hab'_ne, Equiv.swap_apply_right] at hsw
        exact hsw
  -- Cardinality of S = S1 ∪ S2
  have hS1_card : S1.card = m := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin m
    · intro i₁ i₂ heq
      by_contra hne
      have := congrFun heq i₁
      simp [singleVec, hne] at this; omega
  have hS2_card : S2.card = m * (m - 1) := by
    have hinj : Set.InjOn (fun p : ℤ × (Fin m × Fin m) => pairVec 1 p.1 p.2.1 p.2.2)
        ((signs ×ˢ ltPairs : Finset _) : Set _) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      rcases hp₁ with ⟨hs₁, hlt₁⟩
      rcases hp₂ with ⟨hs₂, hlt₂⟩
      simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
      simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hlt₁ hlt₂
      have hnz1 : p₁.1 ≠ 0 := by rcases hs₁ with h | h <;> omega
      have hne1 : p₁.2.1 ≠ p₁.2.2 := fun h => by have := congrArg Fin.val h; omega
      have hne2 : p₂.2.1 ≠ p₂.2.2 := fun h => by have := congrArg Fin.val h; omega
      have ha1 : p₁.2.1 = p₂.2.1 ∨ p₁.2.1 = p₂.2.2 := by
        by_contra h; push Not at h
        have := congrFun heq p₁.2.1; simp [pairVec, h.1, h.2] at this
      have hb1 : p₁.2.2 = p₂.2.1 ∨ p₁.2.2 = p₂.2.2 := by
        by_contra h; push Not at h
        have := congrFun heq p₁.2.2; simp [pairVec, hne1.symm, h.1, h.2] at this; exact hnz1 this
      have hpa : p₁.2.1 = p₂.2.1 ∧ p₁.2.2 = p₂.2.2 := by
        rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne1
        · exact ⟨h1, h2⟩
        · exfalso; have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; omega
        · exact absurd (h1.trans h2.symm) hne1
      have hs : p₁.1 = p₂.1 := by
        have h := congrFun heq p₁.2.2
        have hne2 : p₂.2.1 ≠ p₂.2.2 := hpa.1 ▸ hpa.2 ▸ hne1
        simp only [pairVec, hpa.1, hpa.2, hne2.symm, ↓reduceIte] at h
        exact h
      exact Prod.ext hs (Prod.ext hpa.1 hpa.2)
    rw [Finset.card_image_of_injOn hinj, Finset.card_product,
      show signs.card = 2 by decide, card_pairs_lt m]
    have h2 : m * (m - 1) % 2 = 0 := by
      cases m with
      | zero => simp
      | succ k =>
          have : (k + 1) * k = k * (k + 1) := mul_comm _ _
          simpa [this] using Nat.even_iff.mp (Nat.even_mul_succ_self k)
    omega
  have hS_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [S1, S2, Finset.mem_image, Finset.mem_product, signs, ltPairs, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    rcases hw1 with ⟨i, rfl⟩
    rcases hw2 with ⟨⟨s, a, b⟩, ⟨hs, hab⟩, heq⟩
    dsimp only at hs hab heq
    have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
    have h1 := congrFun heq a
    have h2 := congrFun heq b
    simp only [pairVec, singleVec, ↓reduceIte, hne.symm] at h1 h2
    by_cases hai : a = i
    · subst a; simp [hne.symm] at h2; rcases hs with h | h <;> omega
    · simp [hai] at h1
  have hS_card : S.card = m * m := by
    rw [Finset.card_union_of_disjoint hS_disj, hS1_card, hS2_card]
    cases m with
    | zero => omega
    | succ k => simp; ring
  have hmain := matPosRoots_of_embed A φ hφ R S
    (by
      intro i; rw [hsingle]
      by_cases h : i.val + 1 < m
      · simp only [h, ↓reduceDIte]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨((1, -1), (i, ⟨i.val + 1, h⟩)), ?_, rfl⟩)
        refine Finset.mem_product.mpr ⟨by simp [signs], ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · simp only [h, ↓reduceDIte]
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(1, i), by simp [signs], ?_⟩)
        simp)
    (by
      intro i v hv
      rw [hrefl]
      by_cases h : i.val + 1 < m
      · simp only [h, ↓reduceDIte]
        simp only [R, Finset.mem_union] at hv ⊢
        rcases hv with h1 | h2
        · left
          simp only [R1, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at h1 ⊢
          rcases h1 with ⟨⟨s, a⟩, hs, heq⟩
          dsimp only at hs heq
          rw [← heq, hswap_R1 i h s hs a]
          exact ⟨(s, Equiv.swap i ⟨i.val + 1, h⟩ a), hs, rfl⟩
        · right
          simp only [R2, Finset.mem_image, Finset.mem_product, ltPairs, Finset.mem_filter,
            Finset.mem_univ, true_and] at h2 ⊢
          rcases h2 with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨hs₁, hs₂⟩, hab⟩, heq⟩
          dsimp only at hs₁ hs₂ hab heq
          have hab_ne : a ≠ b := fun he => by have := congrArg Fin.val he; omega
          rw [← heq, hswap_R2 i h s₁ s₂ a b hab_ne]
          let a' := Equiv.swap i ⟨i.val + 1, h⟩ a
          let b' := Equiv.swap i ⟨i.val + 1, h⟩ b
          have hne' : a' ≠ b' := (Equiv.swap i ⟨i.val + 1, h⟩).injective.ne hab_ne
          by_cases hlt' : a'.val < b'.val
          · exact ⟨((s₁, s₂), (a', b')), ⟨⟨hs₁, hs₂⟩, hlt'⟩, rfl⟩
          · have hlt'' : b'.val < a'.val := by
              have : a'.val ≠ b'.val := fun he => hne' (Fin.ext he)
              omega
            refine ⟨((s₂, s₁), (b', a')), ⟨⟨hs₂, hs₁⟩, hlt''⟩, ?_⟩
            exact (hpair_symm s₁ s₂ a' b' hne').symm
      · simp only [h, ↓reduceDIte]
        simp only [R, Finset.mem_union] at hv ⊢
        rcases hv with h1 | h2
        · left
          simp only [R1, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at h1 ⊢
          rcases h1 with ⟨⟨s, a⟩, hs, heq⟩
          dsimp only at hs heq
          rw [← heq]
          by_cases ham : a = ⟨m - 1, by omega⟩
          · rw [ham]
            refine ⟨(-s, ⟨m - 1, by omega⟩), ?_, ?_⟩
            · simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
              rcases hs with rfl | rfl <;> omega
            · funext k; simp only [negLast, singleVec]
              by_cases hk : k = ⟨m - 1, by omega⟩
              · subst k; simp
              · simp [singleVec, hk]
          · refine ⟨(s, a), hs, ?_⟩
            funext k; simp only [negLast, singleVec]
            by_cases hk : k = ⟨m - 1, by omega⟩
            · subst k; simp [Ne.symm ham]
            · simp [Function.update_of_ne hk, singleVec]
        · right
          simp only [R2, Finset.mem_image, Finset.mem_product, ltPairs, Finset.mem_filter,
            Finset.mem_univ, true_and] at h2 ⊢
          rcases h2 with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨hs₁, hs₂⟩, hab⟩, heq⟩
          dsimp only at hs₁ hs₂ hab heq
          rw [← heq]
          have ham : a ≠ ⟨m - 1, by omega⟩ := fun he => by
            have := congrArg Fin.val he; dsimp at this; omega
          by_cases hbm : b = ⟨m - 1, by omega⟩
          · rw [hbm] at hab ⊢
            refine ⟨((s₁, -s₂), (a, ⟨m - 1, by omega⟩)), ⟨⟨hs₁, ?_⟩, hab⟩, ?_⟩
            · simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs₂ ⊢
              rcases hs₂ with rfl | rfl <;> omega
            · funext k; simp only [negLast, pairVec]
              by_cases hk : k = ⟨m - 1, by omega⟩
              · subst k; simp [Ne.symm ham]
              · simp [pairVec, hk]
          · refine ⟨((s₁, s₂), (a, b)), ⟨⟨hs₁, hs₂⟩, hab⟩, ?_⟩
            funext k; simp only [negLast, pairVec]
            by_cases hk : k = ⟨m - 1, by omega⟩
            · subst k; simp [Ne.symm ham, Ne.symm hbm]
            · simp [Function.update_of_ne hk, pairVec])
    (by
      intro v hv hpos _
      simp only [R, Finset.mem_union] at hv
      rcases hv with h1 | h2
      · simp only [R1, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at h1
        rcases h1 with ⟨⟨s, a⟩, hs, heq⟩
        dsimp only at hs heq
        have hs1 : s = 1 := (hpos_single v s a heq.symm hs).mp hpos
        subst s
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩)
        simpa using heq
      · simp only [R2, Finset.mem_image, Finset.mem_product, ltPairs, Finset.mem_filter,
          Finset.mem_univ, true_and] at h2
        rcases h2 with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨hs₁, hs₂⟩, hab⟩, heq⟩
        dsimp only at hs₁ hs₂ hab heq
        have hs1 : s₁ = 1 := (hpos_pair v s₁ s₂ a b hab heq.symm hs₁ hs₂).mp hpos
        subst s₁
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s₂, (a, b)), ?_, heq⟩)
        exact Finset.mem_product.mpr ⟨hs₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩)
    (by
      intro w hw
      simp only [S, Finset.mem_union] at hw
      rcases hw with h1 | h2
      · simp only [S1, Finset.mem_image, Finset.mem_univ, true_and] at h1
        rcases h1 with ⟨i, rfl⟩
        obtain ⟨v, hvw, hvr⟩ := hreach_single i
        refine ⟨v, hvw, hvr,
          (hpos_single v 1 i (by simpa using hvw) (by simp)).mpr rfl, ?_⟩
        intro h0; subst v; rw [hφ0] at hvw
        have := congrFun hvw i; simp only [singleVec, Pi.zero_apply, ↓reduceIte] at this; omega
      · simp only [S2, Finset.mem_image, Finset.mem_product, signs, ltPairs, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        rcases h2 with ⟨⟨s, a, b⟩, ⟨hs, hab⟩, rfl⟩
        have hreach : ∃ v, φ v = pairVec 1 s a b ∧ IsMatRoot A v := by
          rcases hs with rfl | rfl
          · exact hreach_pair_neg a b hab
          · exact hreach_pair_pos a b hab
        obtain ⟨v, hvw, hvr⟩ := hreach
        have hs' : s ∈ signs := by simp [signs, hs]
        refine ⟨v, hvw, hvr,
          (hpos_pair v 1 s a b hab hvw (by simp) hs').mpr rfl, ?_⟩
        intro h0; subst v; rw [hφ0] at hvw
        have := congrFun hvw a; simp only [pairVec, Pi.zero_apply, ↓reduceIte] at this; omega)
  rw [hS_card] at hmain
  exact hmain

lemma matPosRoots_cartanB {m : ℕ} (hm : 2 ≤ m) :
    (matPosRoots (cartanB m)).Finite ∧ (matPosRoots (cartanB m)).ncard = m * m := by
  refine signedPerm_matPosRoots hm (cartanB m) 1 (by omega) (phiB m) (phiB_injective m)
    (by funext k; simp [phiB]) (phiB_single m) (phiB_simpleRefl m hm) ?_ ?_
  · intro v s i hv hs
    have hveq : v = psiB m (singleVec (s * 1) i) := by rw [← hv, psiB_phiB]
    rw [hveq]
    have hval : ∀ k : Fin m, psiB m (singleVec (s * 1) i) k = if i.val ≤ k.val then s else 0 := by
      intro k; dsimp [psiB, singleVec]
      by_cases hik : i.val ≤ k.val
      · simp only [hik, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩)).elim
      · simp only [hik, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have : j ≠ i := fun h => hik (h ▸ hj)
        simp [this]
    simp_rw [hval]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    constructor
    · intro h; have := h i; simp at this; rcases hs with rfl | rfl <;> omega
    · rintro rfl k; split_ifs <;> omega
  · intro v s₁ s₂ i j hij hv hs₁ hs₂
    have hveq : v = psiB m (pairVec s₁ s₂ i j) := by rw [← hv, psiB_phiB]
    rw [hveq]
    have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
    have hval : ∀ k : Fin m, psiB m (pairVec s₁ s₂ i j) k =
        (if i.val ≤ k.val then s₁ else 0) + (if j.val ≤ k.val then s₂ else 0) := by
      intro k; dsimp [psiB, pairVec]
      have hpt : ∀ x : Fin m, (if x = i then s₁ else if x = j then s₂ else 0) =
          (if x = i then s₁ else 0) + (if x = j then s₂ else 0) := by
        intro x; by_cases hxi : x = i
        · subst x; simp [hne]
        · by_cases hxj : x = j
          · subst x; simp [hxi]
          · simp [hxi, hxj]
      simp_rw [hpt, Finset.sum_add_distrib]
      congr 1
      · by_cases hik : i.val ≤ k.val
        · simp only [hik, ↓reduceIte]; rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi]
          · intro hi; exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩)).elim
        · simp only [hik, ↓reduceIte]; refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : x ≠ i := fun h => hik (h ▸ hx); simp [this]
      · by_cases hjk : j.val ≤ k.val
        · simp only [hjk, ↓reduceIte]; rw [Finset.sum_eq_single j]
          · simp
          · intro x _ hxj; simp [hxj]
          · intro hj; exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)).elim
        · simp only [hjk, ↓reduceIte]; refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : x ≠ j := fun h => hjk (h ▸ hx); simp [this]
    simp_rw [hval]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    constructor
    · intro h; have := h i
      simp only [le_refl, ↓reduceIte, show ¬(j.val ≤ i.val) by omega, add_zero] at this
      rcases hs₁ with rfl | rfl <;> omega
    · rintro rfl k; rcases hs₂ with rfl | rfl <;> split_ifs <;> omega

private def phiC (m : ℕ) (v : Fin m → ℤ) : Fin m → ℤ :=
  fun k => (if k.val + 1 = m then 2 * v k else v k) -
    (if h : 0 < k.val then v ⟨k.val - 1, by omega⟩ else 0)

private lemma psiB_phiC (m : ℕ) (v : Fin m → ℤ) (k : Fin m) :
    psiB m (phiC m v) k = if k.val + 1 = m then 2 * v k else v k := by
  have hdiff : ∀ j : Fin m, phiC m v j =
      phiB m v j + (if j.val + 1 = m then v j else 0) := by
    intro j; dsimp [phiC, phiB]; split_ifs <;> ring
  dsimp [psiB]
  simp_rw [hdiff, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ k.val), phiB m v j = v k :=
    congrFun (psiB_phiB m v) k
  rw [h1]
  by_cases hkm : k.val + 1 = m
  · simp only [hkm, ↓reduceIte]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ k.val),
        (if j.val + 1 = m then v j else 0) = v k := by
      rw [Finset.sum_eq_single k]
      · simp [hkm]
      · intro j _ hjk
        have : j.val + 1 ≠ m := fun h => hjk (Fin.ext (by omega))
        simp [this]
      · intro hk; exact absurd (by simp) hk
    rw [h2]; ring
  · simp only [hkm, ↓reduceIte]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ k.val),
        (if j.val + 1 = m then v j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have : j.val + 1 ≠ m := by omega
      simp [this]
    rw [h2]; ring

private lemma phiC_injective (m : ℕ) : Function.Injective (phiC m) := by
  intro v₁ v₂ h
  funext k
  have h1 := psiB_phiC m v₁ k
  have h2 := psiB_phiC m v₂ k
  rw [h] at h1
  have := h1.symm.trans h2
  split_ifs at this <;> omega

private lemma phiC_single (m : ℕ) (i : Fin m) :
    phiC m (Pi.single i (1 : ℤ)) =
      if h : i.val + 1 < m then pairVec 1 (-1) i ⟨i.val + 1, h⟩
      else singleVec 2 i := by
  have hdiff : ∀ k : Fin m, phiC m (Pi.single i (1 : ℤ)) k =
      phiB m (Pi.single i (1 : ℤ)) k +
        (if k.val + 1 = m then (Pi.single i (1 : ℤ) : Fin m → ℤ) k else 0) := by
    intro k; dsimp [phiC, phiB]; split_ifs <;> ring
  funext k
  rw [hdiff, phiB_single]
  by_cases h : i.val + 1 < m
  · simp only [h, ↓reduceDIte]
    by_cases hkm : k.val + 1 = m
    · have hki : k ≠ i := fun heq => by have := congrArg Fin.val heq; omega
      simp [hkm, Pi.single_eq_of_ne hki]
    · simp [hkm]
  · simp only [h, ↓reduceDIte, singleVec]
    have him : i.val + 1 = m := by omega
    by_cases hki : k = i
    · subst k; simp [him]
    · simp [hki]

private lemma simpleRefl_cartanC_apply (m : ℕ) (hm : 2 ≤ m) (i : Fin m) (v : Fin m → ℤ) :
    simpleRefl (cartanC m) i v =
      if h : i.val + 1 < m then
        Function.update v i
          (-v i + (if h0 : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) +
            (if i.val + 2 = m then 2 * v ⟨i.val + 1, h⟩ else v ⟨i.val + 1, h⟩))
      else
        Function.update v i (-v i + v ⟨m - 2, by omega⟩) := by
  by_cases h : i.val + 1 < m
  · simp only [h, ↓reduceDIte, simpleRefl]
    have hsum : ∑ j : Fin m, cartanC m i j * v j =
        2 * v i - (if h0 : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) -
          (if i.val + 2 = m then 2 * v ⟨i.val + 1, h⟩ else v ⟨i.val + 1, h⟩) := by
      let p₁ : Fin m → ℤ := fun j => if j = i then 2 * v i else 0
      let p₂ : Fin m → ℤ := fun j => if j.val + 1 = i.val then -v j else 0
      let p₃ : Fin m → ℤ := fun j =>
        if j = ⟨i.val + 1, h⟩ then -(if i.val + 2 = m then 2 * v j else v j) else 0
      have hpt : ∀ j : Fin m, cartanC m i j * v j = p₁ j + p₂ j + p₃ j := by
        intro j; simp only [p₁, p₂, p₃, cartanC]
        by_cases hji : j = i
        · subst j
          have h2 : i ≠ ⟨i.val + 1, h⟩ := fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega
          simp [h2]
        · have hij : i ≠ j := Ne.symm hji
          by_cases h1 : j.val + 1 = i.val
          · have h2 : j ≠ ⟨i.val + 1, h⟩ := fun heq => by
              have := congrArg Fin.val heq; dsimp at this; omega
            have ha : ¬(i.val + 2 = m ∧ j.val + 1 = m) := by omega
            have hb : ¬(i.val + 1 = m ∧ j.val + 2 = m) := by omega
            have hc : (i.val + 2 < m ∧ j.val = i.val + 1) ∨ (j.val + 2 < m ∧ i.val = j.val + 1) :=
              Or.inr ⟨by omega, h1.symm⟩
            rw [if_neg hij, if_neg ha, if_neg hb, if_pos hc, if_neg hji, if_pos h1, if_neg h2]; ring
          · by_cases h2 : j = ⟨i.val + 1, h⟩
            · subst j
              by_cases him : i.val + 2 = m
              · have ha : i.val + 2 = m ∧ i.val + 1 + 1 = m := ⟨him, by omega⟩
                rw [if_neg hij, if_pos ha, if_neg hji, if_neg h1, if_pos rfl, if_pos him]; ring
              · have ha : ¬(i.val + 2 = m ∧ i.val + 1 + 1 = m) := by omega
                have hb : ¬(i.val + 1 = m ∧ i.val + 1 + 2 = m) := by omega
                have hc : (i.val + 2 < m ∧ i.val + 1 = i.val + 1) ∨
                    (i.val + 1 + 2 < m ∧ i.val = i.val + 1 + 1) := Or.inl ⟨by omega, rfl⟩
                rw [if_neg hij, if_neg ha, if_neg hb, if_pos hc, if_neg hji, if_neg h1, if_pos rfl,
                  if_neg him]; ring
            · have hjv : j.val ≠ i.val + 1 := fun heq => h2 (Fin.ext heq)
              have ha : ¬(i.val + 2 = m ∧ j.val + 1 = m) := by omega
              have hb : ¬(i.val + 1 = m ∧ j.val + 2 = m) := by omega
              have hc : ¬((i.val + 2 < m ∧ j.val = i.val + 1) ∨
                  (j.val + 2 < m ∧ i.val = j.val + 1)) := by omega
              rw [if_neg hij, if_neg ha, if_neg hb, if_neg hc, if_neg hji, if_neg h1, if_neg h2]
              ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have s1 : ∑ j : Fin m, p₁ j = 2 * v i := by simp [p₁]
      have s3 : ∑ j : Fin m, p₃ j =
          -(if i.val + 2 = m then 2 * v ⟨i.val + 1, h⟩ else v ⟨i.val + 1, h⟩) := by simp [p₃]
      have s2 : ∑ j : Fin m, p₂ j =
          -(if h0 : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) := by
        by_cases h0 : 0 < i.val
        · simp only [h0, ↓reduceDIte, p₂]
          have : ∀ j : Fin m, (if j.val + 1 = i.val then -v j else 0) =
              if j = ⟨i.val - 1, by omega⟩ then -v ⟨i.val - 1, by omega⟩ else 0 := by
            intro j
            by_cases hj : j = ⟨i.val - 1, by omega⟩
            · subst j; simp [show i.val - 1 + 1 = i.val by omega]
            · have : j.val + 1 ≠ i.val := fun heq => hj (Fin.ext (by dsimp; omega))
              simp [hj, this]
          simp_rw [this]; simp
        · simp only [h0, ↓reduceDIte, p₂, neg_zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : j.val + 1 ≠ i.val := by omega
          simp [this]
      rw [s1, s2, s3]; ring
    rw [hsum]; congr 1; ring
  · simp only [h, ↓reduceDIte, simpleRefl]
    have him : i.val + 1 = m := by omega
    have hsum : ∑ j : Fin m, cartanC m i j * v j = 2 * v i - v ⟨m - 2, by omega⟩ := by
      let p₁ : Fin m → ℤ := fun j => if j = i then 2 * v i else 0
      let p₂ : Fin m → ℤ := fun j => if j = ⟨m - 2, by omega⟩ then -v j else 0
      have hpt : ∀ j : Fin m, cartanC m i j * v j = p₁ j + p₂ j := by
        intro j; simp only [p₁, p₂, cartanC]
        by_cases hji : j = i
        · subst j
          have h2 : i ≠ ⟨m - 2, by omega⟩ := fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega
          simp [h2]
        · have hij : i ≠ j := Ne.symm hji
          by_cases h2 : j = ⟨m - 2, by omega⟩
          · subst j
            have ha : ¬(i.val + 2 = m ∧ m - 2 + 1 = m) := by omega
            have hb : i.val + 1 = m ∧ m - 2 + 2 = m := ⟨him, by omega⟩
            rw [if_neg hij, if_neg ha, if_pos hb, if_neg hji, if_pos rfl]; ring
          · have hjv : j.val ≠ m - 2 := fun heq => h2 (Fin.ext heq)
            have ha : ¬(i.val + 2 = m ∧ j.val + 1 = m) := by omega
            have hb : ¬(i.val + 1 = m ∧ j.val + 2 = m) := by omega
            have hc : ¬((i.val + 2 < m ∧ j.val = i.val + 1) ∨
                (j.val + 2 < m ∧ i.val = j.val + 1)) := by omega
            rw [if_neg hij, if_neg ha, if_neg hb, if_neg hc, if_neg hji, if_neg h2]; ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have s1 : ∑ j : Fin m, p₁ j = 2 * v i := by simp [p₁]
      have s2 : ∑ j : Fin m, p₂ j = -v ⟨m - 2, by omega⟩ := by simp [p₂]
      rw [s1, s2]; ring
    rw [hsum]; congr 1; ring

private lemma phiC_simpleRefl (m : ℕ) (hm : 2 ≤ m) (i : Fin m) (v : Fin m → ℤ) :
    phiC m (simpleRefl (cartanC m) i v) =
      if h : i.val + 1 < m then swapCoord i h (phiC m v)
      else negLast (by omega) (phiC m v) := by
  rw [simpleRefl_cartanC_apply m hm i v]
  by_cases h : i.val + 1 < m
  · simp only [h, ↓reduceDIte]
    funext k; dsimp [phiC, swapCoord]
    by_cases hki : k = i
    · subst k
      have him : i.val + 1 ≠ m := by omega
      have hpos1 : 0 < i.val + 1 := by omega
      have heq1 : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
      simp only [him, ↓reduceIte, Function.update_self, Equiv.swap_apply_left, hpos1,
        ↓reduceDIte, heq1]
      by_cases h0 : 0 < i.val
      · have hne0 : (⟨i.val - 1, by omega⟩ : Fin m) ≠ i := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        simp only [h0, ↓reduceDIte, Function.update_of_ne hne0]
        by_cases hi2 : i.val + 2 = m
        · simp [hi2]; ring
        · simp [hi2]; ring
      · simp only [h0, ↓reduceDIte]
        by_cases hi2 : i.val + 2 = m
        · simp [hi2]; ring
        · simp [hi2]; ring
    · by_cases hk1 : k = ⟨i.val + 1, h⟩
      · subst k
        have him : i.val + 1 ≠ m := by omega
        have hpos1 : 0 < i.val + 1 := by omega
        have heq1 : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
        simp only [Function.update_of_ne hki, hpos1, ↓reduceDIte, heq1, Function.update_self,
          Equiv.swap_apply_right, him, ↓reduceIte]
        by_cases hi2 : i.val + 2 = m
        · simp [hi2]; ring
        · simp [hi2]; ring
      · simp only [Function.update_of_ne hki, Equiv.swap_apply_of_ne_of_ne hki hk1]
        by_cases h0 : 0 < k.val
        · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ i := by
            intro heq; apply hk1; apply Fin.ext
            have := congrArg Fin.val heq; dsimp at this ⊢; omega
          simp [h0, Function.update_of_ne hne]
        · simp [h0]
  · simp only [h, ↓reduceDIte]
    have hm1 : m - 1 < m := by omega
    have him : i = ⟨m - 1, hm1⟩ := Fin.ext (by dsimp; omega)
    funext k; dsimp [phiC, negLast]
    simp only [him]
    by_cases hki : k = ⟨m - 1, hm1⟩
    · subst k
      have hpos : 0 < m - 1 := by omega
      have heq : (⟨m - 1 - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hne : (⟨m - 2, by omega⟩ : Fin m) ≠ ⟨m - 1, hm1⟩ := by
        intro h'; have := congrArg Fin.val h'; dsimp at this; omega
      have hm1_eq : m - 1 + 1 = m := by omega
      simp only [hm1_eq, ↓reduceIte, Function.update_self, hpos, ↓reduceDIte, heq,
        Function.update_of_ne hne]
      ring
    · simp only [Function.update_of_ne hki]
      by_cases h0 : 0 < k.val
      · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ ⟨m - 1, hm1⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        simp [phiC, h0, Function.update_of_ne hne]
      · simp [phiC, h0]

lemma matPosRoots_cartanC {m : ℕ} (hm : 2 ≤ m) :
    (matPosRoots (cartanC m)).Finite ∧ (matPosRoots (cartanC m)).ncard = m * m := by
  refine signedPerm_matPosRoots hm (cartanC m) 2 (by omega) (phiC m) (phiC_injective m)
    (by funext k; simp [phiC]) (phiC_single m) (phiC_simpleRefl m hm) ?_ ?_
  · intro v s i hv hs
    have hval : ∀ k : Fin m, (if k.val + 1 = m then 2 * v k else v k) =
        if i.val ≤ k.val then s * 2 else 0 := by
      intro k
      have h1 := psiB_phiC m v k
      rw [hv] at h1
      rw [← h1]
      dsimp [psiB, singleVec]
      by_cases hik : i.val ≤ k.val
      · simp only [hik, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩)).elim
      · simp only [hik, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have : j ≠ i := fun h => hik (h ▸ hj)
        simp [this]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    constructor
    · intro h
      have h1 := hval i
      have hi := h i
      simp only [le_refl, ↓reduceIte] at h1
      rcases hs with rfl | rfl <;> split_ifs at h1 <;> omega
    · rintro rfl k
      have h1 := hval k
      split_ifs at h1 <;> omega
  · intro v s₁ s₂ i j hij hv hs₁ hs₂
    have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
    have hval : ∀ k : Fin m, (if k.val + 1 = m then 2 * v k else v k) =
        (if i.val ≤ k.val then s₁ else 0) + (if j.val ≤ k.val then s₂ else 0) := by
      intro k
      have h1 := psiB_phiC m v k
      rw [hv] at h1
      rw [← h1]
      dsimp [psiB, pairVec]
      have hpt : ∀ x : Fin m, (if x = i then s₁ else if x = j then s₂ else 0) =
          (if x = i then s₁ else 0) + (if x = j then s₂ else 0) := by
        intro x; by_cases hxi : x = i
        · subst x; simp [hne]
        · by_cases hxj : x = j
          · subst x; simp [hxi]
          · simp [hxi, hxj]
      simp_rw [hpt, Finset.sum_add_distrib]
      congr 1
      · by_cases hik : i.val ≤ k.val
        · simp only [hik, ↓reduceIte]; rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi]
          · intro hi; exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩)).elim
        · simp only [hik, ↓reduceIte]; refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : x ≠ i := fun h => hik (h ▸ hx); simp [this]
      · by_cases hjk : j.val ≤ k.val
        · simp only [hjk, ↓reduceIte]; rw [Finset.sum_eq_single j]
          · simp
          · intro x _ hxj; simp [hxj]
          · intro hj; exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)).elim
        · simp only [hjk, ↓reduceIte]; refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : x ≠ j := fun h => hjk (h ▸ hx); simp [this]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    constructor
    · intro h
      have h1 := hval i
      have hi := h i
      simp only [le_refl, ↓reduceIte, show ¬(j.val ≤ i.val) by omega, add_zero] at h1
      rcases hs₁ with rfl | rfl <;> split_ifs at h1 <;> omega
    · rintro rfl k
      have h1 := hval k
      rcases hs₂ with rfl | rfl <;> split_ifs at h1 <;> omega

lemma matPosRoots_of_embed_type {α γ : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℤ) (φ : (α → ℤ) → γ) (hφ : Function.Injective φ)
    (R S : Finset γ)
    (hsimple : ∀ i, φ (Pi.single i 1) ∈ R)
    (hrefl : ∀ i v, φ v ∈ R → φ (simpleRefl A i v) ∈ R)
    (hpos_sub : ∀ v, φ v ∈ R → (∀ k, 0 ≤ v k) → v ≠ 0 → φ v ∈ S)
    (hS_reach : ∀ w ∈ S, ∃ v, φ v = w ∧ IsMatRoot A v ∧ (∀ k, 0 ≤ v k) ∧ v ≠ 0) :
    (matPosRoots A).Finite ∧ (matPosRoots A).ncard = S.card := by
  have hmemR : ∀ {v}, IsMatRoot A v → φ v ∈ R := by
    intro v hv
    induction hv with
    | simple i => exact hsimple i
    | refl i _ ih => exact hrefl i _ ih
  have himg : φ '' matPosRoots A = (S : Set γ) := by
    ext w
    constructor
    · rintro ⟨v, ⟨hr, hpos, hne⟩, rfl⟩
      exact hpos_sub v (hmemR hr) hpos hne
    · intro hw
      obtain ⟨v, hvw, hr, hpos, hne⟩ := hS_reach w hw
      exact ⟨v, ⟨hr, hpos, hne⟩, hvw⟩
  have hfin : (matPosRoots A).Finite := by
    have hfin_img : (φ '' matPosRoots A).Finite := by
      rw [himg]; exact S.finite_toSet
    exact hfin_img.of_finite_image (hφ.injOn)
  have hcard : (matPosRoots A).ncard = S.card := by
    calc (matPosRoots A).ncard
        = (φ '' matPosRoots A).ncard := (Set.ncard_image_of_injective _ hφ).symm
      _ = (S : Set γ).ncard := by rw [himg]
      _ = S.card := Set.ncard_coe_finset S
  exact ⟨hfin, hcard⟩

private lemma isMatRoot_foldr {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℤ) (i : α) :
    ∀ l : List α, IsMatRoot A (l.foldr (simpleRefl A) (Pi.single i 1))
  | [] => IsMatRoot.simple i
  | j :: l => IsMatRoot.refl j (isMatRoot_foldr A i l)

/-! ### Classical Type D_m (`m ≥ 2`) -/

private lemma matPosRoots_cartanD_two :
    (matPosRoots (cartanD 2)).Finite ∧ (matPosRoots (cartanD 2)).ncard = 2 := by
  let φ : (Fin 2 → ℤ) → ℤ × ℤ := fun v => (v 0, v 1)
  have hφ : Function.Injective φ := by
    intro v₁ v₂ h
    funext k
    fin_cases k <;> simp [φ, Prod.mk.injEq] at h <;> tauto
  let R : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}
  let S : Finset (ℤ × ℤ) := {(1, 0), (0, 1)}
  have hrefl : ∀ (i : Fin 2) (v : Fin 2 → ℤ),
      φ (simpleRefl (cartanD 2) i v) =
        if i = 0 then (-v 0, v 1) else (v 0, -v 1) := by
    intro i v
    fin_cases i <;>
      simp [φ, simpleRefl, cartanD, simplyLacedMatrix, Fin.sum_univ_two] <;> ring
  have hmain := matPosRoots_of_embed_type (cartanD 2) φ hφ R S
    (by
      intro i; fin_cases i <;> simp [φ, R])
    (by
      intro i v hv
      rw [hrefl]
      simp only [φ, R, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hv ⊢
      fin_cases i <;> rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
    (by
      intro v hv hpos hne
      simp only [φ, R, S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hv ⊢
      have h0 := hpos 0; have h1 := hpos 1
      rcases hv with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega)
    (by
      intro w hw
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · refine ⟨Pi.single 0 1, by simp [φ], IsMatRoot.simple 0, ?_, ?_⟩
        · intro k; fin_cases k <;> simp
        · intro h0; have := congrFun h0 0; simp at this
      · refine ⟨Pi.single 1 1, by simp [φ], IsMatRoot.simple 1, ?_, ?_⟩
        · intro k; fin_cases k <;> simp
        · intro h0; have := congrFun h0 1; simp at this)
  simpa [S] using hmain

private lemma cartanIso_cartanD3_cartanA3 : CartanIso (cartanD 3) (cartanA 3) := by
  refine ⟨Equiv.swap (1 : Fin 3) (2 : Fin 3), ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private def phiD (m : ℕ) (hm : 4 ≤ m) (v : Fin m → ℤ) : Fin m → ℤ :=
  fun k =>
    if k.val = 0 then v ⟨0, by omega⟩ - v ⟨1, by omega⟩
    else if k.val = 1 then v ⟨0, by omega⟩ + v ⟨1, by omega⟩ - v ⟨2, by omega⟩
    else v k - (if h : k.val + 1 < m then v ⟨k.val + 1, h⟩ else 0)

private def negSwap01 {m : ℕ} (hm : 2 ≤ m) (w : Fin m → ℤ) : Fin m → ℤ :=
  fun k =>
    if k.val = 0 then -w ⟨1, by omega⟩
    else if k.val = 1 then -w ⟨0, by omega⟩
    else w k

private lemma sum_tail_phiD (m : ℕ) (hm : 4 ≤ m) (v : Fin m → ℤ) (k : Fin m)
    (hk : 2 ≤ k.val) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => k.val ≤ j.val), phiD m hm v j = v k := by
  have haux : ∀ d : ℕ, ∀ k : Fin m, 2 ≤ k.val → m - k.val = d →
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => k.val ≤ j.val), phiD m hm v j = v k := by
    intro d
    induction d with
    | zero => intro k _ hd; omega
    | succ d ih =>
        intro k hk hd
        by_cases hlast : k.val + 1 < m
        · let k1 : Fin m := ⟨k.val + 1, hlast⟩
          have hsplit : Finset.univ.filter (fun j : Fin m => k.val ≤ j.val) =
              insert k (Finset.univ.filter (fun j : Fin m => k1.val ≤ j.val)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k1]
            constructor
            · intro hkj
              by_cases heq : j.val = k.val
              · left; exact Fin.ext heq
              · right; omega
            · rintro (rfl | h) <;> omega
          have hnotmem : k ∉ Finset.univ.filter (fun j : Fin m => k1.val ≤ j.val) := by
            simp [k1]
          rw [hsplit, Finset.sum_insert hnotmem,
            ih k1 (by dsimp [k1]; omega) (by dsimp [k1]; omega)]
          dsimp [phiD, k1]
          have h0 : k.val ≠ 0 := by omega
          have h1 : k.val ≠ 1 := by omega
          simp only [h0, h1, hlast, ↓reduceIte, ↓reduceDIte]
          ring
        · have hset : Finset.univ.filter (fun j : Fin m => k.val ≤ j.val) = {k} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hkj; exact Fin.ext (by omega)
            · rintro rfl; exact le_refl _
          rw [hset, Finset.sum_singleton]
          dsimp [phiD]
          have h0 : k.val ≠ 0 := by omega
          have h1 : k.val ≠ 1 := by omega
          simp only [h0, h1, hlast, ↓reduceIte, ↓reduceDIte, sub_zero]
  exact haux (m - k.val) k hk rfl

private lemma sum_all_phiD (m : ℕ) (hm : 4 ≤ m) (v : Fin m → ℤ) :
    (∑ j : Fin m, phiD m hm v j = 2 * v ⟨0, by omega⟩) ∧
    (-phiD m hm v ⟨0, by omega⟩ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => 1 ≤ j.val), phiD m hm v j =
        2 * v ⟨1, by omega⟩) := by
  let f0 : Fin m := ⟨0, by omega⟩
  let f1 : Fin m := ⟨1, by omega⟩
  let f2 : Fin m := ⟨2, by omega⟩
  have htail2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => 2 ≤ j.val), phiD m hm v j = v f2 :=
    sum_tail_phiD m hm v f2 (by dsimp [f2]; omega)
  have h1set : Finset.univ.filter (fun j : Fin m => 1 ≤ j.val) =
      insert f1 (Finset.univ.filter (fun j : Fin m => 2 ≤ j.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, f1]
    constructor
    · intro hj
      by_cases heq : j.val = 1
      · left; exact Fin.ext heq
      · right; omega
    · rintro (rfl | h)
      · dsimp [f1]; omega
      · omega
  have hf1_not : f1 ∉ Finset.univ.filter (fun j : Fin m => 2 ≤ j.val) := by simp [f1]
  have hsum1 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => 1 ≤ j.val), phiD m hm v j =
      v f0 + v f1 := by
    rw [h1set, Finset.sum_insert hf1_not, htail2]
    dsimp [phiD, f0, f1, f2]; ring
  have h0set : (Finset.univ : Finset (Fin m)) =
      insert f0 (Finset.univ.filter (fun j : Fin m => 1 ≤ j.val)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, f0]
    by_cases heq : j.val = 0
    · exact iff_of_true trivial (Or.inl (Fin.ext heq))
    · exact iff_of_true trivial (Or.inr (by omega))
  have hf0_not : f0 ∉ Finset.univ.filter (fun j : Fin m => 1 ≤ j.val) := by simp [f0]
  have hval0 : phiD m hm v f0 = v f0 - v f1 := by dsimp [phiD, f0, f1]
  constructor
  · rw [h0set, Finset.sum_insert hf0_not, hval0, hsum1]; ring
  · rw [hval0, hsum1]; ring

private lemma phiD_injective (m : ℕ) (hm : 4 ≤ m) : Function.Injective (phiD m hm) := by
  intro v₁ v₂ h
  funext k
  by_cases h0 : k.val = 0
  · have hk : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hk]
    have ha := (sum_all_phiD m hm v₁).1
    have hb := (sum_all_phiD m hm v₂).1
    rw [h] at ha; omega
  · by_cases h1 : k.val = 1
    · have hk : k = ⟨1, by omega⟩ := Fin.ext h1; rw [hk]
      have ha := (sum_all_phiD m hm v₁).2
      have hb := (sum_all_phiD m hm v₂).2
      rw [h] at ha; omega
    · have hk : 2 ≤ k.val := by omega
      have ha := sum_tail_phiD m hm v₁ k hk
      have hb := sum_tail_phiD m hm v₂ k hk
      rw [h] at ha; exact ha.symm.trans hb

private lemma phiD_single (m : ℕ) (hm : 4 ≤ m) (i : Fin m) :
    phiD m hm (Pi.single i (1 : ℤ)) =
      if i.val = 0 then pairVec 1 1 ⟨0, by omega⟩ ⟨1, by omega⟩
      else if i.val = 1 then pairVec (-1) 1 ⟨0, by omega⟩ ⟨1, by omega⟩
      else pairVec (-1) 1 ⟨i.val - 1, by omega⟩ i := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, hm0⟩ := Fin.ext h0; subst hi
    funext k; dsimp [phiD, pairVec]
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, hm0⟩ := Fin.ext hk0; subst hk; simp
    · by_cases hk1 : k.val = 1
      · have hk : k = ⟨1, hm1⟩ := Fin.ext hk1; subst hk; simp
      · have hne0 : k ≠ ⟨0, hm0⟩ := fun he => hk0 (congrArg Fin.val he)
        have hne1 : k ≠ ⟨1, hm1⟩ := fun he => hk1 (congrArg Fin.val he)
        simp only [hk0, hk1, hne0, hne1, ↓reduceIte, Pi.single_eq_of_ne hne0]
        split_ifs with h
        · have hne2 : (⟨k.val + 1, h⟩ : Fin m) ≠ ⟨0, hm0⟩ := by
            intro he; have := congrArg Fin.val he; dsimp at this; omega
          simp [hne2]
        · simp
  · by_cases h1 : i.val = 1
    · have hi : i = ⟨1, hm1⟩ := Fin.ext h1; subst hi
      funext k; dsimp [phiD, pairVec]
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, hm0⟩ := Fin.ext hk0; subst hk; simp
      · by_cases hk1 : k.val = 1
        · have hk : k = ⟨1, hm1⟩ := Fin.ext hk1; subst hk; simp
        · have hne0 : k ≠ ⟨0, hm0⟩ := fun he => hk0 (congrArg Fin.val he)
          have hne1 : k ≠ ⟨1, hm1⟩ := fun he => hk1 (congrArg Fin.val he)
          simp only [hk0, hk1, hne0, hne1, ↓reduceIte, Pi.single_eq_of_ne hne1]
          split_ifs with h
          · have hne2 : (⟨k.val + 1, h⟩ : Fin m) ≠ ⟨1, hm1⟩ := by
              intro he; have := congrArg Fin.val he; dsimp at this; omega
            simp [Pi.single_eq_of_ne hne2]
          · simp
    · simp only [h0, h1, ↓reduceIte]
      funext k; dsimp [phiD, pairVec]
      have hne0 : i ≠ ⟨0, hm0⟩ := fun he => h0 (congrArg Fin.val he)
      have hne1 : i ≠ ⟨1, hm1⟩ := fun he => h1 (congrArg Fin.val he)
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, hm0⟩ := Fin.ext hk0; subst hk
        have hka : (⟨0, hm0⟩ : Fin m) ≠ ⟨i.val - 1, by omega⟩ := by
          intro he; have := congrArg Fin.val he; dsimp at this; omega
        simp [hka, hne0.symm, Pi.single_eq_of_ne hne1.symm]
      · by_cases hk1 : k.val = 1
        · have hk : k = ⟨1, hm1⟩ := Fin.ext hk1; subst hk
          simp only [↓reduceIte, Pi.single_eq_of_ne hne0.symm, Pi.single_eq_of_ne hne1.symm,
            hne1.symm, add_zero, zero_sub]
          by_cases hi2 : i.val = 2
          · have heq : (⟨1, hm1⟩ : Fin m) = ⟨i.val - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hi_eq : (⟨2, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            simp [heq, hi_eq]
          · have hne2 : (⟨1, hm1⟩ : Fin m) ≠ ⟨i.val - 1, by omega⟩ := by
              intro he; have := congrArg Fin.val he; dsimp at this; omega
            have hi_ne : (⟨2, by omega⟩ : Fin m) ≠ i := by
              intro he; have := congrArg Fin.val he; dsimp at this; omega
            simp [hne2, Pi.single_eq_of_ne hi_ne]
        · simp only [hk0, hk1, ↓reduceIte]
          by_cases hka : k = ⟨i.val - 1, by omega⟩
          · subst k
            have hlt : i.val - 1 + 1 < m := by omega
            have hne_i : (⟨i.val - 1, by omega⟩ : Fin m) ≠ i := by
              intro he; have := congrArg Fin.val he; dsimp at this; omega
            have heq_i : (⟨i.val - 1 + 1, hlt⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            simp [hlt, Pi.single_eq_of_ne hne_i, heq_i]
          · by_cases hki : k = i
            · subst k
              simp only [hka, ↓reduceIte, Pi.single_eq_same]
              split_ifs with h
              · have hne_p : (⟨i.val + 1, h⟩ : Fin m) ≠ i := by
                  intro he; have := congrArg Fin.val he; dsimp at this; omega
                simp [Pi.single_eq_of_ne hne_p]
              · simp
            · simp only [hka, hki, ↓reduceIte, Pi.single_eq_of_ne hki]
              split_ifs with h
              · have hne_p : (⟨k.val + 1, h⟩ : Fin m) ≠ i := by
                  intro he; apply hka; apply Fin.ext
                  have := congrArg Fin.val he; dsimp at this ⊢; omega
                simp [Pi.single_eq_of_ne hne_p]
              · simp

private lemma simpleRefl_cartanD_apply (m : ℕ) (hm : 4 ≤ m) (i : Fin m) (v : Fin m → ℤ) :
    simpleRefl (cartanD m) i v =
      if i.val = 0 then Function.update v i (-v i + v ⟨2, by omega⟩)
      else if i.val = 1 then Function.update v i (-v i + v ⟨2, by omega⟩)
      else if i.val = 2 then
        Function.update v i (-v i + v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨3, by omega⟩)
      else
        Function.update v i
          (-v i + v ⟨i.val - 1, by omega⟩ +
            if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else 0) := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have hm2 : 2 < m := by omega
  have hm3 : 3 < m := by omega
  have hsum_adj : ∀ (p : Fin m → ℤ),
      (∀ j, cartanD m i j * v j = p j) →
      simpleRefl (cartanD m) i v = Function.update v i (v i - ∑ j, p j) := by
    intro p hp; simp only [simpleRefl]; simp_rw [hp]
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, hm0⟩ := Fin.ext h0; subst hi
    simp only [↓reduceIte]
    rw [hsum_adj (fun j =>
      (if j = ⟨0, hm0⟩ then 2 * v ⟨0, hm0⟩ else 0) +
      (if j = ⟨2, hm2⟩ then -v ⟨2, hm2⟩ else 0))]
    · rw [Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1; ring
    · intro j; dsimp [cartanD, simplyLacedMatrix]
      by_cases hj0 : j = ⟨0, hm0⟩
      · subst j; simp
      · by_cases hj2 : j = ⟨2, hm2⟩
        · subst j; simp [hj0]
        · have hjv0 : j.val ≠ 0 := fun he => hj0 (Fin.ext he)
          have hjv2 : j.val ≠ 2 := fun he => hj2 (Fin.ext he)
          have hne0 : (⟨0, hm0⟩ : Fin m) ≠ j := Ne.symm hj0
          have hnadj : ¬(((0 = 0 ∧ j.val = 2) ∨ (1 ≤ 0 ∧ 0 + 1 < m ∧ j.val = 0 + 1)) ∨
              ((j.val = 0 ∧ 0 = 2) ∨ (1 ≤ j.val ∧ j.val + 1 < m ∧ 0 = j.val + 1))) := by omega
          rw [if_neg hne0, if_neg hnadj]; simp [hj0, hj2]
  · by_cases h1 : i.val = 1
    · have hi : i = ⟨1, hm1⟩ := Fin.ext h1; subst hi
      simp only [h0, ↓reduceIte]
      rw [hsum_adj (fun j =>
        (if j = ⟨1, hm1⟩ then 2 * v ⟨1, hm1⟩ else 0) +
        (if j = ⟨2, hm2⟩ then -v ⟨2, hm2⟩ else 0))]
      · rw [Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        congr 1; ring
      · intro j; dsimp [cartanD, simplyLacedMatrix]
        by_cases hj1 : j = ⟨1, hm1⟩
        · subst j; simp
        · by_cases hj2 : j = ⟨2, hm2⟩
          · subst j; simp [hj1, show (1 : ℕ) + 1 < m by omega]
          · have hjv1 : j.val ≠ 1 := fun he => hj1 (Fin.ext he)
            have hjv2 : j.val ≠ 2 := fun he => hj2 (Fin.ext he)
            have hne1 : (⟨1, hm1⟩ : Fin m) ≠ j := Ne.symm hj1
            have hnadj : ¬(((1 = 0 ∧ j.val = 2) ∨ (1 ≤ 1 ∧ 1 + 1 < m ∧ j.val = 1 + 1)) ∨
                ((j.val = 0 ∧ 1 = 2) ∨ (1 ≤ j.val ∧ j.val + 1 < m ∧ 1 = j.val + 1))) := by omega
            rw [if_neg hne1, if_neg hnadj]; simp [hj1, hj2]
    · by_cases h2 : i.val = 2
      · have hi : i = ⟨2, hm2⟩ := Fin.ext h2; subst hi
        simp only [h0, h1, ↓reduceIte]
        rw [hsum_adj (fun j =>
          (if j = ⟨2, hm2⟩ then 2 * v ⟨2, hm2⟩ else 0) +
          (if j = ⟨0, hm0⟩ then -v ⟨0, hm0⟩ else 0) +
          (if j = ⟨1, hm1⟩ then -v ⟨1, hm1⟩ else 0) +
          (if j = ⟨3, hm3⟩ then -v ⟨3, hm3⟩ else 0))]
        · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          congr 1; ring
        · intro j; dsimp [cartanD, simplyLacedMatrix]
          by_cases hj2 : j = ⟨2, hm2⟩
          · subst j; simp
          · by_cases hj0 : j = ⟨0, hm0⟩
            · subst j; simp [hj2]
            · by_cases hj1 : j = ⟨1, hm1⟩
              · subst j; simp [hj2, hj0, show (1 : ℕ) + 1 < m by omega]
              · by_cases hj3 : j = ⟨3, hm3⟩
                · subst j; simp [hj2, hj0, hj1, show (2 : ℕ) + 1 < m by omega]
                · have hjv0 : j.val ≠ 0 := fun he => hj0 (Fin.ext he)
                  have hjv1 : j.val ≠ 1 := fun he => hj1 (Fin.ext he)
                  have hjv2 : j.val ≠ 2 := fun he => hj2 (Fin.ext he)
                  have hjv3 : j.val ≠ 3 := fun he => hj3 (Fin.ext he)
                  have hne2 : (⟨2, hm2⟩ : Fin m) ≠ j := Ne.symm hj2
                  have hnadj : ¬(((2 = 0 ∧ j.val = 2) ∨ (1 ≤ 2 ∧ 2 + 1 < m ∧ j.val = 2 + 1)) ∨
                      ((j.val = 0 ∧ 2 = 2) ∨ (1 ≤ j.val ∧ j.val + 1 < m ∧ 2 = j.val + 1))) := by
                    omega
                  rw [if_neg hne2, if_neg hnadj]; simp [hj2, hj0, hj1, hj3]
      · simp only [h0, h1, h2, ↓reduceIte]
        have hi3 : 3 ≤ i.val := by omega
        let ip : Fin m := ⟨i.val - 1, by omega⟩
        rw [hsum_adj (fun j =>
          (if j = i then 2 * v i else 0) +
          (if j = ip then -v ip else 0) +
          (if h : i.val + 1 < m then if j = ⟨i.val + 1, h⟩ then -v ⟨i.val + 1, h⟩ else 0 else 0))]
        · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases h : i.val + 1 < m
          · simp only [h, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            congr 1; ring
          · simp only [h, ↓reduceDIte, Finset.sum_const_zero]; congr 1; ring
        · intro j; dsimp [cartanD, simplyLacedMatrix, ip]
          by_cases hji : j = i
          · subst j
            have hne_p : i ≠ ⟨i.val - 1, by omega⟩ := fun he => by
              have := congrArg Fin.val he; dsimp at this; omega
            simp only [↓reduceIte, hne_p]
            by_cases h : i.val + 1 < m
            · have hne_n : i ≠ ⟨i.val + 1, h⟩ := fun he => by
                have := congrArg Fin.val he; dsimp at this; omega
              simp only [h, ↓reduceDIte, hne_n, ↓reduceIte, add_zero]
            · simp only [h, ↓reduceDIte, add_zero]
          · have hij : i ≠ j := Ne.symm hji
            by_cases hjp : j = ⟨i.val - 1, by omega⟩
            · subst j
              have hadj : ((i.val = 0 ∧ i.val - 1 = 2) ∨
                  (1 ≤ i.val ∧ i.val + 1 < m ∧ i.val - 1 = i.val + 1)) ∨
                  ((i.val - 1 = 0 ∧ i.val = 2) ∨
                  (1 ≤ i.val - 1 ∧ i.val - 1 + 1 < m ∧ i.val = i.val - 1 + 1)) :=
                Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
              simp only [hij, hji, hadj, ↓reduceIte]
              by_cases h : i.val + 1 < m
              · have hne_n : (⟨i.val - 1, by omega⟩ : Fin m) ≠ ⟨i.val + 1, h⟩ := by
                  intro he; have := congrArg Fin.val he; dsimp at this; omega
                simp only [h, ↓reduceDIte, hne_n, ↓reduceIte]; ring
              · simp only [h, ↓reduceDIte]; ring
            · by_cases h : i.val + 1 < m
              · by_cases hjn : j = ⟨i.val + 1, h⟩
                · subst j
                  have hadj : ((i.val = 0 ∧ i.val + 1 = 2) ∨
                      (1 ≤ i.val ∧ i.val + 1 < m ∧ i.val + 1 = i.val + 1)) ∨
                      ((i.val + 1 = 0 ∧ i.val = 2) ∨
                      (1 ≤ i.val + 1 ∧ i.val + 1 + 1 < m ∧ i.val = i.val + 1 + 1)) :=
                    Or.inl (Or.inr ⟨by omega, h, rfl⟩)
                  rw [if_neg hij, if_pos hadj]
                  simp only [hji, hjp, h, ↓reduceDIte, ↓reduceIte]; ring
                · have hjvp : j.val ≠ i.val - 1 := fun he => hjp (Fin.ext he)
                  have hjvn : j.val ≠ i.val + 1 := fun he => hjn (Fin.ext he)
                  have hnadj : ¬(((i.val = 0 ∧ j.val = 2) ∨
                      (1 ≤ i.val ∧ i.val + 1 < m ∧ j.val = i.val + 1)) ∨
                      ((j.val = 0 ∧ i.val = 2) ∨
                      (1 ≤ j.val ∧ j.val + 1 < m ∧ i.val = j.val + 1))) := by omega
                  rw [if_neg hij, if_neg hnadj]
                  simp only [hji, hjp, h, ↓reduceDIte, hjn, ↓reduceIte]; ring
              · have hjvp : j.val ≠ i.val - 1 := fun he => hjp (Fin.ext he)
                have hnadj : ¬(((i.val = 0 ∧ j.val = 2) ∨
                    (1 ≤ i.val ∧ i.val + 1 < m ∧ j.val = i.val + 1)) ∨
                    ((j.val = 0 ∧ i.val = 2) ∨
                    (1 ≤ j.val ∧ j.val + 1 < m ∧ i.val = j.val + 1))) := by omega
                rw [if_neg hij, if_neg hnadj]
                simp only [hji, hjp, h, ↓reduceDIte, ↓reduceIte]; ring

private lemma phiD_simpleRefl (m : ℕ) (hm : 4 ≤ m) (i : Fin m) (v : Fin m → ℤ) :
    phiD m hm (simpleRefl (cartanD m) i v) =
      if i.val = 0 then negSwap01 (by omega) (phiD m hm v)
      else swapCoord ⟨i.val - 1, by omega⟩ (by dsimp; omega) (phiD m hm v) := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have hm2 : 2 < m := by omega
  rw [simpleRefl_cartanD_apply m hm i v]
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, hm0⟩ := Fin.ext h0; subst hi
    simp only [↓reduceIte]
    funext k; dsimp [phiD, negSwap01]
    by_cases hk0 : k.val = 0
    · simp [hk0]; ring
    · by_cases hk1 : k.val = 1
      · simp [hk1]; ring
      · have hne0 : k ≠ ⟨0, hm0⟩ := fun he => hk0 (congrArg Fin.val he)
        simp only [hk0, hk1, ↓reduceIte, Function.update_of_ne hne0]
        by_cases h : k.val + 1 < m
        · have hne1 : (⟨k.val + 1, h⟩ : Fin m) ≠ ⟨0, hm0⟩ := by
            intro he; have := congrArg Fin.val he; dsimp at this; omega
          simp only [h, ↓reduceDIte, Function.update_of_ne hne1]
        · simp only [h, ↓reduceDIte]
  · by_cases h1 : i.val = 1
    · have hi : i = ⟨1, hm1⟩ := Fin.ext h1; subst hi
      simp only [h0, ↓reduceIte]
      funext k; dsimp [phiD, swapCoord]
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, hm0⟩ := Fin.ext hk0; subst hk
        have hswap : (Equiv.swap (⟨0, hm0⟩ : Fin m) ⟨1, hm1⟩) ⟨0, hm0⟩ =
            ⟨1, hm1⟩ := Equiv.swap_apply_left _ _
        simp [hswap]; ring
      · by_cases hk1 : k.val = 1
        · have hk : k = ⟨1, hm1⟩ := Fin.ext hk1; subst hk
          have hswap : (Equiv.swap (⟨0, hm0⟩ : Fin m) ⟨1, hm1⟩) ⟨1, hm1⟩ =
              ⟨0, hm0⟩ := Equiv.swap_apply_right _ _
          simp [hswap]; ring
        · have hne0 : k ≠ ⟨0, hm0⟩ := fun he => hk0 (congrArg Fin.val he)
          have hne1 : k ≠ ⟨1, hm1⟩ := fun he => hk1 (congrArg Fin.val he)
          simp only [hk0, hk1, ↓reduceIte, Function.update_of_ne hne1,
            Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          by_cases h : k.val + 1 < m
          · have hne2 : (⟨k.val + 1, h⟩ : Fin m) ≠ ⟨1, hm1⟩ := by
              intro he; have := congrArg Fin.val he; dsimp at this; omega
            simp only [h, ↓reduceDIte, Function.update_of_ne hne2]
          · simp only [h, ↓reduceDIte]
    · by_cases h2 : i.val = 2
      · have hi : i = ⟨2, hm2⟩ := Fin.ext h2; subst hi
        simp only [h0, h1, ↓reduceIte]
        funext k; dsimp [phiD, swapCoord]
        by_cases hk0 : k.val = 0
        · have hk : k = ⟨0, hm0⟩ := Fin.ext hk0; subst hk
          have hne1 : (⟨0, hm0⟩ : Fin m) ≠ ⟨1, hm1⟩ := by
            intro he; have := congrArg Fin.val he; dsimp at this; omega
          have hne2 : (⟨0, hm0⟩ : Fin m) ≠ ⟨2, hm2⟩ := by
            intro he; have := congrArg Fin.val he; dsimp at this; omega
          simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · by_cases hk1 : k.val = 1
          · have hk : k = ⟨1, hm1⟩ := Fin.ext hk1; subst hk
            have hswap : (Equiv.swap (⟨1, hm1⟩ : Fin m) ⟨2, hm2⟩) ⟨1, hm1⟩ =
                ⟨2, hm2⟩ := Equiv.swap_apply_left _ _
            simp [hswap, show (2 : ℕ) + 1 < m by omega]; ring
          · by_cases hk2 : k.val = 2
            · have hk : k = ⟨2, hm2⟩ := Fin.ext hk2; subst hk
              have hswap : (Equiv.swap (⟨1, hm1⟩ : Fin m) ⟨2, hm2⟩) ⟨2, hm2⟩ =
                  ⟨1, hm1⟩ := Equiv.swap_apply_right _ _
              simp [hswap, show (2 : ℕ) + 1 < m by omega]; ring
            · have hne1 : k ≠ ⟨1, hm1⟩ := fun he => hk1 (congrArg Fin.val he)
              have hne2 : k ≠ ⟨2, hm2⟩ := fun he => hk2 (congrArg Fin.val he)
              simp only [hk0, hk1, ↓reduceIte, Function.update_of_ne hne2,
                Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              by_cases h : k.val + 1 < m
              · have hne3 : (⟨k.val + 1, h⟩ : Fin m) ≠ ⟨2, hm2⟩ := by
                  intro he; have := congrArg Fin.val he; dsimp at this; omega
                simp only [h, ↓reduceDIte, Function.update_of_ne hne3]
              · simp only [h, ↓reduceDIte]
      · simp only [h0, h1, h2, ↓reduceIte]
        have hi3 : 3 ≤ i.val := by omega
        funext k; dsimp [phiD, swapCoord]
        have hswap_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        simp only [hswap_eq]
        by_cases hkp : k = ⟨i.val - 1, by omega⟩
        · subst k
          have hk0 : i.val - 1 ≠ 0 := by omega
          have hk1 : i.val - 1 ≠ 1 := by omega
          have hne_i : (⟨i.val - 1, by omega⟩ : Fin m) ≠ i := by
            intro he; have := congrArg Fin.val he; dsimp at this; omega
          have hlt : i.val - 1 + 1 < m := by omega
          have heq_i : (⟨i.val - 1 + 1, hlt⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          simp only [hk0, hk1, ↓reduceIte, Function.update_of_ne hne_i, hlt, ↓reduceDIte, heq_i,
            Function.update_self, Equiv.swap_apply_left, h0, h1]
          split_ifs <;> ring
        · by_cases hki : k = i
          · subst k
            have hk0 : i.val - 1 ≠ 0 := by omega
            have hk1 : i.val - 1 ≠ 1 := by omega
            have hlt : i.val - 1 + 1 < m := by omega
            have heq_i : (⟨i.val - 1 + 1, hlt⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            simp only [h0, h1, ↓reduceIte, Function.update_self, Equiv.swap_apply_right,
              hk0, hk1, hlt, ↓reduceDIte, heq_i]
            split_ifs with h
            · have hne_n : (⟨i.val + 1, h⟩ : Fin m) ≠ i := by
                intro he; have := congrArg Fin.val he; dsimp at this; omega
              simp [Function.update_of_ne hne_n]; ring
            · ring
          · simp only [Equiv.swap_apply_of_ne_of_ne hkp hki, Function.update_of_ne hki]
            by_cases hk0 : k.val = 0
            · have h0i : (⟨0, by omega⟩ : Fin m) ≠ i := fun he => h0 (congrArg Fin.val he).symm
              have h1i : (⟨1, by omega⟩ : Fin m) ≠ i := fun he => h1 (congrArg Fin.val he).symm
              simp [hk0, Function.update_of_ne h0i, Function.update_of_ne h1i]
            · by_cases hk1 : k.val = 1
              · have h0i : (⟨0, hm0⟩ : Fin m) ≠ i := fun he => h0 (congrArg Fin.val he).symm
                have h1i : (⟨1, hm1⟩ : Fin m) ≠ i := fun he => h1 (congrArg Fin.val he).symm
                have h2i : (⟨2, hm2⟩ : Fin m) ≠ i := fun he => h2 (congrArg Fin.val he).symm
                simp [hk1, Function.update_of_ne h0i, Function.update_of_ne h1i,
                  Function.update_of_ne h2i]
              · simp only [hk0, hk1, ↓reduceIte]
                by_cases h : k.val + 1 < m
                · have hne_n : (⟨k.val + 1, h⟩ : Fin m) ≠ i := by
                    intro he; apply hkp; apply Fin.ext
                    have := congrArg Fin.val he; dsimp at this ⊢; omega
                  simp only [h, ↓reduceDIte, Function.update_of_ne hne_n]
                · simp only [h, ↓reduceDIte]

private lemma matPosRoots_cartanD_ge4 {m : ℕ} (hm : 4 ≤ m) :
    (matPosRoots (cartanD m)).Finite ∧ (matPosRoots (cartanD m)).ncard = m * (m - 1) := by
  let signs : Finset ℤ := {-1, 1}
  let ltPairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1.val < p.2.val)
  let R : Finset (Fin m → ℤ) :=
    ((signs ×ˢ signs) ×ˢ ltPairs).image (fun p => pairVec p.1.1 p.1.2 p.2.1 p.2.2)
  let S : Finset (Fin m → ℤ) :=
    (signs ×ˢ ltPairs).image (fun p => pairVec p.1 1 p.2.1 p.2.2)
  have hswap_R : ∀ (j : Fin m) (hj : j.val + 1 < m) (s₁ s₂ : ℤ) (a b : Fin m), a ≠ b →
      swapCoord j hj (pairVec s₁ s₂ a b) =
        pairVec s₁ s₂ (Equiv.swap j ⟨j.val + 1, hj⟩ a) (Equiv.swap j ⟨j.val + 1, hj⟩ b) := by
    intro j hj s₁ s₂ a b hab
    funext k
    dsimp [swapCoord, pairVec]
    have h1 : (Equiv.swap j ⟨j.val + 1, hj⟩ k = a) ↔ (k = Equiv.swap j ⟨j.val + 1, hj⟩ a) := by
      rw [Equiv.swap_apply_eq_iff]
    have h2 : (Equiv.swap j ⟨j.val + 1, hj⟩ k = b) ↔ (k = Equiv.swap j ⟨j.val + 1, hj⟩ b) := by
      rw [Equiv.swap_apply_eq_iff]
    simp only [h1, h2]
  have hpair_symm : ∀ (s₁ s₂ : ℤ) (a b : Fin m), a ≠ b →
      pairVec s₁ s₂ a b = pairVec s₂ s₁ b a := by
    intro s₁ s₂ a b hab; funext k; dsimp [pairVec]
    by_cases hka : k = a
    · subst k; simp [hab]
    · by_cases hkb : k = b
      · subst k; simp [hka]
      · simp [hka, hkb]
  have hreach_swap : ∀ (j : Fin m) (hj : j.val + 1 < m) (w : Fin m → ℤ),
      (∃ v, phiD m hm v = w ∧ IsMatRoot (cartanD m) v) →
      ∃ v, phiD m hm v = swapCoord j hj w ∧ IsMatRoot (cartanD m) v := by
    intro j hj w ⟨v, hv, hr⟩
    let i : Fin m := ⟨j.val + 1, hj⟩
    refine ⟨simpleRefl (cartanD m) i v, ?_, IsMatRoot.refl i hr⟩
    rw [phiD_simpleRefl m hm i v]
    have hi0 : i.val ≠ 0 := by dsimp [i]; omega
    simp only [hi0, ↓reduceIte, hv]
    have heq : (⟨i.val - 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp [i])
    have heq2 : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = ⟨j.val + 1, hj⟩ :=
      Fin.ext (by dsimp [i])
    funext k; simp [swapCoord, heq, heq2]
  have hreach_pair : ∀ (s : ℤ), s ∈ signs → ∀ (a b : Fin m), a.val < b.val →
      ∃ v, phiD m hm v = pairVec s 1 a b ∧ IsMatRoot (cartanD m) v := by
    intro s hs
    have hbase : ∃ v, phiD m hm v = pairVec s 1 ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        IsMatRoot (cartanD m) v := by
      simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · refine ⟨Pi.single ⟨1, by omega⟩ 1, ?_, IsMatRoot.simple _⟩
        rw [phiD_single]; simp
      · refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_, IsMatRoot.simple _⟩
        rw [phiD_single]; simp
    have hmove_b : ∀ (b : Fin m), 1 ≤ b.val →
        ∃ v, phiD m hm v = pairVec s 1 ⟨0, by omega⟩ b ∧ IsMatRoot (cartanD m) v := by
      intro b hb
      have haux : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkm : k < m) →
          ∃ v, phiD m hm v = pairVec s 1 ⟨0, by omega⟩ ⟨k, hkm⟩ ∧ IsMatRoot (cartanD m) v := by
        intro k
        induction k with
        | zero => intro h1; omega
        | succ k ih =>
            intro hk1 hkm
            by_cases hk0 : k = 0
            · subst k; exact hbase
            · obtain ⟨v, hv, hr⟩ := ih (by omega) (by omega)
              obtain ⟨v', hv', hr'⟩ := hreach_swap ⟨k, by omega⟩ hkm _ ⟨v, hv, hr⟩
              refine ⟨v', ?_, hr'⟩
              rw [hv', hswap_R _ _ _ _ _ _ (by
                intro he; have := congrArg Fin.val he; dsimp at this; omega)]
              have h0ne1 : (⟨0, by omega⟩ : Fin m) ≠ ⟨k, by omega⟩ := by
                intro he; have := congrArg Fin.val he; dsimp at this; omega
              have h0ne2 : (⟨0, by omega⟩ : Fin m) ≠ ⟨k + 1, hkm⟩ := by
                intro he; have := congrArg Fin.val he; dsimp at this; omega
              rw [Equiv.swap_apply_of_ne_of_ne h0ne1 h0ne2, Equiv.swap_apply_left]
      exact haux b.val hb b.isLt
    intro a b hab
    have haux : ∀ k : ℕ, (hkb : k < b.val) →
        ∃ v, phiD m hm v = pairVec s 1 ⟨k, by omega⟩ b ∧ IsMatRoot (cartanD m) v := by
      intro k
      induction k with
      | zero => intro h0b; exact hmove_b b (by omega)
      | succ k ih =>
          intro hkb
          obtain ⟨v, hv, hr⟩ := ih (by omega)
          have hkm : k + 1 < m := by omega
          obtain ⟨v', hv', hr'⟩ := hreach_swap ⟨k, by omega⟩ hkm _ ⟨v, hv, hr⟩
          refine ⟨v', ?_, hr'⟩
          rw [hv', hswap_R _ _ _ _ _ _ (by
            intro he; have := congrArg Fin.val he; dsimp at this; omega)]
          have hbne1 : b ≠ ⟨k, by omega⟩ := by
            intro he; have := congrArg Fin.val he; dsimp at this; omega
          have hbne2 : b ≠ ⟨k + 1, hkm⟩ := by
            intro he; have := congrArg Fin.val he; dsimp at this; omega
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbne1 hbne2]
    exact haux a.val hab
  have hpos_pair : ∀ (v : Fin m → ℤ) (s₁ s₂ : ℤ) (a b : Fin m), a.val < b.val →
      phiD m hm v = pairVec s₁ s₂ a b → s₁ ∈ signs → s₂ ∈ signs →
      ((∀ k, 0 ≤ v k) ↔ s₂ = 1) := by
    intro v s₁ s₂ a b hab hv hs₁ hs₂
    have hne : a ≠ b := fun he => by have := congrArg Fin.val he; omega
    have htail : ∀ k : Fin m, 2 ≤ k.val →
        v k = (if k.val ≤ a.val then s₁ else 0) + (if k.val ≤ b.val then s₂ else 0) := by
      intro k hk
      rw [← sum_tail_phiD m hm v k hk, hv]
      dsimp [pairVec]
      have hpt : ∀ x : Fin m, (if x = a then s₁ else if x = b then s₂ else 0) =
          (if x = a then s₁ else 0) + (if x = b then s₂ else 0) := by
        intro x; by_cases hxa : x = a
        · subst x; simp [hne]
        · by_cases hxb : x = b
          · subst x; simp [hxa]
          · simp [hxa, hxb]
      simp_rw [hpt, Finset.sum_add_distrib]
      congr 1
      · by_cases hka : k.val ≤ a.val
        · simp only [hka, ↓reduceIte]; rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hxa; simp [hxa]
          · intro ha; exact (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hka⟩)).elim
        · simp only [hka, ↓reduceIte]; refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : x ≠ a := fun h => hka (h ▸ hx); simp [this]
      · by_cases hkb : k.val ≤ b.val
        · simp only [hkb, ↓reduceIte]; rw [Finset.sum_eq_single b]
          · simp
          · intro x _ hxb; simp [hxb]
          · intro hb; exact (hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hkb⟩)).elim
        · simp only [hkb, ↓reduceIte]; refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : x ≠ b := fun h => hkb (h ▸ hx); simp [this]
    have hall := sum_all_phiD m hm v
    have h2v0 : 2 * v ⟨0, by omega⟩ = s₁ + s₂ := by
      rw [← hall.1, hv]
      have hpt : ∀ x : Fin m, pairVec s₁ s₂ a b x =
          (if x = a then s₁ else 0) + (if x = b then s₂ else 0) := by
        intro x; dsimp [pairVec]; by_cases hxa : x = a
        · subst x; simp [hne]
        · by_cases hxb : x = b
          · subst x; simp [hxa]
          · simp [hxa, hxb]
      simp_rw [hpt, Finset.sum_add_distrib]; simp
    have h2v1 : 2 * v ⟨1, by omega⟩ = (if a.val = 0 then -s₁ else s₁) + s₂ := by
      rw [← hall.2, hv]
      have hb0 : b ≠ ⟨0, by omega⟩ := fun he => by have := congrArg Fin.val he; dsimp at this; omega
      have hb1 : 1 ≤ b.val := by omega
      have hpt : ∀ x : Fin m, pairVec s₁ s₂ a b x =
          (if x = a then s₁ else 0) + (if x = b then s₂ else 0) := by
        intro x; dsimp [pairVec]; by_cases hxa : x = a
        · subst x; simp [hne]
        · by_cases hxb : x = b
          · subst x; simp [hxa]
          · simp [hxa, hxb]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hsb : ∑ x ∈ Finset.univ.filter (fun j : Fin m => 1 ≤ j.val),
          (if x = b then s₂ else 0) = s₂ := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hxb; simp [hxb]
        · intro hb; exact (hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb1⟩)).elim
      rw [hsb]
      by_cases ha0 : a.val = 0
      · have ha : a = ⟨0, by omega⟩ := Fin.ext ha0
        have hsa : ∑ x ∈ Finset.univ.filter (fun j : Fin m => 1 ≤ j.val),
            (if x = a then s₁ else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : x ≠ a := fun h => by subst x; omega
          simp [this]
        rw [hsa]; simp [ha, hb0.symm]
      · have ha1 : 1 ≤ a.val := by omega
        have hane0 : (⟨0, by omega⟩ : Fin m) ≠ a := fun he => ha0 (congrArg Fin.val he).symm
        have hsa : ∑ x ∈ Finset.univ.filter (fun j : Fin m => 1 ≤ j.val),
            (if x = a then s₁ else 0) = s₁ := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hxa; simp [hxa]
          · intro ha; exact (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha1⟩)).elim
        rw [hsa]; simp [ha0, hane0, hb0.symm]
    simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    constructor
    · intro h
      by_cases hb2 : 2 ≤ b.val
      · have hvb := htail b hb2
        have hnb : ¬(b.val ≤ a.val) := by omega
        simp only [hnb, le_refl, ↓reduceIte, zero_add] at hvb
        have := h b; rcases hs₂ with rfl | rfl <;> omega
      · have ha0 : a.val = 0 := by omega
        have h0 := h ⟨0, by omega⟩; have h1 := h ⟨1, by omega⟩
        simp only [ha0, ↓reduceIte] at h2v1
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega
    · rintro rfl k
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [hk]
        rcases hs₁ with rfl | rfl <;> omega
      · by_cases hk1 : k.val = 1
        · have hk : k = ⟨1, by omega⟩ := Fin.ext hk1; rw [hk]
          rcases hs₁ with rfl | rfl <;> split_ifs at h2v1 <;> omega
        · have hvk := htail k (by omega)
          rcases hs₁ with rfl | rfl <;> split_ifs at hvk <;> omega
  have hS_card : S.card = m * (m - 1) := by
    have hinj : Set.InjOn (fun p : ℤ × (Fin m × Fin m) => pairVec p.1 1 p.2.1 p.2.2)
        (signs ×ˢ ltPairs : Finset (ℤ × (Fin m × Fin m))) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, signs, ltPairs,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp₁ hp₂
      have hne1 : p₁.2.1 ≠ p₁.2.2 := fun h => by have := congrArg Fin.val h; omega
      have hnz1 : p₁.1 ≠ 0 := by rcases hp₁.1 with h | h <;> omega
      have ha1 : p₁.2.1 = p₂.2.1 ∨ p₁.2.1 = p₂.2.2 := by
        by_contra h; push Not at h
        have := congrFun heq p₁.2.1; simp [pairVec, h.1, h.2] at this; exact hnz1 this
      have hb1 : p₁.2.2 = p₂.2.1 ∨ p₁.2.2 = p₂.2.2 := by
        by_contra h; push Not at h
        have := congrFun heq p₁.2.2; simp [pairVec, hne1.symm, h.1, h.2] at this
      have hpa : p₁.2.1 = p₂.2.1 ∧ p₁.2.2 = p₂.2.2 := by
        rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne1
        · exact ⟨h1, h2⟩
        · exfalso; have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; omega
        · exact absurd (h1.trans h2.symm) hne1
      have hs : p₁.1 = p₂.1 := by
        have h := congrFun heq p₁.2.1
        simp only [pairVec, hpa.1, ↓reduceIte] at h
        exact h
      exact Prod.ext hs (Prod.ext hpa.1 hpa.2)
    rw [Finset.card_image_of_injOn hinj, Finset.card_product,
      show signs.card = 2 by decide, card_pairs_lt m]
    have h2 : m * (m - 1) % 2 = 0 := by
      cases m with
      | zero => simp
      | succ k =>
          have : (k + 1) * k = k * (k + 1) := mul_comm _ _
          simpa [this] using Nat.even_iff.mp (Nat.even_mul_succ_self k)
    omega
  have hmain := matPosRoots_of_embed (cartanD m) (phiD m hm) (phiD_injective m hm) R S
    (by
      intro i; rw [phiD_single]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte]
        refine Finset.mem_image.mpr ⟨((1, 1), (⟨0, by omega⟩, ⟨1, by omega⟩)), ?_, rfl⟩
        exact Finset.mem_product.mpr ⟨by simp [signs],
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      · by_cases h1 : i.val = 1
        · simp only [h1, ↓reduceIte]
          refine Finset.mem_image.mpr ⟨((-1, 1), (⟨0, by omega⟩, ⟨1, by omega⟩)), ?_, rfl⟩
          exact Finset.mem_product.mpr ⟨by simp [signs],
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
        · simp only [h0, h1, ↓reduceIte]
          refine Finset.mem_image.mpr ⟨((-1, 1), (⟨i.val - 1, by omega⟩, i)), ?_, rfl⟩
          exact Finset.mem_product.mpr ⟨by simp [signs],
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩)
    (by
      have hm0 : 0 < m := by omega
      have hm1 : 1 < m := by omega
      intro i v hv
      rw [phiD_simpleRefl m hm i v]
      simp only [R, Finset.mem_image, Finset.mem_product, ltPairs, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨hs₁, hs₂⟩, hab⟩, heq⟩
      dsimp only at hs₁ hs₂ hab heq
      rw [← heq]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte]
        by_cases ha0 : a.val = 0
        · by_cases hb1 : b.val = 1
          · have ha : a = ⟨0, hm0⟩ := Fin.ext ha0
            have hb : b = ⟨1, hm1⟩ := Fin.ext hb1
            subst ha; subst hb
            refine ⟨((-s₂, -s₁), (⟨0, hm0⟩, ⟨1, hm1⟩)), ⟨⟨?_, ?_⟩, by dsimp; omega⟩, ?_⟩
            · simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs₂ ⊢
              rcases hs₂ with rfl | rfl <;> omega
            · simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs₁ ⊢
              rcases hs₁ with rfl | rfl <;> omega
            · funext k; dsimp [negSwap01, pairVec]
              by_cases hk0 : k.val = 0
              · have hk : k = ⟨0, hm0⟩ := Fin.ext hk0; subst hk; simp
              · by_cases hk1 : k.val = 1
                · have hk : k = ⟨1, hm1⟩ := Fin.ext hk1; subst hk; simp
                · have hne0 : k ≠ ⟨0, hm0⟩ := fun he => hk0 (congrArg Fin.val he)
                  have hne1 : k ≠ ⟨1, hm1⟩ := fun he => hk1 (congrArg Fin.val he)
                  simp [hk0, hk1, hne0, hne1]
          · have ha : a = ⟨0, hm0⟩ := Fin.ext ha0; subst ha
            have hb2 : 2 ≤ b.val := by omega
            refine ⟨((-s₁, s₂), (⟨1, hm1⟩, b)), ⟨⟨?_, hs₂⟩, by dsimp; omega⟩, ?_⟩
            · simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs₁ ⊢
              rcases hs₁ with rfl | rfl <;> omega
            · funext k; dsimp [negSwap01, pairVec]
              have h0b : (⟨0, hm0⟩ : Fin m) ≠ b := by
                intro he; have := congrArg Fin.val he; dsimp at this; omega
              have h1b : (⟨1, hm1⟩ : Fin m) ≠ b := by
                intro he; have := congrArg Fin.val he; dsimp at this; omega
              by_cases hk0 : k.val = 0
              · have hk : k = ⟨0, hm0⟩ := Fin.ext hk0; subst hk; simp [h0b, h1b]
              · by_cases hk1 : k.val = 1
                · have hk : k = ⟨1, hm1⟩ := Fin.ext hk1; subst hk; simp
                · have hne0 : k ≠ ⟨0, hm0⟩ := fun he => hk0 (congrArg Fin.val he)
                  have hne1 : k ≠ ⟨1, hm1⟩ := fun he => hk1 (congrArg Fin.val he)
                  simp [hk0, hk1, hne0, hne1]
        · by_cases ha1 : a.val = 1
          · have ha : a = ⟨1, hm1⟩ := Fin.ext ha1; subst ha
            have hb2 : 2 ≤ b.val := by omega
            refine ⟨((-s₁, s₂), (⟨0, hm0⟩, b)), ⟨⟨?_, hs₂⟩, by dsimp; omega⟩, ?_⟩
            · simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs₁ ⊢
              rcases hs₁ with rfl | rfl <;> omega
            · funext k; dsimp [negSwap01, pairVec]
              have h0b : (⟨0, hm0⟩ : Fin m) ≠ b := by
                intro he; have := congrArg Fin.val he; dsimp at this; omega
              have h1b : (⟨1, hm1⟩ : Fin m) ≠ b := by
                intro he; have := congrArg Fin.val he; dsimp at this; omega
              by_cases hk0 : k.val = 0
              · have hk : k = ⟨0, hm0⟩ := Fin.ext hk0; subst hk; simp
              · by_cases hk1 : k.val = 1
                · have hk : k = ⟨1, hm1⟩ := Fin.ext hk1; subst hk; simp [h0b, h1b]
                · have hne0 : k ≠ ⟨0, hm0⟩ := fun he => hk0 (congrArg Fin.val he)
                  have hne1 : k ≠ ⟨1, hm1⟩ := fun he => hk1 (congrArg Fin.val he)
                  simp [hk0, hk1, hne0, hne1]
          · refine ⟨((s₁, s₂), (a, b)), ⟨⟨hs₁, hs₂⟩, hab⟩, ?_⟩
            funext k; dsimp [negSwap01, pairVec]
            have h0a : (⟨0, hm0⟩ : Fin m) ≠ a := fun he => ha0 (congrArg Fin.val he).symm
            have h1a : (⟨1, hm1⟩ : Fin m) ≠ a := fun he => ha1 (congrArg Fin.val he).symm
            have h0b : (⟨0, hm0⟩ : Fin m) ≠ b := by
              intro he; have := congrArg Fin.val he; dsimp at this; omega
            have h1b : (⟨1, hm1⟩ : Fin m) ≠ b := by
              intro he; have := congrArg Fin.val he; dsimp at this; omega
            by_cases hk0 : k.val = 0
            · have hk : k = ⟨0, hm0⟩ := Fin.ext hk0; subst hk; simp [h0a, h1a, h0b, h1b]
            · by_cases hk1 : k.val = 1
              · have hk : k = ⟨1, hm1⟩ := Fin.ext hk1; subst hk; simp [h0a, h1a, h0b, h1b]
              · simp [hk0, hk1]
      · simp only [h0, ↓reduceIte]
        have hab_ne : a ≠ b := fun he => by have := congrArg Fin.val he; omega
        let j : Fin m := ⟨i.val - 1, by omega⟩
        have hj : j.val + 1 < m := by dsimp [j]; omega
        rw [hswap_R j hj s₁ s₂ a b hab_ne]
        let a' := Equiv.swap j ⟨j.val + 1, hj⟩ a
        let b' := Equiv.swap j ⟨j.val + 1, hj⟩ b
        have hne' : a' ≠ b' := (Equiv.swap j ⟨j.val + 1, hj⟩).injective.ne hab_ne
        by_cases hlt' : a'.val < b'.val
        · exact ⟨((s₁, s₂), (a', b')), ⟨⟨hs₁, hs₂⟩, hlt'⟩, rfl⟩
        · have hlt'' : b'.val < a'.val := by
            have : a'.val ≠ b'.val := fun he => hne' (Fin.ext he)
            omega
          refine ⟨((s₂, s₁), (b', a')), ⟨⟨hs₂, hs₁⟩, hlt''⟩, ?_⟩
          exact (hpair_symm s₁ s₂ a' b' hne').symm)
    (by
      intro v hv hpos _
      simp only [R, Finset.mem_image, Finset.mem_product, ltPairs, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv
      rcases hv with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨hs₁, hs₂⟩, hab⟩, heq⟩
      dsimp only at hs₁ hs₂ hab heq
      have hs2 : s₂ = 1 := (hpos_pair v s₁ s₂ a b hab heq.symm hs₁ hs₂).mp hpos
      subst s₂
      refine Finset.mem_image.mpr ⟨(s₁, (a, b)), ?_, heq⟩
      exact Finset.mem_product.mpr ⟨hs₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩)
    (by
      intro w hw
      simp only [S, Finset.mem_image, Finset.mem_product, ltPairs, Finset.mem_filter,
        Finset.mem_univ, true_and] at hw
      rcases hw with ⟨⟨s, a, b⟩, ⟨hs, hab⟩, rfl⟩
      dsimp only at hs hab
      obtain ⟨v, hvw, hvr⟩ := hreach_pair s hs a b hab
      refine ⟨v, hvw, hvr,
        (hpos_pair v s 1 a b hab hvw hs (by simp [signs])).mpr rfl, ?_⟩
      intro h0; subst v
      have hphi0 : phiD m hm 0 = 0 := by funext k; dsimp [phiD]; split_ifs <;> simp
      rw [hphi0] at hvw
      have := congrFun hvw b
      have hne : a ≠ b := fun he => by have := congrArg Fin.val he; omega
      simp [pairVec, hne.symm] at this)
  rw [hS_card] at hmain
  exact hmain

lemma matPosRoots_cartanD {m : ℕ} (hm : 2 ≤ m) :
    (matPosRoots (cartanD m)).Finite ∧ (matPosRoots (cartanD m)).ncard = m * (m - 1) := by
  by_cases h2 : m = 2
  · subst m; simpa using matPosRoots_cartanD_two
  · by_cases h3 : m = 3
    · subst m
      obtain ⟨hf, hc⟩ := cartanIso_matPosRoots cartanIso_cartanD3_cartanA3
      obtain ⟨hfA, hcA⟩ := matPosRoots_cartanA 3
      exact ⟨hf.mpr hfA, by rw [hc, hcA]⟩
    · exact matPosRoots_cartanD_ge4 (by omega)

/-! ### Part 3: Exceptional Root Counts (`G2`, `F4`, `E6`, `E7`, `E8`) -/

def cartanG2 : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j =>
    if i = j then 2
    else if i = 0 ∧ j = 1 then -3
    else if i = 1 ∧ j = 0 then -1
    else 0

lemma matPosRoots_cartanG2 :
    (matPosRoots cartanG2).Finite ∧ (matPosRoots cartanG2).ncard = 6 := by
  let φ : (Fin 2 → ℤ) → ℤ × ℤ := fun v => (v 0, v 1)
  have hφ : Function.Injective φ := by
    intro v₁ v₂ h; funext k; fin_cases k <;> simp [φ, Prod.mk.injEq] at h <;> tauto
  let reflG2 : Fin 2 → ℤ × ℤ → ℤ × ℤ := fun i w =>
    if i = 0 then (3 * w.2 - w.1, w.2) else (w.1, w.1 - w.2)
  have hrefl : ∀ (i : Fin 2) (v : Fin 2 → ℤ),
      φ (simpleRefl cartanG2 i v) = reflG2 i (φ v) := by
    intro i v
    fin_cases i <;> simp [φ, reflG2, simpleRefl, cartanG2, Fin.sum_univ_two] <;> ring
  let S : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)}
  let R : Finset (ℤ × ℤ) := S ∪ S.image (fun w => (-w.1, -w.2))
  have hR_closed : ∀ i : Fin 2, ∀ w ∈ R, reflG2 i w ∈ R := by decide
  have hS_card : S.card = 6 := by decide
  have hmain := matPosRoots_of_embed_type cartanG2 φ hφ R S
    (by intro i; fin_cases i <;> decide)
    (by intro i v hv; rw [hrefl]; exact hR_closed i (φ v) hv)
    (by
      intro v hv hpos hne
      have h0 : 0 ≤ (φ v).1 := hpos 0
      have h1 : 0 ≤ (φ v).2 := hpos 1
      have hnz : φ v ≠ (0, 0) := by
        intro h; apply hne; apply hφ; exact h
      have hcheck : ∀ w ∈ R, 0 ≤ w.1 → 0 ≤ w.2 → w ≠ (0, 0) → w ∈ S := by decide
      exact hcheck (φ v) hv h0 h1 hnz)
    (by
      have hfold : ∀ (i : Fin 2) (l : List (Fin 2)),
          φ (l.foldr (simpleRefl cartanG2) (Pi.single i 1)) =
            l.foldr reflG2 (φ (Pi.single i 1)) := by
        intro i l
        induction l with
        | nil => rfl
        | cons j l ih => simp [List.foldr, hrefl, ih]
      let wit : List (Fin 2 × List (Fin 2)) :=
        [(0, []), (1, []), (0, [1]), (0, [0, 1]), (1, [0]), (1, [1, 0])]
      have hcov : ∀ w ∈ S, ∃ p ∈ wit,
          p.2.foldr reflG2 (φ (Pi.single p.1 1)) = w ∧ 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) := by
        decide
      intro w hw
      obtain ⟨⟨i, l⟩, _, hfw, hw0, hw1, hwnz⟩ := hcov w hw
      let v := l.foldr (simpleRefl cartanG2) (Pi.single i 1)
      have hvw : φ v = w := (hfold i l).trans hfw
      refine ⟨v, hvw, isMatRoot_foldr cartanG2 i l, ?_, ?_⟩
      · intro k
        have h0' : 0 ≤ v 0 := by
          have := congrArg Prod.fst hvw; dsimp [φ] at this; omega
        have h1' : 0 ≤ v 1 := by
          have := congrArg Prod.snd hvw; dsimp [φ] at this; omega
        fin_cases k <;> dsimp <;> omega
      · intro h0; apply hwnz; rw [← hvw, h0]; rfl)
  rw [hS_card] at hmain
  exact hmain

def cartanF4 : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j =>
    if i = j then 2
    else if i.val = 1 ∧ j.val = 2 then -1
    else if i.val = 2 ∧ j.val = 1 then -2
    else if (i.val = 0 ∧ j.val = 1) ∨ (j.val = 0 ∧ i.val = 1) ∨
        (i.val = 2 ∧ j.val = 3) ∨ (j.val = 2 ∧ i.val = 3) then -1
    else 0

private lemma matPosRoots_of_embed_set {α γ : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℤ) (φ : (α → ℤ) → γ) (hφ : Function.Injective φ)
    (R : Set γ) (S : Finset γ)
    (hsimple : ∀ i, φ (Pi.single i 1) ∈ R)
    (hrefl : ∀ i v, φ v ∈ R → φ (simpleRefl A i v) ∈ R)
    (hpos_sub : ∀ v, φ v ∈ R → (∀ k, 0 ≤ v k) → v ≠ 0 → φ v ∈ S)
    (hS_reach : ∀ w ∈ S, ∃ v, φ v = w ∧ IsMatRoot A v ∧ (∀ k, 0 ≤ v k) ∧ v ≠ 0) :
    (matPosRoots A).Finite ∧ (matPosRoots A).ncard = S.card := by
  have hR : ∀ v, IsMatRoot A v → φ v ∈ R := by
    intro v hv
    induction hv with
    | simple i => exact hsimple i
    | refl i _ ih => exact hrefl i _ ih
  have himg : φ '' matPosRoots A = (S : Set γ) := by
    ext w
    constructor
    · rintro ⟨v, ⟨hv, hpos, hne⟩, rfl⟩
      exact Finset.mem_coe.mpr (hpos_sub v (hR v hv) hpos hne)
    · intro hw
      obtain ⟨v, hvw, hvr, hvpos, hvne⟩ := hS_reach w (Finset.mem_coe.mp hw)
      exact ⟨v, ⟨hvr, hvpos, hvne⟩, hvw⟩
  have hfin : (matPosRoots A).Finite := by
    refine Set.Finite.of_finite_image ?_ hφ.injOn
    rw [himg]
    exact S.finite_toSet
  refine ⟨hfin, ?_⟩
  rw [← Set.ncard_image_of_injective (matPosRoots A) hφ, himg, Set.ncard_coe_finset]

private def SL_F4 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, 0, 0, 2), (0, 0, 2, -2), (0, 0, 2, 0), (0, 0, 2, 2),
   (0, 2, -2, 0), (0, 2, 0, -2), (0, 2, 0, 0), (0, 2, 0, 2), (0, 2, 2, 0),
   (1, -1, -1, -1), (1, -1, -1, 1), (1, -1, 1, -1), (1, -1, 1, 1),
   (1, 1, -1, -1), (1, 1, -1, 1), (1, 1, 1, -1), (1, 1, 1, 1),
   (2, -2, 0, 0), (2, 0, -2, 0), (2, 0, 0, -2), (2, 0, 0, 0),
   (2, 0, 0, 2), (2, 0, 2, 0), (2, 2, 0, 0)]

private lemma SL_F4_nodup : SL_F4.Nodup := by
  have : SL_F4.Pairwise (fun a b => decide (a ≠ b)) := by decide
  exact List.Pairwise.imp (fun h => of_decide_eq_true h) this

private def phiF4 (v : Fin 4 → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (v 3, 2 * v 0 - v 3, -2 * v 0 + 2 * v 1 - v 3, -2 * v 1 + 2 * v 2 - v 3)

private lemma phiF4_injective : Function.Injective phiF4 := by
  intro v₁ v₂ h
  simp only [phiF4, Prod.mk.injEq] at h
  funext k; fin_cases k <;> dsimp <;> omega

private def reflF4 (i : Fin 4) (w : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if i = 0 then (w.1, w.2.2.1, w.2.1, w.2.2.2)
  else if i = 1 then (w.1, w.2.1, w.2.2.2, w.2.2.1)
  else if i = 2 then (w.1, w.2.1, w.2.2.1, -w.2.2.2)
  else
    let t := (w.1 - w.2.1 - w.2.2.1 - w.2.2.2) / 2
    (w.1 - t, w.2.1 + t, w.2.2.1 + t, w.2.2.2 + t)

private lemma phiF4_simpleRefl (i : Fin 4) (v : Fin 4 → ℤ) :
    phiF4 (simpleRefl cartanF4 i v) = reflF4 i (phiF4 v) := by
  fin_cases i <;>
    simp only [phiF4, reflF4, simpleRefl, cartanF4, Fin.sum_univ_four,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    (try simp) <;> omega

private def baseF4 (i : Fin 4) : ℤ × ℤ × ℤ × ℤ :=
  if i = 0 then (0, 2, -2, 0)
  else if i = 1 then (0, 0, 2, -2)
  else if i = 2 then (0, 0, 0, 2)
  else (1, -1, -1, -1)

private lemma phiF4_single (i : Fin 4) : phiF4 (Pi.single i 1) = baseF4 i := by
  fin_cases i <;> simp [phiF4, baseF4]

private def R_F4 : Set (ℤ × ℤ × ℤ × ℤ) := {w |
  let s := w.1 * w.1 + w.2.1 * w.2.1 + w.2.2.1 * w.2.2.1 + w.2.2.2 * w.2.2.2
  s = 4 ∨ (s = 8 ∧ w.1 % 2 = 0 ∧ w.2.1 % 2 = 0 ∧ w.2.2.1 % 2 = 0 ∧ w.2.2.2 % 2 = 0)}

private lemma reflF4_mem_R_F4 (i : Fin 4) {w : ℤ × ℤ × ℤ × ℤ} (hw : w ∈ R_F4) :
    reflF4 i w ∈ R_F4 := by
  have hsq_mod2 : ∀ x : ℤ, (x * x) % 2 = x % 2 := fun x => by
    rcases Int.emod_two_eq_zero_or_one x with h | h <;> rw [Int.mul_emod, h] <;> norm_num
  rcases w with ⟨a, b, c, d⟩
  dsimp only [R_F4, Set.mem_ofPred_eq] at hw ⊢
  fin_cases i
  · have h : reflF4 ⟨0, by decide⟩ (a, b, c, d) = (a, c, b, d) := by simp [reflF4]
    rw [h]; dsimp only
    rcases hw with hs | ⟨hs, ha, hb, hc, hd⟩
    · left; linarith
    · right; exact ⟨by linarith, ha, hc, hb, hd⟩
  · have h : reflF4 ⟨1, by decide⟩ (a, b, c, d) = (a, b, d, c) := by simp [reflF4]
    rw [h]; dsimp only
    rcases hw with hs | ⟨hs, ha, hb, hc, hd⟩
    · left; linarith
    · right; exact ⟨by linarith, ha, hb, hd, hc⟩
  · have h : reflF4 ⟨2, by decide⟩ (a, b, c, d) = (a, b, c, -d) := by simp [reflF4]
    rw [h]; dsimp only
    have hnd : (-d) * (-d) = d * d := by ring
    rcases hw with hs | ⟨hs, ha, hb, hc, hd⟩
    · left; linarith
    · right; exact ⟨by linarith, ha, hb, hc, by omega⟩
  · set t := (a - b - c - d) / 2
    have h : reflF4 ⟨3, by decide⟩ (a, b, c, d) = (a - t, b + t, c + t, d + t) := by
      simp [reflF4, t]
    rw [h]; dsimp only
    have hid : (a - t) * (a - t) + (b + t) * (b + t) + (c + t) * (c + t) + (d + t) * (d + t) =
        a * a + b * b + c * c + d * d + 2 * t * (2 * t - (a - b - c - d)) := by ring
    rcases hw with hs | ⟨hs, ha, hb, hc, hd⟩
    · have hpar : (a - b - c - d) % 2 = 0 := by
        have ha2 := hsq_mod2 a; have hb2 := hsq_mod2 b
        have hc2 := hsq_mod2 c; have hd2 := hsq_mod2 d
        have hsum : (a * a + b * b + c * c + d * d) % 2 = 0 := by rw [hs]; norm_num
        omega
      have ht : 2 * t = a - b - c - d := by omega
      left; rw [hid, ht, sub_self, mul_zero, add_zero]; exact hs
    · have ht : 2 * t = a - b - c - d := by omega
      have ha' : a = 2 * (a / 2) := by omega
      have hb' : b = 2 * (b / 2) := by omega
      have hc' : c = 2 * (c / 2) := by omega
      have hd' : d = 2 * (d / 2) := by omega
      have hs' : (a / 2) * (a / 2) + (b / 2) * (b / 2) +
          (c / 2) * (c / 2) + (d / 2) * (d / 2) = 2 := by
        have h4 : 4 * ((a / 2) * (a / 2) + (b / 2) * (b / 2) +
            (c / 2) * (c / 2) + (d / 2) * (d / 2)) = 8 := by
          rw [ha', hb', hc', hd'] at hs; linarith
        linarith
      have ht_eq : t = a / 2 - b / 2 - c / 2 - d / 2 := by omega
      have ht_even : t % 2 = 0 := by
        have h1 := hsq_mod2 (a / 2); have h2 := hsq_mod2 (b / 2)
        have h3 := hsq_mod2 (c / 2); have h4 := hsq_mod2 (d / 2)
        have hsum : ((a / 2) * (a / 2) + (b / 2) * (b / 2) +
            (c / 2) * (c / 2) + (d / 2) * (d / 2)) % 2 = 0 := by rw [hs']; norm_num
        omega
      right
      exact ⟨by rw [hid, ht, sub_self, mul_zero, add_zero]; exact hs,
        by omega, by omega, by omega, by omega⟩

private lemma f4_pos_sub (v : Fin 4 → ℤ) (hv : phiF4 v ∈ R_F4)
    (hpos : ∀ k, 0 ≤ v k) (hne : v ≠ 0) : phiF4 v ∈ SL_F4.toFinset := by
  have hsq_nn : ∀ x : ℤ, 0 ≤ x * x := fun x => mul_self_nonneg x
  have hsq0 : ∀ x : ℤ, x * x = 0 → x = 0 := fun x hx => mul_self_eq_zero.mp hx
  have hsq1 : ∀ x : ℤ, x * x = 1 → x = -1 ∨ x = 1 := fun x hx => by
    have h : (x - 1) * (x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h with h1 | h1 <;> omega
  have hsq4_eq : ∀ x : ℤ, x * x = 4 → x = -2 ∨ x = 2 := fun x hx => by
    have h : (x - 2) * (x + 2) = 0 := by linarith
    rcases mul_eq_zero.mp h with h1 | h1 <;> omega
  have hsq4 : ∀ x : ℤ, x * x ≤ 4 → -2 ≤ x ∧ x ≤ 2 := fun x hx =>
    ⟨by nlinarith, by nlinarith⟩
  have hsq3 : ∀ x : ℤ, x * x ≤ 3 → -1 ≤ x ∧ x ≤ 1 := fun x hx =>
    ⟨by nlinarith, by nlinarith⟩
  have hsq_le1 : ∀ x : ℤ, -1 ≤ x → x ≤ 1 → x * x ≤ 1 := fun x h1 h2 => by
    have hc : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    rcases hc with rfl | rfl | rfl <;> norm_num
  have h3 : 0 ≤ (phiF4 v).1 := hpos 3
  have h0 : 0 ≤ (phiF4 v).1 + (phiF4 v).2.1 := by dsimp [phiF4]; have := hpos 0; omega
  have h1 : 0 ≤ 2 * (phiF4 v).1 + (phiF4 v).2.1 + (phiF4 v).2.2.1 := by
    dsimp [phiF4]; have := hpos 1; omega
  have h2 : 0 ≤ 3 * (phiF4 v).1 + (phiF4 v).2.1 + (phiF4 v).2.2.1 + (phiF4 v).2.2.2 := by
    dsimp [phiF4]; have := hpos 2; omega
  have hnz : phiF4 v ≠ (0, 0, 0, 0) := fun h => hne (phiF4_injective h)
  generalize phiF4 v = w at hv h3 h0 h1 h2 hnz ⊢
  rcases w with ⟨a, b, c, d⟩
  dsimp only [R_F4, Set.mem_ofPred_eq] at hv
  dsimp only at h3 h0 h1 h2 hnz
  rcases hv with hs | ⟨hs, hae, hbe, hce, hde⟩
  · have ha_bd := hsq4 a (by linarith [hsq_nn b, hsq_nn c, hsq_nn d])
    have hb_bd := hsq4 b (by linarith [hsq_nn a, hsq_nn c, hsq_nn d])
    have hc_bd := hsq4 c (by linarith [hsq_nn a, hsq_nn b, hsq_nn d])
    have hd_bd := hsq4 d (by linarith [hsq_nn a, hsq_nn b, hsq_nn c])
    have ha_c : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha_c with rfl | rfl | rfl
    · have hb_c : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases hb_c with rfl | rfl | rfl
      · have hc_c : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        rcases hc_c with rfl | rfl | rfl
        · have hd2 : d = 2 := by
            rcases hsq4_eq d (by linarith) with h | h <;> omega
          subst hd2; exact List.mem_toFinset.mpr (by simp [SL_F4])
        · exfalso
          have hd_bd1 := hsq3 d (by linarith)
          have hd_sq := hsq_le1 d hd_bd1.1 hd_bd1.2
          linarith
        · have hd0 : d = 0 := hsq0 d (by linarith)
          subst hd0; exact List.mem_toFinset.mpr (by simp [SL_F4])
      · exfalso
        have hc_bd1 := hsq3 c (by linarith [hsq_nn d])
        have hd_bd1 := hsq3 d (by linarith [hsq_nn c])
        have hc_sq := hsq_le1 c hc_bd1.1 hc_bd1.2
        have hd_sq := hsq_le1 d hd_bd1.1 hd_bd1.2
        linarith
      · have hc0 : c = 0 := hsq0 c (by linarith [hsq_nn c, hsq_nn d])
        have hd0 : d = 0 := hsq0 d (by linarith [hsq_nn c, hsq_nn d])
        subst hc0; subst hd0; exact List.mem_toFinset.mpr (by simp [SL_F4])
    · have hb1 := hsq3 b (by linarith [hsq_nn c, hsq_nn d])
      have hc1 := hsq3 c (by linarith [hsq_nn b, hsq_nn d])
      have hd1 := hsq3 d (by linarith [hsq_nn b, hsq_nn c])
      have hbsq := hsq_le1 b hb1.1 hb1.2
      have hcsq := hsq_le1 c hc1.1 hc1.2
      have hdsq := hsq_le1 d hd1.1 hd1.2
      have hbnz : b = -1 ∨ b = 1 := hsq1 b (by linarith)
      have hcnz : c = -1 ∨ c = 1 := hsq1 c (by linarith)
      have hdnz : d = -1 ∨ d = 1 := hsq1 d (by linarith)
      rcases hbnz with rfl | rfl <;> rcases hcnz with rfl | rfl <;>
        rcases hdnz with rfl | rfl <;> exact List.mem_toFinset.mpr (by simp [SL_F4])
    · have hb0 : b = 0 := hsq0 b (by linarith [hsq_nn b, hsq_nn c, hsq_nn d])
      have hc0 : c = 0 := hsq0 c (by linarith [hsq_nn b, hsq_nn c, hsq_nn d])
      have hd0 : d = 0 := hsq0 d (by linarith [hsq_nn b, hsq_nn c, hsq_nn d])
      subst hb0; subst hc0; subst hd0; exact List.mem_toFinset.mpr (by simp [SL_F4])
  · set a' := a / 2; set b' := b / 2; set c' := c / 2; set d' := d / 2
    have ha2 : a = 2 * a' := by omega
    have hb2 : b = 2 * b' := by omega
    have hc2 : c = 2 * c' := by omega
    have hd2 : d = 2 * d' := by omega
    have hs' : a' * a' + b' * b' + c' * c' + d' * d' = 2 := by
      have : 4 * (a' * a' + b' * b' + c' * c' + d' * d') = 8 := by
        rw [ha2, hb2, hc2, hd2] at hs; linarith
      linarith
    have ha1 := hsq3 a' (by linarith [hsq_nn b', hsq_nn c', hsq_nn d'])
    have hb1 := hsq3 b' (by linarith [hsq_nn a', hsq_nn c', hsq_nn d'])
    have hc1 := hsq3 c' (by linarith [hsq_nn a', hsq_nn b', hsq_nn d'])
    have hd1 := hsq3 d' (by linarith [hsq_nn a', hsq_nn b', hsq_nn c'])
    have hbsq := hsq_le1 b' hb1.1 hb1.2
    have hcsq := hsq_le1 c' hc1.1 hc1.2
    have hdsq := hsq_le1 d' hd1.1 hd1.2
    have ha'_c : a' = 0 ∨ a' = 1 := by omega
    rcases ha'_c with ha'0 | ha'1
    · have hb'_c : b' = 0 ∨ b' = 1 := by omega
      rcases hb'_c with hb'0 | hb'1
      · have hcd : c' * c' + d' * d' = 2 := by rw [ha'0, hb'0] at hs'; linarith
        have hc'1 : c' = 1 := by rcases hsq1 c' (by linarith) with h | h <;> omega
        have hd'_c : d' = -1 ∨ d' = 1 := hsq1 d' (by linarith)
        rcases hd'_c with hd'1 | hd'1 <;>
          (rw [ha2, hb2, hc2, hd2, ha'0, hb'0, hc'1, hd'1];
            exact List.mem_toFinset.mpr (by simp [SL_F4]))
      · have hcd : c' * c' + d' * d' = 1 := by rw [ha'0, hb'1] at hs'; linarith
        by_cases hc0 : c' = 0
        · have hd'_c : d' = -1 ∨ d' = 1 := hsq1 d' (by rw [hc0] at hcd; linarith)
          rcases hd'_c with hd'1 | hd'1 <;>
            (rw [ha2, hb2, hc2, hd2, ha'0, hb'1, hc0, hd'1];
              exact List.mem_toFinset.mpr (by simp [SL_F4]))
        · have hc'_c : c' = -1 ∨ c' = 1 := by omega
          have hc'sq1 : c' * c' = 1 := by rcases hc'_c with h | h <;> rw [h] <;> norm_num
          have hd0 : d' = 0 := hsq0 d' (by linarith)
          rcases hc'_c with hc'1 | hc'1 <;>
            (rw [ha2, hb2, hc2, hd2, ha'0, hb'1, hc'1, hd0];
              exact List.mem_toFinset.mpr (by simp [SL_F4]))
    · have hbcd : b' * b' + c' * c' + d' * d' = 1 := by rw [ha'1] at hs'; linarith
      by_cases hb0 : b' = 0
      · by_cases hc0 : c' = 0
        · have hd'_c : d' = -1 ∨ d' = 1 := hsq1 d' (by rw [hb0, hc0] at hbcd; linarith)
          rcases hd'_c with hd'1 | hd'1 <;>
            (rw [ha2, hb2, hc2, hd2, ha'1, hb0, hc0, hd'1];
              exact List.mem_toFinset.mpr (by simp [SL_F4]))
        · have hc'_c : c' = -1 ∨ c' = 1 := by omega
          have hc'sq1 : c' * c' = 1 := by rcases hc'_c with h | h <;> rw [h] <;> norm_num
          have hd0 : d' = 0 := hsq0 d' (by rw [hb0] at hbcd; linarith)
          rcases hc'_c with hc'1 | hc'1 <;>
            (rw [ha2, hb2, hc2, hd2, ha'1, hb0, hc'1, hd0];
              exact List.mem_toFinset.mpr (by simp [SL_F4]))
      · have hb'_c : b' = -1 ∨ b' = 1 := by omega
        have hb'sq1 : b' * b' = 1 := by rcases hb'_c with h | h <;> rw [h] <;> norm_num
        have hc0 : c' = 0 := hsq0 c' (by linarith [hsq_nn c', hsq_nn d'])
        have hd0 : d' = 0 := hsq0 d' (by linarith [hsq_nn c', hsq_nn d'])
        rcases hb'_c with hb'1 | hb'1 <;>
          (rw [ha2, hb2, hc2, hd2, ha'1, hb'1, hc0, hd0];
            exact List.mem_toFinset.mpr (by simp [SL_F4]))

private lemma f4_reach (w : ℤ × ℤ × ℤ × ℤ) (hw : w ∈ SL_F4.toFinset) :
    ∃ v, phiF4 v = w ∧ IsMatRoot cartanF4 v ∧ (∀ k, 0 ≤ v k) ∧ v ≠ 0 := by
  let Reach : (ℤ × ℤ × ℤ × ℤ) → Prop := fun u => ∃ v, phiF4 v = u ∧ IsMatRoot cartanF4 v
  have hbase_reach : ∀ i : Fin 4, Reach (baseF4 i) := fun i =>
    ⟨Pi.single i 1, phiF4_single i, IsMatRoot.simple i⟩
  have hstep : ∀ (i : Fin 4) {u}, Reach u → Reach (reflF4 i u) := by
    rintro i u ⟨v, rfl, hv⟩
    exact ⟨simpleRefl cartanF4 i v, phiF4_simpleRefl i v, IsMatRoot.refl i hv⟩
  have r0 : Reach (0, 2, -2, 0) := hbase_reach 0
  have r1 : Reach (0, 0, 2, -2) := hbase_reach 1
  have r2 : Reach (0, 0, 0, 2) := hbase_reach 2
  have r3 : Reach (1, -1, -1, -1) := hbase_reach 3
  have r4 : Reach (0, 2, 0, -2) := by simpa [reflF4] using hstep 1 r0
  have r5 : Reach (0, 0, 2, 2) := by simpa [reflF4] using hstep 2 r1
  have r6 : Reach (0, 0, 2, 0) := by simpa [reflF4] using hstep 1 r2
  have r7 : Reach (1, -1, -1, 1) := by simpa [reflF4] using hstep 3 r2
  have r8 : Reach (0, 2, 0, 2) := by simpa [reflF4] using hstep 2 r4
  have r9 : Reach (2, -2, 0, 0) := by simpa [reflF4] using hstep 3 r5
  have r10 : Reach (0, 2, 0, 0) := by simpa [reflF4] using hstep 0 r6
  have r11 : Reach (1, -1, 1, -1) := by simpa [reflF4] using hstep 3 r6
  have r12 : Reach (0, 2, 2, 0) := by simpa [reflF4] using hstep 1 r8
  have r13 : Reach (2, 0, -2, 0) := by simpa [reflF4] using hstep 3 r8
  have r14 : Reach (1, 1, -1, -1) := by simpa [reflF4] using hstep 3 r10
  have r15 : Reach (1, -1, 1, 1) := by simpa [reflF4] using hstep 2 r11
  have r16 : Reach (2, 0, 0, -2) := by simpa [reflF4] using hstep 3 r12
  have r17 : Reach (1, 1, -1, 1) := by simpa [reflF4] using hstep 2 r14
  have r18 : Reach (2, 0, 0, 2) := by simpa [reflF4] using hstep 2 r16
  have r19 : Reach (1, 1, 1, -1) := by simpa [reflF4] using hstep 1 r17
  have r20 : Reach (2, 0, 2, 0) := by simpa [reflF4] using hstep 1 r18
  have r21 : Reach (1, 1, 1, 1) := by simpa [reflF4] using hstep 2 r19
  have r22 : Reach (2, 2, 0, 0) := by simpa [reflF4] using hstep 0 r20
  have r23 : Reach (2, 0, 0, 0) := by simpa [reflF4] using hstep 3 r21
  have hpos_from_reach : ∀ {a b c d : ℤ}, Reach (a, b, c, d) →
      0 ≤ a → 0 ≤ a + b → 0 ≤ 2 * a + b + c →
      0 ≤ 3 * a + b + c + d → (a, b, c, d) ≠ (0, 0, 0, 0) →
      ∃ v, phiF4 v = (a, b, c, d) ∧ IsMatRoot cartanF4 v ∧ (∀ k, 0 ≤ v k) ∧ v ≠ 0 := by
    rintro a b c d ⟨v, hvw, hvr⟩ hw3 hw0 hw1 hw2 hwnz
    refine ⟨v, hvw, hvr, ?_, ?_⟩
    · intro k
      have h3' : 0 ≤ (phiF4 v).1 := by rw [hvw]; exact hw3
      have h0' : 0 ≤ (phiF4 v).1 + (phiF4 v).2.1 := by rw [hvw]; exact hw0
      have h1' : 0 ≤ 2 * (phiF4 v).1 + (phiF4 v).2.1 + (phiF4 v).2.2.1 := by rw [hvw]; exact hw1
      have h2' : 0 ≤ 3 * (phiF4 v).1 + (phiF4 v).2.1 + (phiF4 v).2.2.1 + (phiF4 v).2.2.2 := by
        rw [hvw]; exact hw2
      dsimp [phiF4] at h3' h0' h1' h2'
      fin_cases k <;> dsimp <;> omega
    · intro h0; apply hwnz; rw [← hvw, h0]; rfl
  have hwL : w ∈ SL_F4 := List.mem_toFinset.mp hw
  simp only [SL_F4, List.mem_cons, List.not_mem_nil, or_false] at hwL
  rcases hwL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpos_from_reach r2 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r1 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r6 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r5 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r0 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r4 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r10 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r8 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r12 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r3 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r7 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r11 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r15 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r14 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r17 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r19 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r21 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r9 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r13 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r16 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r23 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r18 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r20 (by omega) (by omega) (by omega) (by omega) (by simp)
  · exact hpos_from_reach r22 (by omega) (by omega) (by omega) (by omega) (by simp)

lemma matPosRoots_cartanF4 :
    (matPosRoots cartanF4).Finite ∧ (matPosRoots cartanF4).ncard = 24 := by
  have hS_card : SL_F4.toFinset.card = 24 := by
    rw [List.toFinset_card_of_nodup SL_F4_nodup]; rfl
  have hmain := matPosRoots_of_embed_set cartanF4 phiF4 phiF4_injective R_F4 SL_F4.toFinset
    (by intro i; rw [phiF4_single]; fin_cases i <;> simp [baseF4, R_F4])
    (by intro i v hv; rw [phiF4_simpleRefl]; exact reflF4_mem_R_F4 i hv)
    f4_pos_sub f4_reach
  rw [hS_card] at hmain
  exact hmain

/-! ### Exceptional Types E6, E7, E8 (Unified Embedding in `ℤ^8`) -/

def eAdj (i j : ℕ) : Prop :=
  (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (2 ≤ i ∧ j = i + 1)

instance : DecidableRel eAdj := fun _ _ => by unfold eAdj; infer_instance

def cartanE (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  simplyLacedMatrix eAdj

private def alpha0E8 : Fin 8 → ℤ :=
  fun k => if k.val = 0 ∨ k.val = 7 then 1 else -1

private def phiE8 (v : Fin 8 → ℤ) : Fin 8 → ℤ := fun k =>
  match k.val with
  | 0 => v 0 + 2 * v 1 - 2 * v 2
  | 1 => -v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3
  | 2 => -v 0 + 2 * v 3 - 2 * v 4
  | 3 => -v 0 + 2 * v 4 - 2 * v 5
  | 4 => -v 0 + 2 * v 5 - 2 * v 6
  | 5 => -v 0 + 2 * v 6 - 2 * v 7
  | 6 => -v 0 + 2 * v 7
  | _ => v 0

private def reflE8 (i : Fin 8) (w : Fin 8 → ℤ) : Fin 8 → ℤ :=
  if i.val = 0 then
    let t := (w 0 - w 1 - w 2 - w 3 - w 4 - w 5 - w 6 + w 7) / 4
    fun k => w k - t * alpha0E8 k
  else if i.val = 1 then
    negSwap01 (by decide) w
  else
    swapCoord ⟨i.val - 2, by omega⟩ (by dsimp; omega) w

private lemma phiE8_inv (v : Fin 8 → ℤ) :
    phiE8 v 7 = v 0 ∧
    phiE8 v 6 + phiE8 v 7 = 2 * v 7 ∧
    phiE8 v 5 + phiE8 v 6 + 2 * phiE8 v 7 = 2 * v 6 ∧
    phiE8 v 4 + phiE8 v 5 + phiE8 v 6 + 3 * phiE8 v 7 = 2 * v 5 ∧
    phiE8 v 3 + phiE8 v 4 + phiE8 v 5 + phiE8 v 6 + 4 * phiE8 v 7 = 2 * v 4 ∧
    phiE8 v 2 + phiE8 v 3 + phiE8 v 4 + phiE8 v 5 + phiE8 v 6 + 5 * phiE8 v 7 = 2 * v 3 ∧
    phiE8 v 0 + phiE8 v 1 + phiE8 v 2 + phiE8 v 3 + phiE8 v 4 + phiE8 v 5 + phiE8 v 6 +
      5 * phiE8 v 7 = 4 * v 1 ∧
    -phiE8 v 0 + phiE8 v 1 + phiE8 v 2 + phiE8 v 3 + phiE8 v 4 + phiE8 v 5 + phiE8 v 6 +
      7 * phiE8 v 7 = 4 * v 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [phiE8]; try ring)

private lemma phiE8_injective : Function.Injective phiE8 := by
  intro v₁ v₂ h
  have h1 := phiE8_inv v₁
  have h2 := phiE8_inv v₂
  rw [h] at h1
  funext k; fin_cases k <;> dsimp <;> omega

private lemma phiE8_simpleRefl (i : Fin 8) (v : Fin 8 → ℤ) :
    phiE8 (simpleRefl (cartanE 8) i v) = reflE8 i (phiE8 v) := by
  have hsum : ∀ x : Fin 8, ∑ j : Fin 8, cartanE 8 x j * v j =
      match x.val with
      | 0 => 2 * v 0 - v 2
      | 1 => 2 * v 1 - v 3
      | 2 => 2 * v 2 - v 0 - v 3
      | 3 => 2 * v 3 - v 1 - v 2 - v 4
      | 4 => 2 * v 4 - v 3 - v 5
      | 5 => 2 * v 5 - v 4 - v 6
      | 6 => 2 * v 6 - v 5 - v 7
      | _ => 2 * v 7 - v 6 := by
    intro x
    fin_cases x <;>
      (rw [Fin.sum_univ_eight];
       simp [cartanE, simplyLacedMatrix, eAdj]; ring)
  simp only [simpleRefl, hsum]
  fin_cases i <;>
    (funext k; fin_cases k <;>
     simp [phiE8, reflE8, alpha0E8, negSwap01, swapCoord, Equiv.swap_apply_def] <;> omega)

private def signsE8 : Finset ℤ := {-1, 1}

private def ltPairs8 : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun p => p.1.val < p.2.val)

private def R_int_E8 : Finset (Fin 8 → ℤ) :=
  ((signsE8 ×ˢ signsE8) ×ˢ ltPairs8).image (fun p => pairVec (2 * p.1.1) (2 * p.1.2) p.2.1 p.2.2)

private def R_half_E8 : Finset (Fin 8 → ℤ) :=
  (Fintype.piFinset (fun _ : Fin 8 => signsE8)).filter (fun w => ∏ k : Fin 8, w k = 1)

private def R_E8 : Finset (Fin 8 → ℤ) := R_int_E8 ∪ R_half_E8

private lemma mem_R_half_E8_iff {w : Fin 8 → ℤ} :
    w ∈ R_half_E8 ↔ (∀ k : Fin 8, w k = -1 ∨ w k = 1) ∧ ∏ k : Fin 8, w k = 1 := by
  simp [R_half_E8, Fintype.mem_piFinset, signsE8]

private lemma prod_alpha0E8 : ∏ k : Fin 8, alpha0E8 k = 1 := by decide

private lemma alpha0E8_cases (k : Fin 8) : alpha0E8 k = -1 ∨ alpha0E8 k = 1 := by
  dsimp [alpha0E8]; split_ifs <;> simp

private lemma dot_alpha0E8 (w : Fin 8 → ℤ) :
    w 0 - w 1 - w 2 - w 3 - w 4 - w 5 - w 6 + w 7 = ∑ k : Fin 8, alpha0E8 k * w k := by
  rw [Fin.sum_univ_eight]
  simp [alpha0E8]; ring

private lemma reflE8_mem_R_E8 (i : Fin 8) {w : Fin 8 → ℤ} (hw : w ∈ R_E8) :
    reflE8 i w ∈ R_E8 := by
  have hpair_symm : ∀ (s₁ s₂ : ℤ) (a b : Fin 8), a ≠ b →
      pairVec s₁ s₂ a b = pairVec s₂ s₁ b a := by
    intro s₁ s₂ a b hab; funext k; dsimp [pairVec]
    by_cases hka : k = a
    · subst k; simp [hab]
    · by_cases hkb : k = b
      · subst k; simp [hka]
      · simp [hka, hkb]
  by_cases h0 : i.val = 0
  · simp only [reflE8, h0, ↓reduceIte]
    simp only [R_E8, Finset.mem_union] at hw ⊢
    rcases hw with hint | hhalf
    · simp only [R_int_E8, Finset.mem_image, Finset.mem_product, signsE8, ltPairs8,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at hint
      rcases hint with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨hs₁, hs₂⟩, hab⟩, rfl⟩
      dsimp only at hs₁ hs₂ hab
      have hne : a ≠ b := fun he => by have := congrArg Fin.val he; omega
      have hdot : (pairVec (2 * s₁) (2 * s₂) a b 0 - pairVec (2 * s₁) (2 * s₂) a b 1 -
          pairVec (2 * s₁) (2 * s₂) a b 2 - pairVec (2 * s₁) (2 * s₂) a b 3 -
          pairVec (2 * s₁) (2 * s₂) a b 4 - pairVec (2 * s₁) (2 * s₂) a b 5 -
          pairVec (2 * s₁) (2 * s₂) a b 6 + pairVec (2 * s₁) (2 * s₂) a b 7) =
          2 * (alpha0E8 a * s₁ + alpha0E8 b * s₂) := by
        rw [dot_alpha0E8]
        have hpt : ∀ k : Fin 8, alpha0E8 k * pairVec (2 * s₁) (2 * s₂) a b k =
            (if k = a then 2 * (alpha0E8 a * s₁) else 0) +
            (if k = b then 2 * (alpha0E8 b * s₂) else 0) := by
          intro k; dsimp [pairVec]
          by_cases hka : k = a
          · subst k; simp [hne]; ring
          · by_cases hkb : k = b
            · subst k; simp [hka]; ring
            · simp [hka, hkb]
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hdot]
      have ha_s : alpha0E8 a * s₁ = -1 ∨ alpha0E8 a * s₁ = 1 := by
        rcases alpha0E8_cases a with h | h <;> rcases hs₁ with rfl | rfl <;> simp [h]
      have hb_s : alpha0E8 b * s₂ = -1 ∨ alpha0E8 b * s₂ = 1 := by
        rcases alpha0E8_cases b with h | h <;> rcases hs₂ with rfl | rfl <;> simp [h]
      by_cases hzero : alpha0E8 a * s₁ + alpha0E8 b * s₂ = 0
      · left
        have ht : 2 * (alpha0E8 a * s₁ + alpha0E8 b * s₂) / 4 = 0 := by rw [hzero]; rfl
        have heq : (fun k => pairVec (2 * s₁) (2 * s₂) a b k -
            2 * (alpha0E8 a * s₁ + alpha0E8 b * s₂) / 4 * alpha0E8 k) =
            pairVec (2 * s₁) (2 * s₂) a b := by
          funext k; rw [ht]; ring
        rw [heq]
        refine Finset.mem_image.mpr ⟨((s₁, s₂), (a, b)), ?_, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨by simp [signsE8, hs₁],
          by simp [signsE8, hs₂]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
      · right
        let t := alpha0E8 a * s₁
        have htb : alpha0E8 b * s₂ = t := by
          rcases ha_s with h1 | h1 <;> rcases hb_s with h2 | h2 <;> dsimp [t] <;> omega
        have ht_sgn : t = -1 ∨ t = 1 := ha_s
        have hdiv : 2 * (alpha0E8 a * s₁ + alpha0E8 b * s₂) / 4 = t := by
          change 2 * (t + alpha0E8 b * s₂) / 4 = t; rw [htb]
          rcases ht_sgn with h | h <;> rw [h] <;> rfl
        rw [mem_R_half_E8_iff]
        have hcoord : ∀ k : Fin 8,
            pairVec (2 * s₁) (2 * s₂) a b k - t * alpha0E8 k =
              (if k = a ∨ k = b then 1 else -1) * (t * alpha0E8 k) := by
          intro k; dsimp [pairVec]
          by_cases hka : k = a
          · subst k; simp only [↓reduceIte, true_or]
            rcases alpha0E8_cases a with h | h <;> rcases hs₁ with rfl | rfl <;>
              dsimp [t] <;> simp [h]
          · by_cases hkb : k = b
            · subst k; simp only [hka, ↓reduceIte, or_true]
              have : s₂ = t * alpha0E8 b := by
                rcases alpha0E8_cases b with h | h <;> rcases hs₂ with rfl | rfl <;>
                  simp [h] at htb ⊢ <;> omega
              rw [this]; ring
            · simp [hka, hkb]
        simp_rw [hdiv, hcoord]
        constructor
        · intro k
          rcases ht_sgn with ht1 | ht1 <;> rcases alpha0E8_cases k with hk1 | hk1 <;>
            split_ifs <;> simp [ht1, hk1]
        · rw [Finset.prod_mul_distrib]
          have hp1 : ∏ k : Fin 8, (if k = a ∨ k = b then (1 : ℤ) else -1) = 1 := by
            have hneg : (Finset.univ.filter (fun k : Fin 8 => ¬(k = a ∨ k = b))).card = 6 := by
              have hc : (Finset.univ.filter (fun k : Fin 8 => k = a ∨ k = b)) = {a, b} := by
                ext k; simp
              have hdisj : Disjoint (Finset.univ.filter (fun k : Fin 8 => k = a ∨ k = b))
                  (Finset.univ.filter (fun k : Fin 8 => ¬(k = a ∨ k = b))) :=
                Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
              have hu : Finset.univ.filter (fun k : Fin 8 => k = a ∨ k = b) ∪
                  Finset.univ.filter (fun k : Fin 8 => ¬(k = a ∨ k = b)) = Finset.univ := by
                ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                exact iff_of_true (em _) trivial
              have hcard := congrArg Finset.card hu
              rw [Finset.card_union_of_disjoint hdisj, hc, Finset.card_pair hne,
                Finset.card_univ, Fintype.card_fin] at hcard
              omega
            have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin 8))
              (fun k => k = a ∨ k = b) (fun k => if k = a ∨ k = b then (1 : ℤ) else -1)
            rw [← hsplit]
            have ha1 : ∏ k ∈ Finset.univ.filter (fun k : Fin 8 => k = a ∨ k = b),
                (if k = a ∨ k = b then (1 : ℤ) else -1) = 1 := by
              refine Finset.prod_eq_one fun k hk => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp [hk]
            have ha2 : ∏ k ∈ Finset.univ.filter (fun k : Fin 8 => ¬(k = a ∨ k = b)),
                (if k = a ∨ k = b then (1 : ℤ) else -1) = (-1 : ℤ) ^ 6 := by
              rw [← hneg, ← Finset.prod_const]
              refine Finset.prod_congr rfl fun k hk => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp [hk]
            rw [ha1, ha2]; decide
          have hp2 : ∏ k : Fin 8, t * alpha0E8 k = 1 := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              prod_alpha0E8]
            rcases ht_sgn with h | h <;> rw [h] <;> decide
          rw [hp1, hp2]; ring
    · rw [mem_R_half_E8_iff] at hhalf
      rcases hhalf with ⟨hw_sgn, hw_prod⟩
      let negSet : Finset (Fin 8) := Finset.univ.filter (fun k => alpha0E8 k * w k = -1)
      have hprod_sgn : ∀ k : Fin 8, alpha0E8 k * w k = -1 ∨ alpha0E8 k * w k = 1 := by
        intro k; rcases alpha0E8_cases k with h1 | h1 <;> rcases hw_sgn k with h2 | h2 <;>
          simp [h1, h2]
      have hprod_eq : ∏ k : Fin 8, alpha0E8 k * w k = (-1 : ℤ) ^ negSet.card := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin 8))
          (fun k => alpha0E8 k * w k = -1)]
        have hp1 : ∏ k ∈ negSet, alpha0E8 k * w k = (-1 : ℤ) ^ negSet.card := by
          rw [← Finset.prod_const]
          refine Finset.prod_congr rfl fun k hk => ?_
          exact (Finset.mem_filter.mp hk).2
        have hp2 : ∏ k ∈ Finset.univ.filter (fun k : Fin 8 => ¬alpha0E8 k * w k = -1),
            alpha0E8 k * w k = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hne := (Finset.mem_filter.mp hk).2
          rcases hprod_sgn k with h | h
          · exact absurd h hne
          · exact h
        rw [show Finset.univ.filter (fun k : Fin 8 => alpha0E8 k * w k = -1) = negSet from rfl,
          hp1, hp2, mul_one]
      have hprod_one : (-1 : ℤ) ^ negSet.card = 1 := by
        rw [← hprod_eq, Finset.prod_mul_distrib, prod_alpha0E8, hw_prod, one_mul]
      have heven : negSet.card % 2 = 0 := by
        by_contra hodd
        have h1 : negSet.card = 2 * (negSet.card / 2) + 1 := by omega
        rw [h1, pow_succ, pow_mul] at hprod_one
        norm_num at hprod_one
      have hle8 : negSet.card ≤ 8 := by
        calc negSet.card ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_filter_le _ _
          _ = 8 := by simp
      have hsum_eq : ∑ k : Fin 8, alpha0E8 k * w k = 8 - 2 * (negSet.card : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 8))
          (fun k => alpha0E8 k * w k = -1)]
        have hs1 : ∑ k ∈ negSet, alpha0E8 k * w k = -(negSet.card : ℤ) := by
          have : ∑ k ∈ negSet, alpha0E8 k * w k = ∑ _k ∈ negSet, (-1 : ℤ) :=
            Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
          rw [this, Finset.sum_const, nsmul_eq_mul]; ring
        have hcompl_card :
            (Finset.univ.filter (fun k : Fin 8 => ¬alpha0E8 k * w k = -1)).card =
              8 - negSet.card := by
          have hu : Finset.univ.filter (fun k : Fin 8 => alpha0E8 k * w k = -1) ∪
              Finset.univ.filter (fun k : Fin 8 => ¬alpha0E8 k * w k = -1) = Finset.univ := by
            ext k; by_cases hk : alpha0E8 k * w k = -1 <;> simp [hk]
          have hdisj : Disjoint (Finset.univ.filter (fun k : Fin 8 => alpha0E8 k * w k = -1))
              (Finset.univ.filter (fun k : Fin 8 => ¬alpha0E8 k * w k = -1)) :=
            Finset.disjoint_left.mpr fun k hk1 hk2 =>
              (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk1).2
          have hc := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hc
          change negSet.card + _ = 8 at hc; omega
        have hs2 : ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => ¬alpha0E8 k * w k = -1),
            alpha0E8 k * w k = 8 - (negSet.card : ℤ) := by
          have : ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => ¬alpha0E8 k * w k = -1),
              alpha0E8 k * w k =
              ∑ _k ∈ Finset.univ.filter (fun k : Fin 8 => ¬alpha0E8 k * w k = -1), (1 : ℤ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rcases hprod_sgn k with h | h
            · exact absurd h (Finset.mem_filter.mp hk).2
            · exact h
          rw [this, Finset.sum_const, hcompl_card, nsmul_eq_mul, mul_one]; omega
        rw [show Finset.univ.filter (fun k : Fin 8 => alpha0E8 k * w k = -1) = negSet from rfl,
          hs1, hs2]; ring
      rw [dot_alpha0E8, hsum_eq]
      have hcases : negSet.card = 0 ∨ negSet.card = 2 ∨ negSet.card = 4 ∨
          negSet.card = 6 ∨ negSet.card = 8 := by omega
      rcases hcases with hc0 | hc2 | hc4 | hc6 | hc8
      · right; rw [hc0, mem_R_half_E8_iff]
        have hall : ∀ k : Fin 8, w k = alpha0E8 k := by
          intro k
          have hk : k ∉ negSet := by rw [Finset.card_eq_zero.mp hc0]; simp
          simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rcases alpha0E8_cases k with h1 | h1 <;> rcases hw_sgn k with h2 | h2 <;>
            simp [h1, h2] at hk ⊢
        have hdiv : (8 - 2 * (0 : ℤ)) / 4 = 2 := by decide
        have heq : ∀ k, w k - (8 - 2 * (0 : ℤ)) / 4 * alpha0E8 k = -alpha0E8 k := by
          intro k; rw [hdiv, hall k]; ring
        simp_rw [Nat.cast_zero, heq]
        refine ⟨fun k => by rcases alpha0E8_cases k with h | h <;> simp [h], ?_⟩
        rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, prod_alpha0E8]; decide
      · left; rw [hc2]
        have hdiv : (8 - 2 * ((2 : ℕ) : ℤ)) / 4 = 1 := by decide
        rw [hdiv]
        obtain ⟨a, b, hab_ne, hset⟩ := Finset.card_eq_two.mp hc2
        wlog hab : a.val < b.val generalizing a b
        · exact this b a hab_ne.symm (by rw [hset, Finset.pair_comm])
            (by have : a.val ≠ b.val := fun h => hab_ne (Fin.ext h); omega)
        have hpt : (fun k => w k - 1 * alpha0E8 k) =
            pairVec (2 * (-alpha0E8 a)) (2 * (-alpha0E8 b)) a b := by
          funext k; dsimp [pairVec]
          by_cases hka : k = a
          · subst k
            have hmem : a ∈ negSet := by rw [hset]; simp
            have hneg := (Finset.mem_filter.mp hmem).2
            rcases alpha0E8_cases a with h1 | h1 <;> rcases hw_sgn a with h2 | h2 <;>
              simp [h1, h2] at hneg ⊢
          · by_cases hkb : k = b
            · subst k
              have hmem : b ∈ negSet := by rw [hset]; simp
              have hneg := (Finset.mem_filter.mp hmem).2
              simp only [hka, ↓reduceIte]
              rcases alpha0E8_cases b with h1 | h1 <;> rcases hw_sgn b with h2 | h2 <;>
                simp [h1, h2] at hneg ⊢
            · have hnot : k ∉ negSet := by rw [hset]; simp [hka, hkb]
              simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              simp only [hka, hkb, ↓reduceIte]
              rcases alpha0E8_cases k with h1 | h1 <;> rcases hw_sgn k with h2 | h2 <;>
                simp [h1, h2] at hnot ⊢
        rw [hpt]
        refine Finset.mem_image.mpr ⟨((-alpha0E8 a, -alpha0E8 b), (a, b)), ?_, rfl⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
        · rcases alpha0E8_cases a with h | h <;> simp [signsE8, h]
        · rcases alpha0E8_cases b with h | h <;> simp [signsE8, h]
      · right; rw [hc4]
        have hdiv : (8 - 2 * ((4 : ℕ) : ℤ)) / 4 = 0 := by decide
        have heq : (fun k => w k - (8 - 2 * ((4 : ℕ) : ℤ)) / 4 * alpha0E8 k) = w := by
          funext k; rw [hdiv]; ring
        rw [heq, mem_R_half_E8_iff]; exact ⟨hw_sgn, hw_prod⟩
      · left; rw [hc6]
        have hdiv : (8 - 2 * ((6 : ℕ) : ℤ)) / 4 = -1 := by decide
        rw [hdiv]
        let posSet := Finset.univ.filter (fun k : Fin 8 => ¬alpha0E8 k * w k = -1)
        have hpc : posSet.card = 2 := by
          have hu : Finset.univ.filter (fun k : Fin 8 => alpha0E8 k * w k = -1) ∪
              Finset.univ.filter (fun k : Fin 8 => ¬alpha0E8 k * w k = -1) = Finset.univ := by
            ext k; by_cases hk : alpha0E8 k * w k = -1 <;> simp [hk]
          have hdisj : Disjoint (Finset.univ.filter (fun k : Fin 8 => alpha0E8 k * w k = -1))
              (Finset.univ.filter (fun k : Fin 8 => ¬alpha0E8 k * w k = -1)) :=
            Finset.disjoint_left.mpr fun k hk1 hk2 =>
              (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk1).2
          have hc := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hc
          change negSet.card + posSet.card = 8 at hc; omega
        obtain ⟨a, b, hab_ne, hset⟩ := Finset.card_eq_two.mp hpc
        wlog hab : a.val < b.val generalizing a b
        · exact this b a hab_ne.symm (by rw [hset, Finset.pair_comm])
            (by have : a.val ≠ b.val := fun h => hab_ne (Fin.ext h); omega)
        have hpt : (fun k => w k - (-1) * alpha0E8 k) =
            pairVec (2 * alpha0E8 a) (2 * alpha0E8 b) a b := by
          funext k; dsimp [pairVec]
          by_cases hka : k = a
          · subst k
            have hmem : a ∈ posSet := by rw [hset]; simp
            have hpos := (Finset.mem_filter.mp hmem).2
            rcases alpha0E8_cases a with h1 | h1 <;> rcases hw_sgn a with h2 | h2 <;>
              simp [h1, h2] at hpos ⊢
          · by_cases hkb : k = b
            · subst k
              have hmem : b ∈ posSet := by rw [hset]; simp
              have hpos := (Finset.mem_filter.mp hmem).2
              simp only [hka, ↓reduceIte]
              rcases alpha0E8_cases b with h1 | h1 <;> rcases hw_sgn b with h2 | h2 <;>
                simp [h1, h2] at hpos ⊢
            · have hnot : k ∉ posSet := by rw [hset]; simp [hka, hkb]
              simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              simp only [hka, hkb, ↓reduceIte]
              rcases alpha0E8_cases k with h1 | h1 <;> rcases hw_sgn k with h2 | h2 <;>
                simp [h1, h2] at hnot ⊢
        rw [hpt]
        refine Finset.mem_image.mpr ⟨((alpha0E8 a, alpha0E8 b), (a, b)), ?_, rfl⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
        · rcases alpha0E8_cases a with h | h <;> simp [signsE8, h]
        · rcases alpha0E8_cases b with h | h <;> simp [signsE8, h]
      · right; rw [hc8, mem_R_half_E8_iff]
        have hall : ∀ k : Fin 8, w k = -alpha0E8 k := by
          intro k
          have hsub : negSet = Finset.univ := Finset.eq_univ_of_card negSet (by simpa using hc8)
          have hk : k ∈ negSet := by rw [hsub]; exact Finset.mem_univ k
          have hneg := (Finset.mem_filter.mp hk).2
          rcases alpha0E8_cases k with h1 | h1 <;> rcases hw_sgn k with h2 | h2 <;>
            simp [h1, h2] at hneg ⊢
        have hdiv : (8 - 2 * ((8 : ℕ) : ℤ)) / 4 = -2 := by decide
        have heq : ∀ k, w k - (8 - 2 * ((8 : ℕ) : ℤ)) / 4 * alpha0E8 k = alpha0E8 k := by
          intro k; rw [hdiv, hall k]; ring
        simp_rw [heq]
        exact ⟨alpha0E8_cases, prod_alpha0E8⟩
  · by_cases h1 : i.val = 1
    · simp only [reflE8, h1, ↓reduceIte]
      simp only [R_E8, Finset.mem_union] at hw ⊢
      rcases hw with hint | hhalf
      · left
        simp only [R_int_E8, Finset.mem_image, Finset.mem_product, signsE8, ltPairs8,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hint ⊢
        rcases hint with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨hs₁, hs₂⟩, hab⟩, rfl⟩
        dsimp only at hs₁ hs₂ hab
        by_cases ha0 : a = 0
        · by_cases hb1 : b = 1
          · subst a; subst b
            refine ⟨((-s₂, -s₁), (0, 1)), ⟨⟨?_, ?_⟩, by dsimp; decide⟩, ?_⟩
            · rcases hs₂ with rfl | rfl <;> simp
            · rcases hs₁ with rfl | rfl <;> simp
            · funext k; fin_cases k <;> simp [negSwap01, pairVec]
          · subst a
            refine ⟨((-s₁, s₂), (1, b)), ⟨⟨?_, hs₂⟩, by fin_cases b <;> simp_all⟩, ?_⟩
            · rcases hs₁ with rfl | rfl <;> simp
            · funext k; dsimp [negSwap01, pairVec]
              have h0b : (0 : Fin 8) ≠ b := fun h => by subst h; omega
              have h1b : (1 : Fin 8) ≠ b := fun h => hb1 h.symm
              fin_cases k <;> simp [h0b, h1b]
        · by_cases ha1 : a = 1
          · subst a
            refine ⟨((-s₁, s₂), (0, b)), ⟨⟨?_, hs₂⟩, by fin_cases b <;> simp_all⟩, ?_⟩
            · rcases hs₁ with rfl | rfl <;> simp
            · funext k; dsimp [negSwap01, pairVec]
              have h0b : (0 : Fin 8) ≠ b := fun h => by subst h; omega
              have h1b : (1 : Fin 8) ≠ b := fun h => by subst h; omega
              fin_cases k <;> simp [h0b, h1b]
          · refine ⟨((s₁, s₂), (a, b)), ⟨⟨hs₁, hs₂⟩, hab⟩, ?_⟩
            funext k; dsimp [negSwap01, pairVec]
            have h0b : (0 : Fin 8) ≠ b := fun h => by subst h; omega
            have h1b : (1 : Fin 8) ≠ b := fun h => by subst h; omega
            fin_cases k <;> simp [Ne.symm ha0, Ne.symm ha1, h0b, h1b]
      · right
        rw [mem_R_half_E8_iff] at hhalf ⊢
        rcases hhalf with ⟨hw_sgn, hw_prod⟩
        constructor
        · intro k; dsimp [negSwap01]
          split_ifs
          · rcases hw_sgn 1 with h | h <;> simp [h]
          · rcases hw_sgn 0 with h | h <;> simp [h]
          · exact hw_sgn k
        · rw [Fin.prod_univ_eight] at hw_prod ⊢
          dsimp [negSwap01]; linarith [hw_prod]
    · simp only [reflE8, h0, h1, ↓reduceIte]
      let j : Fin 8 := ⟨i.val - 2, by omega⟩
      have hj : j.val + 1 < 8 := by dsimp [j]; omega
      simp only [R_E8, Finset.mem_union] at hw ⊢
      rcases hw with hint | hhalf
      · left
        simp only [R_int_E8, Finset.mem_image, Finset.mem_product, signsE8, ltPairs8,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hint ⊢
        rcases hint with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨hs₁, hs₂⟩, hab⟩, rfl⟩
        dsimp only at hs₁ hs₂ hab
        have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
        have hsw : swapCoord j hj (pairVec (2 * s₁) (2 * s₂) a b) =
            pairVec (2 * s₁) (2 * s₂) (Equiv.swap j ⟨j.val + 1, hj⟩ a)
              (Equiv.swap j ⟨j.val + 1, hj⟩ b) := by
          funext k; dsimp [swapCoord, pairVec]
          simp only [Equiv.swap_apply_eq_iff]
        let a' := Equiv.swap j ⟨j.val + 1, hj⟩ a
        let b' := Equiv.swap j ⟨j.val + 1, hj⟩ b
        have hne' : a' ≠ b' := (Equiv.swap j ⟨j.val + 1, hj⟩).injective.ne hne
        by_cases hlt' : a'.val < b'.val
        · exact ⟨((s₁, s₂), (a', b')), ⟨⟨hs₁, hs₂⟩, hlt'⟩, hsw.symm⟩
        · have hlt'' : b'.val < a'.val := by
            have : a'.val ≠ b'.val := fun h => hne' (Fin.ext h); omega
          exact ⟨((s₂, s₁), (b', a')), ⟨⟨hs₂, hs₁⟩, hlt''⟩,
            (hsw.trans (hpair_symm _ _ a' b' hne')).symm⟩
      · right
        rw [mem_R_half_E8_iff] at hhalf ⊢
        rcases hhalf with ⟨hw_sgn, hw_prod⟩
        refine ⟨fun k => hw_sgn _, ?_⟩
        change ∏ k : Fin 8, w (Equiv.swap j ⟨j.val + 1, hj⟩ k) = 1
        rw [Equiv.prod_comp (Equiv.swap j ⟨j.val + 1, hj⟩) w]
        exact hw_prod

private lemma phiE8_pos_int (v : Fin 8 → ℤ) (s₁ s₂ : ℤ) (a b : Fin 8) (hab : a.val < b.val)
    (hs₁ : s₁ = -1 ∨ s₁ = 1) (hs₂ : s₂ = -1 ∨ s₂ = 1)
    (hv : phiE8 v = pairVec (2 * s₁) (2 * s₂) a b) :
    (∀ k, 0 ≤ v k) ↔ s₂ = 1 := by
  have hinv := phiE8_inv v
  rw [hv] at hinv
  rcases hinv with ⟨hi0, hi7, hi6, hi5, hi4, hi3, hi1, hi2⟩
  have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  have hpt : ∀ k : Fin 8, pairVec (2 * s₁) (2 * s₂) a b k =
      (if k = a then 2 * s₁ else 0) + (if k = b then 2 * s₂ else 0) := by
    intro k; dsimp [pairVec]; by_cases hka : k = a
    · subst k; simp [hne]
    · by_cases hkb : k = b
      · subst k; simp [hka]
      · simp [hka, hkb]
  constructor
  · intro hpos
    have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by
      fin_cases b <;> simp
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp at hab; omega
    · have ha0 : a = 0 := Fin.ext (by dsimp at hab; omega)
      subst a
      have h1 := hpos 1; have h2 := hpos 2
      have hv0 : pairVec (2 * s₁) (2 * s₂) (0 : Fin 8) 1 0 = 2 * s₁ := by simp [pairVec]
      have hv1 : pairVec (2 * s₁) (2 * s₂) (0 : Fin 8) 1 1 = 2 * s₂ := by simp [pairVec]
      have hv2 : pairVec (2 * s₁) (2 * s₂) (0 : Fin 8) 1 2 = 0 := by simp [pairVec]
      have hv3 : pairVec (2 * s₁) (2 * s₂) (0 : Fin 8) 1 3 = 0 := by simp [pairVec]
      have hv4 : pairVec (2 * s₁) (2 * s₂) (0 : Fin 8) 1 4 = 0 := by simp [pairVec]
      have hv5 : pairVec (2 * s₁) (2 * s₂) (0 : Fin 8) 1 5 = 0 := by simp [pairVec]
      have hv6 : pairVec (2 * s₁) (2 * s₂) (0 : Fin 8) 1 6 = 0 := by simp [pairVec]
      have hv7 : pairVec (2 * s₁) (2 * s₂) (0 : Fin 8) 1 7 = 0 := by simp [pairVec]
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> linarith
    · have ha2 : (2 : Fin 8) ≠ a := fun h => by subst h; dsimp at hab; omega
      have h3 := hpos 3
      have hval : pairVec (2 * s₁) (2 * s₂) a 2 2 = 2 * s₂ := by simp [pairVec, ha2]
      have hz : ∀ k : Fin 8, 2 < k.val → pairVec (2 * s₁) (2 * s₂) a 2 k = 0 := by
        intro k hk; simp [pairVec, show k ≠ a from fun h => by subst h; dsimp at hab; omega,
          show k ≠ 2 from fun h => by subst h; dsimp at hk; omega]
      have h3z := hz 3 (by decide); have h4z := hz 4 (by decide)
      have h5z := hz 5 (by decide); have h6z := hz 6 (by decide); have h7z := hz 7 (by decide)
      rcases hs₂ with rfl | rfl <;> linarith
    · have ha3 : (3 : Fin 8) ≠ a := fun h => by subst h; dsimp at hab; omega
      have h4 := hpos 4
      have hval : pairVec (2 * s₁) (2 * s₂) a 3 3 = 2 * s₂ := by simp [pairVec, ha3]
      have hz : ∀ k : Fin 8, 3 < k.val → pairVec (2 * s₁) (2 * s₂) a 3 k = 0 := by
        intro k hk; simp [pairVec, show k ≠ a from fun h => by subst h; dsimp at hab; omega,
          show k ≠ 3 from fun h => by subst h; dsimp at hk; omega]
      have h4z := hz 4 (by decide); have h5z := hz 5 (by decide)
      have h6z := hz 6 (by decide); have h7z := hz 7 (by decide)
      rcases hs₂ with rfl | rfl <;> linarith
    · have ha4 : (4 : Fin 8) ≠ a := fun h => by subst h; dsimp at hab; omega
      have h5 := hpos 5
      have hval : pairVec (2 * s₁) (2 * s₂) a 4 4 = 2 * s₂ := by simp [pairVec, ha4]
      have hz : ∀ k : Fin 8, 4 < k.val → pairVec (2 * s₁) (2 * s₂) a 4 k = 0 := by
        intro k hk; simp [pairVec, show k ≠ a from fun h => by subst h; dsimp at hab; omega,
          show k ≠ 4 from fun h => by subst h; dsimp at hk; omega]
      have h5z := hz 5 (by decide); have h6z := hz 6 (by decide); have h7z := hz 7 (by decide)
      rcases hs₂ with rfl | rfl <;> linarith
    · have ha5 : (5 : Fin 8) ≠ a := fun h => by subst h; dsimp at hab; omega
      have h6 := hpos 6
      have hval : pairVec (2 * s₁) (2 * s₂) a 5 5 = 2 * s₂ := by simp [pairVec, ha5]
      have hz : ∀ k : Fin 8, 5 < k.val → pairVec (2 * s₁) (2 * s₂) a 5 k = 0 := by
        intro k hk; simp [pairVec, show k ≠ a from fun h => by subst h; dsimp at hab; omega,
          show k ≠ 5 from fun h => by subst h; dsimp at hk; omega]
      have h6z := hz 6 (by decide); have h7z := hz 7 (by decide)
      rcases hs₂ with rfl | rfl <;> linarith
    · have ha6 : (6 : Fin 8) ≠ a := fun h => by subst h; dsimp at hab; omega
      have h7 := hpos 7
      have hval : pairVec (2 * s₁) (2 * s₂) a 6 6 = 2 * s₂ := by simp [pairVec, ha6]
      have h7z : pairVec (2 * s₁) (2 * s₂) a 6 7 = 0 := by
        simp [pairVec, show (7 : Fin 8) ≠ a from fun h => by subst h; dsimp at hab; omega]
      rcases hs₂ with rfl | rfl <;> linarith
    · have ha7 : (7 : Fin 8) ≠ a := fun h => by subst h; dsimp at hab; omega
      have h0 := hpos 0
      have hval : pairVec (2 * s₁) (2 * s₂) a 7 7 = 2 * s₂ := by simp [pairVec, ha7]
      rcases hs₂ with rfl | rfl <;> linarith
  · rintro rfl k
    simp only [mul_one] at hi0 hi7 hi6 hi5 hi4 hi3 hi1 hi2 hpt
    have hge_sub : ∀ r : ℕ, (∀ j : Fin 8, r ≤ j.val → j.val < 7 →
        pairVec (2 * s₁) 2 a b j = (if j = a then 2 * s₁ else 0) + (if j = b then 2 else 0)) :=
      fun _ j _ _ => hpt j
    by_cases hb7 : b = 7
    · subst b
      have hw7 : pairVec (2 * s₁) 2 a 7 7 = 2 := by simp [pairVec, hne.symm]
      have ha7 : a.val < 7 := hab
      have hsum_ge : ∀ (T : Finset (Fin 8)), (7 : Fin 8) ∉ T →
          -2 ≤ ∑ j ∈ T, pairVec (2 * s₁) 2 a 7 j := by
        intro T h7T
        have hT : ∑ j ∈ T, pairVec (2 * s₁) 2 a 7 j = if a ∈ T then 2 * s₁ else 0 := by
          by_cases haT : a ∈ T
          · simp only [haT, ↓reduceIte]
            rw [Finset.sum_eq_single a]
            · simp [pairVec]
            · intro j hj hja
              have hj7 : j ≠ 7 := fun h => h7T (h ▸ hj)
              simp [pairVec, hja, hj7]
            · intro h; exact absurd haT h
          · simp only [haT, ↓reduceIte]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hja : j ≠ a := fun h => haT (h ▸ hj)
            have hj7 : j ≠ 7 := fun h => h7T (h ▸ hj)
            simp [pairVec, hja, hj7]
        rw [hT]; rcases hs₁ with rfl | rfl <;> split_ifs <;> omega
      have hw0_ge : -2 ≤ pairVec (2 * s₁) 2 a 7 0 ∧ pairVec (2 * s₁) 2 a 7 0 ≤ 2 := by
        dsimp [pairVec]; rcases hs₁ with rfl | rfl <;> split_ifs <;> omega
      have hs6 : -2 ≤ pairVec (2 * s₁) 2 a 7 6 := by
        simpa using hsum_ge {6} (by decide)
      have hs56 : -2 ≤ pairVec (2 * s₁) 2 a 7 5 + pairVec (2 * s₁) 2 a 7 6 := by
        simpa using hsum_ge {5, 6} (by decide)
      have hs46 : -2 ≤ pairVec (2 * s₁) 2 a 7 4 + pairVec (2 * s₁) 2 a 7 5 +
          pairVec (2 * s₁) 2 a 7 6 := by
        have := hsum_ge {4, 5, 6} (by decide); simp only [Finset.sum_insert, Finset.sum_singleton,
          Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at this
        linarith
      have hs36 : -2 ≤ pairVec (2 * s₁) 2 a 7 3 + pairVec (2 * s₁) 2 a 7 4 +
          pairVec (2 * s₁) 2 a 7 5 + pairVec (2 * s₁) 2 a 7 6 := by
        have := hsum_ge {3, 4, 5, 6} (by decide)
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at this
        linarith
      have hs26 : -2 ≤ pairVec (2 * s₁) 2 a 7 2 + pairVec (2 * s₁) 2 a 7 3 +
          pairVec (2 * s₁) 2 a 7 4 + pairVec (2 * s₁) 2 a 7 5 + pairVec (2 * s₁) 2 a 7 6 := by
        have := hsum_ge {2, 3, 4, 5, 6} (by decide)
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at this
        linarith
      have hs16 : -2 ≤ pairVec (2 * s₁) 2 a 7 1 + pairVec (2 * s₁) 2 a 7 2 +
          pairVec (2 * s₁) 2 a 7 3 + pairVec (2 * s₁) 2 a 7 4 + pairVec (2 * s₁) 2 a 7 5 +
          pairVec (2 * s₁) 2 a 7 6 := by
        have := hsum_ge {1, 2, 3, 4, 5, 6} (by decide)
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at this
        linarith
      fin_cases k <;> dsimp <;> linarith
    · have hb7' : b.val < 7 := by
        have : b.val ≠ 7 := fun h => hb7 (Fin.ext h); omega
      have hw7 : pairVec (2 * s₁) 2 a b 7 = 0 := by
        simp [pairVec, show (7 : Fin 8) ≠ a from fun h => by subst h; omega,
          show (7 : Fin 8) ≠ b from fun h => hb7 h.symm]
      have htail : ∀ r : ℕ, 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => r ≤ j.val ∧ j.val < 7),
          pairVec (2 * s₁) 2 a b j := by
        intro r
        simp_rw [hpt, Finset.sum_add_distrib]
        have hsa : ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => r ≤ j.val ∧ j.val < 7),
            (if j = a then 2 * s₁ else 0) = if r ≤ a.val then 2 * s₁ else 0 := by
          by_cases hra : r ≤ a.val
          · simp only [hra, ↓reduceIte]; rw [Finset.sum_eq_single a]
            · simp
            · intro j _ hja; simp [hja]
            · intro ha; exact (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hra, by omega⟩)).elim
          · simp only [hra, ↓reduceIte]; refine Finset.sum_eq_zero fun j hj => ?_
            have := (Finset.mem_filter.mp hj).2
            simp [show j ≠ a from fun h => hra (h ▸ this.1)]
        have hsb : ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => r ≤ j.val ∧ j.val < 7),
            (if j = b then (2 : ℤ) else 0) = if r ≤ b.val then 2 else 0 := by
          by_cases hrb : r ≤ b.val
          · simp only [hrb, ↓reduceIte]; rw [Finset.sum_eq_single b]
            · simp
            · intro j _ hjb; simp [hjb]
            · intro hb; exact (hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb, hb7'⟩)).elim
          · simp only [hrb, ↓reduceIte]; refine Finset.sum_eq_zero fun j hj => ?_
            have := (Finset.mem_filter.mp hj).2
            simp [show j ≠ b from fun h => hrb (h ▸ this.1)]
        rw [hsa, hsb]; rcases hs₁ with rfl | rfl <;> split_ifs <;> omega
      have hs6 : 0 ≤ pairVec (2 * s₁) 2 a b 6 := by
        have := htail 6
        have hset : Finset.univ.filter (fun j : Fin 8 => 6 ≤ j.val ∧ j.val < 7) = {6} := by
          ext j; fin_cases j <;> simp
        rw [hset] at this; simpa using this
      have hs56 : 0 ≤ pairVec (2 * s₁) 2 a b 5 + pairVec (2 * s₁) 2 a b 6 := by
        have := htail 5
        have hset : Finset.univ.filter (fun j : Fin 8 => 5 ≤ j.val ∧ j.val < 7) = {5, 6} := by
          ext j; fin_cases j <;> simp
        rw [hset] at this; simpa using this
      have hs46 : 0 ≤ pairVec (2 * s₁) 2 a b 4 + pairVec (2 * s₁) 2 a b 5 +
          pairVec (2 * s₁) 2 a b 6 := by
        have := htail 4
        have hset : Finset.univ.filter (fun j : Fin 8 => 4 ≤ j.val ∧ j.val < 7) =
            {4, 5, 6} := by ext j; fin_cases j <;> simp
        rw [hset] at this
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at this
        linarith
      have hs36 : 0 ≤ pairVec (2 * s₁) 2 a b 3 + pairVec (2 * s₁) 2 a b 4 +
          pairVec (2 * s₁) 2 a b 5 + pairVec (2 * s₁) 2 a b 6 := by
        have := htail 3
        have hset : Finset.univ.filter (fun j : Fin 8 => 3 ≤ j.val ∧ j.val < 7) =
            {3, 4, 5, 6} := by ext j; fin_cases j <;> simp
        rw [hset] at this
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at this
        linarith
      have hs26 : 0 ≤ pairVec (2 * s₁) 2 a b 2 + pairVec (2 * s₁) 2 a b 3 +
          pairVec (2 * s₁) 2 a b 4 + pairVec (2 * s₁) 2 a b 5 + pairVec (2 * s₁) 2 a b 6 := by
        have := htail 2
        have hset : Finset.univ.filter (fun j : Fin 8 => 2 ≤ j.val ∧ j.val < 7) =
            {2, 3, 4, 5, 6} := by ext j; fin_cases j <;> simp
        rw [hset] at this
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at this
        linarith
      have hs06 : 0 ≤ pairVec (2 * s₁) 2 a b 0 + pairVec (2 * s₁) 2 a b 1 +
          pairVec (2 * s₁) 2 a b 2 + pairVec (2 * s₁) 2 a b 3 + pairVec (2 * s₁) 2 a b 4 +
          pairVec (2 * s₁) 2 a b 5 + pairVec (2 * s₁) 2 a b 6 := by
        have := htail 0
        have hset : Finset.univ.filter (fun j : Fin 8 => 0 ≤ j.val ∧ j.val < 7) =
            {0, 1, 2, 3, 4, 5, 6} := by ext j; fin_cases j <;> simp
        rw [hset] at this
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at this
        linarith
      have hs_alt : 0 ≤ -pairVec (2 * s₁) 2 a b 0 + pairVec (2 * s₁) 2 a b 1 +
          pairVec (2 * s₁) 2 a b 2 + pairVec (2 * s₁) 2 a b 3 + pairVec (2 * s₁) 2 a b 4 +
          pairVec (2 * s₁) 2 a b 5 + pairVec (2 * s₁) 2 a b 6 := by
        have hs16 := htail 1
        have hset : Finset.univ.filter (fun j : Fin 8 => 1 ≤ j.val ∧ j.val < 7) =
            {1, 2, 3, 4, 5, 6} := by ext j; fin_cases j <;> simp
        rw [hset] at hs16
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at hs16
        by_cases ha0 : a = 0
        · subst a
          have hb0 : (0 : Fin 8) ≠ b := fun h => by subst h; omega
          have h1 : pairVec (2 * s₁) 2 0 b 0 = 2 * s₁ := by simp [pairVec]
          have hsum1 : pairVec (2 * s₁) 2 0 b 1 + pairVec (2 * s₁) 2 0 b 2 +
              pairVec (2 * s₁) 2 0 b 3 + pairVec (2 * s₁) 2 0 b 4 +
              pairVec (2 * s₁) 2 0 b 5 + pairVec (2 * s₁) 2 0 b 6 = 2 := by
            have hsf : ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => 1 ≤ j.val ∧ j.val < 7),
                pairVec (2 * s₁) 2 0 b j = 2 := by
              rw [Finset.sum_eq_single b]
              · simp [pairVec, hb0.symm]
              · intro j hj hjb
                have hj1 := (Finset.mem_filter.mp hj).2.1
                have hj0 : j ≠ 0 := fun h => by subst h; dsimp at hj1; omega
                simp [pairVec, hj0, hjb]
              · intro hb
                exact (hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hb7'⟩)).elim
            rw [hset] at hsf
            simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
              Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hsf
            linarith
          rcases hs₁ with rfl | rfl <;> linarith
        · have h0z : pairVec (2 * s₁) 2 a b 0 = 0 := by
            have hb0 : (0 : Fin 8) ≠ b := fun h => by subst h; omega
            simp [pairVec, Ne.symm ha0, hb0]
          linarith
      fin_cases k <;> dsimp <;> linarith

private lemma phiE8_pos_half (v : Fin 8 → ℤ) (hv : phiE8 v ∈ R_half_E8) :
    (∀ k, 0 ≤ v k) ↔ phiE8 v 7 = 1 := by
  rw [mem_R_half_E8_iff] at hv
  rcases hv with ⟨hw_sgn, hw_prod⟩
  rcases phiE8_inv v with ⟨hi0, hi7, hi6, hi5, hi4, hi3, hi1, hi2⟩
  constructor
  · intro hpos
    have h0 := hpos 0
    rcases hw_sgn 7 with h7 | h7 <;> linarith
  · intro h7 k
    have hge : ∀ j : Fin 8, -1 ≤ phiE8 v j := fun j => by rcases hw_sgn j with h | h <;> omega
    have hle : ∀ j : Fin 8, phiE8 v j ≤ 1 := fun j => by rcases hw_sgn j with h | h <;> omega
    have h0 := hge 0; have h1 := hge 1; have h2 := hge 2; have h3 := hge 3
    have h4 := hge 4; have h5 := hge 5; have h6 := hge 6
    have h0u := hle 0
    have hnotall : ¬(phiE8 v 0 = -1 ∧ phiE8 v 1 = -1 ∧ phiE8 v 2 = -1 ∧ phiE8 v 3 = -1 ∧
        phiE8 v 4 = -1 ∧ phiE8 v 5 = -1 ∧ phiE8 v 6 = -1) := by
      rintro ⟨e0, e1, e2, e3, e4, e5, e6⟩
      rw [Fin.prod_univ_eight, e0, e1, e2, e3, e4, e5, e6, h7] at hw_prod
      norm_num at hw_prod
    have hsum_ge : -5 ≤ phiE8 v 0 + phiE8 v 1 + phiE8 v 2 + phiE8 v 3 +
        phiE8 v 4 + phiE8 v 5 + phiE8 v 6 := by
      by_contra hlt
      have heq_neg : ∀ j : Fin 8, j.val < 7 → phiE8 v j = -1 := by
        intro j hj
        rcases hw_sgn j with h | h
        · exact h
        · exfalso; fin_cases j <;> dsimp at h hj <;> linarith
      exact hnotall ⟨heq_neg 0 (by decide), heq_neg 1 (by decide), heq_neg 2 (by decide),
        heq_neg 3 (by decide), heq_neg 4 (by decide), heq_neg 5 (by decide), heq_neg 6 (by decide)⟩
    fin_cases k <;> dsimp <;> linarith

private def extE (k : ℕ) (_hk : k ≤ 8) (v : Fin k → ℤ) : Fin 8 → ℤ :=
  fun j => if h : j.val < k then v ⟨j.val, h⟩ else 0

private lemma extE_injective (k : ℕ) (hk : k ≤ 8) : Function.Injective (extE k hk) := by
  intro v₁ v₂ h
  funext i
  have := congrFun h ⟨i.val, by omega⟩
  simpa [extE, i.isLt] using this

private lemma extE_single (k : ℕ) (hk : k ≤ 8) (i : Fin k) :
    extE k hk (Pi.single i (1 : ℤ)) = Pi.single ⟨i.val, by omega⟩ (1 : ℤ) := by
  funext j; dsimp [extE]
  by_cases hj : j.val < k
  · simp only [hj, ↓reduceDIte]
    by_cases hji : (⟨j.val, hj⟩ : Fin k) = i
    · have hj_eq : j = ⟨i.val, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val hji)
      simp [hj_eq]
    · have hj_ne : j ≠ ⟨i.val, by omega⟩ :=
        fun h => hji (Fin.ext (by simpa using congrArg Fin.val h))
      simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hj_ne]
  · have hj_ne : j ≠ ⟨i.val, by omega⟩ := fun h => hj (by rw [h]; exact i.isLt)
    simp [hj, Pi.single_eq_of_ne hj_ne]

private lemma extE_simpleRefl (k : ℕ) (hk : k ≤ 8) (i : Fin k) (v : Fin k → ℤ) :
    extE k hk (simpleRefl (cartanE k) i v) =
      simpleRefl (cartanE 8) ⟨i.val, by omega⟩ (extE k hk v) := by
  funext j; dsimp [extE, simpleRefl]
  by_cases hj : j.val < k
  · simp only [hj, ↓reduceDIte]
    by_cases hji : (⟨j.val, hj⟩ : Fin k) = i
    · subst hji
      have hj_eq : (⟨j.val, by omega⟩ : Fin 8) = j := Fin.ext rfl
      simp only [hj_eq, Function.update_self]
      have hsum : ∑ x : Fin 8, cartanE 8 j x * extE k hk v x =
          ∑ y : Fin k, cartanE k ⟨j.val, hj⟩ y * v y := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 8))
          (fun x => x.val < k)]
        have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 8 => ¬x.val < k),
            cartanE 8 j x * extE k hk v x = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hnx := (Finset.mem_filter.mp hx).2
          simp [extE, hnx]
        rw [hz, add_zero]
        refine Finset.sum_bij (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin k))
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ he => Fin.ext (by simpa using congrArg Fin.val he))
          (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩)
          (fun x hx => ?_)
        have hxk := (Finset.mem_filter.mp hx).2
        dsimp [extE, cartanE, simplyLacedMatrix]
        simp only [hxk, ↓reduceDIte]
        have heq_iff : (j = x) ↔ ((⟨j.val, hj⟩ : Fin k) = ⟨x.val, hxk⟩) := by
          constructor <;> intro h <;> exact Fin.ext (by simpa using congrArg Fin.val h)
        simp only [heq_iff]
      change v ⟨j.val, hj⟩ - ∑ y, cartanE k ⟨j.val, hj⟩ y * v y =
        extE k hk v j - ∑ x, cartanE 8 j x * extE k hk v x
      rw [hsum]; simp [extE, hj]
    · have hj_ne : j ≠ ⟨i.val, by omega⟩ :=
        fun h => hji (Fin.ext (by simpa using congrArg Fin.val h))
      simp [extE, Function.update_of_ne hji, Function.update_of_ne hj_ne, hj]
  · have hj_ne : j ≠ ⟨i.val, by omega⟩ := fun h => hj (by rw [h]; exact i.isLt)
    simp [extE, hj, Function.update_of_ne hj_ne]

private lemma reach_E_common (k : ℕ) (hk6 : 6 ≤ k) (hk8 : k ≤ 8) :
    let φ := phiE8 ∘ extE k hk8
    (∀ (s : ℤ), s = -1 ∨ s = 1 → ∀ (a b : Fin 8), a.val < b.val → b.val < k - 1 →
      ∃ v, φ v = pairVec (2 * s) 2 a b ∧ IsMatRoot (cartanE k) v) ∧
    (∀ w ∈ R_half_E8, w 7 = 1 → (∀ j : Fin 8, k - 1 ≤ j.val → j.val < 7 → w j = -1) →
      ∃ v, φ v = w ∧ IsMatRoot (cartanE k) v) := by
  intro φ
  have hreach_refl : ∀ (i : Fin k) (w : Fin 8 → ℤ),
      (∃ v, φ v = w ∧ IsMatRoot (cartanE k) v) →
      ∃ v, φ v = reflE8 ⟨i.val, by omega⟩ w ∧ IsMatRoot (cartanE k) v := by
    intro i w ⟨v, hv, hr⟩
    refine ⟨simpleRefl (cartanE k) i v, ?_, IsMatRoot.refl i hr⟩
    dsimp [φ] at hv ⊢
    rw [extE_simpleRefl, phiE8_simpleRefl, hv]
  have hreach_swap : ∀ (j : Fin 8) (hj : j.val + 1 < k - 1) (w : Fin 8 → ℤ),
      (∃ v, φ v = w ∧ IsMatRoot (cartanE k) v) →
      ∃ v, φ v = swapCoord j (by omega) w ∧ IsMatRoot (cartanE k) v := by
    intro j hj w h
    have hi := hreach_refl ⟨j.val + 2, by omega⟩ w h
    obtain ⟨v, hv, hr⟩ := hi
    refine ⟨v, ?_, hr⟩
    rw [hv]; dsimp only [reflE8]
    have h0 : (⟨j.val + 2, by omega⟩ : Fin 8).val ≠ 0 := by dsimp; omega
    have h1 : (⟨j.val + 2, by omega⟩ : Fin 8).val ≠ 1 := by dsimp; omega
    simp only [h0, h1, ↓reduceIte]
    funext x; simp [swapCoord]
  have hreach_neg01 : ∀ (w : Fin 8 → ℤ),
      (∃ v, φ v = w ∧ IsMatRoot (cartanE k) v) →
      ∃ v, φ v = negSwap01 (by decide) w ∧ IsMatRoot (cartanE k) v := by
    intro w h
    obtain ⟨v, hv, hr⟩ := hreach_refl ⟨1, by omega⟩ w h
    refine ⟨v, ?_, hr⟩
    rw [hv]; dsimp [reflE8]
  have hswap_pair : ∀ (j : Fin 8) (hj : j.val + 1 < 8) (s₁ s₂ : ℤ) (a b : Fin 8),
      swapCoord j hj (pairVec s₁ s₂ a b) =
        pairVec s₁ s₂ (Equiv.swap j ⟨j.val + 1, hj⟩ a) (Equiv.swap j ⟨j.val + 1, hj⟩ b) := by
    intro j hj s₁ s₂ a b; funext x; dsimp [swapCoord, pairVec]
    simp only [Equiv.swap_apply_eq_iff]
  constructor
  · intro s hs
    have hbase : ∃ v, φ v = pairVec (2 * s) 2 0 1 ∧ IsMatRoot (cartanE k) v := by
      rcases hs with rfl | rfl
      · refine ⟨Pi.single ⟨2, by omega⟩ 1, ?_, IsMatRoot.simple _⟩
        dsimp [φ]; rw [extE_single]
        funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine ⟨Pi.single ⟨1, by omega⟩ 1, ?_, IsMatRoot.simple _⟩
        dsimp [φ]; rw [extE_single]
        funext x; fin_cases x <;> simp [phiE8, pairVec]
    have hmove_b : ∀ (b : Fin 8), 1 ≤ b.val → b.val < k - 1 →
        ∃ v, φ v = pairVec (2 * s) 2 0 b ∧ IsMatRoot (cartanE k) v := by
      intro b hb1 hbk
      have haux : ∀ d : ℕ, 1 ≤ d → (hd : d < k - 1) →
          ∃ v, φ v = pairVec (2 * s) 2 0 ⟨d, by omega⟩ ∧ IsMatRoot (cartanE k) v := by
        intro d
        induction d with
        | zero => intro h1; omega
        | succ d ih =>
            intro hd1 hdk
            by_cases hd0 : d = 0
            · subst d; exact hbase
            · obtain ⟨v, hv, hr⟩ := ih (by omega) (by omega)
              obtain ⟨v', hv', hr'⟩ := hreach_swap ⟨d, by omega⟩ hdk _ ⟨v, hv, hr⟩
              refine ⟨v', ?_, hr'⟩
              rw [hv', hswap_pair]
              have h01 : (0 : Fin 8) ≠ ⟨d, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have h02 : (0 : Fin 8) ≠ ⟨d + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
      exact haux b.val hb1 hbk
    intro a b hab hbk
    have haux : ∀ d : ℕ, (hdb : d < b.val) →
        ∃ v, φ v = pairVec (2 * s) 2 ⟨d, by have := b.isLt; omega⟩ b ∧ IsMatRoot (cartanE k) v := by
      intro d
      induction d with
      | zero => intro _; exact hmove_b b (by omega) hbk
      | succ d ih =>
          intro hdb
          obtain ⟨v, hv, hr⟩ := ih (by omega)
          obtain ⟨v', hv', hr'⟩ :=
            hreach_swap ⟨d, by have := b.isLt; omega⟩ (by dsimp; omega) _ ⟨v, hv, hr⟩
          refine ⟨v', ?_, hr'⟩
          rw [hv', hswap_pair]
          have hb1 : b ≠ ⟨d, by have := b.isLt; omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hb2 : b ≠ ⟨d + 1, by have := b.isLt; omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
    exact haux a.val hab
  · -- Spinor reachability by strong induction on number of `+1`s in `{0 .. k-2}`
    let m := k - 1
    have hm5 : 5 ≤ m := by dsimp [m]; omega
    have hm7 : m ≤ 7 := by dsimp [m]; omega
    let hpos_count : (Fin 8 → ℤ) → ℕ :=
      fun w => (Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w j = 1)).card
    -- Helper: bubble any index p (with lo <= p < m) down to lo using swapCoord on [lo, m-1]
    have hbubble : ∀ (lo : ℕ) (p : Fin 8), (hlo : lo ≤ p.val) → (hpm : p.val < m) →
        ∀ w : Fin 8 → ℤ,
        ∃ w' : Fin 8 → ℤ,
          (w' ∈ R_half_E8 ↔ w ∈ R_half_E8) ∧
          (w' 7 = w 7) ∧
          (∀ j : Fin 8, j.val < lo ∨ m ≤ j.val → w' j = w j) ∧
          w' ⟨lo, by omega⟩ = w p ∧
          hpos_count w' = hpos_count w ∧
          ((∃ v, φ v = w' ∧ IsMatRoot (cartanE k) v) →
            ∃ v, φ v = w ∧ IsMatRoot (cartanE k) v) := by
      intro lo p hlo hpm
      have haux : ∀ d : ℕ, ∀ q : Fin 8, lo ≤ q.val → q.val < m → q.val - lo = d →
          ∀ w : Fin 8 → ℤ,
          ∃ w' : Fin 8 → ℤ,
            (w' ∈ R_half_E8 ↔ w ∈ R_half_E8) ∧
            (w' 7 = w 7) ∧
            (∀ j : Fin 8, j.val < lo ∨ m ≤ j.val → w' j = w j) ∧
            w' ⟨lo, by omega⟩ = w q ∧
            hpos_count w' = hpos_count w ∧
            ((∃ v, φ v = w' ∧ IsMatRoot (cartanE k) v) →
              ∃ v, φ v = w ∧ IsMatRoot (cartanE k) v) := by
        intro d
        induction d with
        | zero =>
            intro q hloq _ hd w
            have hq : q = ⟨lo, by omega⟩ := Fin.ext (by dsimp; omega)
            exact ⟨w, Iff.rfl, rfl, fun _ _ => rfl, by rw [hq], rfl, id⟩
        | succ d ih =>
            intro q hloq hqm hd w
            let j : Fin 8 := ⟨q.val - 1, by omega⟩
            have hj : j.val + 1 < k - 1 := by dsimp [j]; omega
            let w1 := swapCoord j (by omega) w
            have hq_eq : (⟨j.val + 1, by omega⟩ : Fin 8) = q := Fin.ext (by dsimp [j]; omega)
            have hw1_j : w1 j = w q := by
              dsimp [w1, swapCoord]; rw [hq_eq, Equiv.swap_apply_left]
            have hw1_R : w1 ∈ R_half_E8 ↔ w ∈ R_half_E8 := by
              simp only [mem_R_half_E8_iff, w1, swapCoord]
              rw [Equiv.prod_comp (Equiv.swap j ⟨j.val + 1, by omega⟩) w]
              constructor
              · rintro ⟨hs, hp⟩; refine ⟨fun x => ?_, hp⟩
                have := hs (Equiv.swap j ⟨j.val + 1, by omega⟩ x)
                simpa using this
              · rintro ⟨hs, hp⟩; exact ⟨fun x => hs _, hp⟩
            have hw1_fix : ∀ x : Fin 8, x.val < lo ∨ m ≤ x.val → w1 x = w x := by
              intro x hx; dsimp [w1, swapCoord]
              have hx1 : x ≠ j := fun h => by subst h; dsimp [j] at hx; omega
              have hx2 : x ≠ ⟨j.val + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp [j] at this; omega
              rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
            have hw1_7 : w1 7 = w 7 := hw1_fix 7 (Or.inr (by dsimp; omega))
            have hw1_cnt : hpos_count w1 = hpos_count w := by
              have hj8 : j.val + 1 < 8 := by dsimp [j]; omega
              change (Finset.univ.filter (fun x : Fin 8 => x.val < m ∧ w1 x = 1)).card =
                (Finset.univ.filter (fun x : Fin 8 => x.val < m ∧ w x = 1)).card
              refine Finset.card_bij
                (fun x _ => Equiv.swap j ⟨j.val + 1, hj8⟩ x)
                (fun x hx => ?_)
                (fun x₁ _ x₂ _ h => (Equiv.swap _ _).injective h)
                (fun y hy => ⟨Equiv.swap j ⟨j.val + 1, hj8⟩ y, ?_, by simp⟩)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                refine ⟨?_, hx.2⟩
                by_cases hxj : x = j
                · rw [hxj, Equiv.swap_apply_left]; dsimp [j]; omega
                · by_cases hxq : x = ⟨j.val + 1, hj8⟩
                  · rw [hxq, Equiv.swap_apply_right]; dsimp [j]; omega
                  · rw [Equiv.swap_apply_of_ne_of_ne hxj hxq]; exact hx.1
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                refine ⟨?_, by simp [w1, swapCoord, hy.2]⟩
                by_cases hyj : y = j
                · rw [hyj, Equiv.swap_apply_left]; dsimp [j]; omega
                · by_cases hyq : y = ⟨j.val + 1, hj8⟩
                  · rw [hyq, Equiv.swap_apply_right]; dsimp [j]; omega
                  · rw [Equiv.swap_apply_of_ne_of_ne hyj hyq]; exact hy.1
            obtain ⟨w', hR', h7', hfix', hlo', hcnt', hback'⟩ :=
              ih j (by dsimp [j]; omega) (by dsimp [j]; omega) (by dsimp [j]; omega) w1
            refine ⟨w', hR'.trans hw1_R, h7'.trans hw1_7,
              fun x hx => (hfix' x hx).trans (hw1_fix x hx),
              hlo'.trans hw1_j, hcnt'.trans hw1_cnt, fun h => ?_⟩
            have h1 := hback' h
            have h2 := hreach_swap j hj w1 h1
            have hinv_sw : swapCoord j (by omega) w1 = w := by
              funext x; simp [w1, swapCoord]
            rw [hinv_sw] at h2; exact h2
      exact haux (p.val - lo) p hlo hpm rfl
    -- Strong induction on c = hpos_count w
    have hind : ∀ c : ℕ, ∀ w ∈ R_half_E8, w 7 = 1 →
        (∀ j : Fin 8, m ≤ j.val → j.val < 7 → w j = -1) →
        hpos_count w = c →
        ∃ v, φ v = w ∧ IsMatRoot (cartanE k) v := by
      intro c
      induction c using Nat.strong_induction_on with
      | _ c ih =>
          intro w hw h7 htail hc
          dsimp only [hpos_count] at hc
          rw [mem_R_half_E8_iff] at hw
          rcases hw with ⟨hw_sgn, hw_prod⟩
          -- Prove c is odd (hence c >= 1)
          have hc_odd : c % 2 = 1 := by
            have hneg_card : (Finset.univ.filter (fun j : Fin 8 => w j = -1)).card = 7 - c := by
              have hdisj : Disjoint
                  (Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w j = 1))
                  (Finset.univ.filter (fun j : Fin 8 => w j = -1)) :=
                Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
              have hunion :
                  (Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w j = 1)) ∪
                  (Finset.univ.filter (fun j : Fin 8 => w j = -1)) =
                  (Finset.univ.erase (7 : Fin 8)) := by
                ext j
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase, and_true]
                constructor
                · rintro (⟨hj, _⟩ | hwj)
                  · intro he; subst he; dsimp at hj; omega
                  · intro he; subst he; omega
                · intro hne7
                  have hj7 : j.val < 7 := by
                    have : j.val ≠ 7 := fun h => hne7 (Fin.ext h); omega
                  by_cases hjm : j.val < m
                  · rcases hw_sgn j with h | h
                    · exact Or.inr h
                    · exact Or.inl ⟨hjm, h⟩
                  · exact Or.inr (htail j (by omega) hj7)
              have hcard := congrArg Finset.card hunion
              rw [Finset.card_union_of_disjoint hdisj, hc,
                Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin] at hcard
              omega
            have hpeq : ∏ j : Fin 8, w j = (-1 : ℤ) ^ (7 - c) := by
              rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin 8))
                (fun j => w j = -1)]
              have hp1 : ∏ j ∈ Finset.univ.filter (fun j : Fin 8 => w j = -1), w j =
                  (-1 : ℤ) ^ (7 - c) := by
                rw [← hneg_card, ← Finset.prod_const]
                exact Finset.prod_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
              have hp2 : ∏ j ∈ Finset.univ.filter (fun j : Fin 8 => ¬w j = -1), w j = 1 := by
                refine Finset.prod_eq_one fun j hj => ?_
                rcases hw_sgn j with h | h
                · exact absurd h (Finset.mem_filter.mp hj).2
                · exact h
              rw [hp1, hp2, mul_one]
            rw [hw_prod] at hpeq
            by_contra hev
            have h7c_odd : 7 - c = 2 * ((7 - c) / 2) + 1 := by
              have hcle : c ≤ 7 := by
                have := Finset.card_le_card (Finset.filter_subset
                  (fun j : Fin 8 => j.val < m ∧ w j = 1) Finset.univ)
                have h7not :
                    (7 : Fin 8) ∉ Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w j = 1) := by
                  simp; omega
                have hsub : Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w j = 1) ⊆
                    Finset.univ.erase (7 : Fin 8) := by
                  intro x hx
                  exact Finset.mem_erase.mpr ⟨fun h => h7not (h ▸ hx), Finset.mem_univ _⟩
                have := Finset.card_le_card hsub
                simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin] at this
                omega
              omega
            rw [h7c_odd, pow_succ, pow_mul] at hpeq
            norm_num at hpeq
          have hw_mem : w ∈ R_half_E8 := mem_R_half_E8_iff.mpr ⟨hw_sgn, hw_prod⟩
          by_cases hc1 : c = 1
          · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hc.trans hc1)
            have hpmem : p ∈ Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w j = 1) := by
              rw [hp]; simp
            obtain ⟨hpm, hwp⟩ := (Finset.mem_filter.mp hpmem).2
            obtain ⟨w', hR', h7', hfix', h0', hcnt', hback'⟩ := hbubble 0 p (by omega) hpm w
            apply hback'
            have hw'_eq : w' = alpha0E8 := by
              have hw'R := hR'.mpr hw_mem
              rw [mem_R_half_E8_iff] at hw'R
              have hw'0 : w' 0 = 1 := h0'.trans hwp
              have h0mem :
                  (0 : Fin 8) ∈ Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w' j = 1) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hw'0⟩
              have hsing : Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w' j = 1) = {0} :=
                Finset.eq_singleton_iff_unique_mem.mpr ⟨h0mem, fun x hx => by
                  have hc1' :
                      (Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w' j = 1)).card = 1 :=
                    hcnt'.trans (hc.trans hc1)
                  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1'
                  rw [hq, Finset.mem_singleton] at h0mem hx
                  exact hx.trans h0mem.symm⟩
              funext j; dsimp [alpha0E8]
              by_cases hj0 : j.val = 0
              · have hj : j = 0 := Fin.ext hj0; subst hj; simp [hw'0]
              · by_cases hj7 : j.val = 7
                · have hj : j = 7 := Fin.ext hj7; subst hj; simp [h7', h7]
                · simp only [hj0, hj7, or_self, ↓reduceIte]
                  by_cases hjm : j.val < m
                  · rcases hw'R.1 j with h | h
                    · exact h
                    · exfalso
                      have hjm' : j ∈ Finset.univ.filter (fun x : Fin 8 => x.val < m ∧ w' x = 1) :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm, h⟩
                      rw [hsing, Finset.mem_singleton] at hjm'
                      exact hj0 (congrArg Fin.val hjm')
                  · rw [hfix' j (Or.inr (by omega))]
                    exact htail j (by omega) (by omega)
            rw [hw'_eq]
            refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_, IsMatRoot.simple _⟩
            dsimp [φ]; rw [extE_single]
            funext x; fin_cases x <;> simp [phiE8, alpha0E8]
          · have hc3 : 3 ≤ c := by omega
            -- Pick p < m with w p = 1, bubble to 0
            have hne1 : (Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w j = 1)).Nonempty :=
              Finset.card_pos.mp (by omega)
            obtain ⟨p, hp⟩ := hne1
            obtain ⟨hpm, hwp⟩ := (Finset.mem_filter.mp hp).2
            obtain ⟨w1, hR1, h71, hfix1, h01, hcnt1, hback1⟩ := hbubble 0 p (by omega) hpm w
            apply hback1
            -- Now w1 0 = 1 and hpos_count w1 = c >= 3, so pick q in {1..m-1} with w1 q = 1
            have hne2 :
                ((Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w1 j = 1)).erase
                  0).Nonempty := by
              apply Finset.card_pos.mp
              have h0m : (0 : Fin 8) ∈ Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w1 j = 1) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, h01.trans hwp⟩
              dsimp only [hpos_count] at hcnt1
              rw [Finset.card_erase_of_mem h0m, hcnt1, hc]; omega
            obtain ⟨q, hq⟩ := hne2
            obtain ⟨hqne0, hqm_mem⟩ := Finset.mem_erase.mp hq
            obtain ⟨hqm, hw1q⟩ := (Finset.mem_filter.mp hqm_mem).2
            have hq1 : 1 ≤ q.val := by
              have : q.val ≠ 0 := fun h => hqne0 (Fin.ext h); omega
            obtain ⟨w2, hR2, h72, hfix2, h12, hcnt2, hback2⟩ := hbubble 1 q hq1 hqm w1
            apply hback2
            -- Now w2 0 = 1 and w2 1 = 1! Apply negSwap01 to flip both to -1, reducing count by 2!
            let w3 := negSwap01 (by decide) w2
            have hw2_0 : w2 0 = 1 := (hfix2 0 (Or.inl (by decide))).trans (h01.trans hwp)
            have hw2_1 : w2 1 = 1 := h12.trans hw1q
            have hw2_R : w2 ∈ R_half_E8 := hR2.mpr (hR1.mpr hw_mem)
            have hw3_R : w3 ∈ R_half_E8 := by
              rw [mem_R_half_E8_iff] at hw2_R ⊢
              constructor
              · intro x; dsimp [w3, negSwap01]
                split_ifs
                · rcases hw2_R.1 1 with h | h <;> simp [h]
                · rcases hw2_R.1 0 with h | h <;> simp [h]
                · exact hw2_R.1 x
              · rw [Fin.prod_univ_eight] at hw2_R ⊢
                dsimp [w3, negSwap01]; linarith [hw2_R.2]
            have hw3_7 : w3 7 = 1 := by
              change w2 7 = 1; exact (h72.trans h71).trans h7
            have hw3_tail : ∀ j : Fin 8, m ≤ j.val → j.val < 7 → w3 j = -1 := by
              intro j hjm hj7
              have hj0 : j.val ≠ 0 := by omega
              have hj1 : j.val ≠ 1 := by omega
              have : w3 j = w2 j := by simp [w3, negSwap01, hj0, hj1]
              rw [this, hfix2 j (Or.inr hjm), hfix1 j (Or.inr hjm)]
              exact htail j hjm hj7
            have hw3_cnt : hpos_count w3 = c - 2 := by
              have hset : Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w3 j = 1) =
                  ((Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w2 j = 1)).erase 0).erase
                    1 := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                  w3, negSwap01]
                by_cases hj0 : j.val = 0
                · have hj : j = 0 := Fin.ext hj0; subst hj; simp [hw2_1]
                · by_cases hj1 : j.val = 1
                  · have hj : j = 1 := Fin.ext hj1; subst hj; simp [hw2_0]
                  · have hne0 : j ≠ 0 := fun h => hj0 (congrArg Fin.val h)
                    have hne1 : j ≠ 1 := fun h => hj1 (congrArg Fin.val h)
                    simp [hj0, hj1, hne0, hne1]
              have h0m : (0 : Fin 8) ∈ Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w2 j = 1) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hw2_0⟩
              have h1m : (1 : Fin 8) ∈
                  (Finset.univ.filter (fun j : Fin 8 => j.val < m ∧ w2 j = 1)).erase 0 :=
                Finset.mem_erase.mpr ⟨by decide,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hw2_1⟩⟩
              dsimp only [hpos_count] at hcnt1 hcnt2 ⊢
              rw [hset, Finset.card_erase_of_mem h1m, Finset.card_erase_of_mem h0m,
                hcnt2, hcnt1, hc]
              omega
            have hreach3 := ih (c - 2) (by omega) w3 hw3_R hw3_7 hw3_tail hw3_cnt
            have hreach2 := hreach_neg01 w3 hreach3
            have hinv01 : negSwap01 (by decide) w3 = w2 := by
              funext x; fin_cases x <;> simp [w3, negSwap01]
            rw [hinv01] at hreach2
            exact hreach2
    exact fun w hw h7 htail => hind (hpos_count w) w hw h7 htail rfl

private lemma card_half_filter (m : ℕ) (hm4 : 4 ≤ m) (hm6 : m ≤ 6) :
    (R_half_E8.filter (fun w => w 7 = 1 ∧ ∀ j : Fin 8, m + 1 ≤ j.val → j.val < 7 → w j = -1)).card
      = 2 ^ m := by
  let dom : Finset (Fin m → ℤ) := Fintype.piFinset (fun _ : Fin m => signsE8)
  let mk : (Fin m → ℤ) → (Fin 8 → ℤ) := fun f k =>
    if k.val = 0 then
      (if (7 - (m + 1)) % 2 = 0 then 1 else -1) * ∏ j : Fin m, f j
    else if h : k.val - 1 < m then f ⟨k.val - 1, h⟩
    else if k.val = 7 then 1
    else -1
  have hcard_dom : dom.card = 2 ^ m := by
    simp [dom, Fintype.card_piFinset, signsE8]
  rw [← hcard_dom]
  refine Finset.card_bij (fun w _ => fun j : Fin m => w ⟨j.val + 1, by omega⟩)
    (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_) (fun f hf => ?_)
  · simp only [Finset.mem_filter, mem_R_half_E8_iff] at hw
    simp only [dom, Fintype.mem_piFinset, signsE8, Finset.mem_insert, Finset.mem_singleton]
    intro j; exact hw.1.1 _
  · simp only [Finset.mem_filter, mem_R_half_E8_iff] at hw₁ hw₂
    have hrest : ∀ k : Fin 8, 1 ≤ k.val → w₁ k = w₂ k := by
      intro k hk
      by_cases hkm : k.val - 1 < m
      · have := congrFun heq ⟨k.val - 1, hkm⟩
        have hkeq : (⟨k.val - 1 + 1, by omega⟩ : Fin 8) = k := Fin.ext (by dsimp; omega)
        simpa [hkeq] using this
      · by_cases hk7 : k.val = 7
        · have hk' : k = 7 := Fin.ext hk7; subst hk'; exact hw₁.2.1.trans hw₂.2.1.symm
        · exact (hw₁.2.2 k (by omega) (by omega)).trans (hw₂.2.2 k (by omega) (by omega)).symm
    have h0 : w₁ 0 = w₂ 0 := by
      have hp1 := hw₁.1.2; have hp2 := hw₂.1.2
      rw [Fin.prod_univ_eight] at hp1 hp2
      rw [hrest 1 (by decide), hrest 2 (by decide), hrest 3 (by decide), hrest 4 (by decide),
        hrest 5 (by decide), hrest 6 (by decide), hrest 7 (by decide)] at hp1
      have hnz : w₂ 1 * w₂ 2 * w₂ 3 * w₂ 4 * w₂ 5 * w₂ 6 * w₂ 7 ≠ 0 := by
        have hj : ∀ j : Fin 8, w₂ j ≠ 0 := fun j => by rcases hw₂.1.1 j with h | h <;> omega
        simp [hj]
      have hmul : w₁ 0 * (w₂ 1 * w₂ 2 * w₂ 3 * w₂ 4 * w₂ 5 * w₂ 6 * w₂ 7) =
          w₂ 0 * (w₂ 1 * w₂ 2 * w₂ 3 * w₂ 4 * w₂ 5 * w₂ 6 * w₂ 7) := by
        linarith
      exact mul_right_cancel₀ hnz hmul
    funext k
    by_cases hk0 : k.val = 0
    · have hk' : k = 0 := Fin.ext hk0; subst hk'; exact h0
    · exact hrest k (by omega)
  · simp only [dom, Fintype.mem_piFinset, signsE8, Finset.mem_insert, Finset.mem_singleton] at hf
    refine ⟨mk f, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_R_half_E8_iff]
      have hprod_f : (∏ j : Fin m, f j) = -1 ∨ (∏ j : Fin m, f j) = 1 := by
        have hsq : (∏ j : Fin m, f j) ^ 2 = 1 := by
          rw [← Finset.prod_pow]
          refine Finset.prod_eq_one fun j _ => ?_
          rcases hf j with h | h <;> simp [h]
        have : (∏ j : Fin m, f j - 1) * (∏ j : Fin m, f j + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro k; dsimp [mk]
        by_cases h0 : k.val = 0
        · simp only [h0, ↓reduceIte]
          rcases hprod_f with hp | hp <;> split_ifs <;> simp [hp]
        · by_cases h1 : k.val - 1 < m
          · simp only [h0, ↓reduceIte, h1, ↓reduceDIte]; exact hf _
          · by_cases h7 : k.val = 7
            · rw [if_neg h0, dif_neg h1, if_pos h7]; right; rfl
            · rw [if_neg h0, dif_neg h1, if_neg h7]; left; rfl
      · have hprod_all : ∏ k : Fin 8, mk f k =
            (mk f 0) * ((∏ j : Fin m, f j) * (if (7 - (m + 1)) % 2 = 0 then 1 else -1)) := by
          have hm_cases : m = 4 ∨ m = 5 ∨ m = 6 := by omega
          rcases hm_cases with rfl | rfl | rfl
          · rw [Fin.prod_univ_eight, Fin.prod_univ_four]; simp [mk]; ring
          · rw [Fin.prod_univ_eight, Fin.prod_univ_five]; simp [mk]; ring
          · rw [Fin.prod_univ_eight, Fin.prod_univ_six]; simp [mk]; ring
        rw [hprod_all]
        have hmk0 : mk f 0 = (if (7 - (m + 1)) % 2 = 0 then 1 else -1) * ∏ j : Fin m, f j := by
          simp [mk]
        rw [hmk0]
        rcases hprod_f with hp | hp <;> split_ifs <;> simp [hp]
      · dsimp [mk]; simp [show ¬(7 - 1 < m) by omega]
      · intro j hjm hj7
        have h0 : j.val ≠ 0 := by omega
        have h1 : ¬(j.val - 1 < m) := by omega
        have h7 : j.val ≠ 7 := by omega
        simp only [mk, h0, ↓reduceIte, h1, ↓reduceDIte, h7]
    · funext j; dsimp [mk]
      simp [j.isLt]

private lemma card_int_pos_lt (k : ℕ) (hk : k ≤ 8) :
    ((signsE8 ×ˢ (ltPairs8.filter (fun p => p.2.val < k))).image
      (fun p => pairVec (2 * p.1) 2 p.2.1 p.2.2)).card = k * (k - 1) := by
  have hinj : Set.InjOn (fun p : ℤ × (Fin 8 × Fin 8) => pairVec (2 * p.1) 2 p.2.1 p.2.2)
      ((signsE8 ×ˢ (ltPairs8.filter (fun p => p.2.val < k))) : Finset (ℤ × (Fin 8 × Fin 8))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, signsE8, ltPairs8,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp₁ hp₂
    have hne1 : p₁.2.1 ≠ p₁.2.2 := fun h => by have := congrArg Fin.val h; omega
    have hnz1 : p₁.1 ≠ 0 := by rcases hp₁.1 with h | h <;> omega
    have ha1 : p₁.2.1 = p₂.2.1 ∨ p₁.2.1 = p₂.2.2 := by
      by_contra h; push Not at h
      have := congrFun heq p₁.2.1; simp [pairVec, h.1, h.2] at this; exact hnz1 this
    have hb1 : p₁.2.2 = p₂.2.1 ∨ p₁.2.2 = p₂.2.2 := by
      by_contra h; push Not at h
      have := congrFun heq p₁.2.2; simp [pairVec, hne1.symm, h.1, h.2] at this
    have hpa : p₁.2.1 = p₂.2.1 ∧ p₁.2.2 = p₂.2.2 := by
      rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne1
      · exact ⟨h1, h2⟩
      · exfalso; have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; omega
      · exact absurd (h1.trans h2.symm) hne1
    have hs : p₁.1 = p₂.1 := by
      have h := congrFun heq p₁.2.1
      simp only [pairVec, hpa.1, ↓reduceIte] at h
      omega
    exact Prod.ext hs (Prod.ext hpa.1 hpa.2)
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, show signsE8.card = 2 by decide]
  have hlt_card : (ltPairs8.filter (fun p => p.2.val < k)).card = k * (k - 1) / 2 := by
    rw [← card_pairs_lt k]
    refine Finset.card_bij
      (fun p hp => (⟨p.1.val, by
        simp only [ltPairs8, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩,
        ⟨p.2.val, by
        simp only [ltPairs8, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2⟩))
      (fun p hp => by
        simp only [ltPairs8, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1)
      (fun p₁ _ p₂ _ he => by
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq] at he
        exact Prod.ext (Fin.ext he.1) (Fin.ext he.2))
      (fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨(⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, q.2.isLt⟩, rfl⟩)
  rw [hlt_card]
  have h2 : k * (k - 1) % 2 = 0 := by
    cases k with
    | zero => simp
    | succ r =>
        have : (r + 1) * r = r * (r + 1) := mul_comm _ _
        simpa [this] using Nat.even_iff.mp (Nat.even_mul_succ_self r)
  omega

private lemma disj_int_half_E8 (A B : Finset (Fin 8 → ℤ))
    (hA : A ⊆ R_int_E8) (hB : B ⊆ R_half_E8) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro w hwA hwB
  have h1 := hA hwA
  have h2 := mem_R_half_E8_iff.mp (hB hwB)
  simp only [R_int_E8, Finset.mem_image, Finset.mem_product, signsE8, ltPairs8,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  rcases h1 with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨_, hs₂⟩, hab⟩, rfl⟩
  dsimp only at hs₂ hab
  have hwb := h2.1 b
  have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  simp only [pairVec, hne.symm, ↓reduceIte] at hwb
  rcases hs₂ with rfl | rfl <;> omega

lemma matPosRoots_cartanE6 :
    (matPosRoots (cartanE 6)).Finite ∧ (matPosRoots (cartanE 6)).ncard = 36 := by
  let φ := phiE8 ∘ extE 6 (by decide)
  have hφ : Function.Injective φ := phiE8_injective.comp (extE_injective 6 (by decide))
  let S_int : Finset (Fin 8 → ℤ) :=
    (signsE8 ×ˢ (ltPairs8.filter (fun p => p.2.val < 5))).image
      (fun p => pairVec (2 * p.1) 2 p.2.1 p.2.2)
  let S_half : Finset (Fin 8 → ℤ) :=
    R_half_E8.filter (fun w => w 7 = 1 ∧ ∀ j : Fin 8, 5 ≤ j.val → j.val < 7 → w j = -1)
  let S := S_int ∪ S_half
  have hS_disj : Disjoint S_int S_half := by
    refine disj_int_half_E8 S_int S_half ?_ (Finset.filter_subset _ _)
    intro w hw
    simp only [S_int, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hw
    rcases hw with ⟨⟨s, a, b⟩, ⟨hs, hlt, _⟩, rfl⟩
    exact Finset.mem_image.mpr ⟨((s, 1), (a, b)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hs, by simp [signsE8]⟩, hlt⟩, rfl⟩
  have hS_card : S.card = 36 := by
    rw [Finset.card_union_of_disjoint hS_disj, card_int_pos_lt 5 (by decide),
      card_half_filter 4 (by decide) (by decide)]
    norm_num
  obtain ⟨hreach_int, hreach_half⟩ := reach_E_common 6 (by decide) (by decide)
  have hmain := matPosRoots_of_embed (cartanE 6) φ hφ R_E8 S
    (by
      intro i; dsimp [φ]; rw [extE_single]
      fin_cases i <;> dsimp
      · refine Finset.mem_union_right _ (mem_R_half_E8_iff.mpr ?_)
        have heq : phiE8 (Pi.single 0 1) = alpha0E8 := by
          funext x; fin_cases x <;> simp [phiE8, alpha0E8]
        rw [heq]; exact ⟨alpha0E8_cases, prod_alpha0E8⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((1, 1), (0, 1)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (0, 1)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (1, 2)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (2, 3)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (3, 4)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec])
    (by
      intro i v hv
      dsimp [φ] at hv ⊢
      rw [extE_simpleRefl, phiE8_simpleRefl]
      exact reflE8_mem_R_E8 _ hv)
    (by
      intro v hv hpos _
      have hpos8 : ∀ j : Fin 8, 0 ≤ extE 6 (by decide) v j := by
        intro j; dsimp [extE]; split_ifs; exact hpos _; exact le_refl 0
      have hv6 : extE 6 (by decide) v 6 = 0 := by simp [extE]
      have hv7 : extE 6 (by decide) v 7 = 0 := by simp [extE]
      have hinv := phiE8_inv (extE 6 (by decide) v)
      rw [hv6, hv7] at hinv
      simp only [R_E8, S, Finset.mem_union] at hv ⊢
      rcases hv with hint | hhalf
      · left
        simp only [R_int_E8, Finset.mem_image, Finset.mem_product, signsE8, ltPairs8,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hint
        rcases hint with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨hs₁, hs₂⟩, hab⟩, heq⟩
        dsimp only at hs₁ hs₂ hab heq
        have hs2 : s₂ = 1 := (phiE8_pos_int _ s₁ s₂ a b hab hs₁ hs₂ heq.symm).mp hpos8
        subst s₂
        have hb5 : b.val < 5 := by
          have hw67 : φ v 6 + φ v 7 = 0 := by dsimp [φ]; omega
          have hw567 : φ v 5 + φ v 6 + 2 * φ v 7 = 0 := by dsimp [φ]; omega
          rw [← heq] at hw67 hw567
          fin_cases b <;> dsimp at hab hw67 hw567 ⊢
          · omega
          · omega
          · omega
          · omega
          · omega
          · have ha5 : (5 : Fin 8) ≠ a := fun h => by subst h; omega
            have ha6 : (6 : Fin 8) ≠ a := fun h => by subst h; omega
            have ha7 : (7 : Fin 8) ≠ a := fun h => by subst h; omega
            simp [pairVec, ha5, ha6, ha7] at hw567
          · have ha6 : (6 : Fin 8) ≠ a := fun h => by subst h; omega
            have ha7 : (7 : Fin 8) ≠ a := fun h => by subst h; omega
            simp [pairVec, ha6, ha7] at hw67
          · fin_cases a <;> simp [pairVec] at hw67 hw567 <;> rcases hs₁ with rfl | rfl <;> omega
        refine Finset.mem_image.mpr ⟨(s₁, (a, b)), ?_, heq⟩
        exact Finset.mem_product.mpr ⟨by simp [signsE8, hs₁],
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, hb5⟩⟩
      · right
        have h7 : φ v 7 = 1 := (phiE8_pos_half _ hhalf).mp hpos8
        refine Finset.mem_filter.mpr ⟨hhalf, h7, fun j hj5 hj7 => ?_⟩
        have hw67 : φ v 6 + φ v 7 = 0 := by dsimp [φ]; omega
        have hw567 : φ v 5 + φ v 6 + 2 * φ v 7 = 0 := by dsimp [φ]; omega
        have hj : j = 5 ∨ j = 6 := by fin_cases j <;> simp_all
        rcases hj with rfl | rfl <;> omega)
    (by
      intro w hw
      simp only [S, Finset.mem_union] at hw
      rcases hw with hint | hhalf
      · simp only [S_int, Finset.mem_image, Finset.mem_product, signsE8, ltPairs8,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hint
        rcases hint with ⟨⟨s, a, b⟩, ⟨hs, hab, hb5⟩, rfl⟩
        dsimp only at hs hab hb5
        obtain ⟨v, hvw, hvr⟩ := hreach_int s hs a b hab hb5
        change φ v = _ at hvw
        have hpos8 : ∀ j : Fin 8, 0 ≤ extE 6 (by decide) v j :=
          (phiE8_pos_int _ s 1 a b hab hs (Or.inr rfl) hvw).mpr rfl
        refine ⟨v, hvw, hvr, fun k => by simpa [extE, k.isLt] using hpos8 ⟨k.val, by omega⟩, ?_⟩
        intro h0; subst v
        have hphi0 : φ 0 = 0 := by funext x; fin_cases x <;> simp [φ, phiE8, extE]
        rw [hphi0] at hvw
        have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
        have := congrFun hvw b; simp [pairVec, hne.symm] at this
      · obtain ⟨hwR, hw7, htail⟩ := Finset.mem_filter.mp hhalf
        obtain ⟨v, hvw, hvr⟩ := hreach_half w hwR hw7 htail
        have hvw' : phiE8 (extE 6 (by decide) v) = w := hvw
        have hpos8 : ∀ j : Fin 8, 0 ≤ extE 6 (by decide) v j :=
          (phiE8_pos_half _ (hvw'.symm ▸ hwR)).mpr (hvw'.symm ▸ hw7)
        refine ⟨v, hvw', hvr, fun k => by simpa [extE, k.isLt] using hpos8 ⟨k.val, by omega⟩, ?_⟩
        intro h0; subst v
        have hphi0 : phiE8 (extE 6 (by decide) 0) = 0 := by
          funext x; fin_cases x <;> simp [phiE8, extE]
        rw [hphi0] at hvw'
        have := congrFun hvw' 7; simp [hw7] at this)
  rw [hS_card] at hmain
  exact hmain

lemma matPosRoots_cartanE7 :
    (matPosRoots (cartanE 7)).Finite ∧ (matPosRoots (cartanE 7)).ncard = 63 := by
  let φ := phiE8 ∘ extE 7 (by decide)
  have hφ : Function.Injective φ := phiE8_injective.comp (extE_injective 7 (by decide))
  let w67 : Fin 8 → ℤ := pairVec (-2) 2 6 7
  let S_int0 : Finset (Fin 8 → ℤ) :=
    (signsE8 ×ˢ (ltPairs8.filter (fun p => p.2.val < 6))).image
      (fun p => pairVec (2 * p.1) 2 p.2.1 p.2.2)
  let S_int : Finset (Fin 8 → ℤ) := insert w67 S_int0
  let S_half : Finset (Fin 8 → ℤ) :=
    R_half_E8.filter (fun w => w 7 = 1 ∧ ∀ j : Fin 8, 6 ≤ j.val → j.val < 7 → w j = -1)
  let S := S_int ∪ S_half
  have hw67_not : w67 ∉ S_int0 := by
    intro h
    simp only [S_int0, Finset.mem_image, Finset.mem_product, ltPairs8, Finset.mem_filter,
      Finset.mem_univ, true_and] at h
    rcases h with ⟨⟨s, a, b⟩, ⟨_, hab, hb6⟩, heq⟩
    dsimp only at hab hb6
    have := congrFun heq 7
    have ha7 : (7 : Fin 8) ≠ a := fun he => by subst he; omega
    have hb7 : (7 : Fin 8) ≠ b := fun he => by subst he; omega
    simp [w67, pairVec, ha7, hb7] at this
  have hS_disj : Disjoint S_int S_half := by
    refine disj_int_half_E8 S_int S_half ?_ (Finset.filter_subset _ _)
    intro w hw
    simp only [S_int, Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact Finset.mem_image.mpr ⟨((-1, 1), (6, 7)),
        Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩, rfl⟩
    · simp only [S_int0, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hw
      rcases hw with ⟨⟨s, a, b⟩, ⟨hs, hlt, _⟩, rfl⟩
      exact Finset.mem_image.mpr ⟨((s, 1), (a, b)),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hs, by simp [signsE8]⟩, hlt⟩, rfl⟩
  have hS_card : S.card = 63 := by
    rw [Finset.card_union_of_disjoint hS_disj, Finset.card_insert_of_notMem hw67_not,
      card_int_pos_lt 6 (by decide), card_half_filter 5 (by decide) (by decide)]
    norm_num
  obtain ⟨hreach_int, hreach_half⟩ := reach_E_common 7 (by decide) (by decide)
  have hmain := matPosRoots_of_embed (cartanE 7) φ hφ R_E8 S
    (by
      intro i; dsimp [φ]; rw [extE_single]
      fin_cases i <;> dsimp
      · refine Finset.mem_union_right _ (mem_R_half_E8_iff.mpr ?_)
        have heq : phiE8 (Pi.single 0 1) = alpha0E8 := by
          funext x; fin_cases x <;> simp [phiE8, alpha0E8]
        rw [heq]; exact ⟨alpha0E8_cases, prod_alpha0E8⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((1, 1), (0, 1)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (0, 1)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (1, 2)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (2, 3)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (3, 4)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (4, 5)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec])
    (by
      intro i v hv; dsimp [φ] at hv ⊢
      rw [extE_simpleRefl, phiE8_simpleRefl]; exact reflE8_mem_R_E8 _ hv)
    (by
      intro v hv hpos _
      have hpos8 : ∀ j : Fin 8, 0 ≤ extE 7 (by decide) v j := by
        intro j; dsimp [extE]; split_ifs; exact hpos _; exact le_refl 0
      have hv7 : extE 7 (by decide) v 7 = 0 := by simp [extE]
      have hinv := phiE8_inv (extE 7 (by decide) v)
      rw [hv7] at hinv
      simp only [R_E8, S, Finset.mem_union] at hv ⊢
      rcases hv with hint | hhalf
      · left
        simp only [R_int_E8, Finset.mem_image, Finset.mem_product, signsE8, ltPairs8,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hint
        rcases hint with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨hs₁, hs₂⟩, hab⟩, heq⟩
        dsimp only at hs₁ hs₂ hab heq
        have hs2 : s₂ = 1 := (phiE8_pos_int _ s₁ s₂ a b hab hs₁ hs₂ heq.symm).mp hpos8
        subst s₂
        have hw67 : φ v 6 + φ v 7 = 0 := by dsimp [φ]; omega
        rw [← heq] at hw67
        by_cases hb6 : b.val < 6
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(s₁, (a, b)), ?_, heq⟩)
          exact Finset.mem_product.mpr ⟨by simp [signsE8, hs₁],
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, hb6⟩⟩
        · have hb7 : b = 7 := by
            fin_cases b <;> dsimp at hab hb6 hw67 ⊢
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · have ha6 : (6 : Fin 8) ≠ a := fun h => by subst h; omega
              have ha7 : (7 : Fin 8) ≠ a := fun h => by subst h; omega
              simp [pairVec, ha6, ha7] at hw67
          subst b
          have ha6 : a = 6 ∧ s₁ = -1 := by
            fin_cases a <;> simp [pairVec] at hw67 <;> rcases hs₁ with rfl | rfl <;> simp_all
          rw [ha6.1, ha6.2] at heq
          exact Finset.mem_insert.mpr (Or.inl heq.symm)
      · right
        have h7 : φ v 7 = 1 := (phiE8_pos_half _ hhalf).mp hpos8
        refine Finset.mem_filter.mpr ⟨hhalf, h7, fun j hj6 hj7 => ?_⟩
        have hw67 : φ v 6 + φ v 7 = 0 := by dsimp [φ]; omega
        have hj : j = 6 := Fin.ext (by omega)
        subst hj; omega)
    (by
      intro w hw
      simp only [S, Finset.mem_union] at hw
      rcases hw with hint | hhalf
      · simp only [S_int, Finset.mem_insert] at hint
        rcases hint with rfl | hint0
        · let w0 : Fin 8 → ℤ := fun j => if j = 0 ∨ j = 6 then -1 else 1
          have hw0R : w0 ∈ R_half_E8 := by
            rw [mem_R_half_E8_iff]
            refine ⟨fun k => by dsimp [w0]; split_ifs <;> simp, by decide⟩
          obtain ⟨v0, hv0, hr0⟩ := hreach_half w0 hw0R (by decide)
            (fun j hj6 hj7 => by have : j = 6 := Fin.ext (by omega); subst this; decide)
          change φ v0 = w0 at hv0
          let v := simpleRefl (cartanE 7) 0 v0
          have hvw : φ v = w67 := by
            dsimp [φ, v] at hv0 ⊢; rw [extE_simpleRefl, phiE8_simpleRefl, hv0]
            funext x; fin_cases x <;> decide
          have hpos8 : ∀ j : Fin 8, 0 ≤ extE 7 (by decide) v j :=
            (phiE8_pos_int _ (-1) 1 6 7 (by decide) (Or.inl rfl) (Or.inr rfl) hvw).mpr rfl
          refine ⟨v, hvw, IsMatRoot.refl 0 hr0,
            fun k => by simpa [extE, k.isLt] using hpos8 ⟨k.val, by omega⟩, ?_⟩
          intro h0; have := congrFun hvw 7
          rw [h0] at this; simp [φ, phiE8, extE, w67, pairVec] at this
        · simp only [S_int0, Finset.mem_image, Finset.mem_product, signsE8, ltPairs8,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hint0
          rcases hint0 with ⟨⟨s, a, b⟩, ⟨hs, hab, hb6⟩, rfl⟩
          dsimp only at hs hab hb6
          obtain ⟨v, hvw, hvr⟩ := hreach_int s hs a b hab hb6
          change φ v = _ at hvw
          have hpos8 : ∀ j : Fin 8, 0 ≤ extE 7 (by decide) v j :=
            (phiE8_pos_int _ s 1 a b hab hs (Or.inr rfl) hvw).mpr rfl
          refine ⟨v, hvw, hvr, fun k => by simpa [extE, k.isLt] using hpos8 ⟨k.val, by omega⟩, ?_⟩
          intro h0; subst v
          have hphi0 : φ 0 = 0 := by funext x; fin_cases x <;> simp [φ, phiE8, extE]
          rw [hphi0] at hvw
          have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
          have := congrFun hvw b; simp [pairVec, hne.symm] at this
      · obtain ⟨hwR, hw7, htail⟩ := Finset.mem_filter.mp hhalf
        obtain ⟨v, hvw, hvr⟩ := hreach_half w hwR hw7 htail
        have hvw' : phiE8 (extE 7 (by decide) v) = w := hvw
        have hpos8 : ∀ j : Fin 8, 0 ≤ extE 7 (by decide) v j :=
          (phiE8_pos_half _ (hvw'.symm ▸ hwR)).mpr (hvw'.symm ▸ hw7)
        refine ⟨v, hvw', hvr, fun k => by simpa [extE, k.isLt] using hpos8 ⟨k.val, by omega⟩, ?_⟩
        intro h0; subst v
        have hphi0 : phiE8 (extE 7 (by decide) 0) = 0 := by
          funext x; fin_cases x <;> simp [phiE8, extE]
        rw [hphi0] at hvw'
        have := congrFun hvw' 7; simp [hw7] at this)
  rw [hS_card] at hmain
  exact hmain

lemma matPosRoots_cartanE8 :
    (matPosRoots (cartanE 8)).Finite ∧ (matPosRoots (cartanE 8)).ncard = 120 := by
  let S_int : Finset (Fin 8 → ℤ) :=
    (signsE8 ×ˢ (ltPairs8.filter (fun p => p.2.val < 8))).image
      (fun p => pairVec (2 * p.1) 2 p.2.1 p.2.2)
  let S_half : Finset (Fin 8 → ℤ) :=
    R_half_E8.filter (fun w => w 7 = 1 ∧ ∀ j : Fin 8, 7 ≤ j.val → j.val < 7 → w j = -1)
  let S := S_int ∪ S_half
  have hS_disj : Disjoint S_int S_half := by
    refine disj_int_half_E8 S_int S_half ?_ (Finset.filter_subset _ _)
    intro w hw
    simp only [S_int, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hw
    rcases hw with ⟨⟨s, a, b⟩, ⟨hs, hlt, _⟩, rfl⟩
    exact Finset.mem_image.mpr ⟨((s, 1), (a, b)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hs, by simp [signsE8]⟩, hlt⟩, rfl⟩
  have hS_card : S.card = 120 := by
    rw [Finset.card_union_of_disjoint hS_disj, card_int_pos_lt 8 (by decide),
      card_half_filter 6 (by decide) (by decide)]
    norm_num
  obtain ⟨hreach_int, hreach_half⟩ := reach_E_common 8 (by decide) (by decide)
  have hext8 : extE 8 (le_refl 8) = id := by
    funext v j; simp [extE, j.isLt]
  have hreach_int' : ∀ (s : ℤ), s = -1 ∨ s = 1 → ∀ (a b : Fin 8), a.val < b.val → b.val < 7 →
      ∃ v, phiE8 v = pairVec (2 * s) 2 a b ∧ IsMatRoot (cartanE 8) v := by
    intro s hs a b hab hb7
    have := hreach_int s hs a b hab hb7
    simpa [Function.comp_def, hext8] using this
  have hreach_half' : ∀ w ∈ R_half_E8, w 7 = 1 →
      ∃ v, phiE8 v = w ∧ IsMatRoot (cartanE 8) v := by
    intro w hw h7
    have := hreach_half w hw h7 (fun _ h1 h2 => by omega)
    simpa [Function.comp_def, hext8] using this
  have hreach_swap7 : ∀ (j : Fin 8) (hj : j.val + 1 < 7) (w : Fin 8 → ℤ),
      (∃ v, phiE8 v = w ∧ IsMatRoot (cartanE 8) v) →
      ∃ v, phiE8 v = swapCoord j (by omega) w ∧ IsMatRoot (cartanE 8) v := by
    intro j hj w ⟨v, hv, hr⟩
    let i : Fin 8 := ⟨j.val + 2, by omega⟩
    refine ⟨simpleRefl (cartanE 8) i v, ?_, IsMatRoot.refl i hr⟩
    rw [phiE8_simpleRefl, hv]; dsimp only [reflE8, i]
    have h0 : (⟨j.val + 2, by omega⟩ : Fin 8).val ≠ 0 := by dsimp; omega
    have h1 : (⟨j.val + 2, by omega⟩ : Fin 8).val ≠ 1 := by dsimp; omega
    simp only [h0, h1, ↓reduceIte]
    funext x; simp [swapCoord]
  have hreach_b7 : ∀ (s : ℤ), s = -1 ∨ s = 1 → ∀ (a : Fin 8), a.val < 7 →
      ∃ v, phiE8 v = pairVec (2 * s) 2 a 7 ∧ IsMatRoot (cartanE 8) v := by
    have h67 : ∃ v, phiE8 v = pairVec (-2) 2 6 7 ∧ IsMatRoot (cartanE 8) v := by
      let w0 : Fin 8 → ℤ := fun j => if j = 0 ∨ j = 6 then -1 else 1
      have hw0R : w0 ∈ R_half_E8 := by
        rw [mem_R_half_E8_iff]
        refine ⟨fun k => by dsimp [w0]; split_ifs <;> simp, by decide⟩
      obtain ⟨v0, hv0, hr0⟩ := hreach_half' w0 hw0R (by decide)
      refine ⟨simpleRefl (cartanE 8) 0 v0, ?_, IsMatRoot.refl 0 hr0⟩
      rw [phiE8_simpleRefl, hv0]; funext x; fin_cases x <;> decide
    have hmove_down : ∀ (s : ℤ), (∃ v, phiE8 v = pairVec (2 * s) 2 6 7 ∧ IsMatRoot (cartanE 8) v) →
        ∀ (a : Fin 8), a.val < 7 →
        ∃ v, phiE8 v = pairVec (2 * s) 2 a 7 ∧ IsMatRoot (cartanE 8) v := by
      intro s hbase a ha7
      have haux : ∀ d : ℕ, d ≤ 6 →
          ∃ v, phiE8 v = pairVec (2 * s) 2 ⟨6 - d, by omega⟩ 7 ∧ IsMatRoot (cartanE 8) v := by
        intro d
        induction d with
        | zero => intro _; exact hbase
        | succ d ih =>
            intro hd
            obtain ⟨v, hv, hr⟩ := ih (by omega)
            let j : Fin 8 := ⟨6 - (d + 1), by omega⟩
            obtain ⟨v', hv', hr'⟩ := hreach_swap7 j (by dsimp [j]; omega) _ ⟨v, hv, hr⟩
            refine ⟨v', ?_, hr'⟩
            rw [hv']; funext x; dsimp [swapCoord, pairVec]
            have hjp : (⟨j.val + 1, by dsimp [j]; omega⟩ : Fin 8) = ⟨6 - d, by omega⟩ :=
              Fin.ext (by dsimp [j]; omega)
            have h7ne1 : (7 : Fin 8) ≠ j := fun h => by
              have := congrArg Fin.val h; dsimp [j] at this; omega
            have h7ne2 : (7 : Fin 8) ≠ ⟨6 - d, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp only [hjp, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne h7ne1 h7ne2]
            rfl
      have haeq : (⟨6 - (6 - a.val), by omega⟩ : Fin 8) = a := Fin.ext (by dsimp; omega)
      simpa [haeq] using haux (6 - a.val) (by omega)
    intro s hs
    rcases hs with rfl | rfl
    · exact hmove_down (-1) (by simpa using h67)
    · have h07 := hmove_down (-1) (by simpa using h67) 0 (by decide)
      have h17 : ∃ v, phiE8 v = pairVec 2 2 1 7 ∧ IsMatRoot (cartanE 8) v := by
        obtain ⟨v0, hv0, hr0⟩ := h07
        refine ⟨simpleRefl (cartanE 8) 1 v0, ?_, IsMatRoot.refl 1 hr0⟩
        rw [phiE8_simpleRefl, hv0]; funext x; fin_cases x <;> decide
      have hmove_up : ∀ d : ℕ, 1 ≤ d → (hd7 : d < 7) →
          ∃ v, phiE8 v = pairVec 2 2 ⟨d, by omega⟩ 7 ∧ IsMatRoot (cartanE 8) v := by
        intro d
        induction d with
        | zero => intro h1; omega
        | succ d ih =>
            intro hd1 hd7
            by_cases hd0 : d = 0
            · subst d; exact h17
            · obtain ⟨v, hv, hr⟩ := ih (by omega) (by omega)
              let j : Fin 8 := ⟨d, by omega⟩
              obtain ⟨v', hv', hr'⟩ := hreach_swap7 j (by dsimp [j]; omega) _ ⟨v, hv, hr⟩
              refine ⟨v', ?_, hr'⟩
              rw [hv']; funext x; dsimp [swapCoord, pairVec]
              have hjp : (⟨j.val + 1, by dsimp [j]; omega⟩ : Fin 8) = ⟨d + 1, by omega⟩ :=
                Fin.ext (by dsimp [j])
              have h7ne1 : (7 : Fin 8) ≠ j := fun h => by
                have := congrArg Fin.val h; dsimp [j] at this; omega
              have h7ne2 : (7 : Fin 8) ≠ ⟨d + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp only [hjp, j, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne h7ne1 h7ne2]
      exact hmove_down 1 (by simpa using hmove_up 6 (by decide) (by decide))
  have hmain := matPosRoots_of_embed (cartanE 8) phiE8 phiE8_injective R_E8 S
    (by
      intro i
      fin_cases i <;> dsimp
      · refine Finset.mem_union_right _ (mem_R_half_E8_iff.mpr ?_)
        have heq : phiE8 (Pi.single 0 1) = alpha0E8 := by
          funext x; fin_cases x <;> simp [phiE8, alpha0E8]
        rw [heq]; exact ⟨alpha0E8_cases, prod_alpha0E8⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((1, 1), (0, 1)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (0, 1)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (1, 2)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (2, 3)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (3, 4)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (4, 5)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((-1, 1), (5, 6)), ?_, ?_⟩)
        · exact Finset.mem_product.mpr ⟨by simp [signsE8], by simp [ltPairs8]⟩
        · funext x; fin_cases x <;> simp [phiE8, pairVec])
    (by intro i v hv; rw [phiE8_simpleRefl]; exact reflE8_mem_R_E8 i hv)
    (by
      intro v hv hpos _
      simp only [R_E8, S, Finset.mem_union] at hv ⊢
      rcases hv with hint | hhalf
      · left
        simp only [R_int_E8, Finset.mem_image, Finset.mem_product, signsE8, ltPairs8,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hint
        rcases hint with ⟨⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩, ⟨⟨hs₁, hs₂⟩, hab⟩, heq⟩
        dsimp only at hs₁ hs₂ hab heq
        have hs2 : s₂ = 1 := (phiE8_pos_int v s₁ s₂ a b hab hs₁ hs₂ heq.symm).mp hpos
        subst s₂
        refine Finset.mem_image.mpr ⟨(s₁, (a, b)), ?_, heq⟩
        exact Finset.mem_product.mpr ⟨by simp [signsE8, hs₁],
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, b.isLt⟩⟩
      · right
        exact Finset.mem_filter.mpr
          ⟨hhalf, (phiE8_pos_half v hhalf).mp hpos, fun _ h1 h2 => by omega⟩)
    (by
      intro w hw
      simp only [S, Finset.mem_union] at hw
      rcases hw with hint | hhalf
      · simp only [S_int, Finset.mem_image, Finset.mem_product, signsE8, ltPairs8,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hint
        rcases hint with ⟨⟨s, a, b⟩, ⟨hs, hab, _⟩, rfl⟩
        dsimp only at hs hab
        have hreach : ∃ v, phiE8 v = pairVec (2 * s) 2 a b ∧ IsMatRoot (cartanE 8) v := by
          by_cases hb7 : b.val < 7
          · exact hreach_int' s hs a b hab hb7
          · have hb : b = 7 := Fin.ext (by omega); subst hb
            exact hreach_b7 s hs a (by omega)
        obtain ⟨v, hvw, hvr⟩ := hreach
        refine ⟨v, hvw, hvr, (phiE8_pos_int v s 1 a b hab hs (Or.inr rfl) hvw).mpr rfl, ?_⟩
        intro h0; subst v
        have hphi0 : phiE8 0 = 0 := by funext x; fin_cases x <;> simp [phiE8]
        rw [hphi0] at hvw
        have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
        have := congrFun hvw b; simp [pairVec, hne.symm] at this
      · obtain ⟨hwR, hw7, _⟩ := Finset.mem_filter.mp hhalf
        obtain ⟨v, hvw, hvr⟩ := hreach_half' w hwR hw7
        refine ⟨v, hvw, hvr, (phiE8_pos_half v (hvw.symm ▸ hwR)).mpr (hvw.symm ▸ hw7), ?_⟩
        intro h0; subst v
        have hphi0 : phiE8 0 = 0 := by funext x; fin_cases x <;> simp [phiE8]
        rw [hphi0] at hvw
        have := congrFun hvw 7; simp [hw7] at this)
  rw [hS_card] at hmain
  exact hmain

/-! ### Part 4: Per-Type `posRoots`, Universal Lower Bound, and `SplitMiraculousSpec` -/

private lemma posRoots_of_aut (T : SimpleType) (σ : Equiv.Perm (Fin (T.rank + 1)))
    (hσ : ∀ i j, affineCartan T (σ i) (σ j) = affineCartan T i j)
    (J : Finset (Fin (T.rank + 1))) :
    ((posRoots T (J.map σ.toEmbedding)).Finite ↔ (posRoots T J).Finite) ∧
    (posRoots T (J.map σ.toEmbedding)).ncard = (posRoots T J).ncard := by
  have hiso : CartanIso (leviCartan T (J.map σ.toEmbedding)) (leviCartan T J) := by
    let e : (J.map σ.toEmbedding : Set (Fin (T.rank + 1))) ≃ (J : Set (Fin (T.rank + 1))) :=
      { toFun := fun x => ⟨σ.symm x.1, by
          have hx := Finset.mem_map.mp x.2
          rcases hx with ⟨y, hy, hyx⟩
          have : σ.symm x.1 = y := by rw [← hyx]; exact σ.symm_apply_apply y
          rwa [this]⟩
        invFun := fun y => ⟨σ y.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1)
        right_inv := fun y => Subtype.ext (σ.symm_apply_apply y.1) }
    refine ⟨e, fun i j => ?_⟩
    dsimp [leviCartan, e]
    have := hσ (σ.symm i.1) (σ.symm j.1)
    simpa using this
  have h1 := posRoots_iff_matPosRoots T (J.map σ.toEmbedding)
  have h2 := posRoots_iff_matPosRoots T J
  have h3 := cartanIso_matPosRoots hiso
  exact ⟨h1.1.trans (h3.1.trans h2.1.symm), h1.2.trans (h3.2.trans h2.2.symm)⟩

private lemma cartanIso_of_list (T : SimpleType) (J : Finset (Fin (T.rank + 1)))
    (l : List (Fin (T.rank + 1))) (N : Matrix (Fin l.length) (Fin l.length) ℤ)
    (hnodup : l.Nodup) (hset : ∀ x, x ∈ J ↔ x ∈ l)
    (hmat : (List.finRange l.length).all (fun a =>
      (List.finRange l.length).all (fun b =>
        decide ((affineCartan T (l.get a) (l.get b) : ℤ) = (N a b : ℤ)))) = true) :
    CartanIso (leviCartan T J) N := by
  have hmat' : ∀ a b : Fin l.length, affineCartan T (l.get a) (l.get b) = N a b := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hmat
    exact hmat
  let f : Fin l.length → J := fun a => ⟨l.get a, (hset _).mpr (List.get_mem l a)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have : l.get a = l.get b := congrArg Subtype.val hab
      exact (List.Nodup.get_inj_iff hnodup).mp this
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := List.mem_iff_get.mp ((hset x).mp hx)
      exact ⟨a, rfl⟩
  let e : Fin l.length ≃ J := Equiv.ofBijective f hbij
  refine ⟨e.symm, fun i j => ?_⟩
  have hi : l.get (e.symm i) = i.1 := congrArg Subtype.val (e.apply_symm_apply i)
  have hj : l.get (e.symm j) = j.1 := congrArg Subtype.val (e.apply_symm_apply j)
  dsimp [leviCartan]
  rw [← hi, ← hj, hmat']

private lemma posRoots_of_list (T : SimpleType) (J : Finset (Fin (T.rank + 1)))
    (l : List (Fin (T.rank + 1))) (N : Matrix (Fin l.length) (Fin l.length) ℤ) {k : ℕ}
    (hnodup : l.Nodup) (hset : ∀ x, x ∈ J ↔ x ∈ l)
    (hmat : (List.finRange l.length).all (fun a =>
      (List.finRange l.length).all (fun b =>
        decide ((affineCartan T (l.get a) (l.get b) : ℤ) = (N a b : ℤ)))) = true)
    (hN : (matPosRoots N).Finite ∧ (matPosRoots N).ncard = k) :
    (posRoots T J).Finite ∧ (posRoots T J).ncard = k := by
  obtain ⟨hf, hc⟩ := posRoots_of_cartanIso T J (cartanIso_of_list T J l N hnodup hset hmat)
  exact ⟨hf.mpr hN.1, hc.trans hN.2⟩

private lemma cartanIso_of_fn (T : SimpleType) (J : Finset (Fin (T.rank + 1))) {m : ℕ}
    (f : Fin m → Fin (T.rank + 1)) (N : Matrix (Fin m) (Fin m) ℤ)
    (hinj : Function.Injective f) (hmem : ∀ a, f a ∈ J)
    (hsurj : ∀ x ∈ J, ∃ a, f a = x)
    (hmat : ∀ a b : Fin m, affineCartan T (f a) (f b) = N a b) :
    CartanIso (leviCartan T J) N := by
  let g : Fin m → J := fun a => ⟨f a, hmem a⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨a, ha⟩ := hsurj x hx
    exact ⟨a, Subtype.ext ha⟩
  let e : Fin m ≃ J := Equiv.ofBijective g hbij
  refine ⟨e.symm, fun i j => ?_⟩
  have hi : f (e.symm i) = i.1 := congrArg Subtype.val (e.apply_symm_apply i)
  have hj : f (e.symm j) = j.1 := congrArg Subtype.val (e.apply_symm_apply j)
  dsimp [leviCartan]
  rw [← hi, ← hj, hmat]

private lemma posRoots_of_fn (T : SimpleType) (J : Finset (Fin (T.rank + 1))) {m k : ℕ}
    (f : Fin m → Fin (T.rank + 1)) (N : Matrix (Fin m) (Fin m) ℤ)
    (hinj : Function.Injective f) (hmem : ∀ a, f a ∈ J)
    (hsurj : ∀ x ∈ J, ∃ a, f a = x)
    (hmat : ∀ a b : Fin m, affineCartan T (f a) (f b) = N a b)
    (hN : (matPosRoots N).Finite ∧ (matPosRoots N).ncard = k) :
    (posRoots T J).Finite ∧ (posRoots T J).ncard = k := by
  obtain ⟨hf, hc⟩ := posRoots_of_cartanIso T J (cartanIso_of_fn T J f N hinj hmem hsurj hmat)
  exact ⟨hf.mpr hN.1, hc.trans hN.2⟩

private lemma relDim_ge_of_subset (T : SimpleType) {J J₀ : Finset (Fin (T.rank + 1))} {M K : ℕ}
    (hM : (posRoots T (Finset.univ.erase 0)).ncard = M)
    (hsub : J ⊆ J₀) (hf₀ : (posRoots T J₀).Finite) (hc₀ : (posRoots T J₀).ncard = K) :
    ((M : ℤ) - (K : ℤ)) ≤ relDim T J := by
  have hle : (posRoots T J).ncard ≤ K := hc₀ ▸ (posRoots_ncard_le T hsub hf₀).2
  dsimp [relDim]; rw [hM]; omega

private lemma relDim_gt_of_ssubset (T : SimpleType) {J J₀ : Finset (Fin (T.rank + 1))} {M K : ℕ}
    (hM : (posRoots T (Finset.univ.erase 0)).ncard = M)
    (hsub : J ⊂ J₀) (hf₀ : (posRoots T J₀).Finite) (hc₀ : (posRoots T J₀).ncard = K) :
    ((M : ℤ) - (K : ℤ)) < relDim T J := by
  have hlt : (posRoots T J).ncard < K := hc₀ ▸ (posRoots_ncard_lt T hsub hf₀).2
  dsimp [relDim]; rw [hM]; omega

private lemma posRoots_of_list2 (T : SimpleType) (J : Finset (Fin (T.rank + 1)))
    (l₁ l₂ : List (Fin (T.rank + 1)))
    (N₁ : Matrix (Fin l₁.length) (Fin l₁.length) ℤ)
    (N₂ : Matrix (Fin l₂.length) (Fin l₂.length) ℤ) {k₁ k₂ : ℕ}
    (hn1 : l₁.Nodup) (hn2 : l₂.Nodup)
    (hset : ∀ x, x ∈ J ↔ x ∈ l₁ ∨ x ∈ l₂)
    (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂)
    (horth : l₁.all (fun i => l₂.all (fun j =>
      decide ((affineCartan T i j : ℤ) = 0 ∧ (affineCartan T j i : ℤ) = 0))) = true)
    (hm1 : (List.finRange l₁.length).all (fun a => (List.finRange l₁.length).all (fun b =>
      decide ((affineCartan T (l₁.get a) (l₁.get b) : ℤ) = (N₁ a b : ℤ)))) = true)
    (hm2 : (List.finRange l₂.length).all (fun a => (List.finRange l₂.length).all (fun b =>
      decide ((affineCartan T (l₂.get a) (l₂.get b) : ℤ) = (N₂ a b : ℤ)))) = true)
    (hN1 : (matPosRoots N₁).Finite ∧ (matPosRoots N₁).ncard = k₁)
    (hN2 : (matPosRoots N₂).Finite ∧ (matPosRoots N₂).ncard = k₂) :
    (posRoots T J).Finite ∧ (posRoots T J).ncard = k₁ + k₂ := by
  have horth' : ∀ i ∈ l₁, ∀ j ∈ l₂, affineCartan T i j = 0 ∧ affineCartan T j i = 0 := by
    simp only [List.all_eq_true, decide_eq_true_eq] at horth
    exact horth
  let J₁ : Finset (Fin (T.rank + 1)) := l₁.toFinset
  let J₂ : Finset (Fin (T.rank + 1)) := l₂.toFinset
  have hJ : J = J₁ ∪ J₂ := by
    ext x; simp [J₁, J₂, hset]
  have hd : Disjoint J₁ J₂ := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact hdisj x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
  have ho : ∀ i ∈ J₁, ∀ j ∈ J₂, affineCartan T i j = 0 ∧ affineCartan T j i = 0 :=
    fun i hi j hj => horth' i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)
  have h1 := posRoots_of_list T J₁ l₁ N₁ hn1 (fun x => List.mem_toFinset) hm1 hN1
  have h2 := posRoots_of_list T J₂ l₂ N₂ hn2 (fun x => List.mem_toFinset) hm2 hN2
  rw [hJ]
  have hu := posRoots_union_orth T hd ho h1.1 h2.1
  exact ⟨hu.1, by rw [hu.2, h1.2, h2.2]⟩

private lemma posRoots_of_list3 (T : SimpleType) (J : Finset (Fin (T.rank + 1)))
    (l₁ l₂ l₃ : List (Fin (T.rank + 1)))
    (N₁ : Matrix (Fin l₁.length) (Fin l₁.length) ℤ)
    (N₂ : Matrix (Fin l₂.length) (Fin l₂.length) ℤ)
    (N₃ : Matrix (Fin l₃.length) (Fin l₃.length) ℤ) {k₁ k₂ k₃ : ℕ}
    (hn1 : l₁.Nodup) (hn2 : l₂.Nodup) (hn3 : l₃.Nodup)
    (hset : ∀ x, x ∈ J ↔ x ∈ l₁ ∨ x ∈ l₂ ∨ x ∈ l₃)
    (hd12 : ∀ x, x ∈ l₁ → x ∉ l₂)
    (hd13 : ∀ x, x ∈ l₁ → x ∉ l₃)
    (hd23 : ∀ x, x ∈ l₂ → x ∉ l₃)
    (ho12 : l₁.all (fun i => l₂.all (fun j =>
      decide ((affineCartan T i j : ℤ) = 0 ∧ (affineCartan T j i : ℤ) = 0))) = true)
    (ho13 : l₁.all (fun i => l₃.all (fun j =>
      decide ((affineCartan T i j : ℤ) = 0 ∧ (affineCartan T j i : ℤ) = 0))) = true)
    (ho23 : l₂.all (fun i => l₃.all (fun j =>
      decide ((affineCartan T i j : ℤ) = 0 ∧ (affineCartan T j i : ℤ) = 0))) = true)
    (hm1 : (List.finRange l₁.length).all (fun a => (List.finRange l₁.length).all (fun b =>
      decide ((affineCartan T (l₁.get a) (l₁.get b) : ℤ) = (N₁ a b : ℤ)))) = true)
    (hm2 : (List.finRange l₂.length).all (fun a => (List.finRange l₂.length).all (fun b =>
      decide ((affineCartan T (l₂.get a) (l₂.get b) : ℤ) = (N₂ a b : ℤ)))) = true)
    (hm3 : (List.finRange l₃.length).all (fun a => (List.finRange l₃.length).all (fun b =>
      decide ((affineCartan T (l₃.get a) (l₃.get b) : ℤ) = (N₃ a b : ℤ)))) = true)
    (hN1 : (matPosRoots N₁).Finite ∧ (matPosRoots N₁).ncard = k₁)
    (hN2 : (matPosRoots N₂).Finite ∧ (matPosRoots N₂).ncard = k₂)
    (hN3 : (matPosRoots N₃).Finite ∧ (matPosRoots N₃).ncard = k₃) :
    (posRoots T J).Finite ∧ (posRoots T J).ncard = k₁ + k₂ + k₃ := by
  have ho13' : ∀ i ∈ l₁, ∀ j ∈ l₃, affineCartan T i j = 0 ∧ affineCartan T j i = 0 := by
    simp only [List.all_eq_true, decide_eq_true_eq] at ho13; exact ho13
  have ho23' : ∀ i ∈ l₂, ∀ j ∈ l₃, affineCartan T i j = 0 ∧ affineCartan T j i = 0 := by
    simp only [List.all_eq_true, decide_eq_true_eq] at ho23; exact ho23
  let J₁₂ := l₁.toFinset ∪ l₂.toFinset
  let J₃ := l₃.toFinset
  have h12 := posRoots_of_list2 T J₁₂ l₁ l₂ N₁ N₂ hn1 hn2
    (fun x => by simp [J₁₂]) hd12 ho12 hm1 hm2 hN1 hN2
  have h3 := posRoots_of_list T J₃ l₃ N₃ hn3 (fun x => List.mem_toFinset) hm3 hN3
  have hJ : J = J₁₂ ∪ J₃ := by ext x; simp [J₁₂, J₃, hset]
  have hd : Disjoint J₁₂ J₃ := by
    rw [Finset.disjoint_left]; intro x hx12 hx3
    simp only [J₁₂, J₃, Finset.mem_union, List.mem_toFinset] at hx12 hx3
    rcases hx12 with h1 | h2
    · exact hd13 x h1 hx3
    · exact hd23 x h2 hx3
  have ho : ∀ i ∈ J₁₂, ∀ j ∈ J₃, affineCartan T i j = 0 ∧ affineCartan T j i = 0 := by
    intro i hi j hj
    simp only [J₁₂, J₃, Finset.mem_union, List.mem_toFinset] at hi hj
    rcases hi with h1 | h2
    · exact ho13' i h1 j hj
    · exact ho23' i h2 j hj
  rw [hJ]
  have hu := posRoots_union_orth T hd ho h12.1 h3.1
  exact ⟨hu.1, by rw [hu.2, h12.2, h3.2]⟩

private lemma exists_not_mem_of_ne_univ {n : ℕ} {J : Finset (Fin n)} (hJ : J ≠ Finset.univ) :
    ∃ x : Fin n, x ∉ J := by
  by_contra h; push Not at h
  apply hJ; ext x; simp [h x]

private lemma fin_one_val {n : ℕ} (hn : 1 ≤ n) : (1 : Fin (n + 1)).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

private lemma exists_ne_zero_not_mem {n : ℕ} {J : Finset (Fin (n + 1))}
    (hJ : J ≠ Finset.univ) (hJ0 : J ≠ Finset.univ.erase 0) :
    ∃ x : Fin (n + 1), x ≠ 0 ∧ x ∉ J := by
  by_contra h; push Not at h
  by_cases h0 : (0 : Fin (n + 1)) ∈ J
  · apply hJ; ext x
    by_cases hx : x = 0
    · subst hx; simp [h0]
    · simp [h x hx]
  · apply hJ0; ext x
    by_cases hx : x = 0
    · subst hx; simp [h0]
    · simp [hx, h x hx]

/-! #### Exceptional Types: `G2`, `F4`, `E6`, `E7`, `E8` -/

private lemma bound_split_G2 :
    (∀ J, J ≠ Finset.univ → relDim .G2 J = 0 ∨ ((.G2 : SimpleType).rank : ℤ) ≤ relDim .G2 J) ∧
    (∀ J, IsMiraculous .G2 J ↔ SplitMiraculousSpec .G2 J) := by
  have h0 := posRoots_of_list .G2 (Finset.univ.erase 0) [1, 2] cartanG2
    (by decide) (by decide) (by decide) matPosRoots_cartanG2
  have h1 := posRoots_of_list .G2 (Finset.univ.erase 1) [0, 2] (cartanA 2)
    (by decide) (by decide) (by decide) (matPosRoots_cartanA 2)
  have h2 := posRoots_of_list .G2 (Finset.univ.erase 2) [0, 1] (cartanD 2)
    (by decide) (by decide) (by decide) (matPosRoots_cartanD (by decide))
  have hgt : ∀ J, J ≠ Finset.univ → J ≠ Finset.univ.erase 0 → (2 : ℤ) < relDim .G2 J := by
    intro J hJ hJ0
    obtain ⟨x, hx0, hxJ⟩ := exists_ne_zero_not_mem hJ hJ0
    have hsub : J ⊆ Finset.univ.erase x :=
      fun y hy => Finset.mem_erase.mpr ⟨fun he => hxJ (he ▸ hy), Finset.mem_univ _⟩
    fin_cases x
    · exact absurd rfl hx0
    · have := relDim_ge_of_subset .G2 h0.2 hsub h1.1 h1.2; omega
    · have := relDim_ge_of_subset .G2 h0.2 hsub h2.1 h2.2; omega
  refine ⟨fun J hJ => ?_, fun J => ?_⟩
  · by_cases hJ0 : J = Finset.univ.erase 0
    · left; subst hJ0; simp [relDim]
    · right; have := hgt J hJ hJ0; dsimp [SimpleType.rank]; omega
  · simp only [SplitMiraculousSpec, iff_false]
    rintro ⟨hJ, hmir⟩
    by_cases hJ0 : J = Finset.univ.erase 0
    · subst hJ0; simp [relDim, SimpleType.rank] at hmir
    · have := hgt J hJ hJ0; dsimp [SimpleType.rank] at hmir; omega

private lemma bound_split_F4 :
    (∀ J, J ≠ Finset.univ → relDim .F4 J = 0 ∨ ((.F4 : SimpleType).rank : ℤ) ≤ relDim .F4 J) ∧
    (∀ J, IsMiraculous .F4 J ↔ SplitMiraculousSpec .F4 J) := by
  have h0 := posRoots_of_list .F4 (Finset.univ.erase 0) [1, 2, 3, 4] cartanF4
    (by decide) (by decide) (by decide) matPosRoots_cartanF4
  have h1 := posRoots_of_list2 .F4 (Finset.univ.erase 1) [0] [4, 3, 2] (cartanA 1) (cartanC 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (matPosRoots_cartanA 1) (matPosRoots_cartanC (by decide))
  have h2 := posRoots_of_list2 .F4 (Finset.univ.erase 2) [0, 1] [3, 4] (cartanA 2) (cartanA 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (matPosRoots_cartanA 2) (matPosRoots_cartanA 2)
  have h3 := posRoots_of_list2 .F4 (Finset.univ.erase 3) [0, 1, 2] [4] (cartanA 3) (cartanA 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (matPosRoots_cartanA 3) (matPosRoots_cartanA 1)
  have h4 := posRoots_of_list .F4 (Finset.univ.erase 4) [0, 1, 2, 3] (cartanB 4)
    (by decide) (by decide) (by decide) (matPosRoots_cartanB (by decide))
  have hgt : ∀ J, J ≠ Finset.univ → J ≠ Finset.univ.erase 0 → (4 : ℤ) < relDim .F4 J := by
    intro J hJ hJ0
    obtain ⟨x, hx0, hxJ⟩ := exists_ne_zero_not_mem hJ hJ0
    have hsub : J ⊆ Finset.univ.erase x :=
      fun y hy => Finset.mem_erase.mpr ⟨fun he => hxJ (he ▸ hy), Finset.mem_univ _⟩
    fin_cases x
    · exact absurd rfl hx0
    · have := relDim_ge_of_subset .F4 h0.2 hsub h1.1 h1.2; omega
    · have := relDim_ge_of_subset .F4 h0.2 hsub h2.1 h2.2; omega
    · have := relDim_ge_of_subset .F4 h0.2 hsub h3.1 h3.2; omega
    · have := relDim_ge_of_subset .F4 h0.2 hsub h4.1 h4.2; omega
  refine ⟨fun J hJ => ?_, fun J => ?_⟩
  · by_cases hJ0 : J = Finset.univ.erase 0
    · left; subst hJ0; simp [relDim]
    · right; have := hgt J hJ hJ0; dsimp [SimpleType.rank]; omega
  · simp only [SplitMiraculousSpec, iff_false]
    rintro ⟨hJ, hmir⟩
    by_cases hJ0 : J = Finset.univ.erase 0
    · subst hJ0; simp [relDim, SimpleType.rank] at hmir
    · have := hgt J hJ hJ0; dsimp [SimpleType.rank] at hmir; omega

private lemma posRoots_E6_0 :
    (posRoots .E6 (Finset.univ.erase 0)).Finite ∧ (posRoots .E6 (Finset.univ.erase 0)).ncard = 36 :=
  posRoots_of_list .E6 (Finset.univ.erase 0) [1, 2, 3, 4, 5, 6] (cartanE 6)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide) matPosRoots_cartanE6

private lemma posRoots_E6_1 :
    (posRoots .E6 (Finset.univ.erase 1)).Finite ∧ (posRoots .E6 (Finset.univ.erase 1)).ncard = 36 :=
  posRoots_of_list .E6 (Finset.univ.erase 1) [6, 3, 5, 4, 2, 0] (cartanE 6)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide) matPosRoots_cartanE6

private lemma posRoots_E6_6 :
    (posRoots .E6 (Finset.univ.erase 6)).Finite ∧ (posRoots .E6 (Finset.univ.erase 6)).ncard = 36 :=
  posRoots_of_list .E6 (Finset.univ.erase 6) [0, 5, 2, 4, 3, 1] (cartanE 6)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide) matPosRoots_cartanE6

private lemma posRoots_E6_2 :
    (posRoots .E6 (Finset.univ.erase 2)).Finite ∧ (posRoots .E6 (Finset.univ.erase 2)).ncard = 16 :=
  posRoots_of_list2 .E6 (Finset.univ.erase 2) [0] [1, 3, 4, 5, 6] (cartanA 1) (cartanA 5)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) (matPosRoots_cartanA 1) (matPosRoots_cartanA 5)

private lemma posRoots_E6_3 :
    (posRoots .E6 (Finset.univ.erase 3)).Finite ∧ (posRoots .E6 (Finset.univ.erase 3)).ncard = 16 :=
  posRoots_of_list2 .E6 (Finset.univ.erase 3) [1] [0, 2, 4, 5, 6] (cartanA 1) (cartanA 5)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) (matPosRoots_cartanA 1) (matPosRoots_cartanA 5)

private lemma posRoots_E6_5 :
    (posRoots .E6 (Finset.univ.erase 5)).Finite ∧ (posRoots .E6 (Finset.univ.erase 5)).ncard = 16 :=
  posRoots_of_list2 .E6 (Finset.univ.erase 5) [6] [0, 2, 4, 3, 1] (cartanA 1) (cartanA 5)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) (matPosRoots_cartanA 1) (matPosRoots_cartanA 5)

private lemma posRoots_E6_4 :
    (posRoots .E6 (Finset.univ.erase 4)).Finite ∧ (posRoots .E6 (Finset.univ.erase 4)).ncard = 9 :=
  posRoots_of_list3 .E6 (Finset.univ.erase 4) [0, 2] [1, 3] [5, 6]
    (cartanA 2) (cartanA 2) (cartanA 2)
    (by decide) (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (matPosRoots_cartanA 2) (matPosRoots_cartanA 2) (matPosRoots_cartanA 2)

private lemma posRoots_E6_01 :
    (posRoots .E6 ((Finset.univ.erase 0).erase 1)).Finite ∧
      (posRoots .E6 ((Finset.univ.erase 0).erase 1)).ncard = 20 :=
  posRoots_of_list .E6 ((Finset.univ.erase 0).erase 1) [2, 3, 4, 5, 6] (cartanD 5)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (matPosRoots_cartanD (by decide))

private lemma posRoots_E6_06 :
    (posRoots .E6 ((Finset.univ.erase 0).erase 6)).Finite ∧
      (posRoots .E6 ((Finset.univ.erase 0).erase 6)).ncard = 20 :=
  posRoots_of_list .E6 ((Finset.univ.erase 0).erase 6) [2, 5, 4, 3, 1] (cartanD 5)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (matPosRoots_cartanD (by decide))

private lemma posRoots_E6_16 :
    (posRoots .E6 ((Finset.univ.erase 1).erase 6)).Finite ∧
      (posRoots .E6 ((Finset.univ.erase 1).erase 6)).ncard = 20 :=
  posRoots_of_list .E6 ((Finset.univ.erase 1).erase 6) [3, 5, 4, 2, 0] (cartanD 5)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (matPosRoots_cartanD (by decide))

private lemma bound_split_E6 :
    (∀ J, J ≠ Finset.univ → relDim .E6 J = 0 ∨ ((.E6 : SimpleType).rank : ℤ) ≤ relDim .E6 J) ∧
    (∀ J, IsMiraculous .E6 J ↔ SplitMiraculousSpec .E6 J) := by
  have h0 := posRoots_E6_0
  have h1 := posRoots_E6_1
  have h6 := posRoots_E6_6
  have h2 := posRoots_E6_2
  have h3 := posRoots_E6_3
  have h5 := posRoots_E6_5
  have h4 := posRoots_E6_4
  have h01 := posRoots_E6_01
  have h06 := posRoots_E6_06
  have h16 := posRoots_E6_16
  have hmain : ∀ J : Finset (Fin 7), J ≠ Finset.univ →
      relDim .E6 J = 0 ∨ (6 : ℤ) < relDim .E6 J := by
    intro J hJ
    by_cases hm2 : (2 : Fin 7) ∉ J
    · right
      have hsub : J ⊆ Finset.univ.erase 2 :=
        fun y hy => Finset.mem_erase.mpr ⟨fun he => hm2 (he ▸ hy), Finset.mem_univ _⟩
      have := relDim_ge_of_subset .E6 h0.2 hsub h2.1 h2.2; omega
    · by_cases hm3 : (3 : Fin 7) ∉ J
      · right
        have hsub : J ⊆ Finset.univ.erase 3 :=
          fun y hy => Finset.mem_erase.mpr ⟨fun he => hm3 (he ▸ hy), Finset.mem_univ _⟩
        have := relDim_ge_of_subset .E6 h0.2 hsub h3.1 h3.2; omega
      · by_cases hm4 : (4 : Fin 7) ∉ J
        · right
          have hsub : J ⊆ Finset.univ.erase 4 :=
            fun y hy => Finset.mem_erase.mpr ⟨fun he => hm4 (he ▸ hy), Finset.mem_univ _⟩
          have := relDim_ge_of_subset .E6 h0.2 hsub h4.1 h4.2; omega
        · by_cases hm5 : (5 : Fin 7) ∉ J
          · right
            have hsub : J ⊆ Finset.univ.erase 5 :=
              fun y hy => Finset.mem_erase.mpr ⟨fun he => hm5 (he ▸ hy), Finset.mem_univ _⟩
            have := relDim_ge_of_subset .E6 h0.2 hsub h5.1 h5.2; omega
          · push Not at hm2 hm3 hm4 hm5
            by_cases h0m : (0 : Fin 7) ∈ J <;> by_cases h1m : (1 : Fin 7) ∈ J <;>
              by_cases h6m : (6 : Fin 7) ∈ J
            · exfalso; apply hJ; ext x; fin_cases x <;> simp_all
            · left
              have : J = Finset.univ.erase 6 := by ext x; fin_cases x <;> simp_all
              rw [this]; dsimp [relDim]; rw [h0.2, h6.2]; rfl
            · left
              have : J = Finset.univ.erase 1 := by ext x; fin_cases x <;> simp_all
              rw [this]; dsimp [relDim]; rw [h0.2, h1.2]; rfl
            · right
              have hsub : J ⊆ (Finset.univ.erase 1).erase 6 := fun y hy => by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                exact ⟨fun he => h6m (he ▸ hy), fun he => h1m (he ▸ hy)⟩
              have := relDim_ge_of_subset .E6 h0.2 hsub h16.1 h16.2; omega
            · left
              have : J = Finset.univ.erase 0 := by ext x; fin_cases x <;> simp_all
              rw [this]; simp [relDim]
            · right
              have hsub : J ⊆ (Finset.univ.erase 0).erase 6 := fun y hy => by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                exact ⟨fun he => h6m (he ▸ hy), fun he => h0m (he ▸ hy)⟩
              have := relDim_ge_of_subset .E6 h0.2 hsub h06.1 h06.2; omega
            · right
              have hsub : J ⊆ (Finset.univ.erase 0).erase 1 := fun y hy => by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                exact ⟨fun he => h1m (he ▸ hy), fun he => h0m (he ▸ hy)⟩
              have := relDim_ge_of_subset .E6 h0.2 hsub h01.1 h01.2; omega
            · right
              have hsub : J ⊆ (Finset.univ.erase 0).erase 1 := fun y hy => by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                exact ⟨fun he => h1m (he ▸ hy), fun he => h0m (he ▸ hy)⟩
              have := relDim_ge_of_subset .E6 h0.2 hsub h01.1 h01.2; omega
  refine ⟨fun J hJ => ?_, fun J => ?_⟩
  · rcases hmain J hJ with h | h
    · exact Or.inl h
    · right; dsimp [SimpleType.rank]; omega
  · simp only [SplitMiraculousSpec, iff_false]
    rintro ⟨hJ, hmir⟩
    rcases hmain J hJ with h | h <;> (dsimp [SimpleType.rank] at hmir; omega)

private lemma posRoots_E7_0 :
    (posRoots .E7 (Finset.univ.erase 0)).Finite ∧ (posRoots .E7 (Finset.univ.erase 0)).ncard = 63 :=
  posRoots_of_list .E7 (Finset.univ.erase 0) [1, 2, 3, 4, 5, 6, 7] (cartanE 7)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide) matPosRoots_cartanE7

private lemma posRoots_E7_7 :
    (posRoots .E7 (Finset.univ.erase 7)).Finite ∧ (posRoots .E7 (Finset.univ.erase 7)).ncard = 63 :=
  posRoots_of_list .E7 (Finset.univ.erase 7) [6, 2, 5, 4, 3, 1, 0] (cartanE 7)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide) matPosRoots_cartanE7

private lemma posRoots_E7_1 :
    (posRoots .E7 (Finset.univ.erase 1)).Finite ∧ (posRoots .E7 (Finset.univ.erase 1)).ncard = 31 :=
  posRoots_of_list2 .E7 (Finset.univ.erase 1) [0] [2, 3, 4, 5, 6, 7] (cartanA 1) (cartanD 6)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) (matPosRoots_cartanA 1) (matPosRoots_cartanD (by decide))

private lemma posRoots_E7_6 :
    (posRoots .E7 (Finset.univ.erase 6)).Finite ∧ (posRoots .E7 (Finset.univ.erase 6)).ncard = 31 :=
  posRoots_of_list2 .E7 (Finset.univ.erase 6) [7] [2, 5, 4, 3, 1, 0] (cartanA 1) (cartanD 6)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) (matPosRoots_cartanA 1) (matPosRoots_cartanD (by decide))

private lemma posRoots_E7_2 :
    (posRoots .E7 (Finset.univ.erase 2)).Finite ∧ (posRoots .E7 (Finset.univ.erase 2)).ncard = 28 :=
  posRoots_of_list .E7 (Finset.univ.erase 2) [0, 1, 3, 4, 5, 6, 7] (cartanA 7)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide) (matPosRoots_cartanA 7)

private lemma posRoots_E7_3 :
    (posRoots .E7 (Finset.univ.erase 3)).Finite ∧ (posRoots .E7 (Finset.univ.erase 3)).ncard = 18 :=
  posRoots_of_list2 .E7 (Finset.univ.erase 3) [0, 1] [2, 4, 5, 6, 7] (cartanA 2) (cartanA 5)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) (matPosRoots_cartanA 2) (matPosRoots_cartanA 5)

private lemma posRoots_E7_5 :
    (posRoots .E7 (Finset.univ.erase 5)).Finite ∧ (posRoots .E7 (Finset.univ.erase 5)).ncard = 18 :=
  posRoots_of_list2 .E7 (Finset.univ.erase 5) [6, 7] [2, 4, 3, 1, 0] (cartanA 2) (cartanA 5)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) (matPosRoots_cartanA 2) (matPosRoots_cartanA 5)

private lemma posRoots_E7_4 :
    (posRoots .E7 (Finset.univ.erase 4)).Finite ∧ (posRoots .E7 (Finset.univ.erase 4)).ncard = 13 :=
  posRoots_of_list3 .E7 (Finset.univ.erase 4) [0, 1, 3] [2] [5, 6, 7]
    (cartanA 3) (cartanA 1) (cartanA 3)
    (by decide) (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (matPosRoots_cartanA 3) (matPosRoots_cartanA 1) (matPosRoots_cartanA 3)

private lemma posRoots_E7_07 :
    (posRoots .E7 ((Finset.univ.erase 0).erase 7)).Finite ∧
      (posRoots .E7 ((Finset.univ.erase 0).erase 7)).ncard = 36 :=
  posRoots_of_list .E7 ((Finset.univ.erase 0).erase 7) [1, 2, 3, 4, 5, 6] (cartanE 6)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide) matPosRoots_cartanE6

private lemma bound_split_E7 :
    (∀ J, J ≠ Finset.univ → relDim .E7 J = 0 ∨ ((.E7 : SimpleType).rank : ℤ) ≤ relDim .E7 J) ∧
    (∀ J, IsMiraculous .E7 J ↔ SplitMiraculousSpec .E7 J) := by
  have h0 := posRoots_E7_0
  have h7 := posRoots_E7_7
  have h1 := posRoots_E7_1
  have h6 := posRoots_E7_6
  have h2 := posRoots_E7_2
  have h3 := posRoots_E7_3
  have h5 := posRoots_E7_5
  have h4 := posRoots_E7_4
  have h07 := posRoots_E7_07
  have hmain : ∀ J : Finset (Fin 8), J ≠ Finset.univ →
      relDim .E7 J = 0 ∨ (7 : ℤ) < relDim .E7 J := by
    intro J hJ
    by_cases hm1 : (1 : Fin 8) ∉ J
    · right
      have hsub : J ⊆ Finset.univ.erase 1 :=
        fun y hy => Finset.mem_erase.mpr ⟨fun he => hm1 (he ▸ hy), Finset.mem_univ _⟩
      have := relDim_ge_of_subset .E7 h0.2 hsub h1.1 h1.2; omega
    · by_cases hm2 : (2 : Fin 8) ∉ J
      · right
        have hsub : J ⊆ Finset.univ.erase 2 :=
          fun y hy => Finset.mem_erase.mpr ⟨fun he => hm2 (he ▸ hy), Finset.mem_univ _⟩
        have := relDim_ge_of_subset .E7 h0.2 hsub h2.1 h2.2; omega
      · by_cases hm3 : (3 : Fin 8) ∉ J
        · right
          have hsub : J ⊆ Finset.univ.erase 3 :=
            fun y hy => Finset.mem_erase.mpr ⟨fun he => hm3 (he ▸ hy), Finset.mem_univ _⟩
          have := relDim_ge_of_subset .E7 h0.2 hsub h3.1 h3.2; omega
        · by_cases hm4 : (4 : Fin 8) ∉ J
          · right
            have hsub : J ⊆ Finset.univ.erase 4 :=
              fun y hy => Finset.mem_erase.mpr ⟨fun he => hm4 (he ▸ hy), Finset.mem_univ _⟩
            have := relDim_ge_of_subset .E7 h0.2 hsub h4.1 h4.2; omega
          · by_cases hm5 : (5 : Fin 8) ∉ J
            · right
              have hsub : J ⊆ Finset.univ.erase 5 :=
                fun y hy => Finset.mem_erase.mpr ⟨fun he => hm5 (he ▸ hy), Finset.mem_univ _⟩
              have := relDim_ge_of_subset .E7 h0.2 hsub h5.1 h5.2; omega
            · by_cases hm6 : (6 : Fin 8) ∉ J
              · right
                have hsub : J ⊆ Finset.univ.erase 6 :=
                  fun y hy => Finset.mem_erase.mpr ⟨fun he => hm6 (he ▸ hy), Finset.mem_univ _⟩
                have := relDim_ge_of_subset .E7 h0.2 hsub h6.1 h6.2; omega
              · push Not at hm1 hm2 hm3 hm4 hm5 hm6
                by_cases h0m : (0 : Fin 8) ∈ J <;> by_cases h7m : (7 : Fin 8) ∈ J
                · exfalso; apply hJ; ext x; fin_cases x <;> simp_all
                · left
                  have : J = Finset.univ.erase 7 := by ext x; fin_cases x <;> simp_all
                  rw [this]; dsimp [relDim]; rw [h0.2, h7.2]; rfl
                · left
                  have : J = Finset.univ.erase 0 := by ext x; fin_cases x <;> simp_all
                  rw [this]; simp [relDim]
                · right
                  have hsub : J ⊆ (Finset.univ.erase 0).erase 7 := fun y hy => by
                    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                    exact ⟨fun he => h7m (he ▸ hy), fun he => h0m (he ▸ hy)⟩
                  have := relDim_ge_of_subset .E7 h0.2 hsub h07.1 h07.2; omega
  refine ⟨fun J hJ => ?_, fun J => ?_⟩
  · rcases hmain J hJ with h | h
    · exact Or.inl h
    · right; dsimp [SimpleType.rank]; omega
  · simp only [SplitMiraculousSpec, iff_false]
    rintro ⟨hJ, hmir⟩
    rcases hmain J hJ with h | h <;> (dsimp [SimpleType.rank] at hmir; omega)

private lemma posRoots_E8_0 :
    (posRoots .E8 (Finset.univ.erase 0)).Finite ∧
      (posRoots .E8 (Finset.univ.erase 0)).ncard = 120 :=
  posRoots_of_list .E8 (Finset.univ.erase 0) [1, 2, 3, 4, 5, 6, 7, 8] (cartanE 8)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide) matPosRoots_cartanE8

private lemma posRoots_E8_1 :
    (posRoots .E8 (Finset.univ.erase 1)).Finite ∧ (posRoots .E8 (Finset.univ.erase 1)).ncard = 56 :=
  posRoots_of_list .E8 (Finset.univ.erase 1) [2, 3, 4, 5, 6, 7, 8, 0] (cartanD 8)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (matPosRoots_cartanD (by decide))

private lemma posRoots_E8_2 :
    (posRoots .E8 (Finset.univ.erase 2)).Finite ∧ (posRoots .E8 (Finset.univ.erase 2)).ncard = 36 :=
  posRoots_of_list .E8 (Finset.univ.erase 2) [1, 3, 4, 5, 6, 7, 8, 0] (cartanA 8)
    (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide) (matPosRoots_cartanA 8)

private lemma posRoots_E8_3 :
    (posRoots .E8 (Finset.univ.erase 3)).Finite ∧ (posRoots .E8 (Finset.univ.erase 3)).ncard = 29 :=
  posRoots_of_list2 .E8 (Finset.univ.erase 3) [1] [2, 4, 5, 6, 7, 8, 0] (cartanA 1) (cartanA 7)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) (matPosRoots_cartanA 1) (matPosRoots_cartanA 7)

private lemma posRoots_E8_4 :
    (posRoots .E8 (Finset.univ.erase 4)).Finite ∧ (posRoots .E8 (Finset.univ.erase 4)).ncard = 19 :=
  posRoots_of_list3 .E8 (Finset.univ.erase 4) [1, 3] [2] [5, 6, 7, 8, 0]
    (cartanA 2) (cartanA 1) (cartanA 5)
    (by decide) (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (matPosRoots_cartanA 2) (matPosRoots_cartanA 1) (matPosRoots_cartanA 5)

private lemma posRoots_E8_5 :
    (posRoots .E8 (Finset.univ.erase 5)).Finite ∧ (posRoots .E8 (Finset.univ.erase 5)).ncard = 20 :=
  posRoots_of_list2 .E8 (Finset.univ.erase 5) [1, 3, 4, 2] [6, 7, 8, 0] (cartanA 4) (cartanA 4)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) (matPosRoots_cartanA 4) (matPosRoots_cartanA 4)

private lemma posRoots_E8_6 :
    (posRoots .E8 (Finset.univ.erase 6)).Finite ∧ (posRoots .E8 (Finset.univ.erase 6)).ncard = 26 :=
  posRoots_of_list2 .E8 (Finset.univ.erase 6) [2, 5, 4, 3, 1] [7, 8, 0] (cartanD 5) (cartanA 3)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) (matPosRoots_cartanD (by decide)) (matPosRoots_cartanA 3)

private lemma posRoots_E8_7 :
    (posRoots .E8 (Finset.univ.erase 7)).Finite ∧ (posRoots .E8 (Finset.univ.erase 7)).ncard = 39 :=
  posRoots_of_list2 .E8 (Finset.univ.erase 7) [1, 2, 3, 4, 5, 6] [8, 0] (cartanE 6) (cartanA 2)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) matPosRoots_cartanE6 (matPosRoots_cartanA 2)

private lemma posRoots_E8_8 :
    (posRoots .E8 (Finset.univ.erase 8)).Finite ∧ (posRoots .E8 (Finset.univ.erase 8)).ncard = 64 :=
  posRoots_of_list2 .E8 (Finset.univ.erase 8) [1, 2, 3, 4, 5, 6, 7] [0] (cartanE 7) (cartanA 1)
    (by decide) (by decide) (fun x => by simp; fin_cases x <;> decide) (by decide)
    (by decide) (by decide) (by decide) matPosRoots_cartanE7 (matPosRoots_cartanA 1)

private lemma bound_split_E8 :
    (∀ J, J ≠ Finset.univ → relDim .E8 J = 0 ∨ ((.E8 : SimpleType).rank : ℤ) ≤ relDim .E8 J) ∧
    (∀ J, IsMiraculous .E8 J ↔ SplitMiraculousSpec .E8 J) := by
  have h0 := posRoots_E8_0
  have h1 := posRoots_E8_1
  have h2 := posRoots_E8_2
  have h3 := posRoots_E8_3
  have h4 := posRoots_E8_4
  have h5 := posRoots_E8_5
  have h6 := posRoots_E8_6
  have h7 := posRoots_E8_7
  have h8 := posRoots_E8_8
  have hgt : ∀ J, J ≠ Finset.univ → J ≠ Finset.univ.erase 0 → (8 : ℤ) < relDim .E8 J := by
    intro J hJ hJ0
    obtain ⟨x, hx0, hxJ⟩ := exists_ne_zero_not_mem hJ hJ0
    have hsub : J ⊆ Finset.univ.erase x :=
      fun y hy => Finset.mem_erase.mpr ⟨fun he => hxJ (he ▸ hy), Finset.mem_univ _⟩
    fin_cases x
    · exact absurd rfl hx0
    · have := relDim_ge_of_subset .E8 h0.2 hsub h1.1 h1.2; omega
    · have := relDim_ge_of_subset .E8 h0.2 hsub h2.1 h2.2; omega
    · have := relDim_ge_of_subset .E8 h0.2 hsub h3.1 h3.2; omega
    · have := relDim_ge_of_subset .E8 h0.2 hsub h4.1 h4.2; omega
    · have := relDim_ge_of_subset .E8 h0.2 hsub h5.1 h5.2; omega
    · have := relDim_ge_of_subset .E8 h0.2 hsub h6.1 h6.2; omega
    · have := relDim_ge_of_subset .E8 h0.2 hsub h7.1 h7.2; omega
    · have := relDim_ge_of_subset .E8 h0.2 hsub h8.1 h8.2; omega
  refine ⟨fun J hJ => ?_, fun J => ?_⟩
  · by_cases hJ0 : J = Finset.univ.erase 0
    · left; subst hJ0; simp [relDim]
    · right; have := hgt J hJ hJ0; dsimp [SimpleType.rank]; omega
  · simp only [SplitMiraculousSpec, iff_false]
    rintro ⟨hJ, hmir⟩
    by_cases hJ0 : J = Finset.univ.erase 0
    · subst hJ0; simp [relDim, SimpleType.rank] at hmir
    · have := hgt J hJ hJ0; dsimp [SimpleType.rank] at hmir; omega

/-! #### Classical Type `A_n` (`n ≥ 1`) -/

private lemma affineCartan_A_adj {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n + 1)) :
    affineCartan (.A n (by omega)) i j =
      if i = j then 2 else if j = i + 1 ∨ i = j + 1 then -1 else 0 := by
  dsimp [affineCartan]
  have hn1 : n ≠ 1 := by omega
  simp only [hn1, ↓reduceIte, simplyLacedMatrix]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    have hiff : ((j.val = i.val + 1 ∨ i.val = 0 ∧ j.val = n) ∨
        (i.val = j.val + 1 ∨ j.val = 0 ∧ i.val = n)) ↔ (j = i + 1 ∨ i = j + 1) := by
      have hadd : ∀ x y : Fin (n + 1), y = x + 1 ↔
          (y.val = x.val + 1 ∨ x.val = n ∧ y.val = 0) := by
        intro x y
        constructor
        · intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_add, fin_one_val (by omega)] at hv
          by_cases hxn : x.val = n
          · right; exact ⟨hxn, by rw [hxn, Nat.mod_self] at hv; exact hv⟩
          · left; rw [Nat.mod_eq_of_lt (by omega)] at hv; exact hv
        · rintro (h | ⟨hxn, hy0⟩)
          · apply Fin.ext
            rw [Fin.val_add, fin_one_val (by omega), Nat.mod_eq_of_lt (by omega)]; exact h
          · apply Fin.ext
            rw [Fin.val_add, fin_one_val (by omega), hxn, Nat.mod_self]; exact hy0
      rw [hadd i j, hadd j i]; tauto
    by_cases h : j = i + 1 ∨ i = j + 1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]

private lemma affineCartan_A_rot {n : ℕ} (hn : 1 ≤ n) (a i j : Fin (n + 1)) :
    affineCartan (.A n hn) (a + i) (a + j) = affineCartan (.A n hn) i j := by
  by_cases hn1 : n = 1
  · subst hn1; dsimp [affineCartan]; simp
  · have hn2 : 2 ≤ n := by omega
    rw [affineCartan_A_adj hn2, affineCartan_A_adj hn2]
    have h1 : (a + i = a + j) ↔ (i = j) := ⟨add_left_cancel, fun h => h ▸ rfl⟩
    have h2 : (a + j = a + i + 1) ↔ (j = i + 1) := by
      rw [add_assoc]; exact ⟨add_left_cancel, fun h => h ▸ rfl⟩
    have h3 : (a + i = a + j + 1) ↔ (i = j + 1) := by
      rw [add_assoc]; exact ⟨add_left_cancel, fun h => h ▸ rfl⟩
    simp only [h1, h2, h3]

private lemma cartanIso_A_interval {n : ℕ} (hn : 1 ≤ n) (lo m : ℕ)
    (hlo : 1 ≤ lo) (hhi : lo + m ≤ n + 1)
    (J : Finset (Fin (n + 1))) (hJ : ∀ x : Fin (n + 1), x ∈ J ↔ lo ≤ x.val ∧ x.val < lo + m) :
    CartanIso (leviCartan (.A n hn) J) (cartanA m) := by
  refine cartanIso_of_fn (.A n hn) J
    (fun k : Fin m => (⟨lo + k.val, by omega⟩ : Fin (n + 1))) (cartanA m)
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun k => (hJ _).mpr ⟨by dsimp; omega, by dsimp; omega⟩)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := (hJ x).mp hx
      exact ⟨⟨x.val - lo, by omega⟩, Fin.ext (by dsimp; omega)⟩)
    (fun a b => ?_)
  by_cases hn1 : n = 1
  · subst hn1
    have ha : a.val = 0 := by omega
    have hb : b.val = 0 := by omega
    have hab : a = b := Fin.ext (ha.trans hb.symm)
    subst hab; simp [affineCartan, cartanA, simplyLacedMatrix]
  · dsimp [affineCartan, cartanA]
    simp only [hn1, ↓reduceIte, simplyLacedMatrix]
    have heq : ((⟨lo + a.val, by omega⟩ : Fin (n + 1)) = ⟨lo + b.val, by omega⟩) ↔ (a = b) := by
      constructor <;> intro h <;>
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
    have hadj : ((lo + b.val = lo + a.val + 1 ∨ lo + a.val = 0 ∧ lo + b.val = n) ∨
        (lo + a.val = lo + b.val + 1 ∨ lo + b.val = 0 ∧ lo + a.val = n)) ↔
        (b.val = a.val + 1 ∨ a.val = b.val + 1) := by omega
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (mt heq.mp hab), if_neg hab]
      by_cases h : b.val = a.val + 1 ∨ a.val = b.val + 1
      · rw [if_pos (hadj.mpr h), if_pos h]
      · rw [if_neg (mt hadj.mp h), if_neg h]

private lemma cartanIso_A_adj_erase {n : ℕ} (hn : 1 ≤ n) (a : Fin (n + 1)) :
    CartanIso (leviCartan (.A n hn) ((Finset.univ.erase a).erase (a + 1))) (cartanA (n - 1)) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hEmpty : (Finset.univ.erase a).erase (a + 1) = ∅ := by
      ext x; fin_cases a <;> fin_cases x <;> decide
    rw [hEmpty]
    refine cartanIso_of_fn (.A 1 (by decide)) ∅ (fun k : Fin 0 => Fin.elim0 k) (cartanA 0)
      (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) (fun _ hx => (Finset.notMem_empty _ hx).elim)
      (fun k => Fin.elim0 k)
  · have hn2 : 2 ≤ n := by omega
    let f : Fin (n - 1) → Fin (n + 1) := fun k => a + ⟨k.val + 2, by omega⟩
    refine cartanIso_of_fn (.A n hn) ((Finset.univ.erase a).erase (a + 1)) f (cartanA (n - 1))
      (fun k l h => by
        have := add_left_cancel h
        have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega))
      (fun k => by
        dsimp only [f]
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h1 := add_left_cancel h
          have hv := congrArg Fin.val h1
          rw [fin_one_val (by omega)] at hv
          dsimp at hv; omega
        · have h1 : (⟨k.val + 2, by omega⟩ : Fin (n + 1)) = 0 := by
            have := congrArg (fun z => -a + z) h; simp at this
          have hv := congrArg Fin.val h1; dsimp at hv; omega)
      (fun x hx => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        let d : Fin (n + 1) := x - a
        have hd0 : d ≠ 0 := fun h => hx.2 (by have := eq_of_sub_eq_zero h; exact this)
        have hd1 : d ≠ 1 := fun h => hx.1 (by
          have : x = a + 1 := by
            calc x = a + (x - a) := (add_sub_cancel a x).symm
              _ = a + 1 := by rw [show x - a = d from rfl, h]
          exact this)
        have hdv0 : d.val ≠ 0 := fun h => hd0 (Fin.ext h)
        have hdv1 : d.val ≠ 1 := fun h => hd1 (Fin.ext (by
          rw [fin_one_val (by omega)]; exact h))
        refine ⟨⟨d.val - 2, by omega⟩, ?_⟩
        dsimp [f]
        have hdeq : (⟨d.val - 2 + 2, by omega⟩ : Fin (n + 1)) = d := Fin.ext (by dsimp; omega)
        rw [hdeq]; exact add_sub_cancel a x)
      (fun k l => by
        dsimp [f]
        rw [affineCartan_A_rot hn a, affineCartan_A_adj hn2]
        dsimp [cartanA, simplyLacedMatrix]
        have heq : ((⟨k.val + 2, by omega⟩ : Fin (n + 1)) = ⟨l.val + 2, by omega⟩) ↔ (k = l) := by
          constructor <;> intro h <;>
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
        have hadj : ((⟨l.val + 2, by omega⟩ : Fin (n + 1)) = ⟨k.val + 2, by omega⟩ + 1 ∨
            (⟨k.val + 2, by omega⟩ : Fin (n + 1)) = ⟨l.val + 2, by omega⟩ + 1) ↔
            (l.val = k.val + 1 ∨ k.val = l.val + 1) := by
          have hstep : ∀ u v : Fin (n - 1),
              ((⟨v.val + 2, by omega⟩ : Fin (n + 1)) = ⟨u.val + 2, by omega⟩ + 1) ↔
              v.val = u.val + 1 := by
            intro u v
            constructor
            · intro h
              have hv := congrArg Fin.val h
              rw [Fin.val_add, fin_one_val (by omega)] at hv
              dsimp at hv
              by_cases hu : u.val + 2 = n
              · rw [show u.val + 2 + 1 = n + 1 by omega, Nat.mod_self] at hv; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
            · intro h; apply Fin.ext
              rw [Fin.val_add, fin_one_val (by omega)]
              dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hstep k l, hstep l k]
        by_cases hkl : k = l
        · subst hkl; simp
        · rw [if_neg (mt heq.mp hkl), if_neg hkl]
          by_cases h : l.val = k.val + 1 ∨ k.val = l.val + 1
          · rw [if_pos (hadj.mpr h), if_pos h]
          · rw [if_neg (mt hadj.mp h), if_neg h])

private lemma bound_split_A (n : ℕ) (hn : 1 ≤ n) :
    (∀ J, J ≠ Finset.univ →
      relDim (.A n hn) J = 0 ∨ ((.A n hn : SimpleType).rank : ℤ) ≤ relDim (.A n hn) J) ∧
    (∀ J, IsMiraculous (.A n hn) J ↔ SplitMiraculousSpec (.A n hn) J) := by
  have h0 : (posRoots (.A n hn) (Finset.univ.erase 0)).Finite ∧
      (posRoots (.A n hn) (Finset.univ.erase 0)).ncard = n * (n + 1) / 2 := by
    have hiso := cartanIso_A_interval hn 1 n (le_refl 1) (by omega)
      (Finset.univ.erase 0) (fun x => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hx; have : x.val ≠ 0 := fun h => hx (Fin.ext h); omega
      · intro h hx; subst hx; dsimp at h; omega)
    obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.A n hn) _ hiso
    obtain ⟨hfA, hcA⟩ := matPosRoots_cartanA n
    exact ⟨hf.mpr hfA, hc.trans hcA⟩
  have herase1 : ∀ a : Fin (n + 1),
      (posRoots (.A n hn) (Finset.univ.erase a)).Finite ∧
      (posRoots (.A n hn) (Finset.univ.erase a)).ncard = n * (n + 1) / 2 := by
    intro a
    have hmap : (Finset.univ.erase (0 : Fin (n + 1))).map (Equiv.addLeft a).toEmbedding =
        Finset.univ.erase a := by
      ext x
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.toEmbedding_apply]
      dsimp only [Equiv.addLeft]
      constructor
      · rintro ⟨y, hy0, rfl⟩; intro h; apply hy0
        have := add_left_cancel (h.trans (add_zero a).symm); exact this
      · intro hxa
        refine ⟨x - a, fun h => hxa (eq_of_sub_eq_zero h), add_sub_cancel a x⟩
    have haut := posRoots_of_aut (.A n hn) (Equiv.addLeft a) (affineCartan_A_rot hn a)
      (Finset.univ.erase 0)
    rw [show (Finset.univ.erase (0 : Fin ((.A n hn : SimpleType).rank + 1))).map
        (Equiv.addLeft a).toEmbedding = Finset.univ.erase a from hmap] at haut
    exact ⟨haut.1.mpr h0.1, haut.2.trans h0.2⟩
  have herase2_0 : ∀ c : Fin (n + 1), c ≠ 0 →
      (posRoots (.A n hn) ((Finset.univ.erase 0).erase c)).Finite ∧
      relDim (.A n hn) ((Finset.univ.erase 0).erase c) =
        (c.val : ℤ) * ((n + 1 - c.val : ℕ) : ℤ) := by
    intro c hc0
    have hc1 : 1 ≤ c.val := by have : c.val ≠ 0 := fun h => hc0 (Fin.ext h); omega
    let J₁ : Finset (Fin (n + 1)) := Finset.univ.filter (fun x => 1 ≤ x.val ∧ x.val < c.val)
    let J₂ : Finset (Fin (n + 1)) := Finset.univ.filter (fun x => c.val < x.val)
    have hJ : (Finset.univ.erase 0).erase c = J₁ ∪ J₂ := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
        Finset.mem_filter, J₁, J₂]
      constructor
      · rintro ⟨hxc, hx0⟩
        have hxv0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
        have hxvc : x.val ≠ c.val := fun h => hxc (Fin.ext h)
        omega
      · rintro (⟨h1, h2⟩ | h1)
        · exact ⟨fun h => by subst h; omega, fun h => by subst h; rw [Fin.val_zero] at h1; omega⟩
        · exact ⟨fun h => by subst h; omega, fun h => by subst h; rw [Fin.val_zero] at h1; omega⟩
    have hd : Disjoint J₁ J₂ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
    have ho : ∀ i ∈ J₁, ∀ j ∈ J₂,
        affineCartan (.A n hn) i j = 0 ∧ affineCartan (.A n hn) j i = 0 := by
      intro i hi j hj
      simp only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hn1 : n ≠ 1 := by omega
      dsimp [affineCartan]
      simp only [hn1, ↓reduceIte, simplyLacedMatrix]
      have hij : i ≠ j := fun h => by subst h; omega
      have hji : j ≠ i := hij.symm
      have hn1' : ¬((j.val = i.val + 1 ∨ i.val = 0 ∧ j.val = n) ∨
          (i.val = j.val + 1 ∨ j.val = 0 ∧ i.val = n)) := by omega
      have hn2' : ¬((i.val = j.val + 1 ∨ j.val = 0 ∧ i.val = n) ∨
          (j.val = i.val + 1 ∨ i.val = 0 ∧ j.val = n)) := by omega
      exact ⟨by rw [if_neg hij, if_neg hn1'], by rw [if_neg hji, if_neg hn2']⟩
    have hJ1 : (posRoots (.A n hn) J₁).Finite ∧
        (posRoots (.A n hn) J₁).ncard = (c.val - 1) * c.val / 2 := by
      have hiso := cartanIso_A_interval hn 1 (c.val - 1) (le_refl 1) (by omega) J₁ (fun x => by
        simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.A n hn) J₁ hiso
      obtain ⟨hfA, hcA⟩ := matPosRoots_cartanA (c.val - 1)
      have heq : (c.val - 1) * (c.val - 1 + 1) / 2 = (c.val - 1) * c.val / 2 := by
        congr 1; rw [show c.val - 1 + 1 = c.val by omega]
      exact ⟨hf.mpr hfA, hc.trans (hcA.trans heq)⟩
    have hJ2 : (posRoots (.A n hn) J₂).Finite ∧
        (posRoots (.A n hn) J₂).ncard = (n - c.val) * (n - c.val + 1) / 2 := by
      have hiso := cartanIso_A_interval hn (c.val + 1) (n - c.val) (by omega) (by omega) J₂
        (fun x => by
        simp only [J₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.A n hn) J₂ hiso
      obtain ⟨hfA, hcA⟩ := matPosRoots_cartanA (n - c.val)
      exact ⟨hf.mpr hfA, hc.trans hcA⟩
    rw [show ((Finset.univ.erase 0).erase c : Finset (Fin ((.A n hn : SimpleType).rank + 1))) =
        J₁ ∪ J₂ from hJ]
    have hu := posRoots_union_orth (.A n hn) hd ho hJ1.1 hJ2.1
    refine ⟨hu.1, ?_⟩
    dsimp [relDim]
    rw [h0.2, hu.2, hJ1.2, hJ2.2]
    have he1 : n * (n + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self n)
    have he2 : (c.val - 1) * c.val % 2 = 0 := by
      have : (c.val - 1) * c.val = (c.val - 1) * ((c.val - 1) + 1) := by
        rw [show c.val - 1 + 1 = c.val by omega]
      rw [this]; exact Nat.even_iff.mp (Nat.even_mul_succ_self (c.val - 1))
    have he3 : (n - c.val) * (n - c.val + 1) % 2 = 0 :=
      Nat.even_iff.mp (Nat.even_mul_succ_self (n - c.val))
    have halg : n * (n + 1) = (c.val - 1) * c.val + (n - c.val) * (n - c.val + 1) +
        2 * (c.val * (n + 1 - c.val)) := by
      zify [show 1 ≤ c.val by omega, show c.val ≤ n by omega, show c.val ≤ n + 1 by omega]
      ring
    have hdiv : n * (n + 1) / 2 =
        (c.val - 1) * c.val / 2 + (n - c.val) * (n - c.val + 1) / 2 + c.val * (n + 1 - c.val) := by
      omega
    zify [show c.val ≤ n + 1 by omega] at hdiv ⊢
    linarith
  have herase2 : ∀ a b : Fin (n + 1), a ≠ b →
      (posRoots (.A n hn) ((Finset.univ.erase a).erase b)).Finite ∧
      relDim (.A n hn) ((Finset.univ.erase a).erase b) =
        ((b - a).val : ℤ) * ((n + 1 - (b - a).val : ℕ) : ℤ) := by
    intro a b hab
    have hba0 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hmap : ((Finset.univ.erase (0 : Fin (n + 1))).erase (b - a)).map
        (Equiv.addLeft a).toEmbedding = (Finset.univ.erase a).erase b := by
      ext x
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.toEmbedding_apply]
      dsimp only [Equiv.addLeft]
      constructor
      · rintro ⟨y, ⟨hy1, hy0⟩, rfl⟩
        refine ⟨fun h => hy1 (by
          change a + y = b at h
          have : y = b - a := by
            calc y = (a + y) - a := (add_sub_cancel_left a y).symm
              _ = b - a := by rw [h]
          exact this),
          fun h => hy0 (by
            change a + y = a at h
            exact add_left_cancel (h.trans (add_zero a).symm))⟩
      · rintro ⟨hxb, hxa⟩
        refine ⟨x - a, ⟨fun h => hxb (by
          calc x = a + (x - a) := (add_sub_cancel a x).symm
            _ = a + (b - a) := by rw [h]
            _ = b := add_sub_cancel a b),
          fun h => hxa (eq_of_sub_eq_zero h)⟩, add_sub_cancel a x⟩
    have haut := posRoots_of_aut (.A n hn) (Equiv.addLeft a) (affineCartan_A_rot hn a)
      ((Finset.univ.erase 0).erase (b - a))
    rw [show (((Finset.univ.erase (0 : Fin ((.A n hn : SimpleType).rank + 1))).erase (b - a)).map
        (Equiv.addLeft a).toEmbedding) = (Finset.univ.erase a).erase b from hmap] at haut
    obtain ⟨hf, hr⟩ := herase2_0 (b - a) hba0
    refine ⟨haut.1.mpr hf, ?_⟩
    dsimp [relDim] at hr ⊢
    rw [haut.2]; exact hr
  have hprod_ge : ∀ k : ℕ, 1 ≤ k → k ≤ n → (n : ℤ) ≤ (k : ℤ) * ((n + 1 - k : ℕ) : ℤ) := by
    intro k hk1 hkn
    have : 0 ≤ ((k : ℤ) - 1) * ((n : ℤ) - (k : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have hcast : ((n + 1 - k : ℕ) : ℤ) = (n : ℤ) + 1 - (k : ℤ) := by omega
    rw [hcast]; nlinarith
  have hprod_eq : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (k : ℤ) * ((n + 1 - k : ℕ) : ℤ) = (n : ℤ) → k = 1 ∨ k = n := by
    intro k hk1 hkn heq
    have hcast : ((n + 1 - k : ℕ) : ℤ) = (n : ℤ) + 1 - (k : ℤ) := by omega
    rw [hcast] at heq
    have hfac : ((k : ℤ) - 1) * ((n : ℤ) - (k : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> omega
  constructor
  · intro J hJ
    obtain ⟨a, ha⟩ := exists_not_mem_of_ne_univ hJ
    by_cases hJa : J = Finset.univ.erase a
    · left; subst hJa; dsimp [relDim]; rw [h0.2, (herase1 a).2]; exact sub_self _
    · right
      have hex : ∃ b : Fin (n + 1), b ≠ a ∧ b ∉ J := by
        by_contra h; push Not at h
        apply hJa; ext x
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · simp [hxa, h x hxa]
      obtain ⟨b, hba, hb⟩ := hex
      have hsub : J ⊆ (Finset.univ.erase a).erase b := fun y hy => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hb (h ▸ hy), fun h => ha (h ▸ hy)⟩
      obtain ⟨hf, hr⟩ := herase2 a b hba.symm
      have hle : relDim (.A n hn) ((Finset.univ.erase a).erase b) ≤ relDim (.A n hn) J := by
        dsimp [relDim]; have := (posRoots_ncard_le (.A n hn) hsub hf).2; omega
      have hc1 : 1 ≤ (b - a).val := by
        have hne : b - a ≠ 0 := sub_ne_zero.mpr hba
        have : (b - a).val ≠ 0 := fun h => hne (Fin.ext h); omega
      have hcn : (b - a).val ≤ n := by omega
      dsimp [SimpleType.rank]
      linarith [hprod_ge (b - a).val hc1 hcn]
  · intro J
    constructor
    · rintro ⟨hJ, hmir⟩
      obtain ⟨a, ha⟩ := exists_not_mem_of_ne_univ hJ
      have hJa : J ≠ Finset.univ.erase a := by
        intro h; subst h; dsimp [relDim, SimpleType.rank] at hmir
        rw [h0.2, (herase1 a).2] at hmir; omega
      have hex : ∃ b : Fin (n + 1), b ≠ a ∧ b ∉ J := by
        by_contra h; push Not at h
        apply hJa; ext x
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · simp [hxa, h x hxa]
      obtain ⟨b, hba, hb⟩ := hex
      have hsub : J ⊆ (Finset.univ.erase a).erase b := fun y hy => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hb (h ▸ hy), fun h => ha (h ▸ hy)⟩
      obtain ⟨hf, hr⟩ := herase2 a b hba.symm
      have hc1 : 1 ≤ (b - a).val := by
        have hne : b - a ≠ 0 := sub_ne_zero.mpr hba
        have : (b - a).val ≠ 0 := fun h => hne (Fin.ext h); omega
      have hcn : (b - a).val ≤ n := by omega
      have hge := hprod_ge (b - a).val hc1 hcn
      have hJeq : J = (Finset.univ.erase a).erase b := by
        by_contra hne
        have hlt := (posRoots_ncard_lt (.A n hn) (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hf).2
        dsimp [relDim, SimpleType.rank] at hr hmir; omega
      rw [hJeq] at hmir
      dsimp [SimpleType.rank] at hmir
      have hpeq := hprod_eq (b - a).val hc1 hcn (hr.symm.trans hmir)
      have hex_adj : ∃ x : Fin (n + 1), J = (Finset.univ.erase x).erase (x + 1) := by
        rcases hpeq with h1 | hn'
        · have hb_eq : b = a + 1 := by
            have hba1 : b - a = 1 := Fin.ext (by
              rw [h1, fin_one_val (by omega)])
            calc b = a + (b - a) := (add_sub_cancel a b).symm
              _ = a + 1 := by rw [hba1]
          exact ⟨a, by rw [hJeq, hb_eq]⟩
        · have ha_eq : a = b + 1 := by
            have hba_n : (b - a) + 1 = 0 := Fin.ext (by
              rw [Fin.val_add, hn', fin_one_val (by omega),
                Nat.mod_self]; rfl)
            have : b + 1 - a = 0 := by rw [sub_add_eq_add_sub] at hba_n; exact hba_n
            exact (eq_of_sub_eq_zero this).symm
          refine ⟨b, ?_⟩
          rw [hJeq, ha_eq, Finset.erase_right_comm]
      obtain ⟨x, hx⟩ := hex_adj
      exact ⟨⟨x, hx⟩, by rw [hx]; exact cartanIso_A_adj_erase hn x⟩
    · rintro ⟨⟨a, rfl⟩, _⟩
      refine ⟨?_, ?_⟩
      · intro h
        have hmem : a ∈ (Finset.univ.erase a).erase (a + 1) := by rw [h]; exact Finset.mem_univ a
        simp at hmem
      · have hne : a ≠ a + 1 := by
          intro h
          have : (0 : Fin (n + 1)) = 1 := add_left_cancel ((add_zero a).trans h)
          have hv := congrArg Fin.val this
          rw [fin_one_val (by omega)] at hv
          dsimp at hv; omega
        have hba : (a + 1) - a = 1 := add_sub_cancel_left a 1
        obtain ⟨_, hr⟩ := herase2 a (a + 1) hne
        rw [hr, hba, fin_one_val (by omega)]
        dsimp [SimpleType.rank]; omega

/-! #### Classical Type `B_n` (`n ≥ 2`) -/

private lemma affineCartan_B_swap01 {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n + 1)) :
    affineCartan (.B n hn) (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) = affineCartan (.B n hn) i j := by
  have hval : ∀ x : Fin (n + 1), (Equiv.swap (0 : Fin (n + 1)) 1 x).val =
      if x.val = 0 then 1 else if x.val = 1 then 0 else x.val := by
    intro x
    have h1v : (1 : Fin (n + 1)).val = 1 := fin_one_val (by omega)
    by_cases h0 : x = 0
    · subst h0; rw [Equiv.swap_apply_left, Fin.val_zero, h1v]; simp
    · by_cases h1 : x = 1
      · subst h1; rw [Equiv.swap_apply_right, Fin.val_zero, h1v]; simp
      · have hv0 : x.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hv1 : x.val ≠ 1 := fun h => h1 (Fin.ext (by rw [h1v]; exact h))
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; simp [hv0, hv1]
  by_cases hn2 : n = 2
  · subst hn2
    have hall : ([0, 1, 2] : List (Fin 3)).all (fun a =>
        ([0, 1, 2] : List (Fin 3)).all (fun b =>
          decide ((affineCartan (.B 2 (by decide)) (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) : ℤ) =
            (affineCartan (.B 2 (by decide)) a b : ℤ)))) = true := by decide
    have hi : i ∈ ([0, 1, 2] : List (Fin 3)) := by fin_cases i <;> simp
    have hj : j ∈ ([0, 1, 2] : List (Fin 3)) := by fin_cases j <;> simp
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall i hi) j hj)
  · dsimp [affineCartan]; simp only [hn2, ↓reduceIte]
    have heq : (Equiv.swap (0 : Fin (n + 1)) 1 i = Equiv.swap 0 1 j) ↔ (i = j) :=
      (Equiv.swap 0 1).injective.eq_iff
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (mt heq.mp hij), if_neg hij, hval i, hval j]
      let si := if i.val = 0 then 1 else if i.val = 1 then 0 else i.val
      let sj := if j.val = 0 then 1 else if j.val = 1 then 0 else j.val
      have hsi : (i.val = 0 ∧ si = 1) ∨ (i.val = 1 ∧ si = 0) ∨ (2 ≤ i.val ∧ si = i.val) := by
        dsimp [si]
        by_cases h0 : i.val = 0
        · rw [if_pos h0]; exact Or.inl ⟨h0, rfl⟩
        · rw [if_neg h0]; by_cases h1 : i.val = 1
          · rw [if_pos h1]; exact Or.inr (Or.inl ⟨h1, rfl⟩)
          · rw [if_neg h1]; exact Or.inr (Or.inr ⟨by omega, rfl⟩)
      have hsj : (j.val = 0 ∧ sj = 1) ∨ (j.val = 1 ∧ sj = 0) ∨ (2 ≤ j.val ∧ sj = j.val) := by
        dsimp [sj]
        by_cases h0 : j.val = 0
        · rw [if_pos h0]; exact Or.inl ⟨h0, rfl⟩
        · rw [if_neg h0]; by_cases h1 : j.val = 1
          · rw [if_pos h1]; exact Or.inr (Or.inl ⟨h1, rfl⟩)
          · rw [if_neg h1]; exact Or.inr (Or.inr ⟨by omega, rfl⟩)
      have hc1 : (si = n - 1 ∧ sj = n) ↔ (i.val = n - 1 ∧ j.val = n) := by
        rcases hsi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases hsj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hc2 : (si = n ∧ sj = n - 1) ↔ (i.val = n ∧ j.val = n - 1) := by
        rcases hsi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases hsj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hc3 : ((si = 0 ∧ sj = 2) ∨ (sj = 0 ∧ si = 2) ∨
          (1 ≤ si ∧ si < n - 1 ∧ sj = si + 1) ∨
          (1 ≤ sj ∧ sj < n - 1 ∧ si = sj + 1)) ↔
          ((i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) ∨
          (1 ≤ i.val ∧ i.val < n - 1 ∧ j.val = i.val + 1) ∨
          (1 ≤ j.val ∧ j.val < n - 1 ∧ i.val = j.val + 1)) := by
        rcases hsi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases hsj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      change (if si = n - 1 ∧ sj = n then -1
        else if si = n ∧ sj = n - 1 then -2
        else if (si = 0 ∧ sj = 2) ∨ (sj = 0 ∧ si = 2) ∨
          (1 ≤ si ∧ si < n - 1 ∧ sj = si + 1) ∨
          (1 ≤ sj ∧ sj < n - 1 ∧ si = sj + 1) then -1 else 0) = _
      simp only [hc1, hc2, hc3]

private lemma cartanIso_B_tail {n : ℕ} (hn : 2 ≤ n) (lo : ℕ) (hlo1 : 1 ≤ lo) (hlo2 : lo + 2 ≤ n + 1)
    (J : Finset (Fin (n + 1))) (hJ : ∀ x : Fin (n + 1), x ∈ J ↔ lo ≤ x.val) :
    CartanIso (leviCartan (.B n hn) J) (cartanB (n + 1 - lo)) := by
  let m := n + 1 - lo
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  refine cartanIso_of_fn (.B n hn) J
    (fun k : Fin m => (⟨lo + k.val, by omega⟩ : Fin (n + 1))) (cartanB m)
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun k => (hJ _).mpr (by dsimp; omega))
    (fun x hx => ⟨⟨x.val - lo, by have := (hJ x).mp hx; omega⟩,
      Fin.ext (by have := (hJ x).mp hx; dsimp; omega)⟩)
    (fun a b => ?_)
  have heq : ((⟨lo + a.val, by omega⟩ : Fin (n + 1)) = ⟨lo + b.val, by omega⟩) ↔ (a = b) := by
    constructor <;> intro h <;>
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
  by_cases hn2 : n = 2
  · subst hn2
    have hlo_eq : lo = 1 := by omega
    subst hlo_eq
    dsimp only [m] at a b ⊢
    fin_cases a <;> fin_cases b <;> simp [affineCartan, cartanB]
  · dsimp [affineCartan, cartanB]
    simp only [hn2, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (mt heq.mp hab), if_neg hab]
      have hc1 : (lo + a.val = n - 1 ∧ lo + b.val = n) ↔ (a.val + 2 = m ∧ b.val + 1 = m) := by
        dsimp [m]; omega
      have hc2 : (lo + a.val = n ∧ lo + b.val = n - 1) ↔ (a.val + 1 = m ∧ b.val + 2 = m) := by
        dsimp [m]; omega
      have hc3 : ((lo + a.val = 0 ∧ lo + b.val = 2) ∨ (lo + b.val = 0 ∧ lo + a.val = 2) ∨
          (1 ≤ lo + a.val ∧ lo + a.val < n - 1 ∧ lo + b.val = lo + a.val + 1) ∨
          (1 ≤ lo + b.val ∧ lo + b.val < n - 1 ∧ lo + a.val = lo + b.val + 1)) ↔
          ((a.val + 2 < m ∧ b.val = a.val + 1) ∨ (b.val + 2 < m ∧ a.val = b.val + 1)) := by
        dsimp [m]; omega
      simp only [hc1, hc2, hc3]

private lemma cartanIso_B_head {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (J : Finset (Fin (n + 1))) (hJ : ∀ x : Fin (n + 1), x ∈ J ↔ x.val < m) :
    CartanIso (leviCartan (.B n hn) J) (cartanD m) := by
  refine cartanIso_of_fn (.B n hn) J
    (fun k : Fin m => (⟨k.val, by omega⟩ : Fin (n + 1))) (cartanD m)
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this))
    (fun k => (hJ _).mpr k.isLt)
    (fun x hx => ⟨⟨x.val, (hJ x).mp hx⟩, Fin.ext rfl⟩)
    (fun a b => ?_)
  have heq : ((⟨a.val, by omega⟩ : Fin (n + 1)) = ⟨b.val, by omega⟩) ↔ (a = b) := by
    constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; exact this)
  by_cases hn2 : n = 2
  · subst hn2
    have hm_eq : m = 2 := by omega
    subst hm_eq
    fin_cases a <;> fin_cases b <;> simp [affineCartan, cartanD, simplyLacedMatrix]
  · dsimp [affineCartan, cartanD, simplyLacedMatrix]
    simp only [hn2, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (mt heq.mp hab), if_neg hab]
      have h1 : ¬(a.val = n - 1 ∧ b.val = n) := by omega
      have h2 : ¬(a.val = n ∧ b.val = n - 1) := by omega
      rw [if_neg h1, if_neg h2]
      have h3 : ((a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
          (1 ≤ a.val ∧ a.val < n - 1 ∧ b.val = a.val + 1) ∨
          (1 ≤ b.val ∧ b.val < n - 1 ∧ a.val = b.val + 1)) ↔
          (((a.val = 0 ∧ b.val = 2) ∨ 1 ≤ a.val ∧ a.val + 1 < m ∧ b.val = a.val + 1) ∨
          ((b.val = 0 ∧ a.val = 2) ∨ 1 ≤ b.val ∧ b.val + 1 < m ∧ a.val = b.val + 1)) := by omega
      simp only [h3]

private lemma bound_split_B (n : ℕ) (hn : 2 ≤ n) :
    (∀ J, J ≠ Finset.univ →
      relDim (.B n hn) J = 0 ∨ ((.B n hn : SimpleType).rank : ℤ) ≤ relDim (.B n hn) J) ∧
    (∀ J, IsMiraculous (.B n hn) J ↔ SplitMiraculousSpec (.B n hn) J) := by
  have h0 : (posRoots (.B n hn) (Finset.univ.erase 0)).Finite ∧
      (posRoots (.B n hn) (Finset.univ.erase 0)).ncard = n * n := by
    have hiso := cartanIso_B_tail hn 1 (le_refl 1) (by omega) (Finset.univ.erase 0) (fun x => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hx; have : x.val ≠ 0 := fun h => hx (Fin.ext h); omega
      · intro h hx; subst hx; dsimp at h; omega)
    have heq : n + 1 - 1 = n := by omega
    rw [heq] at hiso
    obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.B n hn) _ hiso
    obtain ⟨hfB, hcB⟩ := matPosRoots_cartanB hn
    exact ⟨hf.mpr hfB, hc.trans hcB⟩
  have h1 : (posRoots (.B n hn) (Finset.univ.erase 1)).Finite ∧
      (posRoots (.B n hn) (Finset.univ.erase 1)).ncard = n * n := by
    have hmap : (Finset.univ.erase (0 : Fin (n + 1))).map (Equiv.swap 0 1).toEmbedding =
        Finset.univ.erase 1 := by
      ext x
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, hy0, rfl⟩; intro h; apply hy0
        exact (Equiv.swap (0 : Fin (n + 1)) 1).injective (h.trans (Equiv.swap_apply_left 0 1).symm)
      · intro hx1
        refine ⟨Equiv.swap 0 1 x, fun h => hx1 ?_, Equiv.swap_apply_self 0 1 x⟩
        calc x = Equiv.swap 0 1 (Equiv.swap 0 1 x) := (Equiv.swap_apply_self 0 1 x).symm
          _ = Equiv.swap 0 1 0 := by rw [h]
          _ = 1 := Equiv.swap_apply_left 0 1
    have haut := posRoots_of_aut (.B n hn) (Equiv.swap 0 1) (affineCartan_B_swap01 hn)
      (Finset.univ.erase 0)
    rw [show (Finset.univ.erase (0 : Fin ((.B n hn : SimpleType).rank + 1))).map
        (Equiv.swap 0 1).toEmbedding = Finset.univ.erase 1 from hmap] at haut
    exact ⟨haut.1.mpr h0.1, haut.2.trans h0.2⟩
  let Jn : Finset (Fin (n + 1)) := Finset.univ.erase ⟨n, by omega⟩
  have hJn_mem : ∀ x : Fin (n + 1), x ∈ Jn ↔ x.val ≠ n := fun x => by
    simp only [Jn, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h hv => h (Fin.ext hv), fun h he => h (congrArg Fin.val he)⟩
  have hJn_iso : CartanIso (leviCartan (.B n hn) Jn) (cartanD n) :=
    cartanIso_B_head hn n hn (le_refl n) Jn (fun x => by rw [hJn_mem]; omega)
  have hJn : (posRoots (.B n hn) Jn).Finite ∧ (posRoots (.B n hn) Jn).ncard = n * (n - 1) := by
    obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.B n hn) Jn hJn_iso
    obtain ⟨hfD, hcD⟩ := matPosRoots_cartanD hn
    exact ⟨hf.mpr hfD, hc.trans hcD⟩
  have hJn_rel : relDim (.B n hn) Jn = (n : ℤ) := by
    dsimp [relDim]; rw [h0.2, hJn.2]
    zify [show 1 ≤ n by omega]; ring
  have h01 : (posRoots (.B n hn) ((Finset.univ.erase 0).erase 1)).Finite ∧
      (posRoots (.B n hn) ((Finset.univ.erase 0).erase 1)).ncard = (n - 1) * (n - 1) := by
    have hmem : ∀ x : Fin (n + 1), x ∈ (Finset.univ.erase 0).erase 1 ↔ 2 ≤ x.val := fun x => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hx1, hx0⟩
        have hv0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
        have hv1 : x.val ≠ 1 := fun h => hx1 (Fin.ext (by
          rw [fin_one_val (by omega)]; exact h))
        omega
      · intro h
        exact ⟨fun he => by
          have hv := congrArg Fin.val he
          rw [fin_one_val (by omega)] at hv; omega,
          fun he => by have hv := congrArg Fin.val he; dsimp at hv; omega⟩
    by_cases hn2 : n = 2
    · subst hn2
      have h1' := posRoots_of_list (.B 2 (by decide)) ((Finset.univ.erase 0).erase 1) [2]
        (cartanA 1) (by decide) (by decide) (by decide) (matPosRoots_cartanA 1)
      simpa using h1'
    · have hiso := cartanIso_B_tail hn 2 (by omega) (by omega)
        ((Finset.univ.erase 0).erase 1) hmem
      have heq : n + 1 - 2 = n - 1 := by omega
      rw [heq] at hiso
      obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.B n hn) _ hiso
      obtain ⟨hfB, hcB⟩ := matPosRoots_cartanB (show 2 ≤ n - 1 by omega)
      exact ⟨hf.mpr hfB, hc.trans hcB⟩
  have hmid : ∀ x : Fin (n + 1), 2 ≤ x.val → x.val < n →
      (posRoots (.B n hn) (Finset.univ.erase x)).Finite ∧
      (n : ℤ) < relDim (.B n hn) (Finset.univ.erase x) := by
    intro x hx2 hxn
    let J₁ := Finset.univ.filter (fun y : Fin (n + 1) => y.val < x.val)
    let J₂ := Finset.univ.filter (fun y : Fin (n + 1) => x.val < y.val)
    have hU : Finset.univ.erase x = J₁ ∪ J₂ := by
      ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
        Finset.mem_filter, J₁, J₂]
      constructor
      · intro h; have : y.val ≠ x.val := fun he => h (Fin.ext he); omega
      · rintro (h | h) he <;> (subst he; omega)
    have hd : Disjoint J₁ J₂ := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have ho : ∀ i ∈ J₁, ∀ j ∈ J₂,
        affineCartan (.B n hn) i j = 0 ∧ affineCartan (.B n hn) j i = 0 := by
      intro i hi j hj
      simp only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hn2 : n ≠ 2 := by omega
      dsimp [affineCartan]; simp only [hn2, ↓reduceIte]
      have hij : i ≠ j := fun h => by subst h; omega
      have hji : j ≠ i := hij.symm
      refine ⟨?_, ?_⟩
      · rw [if_neg hij, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [if_neg hji, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hJ1 : (posRoots (.B n hn) J₁).Finite ∧
        (posRoots (.B n hn) J₁).ncard = x.val * (x.val - 1) := by
      have hiso := cartanIso_B_head hn x.val hx2 (by omega) J₁
        (fun y => by simp [J₁])
      obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.B n hn) J₁ hiso
      obtain ⟨hfD, hcD⟩ := matPosRoots_cartanD hx2
      exact ⟨hf.mpr hfD, hc.trans hcD⟩
    have hJ2 : (posRoots (.B n hn) J₂).Finite ∧
        (posRoots (.B n hn) J₂).ncard = (n - x.val) * (n - x.val) := by
      by_cases hlast : x.val + 1 = n
      · have hiso : CartanIso (leviCartan (.B n hn) J₂) (cartanA 1) :=
          cartanIso_of_fn (.B n hn) J₂ (fun _ : Fin 1 => (⟨n, by omega⟩ : Fin (n + 1))) (cartanA 1)
            (fun a b _ => Subsingleton.elim a b)
            (fun _ => by simp [J₂]; omega)
            (fun y hy => ⟨0, Fin.ext (by
              simp only [J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy; dsimp; omega)⟩)
            (fun a b => by
              have : a = b := Subsingleton.elim a b; subst this
              by_cases hn2 : n = 2 <;> simp [affineCartan, cartanA, simplyLacedMatrix, hn2])
        obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.B n hn) J₂ hiso
        obtain ⟨hfA, hcA⟩ := matPosRoots_cartanA 1
        refine ⟨hf.mpr hfA, hc.trans (hcA.trans ?_)⟩
        rw [show n - x.val = 1 by omega]
      · have hiso := cartanIso_B_tail hn (x.val + 1) (by omega) (by omega) J₂ (fun y => by
          simp only [J₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        have heq : n + 1 - (x.val + 1) = n - x.val := by omega
        rw [heq] at hiso
        obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.B n hn) J₂ hiso
        obtain ⟨hfB, hcB⟩ := matPosRoots_cartanB (show 2 ≤ n - x.val by omega)
        exact ⟨hf.mpr hfB, hc.trans hcB⟩
    rw [show (Finset.univ.erase x : Finset (Fin ((.B n hn : SimpleType).rank + 1))) =
        J₁ ∪ J₂ from hU]
    have hu := posRoots_union_orth (.B n hn) hd ho hJ1.1 hJ2.1
    refine ⟨hu.1, ?_⟩
    dsimp [relDim]; rw [h0.2, hu.2, hJ1.2, hJ2.2]
    have : ((n : ℤ) * n - (x.val : ℤ) * ((x.val : ℤ) - 1) -
        ((n : ℤ) - x.val) * ((n : ℤ) - x.val)) - n =
        (2 * (x.val : ℤ) - 1) * ((n : ℤ) - x.val) := by ring
    have hpos : 0 < (2 * (x.val : ℤ) - 1) * ((n : ℤ) - x.val) :=
      mul_pos (by omega) (by omega)
    zify [show 1 ≤ x.val by omega, show x.val ≤ n by omega]
    linarith
  have hclass : ∀ J : Finset (Fin (n + 1)), J ≠ Finset.univ →
      relDim (.B n hn) J = 0 ∨ J = Jn ∨ (n : ℤ) < relDim (.B n hn) J := by
    intro J hJ
    by_cases hmid_ex : ∃ x : Fin (n + 1), 2 ≤ x.val ∧ x.val < n ∧ x ∉ J
    · right; right
      obtain ⟨x, hx2, hxn, hxJ⟩ := hmid_ex
      have hsub : J ⊆ Finset.univ.erase x :=
        fun y hy => Finset.mem_erase.mpr ⟨fun h => hxJ (h ▸ hy), Finset.mem_univ _⟩
      obtain ⟨hf, hgt⟩ := hmid x hx2 hxn
      have hle : relDim (.B n hn) (Finset.univ.erase x) ≤ relDim (.B n hn) J := by
        dsimp [relDim]; have := (posRoots_ncard_le (.B n hn) hsub hf).2; omega
      linarith
    · push Not at hmid_ex
      by_cases hnm : (⟨n, by omega⟩ : Fin (n + 1)) ∉ J
      · have hsub : J ⊆ Jn := fun y hy =>
          Finset.mem_erase.mpr ⟨fun h => hnm (h ▸ hy), Finset.mem_univ _⟩
        by_cases hJeq : J = Jn
        · exact Or.inr (Or.inl hJeq)
        · right; right
          have hgt := relDim_gt_of_ssubset (.B n hn) h0.2
            (ssubset_iff_subset_ne.mpr ⟨hsub, hJeq⟩) hJn.1 hJn.2
          zify [show 1 ≤ n by omega] at hgt; nlinarith
      · push Not at hnm
        by_cases h0m : (0 : Fin (n + 1)) ∈ J <;> by_cases h1m : (1 : Fin (n + 1)) ∈ J
        · exfalso; apply hJ; ext y
          by_cases hy0 : y.val = 0
          · have : y = 0 := Fin.ext hy0; subst this; simp [h0m]
          · by_cases hy1 : y.val = 1
            · have : y = 1 := Fin.ext (by
                rw [fin_one_val (by omega)]; exact hy1)
              subst this; simp [h1m]
            · by_cases hyn : y.val = n
              · have hy_eq : y = ⟨n, by omega⟩ := Fin.ext hyn; rw [hy_eq]; simp [hnm]
              · simp [hmid_ex y (by omega) (by omega)]
        · left
          have hJeq : J = Finset.univ.erase 1 := by
            ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            by_cases hy0 : y.val = 0
            · have : y = 0 := Fin.ext hy0; subst this; simp [h0m, show n ≠ 0 by omega]
            · by_cases hy1 : y.val = 1
              · have : y = 1 := Fin.ext (by
                  rw [fin_one_val (by omega)]; exact hy1)
                subst this; simp [h1m]
              · by_cases hyn : y.val = n
                · have hy_eq : y = ⟨n, by omega⟩ := Fin.ext hyn; rw [hy_eq]
                  have hne1 : (⟨n, by omega⟩ : Fin (n + 1)) ≠ 1 := fun h => by
                    have := congrArg Fin.val h
                    rw [fin_one_val (by omega)] at this
                    dsimp at this; omega
                  simp [hnm, hne1]
                · have hne1 : y ≠ 1 := fun h => hy1 (by
                    rw [h, fin_one_val (by omega)])
                  simp [hne1, hmid_ex y (by omega) (by omega)]
          rw [hJeq]; dsimp [relDim]; rw [h0.2, h1.2]; exact sub_self _
        · left
          have hJeq : J = Finset.univ.erase 0 := by
            ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            by_cases hy0 : y.val = 0
            · have : y = 0 := Fin.ext hy0; subst this; simp [h0m]
            · by_cases hy1 : y.val = 1
              · have : y = 1 := Fin.ext (by
                  rw [fin_one_val (by omega)]; exact hy1)
                subst this; simp [h1m, show n ≠ 0 by omega]
              · by_cases hyn : y.val = n
                · have hy_eq : y = ⟨n, by omega⟩ := Fin.ext hyn; rw [hy_eq]
                  have hne0 : (⟨n, by omega⟩ : Fin (n + 1)) ≠ 0 := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [hnm, hne0]
                · have hne0 : y ≠ 0 := fun h => hy0 (congrArg Fin.val h)
                  simp [hne0, hmid_ex y (by omega) (by omega)]
          rw [hJeq]; simp [relDim]
        · right; right
          have hsub : J ⊆ (Finset.univ.erase 0).erase 1 := fun y hy => by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => h1m (h ▸ hy), fun h => h0m (h ▸ hy)⟩
          have hge := relDim_ge_of_subset (.B n hn) h0.2 hsub h01.1 h01.2
          zify [show 1 ≤ n by omega] at hge; nlinarith
  refine ⟨fun J hJ => ?_, fun J => ?_⟩
  · rcases hclass J hJ with h | rfl | h
    · exact Or.inl h
    · right; dsimp [SimpleType.rank]; linarith [hJn_rel]
    · right; dsimp [SimpleType.rank]; omega
  · constructor
    · rintro ⟨hJ, hmir⟩
      rcases hclass J hJ with h | rfl | h
      · dsimp [SimpleType.rank] at hmir; omega
      · exact ⟨hJn_mem, hJn_iso⟩
      · dsimp [SimpleType.rank] at hmir; omega
    · rintro ⟨hmem, _⟩
      have hJeq : J = Jn := by ext x; rw [hmem x, hJn_mem x]
      subst hJeq
      refine ⟨?_, ?_⟩
      · intro h
        have : (⟨n, by omega⟩ : Fin (n + 1)) ∈ Jn := by rw [h]; exact Finset.mem_univ _
        simp [Jn] at this
      · dsimp [SimpleType.rank]; exact hJn_rel

/-! #### Classical Type `C_n` (`n ≥ 2`) -/

private def revFin (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun i := ⟨n - i.val, by omega⟩
  invFun i := ⟨n - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

private lemma affineCartan_C_rev {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n + 1)) :
    affineCartan (.C n hn) (revFin n i) (revFin n j) = affineCartan (.C n hn) i j := by
  dsimp [affineCartan, revFin]
  have heq : ((⟨n - i.val, by omega⟩ : Fin (n + 1)) = ⟨n - j.val, by omega⟩) ↔ (i = j) := by
    constructor <;> intro h <;>
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg (mt heq.mp hij), if_neg hij]
    have h1 : (n - i.val = 0 ∧ n - j.val = 1 ∨ n - i.val = n ∧ n - j.val = n - 1) ↔
        (i.val = 0 ∧ j.val = 1 ∨ i.val = n ∧ j.val = n - 1) := by omega
    have h2 : (n - i.val = 1 ∧ n - j.val = 0 ∨ n - i.val = n - 1 ∧ n - j.val = n) ↔
        (i.val = 1 ∧ j.val = 0 ∨ i.val = n - 1 ∧ j.val = n) := by omega
    have h3 : (1 ≤ n - i.val ∧ n - i.val < n - 1 ∧ n - j.val = n - i.val + 1 ∨
        1 ≤ n - j.val ∧ n - j.val < n - 1 ∧ n - i.val = n - j.val + 1) ↔
        (1 ≤ i.val ∧ i.val < n - 1 ∧ j.val = i.val + 1 ∨
        1 ≤ j.val ∧ j.val < n - 1 ∧ i.val = j.val + 1) := by omega
    simp only [h1, h2, h3]

private lemma cartanIso_C_tail {n : ℕ} (hn : 2 ≤ n) (lo : ℕ) (hlo1 : 1 ≤ lo) (hlo2 : lo + 2 ≤ n + 1)
    (J : Finset (Fin (n + 1))) (hJ : ∀ x : Fin (n + 1), x ∈ J ↔ lo ≤ x.val) :
    CartanIso (leviCartan (.C n hn) J) (cartanC (n + 1 - lo)) := by
  let m := n + 1 - lo
  refine cartanIso_of_fn (.C n hn) J
    (fun k : Fin m => (⟨lo + k.val, by omega⟩ : Fin (n + 1))) (cartanC m)
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun k => (hJ _).mpr (by dsimp; omega))
    (fun x hx => ⟨⟨x.val - lo, by have := (hJ x).mp hx; omega⟩,
      Fin.ext (by have := (hJ x).mp hx; dsimp; omega)⟩)
    (fun a b => ?_)
  dsimp [affineCartan, cartanC]
  have heq : ((⟨lo + a.val, by omega⟩ : Fin (n + 1)) = ⟨lo + b.val, by omega⟩) ↔ (a = b) := by
    constructor <;> intro h <;>
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg (mt heq.mp hab), if_neg hab]
    have h1 : (lo + a.val = 0 ∧ lo + b.val = 1 ∨ lo + a.val = n ∧ lo + b.val = n - 1) ↔
        (a.val + 1 = m ∧ b.val + 2 = m) := by dsimp [m]; omega
    have h2 : (lo + a.val = 1 ∧ lo + b.val = 0 ∨ lo + a.val = n - 1 ∧ lo + b.val = n) ↔
        (a.val + 2 = m ∧ b.val + 1 = m) := by dsimp [m]; omega
    have h3 : (1 ≤ lo + a.val ∧ lo + a.val < n - 1 ∧ lo + b.val = lo + a.val + 1 ∨
        1 ≤ lo + b.val ∧ lo + b.val < n - 1 ∧ lo + a.val = lo + b.val + 1) ↔
        (a.val + 2 < m ∧ b.val = a.val + 1 ∨ b.val + 2 < m ∧ a.val = b.val + 1) := by
      dsimp [m]; omega
    by_cases hc1 : a.val + 1 = m ∧ b.val + 2 = m
    · have hc2 : ¬(a.val + 2 = m ∧ b.val + 1 = m) := by omega
      rw [if_pos (h1.mpr hc1), if_neg hc2, if_pos hc1]
    · by_cases hc2 : a.val + 2 = m ∧ b.val + 1 = m
      · rw [if_neg (mt h1.mp hc1), if_pos (h2.mpr hc2), if_pos hc2]
      · rw [if_neg (mt h1.mp hc1), if_neg (mt h2.mp hc2), if_neg hc2, if_neg hc1]
        simp only [h3]

private lemma bound_split_C (n : ℕ) (hn : 2 ≤ n) :
    (∀ J, J ≠ Finset.univ →
      relDim (.C n hn) J = 0 ∨ ((.C n hn : SimpleType).rank : ℤ) ≤ relDim (.C n hn) J) ∧
    (∀ J, IsMiraculous (.C n hn) J ↔ SplitMiraculousSpec (.C n hn) J) := by
  have h0 : (posRoots (.C n hn) (Finset.univ.erase 0)).Finite ∧
      (posRoots (.C n hn) (Finset.univ.erase 0)).ncard = n * n := by
    have hiso := cartanIso_C_tail hn 1 (le_refl 1) (by omega) (Finset.univ.erase 0) (fun x => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hx; have : x.val ≠ 0 := fun h => hx (Fin.ext h); omega
      · intro h hx; subst hx; dsimp at h; omega)
    have heq : n + 1 - 1 = n := by omega
    rw [heq] at hiso
    obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.C n hn) _ hiso
    obtain ⟨hfC, hcC⟩ := matPosRoots_cartanC hn
    exact ⟨hf.mpr hfC, hc.trans hcC⟩
  have hn_hyp : (posRoots (.C n hn) (Finset.univ.erase (⟨n, by omega⟩ : Fin (n + 1)))).Finite ∧
      (posRoots (.C n hn) (Finset.univ.erase (⟨n, by omega⟩ : Fin (n + 1)))).ncard = n * n := by
    have hmap : (Finset.univ.erase (0 : Fin (n + 1))).map (revFin n).toEmbedding =
        Finset.univ.erase ⟨n, by omega⟩ := by
      ext x
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, hy0, rfl⟩; intro h; apply hy0
        have := congrArg Fin.val h; dsimp [revFin] at this
        exact Fin.ext (by rw [Fin.val_zero]; omega)
      · intro hxn
        refine ⟨revFin n x, fun h => hxn ?_, (revFin n).apply_symm_apply x⟩
        have := congrArg Fin.val h; dsimp [revFin] at this
        exact Fin.ext (by dsimp; omega)
    have haut := posRoots_of_aut (.C n hn) (revFin n) (affineCartan_C_rev hn) (Finset.univ.erase 0)
    rw [show (Finset.univ.erase (0 : Fin ((.C n hn : SimpleType).rank + 1))).map
        (revFin n).toEmbedding = Finset.univ.erase ⟨n, by omega⟩ from hmap] at haut
    exact ⟨haut.1.mpr h0.1, haut.2.trans h0.2⟩
  have h0n : (posRoots (.C n hn)
      ((Finset.univ.erase (0 : Fin (n + 1))).erase (⟨n, by omega⟩ : Fin (n + 1)))).Finite ∧
      (posRoots (.C n hn)
        ((Finset.univ.erase (0 : Fin (n + 1))).erase (⟨n, by omega⟩ : Fin (n + 1)))).ncard =
        (n - 1) * n / 2 := by
    have hiso : CartanIso (leviCartan (.C n hn)
        ((Finset.univ.erase (0 : Fin (n + 1))).erase (⟨n, by omega⟩ : Fin (n + 1))))
        (cartanA (n - 1)) :=
      cartanIso_of_fn (.C n hn) _
        (fun k : Fin (n - 1) => (⟨k.val + 1, by omega⟩ : Fin (n + 1))) (cartanA (n - 1))
        (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun k => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩)
        (fun x hx => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
          have hv0 : x.val ≠ 0 := fun h => hx.2 (Fin.ext h)
          have hvn : x.val ≠ n := fun h => hx.1 (Fin.ext h)
          have hxlt : x.val < n + 1 := x.isLt
          exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩)
        (fun a b => by
          dsimp [affineCartan, cartanA, simplyLacedMatrix]
          have heq : ((⟨a.val + 1, by omega⟩ : Fin (n + 1)) = ⟨b.val + 1, by omega⟩) ↔ (a = b) := by
            constructor <;> intro h <;>
              exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
          by_cases hab : a = b
          · subst hab; simp
          · rw [if_neg (mt heq.mp hab), if_neg hab]
            have h1 :
                ¬(a.val + 1 = 0 ∧ b.val + 1 = 1 ∨ a.val + 1 = n ∧ b.val + 1 = n - 1) := by omega
            have h2 :
                ¬(a.val + 1 = 1 ∧ b.val + 1 = 0 ∨ a.val + 1 = n - 1 ∧ b.val + 1 = n) := by omega
            have h3 : (1 ≤ a.val + 1 ∧ a.val + 1 < n - 1 ∧ b.val + 1 = a.val + 1 + 1 ∨
                1 ≤ b.val + 1 ∧ b.val + 1 < n - 1 ∧ a.val + 1 = b.val + 1 + 1) ↔
                (b.val = a.val + 1 ∨ a.val = b.val + 1) := by omega
            rw [if_neg h1, if_neg h2]; simp only [h3])
    obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.C n hn) _ hiso
    obtain ⟨hfA, hcA⟩ := matPosRoots_cartanA (n - 1)
    exact ⟨hf.mpr hfA, hc.trans (hcA.trans (by rw [show n - 1 + 1 = n by omega]))⟩
  have hmid : ∀ x : Fin (n + 1), 1 ≤ x.val → x.val < n →
      (posRoots (.C n hn) (Finset.univ.erase x)).Finite ∧
      relDim (.C n hn) (Finset.univ.erase x) = 2 * (x.val : ℤ) * ((n : ℤ) - x.val) := by
    intro x hx1 hxn
    let J₁ := Finset.univ.filter (fun y : Fin (n + 1) => y.val < x.val)
    let J₂ := Finset.univ.filter (fun y : Fin (n + 1) => x.val < y.val)
    have hU : Finset.univ.erase x = J₁ ∪ J₂ := by
      ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
        Finset.mem_filter, J₁, J₂]
      constructor
      · intro h; have : y.val ≠ x.val := fun he => h (Fin.ext he); omega
      · rintro (h | h) he <;> (subst he; omega)
    have hd : Disjoint J₁ J₂ := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have ho : ∀ i ∈ J₁, ∀ j ∈ J₂,
        affineCartan (.C n hn) i j = 0 ∧ affineCartan (.C n hn) j i = 0 := by
      intro i hi j hj
      simp only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      dsimp [affineCartan]
      have hij : i ≠ j := fun h => by subst h; omega
      have hji : j ≠ i := hij.symm
      refine ⟨?_, ?_⟩
      · rw [if_neg hij, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [if_neg hji, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have htail_cnt : ∀ lo : ℕ, 1 ≤ lo → lo ≤ n →
        let K := Finset.univ.filter (fun y : Fin (n + 1) => lo ≤ y.val)
        (posRoots (.C n hn) K).Finite ∧
        (posRoots (.C n hn) K).ncard = (n + 1 - lo) * (n + 1 - lo) := by
      intro lo hlo1 hlon K
      by_cases hlast : lo = n
      · subst lo
        have hiso : CartanIso (leviCartan (.C n hn) K) (cartanA 1) :=
          cartanIso_of_fn (.C n hn) K (fun _ : Fin 1 => (⟨n, by omega⟩ : Fin (n + 1))) (cartanA 1)
            (fun a b _ => Subsingleton.elim a b)
            (fun _ => by simp [K])
            (fun y hy => ⟨0, Fin.ext (by
              simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hy; dsimp; omega)⟩)
            (fun a b => by
              have : a = b := Subsingleton.elim a b; subst this
              simp [affineCartan, cartanA, simplyLacedMatrix])
        obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.C n hn) K hiso
        obtain ⟨hfA, hcA⟩ := matPosRoots_cartanA 1
        refine ⟨hf.mpr hfA, hc.trans (hcA.trans ?_)⟩
        rw [show n + 1 - n = 1 by omega]
      · have hiso := cartanIso_C_tail hn lo hlo1 (by omega) K (fun y => by simp [K])
        obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.C n hn) K hiso
        obtain ⟨hfC, hcC⟩ := matPosRoots_cartanC (show 2 ≤ n + 1 - lo by omega)
        exact ⟨hf.mpr hfC, hc.trans hcC⟩
    have hJ2 : (posRoots (.C n hn) J₂).Finite ∧
        (posRoots (.C n hn) J₂).ncard = (n - x.val) * (n - x.val) := by
      have hK := htail_cnt (x.val + 1) (by omega) (by omega)
      have hEq : Finset.univ.filter (fun y : Fin (n + 1) => x.val + 1 ≤ y.val) = J₂ := by
        ext y; simp only [J₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hEq, show n + 1 - (x.val + 1) = n - x.val by omega] at hK
      exact hK
    have hJ1 : (posRoots (.C n hn) J₁).Finite ∧
        (posRoots (.C n hn) J₁).ncard = x.val * x.val := by
      let K := Finset.univ.filter (fun y : Fin (n + 1) => n + 1 - x.val ≤ y.val)
      have hK := htail_cnt (n + 1 - x.val) (by omega) (by omega)
      have hmap : K.map (revFin n).toEmbedding = J₁ := by
        ext y; simp only [Finset.mem_map, K, J₁, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨z, hz, rfl⟩; dsimp [revFin]; omega
        · intro hy; refine ⟨revFin n y, ?_, (revFin n).apply_symm_apply y⟩
          dsimp [revFin]; omega
      have haut := posRoots_of_aut (.C n hn) (revFin n) (affineCartan_C_rev hn) K
      rw [show (K : Finset (Fin ((.C n hn : SimpleType).rank + 1))).map
          (revFin n).toEmbedding = J₁ from hmap] at haut
      refine ⟨haut.1.mpr hK.1, haut.2.trans (hK.2.trans ?_)⟩
      rw [show n + 1 - (n + 1 - x.val) = x.val by omega]
    rw [show (Finset.univ.erase x : Finset (Fin ((.C n hn : SimpleType).rank + 1))) =
        J₁ ∪ J₂ from hU]
    have hu := posRoots_union_orth (.C n hn) hd ho hJ1.1 hJ2.1
    refine ⟨hu.1, ?_⟩
    dsimp [relDim]; rw [h0.2, hu.2, hJ1.2, hJ2.2]
    zify [show x.val ≤ n by omega]; ring
  have hC2_iso : n = 2 → CartanIso (leviCartan (.C n hn) (Finset.univ.erase 1)) (cartanD 2) := by
    rintro rfl
    have haux : CartanIso (leviCartan (.C 2 (by decide)) (Finset.univ.erase 1)) (cartanD 2) :=
      cartanIso_of_list (.C 2 (by decide)) (Finset.univ.erase 1) [0, 2] (cartanD 2)
        (by decide) (by decide) (by decide)
    exact haux
  have hclass : ∀ J : Finset (Fin (n + 1)), J ≠ Finset.univ →
      relDim (.C n hn) J = 0 ∨ (n = 2 ∧ J = Finset.univ.erase 1) ∨
      (n : ℤ) < relDim (.C n hn) J := by
    intro J hJ
    by_cases hmid_ex : ∃ x : Fin (n + 1), 1 ≤ x.val ∧ x.val < n ∧ x ∉ J
    · obtain ⟨x, hx1, hxn, hxJ⟩ := hmid_ex
      have hsub : J ⊆ Finset.univ.erase x :=
        fun y hy => Finset.mem_erase.mpr ⟨fun h => hxJ (h ▸ hy), Finset.mem_univ _⟩
      obtain ⟨hf, hr⟩ := hmid x hx1 hxn
      by_cases hn2 : n = 2
      · have hx_eq : x = 1 := Fin.ext (by
          rw [fin_one_val (by omega)]; omega)
        subst hx_eq
        by_cases hJeq : J = Finset.univ.erase 1
        · exact Or.inr (Or.inl ⟨hn2, hJeq⟩)
        · right; right
          have hlt := (posRoots_ncard_lt (.C n hn) (ssubset_iff_subset_ne.mpr ⟨hsub, hJeq⟩) hf).2
          rw [fin_one_val (by omega)] at hr
          dsimp [relDim] at hr ⊢
          omega
      · right; right
        have hle : ((posRoots (.C n hn) J).ncard : ℤ) ≤
            ((posRoots (.C n hn) (Finset.univ.erase x)).ncard : ℤ) :=
          Nat.cast_le.mpr (posRoots_ncard_le (.C n hn) hsub hf).2
        have hprod : (n : ℤ) < 2 * (x.val : ℤ) * ((n : ℤ) - x.val) := by
          have : 0 ≤ ((x.val : ℤ) - 1) * ((n : ℤ) - 1 - x.val) :=
            mul_nonneg (by omega) (by omega)
          have hn3 : (3 : ℤ) ≤ n := by omega
          nlinarith
        dsimp [relDim] at hr ⊢; linarith
    · push Not at hmid_ex
      by_cases h0m : (0 : Fin (n + 1)) ∈ J <;>
        by_cases hnm : (⟨n, by omega⟩ : Fin (n + 1)) ∈ J
      · exfalso; apply hJ; ext y
        by_cases hy0 : y.val = 0
        · have : y = 0 := Fin.ext hy0; subst this; simp [h0m]
        · by_cases hyn : y.val = n
          · have hy_eq : y = ⟨n, by omega⟩ := Fin.ext hyn; rw [hy_eq]; simp [hnm]
          · simp [hmid_ex y (by omega) (by omega)]
      · left
        have hJeq : J = Finset.univ.erase ⟨n, by omega⟩ := by
          ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          by_cases hy0 : y.val = 0
          · have : y = 0 := Fin.ext hy0; subst this
            have hne : (0 : Fin (n + 1)) ≠ ⟨n, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [h0m, hne]
          · by_cases hyn : y.val = n
            · have hy_eq : y = ⟨n, by omega⟩ := Fin.ext hyn; rw [hy_eq]; simp [hnm]
            · have hne : y ≠ ⟨n, by omega⟩ := fun h => hyn (congrArg Fin.val h)
              simp [hne, hmid_ex y (by omega) (by omega)]
        rw [hJeq]; dsimp [relDim]; rw [h0.2, hn_hyp.2]; exact sub_self _
      · left
        have hJeq : J = Finset.univ.erase 0 := by
          ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          by_cases hy0 : y.val = 0
          · have : y = 0 := Fin.ext hy0; subst this; simp [h0m]
          · by_cases hyn : y.val = n
            · have hy_eq : y = ⟨n, by omega⟩ := Fin.ext hyn; rw [hy_eq]
              have hne : (⟨n, by omega⟩ : Fin (n + 1)) ≠ 0 := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [hnm, hne]
            · have hne : y ≠ 0 := fun h => hy0 (congrArg Fin.val h)
              simp [hne, hmid_ex y (by omega) (by omega)]
        rw [hJeq]; simp [relDim]
      · right; right
        have hsub : J ⊆ (Finset.univ.erase 0).erase ⟨n, by omega⟩ := fun y hy => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => hnm (h ▸ hy), fun h => h0m (h ▸ hy)⟩
        have hge := relDim_ge_of_subset (.C n hn) h0.2 hsub h0n.1 h0n.2
        have h2 : (n - 1) * n % 2 = 0 := by
          have : (n - 1) * n = (n - 1) * ((n - 1) + 1) := by rw [show n - 1 + 1 = n by omega]
          rw [this]; exact Nat.even_iff.mp (Nat.even_mul_succ_self (n - 1))
        have hgt : (n : ℤ) < (n * n : ℕ) - ((n - 1) * n / 2 : ℕ) := by
          have h1 : 2 * ((n - 1) * n / 2) = (n - 1) * n := by omega
          zify [show 1 ≤ n by omega] at h1 ⊢; nlinarith
        linarith
  refine ⟨fun J hJ => ?_, fun J => ?_⟩
  · rcases hclass J hJ with h | ⟨rfl, rfl⟩ | h
    · exact Or.inl h
    · right
      obtain ⟨_, hr⟩ := hmid 1 (by decide) (by decide)
      dsimp [SimpleType.rank]; rw [hr]; decide
    · right; dsimp [SimpleType.rank]; omega
  · constructor
    · rintro ⟨hJ, hmir⟩
      rcases hclass J hJ with h | ⟨rfl, rfl⟩ | h
      · dsimp [SimpleType.rank] at hmir; omega
      · refine ⟨rfl, fun i => ?_, hC2_iso rfl⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h hv => h (Fin.ext hv), fun h he => h (congrArg Fin.val he)⟩
      · dsimp [SimpleType.rank] at hmir; omega
    · rintro ⟨rfl, hmem, _⟩
      have hJeq : J = Finset.univ.erase 1 := by
        ext i; rw [hmem i]; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h he => h (congrArg Fin.val he), fun h hv => h (Fin.ext hv)⟩
      subst hJeq
      refine ⟨fun h => by
        have h1 : (1 : Fin 3) ∈ Finset.univ.erase 1 := by rw [h]; exact Finset.mem_univ 1
        simp at h1, ?_⟩
      obtain ⟨_, hr⟩ := hmid 1 (by decide) (by decide)
      dsimp [SimpleType.rank]; rw [hr]; decide

/-! #### Classical Type `D_n` (`n ≥ 4`) -/

private def swap01D (n : ℕ) (_hn : 4 ≤ n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap 0 1

private def revDFn (n a : ℕ) : ℕ :=
  if a = 0 then n
  else if a = 1 then n - 1
  else if a = n - 1 then 1
  else if a = n then 0
  else n - a

private lemma revDFn_le {n : ℕ} (hn : 4 ≤ n) (a : ℕ) (ha : a ≤ n) : revDFn n a ≤ n := by
  dsimp [revDFn]; split_ifs <;> omega

private lemma revDFn_invol {n : ℕ} (hn : 4 ≤ n) (a : ℕ) (ha : a ≤ n) :
    revDFn n (revDFn n a) = a := by
  dsimp [revDFn]
  by_cases h0 : a = 0
  · subst h0
    simp only [↓reduceIte, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ n - 1 by omega]
  · by_cases h1 : a = 1
    · subst h1
      simp only [h0, ↓reduceIte, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega]
    · by_cases hn1 : a = n - 1
      · rw [hn1]
        simp only [show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide]
      · by_cases hn0 : a = n
        · rw [hn0]
          simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ n - 1 by omega, ↓reduceIte]
        · simp only [h0, h1, hn1, hn0, ↓reduceIte,
            show n - a ≠ 0 by omega, show n - a ≠ 1 by omega,
            show n - a ≠ n - 1 by omega, show n - a ≠ n by omega]
          omega

private def revD (n : ℕ) (hn : 4 ≤ n) : Equiv.Perm (Fin (n + 1)) where
  toFun i := ⟨revDFn n i.val, Nat.lt_succ_of_le (revDFn_le hn i.val (by omega))⟩
  invFun i := ⟨revDFn n i.val, Nat.lt_succ_of_le (revDFn_le hn i.val (by omega))⟩
  left_inv i := Fin.ext (revDFn_invol hn i.val (by omega))
  right_inv i := Fin.ext (revDFn_invol hn i.val (by omega))

private lemma affineCartan_D_swap01 {n : ℕ} (hn : 4 ≤ n) (i j : Fin (n + 1)) :
    affineCartan (.D n hn) (swap01D n hn i) (swap01D n hn j) = affineCartan (.D n hn) i j := by
  have hval : ∀ x : Fin (n + 1), (swap01D n hn x).val =
      if x.val = 0 then 1 else if x.val = 1 then 0 else x.val := by
    intro x; dsimp [swap01D]
    have h1v : (1 : Fin (n + 1)).val = 1 := fin_one_val (by omega)
    by_cases h0 : x = 0
    · subst h0; rw [Equiv.swap_apply_left, Fin.val_zero, h1v]; simp
    · by_cases h1 : x = 1
      · subst h1; rw [Equiv.swap_apply_right, Fin.val_zero, h1v]; simp
      · have hv0 : x.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hv1 : x.val ≠ 1 := fun h => h1 (Fin.ext (by rw [h1v]; exact h))
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; simp [hv0, hv1]
  dsimp [affineCartan, simplyLacedMatrix]
  have heq : (swap01D n hn i = swap01D n hn j) ↔ (i = j) := (swap01D n hn).injective.eq_iff
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg (mt heq.mp hij), if_neg hij, hval i, hval j]
    let si := if i.val = 0 then 1 else if i.val = 1 then 0 else i.val
    let sj := if j.val = 0 then 1 else if j.val = 1 then 0 else j.val
    have hsi : (i.val = 0 ∧ si = 1) ∨ (i.val = 1 ∧ si = 0) ∨ (2 ≤ i.val ∧ si = i.val) := by
      dsimp [si]
      by_cases h0 : i.val = 0
      · rw [if_pos h0]; exact Or.inl ⟨h0, rfl⟩
      · rw [if_neg h0]; by_cases h1 : i.val = 1
        · rw [if_pos h1]; exact Or.inr (Or.inl ⟨h1, rfl⟩)
        · rw [if_neg h1]; exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    have hsj : (j.val = 0 ∧ sj = 1) ∨ (j.val = 1 ∧ sj = 0) ∨ (2 ≤ j.val ∧ sj = j.val) := by
      dsimp [sj]
      by_cases h0 : j.val = 0
      · rw [if_pos h0]; exact Or.inl ⟨h0, rfl⟩
      · rw [if_neg h0]; by_cases h1 : j.val = 1
        · rw [if_pos h1]; exact Or.inr (Or.inl ⟨h1, rfl⟩)
        · rw [if_neg h1]; exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    have hiff : (((si = 0 ∧ sj = 2) ∨ (si = n - 2 ∧ sj = n) ∨
        (1 ≤ si ∧ si ≤ n - 2 ∧ sj = si + 1)) ∨
        ((sj = 0 ∧ si = 2) ∨ (sj = n - 2 ∧ si = n) ∨
        (1 ≤ sj ∧ sj ≤ n - 2 ∧ si = sj + 1))) ↔
        (((i.val = 0 ∧ j.val = 2) ∨ (i.val = n - 2 ∧ j.val = n) ∨
        (1 ≤ i.val ∧ i.val ≤ n - 2 ∧ j.val = i.val + 1)) ∨
        ((j.val = 0 ∧ i.val = 2) ∨ (j.val = n - 2 ∧ i.val = n) ∨
        (1 ≤ j.val ∧ j.val ≤ n - 2 ∧ i.val = j.val + 1))) := by
      rcases hsi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases hsj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    change (if ((si = 0 ∧ sj = 2) ∨ (si = n - 2 ∧ sj = n) ∨
        (1 ≤ si ∧ si ≤ n - 2 ∧ sj = si + 1)) ∨
        ((sj = 0 ∧ si = 2) ∨ (sj = n - 2 ∧ si = n) ∨
        (1 ≤ sj ∧ sj ≤ n - 2 ∧ si = sj + 1)) then -1 else 0) = _
    simp only [hiff]

private lemma affineCartan_D_rev {n : ℕ} (hn : 4 ≤ n) (i j : Fin (n + 1)) :
    affineCartan (.D n hn) (revD n hn i) (revD n hn j) = affineCartan (.D n hn) i j := by
  dsimp [affineCartan, simplyLacedMatrix]
  have heq : (revD n hn i = revD n hn j) ↔ (i = j) := (revD n hn).injective.eq_iff
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg (mt heq.mp hij), if_neg hij]
    have hval : ∀ x : Fin (n + 1), (revD n hn x).val = revDFn n x.val := fun _ => rfl
    rw [hval i, hval j]
    have hdir : ∀ a b : ℕ, a ≤ n → b ≤ n →
        ((a = 0 ∧ b = 2) ∨ (a = n - 2 ∧ b = n) ∨ (1 ≤ a ∧ a ≤ n - 2 ∧ b = a + 1)) →
        ((revDFn n b = 0 ∧ revDFn n a = 2) ∨ (revDFn n b = n - 2 ∧ revDFn n a = n) ∨
        (1 ≤ revDFn n b ∧ revDFn n b ≤ n - 2 ∧ revDFn n a = revDFn n b + 1)) := by
      intro a b ha hb h
      rcases h with ⟨ha0, hb2⟩ | ⟨han2, hbn⟩ | ⟨h1, h2, hb1⟩
      · rw [ha0, hb2]
        have hrf0 : revDFn n 0 = n := by simp [revDFn]
        have hrf2 : revDFn n 2 = n - 2 := by
          dsimp [revDFn]
          simp only [show (2 : ℕ) ≠ n - 1 by omega, show (2 : ℕ) ≠ n by omega, ↓reduceIte]
        rw [hrf0, hrf2]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rw [han2, hbn]
        have hrfn : revDFn n n = 0 := by
          dsimp [revDFn]
          simp only [show n ≠ 0 by omega, show n ≠ 1 by omega,
            show n ≠ n - 1 by omega, ↓reduceIte]
        have hrfn2 : revDFn n (n - 2) = 2 := by
          dsimp [revDFn]
          simp only [show n - 2 ≠ 0 by omega, show n - 2 ≠ 1 by omega,
            show n - 2 ≠ n - 1 by omega, show n - 2 ≠ n by omega, ↓reduceIte]
          omega
        rw [hrfn, hrfn2]; exact Or.inl ⟨rfl, rfl⟩
      · rw [hb1]
        by_cases ha1 : a = 1
        · rw [ha1]
          have hrf1 : revDFn n 1 = n - 1 := by simp [revDFn]
          have hrf2 : revDFn n (1 + 1) = n - 2 := by
            dsimp [revDFn]
            simp only [show (1 + 1 : ℕ) ≠ n - 1 by omega, show (1 + 1 : ℕ) ≠ n by omega, ↓reduceIte]
          rw [hrf1, hrf2]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
        · by_cases han2 : a = n - 2
          · rw [han2]
            have hrfn2 : revDFn n (n - 2) = 2 := by
              dsimp [revDFn]
              simp only [show n - 2 ≠ 0 by omega, show n - 2 ≠ 1 by omega,
                show n - 2 ≠ n - 1 by omega, show n - 2 ≠ n by omega, ↓reduceIte]
              omega
            have hrfn1 : revDFn n (n - 2 + 1) = 1 := by
              rw [show n - 2 + 1 = n - 1 by omega]
              dsimp [revDFn]
              simp only [show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, ↓reduceIte]
            rw [hrfn2, hrfn1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
          · have hrfa : revDFn n a = n - a := by
              dsimp [revDFn]
              simp only [show a ≠ 0 by omega, ha1, show a ≠ n - 1 by omega,
                show a ≠ n by omega, ↓reduceIte]
            have hrfa1 : revDFn n (a + 1) = n - (a + 1) := by
              dsimp [revDFn]
              simp only [show a + 1 ≠ 1 by omega,
                show a + 1 ≠ n - 1 by omega, show a + 1 ≠ n by omega, ↓reduceIte]
            rw [hrfa, hrfa1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    have hiff : (((revDFn n i.val = 0 ∧ revDFn n j.val = 2) ∨
        (revDFn n i.val = n - 2 ∧ revDFn n j.val = n) ∨
        (1 ≤ revDFn n i.val ∧ revDFn n i.val ≤ n - 2 ∧ revDFn n j.val = revDFn n i.val + 1)) ∨
        ((revDFn n j.val = 0 ∧ revDFn n i.val = 2) ∨
        (revDFn n j.val = n - 2 ∧ revDFn n i.val = n) ∨
        (1 ≤ revDFn n j.val ∧ revDFn n j.val ≤ n - 2 ∧ revDFn n i.val = revDFn n j.val + 1))) ↔
        (((i.val = 0 ∧ j.val = 2) ∨ (i.val = n - 2 ∧ j.val = n) ∨
        (1 ≤ i.val ∧ i.val ≤ n - 2 ∧ j.val = i.val + 1)) ∨
        ((j.val = 0 ∧ i.val = 2) ∨ (j.val = n - 2 ∧ i.val = n) ∨
        (1 ≤ j.val ∧ j.val ≤ n - 2 ∧ i.val = j.val + 1))) := by
      constructor
      · rintro (h | h)
        · right
          have := hdir (revDFn n i.val) (revDFn n j.val)
            (revDFn_le hn i.val (by omega)) (revDFn_le hn j.val (by omega)) h
          rwa [revDFn_invol hn i.val (by omega), revDFn_invol hn j.val (by omega)] at this
        · left
          have := hdir (revDFn n j.val) (revDFn n i.val)
            (revDFn_le hn j.val (by omega)) (revDFn_le hn i.val (by omega)) h
          rwa [revDFn_invol hn i.val (by omega), revDFn_invol hn j.val (by omega)] at this
      · rintro (h | h)
        · exact Or.inr (hdir i.val j.val (by omega) (by omega) h)
        · exact Or.inl (hdir j.val i.val (by omega) (by omega) h)
    simp only [hiff]

private lemma cartanIso_D_head {n : ℕ} (hn : 4 ≤ n) (m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n)
    (J : Finset (Fin (n + 1))) (hJ : ∀ x : Fin (n + 1), x ∈ J ↔ x.val < m) :
    CartanIso (leviCartan (.D n hn) J) (cartanD m) := by
  refine cartanIso_of_fn (.D n hn) J
    (fun k : Fin m => (⟨k.val, by omega⟩ : Fin (n + 1))) (cartanD m)
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this))
    (fun k => (hJ _).mpr k.isLt)
    (fun x hx => ⟨⟨x.val, (hJ x).mp hx⟩, Fin.ext rfl⟩)
    (fun a b => ?_)
  dsimp [affineCartan, cartanD, simplyLacedMatrix]
  have heq : ((⟨a.val, by omega⟩ : Fin (n + 1)) = ⟨b.val, by omega⟩) ↔ (a = b) := by
    constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; exact this)
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg (mt heq.mp hab), if_neg hab]
    have hiff : (((a.val = 0 ∧ b.val = 2) ∨ (a.val = n - 2 ∧ b.val = n) ∨
        (1 ≤ a.val ∧ a.val ≤ n - 2 ∧ b.val = a.val + 1)) ∨
        ((b.val = 0 ∧ a.val = 2) ∨ (b.val = n - 2 ∧ a.val = n) ∨
        (1 ≤ b.val ∧ b.val ≤ n - 2 ∧ a.val = b.val + 1))) ↔
        (((a.val = 0 ∧ b.val = 2) ∨ (1 ≤ a.val ∧ a.val + 1 < m ∧ b.val = a.val + 1)) ∨
        ((b.val = 0 ∧ a.val = 2) ∨ (1 ≤ b.val ∧ b.val + 1 < m ∧ a.val = b.val + 1))) := by omega
    simp only [hiff]

private lemma bound_split_D (n : ℕ) (hn : 4 ≤ n) :
    (∀ J, J ≠ Finset.univ →
      relDim (.D n hn) J = 0 ∨ ((.D n hn : SimpleType).rank : ℤ) ≤ relDim (.D n hn) J) ∧
    (∀ J, IsMiraculous (.D n hn) J ↔ SplitMiraculousSpec (.D n hn) J) := by
  have hhead_cnt : ∀ m : ℕ, 2 ≤ m → m ≤ n →
      let K := Finset.univ.filter (fun y : Fin (n + 1) => y.val < m)
      (posRoots (.D n hn) K).Finite ∧ (posRoots (.D n hn) K).ncard = m * (m - 1) := by
    intro m hm2 hmn K
    have hiso := cartanIso_D_head hn m hm2 hmn K (fun y => by simp [K])
    obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.D n hn) K hiso
    obtain ⟨hfD, hcD⟩ := matPosRoots_cartanD hm2
    exact ⟨hf.mpr hfD, hc.trans hcD⟩
  have hrev_map : ∀ m : ℕ, 2 ≤ m → m ≤ n →
      (Finset.univ.filter (fun y : Fin (n + 1) => y.val < m)).map (revD n hn).toEmbedding =
      Finset.univ.filter (fun y : Fin (n + 1) => n - m < y.val) := by
    intro m hm2 hmn
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    have hval : ∀ z : Fin (n + 1), (revD n hn z).val = revDFn n z.val := fun _ => rfl
    constructor
    · rintro ⟨z, hz, rfl⟩; rw [hval z]; dsimp [revDFn]; split_ifs <;> omega
    · intro hx; refine ⟨revD n hn x, ?_, (revD n hn).apply_symm_apply x⟩
      rw [hval x]; dsimp [revDFn]; split_ifs <;> omega
  have h0 : (posRoots (.D n hn) (Finset.univ.erase 0)).Finite ∧
      (posRoots (.D n hn) (Finset.univ.erase 0)).ncard = n * (n - 1) := by
    have hK := hhead_cnt n (by omega) (le_refl n)
    have haut := posRoots_of_aut (.D n hn) (revD n hn) (affineCartan_D_rev hn)
      (Finset.univ.filter (fun y : Fin (n + 1) => y.val < n))
    rw [show (Finset.univ.filter (fun y : Fin ((.D n hn : SimpleType).rank + 1) => y.val < n)).map
        (revD n hn).toEmbedding =
        Finset.univ.filter (fun y : Fin (n + 1) => n - n < y.val) from
        hrev_map n (by omega) (le_refl n)] at haut
    have hEq : Finset.univ.filter (fun y : Fin (n + 1) => n - n < y.val) = Finset.univ.erase 0 := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
        Nat.sub_self]
      exact ⟨fun h he => by subst he; dsimp at h; omega,
        fun h => by have : y.val ≠ 0 := fun hv => h (Fin.ext hv); omega⟩
    rw [hEq] at haut
    exact ⟨haut.1.mpr hK.1, haut.2.trans hK.2⟩
  have hn_hyp : (posRoots (.D n hn) (Finset.univ.erase (⟨n, by omega⟩ : Fin (n + 1)))).Finite ∧
      (posRoots (.D n hn) (Finset.univ.erase (⟨n, by omega⟩ : Fin (n + 1)))).ncard =
        n * (n - 1) := by
    have hK := hhead_cnt n (by omega) (le_refl n)
    have hEq : Finset.univ.filter (fun y : Fin (n + 1) => y.val < n) =
        Finset.univ.erase ⟨n, by omega⟩ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
      exact ⟨fun h he => by have := congrArg Fin.val he; dsimp at this; omega,
        fun h => by have : y.val ≠ n := fun hv => h (Fin.ext hv); omega⟩
    rwa [hEq] at hK
  have h1_hyp : (posRoots (.D n hn) (Finset.univ.erase 1)).Finite ∧
      (posRoots (.D n hn) (Finset.univ.erase 1)).ncard = n * (n - 1) := by
    have hmap : (Finset.univ.erase (0 : Fin (n + 1))).map (swap01D n hn).toEmbedding =
        Finset.univ.erase 1 := by
      ext x; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.toEmbedding_apply, swap01D]
      constructor
      · rintro ⟨y, hy0, rfl⟩; intro h; apply hy0
        exact (Equiv.swap (0 : Fin (n + 1)) 1).injective (h.trans (Equiv.swap_apply_left 0 1).symm)
      · intro hx1; refine ⟨Equiv.swap 0 1 x, fun h => hx1 ?_, Equiv.swap_apply_self 0 1 x⟩
        calc x = Equiv.swap 0 1 (Equiv.swap 0 1 x) := (Equiv.swap_apply_self 0 1 x).symm
          _ = Equiv.swap 0 1 0 := by rw [h]
          _ = 1 := Equiv.swap_apply_left 0 1
    have haut := posRoots_of_aut (.D n hn) (swap01D n hn) (affineCartan_D_swap01 hn)
      (Finset.univ.erase 0)
    rw [show (Finset.univ.erase (0 : Fin ((.D n hn : SimpleType).rank + 1))).map
        (swap01D n hn).toEmbedding = Finset.univ.erase 1 from hmap] at haut
    exact ⟨haut.1.mpr h0.1, haut.2.trans h0.2⟩
  have hn1_hyp : (posRoots (.D n hn) (Finset.univ.erase (⟨n - 1, by omega⟩ : Fin (n + 1)))).Finite ∧
      (posRoots (.D n hn) (Finset.univ.erase (⟨n - 1, by omega⟩ : Fin (n + 1)))).ncard =
        n * (n - 1) := by
    have hmap : (Finset.univ.erase (1 : Fin (n + 1))).map (revD n hn).toEmbedding =
        Finset.univ.erase ⟨n - 1, by omega⟩ := by
      ext x; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.toEmbedding_apply]
      have hrev1 : revD n hn 1 = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        change revDFn n (1 : Fin (n + 1)).val = n - 1
        rw [fin_one_val (by omega)]; simp [revDFn]
      constructor
      · rintro ⟨y, hy1, rfl⟩; intro h; apply hy1
        exact (revD n hn).injective (h.trans hrev1.symm)
      · intro hxn1
        refine ⟨revD n hn x, fun h => hxn1 ?_, (revD n hn).apply_symm_apply x⟩
        calc x = revD n hn (revD n hn x) := ((revD n hn).apply_symm_apply x).symm
          _ = revD n hn 1 := by rw [h]
          _ = ⟨n - 1, by omega⟩ := hrev1
    have haut := posRoots_of_aut (.D n hn) (revD n hn) (affineCartan_D_rev hn)
      (Finset.univ.erase 1)
    rw [show (Finset.univ.erase (1 : Fin ((.D n hn : SimpleType).rank + 1))).map
        (revD n hn).toEmbedding = Finset.univ.erase ⟨n - 1, by omega⟩ from hmap] at haut
    exact ⟨haut.1.mpr h1_hyp.1, haut.2.trans h1_hyp.2⟩
  have hmid : ∀ x : Fin (n + 1), 2 ≤ x.val → x.val ≤ n - 2 →
      (posRoots (.D n hn) (Finset.univ.erase x)).Finite ∧
      (n : ℤ) < relDim (.D n hn) (Finset.univ.erase x) := by
    intro x hx2 hxn2
    let J₁ := Finset.univ.filter (fun y : Fin (n + 1) => y.val < x.val)
    let J₂ := Finset.univ.filter (fun y : Fin (n + 1) => x.val < y.val)
    have hU : Finset.univ.erase x = J₁ ∪ J₂ := by
      ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
        Finset.mem_filter, J₁, J₂]
      constructor
      · intro h; have : y.val ≠ x.val := fun he => h (Fin.ext he); omega
      · rintro (h | h) he <;> (subst he; omega)
    have hd : Disjoint J₁ J₂ := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have ho : ∀ i ∈ J₁, ∀ j ∈ J₂,
        affineCartan (.D n hn) i j = 0 ∧ affineCartan (.D n hn) j i = 0 := by
      intro i hi j hj
      simp only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      dsimp [affineCartan, simplyLacedMatrix]
      have hij : i ≠ j := fun h => by subst h; omega
      have hji : j ≠ i := hij.symm
      refine ⟨?_, ?_⟩
      · rw [if_neg hij, if_neg (by omega)]
      · rw [if_neg hji, if_neg (by omega)]
    have hJ1 := hhead_cnt x.val hx2 (by omega)
    have hJ2 : (posRoots (.D n hn) J₂).Finite ∧
        (posRoots (.D n hn) J₂).ncard = (n - x.val) * (n - x.val - 1) := by
      have hK := hhead_cnt (n - x.val) (by omega) (by omega)
      have haut := posRoots_of_aut (.D n hn) (revD n hn) (affineCartan_D_rev hn)
        (Finset.univ.filter (fun y : Fin (n + 1) => y.val < n - x.val))
      rw [show (Finset.univ.filter
          (fun y : Fin ((.D n hn : SimpleType).rank + 1) => y.val < n - x.val)).map
          (revD n hn).toEmbedding =
          Finset.univ.filter (fun y : Fin (n + 1) => n - (n - x.val) < y.val) from
          hrev_map (n - x.val) (by omega) (by omega),
        show n - (n - x.val) = x.val by omega] at haut
      exact ⟨haut.1.mpr hK.1, haut.2.trans hK.2⟩
    rw [show (Finset.univ.erase x : Finset (Fin ((.D n hn : SimpleType).rank + 1))) =
        J₁ ∪ J₂ from hU]
    have hu := posRoots_union_orth (.D n hn) hd ho hJ1.1 hJ2.1
    refine ⟨hu.1, ?_⟩
    dsimp [relDim]; rw [h0.2, hu.2, hJ1.2, hJ2.2]
    have halg : ((n : ℤ) * (n - 1) - x.val * (x.val - 1) - (n - x.val) * (n - x.val - 1)) =
        2 * (x.val : ℤ) * ((n : ℤ) - x.val) := by ring
    have hpos : (n : ℤ) < 2 * (x.val : ℤ) * ((n : ℤ) - x.val) := by
      have : 0 ≤ ((x.val : ℤ) - 2) * ((n : ℤ) - 2 - x.val) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
    zify [show 1 ≤ n by omega, show 1 ≤ x.val by omega, show x.val ≤ n by omega,
      show 1 ≤ n - x.val by omega]
    linarith
  have hpair_01 : (posRoots (.D n hn) ((Finset.univ.erase 0).erase 1)).Finite ∧
      (n : ℤ) < relDim (.D n hn) ((Finset.univ.erase 0).erase 1) := by
    have hK := hhead_cnt (n - 1) (by omega) (by omega)
    have haut := posRoots_of_aut (.D n hn) (revD n hn) (affineCartan_D_rev hn)
      (Finset.univ.filter (fun y : Fin (n + 1) => y.val < n - 1))
    rw [show (Finset.univ.filter
        (fun y : Fin ((.D n hn : SimpleType).rank + 1) => y.val < n - 1)).map
        (revD n hn).toEmbedding =
        Finset.univ.filter (fun y : Fin (n + 1) => n - (n - 1) < y.val) from
        hrev_map (n - 1) (by omega) (by omega)] at haut
    have hEq : Finset.univ.filter (fun y : Fin (n + 1) => n - (n - 1) < y.val) =
        (Finset.univ.erase 0).erase 1 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨fun he => by
          have := congrArg Fin.val he
          rw [fin_one_val (by omega)] at this; omega,
          fun he => by have := congrArg Fin.val he; dsimp at this; omega⟩
      · rintro ⟨hy1, hy0⟩
        have hv0 : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
        have hv1 : y.val ≠ 1 := fun h => hy1 (Fin.ext (by
          rw [fin_one_val (by omega)]; exact h))
        omega
    rw [hEq] at haut
    refine ⟨haut.1.mpr hK.1, ?_⟩
    dsimp [relDim]; rw [h0.2, haut.2, hK.2]
    have hn4 : (4 : ℤ) ≤ n := by omega
    zify [show 1 ≤ n by omega, show 1 ≤ n - 1 by omega]; nlinarith
  have hpair_0n : (posRoots (.D n hn)
      ((Finset.univ.erase (0 : Fin (n + 1))).erase (⟨n, by omega⟩ : Fin (n + 1)))).Finite ∧
      (n : ℤ) < relDim (.D n hn)
        ((Finset.univ.erase (0 : Fin (n + 1))).erase (⟨n, by omega⟩ : Fin (n + 1))) := by
    have hiso : CartanIso (leviCartan (.D n hn)
        ((Finset.univ.erase (0 : Fin (n + 1))).erase (⟨n, by omega⟩ : Fin (n + 1))))
        (cartanA (n - 1)) :=
      cartanIso_of_fn (.D n hn) _
        (fun k : Fin (n - 1) => (⟨k.val + 1, by omega⟩ : Fin (n + 1))) (cartanA (n - 1))
        (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun k => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩)
        (fun x hx => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
          have hv0 : x.val ≠ 0 := fun h => hx.2 (Fin.ext h)
          have hvn : x.val ≠ n := fun h => hx.1 (Fin.ext h)
          have hxlt : x.val < n + 1 := x.isLt
          exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩)
        (fun a b => by
          dsimp [affineCartan, cartanA, simplyLacedMatrix]
          have heq : ((⟨a.val + 1, by omega⟩ : Fin (n + 1)) = ⟨b.val + 1, by omega⟩) ↔ (a = b) := by
            constructor <;> intro h <;>
              exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
          by_cases hab : a = b
          · subst hab; simp
          · rw [if_neg (mt heq.mp hab), if_neg hab]
            have hiff : (((a.val + 1 = 0 ∧ b.val + 1 = 2) ∨ (a.val + 1 = n - 2 ∧ b.val + 1 = n) ∨
                (1 ≤ a.val + 1 ∧ a.val + 1 ≤ n - 2 ∧ b.val + 1 = a.val + 1 + 1)) ∨
                ((b.val + 1 = 0 ∧ a.val + 1 = 2) ∨ (b.val + 1 = n - 2 ∧ a.val + 1 = n) ∨
                (1 ≤ b.val + 1 ∧ b.val + 1 ≤ n - 2 ∧ a.val + 1 = b.val + 1 + 1))) ↔
                (b.val = a.val + 1 ∨ a.val = b.val + 1) := by omega
            simp only [hiff])
    obtain ⟨hf, hc⟩ := posRoots_of_cartanIso (.D n hn) _ hiso
    obtain ⟨hfA, hcA⟩ := matPosRoots_cartanA (n - 1)
    refine ⟨hf.mpr hfA, ?_⟩
    dsimp [relDim]; rw [h0.2, hc, hcA, show n - 1 + 1 = n by omega]
    have h2 : (n - 1) * n % 2 = 0 := by
      have : (n - 1) * n = (n - 1) * ((n - 1) + 1) := by rw [show n - 1 + 1 = n by omega]
      rw [this]; exact Nat.even_iff.mp (Nat.even_mul_succ_self (n - 1))
    have h1 : 2 * ((n - 1) * n / 2) = (n - 1) * n := by omega
    zify [show 1 ≤ n by omega] at h1 ⊢; nlinarith
  have hpair_any : ∀ a b : Fin (n + 1), a ≠ b →
      a.val ∈ ({0, 1, n - 1, n} : Finset ℕ) → b.val ∈ ({0, 1, n - 1, n} : Finset ℕ) →
      (posRoots (.D n hn) ((Finset.univ.erase a).erase b)).Finite ∧
      (n : ℤ) < relDim (.D n hn) ((Finset.univ.erase a).erase b) := by
    let swap_n := (revD n hn).trans ((swap01D n hn).trans (revD n hn))
    have hswap_n_aut : ∀ i j, affineCartan (.D n hn) (swap_n i) (swap_n j) =
        affineCartan (.D n hn) i j := fun i j => by
      dsimp [swap_n]
      rw [affineCartan_D_rev hn, affineCartan_D_swap01 hn, affineCartan_D_rev hn]
    have hmap_erase2 : ∀ (σ : Equiv.Perm (Fin (n + 1))) (x y : Fin (n + 1)),
        ((Finset.univ.erase x).erase y).map σ.toEmbedding =
          (Finset.univ.erase (σ x)).erase (σ y) := by
      intro σ x y; ext z
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨w, ⟨hwy, hwx⟩, rfl⟩
        exact ⟨σ.injective.ne hwy, σ.injective.ne hwx⟩
      · rintro ⟨hzy, hzx⟩
        refine ⟨σ.symm z, ⟨fun h => hzy (by rw [← h, σ.apply_symm_apply]),
          fun h => hzx (by rw [← h, σ.apply_symm_apply])⟩, σ.apply_symm_apply z⟩
    have htrans : ∀ (σ : Equiv.Perm (Fin (n + 1)))
        (hσ : ∀ i j, affineCartan (.D n hn) (σ i) (σ j) = affineCartan (.D n hn) i j)
        (x y : Fin (n + 1)),
        ((posRoots (.D n hn) ((Finset.univ.erase x).erase y)).Finite ∧
          (n : ℤ) < relDim (.D n hn) ((Finset.univ.erase x).erase y)) →
        (posRoots (.D n hn) ((Finset.univ.erase (σ x)).erase (σ y))).Finite ∧
          (n : ℤ) < relDim (.D n hn) ((Finset.univ.erase (σ x)).erase (σ y)) := by
      intro σ hσ x y ⟨hf, hgt⟩
      have haut := posRoots_of_aut (.D n hn) σ hσ ((Finset.univ.erase x).erase y)
      rw [show (((Finset.univ.erase x).erase y :
          Finset (Fin ((.D n hn : SimpleType).rank + 1)))).map σ.toEmbedding =
          (Finset.univ.erase (σ x)).erase (σ y) from hmap_erase2 σ x y] at haut
      refine ⟨haut.1.mpr hf, ?_⟩
      dsimp [relDim] at hgt ⊢; rw [haut.2]; exact hgt
    have hrev_vals : revD n hn 0 = ⟨n, by omega⟩ ∧ revD n hn 1 = ⟨n - 1, by omega⟩ ∧
        revD n hn ⟨n - 1, by omega⟩ = 1 ∧ revD n hn ⟨n, by omega⟩ = 0 := by
      refine ⟨Fin.ext (by change revDFn n (0 : Fin (n + 1)).val = n; simp [revDFn]),
        Fin.ext (by
          change revDFn n (1 : Fin (n + 1)).val = n - 1
          rw [fin_one_val (by omega)]; simp [revDFn]),
        Fin.ext (by
          change revDFn n (n - 1) = (1 : Fin (n + 1)).val
          rw [fin_one_val (by omega)]; dsimp [revDFn]
          simp only [show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, ↓reduceIte]),
        Fin.ext (by
          change revDFn n n = (0 : Fin (n + 1)).val
          rw [Fin.val_zero]; dsimp [revDFn]
          simp only [show n ≠ 0 by omega, show n ≠ 1 by omega,
            show n ≠ n - 1 by omega, ↓reduceIte])⟩
    have hsn_vals : swap_n 0 = 0 ∧ swap_n 1 = 1 ∧
        swap_n ⟨n, by omega⟩ = ⟨n - 1, by omega⟩ := by
      dsimp [swap_n, swap01D]
      have hne0 : (⟨n, by omega⟩ : Fin (n + 1)) ≠ 0 := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne1 : (⟨n, by omega⟩ : Fin (n + 1)) ≠ 1 := fun h => by
        have := congrArg Fin.val h
        rw [fin_one_val (by omega)] at this
        dsimp at this; omega
      have hne0' : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ 0 := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne1' : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ 1 := fun h => by
        have := congrArg Fin.val h
        rw [fin_one_val (by omega)] at this
        dsimp at this; omega
      refine ⟨by rw [hrev_vals.1, Equiv.swap_apply_of_ne_of_ne hne0 hne1, hrev_vals.2.2.2],
        by rw [hrev_vals.2.1, Equiv.swap_apply_of_ne_of_ne hne0' hne1', hrev_vals.2.2.1],
        by rw [hrev_vals.2.2.2, Equiv.swap_apply_left, hrev_vals.2.1]⟩
    have hn1_lt : n - 1 < n + 1 := by omega
    have hn_lt : n < n + 1 := by omega
    have hpair_n1n : (posRoots (.D n hn)
        ((Finset.univ.erase (⟨n, hn_lt⟩ : Fin (n + 1))).erase
          (⟨n - 1, hn1_lt⟩ : Fin (n + 1)))).Finite ∧
        (n : ℤ) < relDim (.D n hn)
          ((Finset.univ.erase (⟨n, hn_lt⟩ : Fin (n + 1))).erase
            (⟨n - 1, hn1_lt⟩ : Fin (n + 1))) := by
      have := htrans (revD n hn) (affineCartan_D_rev hn) 0 1 hpair_01
      rwa [hrev_vals.1, hrev_vals.2.1] at this
    have hpair_0n1 : (posRoots (.D n hn)
        ((Finset.univ.erase (0 : Fin (n + 1))).erase (⟨n - 1, hn1_lt⟩ : Fin (n + 1)))).Finite ∧
        (n : ℤ) < relDim (.D n hn)
          ((Finset.univ.erase (0 : Fin (n + 1))).erase (⟨n - 1, hn1_lt⟩ : Fin (n + 1))) := by
      have := htrans swap_n hswap_n_aut 0 ⟨n, hn_lt⟩ hpair_0n
      rwa [hsn_vals.1, hsn_vals.2.2] at this
    have hpair_1n : (posRoots (.D n hn)
        ((Finset.univ.erase (1 : Fin (n + 1))).erase (⟨n, hn_lt⟩ : Fin (n + 1)))).Finite ∧
        (n : ℤ) < relDim (.D n hn)
          ((Finset.univ.erase (1 : Fin (n + 1))).erase (⟨n, hn_lt⟩ : Fin (n + 1))) := by
      have hne0 : (⟨n, hn_lt⟩ : Fin (n + 1)) ≠ 0 := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne1 : (⟨n, hn_lt⟩ : Fin (n + 1)) ≠ 1 := fun h => by
        have := congrArg Fin.val h
        rw [fin_one_val (by omega)] at this
        dsimp at this; omega
      have := htrans (swap01D n hn) (affineCartan_D_swap01 hn) 0 ⟨n, hn_lt⟩ hpair_0n
      simpa [swap01D, Equiv.swap_apply_of_ne_of_ne hne0 hne1] using this
    have hpair_1n1 : (posRoots (.D n hn)
        ((Finset.univ.erase (1 : Fin (n + 1))).erase (⟨n - 1, hn1_lt⟩ : Fin (n + 1)))).Finite ∧
        (n : ℤ) < relDim (.D n hn)
          ((Finset.univ.erase (1 : Fin (n + 1))).erase (⟨n - 1, hn1_lt⟩ : Fin (n + 1))) := by
      have := htrans swap_n hswap_n_aut 1 ⟨n, hn_lt⟩ hpair_1n
      rwa [hsn_vals.2.1, hsn_vals.2.2] at this
    intro a b hab ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have h1v : (1 : Fin (n + 1)).val = 1 := fin_one_val (by omega)
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
    · exact absurd (Fin.ext (ha.trans hb.symm)) hab
    · have ha' : a = 0 := Fin.ext ha; have hb' : b = 1 := Fin.ext (hb.trans h1v.symm)
      rw [ha', hb']; exact hpair_01
    · have ha' : a = 0 := Fin.ext ha; have hb' : b = ⟨n - 1, hn1_lt⟩ := Fin.ext hb
      rw [ha', hb']; exact hpair_0n1
    · have ha' : a = 0 := Fin.ext ha; have hb' : b = ⟨n, hn_lt⟩ := Fin.ext hb
      rw [ha', hb']; exact hpair_0n
    · have ha' : a = 1 := Fin.ext (ha.trans h1v.symm); have hb' : b = 0 := Fin.ext hb
      rw [ha', hb', Finset.erase_right_comm]; exact hpair_01
    · exact absurd (Fin.ext (ha.trans hb.symm)) hab
    · have ha' : a = 1 := Fin.ext (ha.trans h1v.symm)
      have hb' : b = ⟨n - 1, hn1_lt⟩ := Fin.ext hb
      rw [ha', hb']; exact hpair_1n1
    · have ha' : a = 1 := Fin.ext (ha.trans h1v.symm)
      have hb' : b = ⟨n, hn_lt⟩ := Fin.ext hb
      rw [ha', hb']; exact hpair_1n
    · have ha' : a = ⟨n - 1, hn1_lt⟩ := Fin.ext ha; have hb' : b = 0 := Fin.ext hb
      rw [ha', hb', Finset.erase_right_comm]; exact hpair_0n1
    · have ha' : a = ⟨n - 1, hn1_lt⟩ := Fin.ext ha
      have hb' : b = 1 := Fin.ext (hb.trans h1v.symm)
      rw [ha', hb', Finset.erase_right_comm]; exact hpair_1n1
    · exact absurd (Fin.ext (ha.trans hb.symm)) hab
    · have ha' : a = ⟨n - 1, hn1_lt⟩ := Fin.ext ha
      have hb' : b = ⟨n, hn_lt⟩ := Fin.ext hb
      rw [ha', hb', Finset.erase_right_comm]; exact hpair_n1n
    · have ha' : a = ⟨n, hn_lt⟩ := Fin.ext ha; have hb' : b = 0 := Fin.ext hb
      rw [ha', hb', Finset.erase_right_comm]; exact hpair_0n
    · have ha' : a = ⟨n, hn_lt⟩ := Fin.ext ha
      have hb' : b = 1 := Fin.ext (hb.trans h1v.symm)
      rw [ha', hb', Finset.erase_right_comm]; exact hpair_1n
    · have ha' : a = ⟨n, hn_lt⟩ := Fin.ext ha
      have hb' : b = ⟨n - 1, hn1_lt⟩ := Fin.ext hb
      rw [ha', hb']; exact hpair_n1n
    · exact absurd (Fin.ext (ha.trans hb.symm)) hab
  have hmain : ∀ J : Finset (Fin (n + 1)), J ≠ Finset.univ →
      relDim (.D n hn) J = 0 ∨ (n : ℤ) < relDim (.D n hn) J := by
    intro J hJ
    by_cases hmid_ex : ∃ x : Fin (n + 1), 2 ≤ x.val ∧ x.val ≤ n - 2 ∧ x ∉ J
    · right
      obtain ⟨x, hx2, hxn2, hxJ⟩ := hmid_ex
      have hsub : J ⊆ Finset.univ.erase x :=
        fun y hy => Finset.mem_erase.mpr ⟨fun h => hxJ (h ▸ hy), Finset.mem_univ _⟩
      obtain ⟨hf, hgt⟩ := hmid x hx2 hxn2
      have hle : relDim (.D n hn) (Finset.univ.erase x) ≤ relDim (.D n hn) J := by
        dsimp [relDim]; have := (posRoots_ncard_le (.D n hn) hsub hf).2; omega
      linarith
    · push Not at hmid_ex
      obtain ⟨a, ha⟩ := exists_not_mem_of_ne_univ hJ
      have ha_end : a.val ∈ ({0, 1, n - 1, n} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h; push Not at h
        exact ha (hmid_ex a (by omega) (by omega))
      by_cases hJa : J = Finset.univ.erase a
      · left; subst hJa
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_end
        have h1v : (1 : Fin (n + 1)).val = 1 := fin_one_val (by omega)
        rcases ha_end with h | h | h | h
        · have ha_eq : a = 0 := Fin.ext h; rw [ha_eq]; simp [relDim]
        · have ha_eq : a = 1 := Fin.ext (h.trans h1v.symm); rw [ha_eq]
          dsimp [relDim]; rw [h0.2, h1_hyp.2]; exact sub_self _
        · have ha_eq : a = ⟨n - 1, by omega⟩ := Fin.ext h; rw [ha_eq]
          dsimp [relDim]; rw [h0.2, hn1_hyp.2]; exact sub_self _
        · have ha_eq : a = ⟨n, by omega⟩ := Fin.ext h; rw [ha_eq]
          dsimp [relDim]; rw [h0.2, hn_hyp.2]; exact sub_self _
      · right
        have hex : ∃ b : Fin (n + 1), b ≠ a ∧ b ∉ J := by
          by_contra h; push Not at h
          apply hJa; ext x
          by_cases hxa : x = a
          · subst hxa; simp [ha]
          · simp [hxa, h x hxa]
        obtain ⟨b, hba, hb⟩ := hex
        have hb_end : b.val ∈ ({0, 1, n - 1, n} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra h; push Not at h
          exact hb (hmid_ex b (by omega) (by omega))
        have hsub : J ⊆ (Finset.univ.erase a).erase b := fun y hy => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => hb (h ▸ hy), fun h => ha (h ▸ hy)⟩
        obtain ⟨hf, hgt⟩ := hpair_any a b hba.symm ha_end hb_end
        have hle : relDim (.D n hn) ((Finset.univ.erase a).erase b) ≤ relDim (.D n hn) J := by
          dsimp [relDim]; have := (posRoots_ncard_le (.D n hn) hsub hf).2; omega
        linarith
  refine ⟨fun J hJ => ?_, fun J => ?_⟩
  · rcases hmain J hJ with h | h
    · exact Or.inl h
    · right; dsimp [SimpleType.rank]; omega
  · simp only [SplitMiraculousSpec, iff_false]
    rintro ⟨hJ, hmir⟩
    rcases hmain J hJ with h | h <;> (dsimp [SimpleType.rank] at hmir; omega)

/-! #### Combined Universal Lower Bound & Split Classification -/

lemma relDim_universal_bound (T : SimpleType) (J : Finset (Fin (T.rank + 1)))
    (hJ : J ≠ Finset.univ) : relDim T J = 0 ∨ (T.rank : ℤ) ≤ relDim T J := by
  cases T with
  | A n hn => exact (bound_split_A n hn).1 J hJ
  | B n hn => exact (bound_split_B n hn).1 J hJ
  | C n hn => exact (bound_split_C n hn).1 J hJ
  | D n hn => exact (bound_split_D n hn).1 J hJ
  | E6 => exact bound_split_E6.1 J hJ
  | E7 => exact bound_split_E7.1 J hJ
  | E8 => exact bound_split_E8.1 J hJ
  | F4 => exact bound_split_F4.1 J hJ
  | G2 => exact bound_split_G2.1 J hJ

lemma isMiraculous_iff_split (T : SimpleType) (J : Finset (Fin (T.rank + 1))) :
    IsMiraculous T J ↔ SplitMiraculousSpec T J := by
  cases T with
  | A n hn => exact (bound_split_A n hn).2 J
  | B n hn => exact (bound_split_B n hn).2 J
  | C n hn => exact (bound_split_C n hn).2 J
  | D n hn => exact (bound_split_D n hn).2 J
  | E6 => exact bound_split_E6.2 J
  | E7 => exact bound_split_E7.2 J
  | E8 => exact bound_split_E8.2 J
  | F4 => exact bound_split_F4.2 J
  | G2 => exact bound_split_G2.2 J

/-! ### Part 5: Unramified Quasi-Split Classification and Relative Rank -/

private lemma twist_B_eq_one {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : IsUnramifiedTwist (.B n hn) σ) : σ = 1 := by
  rcases hσ with ⟨h0, hA⟩
  by_cases hn2 : n = 2
  · subst hn2
    have h2 : σ 2 = 2 := by
      have hm := hA 2 0
      rw [h0] at hm
      have hv : affineCartan (.B 2 (by decide)) 2 0 = -2 := by simp [affineCartan]
      rw [hv] at hm
      have h2' : ∀ x : Fin 3, affineCartan (.B 2 (by decide)) x 0 = -2 → x = 2 := by
        intro x hx; fin_cases x <;> simp [affineCartan] at hx ⊢
      exact h2' (σ 2) hm
    ext x
    fin_cases x
    · exact congrArg Fin.val h0
    · have hne0 : σ 1 ≠ 0 := by rw [← h0]; exact σ.injective.ne (by intro h; simp at h)
      have hne2 : σ 1 ≠ 2 := by rw [← h2]; exact σ.injective.ne (by intro h; simp at h)
      have h1 : σ 1 = 1 := by
        generalize hy : σ 1 = y at hne0 hne2 ⊢; fin_cases y <;> simp_all
      exact congrArg Fin.val h1
    · exact congrArg Fin.val h2
  · have hn3 : 3 ≤ n := by omega
    have hneg2 : ∀ i j : Fin (n + 1),
        affineCartan (.B n hn) i j = -2 ↔ i.val = n ∧ j.val = n - 1 := by
      intro i j; dsimp [affineCartan]; simp only [hn2, ↓reduceIte]
      constructor
      · intro h; by_cases hij : i = j
        · simp [hij] at h
        · rw [if_neg hij] at h; split_ifs at h with h1 h2 h3 <;> first | exact h2 | omega
      · rintro ⟨hi, hj⟩
        have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
        have h1 : ¬(i.val = n - 1 ∧ j.val = n) := by omega
        rw [if_neg hij, if_neg h1, if_pos ⟨hi, hj⟩]
    have hB_entry : ∀ a b : Fin (n + 1), a ≠ b →
        affineCartan (.B n hn) a b =
          if a.val = n - 1 ∧ b.val = n then -1
          else if a.val = n ∧ b.val = n - 1 then -2
          else if (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
            (1 ≤ a.val ∧ a.val < n - 1 ∧ b.val = a.val + 1) ∨
            (1 ≤ b.val ∧ b.val < n - 1 ∧ a.val = b.val + 1) then -1 else 0 := by
      intro a b hab
      dsimp [affineCartan]; simp only [hn2, ↓reduceIte, if_neg hab]
    have hsig_n : σ ⟨n, by omega⟩ = ⟨n, by omega⟩ ∧
        σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
      have hm := hA (⟨n, by omega⟩ : Fin (n + 1)) (⟨n - 1, by omega⟩ : Fin (n + 1))
      rw [(hneg2 ⟨n, by omega⟩ ⟨n - 1, by omega⟩).mpr ⟨rfl, rfl⟩] at hm
      obtain ⟨ha, hb⟩ := (hneg2 _ _).mp hm
      exact ⟨Fin.ext ha, Fin.ext hb⟩
    have hsig_2 : σ ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
      have hm := hA (0 : Fin (n + 1)) (⟨2, by omega⟩ : Fin (n + 1))
      rw [h0] at hm
      have hne02 : (0 : Fin (n + 1)) ≠ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this
      have h0_val : (0 : Fin (n + 1)).val = 0 := Fin.val_zero _
      have h02 : affineCartan (.B n hn) (0 : Fin (n + 1)) (⟨2, by omega⟩ : Fin (n + 1)) = -1 := by
        rw [hB_entry _ _ hne02, h0_val]; dsimp
        rw [if_neg (by omega), if_neg (by omega)]
      rw [h02] at hm
      have hne0s : (0 : Fin (n + 1)) ≠ σ ⟨2, by omega⟩ := by
        rw [← h0]; exact σ.injective.ne hne02
      rw [hB_entry _ _ hne0s, h0_val] at hm
      rw [if_neg (by omega), if_neg (by omega)] at hm
      by_cases h3 : (0 = 0 ∧ (σ ⟨2, by omega⟩).val = 2) ∨
          ((σ ⟨2, by omega⟩).val = 0 ∧ 0 = 2) ∨
          (1 ≤ 0 ∧ 0 < n - 1 ∧ (σ ⟨2, by omega⟩).val = 0 + 1) ∨
          (1 ≤ (σ ⟨2, by omega⟩).val ∧ (σ ⟨2, by omega⟩).val < n - 1 ∧
            0 = (σ ⟨2, by omega⟩).val + 1)
      · exact Fin.ext (by dsimp; omega)
      · rw [if_neg h3] at hm; omega
    have hdown : ∀ k : ℕ, 2 ≤ k → (hk : k ≤ n) → σ ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
      have haux : ∀ d : ℕ, ∀ k : ℕ, 2 ≤ k → (hk : k ≤ n) → n - k = d →
          σ ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
            intro k hk2 hkn hd
            by_cases hkn_eq : k = n
            · subst hkn_eq; exact hsig_n.1
            · by_cases hkn1 : k = n - 1
              · subst hkn1; exact hsig_n.2
              · by_cases hk_eq2 : k = 2
                · subst hk_eq2; exact hsig_2
                · have hk3 : 3 ≤ k := by omega
                  have hkp : σ ⟨k + 1, by omega⟩ = ⟨k + 1, by omega⟩ :=
                    ih (n - (k + 1)) (by omega) (k + 1) (by omega) (by omega) rfl
                  have hkp2 : σ ⟨k + 2, by omega⟩ = ⟨k + 2, by omega⟩ :=
                    ih (n - (k + 2)) (by omega) (k + 2) (by omega) (by omega) rfl
                  have hm := hA (⟨k + 1, by omega⟩ : Fin (n + 1)) (⟨k, by omega⟩ : Fin (n + 1))
                  rw [hkp] at hm
                  have hne_kk1 : (⟨k + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨k, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  have hadj : affineCartan (.B n hn) (⟨k + 1, by omega⟩ : Fin (n + 1))
                      (⟨k, by omega⟩ : Fin (n + 1)) = -1 := by
                    rw [hB_entry _ _ hne_kk1]; dsimp
                    rw [if_neg (by omega), if_neg (by omega),
                      if_pos (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)))]
                  rw [hadj] at hm
                  have hne_ks : (⟨k + 1, by omega⟩ : Fin (n + 1)) ≠ σ ⟨k, by omega⟩ := by
                    rw [← hkp]; exact σ.injective.ne hne_kk1
                  rw [hB_entry _ _ hne_ks] at hm; dsimp at hm
                  by_cases hc1 : k + 1 = n - 1 ∧ (σ ⟨k, by omega⟩).val = n
                  · exfalso
                    have heq : σ ⟨k, by omega⟩ = ⟨n, by omega⟩ := Fin.ext hc1.2
                    rw [← hsig_n.1] at heq
                    have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
                  · rw [if_neg hc1, if_neg (by omega)] at hm
                    by_cases hc3 : (k + 1 = 0 ∧ (σ ⟨k, by omega⟩).val = 2) ∨
                        ((σ ⟨k, by omega⟩).val = 0 ∧ k + 1 = 2) ∨
                        (1 ≤ k + 1 ∧ k + 1 < n - 1 ∧ (σ ⟨k, by omega⟩).val = k + 1 + 1) ∨
                        (1 ≤ (σ ⟨k, by omega⟩).val ∧ (σ ⟨k, by omega⟩).val < n - 1 ∧
                          k + 1 = (σ ⟨k, by omega⟩).val + 1)
                    · have hne_kp2 : (σ ⟨k, by omega⟩).val ≠ k + 2 := by
                        intro he
                        have : σ ⟨k, by omega⟩ = σ ⟨k + 2, by omega⟩ := by
                          rw [hkp2]; exact Fin.ext he
                        have := congrArg Fin.val (σ.injective this); dsimp at this; omega
                      exact Fin.ext (by dsimp; omega)
                    · rw [if_neg hc3] at hm; omega
      exact fun k hk2 hkn => haux (n - k) k hk2 hkn rfl
    have hsig_1 : σ 1 = 1 := by
      have h1v : (1 : Fin (n + 1)).val = 1 := fin_one_val (by omega)
      by_contra hne
      have hv0 : (σ 1).val ≠ 0 := fun h => by
        have : σ 1 = σ 0 := (Fin.ext h).trans h0.symm
        have := congrArg Fin.val (σ.injective this); rw [h1v] at this; dsimp at this; omega
      have hv1 : (σ 1).val ≠ 1 := fun h => hne (Fin.ext (h.trans h1v.symm))
      have hv2 : 2 ≤ (σ 1).val := by omega
      have hfix := hdown (σ 1).val hv2 (by omega)
      have : σ 1 = σ ⟨(σ 1).val, by omega⟩ := by rw [hfix]
      have := congrArg Fin.val (σ.injective this)
      rw [h1v] at this; dsimp at this; omega
    ext x
    by_cases hx0 : x.val = 0
    · have : x = 0 := Fin.ext hx0; subst this; exact congrArg Fin.val h0
    · by_cases hx1 : x.val = 1
      · have : x = 1 := Fin.ext (by
          rw [fin_one_val (by omega)]; exact hx1)
        subst this; exact congrArg Fin.val hsig_1
      · exact congrArg Fin.val (hdown x.val (by omega) (by omega))

private lemma twist_C2_eq_one (σ : Equiv.Perm (Fin 3))
    (hσ : IsUnramifiedTwist (.C 2 (by decide)) σ) : σ = 1 := by
  rcases hσ with ⟨h0, hA⟩
  have h1 : σ 1 = 1 := by
    have hm := hA 0 1
    rw [h0] at hm
    have hv : affineCartan (.C 2 (by decide)) 0 1 = -1 := by simp [affineCartan]
    rw [hv] at hm
    have h1' : ∀ x : Fin 3, affineCartan (.C 2 (by decide)) 0 x = -1 → x = 1 := by
      intro x hx; fin_cases x <;> simp [affineCartan] at hx ⊢
    exact h1' (σ 1) hm
  ext x; fin_cases x
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · have hne0 : σ 2 ≠ 0 := by rw [← h0]; exact σ.injective.ne (by intro h; simp at h)
    have hne1 : σ 2 ≠ 1 := by rw [← h1]; exact σ.injective.ne (by intro h; simp at h)
    have h2 : σ 2 = 2 := by
      generalize hy : σ 2 = y at hne0 hne1 ⊢; fin_cases y <;> simp_all
    exact congrArg Fin.val h2

private lemma twist_A_eq_rev {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : IsUnramifiedTwist (.A n hn) σ) (hne : σ ≠ 1) :
    2 ≤ n ∧ ∀ i : Fin (n + 1), (σ i).val = if i.val = 0 then 0 else n + 1 - i.val := by
  rcases hσ with ⟨h0, hA⟩
  have hn2 : 2 ≤ n := by
    by_contra h; push Not at h
    have hn1 : n = 1 := by omega
    subst hn1; apply hne; ext x; fin_cases x
    · exact congrArg Fin.val h0
    · have hne0 : σ 1 ≠ 0 := by rw [← h0]; exact σ.injective.ne (by intro h; simp at h)
      have h1 : σ 1 = 1 := by
        generalize hy : σ 1 = y at hne0 ⊢; fin_cases y <;> simp_all
      exact congrArg Fin.val h1
  have hadj_iff : ∀ i j : Fin (n + 1),
      affineCartan (.A n hn) i j = -1 ↔ j = i + 1 ∨ i = j + 1 := by
    intro i j; rw [affineCartan_A_adj hn2]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, show (2 : ℤ) ≠ -1 by decide, false_iff, not_or]
      have h1 : (1 : Fin (n + 1)) ≠ 0 := fun h => by
        have := congrArg Fin.val h
        rw [fin_one_val (by omega)] at this
        dsimp at this; omega
      exact ⟨fun h => h1 (add_left_cancel ((add_zero i).trans h)).symm,
        fun h => h1 (add_left_cancel ((add_zero i).trans h)).symm⟩
    · rw [if_neg hij]; split_ifs with h <;> simp [h]
  have h01 : σ 1 = 1 ∨ σ 1 = ⟨n, by omega⟩ := by
    have hm := hA 0 1
    rw [h0, (hadj_iff 0 1).mpr (Or.inl (zero_add 1).symm)] at hm
    rcases (hadj_iff 0 (σ 1)).mp hm with h | h
    · left; rw [zero_add] at h; exact h
    · right; apply Fin.ext
      have hv := congrArg Fin.val h
      rw [Fin.val_add, fin_one_val (by omega), Fin.val_zero] at hv
      have hlt : (σ 1).val < n + 1 := (σ 1).isLt
      by_cases hsn : (σ 1).val = n
      · exact hsn
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hadd1 : ∀ k : ℕ, (hk : k < n) →
      (⟨k + 1, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ + 1 := by
    intro k hk; apply Fin.ext
    rw [Fin.val_add, fin_one_val (by omega)]; dsimp
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have h1eq : (1 : Fin (n + 1)) = ⟨1, by omega⟩ :=
    Fin.ext (fin_one_val (by omega))
  rcases h01 with h1 | h1n
  · exfalso; apply hne
    have hind : ∀ k : ℕ, (hk : k ≤ n) → σ ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          intro hk
          by_cases hk0 : k = 0
          · subst hk0; exact h0
          · by_cases hk1 : k = 1
            · subst hk1; rwa [← h1eq]
            · have hk2 : 2 ≤ k := by omega
              have hsk1 := ih (k - 1) (by omega) (by omega)
              have hsk2 := ih (k - 2) (by omega) (by omega)
              have hstep1 : (⟨k, by omega⟩ : Fin (n + 1)) = ⟨k - 1, by omega⟩ + 1 := by
                have := hadd1 (k - 1) (by omega)
                have heq : k - 1 + 1 = k := by omega
                simpa [heq] using this
              have hstep2 : (⟨k - 1, by omega⟩ : Fin (n + 1)) = ⟨k - 2, by omega⟩ + 1 := by
                have := hadd1 (k - 2) (by omega)
                have heq : k - 2 + 1 = k - 1 := by omega
                simpa [heq] using this
              have hm := hA (⟨k - 1, by omega⟩ : Fin (n + 1)) (⟨k, by omega⟩ : Fin (n + 1))
              rw [hsk1, (hadj_iff _ _).mpr (Or.inl hstep1)] at hm
              rcases (hadj_iff _ _).mp hm with heq | heq
              · exact heq.trans hstep1.symm
              · exfalso
                have hsame : σ ⟨k, by omega⟩ = ⟨k - 2, by omega⟩ := by
                  have := heq.symm.trans hstep2
                  exact add_right_cancel this
                rw [← hsk2] at hsame
                have := congrArg Fin.val (σ.injective hsame); dsimp at this; omega
    ext x; exact congrArg Fin.val (hind x.val (by have := x.isLt; omega))
  · refine ⟨hn2, ?_⟩
    have hrev_form : ∀ k : ℕ, (hk : k ≤ n) →
        σ ⟨k, by omega⟩ = if hk0 : k = 0 then 0 else ⟨n + 1 - k, by omega⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          intro hk
          by_cases hk0 : k = 0
          · subst hk0; simp [h0]
          · by_cases hk1 : k = 1
            · subst hk1; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte]
              rw [← h1eq]; exact h1n
            · have hk2 : 2 ≤ k := by omega
              simp only [hk0, ↓reduceDIte]
              have hsk1 : σ ⟨k - 1, by omega⟩ = ⟨n + 1 - (k - 1), by omega⟩ := by
                have := ih (k - 1) (by omega) (by omega)
                simp [show k - 1 ≠ 0 by omega] at this; exact this
              have hsk2 : σ ⟨k - 2, by omega⟩ = ⟨n + 1 - (k - 1), by omega⟩ + 1 := by
                have := ih (k - 2) (by omega) (by omega)
                by_cases hk2_eq : k = 2
                · subst hk2_eq; simp at this ⊢; rw [this]
                  apply Fin.ext
                  rw [Fin.val_add, fin_one_val (by omega)]
                  dsimp; rw [Nat.mod_self]
                · simp [show k - 2 ≠ 0 by omega] at this; rw [this]
                  have := hadd1 (n + 1 - (k - 1)) (by omega)
                  have heq : n + 1 - (k - 1) + 1 = n + 1 - (k - 2) := by omega
                  simpa [heq] using this
              have hstep1 : (⟨k, by omega⟩ : Fin (n + 1)) = ⟨k - 1, by omega⟩ + 1 := by
                have := hadd1 (k - 1) (by omega)
                have heq : k - 1 + 1 = k := by omega
                simpa [heq] using this
              have hstep_rev : (⟨n + 1 - (k - 1), by omega⟩ : Fin (n + 1)) =
                  ⟨n + 1 - k, by omega⟩ + 1 := by
                have := hadd1 (n + 1 - k) (by omega)
                have heq : n + 1 - k + 1 = n + 1 - (k - 1) := by omega
                simpa [heq] using this
              have hm := hA (⟨k - 1, by omega⟩ : Fin (n + 1)) (⟨k, by omega⟩ : Fin (n + 1))
              rw [hsk1, (hadj_iff _ _).mpr (Or.inl hstep1)] at hm
              rcases (hadj_iff _ _).mp hm with heq | heq
              · exfalso
                rw [← hsk2] at heq
                have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
              · exact add_right_cancel (heq.symm.trans hstep_rev)
    intro i
    have hi := hrev_form i.val (by omega)
    have hieq : (⟨i.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
    rw [hieq] at hi
    rw [hi]; split_ifs <;> rfl

lemma quasiSplit_miraculous_iff (T : SimpleType) (σ : Equiv.Perm (Fin (T.rank + 1)))
    (J : Finset (Fin (T.rank + 1)))
    (hσ : IsUnramifiedTwist T σ) (hne : σ ≠ 1) (hstab : IsStable T σ J) :
    IsMiraculous T J ↔ QuasiSplitMiraculousSpec T σ J := by
  rw [isMiraculous_iff_split T J]
  cases T with
  | B n hn => exact absurd (twist_B_eq_one hn σ hσ) hne
  | C n hn =>
      simp only [SplitMiraculousSpec, QuasiSplitMiraculousSpec, iff_false]
      rintro ⟨rfl, _, _⟩
      exact hne (twist_C2_eq_one σ hσ)
  | D n hn => simp [SplitMiraculousSpec, QuasiSplitMiraculousSpec]
  | E6 => simp [SplitMiraculousSpec, QuasiSplitMiraculousSpec]
  | E7 => simp [SplitMiraculousSpec, QuasiSplitMiraculousSpec]
  | E8 => simp [SplitMiraculousSpec, QuasiSplitMiraculousSpec]
  | F4 => simp [SplitMiraculousSpec, QuasiSplitMiraculousSpec]
  | G2 => simp [SplitMiraculousSpec, QuasiSplitMiraculousSpec]
  | A n hn =>
      obtain ⟨hn2, hσ_val⟩ := twist_A_eq_rev hn σ hσ hne
      have hσ_invol : ∀ x : Fin (n + 1), σ (σ x) = x := by
        intro x; apply Fin.ext
        rw [hσ_val (σ x), hσ_val x]
        by_cases hx0 : x.val = 0
        · simp [hx0]
        · have hne0 : n + 1 - x.val ≠ 0 := by omega
          simp [hx0, hne0]; omega
      have hcompl_stab : ∀ x : Fin (n + 1), x ∉ J → σ x ∉ J := by
        intro x hx hmem
        have := hstab (σ x) hmem
        rw [hσ_invol x] at this
        exact hx this
      constructor
      · rintro ⟨⟨a, hJ⟩, _⟩
        have hnot_a : a ∉ J := by rw [hJ]; simp
        have hnot_a1 : a + 1 ∉ J := by rw [hJ]; simp
        have hmem_pair : ∀ x : Fin (n + 1), x ∉ J → x = a ∨ x = a + 1 := by
          intro x hx; rw [hJ] at hx
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
          tauto
        have ha_ne0 : a.val ≠ 0 := by
          intro ha0
          have ha : a = 0 := Fin.ext ha0
          have h1not : (1 : Fin (n + 1)) ∉ J := by
            rw [← zero_add (1 : Fin (n + 1)), ← ha]; exact hnot_a1
          have hs1 := hmem_pair (σ 1) (hcompl_stab 1 h1not)
          have hs1v : (σ 1).val = n := by
            rw [hσ_val 1, fin_one_val (by omega)]; simp
          rcases hs1 with h | h
          · have := congrArg Fin.val h; rw [hs1v, ha0] at this; omega
          · have := congrArg Fin.val h
            rw [hs1v, ha, zero_add,
              fin_one_val (by omega)] at this; omega
        have ha_nen : a.val ≠ n := by
          intro han
          have ha1 : a + 1 = 0 := by
            apply Fin.ext
            rw [Fin.val_add, han, fin_one_val (by omega),
              Nat.mod_self]; rfl
          have hsa := hmem_pair (σ a) (hcompl_stab a hnot_a)
          have hsav : (σ a).val = 1 := by rw [hσ_val a, han]; simp [show n ≠ 0 by omega]
          rcases hsa with h | h
          · have := congrArg Fin.val h; rw [hsav, han] at this; omega
          · have := congrArg Fin.val h; rw [hsav, ha1] at this; dsimp at this; omega
        have ha1_val : (a + 1).val = a.val + 1 := by
          rw [Fin.val_add, fin_one_val (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have hsa_mem := hmem_pair (σ a) (hcompl_stab a hnot_a)
        have hsa1_mem := hmem_pair (σ (a + 1)) (hcompl_stab (a + 1) hnot_a1)
        have hsav : (σ a).val = n + 1 - a.val := by rw [hσ_val a]; simp [ha_ne0]
        have hsa1v : (σ (a + 1)).val = n - a.val := by
          rw [hσ_val (a + 1), ha1_val]; simp
        have hn_eq : n = 2 * a.val := by
          rcases hsa_mem with h1 | h1 <;> rcases hsa1_mem with h2 | h2
          · have v1 := congrArg Fin.val h1; have v2 := congrArg Fin.val h2
            rw [hsav] at v1; rw [hsa1v] at v2; omega
          · have v1 := congrArg Fin.val h1; have v2 := congrArg Fin.val h2
            rw [hsav] at v1; rw [hsa1v, ha1_val] at v2; omega
          · have v1 := congrArg Fin.val h1; have v2 := congrArg Fin.val h2
            rw [hsav, ha1_val] at v1; rw [hsa1v] at v2; omega
          · have v1 := congrArg Fin.val h1; have v2 := congrArg Fin.val h2
            rw [hsav, ha1_val] at v1; rw [hsa1v, ha1_val] at v2; omega
        let m := a.val
        have hm1 : 1 ≤ m := by dsimp [m]; omega
        have hJ_iff : ∀ i : Fin (n + 1), i ∈ J ↔ i.val ≠ m ∧ i.val ≠ m + 1 := by
          intro i; rw [hJ]; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨fun hv => h2 (Fin.ext hv), fun hv => h1 (Fin.ext (hv.trans ha1_val.symm))⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun he => h2 ((congrArg Fin.val he).trans ha1_val),
              fun he => h1 (congrArg Fin.val he)⟩
        let f : Fin (n - 1) → Fin (n + 1) := fun k => a + ⟨k.val + 2, by omega⟩
        have hf_inj : Function.Injective f := fun k l h => by
          have := add_left_cancel h
          have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
        have hf_mem : ∀ k : Fin (n - 1), f k ∈ J := fun k => by
          rw [hJ]; simp only [Finset.mem_erase, Finset.mem_univ, and_true, f]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have h1 := add_left_cancel h
            have hv := congrArg Fin.val h1
            rw [fin_one_val (by omega)] at hv
            dsimp at hv; omega
          · have h1 : (⟨k.val + 2, by omega⟩ : Fin (n + 1)) = 0 := by
              have := congrArg (fun z => -a + z) h; simp at this
            have hv := congrArg Fin.val h1; dsimp at hv; omega
        have hf_surj : ∀ x ∈ J, ∃ k : Fin (n - 1), f k = x := fun x hx => by
          rw [hJ] at hx; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
          let d : Fin (n + 1) := x - a
          have hd0 : d ≠ 0 := fun h => hx.2 (eq_of_sub_eq_zero h)
          have hd1 : d ≠ 1 := fun h => hx.1 (by
            calc x = a + (x - a) := (add_sub_cancel a x).symm
              _ = a + 1 := by rw [show x - a = d from rfl, h])
          have hdv0 : d.val ≠ 0 := fun h => hd0 (Fin.ext h)
          have hdv1 : d.val ≠ 1 := fun h => hd1 (Fin.ext (by
            rw [fin_one_val (by omega)]; exact h))
          refine ⟨⟨d.val - 2, by omega⟩, ?_⟩
          dsimp [f]
          have hdeq : (⟨d.val - 2 + 2, by omega⟩ : Fin (n + 1)) = d := Fin.ext (by dsimp; omega)
          rw [hdeq]; exact add_sub_cancel a x
        let g : Fin (n - 1) → J := fun k => ⟨f k, hf_mem k⟩
        have hgbij : Function.Bijective g :=
          ⟨fun k l h => hf_inj (congrArg Subtype.val h),
           fun ⟨x, hx⟩ => let ⟨k, hk⟩ := hf_surj x hx; ⟨k, Subtype.ext hk⟩⟩
        let e : J ≃ Fin (n - 1) := (Equiv.ofBijective g hgbij).symm
        have he_f : ∀ i : J, f (e i) = i.1 := fun i =>
          congrArg Subtype.val ((Equiv.ofBijective g hgbij).apply_symm_apply i)
        have hmat : ∀ i j : J, leviCartan (.A n hn) J i j = cartanA (n - 1) (e i) (e j) := by
          intro i j; dsimp [leviCartan]
          rw [← he_f i, ← he_f j]
          dsimp [f]
          rw [affineCartan_A_rot hn a, affineCartan_A_adj hn2]
          dsimp [cartanA, simplyLacedMatrix]
          let k := e i; let l := e j
          have heq : ((⟨k.val + 2, by omega⟩ : Fin (n + 1)) = ⟨l.val + 2, by omega⟩) ↔ (k = l) := by
            constructor <;> intro h <;>
              exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
          have hstep : ∀ u v : Fin (n - 1),
              ((⟨v.val + 2, by omega⟩ : Fin (n + 1)) = ⟨u.val + 2, by omega⟩ + 1) ↔
              v.val = u.val + 1 := by
            intro u v
            constructor
            · intro h
              have hv := congrArg Fin.val h
              rw [Fin.val_add, fin_one_val (by omega)] at hv
              dsimp at hv
              by_cases hu : u.val + 2 = n
              · rw [show u.val + 2 + 1 = n + 1 by omega, Nat.mod_self] at hv; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
            · intro h; apply Fin.ext
              rw [Fin.val_add, fin_one_val (by omega)]
              dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
          by_cases hkl : e i = e j
          · rw [if_pos (heq.mpr hkl), if_pos hkl]
          · rw [if_neg (mt heq.mp hkl), if_neg hkl]
            simp only [hstep (e i) (e j), hstep (e j) (e i)]
        have hrev_e : ∀ i j : J, σ i.1 = j.1 → (e j).val = n - 2 - (e i).val := by
          intro i j hsij
          have hfi : (f (e i)).val = (m + (e i).val + 2) % (n + 1) := by
            dsimp [f, m]; rw [Fin.val_add]; dsimp; congr 1
          have hfj : (f (e j)).val = (m + (e j).val + 2) % (n + 1) := by
            dsimp [f, m]; rw [Fin.val_add]; dsimp; congr 1
          have hrev_f : ∀ k : Fin (n - 1), σ (f k) = f ⟨n - 2 - k.val, by omega⟩ := by
            intro k; apply Fin.ext
            have hfk : (f k).val = (m + k.val + 2) % (n + 1) := by
              dsimp [f, m]; rw [Fin.val_add]; dsimp; congr 1
            have hfk' : (f ⟨n - 2 - k.val, by omega⟩).val =
                (m + (n - 2 - k.val) + 2) % (n + 1) := by
              dsimp [f, m]; rw [Fin.val_add]; dsimp; congr 1
            rw [hσ_val (f k), hfk, hfk']
            by_cases hlt : k.val < m - 1
            · have h1 : (m + k.val + 2) % (n + 1) = m + k.val + 2 := Nat.mod_eq_of_lt (by omega)
              have h2 : (m + (n - 2 - k.val) + 2) % (n + 1) = m - 1 - k.val := by
                have : m + (n - 2 - k.val) + 2 = (n + 1) + (m - 1 - k.val) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [h1, h2]; simp; omega
            · by_cases heq : k.val = m - 1
              · have h1 : (m + k.val + 2) % (n + 1) = 0 := by
                  rw [show m + k.val + 2 = n + 1 by omega, Nat.mod_self]
                have h2 : (m + (n - 2 - k.val) + 2) % (n + 1) = 0 := by
                  rw [show m + (n - 2 - k.val) + 2 = n + 1 by omega, Nat.mod_self]
                rw [h1, h2]; simp
              · have h1 : (m + k.val + 2) % (n + 1) = k.val + 1 - m := by
                  have : m + k.val + 2 = (n + 1) + (k.val + 1 - m) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                have h2 : (m + (n - 2 - k.val) + 2) % (n + 1) = m + (n - 2 - k.val) + 2 :=
                  Nat.mod_eq_of_lt (by omega)
                rw [h1, h2]; simp [show k.val + 1 - m ≠ 0 by omega]; omega
          have hfe : f (e j) = f ⟨n - 2 - (e i).val, by omega⟩ := by
            rw [he_f j, ← hsij, ← he_f i, hrev_f (e i)]
          exact congrArg Fin.val (hf_inj hfe)
        exact ⟨m, hm1, hn_eq, hσ_val, hJ_iff, e, hmat, hrev_e⟩
      · rintro ⟨m, hm1, hn_eq, _, hJ_iff, _⟩
        let a : Fin (n + 1) := ⟨m, by omega⟩
        have ha1 : (a + 1).val = m + 1 := by
          rw [Fin.val_add, fin_one_val (by omega)]
          dsimp [a]; exact Nat.mod_eq_of_lt (by omega)
        have hJ : J = (Finset.univ.erase a).erase (a + 1) := by
          ext i; rw [hJ_iff i]; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun ⟨h1, h2⟩ => ⟨fun he => h2 ((congrArg Fin.val he).trans ha1),
            fun he => h1 (congrArg Fin.val he)⟩,
            fun ⟨h1, h2⟩ => ⟨fun hv => h2 (Fin.ext hv),
              fun hv => h1 (Fin.ext (hv.trans ha1.symm))⟩⟩
        exact ⟨⟨a, hJ⟩, by rw [hJ]; exact cartanIso_A_adj_erase hn a⟩

lemma relRank_pos_and_lt (T : SimpleType) (σ : Equiv.Perm (Fin (T.rank + 1)))
    (hσ : IsUnramifiedTwist T σ) (hne : σ ≠ 1) :
    0 < relRank T σ ∧ relRank T σ < T.rank := by
  have hrank_pos : 1 ≤ T.rank := by cases T <;> dsimp [SimpleType.rank] <;> omega
  let orb : Fin (T.rank + 1) → Set (Fin (T.rank + 1)) := fun i => {j | SameOrbit σ i j}
  let OrbSet : Set (Set (Fin (T.rank + 1))) :=
    {S | ∃ i : Fin (T.rank + 1), i ≠ 0 ∧ S = orb i}
  have hOrb_eq : relRank T σ = OrbSet.ncard := rfl
  have hOrb_img :
      OrbSet = orb '' ((Finset.univ.erase (0 : Fin (T.rank + 1))) : Set (Fin (T.rank + 1))) := by
    ext S; simp only [OrbSet, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun ⟨i, hi, hS⟩ => ⟨i, hi, hS.symm⟩, fun ⟨i, hi, hS⟩ => ⟨i, hi, hS.symm⟩⟩
  have hfin : OrbSet.Finite := Set.toFinite OrbSet
  constructor
  · rw [hOrb_eq]
    have hmem : orb ⟨1, by omega⟩ ∈ OrbSet :=
      ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega, rfl⟩
    exact Set.ncard_pos hfin |>.mpr ⟨_, hmem⟩
  · rw [hOrb_eq]
    have hex : ∃ x : Fin (T.rank + 1), x ≠ 0 ∧ σ x ≠ x := by
      by_contra h; push Not at h
      apply hne; ext x
      by_cases hx0 : x = 0
      · subst hx0; exact congrArg Fin.val hσ.1
      · exact congrArg Fin.val (h x hx0)
    obtain ⟨x, hx0, hxsx⟩ := hex
    have hsx0 : σ x ≠ 0 := by rw [← hσ.1]; exact σ.injective.ne hx0
    have horb_eq : orb (σ x) = orb x := by
      have hord_pos : 0 < orderOf σ := orderOf_pos σ
      ext j; simp only [orb, Set.mem_ofPred_eq, SameOrbit]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        rw [pow_succ, Equiv.Perm.mul_apply]; exact hk
      · rintro ⟨k, hk⟩
        refine ⟨k + (orderOf σ - 1), ?_⟩
        have hpow : σ ^ (k + (orderOf σ - 1)) * σ = σ ^ k := by
          rw [← pow_succ, show k + (orderOf σ - 1) + 1 = k + orderOf σ by omega,
            pow_add, pow_orderOf_eq_one, mul_one]
        calc (σ ^ (k + (orderOf σ - 1))) (σ x) = (σ ^ (k + (orderOf σ - 1)) * σ) x := rfl
          _ = (σ ^ k) x := by rw [hpow]
          _ = j := hk
    let dom : Finset (Fin (T.rank + 1)) := (Finset.univ.erase 0).erase (σ x)
    have hsub : OrbSet ⊆ orb '' (dom : Set (Fin (T.rank + 1))) := by
      intro S hS
      rcases hS with ⟨i, hi0, rfl⟩
      by_cases hisx : i = σ x
      · subst hisx
        refine ⟨x, ?_, horb_eq.symm⟩
        simp only [dom, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨Ne.symm hxsx, hx0⟩
      · refine ⟨i, ?_, rfl⟩
        simp only [dom, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨hisx, hi0⟩
    have hle1 : OrbSet.ncard ≤ (orb '' (dom : Set (Fin (T.rank + 1)))).ncard :=
      Set.ncard_le_ncard hsub (dom.finite_toSet.image orb)
    have hle2 : (orb '' (dom : Set (Fin (T.rank + 1)))).ncard ≤ dom.card := by
      calc (orb '' (dom : Set (Fin (T.rank + 1)))).ncard
          ≤ (dom : Set (Fin (T.rank + 1))).ncard := Set.ncard_image_le dom.finite_toSet
        _ = dom.card := Set.ncard_coe_finset dom
    have hdom_card : dom.card = T.rank - 1 := by
      have hsx_mem : σ x ∈ Finset.univ.erase (0 : Fin (T.rank + 1)) :=
        Finset.mem_erase.mpr ⟨hsx0, Finset.mem_univ _⟩
      dsimp [dom]
      rw [Finset.card_erase_of_mem hsx_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    omega

theorem main_proof :
    (∀ (T : SimpleType) (J : Finset (Fin (T.rank + 1))),
      J ≠ Finset.univ → relDim T J = 0 ∨ (T.rank : ℤ) ≤ relDim T J) ∧
    (∀ (T : SimpleType) (J : Finset (Fin (T.rank + 1))),
      IsMiraculous T J ↔ SplitMiraculousSpec T J) ∧
    (∀ (T : SimpleType) (σ : Equiv.Perm (Fin (T.rank + 1))) (J : Finset (Fin (T.rank + 1))),
      IsUnramifiedTwist T σ → σ ≠ 1 → IsStable T σ J →
      (IsMiraculous T J ↔ QuasiSplitMiraculousSpec T σ J)) ∧
    (∀ (T : SimpleType) (σ : Equiv.Perm (Fin (T.rank + 1))) (J : Finset (Fin (T.rank + 1))),
      IsUnramifiedTwist T σ → σ ≠ 1 → IsStable T σ J → J ≠ Finset.univ →
      relDim T J ≠ (relRank T σ : ℤ)) := by
  refine ⟨relDim_universal_bound, isMiraculous_iff_split, quasiSplit_miraculous_iff, ?_⟩
  intro T σ J hσ hne _ hJ
  obtain ⟨hpos, hlt⟩ := relRank_pos_and_lt T σ hσ hne
  rcases relDim_universal_bound T J hJ with h0 | hge <;> omega

end MO346949Proof


theorem OMA.solution : type_of% @OMA.S_mo_346949.main :=
  MO346949Proof.main_proof
