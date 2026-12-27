import OMAStatements.S_oeis_a401159
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/- Original statement by aaaaaaaa-d (#5200). The column encoding and original
three-column incidence count are due to caa1982 (#6077). The proof by
@follperson and OpenAI Codex generalized the binomial moment calculation. -/
open OMA.S_oeis_a401159 Finset

def cols (n : ℕ) := (univ : Finset (Finset (Fin n))).filter (·.card ≤ 2)
def mats (n m) := Fintype.piFinset (fun _ : Fin m => cols n)
def common {n m} (t : Fin m → Finset (Fin n)) := univ.filter fun i => ∀ j, i ∈ t j
abbrev good {n m} (t : Fin m → Finset (Fin n)) :=
  ∀ i, (univ.filter fun j => i ∈ t j).card ≤ 2

theorem count (n m) : T n m = ((mats n m).filter good).card := by
  classical
  let e : (Fin n → Fin m → Bool) ≃ (Fin m → Finset (Fin n)) :=
    ⟨fun A j => univ.filter fun i => A i j, fun t i j => decide (i ∈ t j),
     by intro A; funext i j; simp, by intro t; funext j; ext; simp⟩
  unfold T
  rw [Fintype.card_congr (e.subtypeEquiv (p:=Admissible)
    (q:=fun t => t ∈ (mats n m).filter good) (by
      intro A; simp [e,mats,cols,good,Admissible,Fintype.mem_piFinset]))]
  exact Fintype.card_coe _

-- Count pairs consisting of a matrix and k rows full of ones, by fixing
-- those rows first and choosing each column independently.
theorem moment (n m k : ℕ) :
    ∑ t ∈ mats n m, (common t).card.choose k =
      n.choose k * (∑ j ∈ Icc k 2, (n-k).choose (j-k)) ^ m := by
  let U := (univ : Finset (Fin n)).powersetCard k
  have split (t : Fin m → Finset (Fin n)) :
      (common t).card.choose k = ∑ s ∈ U, if s ⊆ common t then 1 else 0 := by
    rw [← card_filter, ← card_powersetCard]
    congr 1
    ext s
    simp [U,mem_powersetCard,and_comm]
  simp_rw [split]
  rw [sum_comm, ← show U.card = n.choose k by simp [U,card_powersetCard]]
  refine sum_const_nat fun s hs => ?_
  have hk := (mem_powersetCard.mp hs).2
  have eq : (mats n m).filter (s ⊆ common ·) =
      Fintype.piFinset (fun _ : Fin m => (cols n).filter (s ⊆ ·)) := by
    ext t
    simp [mats,common,Fintype.mem_piFinset,forall_and,subset_iff]
    grind
  rw [← card_filter, eq, Fintype.card_piFinset]
  simp only [prod_const,card_univ,Fintype.card_fin]
  congr 1
  have f : Set.MapsTo (@card (Fin n)) ((cols n).filter (s ⊆ ·)) (Icc k 2) := by
    intro t ht
    obtain ⟨h,g⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨hk ▸ card_le_card g,(mem_filter.mp h).2⟩
  rw [card_eq_sum_card_fiberwise f]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_Icc.mp hj
  rw [show ((cols n).filter (s ⊆ ·)).filter (·.card = j) =
      (univ.powersetCard j).filter (s ⊆ ·) by
        ext t; simp [cols,mem_powersetCard]; grind,
    card_filter_powersetCard_subset s univ j (subset_univ _) (by omega), hk]
  simp

theorem size (n m) : (mats n m).card = (1+n+n.choose 2)^m := by
  simpa [show Icc 0 2 = range 3 by decide,sum_range_succ] using moment n m 0

theorem OMA.solution : type_of% @OMA.S_oeis_a401159.main := by
  constructor
  · intro n _
    rw [count, filter_true_of_mem, size]
    exact fun t _ i => (card_le_univ _).trans (by simp)
  intro n hn
  have h1 := moment n 3 1
  have h2 := moment n 3 2
  simp [show Icc 1 2 = ({1,2} : Finset ℕ) by decide,show 1+(n-1)=n by omega] at h1
  simp at h2
  have h : T n 3 + n*n^3 = (1+n+n.choose 2)^3 + n.choose 2 := by
    rw [count, ← h1, ← size, ← h2,card_filter,card_eq_sum_ones,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have g : good t ↔ (common t).card = 0 := by
      simp only [good,common,card_eq_zero,filter_eq_empty_iff,mem_univ,true_implies]
      refine forall_congr' fun i => ?_
      have e := @card_filter_eq_iff _ (univ : Finset (Fin 3)) (fun j => i ∈ t j) _
      have b := card_le_univ (univ.filter (fun j => i ∈ t j))
      simp only [card_univ,Fintype.card_fin,mem_univ,true_implies] at e b
      rw [← e]
      omega
    have b : (common t).card ≤ 2 :=
      (card_le_card (show common t ⊆ t 0 from fun _ hi => (mem_filter.mp hi).2 0)).trans
        (mem_filter.mp (Fintype.mem_piFinset.mp ht 0)).2
    rw [if_congr g rfl rfl]
    generalize (common t).card = a at *
    interval_cases a <;> simp
  have j : 2 * n.choose 2 = n * (n-1) := by
    rw [Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have e : 2 * (1+n+n.choose 2) = 2 + n + n^2 := by
    nlinarith [show n-1+1=n by omega]
  nlinarith only [h,e,congrArg (· ^ 3) e]
