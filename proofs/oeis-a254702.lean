import OMAStatements.S_oeis_a254702
import Mathlib

open OMA.S_oeis_a254702 Finset PowerSeries

instance : Fintype (BitVec 8) := .ofEquiv _ BitVec.equivFin.symm.toEquiv

def g (b : BitVec 8) := ∀ i : Fin 4, #{t : Fin 5 | b[i.val + t]} ≠ 2

instance : DecidablePred g := fun _ => by unfold g; infer_instance

def F : ℕ → BitVec 8 → ℤ
  | 0, _ => 1
  | k + 1, b => ∑ c with g c ∧ b ||| c = c, F k c

theorem Q : ∀ k b, g b → ∑ i ∈ range 9, (-1) ^ i * (Nat.choose 8 i) * F (k + i) b = 0
  | 0 => by decide +kernel
  | k + 1 => fun b h => by
    simp_rw [add_right_comm k 1, F, mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun c h => Q k c (by grind)

def S (n) (b : BitVec 8) : Finset (Fin 8 → Fin (n + 1)) := {x | (∀ i : Fin 8, b[i] → x i = 0) ∧ ∀ v < n, ∀ i : Fin 4, #{t : Fin 5 | (x ⟨i + t, by lia⟩).val ≤ v} ≠ 2}

theorem P : ∀ n b, F n b = #(S n b)
  | 0, b => by
    have : S 0 b = univ := by ext; simp [S]; grind
    simp [F, this]
  | n + 1, b => by
    rw [F, sum_congr rfl fun c h => P n c, ← Nat.cast_sum, ← card_sigma]
    symm
    congr 1
    apply card_nbij' (fun x => ⟨BitVec.ofFnLE fun i => decide (x i = 0), fun i => (⟨x i - 1, by lia⟩ : Fin (n + 1))⟩) (fun p (i : Fin 8) => if p.1[i] then 0 else (p.2 i).succ)
    · intro x h
      simp [S] at h ⊢
      refine ⟨⟨fun i => ?_, by ext; simp; grind⟩, by simp +contextual, fun v k => by simpa using h.2 (v + 1) k⟩
      convert h.2 0 (by lia) i using 4
      grind
    · intro ⟨c, y⟩ h
      simp [S] at h ⊢
      refine ⟨by grind, ?_⟩
      rintro (_ | v) k i
      · convert h.1.1 i using 4
        grind
      · convert h.2.2 v k i using 4
        grind
    · intro x h
      ext i
      simp
      grind
    · intro ⟨c, y⟩ h
      simp [S] at h ⊢
      constructor <;> ext i
      · simp
      · grind

theorem R {n w} (y : Fin w → ℕ) (h : ∀ t, y t ≤ n) (k : 2 < w) : (∃ S ∈ (univ : Finset (Fin w)).powersetCard 2, ∃ v < n + 1, (∀ t ∈ S, y t ≤ v) ∧ (∃ t ∈ S, y t = v) ∧ (∀ t ∉ S, v ≤ y t) ∧ ∃ t ∉ S, y t = v) ↔ ∀ v < n, #{t | y t ≤ v} ≠ 2 := by
  constructor
  · rintro ⟨S, l, v, _⟩ u _ _
    simp at l
    obtain _ | _ := lt_or_ge u v
    · have := eq_of_subset_of_card_le (s := {t | y t ≤ u}) (t := S) (by intro; grind) (by lia)
      grind
    · have := eq_of_subset_of_card_le (s := S) (t := {t | y t ≤ u}) (by intro; grind) (by lia)
      grind
  · intro l
    obtain ⟨v, f, m, o⟩ : ∃ v ≤ n, 2 < #{t | y t ≤ v} ∧ #{t | y t < v} < 2 := by
      by_contra! z
      have q (v) : v ≤ n → #{t | y t < v} < 2 := by
        induction v with
        | zero => simp
        | succ => grind
      have := z n le_rfl (by simp [h, k])
      have := q n le_rfl
      lia
    obtain ⟨S, p, q, r⟩ := exists_subsuperset_card_eq (s := {t | y t < v}) (t := {t | y t ≤ v}) (by intro; grind) o.le m.le
    obtain ⟨c, _, _⟩ := exists_mem_notMem_of_card_lt_card (o.trans_eq r.symm)
    obtain ⟨d, _, _⟩ := exists_mem_notMem_of_card_lt_card (r.trans_lt m)
    exact ⟨S, by simp [r], v, by grind⟩

theorem A (n) : a n = F n 0 := by
  rw [P, a, S]
  congr 2
  ext x
  have k (i t) (h : i + t < 8) : OMA.S_oeis_a254702.get x (i + t) = x ⟨i + t, h⟩ := dif_pos h
  have r (i) (h : i < 4) := R (n := n) (fun t : Fin 5 => OMA.S_oeis_a254702.get x (i + t)) (by grind) (by simp)
  simp only [good, decide_eq_true_eq, mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨by simp, fun v l i => by simpa (disch := lia) [k] using (r i i.2).1 (h i i.2) v l⟩, fun h i l => (r i l).2 fun v m => by simpa (disch := lia) [k] using h.2 v m ⟨i, l⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a254702.main := by
  have h (k) := Q k 0 (by decide)
  have v : a 1 = 86 ∧ a 2 = 1140 ∧ a 3 = 6808 ∧ a 4 = 26759 ∧ a 5 = 81390 ∧ a 6 = 208114 ∧ a 7 = 469376 ∧ a 8 = 962541 := by
    simp only [A]
    decide +kernel
  simp only [← A] at h
  generalize a = f at *
  simp [sum_range_succ, Nat.choose] at h
  refine ⟨?_, fun n k => ?_⟩
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_ratCast, ← map_ofNat C, v] <;> norm_num
    have := h (n + 1)
    qify at this
    grind
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
  have := h (n + 1)
  qify at this
  grind
