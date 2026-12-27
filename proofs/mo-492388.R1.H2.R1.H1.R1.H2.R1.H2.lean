import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1

private def Move (T : Set ℝ) := {A : Set ℝ // A.Countable ∧ A ⊆ T}

private def join {T : Set ℝ} (A B : Move T) : Move T :=
  ⟨A.val ∪ B.val, A.property.1.union B.property.1, union_subset A.property.2 B.property.2⟩

theorem OMA.solution : OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro T h
  obtain ⟨r, p, d, hd, hsmall, hstep⟩ := h
  let c (A B : Move T) (k : ℕ) := d A (join A B) k + d (join A B) B k
  let cut (n : ℕ) (A B : Move T) := (n + 1) * max (n + 1) (c A B n)
  let G (n : ℕ) (A B : Move T) :=
    ((hsmall A (cut n A B)).union
      ((hstep A (join A B) (Or.inl subset_union_left)).union
        (hstep (join A B) B (Or.inr subset_union_right)))).toFinset
  refine ⟨fun n A B => if ha : A.Countable ∧ A ⊆ T then
    if hb : B.Countable ∧ B ⊆ T then G n ⟨A, ha⟩ ⟨B, hb⟩ else ∅
    else ∅, ?_⟩
  intro A hcount hsub x hx
  let P (n : ℕ) : Move T := ⟨A n, hcount n, hsub n⟩
  by_contra hn
  have havoid (n : ℕ) : x ∉ G n (P n) (P (n + 1)) := by
    intro hh
    apply hn
    exact ⟨n, by simpa only [dif_pos (And.intro (hcount _) (hsub _)), P] using hh⟩
  have hcut (n : ℕ) : ¬ r (P n) x ≤ cut n (P n) (P (n + 1)) := by
    intro hle
    apply havoid n
    simp only [G, Finite.mem_toFinset]
    exact Or.inl ⟨hx n, hle⟩
  have hgrad (n : ℕ) (hp : p x ≤ n) :
      r (P (n + 1)) x ≤ r (P n) x + c (P n) (P (n + 1)) n := by
    let W := join (P n) (P (n + 1))
    have hW : x ∈ W.val := Or.inl (hx n)
    have ha : r W x ≤ r (P n) x + d (P n) W (p x) := by
      apply le_of_not_gt
      intro hh
      apply havoid n
      simp only [G, Finite.mem_toFinset]
      exact Or.inr (Or.inl ⟨hx n, hW, hh⟩)
    have hb : r (P (n + 1)) x ≤ r W x + d W (P (n + 1)) (p x) := by
      apply le_of_not_gt
      intro hh
      apply havoid n
      simp only [G, Finite.mem_toFinset]
      exact Or.inr (Or.inr ⟨hW, hx (n + 1), hh⟩)
    have hda := hd (P n) W hp
    have hdb := hd W (P (n + 1)) hp
    change r (P (n + 1)) x ≤ r (P n) x + (d (P n) W n + d W (P (n + 1)) n)
    omega
  -- After the point index, avoiding the cutoff bounds the drift by the initial rank.
  let C := r (P (p x)) x
  have hg (j : ℕ) : r (P (p x + j)) x ≤ (p x + j + 1) * C := by
    induction j with
    | zero =>
      simpa only [Nat.add_zero, Nat.one_mul, C] using Nat.mul_le_mul_right C (Nat.succ_pos (p x))
    | succ j ih =>
      let n := p x + j
      have hc : c (P n) (P (n + 1)) n ≤ C := by
        by_contra! hbad
        apply hcut n
        exact ih.trans (Nat.mul_le_mul_left _ (hbad.le.trans (le_max_right _ _)))
      calc
        _ ≤ r (P n) x + c (P n) (P (n + 1)) n := hgrad n (Nat.le_add_right _ _)
        _ ≤ (n + 1) * C + C := Nat.add_le_add ih hc
        _ = (n + 1 + 1) * C := (Nat.succ_mul (n + 1) C).symm
  exact hcut (p x + C) ((hg C).trans
    (Nat.mul_le_mul_left _ ((by omega : C ≤ p x + C + 1).trans (le_max_left _ _))))
