import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev Side (k : ℕ) := Fin k × Bool

private def boxes {k : ℕ} (a b : Side k → ℝ) : Set E2 :=
  ⋃ i : Fin k, {z | (a (i, false) ≤ z 0 ∧ z 0 ≤ a (i, true)) ∧
    (b (i, false) ≤ z 1 ∧ z 1 ≤ b (i, true))}

private def Ordered {k : ℕ} (a b : Side k → ℝ) : Prop :=
  ∀ i, a (i, false) < a (i, true) ∧ b (i, false) < b (i, true)

private def Generic {k m : ℕ} (p : Fin m → E2) (a b : Side k → ℝ) : Prop :=
  Function.Injective a ∧ Function.Injective b ∧
  (∀ i v, a i ≠ p v 0 ∧ b i ≠ p v 1) ∧
  ∀ i j u v, u ≠ v →
    p u 0 ≠ p v 0 ∨ p u 1 ≠ p v 1 →
    (p v 0 - p u 0) * (b j - p u 1) ≠
      (p v 1 - p u 1) * (a i - p u 0)

private theorem pickFin (n : ℕ) (S : Fin n → Set ℝ) (D : Set ℝ) (hD : D.Finite)
    (hS : ∀ i, (S i).Infinite) :
    ∃ f : Fin n → ℝ, Function.Injective f ∧ ∀ i, f i ∈ S i ∧ f i ∉ D := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨f, hf, hmem⟩ := ih (fun i => S i.succ) (fun i => hS i.succ)
    obtain ⟨x, hx, hxD⟩ := (hS 0).exists_notMem_finite (hD.union (finite_range f))
    have hxf (i : Fin n) : x ≠ f i :=
      fun he => hxD (Or.inr ⟨i, he.symm⟩)
    refine ⟨Fin.cons x f, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro _
        rfl
      · intro he
        exact False.elim (hxf j (by simpa only [Fin.cons_zero, Fin.cons_succ] using he))
      · intro he
        exact False.elim (hxf i (by simpa only [Fin.cons_zero, Fin.cons_succ] using he.symm))
      · intro he
        exact congrArg Fin.succ (hf (by simpa only [Fin.cons_succ] using he))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using And.intro hx (fun hd => hxD (Or.inl hd))
      · simpa only [Fin.cons_succ] using hmem j

private theorem pick {ι : Type} [Fintype ι] (S : ι → Set ℝ) {D : Set ℝ}
    (hD : D.Finite) (hS : ∀ i, (S i).Infinite) :
    ∃ f : ι → ℝ, Function.Injective f ∧ ∀ i, f i ∈ S i ∧ f i ∉ D := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨f, hf, hmem⟩ := pickFin _ (S ∘ e.symm) D hD (fun i => hS (e.symm i))
  exact ⟨f ∘ e, hf.comp e.injective, fun i => by simpa using hmem (e i)⟩

private theorem pick_endpoints {k m : ℕ} (p : Fin m → E2)
    (S₀ S₁ : Side k → Set ℝ) (h₀ : ∀ i, (S₀ i).Infinite) (h₁ : ∀ i, (S₁ i).Infinite) :
    ∃ a b : Side k → ℝ, Generic p a b ∧ (∀ i, a i ∈ S₀ i) ∧ (∀ i, b i ∈ S₁ i) := by
  obtain ⟨a, ha, hax⟩ := pick S₀ (finite_range fun v => p v 0) h₀
  let Y (i : Side k × Fin m × Fin m) : ℝ :=
    p i.2.1 1 + (p i.2.2 1 - p i.2.1 1) * (a i.1 - p i.2.1 0) /
      (p i.2.2 0 - p i.2.1 0)
  obtain ⟨b, hb, hby⟩ := pick S₁ ((finite_range fun v => p v 1).union (finite_range Y)) h₁
  have hax' (i : Side k) (v : Fin m) : a i ≠ p v 0 :=
    fun h => (hax i).2 ⟨v, h.symm⟩
  refine ⟨a, b, ⟨ha, hb, fun i v => ⟨hax' i v, ?_⟩, ?_⟩,
      fun i => (hax i).1, fun i => (hby i).1⟩
  · exact fun h => (hby i).2 (Or.inl ⟨v, h.symm⟩)
  · intro i j u v _ huv h
    by_cases hx : p v 0 = p u 0
    · have hy : p v 1 - p u 1 ≠ 0 :=
        sub_ne_zero.mpr ((huv.resolve_left (fun h => h hx.symm)).symm)
      have ha' : a i - p u 0 ≠ 0 := sub_ne_zero.mpr (hax' i u)
      exact (mul_ne_zero hy ha') (by simpa only [hx, sub_self, zero_mul] using h.symm)
    · apply (hby j).2
      refine Or.inr ⟨(i, u, v), ?_⟩
      change p u 1 + (p v 1 - p u 1) * (a i - p u 0) / (p v 0 - p u 0) = b j
      have heq : (p v 1 - p u 1) * (a i - p u 0) / (p v 0 - p u 0) =
          b j - p u 1 :=
        (div_eq_iff (sub_ne_zero.mpr hx)).mpr (h.symm.trans (mul_comm _ _))
      rw [heq]
      ring

private theorem dist_lt_four_mul_of_coord_bounds {x y : E2} {r : ℝ} (hr : 0 < r)
    (h : ∀ i : Fin 2, |x i - y i| ≤ 2*r) : dist x y < 4*r := by
  have hs (i : Fin 2) : dist (x i) (y i) ^ 2 ≤ (2*r)^2 := by
    rw [Real.dist_eq]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (h i)
  have he := EuclideanSpace.dist_sq_eq x y
  rw [Fin.sum_univ_two] at he
  refine (sq_lt_sq₀ dist_nonneg (by positivity)).mp ?_
  linarith [hs 0, hs 1, sq_pos_of_pos hr]

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1

open OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro m p A W hA hW hAW
  have hradius (x : A) : ∃ r : ℝ, 0 < r ∧ Metric.ball (x : E2) (4*r) ⊆ W := by
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hW x (hAW x.2)
    refine ⟨R/4, by positivity, ?_⟩
    rw [show 4 * (R / 4) = R by ring]
    exact hball
  choose r hr hlarge using hradius
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover (fun x : A => Metric.ball (x : E2) (r x))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
  let k := s.card
  let e : Fin k ≃ s := s.equivFin.symm
  let c (i : Fin k) : A := (e i).val
  let I (j : Fin 2) (v : Side k) : Set ℝ :=
    if v.2 then Ioo ((c v.1).val j + r (c v.1)) ((c v.1).val j + 2*r (c v.1))
    else Ioo ((c v.1).val j - 2*r (c v.1)) ((c v.1).val j - r (c v.1))
  have hI (j : Fin 2) (v : Side k) : (I j v).Infinite := by
    have hp := hr (c v.1)
    unfold I
    split <;> exact Set.Ioo_infinite (by linarith)
  obtain ⟨a, b, hgen, ha, hb⟩ := pick_endpoints p (I 0) (I 1) (hI 0) (hI 1)
  have low (i : Fin k) :
      (c i).val 0 - 2*r (c i) < a (i, false) ∧ a (i, false) < (c i).val 0 - r (c i) ∧
      (c i).val 1 - 2*r (c i) < b (i, false) ∧ b (i, false) < (c i).val 1 - r (c i) := by
    have h₀ := ha (i, false)
    have h₁ := hb (i, false)
    simp only [I, Bool.false_eq_true, if_false] at h₀ h₁
    exact ⟨h₀.1, h₀.2, h₁.1, h₁.2⟩
  have high (i : Fin k) :
      (c i).val 0 + r (c i) < a (i, true) ∧ a (i, true) < (c i).val 0 + 2*r (c i) ∧
      (c i).val 1 + r (c i) < b (i, true) ∧ b (i, true) < (c i).val 1 + 2*r (c i) := by
    have h₀ := ha (i, true)
    have h₁ := hb (i, true)
    simp only [I, if_true] at h₀ h₁
    exact ⟨h₀.1, h₀.2, h₁.1, h₁.2⟩
  refine ⟨k, a, b, ?_, hgen, ?_, ?_⟩
  · intro i
    obtain ⟨_, h₀, _, h₁⟩ := low i
    obtain ⟨h₀', _, h₁', _⟩ := high i
    have hp := hr (c i)
    constructor <;> linarith
  · intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hzs, hzx⟩ := mem_iUnion.mp hz
    let i := e.symm ⟨z, hzs⟩
    have hc : c i = z := congrArg Subtype.val (e.apply_symm_apply _)
    have hd : dist x (c i).val < r (c i) := hc.symm ▸ hzx
    have hd' (j : Fin 2) : |x j - (c i).val j| < r (c i) := by
      rw [← Real.dist_eq]
      exact (PiLp.dist_apply_le x (c i).val j).trans_lt hd
    obtain ⟨_, h₀, _, h₁⟩ := low i
    obtain ⟨h₀', _, h₁', _⟩ := high i
    have hx₀ := abs_lt.mp (hd' 0)
    have hx₁ := abs_lt.mp (hd' 1)
    exact mem_iUnion.mpr ⟨i, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro x hx
    obtain ⟨i, ⟨ha₀, ha₁⟩, ⟨hb₀, hb₁⟩⟩ := mem_iUnion.mp hx
    apply hlarge (c i)
    apply dist_lt_four_mul_of_coord_bounds (hr (c i))
    obtain ⟨h₀, _, h₁, _⟩ := low i
    obtain ⟨_, h₀', _, h₁'⟩ := high i
    intro j
    have hzero : |x 0 - (c i).val 0| ≤ 2*r (c i) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hone : |x 1 - (c i).val 1| ≤ 2*r (c i) := abs_le.mpr ⟨by linarith, by linarith⟩
    fin_cases j
    · exact hzero
    · exact hone
