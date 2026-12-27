import OMAStatements.S_mo_361376
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_361376

lemma tau_id {α : Type*} [LinearOrder α] [Finite α] (τ : Equiv.Perm α) (h : StrictMono τ) :
    τ = 1 := Equiv.ext (congrFun ((h.range_inj strictMono_id).1 (by simp)))

lemma count_one {n : ℕ} (s : Finset (Fin n)) (F : Finset (Equiv.Perm (Fin n)))
    (hF : ∀ σ ∈ F, StrictMonoOn σ (s : Set (Fin n))) :
    Nat.factorial s.card * F.card ≤ Nat.factorial n := by
  classical
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Equiv.Perm {x // x ∈ s})) ×ˢ F)
    (t := Finset.univ) (fun p => p.2 * Equiv.Perm.ofSubtype p.1) (by simp) ?_
  · simpa [Fintype.card_perm] using this
  rintro ⟨π, σ⟩ hp ⟨π', σ'⟩ hp' h
  have hσ := hF σ (by simpa using hp)
  have hσ' := hF σ' (by simpa using hp')
  have hs : ∀ x : {x // x ∈ s}, σ x = σ' (π' (π⁻¹ x)) := fun x => by
    simpa using DFunLike.congr_fun h (π⁻¹ x).1
  obtain rfl := mul_inv_eq_one.1 (tau_id (π' * π⁻¹) fun a b hab => by
    have h3 := hσ a.2 b.2 hab
    rw [hs a, hs b] at h3
    exact (hσ'.lt_iff_lt (Subtype.prop _) (Subtype.prop _)).1 h3)
  simpa using h

lemma count (n k : ℕ) : Nat.factorial k *
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => k ≤ lis σ)).card ≤
        Nat.choose n k * Nat.factorial n := by
  classical
  calc _ ≤ Nat.factorial k * ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          StrictMonoOn σ (s : Set (Fin n)))).card :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card fun σ hσ => by
          have hk : k ≤ lis σ := by simpa using hσ
          unfold lis at hk
          obtain ⟨t, ht, hte⟩ := Finset.exists_mem_eq_sup
            ((Finset.univ : Finset (Finset (Fin n))).filter
              (fun (s : Finset (Fin n)) => StrictMonoOn σ (s : Set (Fin n))))
            ⟨∅, by simp [StrictMonoOn]⟩ Finset.card
          have hk' : k ≤ t.card := by rw [← hte]; convert hk
          obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq hk'
          have htm : StrictMonoOn σ (t : Set (Fin n)) := by simpa using ht
          simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨s, ⟨Finset.subset_univ _, hc⟩, htm.mono (by exact_mod_cast hs)⟩).trans
          Finset.card_biUnion_le)
    _ ≤ ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), Nat.factorial n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs => ?_
        rw [← (Finset.mem_powersetCard.1 hs).2]
        exact count_one s _ (fun σ hσ => by simpa using hσ)
    _ = _ := by simp

open Classical in
noncomputable def L {n : ℕ} (r : Fin n → Fin n → Prop) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun s =>
    (∀ x ∈ s, ∀ y ∈ s, x < y → r x y) ∧ i ∈ s ∧ ∀ x ∈ s, x ≤ i)).sup Finset.card

lemma L_ex {n : ℕ} (r : Fin n → Fin n → Prop) (i : Fin n) : ∃ s : Finset (Fin n),
    ((∀ x ∈ s, ∀ y ∈ s, x < y → r x y) ∧ i ∈ s ∧ ∀ x ∈ s, x ≤ i) ∧ L r i = s.card := by
  classical
  obtain ⟨t, ht, hte⟩ := Finset.exists_mem_eq_sup
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun s =>
      (∀ x ∈ s, ∀ y ∈ s, x < y → r x y) ∧ i ∈ s ∧ ∀ x ∈ s, x ≤ i))
    ⟨{i}, by simp⟩ Finset.card
  refine ⟨t, (Finset.mem_filter.1 ht).2, ?_⟩
  rw [← hte]; unfold L; congr!

lemma L_lt {n : ℕ} (r : Fin n → Fin n → Prop) (htr : ∀ a b c, r a b → r b c → r a c)
    {i j : Fin n} (hij : i < j) (h : r i j) : L r i < L r j := by
  obtain ⟨s, ⟨h1, h2, h3⟩, h4⟩ := L_ex r i
  have hj : j ∉ s := fun hj => absurd (h3 j hj) (not_le.2 hij)
  have : (insert j s).card ≤ L r j := by
    unfold L
    apply Finset.le_sup (f := Finset.card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : ∀ x ∈ insert j s, x ≤ j := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact (h3 x hx).trans hij.le
    refine ⟨?_, Finset.mem_insert_self _ _, hle⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with hxj | hxs
    · subst hxj
      exact absurd (hle y hy) (not_le.2 hxy)
    · rcases Finset.mem_insert.1 hy with hyj | hys
      · subst hyj
        rcases (h3 x hxs).eq_or_lt with hxi | hlt
        · rw [hxi]; exact h
        · exact htr _ _ _ (h1 x hxs i h2 hlt) h
      · exact h1 x hxs y hys hxy
  rw [Finset.card_insert_of_notMem hj] at this
  omega

lemma L_pos {n : ℕ} (r : Fin n → Fin n → Prop) (i : Fin n) : 1 ≤ L r i := by
  obtain ⟨s, ⟨_, h2, _⟩, h4⟩ := L_ex r i
  rw [h4]; exact Finset.card_pos.2 ⟨i, h2⟩

lemma es (n : ℕ) (σ : Equiv.Perm (Fin n)) : n ≤ lis σ * lds σ := by
  let r : Fin n → Fin n → Prop := fun x y => σ x < σ y
  let q : Fin n → Fin n → Prop := fun x y => σ y < σ x
  have hr : ∀ i, L r i ≤ lis σ := fun i => Finset.sup_mono fun s hs => by
    simp at hs ⊢; exact hs.1
  have hq : ∀ i, L q i ≤ lds σ := fun i => Finset.sup_mono fun s hs => by
    simp at hs ⊢; exact hs.1
  have key : ∀ i j, (L r i, L q i) = (L r j, L q j) → ¬i < j := by
    intro i j he hij
    rw [Prod.mk.injEq] at he
    rcases lt_or_gt_of_ne (fun h => hij.ne (σ.injective h)) with h | h
    · exact (L_lt r (fun _ _ _ => lt_trans) hij h).ne he.1
    · exact (L_lt q (fun _ _ _ h1 h2 => h2.trans h1) hij h).ne he.2
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.Icc 1 (lis σ) ×ˢ Finset.Icc 1 (lds σ)) (fun i => (L r i, L q i))
    (fun i _ => by simp [L_pos, hr, hq]) fun i _ j _ h =>
      le_antisymm (not_lt.1 (key j i h.symm)) (not_lt.1 (key i j h))
  simpa using this

lemma det_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : |A.det| ≤ ∏ i, ∑ j, |A i j| := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.prod_univ_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i, A.transpose (σ i) i|
      = ∏ i, |A i (σ i)| := by
    intro σ
    rw [← Finset.abs_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Matrix.transpose_apply]
  simp_rw [this]
  rw [← Finset.sum_image (s := Finset.univ) (g := fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m))
    (f := fun p : Fin m → Fin m => ∏ i, |A i (p i)|) (fun a _ b _ h => Equiv.coe_fn_injective h)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p _; simp
  · intro p _ _; exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)

lemma det_sub {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℝ) (M d : ℝ) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hP : RowSumBounded P M) (hQ : RowSumBounded Q M) (hPQ : RowSumBounded (P - Q) d) :
    |P.det - Q.det| ≤ m * M ^ (m - 1) * d := by
  let f : MultilinearMap ℝ (fun _ : Fin m => PiLp 1 (fun _ : Fin m => ℝ)) ℝ :=
    (Matrix.detRowAlternating (n := Fin m) (R := ℝ)).toMultilinearMap.compLinearMap
      (fun _ => (WithLp.linearEquiv 1 ℝ (Fin m → ℝ)).toLinearMap)
  let e : Matrix (Fin m) (Fin m) ℝ → (Fin m → PiLp 1 (fun _ : Fin m => ℝ)) :=
    fun A i => WithLp.toLp 1 (A i)
  have hn : ∀ v : PiLp 1 (fun _ : Fin m => ℝ), ‖v‖ = ∑ j, |v j| := fun v => by
    simp [PiLp.norm_eq_of_L1]
  have hb : ∀ A B, 0 ≤ B → RowSumBounded A B → ‖e A‖ ≤ B := fun A B hB h =>
    (pi_norm_le_iff_of_nonneg hB).2 fun i => (hn _).trans_le (h i)
  have H := f.norm_image_sub_le_of_bound (C := 1) zero_le_one (fun v => by
    rw [one_mul]; simp_rw [hn]; exact det_le (fun i j => v i j)) (e P) (e Q)
  have h1 : ‖e P - e Q‖ ≤ d := hb (P - Q) d hd hPQ
  have h2 : max ‖e P‖ ‖e Q‖ ≤ M := max_le (hb _ _ hM hP) (hb _ _ hM hQ)
  refine H.trans ?_
  rw [Fintype.card_fin, one_mul]
  gcongr

section airy
variable {u u' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt u (u' x) x) (h2 : ∀ x, HasDerivAt u' (x * u x) x)
include h1 h2

lemma ksymm (x y : ℝ) : airyKernel u u' x y = airyKernel u u' y x := by
  unfold airyKernel
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), ← neg_sub y x, div_neg, ← neg_div]
    congr 1; ring

lemma kcont (x : ℝ) : Filter.Tendsto (fun y => airyKernel u u' x y) (nhds x)
        (nhds (airyKernel u u' x x)) := by
  have hg : HasDerivAt (fun y => u x * u' y - u' x * u y) (u x * (x * u x) - u' x * u' x) x :=
    ((h2 x).const_mul _).sub ((h1 x).const_mul _)
  have h := hg.tendsto_slope.neg
  change ContinuousAt (fun y => airyKernel u u' x y) x
  rw [continuousAt_iff_punctured_nhds]
  have e : airyKernel u u' x x = -(u x * (x * u x) - u' x * u' x) := by
    simp only [airyKernel, if_true]; ring
  rw [e]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : x ≠ y := Ne.symm hy
  rw [airyKernel, if_neg hy', slope_def_field, ← neg_sub y x, div_neg]
  congr 2; ring

lemma kderiv (x y s : ℝ) : HasDerivAt (fun s => airyKernel u u' (x + s) (y + s))
    (-(u (x + s) * u (y + s))) s := by
  have a1 := fun x : ℝ => (h1 (x + s)).comp_const_add x s
  have a2 := fun x : ℝ => (h2 (x + s)).comp_const_add x s
  by_cases h : x = y
  · subst h
    simp only [airyKernel, if_true]
    have := ((a2 x).pow 2).sub (((hasDerivAt_id s).const_add x).mul ((a1 x).pow 2))
    refine HasDerivAt.congr_deriv this ?_
    simp only [id, Pi.pow_apply]
    push_cast
    ring
  · simp only [airyKernel, add_left_inj, if_neg h, add_sub_add_right_eq_sub]
    have := (((a1 x).mul (a2 y)).sub ((a2 x).mul (a1 y))).div_const (x - y)
    refine HasDerivAt.congr_deriv this ?_
    have : x - y ≠ 0 := sub_ne_zero.2 h
    rw [div_eq_iff this]; ring

lemma kint (x y R : ℝ) : airyKernel u u' x y - airyKernel u u' (x + R) (y + R) =
          ∫ s in (0 : ℝ)..R, u (x + s) * u (y + s) := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (fun s _ => kderiv h1 h2 x y s) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_neg] at this
  simp only [add_zero] at this
  linarith

lemma kpsd (h0 : ∀ x y, Filter.Tendsto (fun R => airyKernel u u' (x + R) (y + R))
          Filter.atTop (nhds 0)) (m : ℕ) (xs c : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * airyKernel u u' (xs i) (xs j) := by
  have hA : Antitone fun s => ∑ i, ∑ j, c i * c j * airyKernel u u' (xs i + s) (xs j + s) :=
    antitone_of_hasDerivAt_nonpos (fun s => HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ => (kderiv h1 h2 _ _ s).const_mul _) fun s => by
      simpa only [Pi.zero_apply, mul_neg, Finset.sum_neg_distrib, neg_nonpos, Finset.sum_mul_sum,
        mul_mul_mul_comm] using mul_self_nonneg (∑ i, c i * u (xs i + s))
  simpa using hA.le_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (h0 _ _).const_mul _) 0

end airy
end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_361376.main := by
  refine ⟨fun u u' h1 h2 => ⟨ksymm h1 h2, kcont h1 h2, kint h1 h2, fun x R hR => by
    simpa using antitone_of_hasDerivAt_nonpos (kderiv h1 h2 x x)
      (fun s => neg_nonpos.2 (mul_self_nonneg _)) hR, kpsd h1 h2⟩, ?_, es, count⟩
  intro m A K M C hM hC hA hK hKA n hn
  rw [mul_assoc _ C]
  exact det_sub _ _ M _ hM (by positivity) (hK n) hA fun i => by
    simpa [abs_sub_comm] using hKA n hn i
