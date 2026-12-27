import OMAReductions.R_mo_359491_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_359491_R1_H1_R1_H2

open Classical Pointwise
open OMA.S_mo_359491

private def Reach {Γ Q : Type} [Group Q] (V : Finset Q) (T : Finset Γ) (φ : Γ → Q) :
    ℕ → Q → Q → Prop
  | 0, u, v => u ∈ V ∧ u = v
  | n + 1, u, v => ∃ z, Reach V T φ n u z ∧ v ∈ V ∧ ∃ t ∈ T, φ t * z = v

private lemma reach_trans {Γ Q : Type} [Group Q] {V : Finset Q} {T : Finset Γ} {φ : Γ → Q}
    {m n : ℕ} {u v w : Q} (h1 : Reach V T φ m u v) (h2 : Reach V T φ n v w) :
    Reach V T φ (m + n) u w := by
  induction n generalizing w with
  | zero =>
      rcases h2 with ⟨_, rfl⟩
      exact h1
  | succ n ih =>
      rcases h2 with ⟨z, hz, hw, t, ht, htz⟩
      exact ⟨z, ih hz, hw, t, ht, htz⟩

private theorem solution_proof : OMA.R_mo_359491_R1_H1_R1.H2 := by
  intro Γ _ hNF
  unfold OMA.S_mo_359491.Folner at hNF
  push Not at hNF
  obtain ⟨S, ε, hε, hNoF⟩ := hNF
  obtain ⟨s₀, hs₀, -⟩ := hNoF {1} (Finset.singleton_nonempty 1)
  have hS : (0 : ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨s₀, hs₀⟩)
  set k₀ : ℝ := S.card / (S.card + ε)
  have hk : k₀ * (S.card + ε) = S.card :=
    div_mul_cancel₀ _ (by linarith : (0 : ℝ) < S.card + ε).ne'
  have hk₀1 : k₀ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hSδ : (S.card : ℝ) * (1 - k₀) ≤ ε := by nlinarith
  set T : Finset Γ := insert 1 (S ∪ S.image (·⁻¹))
  have h1T : (1 : Γ) ∈ T := Finset.mem_insert_self 1 _
  have hST : S ⊆ T := fun s hs => Finset.mem_insert_of_mem (Finset.mem_union_left _ hs)
  have hinvT : ∀ s ∈ S, s⁻¹ ∈ T := fun s hs =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
  refine ⟨S, k₀, ⟨s₀, hs₀⟩, div_pos hS (by linarith), hk₀1, fun M =>
    ⟨T * T ^ M, hST.trans (Finset.subset_mul_left _ (Finset.one_mem_pow h1T)),
      fun Q _ φ hφinj hφmul V hVne hVinter => le_of_not_gt fun hltM => ?_⟩⟩
  have hTB : T ⊆ T * T ^ M := Finset.subset_mul_left _ (Finset.one_mem_pow h1T)
  have hBM : T ^ M ⊆ T * T ^ M := Finset.subset_mul_right _ h1T
  have hφ1 : φ 1 = 1 := by simpa using hφmul 1 (hTB h1T) 1 (hTB h1T)
  let Conn : Q → Q → Prop := fun u v => (∃ n, Reach V T φ n u v) ∧ ∃ n, Reach V T φ n v u
  have hConn_trans : ∀ {u v w}, Conn u v → Conn v w → Conn u w :=
    fun ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨c, hc⟩, d, hd⟩ =>
      ⟨⟨a + c, reach_trans ha hc⟩, d + b, reach_trans hd hb⟩
  let Comp : Q → Finset Q := fun u => V.filter (Conn u)
  let Comps : Finset (Finset Q) := V.image Comp
  have hrefl : ∀ v ∈ V, v ∈ Comp v := fun v hv =>
    Finset.mem_filter.2 ⟨hv, ⟨0, hv, rfl⟩, 0, hv, rfl⟩
  have hComp_eq : ∀ {x y}, Conn x y → Comp x = Comp y := fun h =>
    Finset.filter_congr fun _ _ => ⟨hConn_trans (And.symm h), hConn_trans h⟩
  have hComps_disj : Set.PairwiseDisjoint (Comps : Set (Finset Q)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    simp only [Finset.mem_coe, Comps, Finset.mem_image] at hC₁ hC₂
    rcases hC₁ with ⟨x, _, rfl⟩
    rcases hC₂ with ⟨y, _, rfl⟩
    exact Finset.disjoint_left.2 fun v h₁ h₂ =>
      hne (hComp_eq (hConn_trans (Finset.mem_filter.1 h₁).2 (And.symm (Finset.mem_filter.1 h₂).2)))
  have hstep : ∀ s ∈ S, ∀ u ∈ V, φ s * u ∈ V → Conn u (φ s * u) := fun s hs u hu h =>
    ⟨⟨1, u, ⟨hu, rfl⟩, h, s, hST hs, rfl⟩, 1, _, ⟨h, rfl⟩, hu, s⁻¹, hinvT s hs, by
      rw [← mul_assoc, ← hφmul _ (hTB (hinvT s hs)) _ (hTB (hST hs)), inv_mul_cancel, hφ1,
        one_mul]⟩
  have hBdry : ∀ s ∈ S, ∑ C ∈ Comps, ((C.image (φ s * ·) \ C).card : ℝ) ≤
      (V.image (φ s * ·) \ V).card := fun s hs => by
    rw [← Nat.cast_sum, ← Finset.card_biUnion]
    · refine Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
      simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_image, Comps] at hx ⊢
      obtain ⟨_, ⟨c, -, rfl⟩, ⟨u, hu, rfl⟩, hnot⟩ := hx
      have hu' := Finset.mem_filter.1 hu
      exact ⟨⟨u, hu'.1, rfl⟩, fun h =>
        hnot (Finset.mem_filter.2 ⟨h, hConn_trans hu'.2 (hstep s hs u hu'.1 h)⟩)⟩
    · exact fun C₁ h₁ C₂ h₂ hne => ((Finset.disjoint_image (mul_right_injective _)).2
        (hComps_disj h₁ h₂ hne)).mono Finset.sdiff_subset Finset.sdiff_subset
  have hVs : ∀ s ∈ S, ((V.image (φ s * ·) \ V).card : ℝ) < (1 - k₀) * V.card := fun s hs => by
    have h := Finset.card_sdiff_add_card_inter (V.image (φ s * ·)) V
    rw [Finset.inter_comm, Finset.card_image_of_injective _ (mul_right_injective _)] at h
    have : ((V.image (φ s * ·) \ V).card : ℝ) + (V ∩ V.image (φ s * ·)).card = V.card := by
      exact_mod_cast h
    linarith [hVinter s hs]
  have hVC : V.card ≤ ∑ C ∈ Comps, C.card := (Finset.card_le_card (t := Comps.biUnion id)
    fun v hv => Finset.mem_biUnion.2 ⟨_, Finset.mem_image_of_mem Comp hv, hrefl v hv⟩).trans
      Finset.card_biUnion_le
  obtain ⟨_, hCmem, hC_lt⟩ :
      ∃ C ∈ Comps, ∑ s ∈ S, ((C.image (φ s * ·) \ C).card : ℝ) < ε * C.card := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [Finset.sum_comm, ← Finset.mul_sum]
    have h := Finset.sum_lt_sum_of_nonempty ⟨s₀, hs₀⟩ fun s hs => (hBdry s hs).trans_lt (hVs s hs)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have : (V.card : ℝ) ≤ ∑ C ∈ Comps, (C.card : ℝ) := by exact_mod_cast hVC
    linarith [mul_le_mul_of_nonneg_right hSδ (Nat.cast_nonneg V.card),
      mul_le_mul_of_nonneg_left this hε.le]
  obtain ⟨c₀, hc₀V, rfl⟩ := Finset.mem_image.1 hCmem
  let R : ℕ → Finset Q := fun k => V.filter fun x => ∃ m ≤ k, Reach V T φ m c₀ x
  obtain ⟨k, hk, hsub⟩ : ∃ k ≤ V.card, R (k + 1) ⊆ R k := by
    by_contra hc
    have : ∀ k, k ≤ V.card + 1 → k ≤ (R k).card := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih => exact fun hk => (ih (by omega)).trans_lt (Finset.card_lt_card
          ⟨Finset.monotone_filter_right _ fun x _ ⟨m, hm, h⟩ => ⟨m, by omega, h⟩,
            fun h => hc ⟨k, by omega, h⟩⟩)
    have := (this _ le_rfl).trans (Finset.card_filter_le _ _)
    omega
  have hRk : ∀ n x, Reach V T φ n c₀ x → x ∈ R k := by
    intro n
    induction n with
    | zero => rintro x ⟨hx, rfl⟩; exact Finset.mem_filter.2 ⟨hx, 0, Nat.zero_le _, hx, rfl⟩
    | succ n ih =>
      rintro x ⟨z, hz, hx, t, ht, htz⟩
      obtain ⟨m, hm, h⟩ := (Finset.mem_filter.1 (ih z hz)).2
      exact hsub (Finset.mem_filter.2 ⟨hx, m + 1, by omega, z, h, hx, t, ht, htz⟩)
  have hlift0 : ∀ n ≤ M, ∀ v, Reach V T φ n c₀ v → ∃ w ∈ T ^ n, φ w * c₀ = v := by
    intro n
    induction n with
    | zero => rintro - v ⟨-, rfl⟩; exact ⟨1, Finset.one_mem_pow h1T, by rw [hφ1, one_mul]⟩
    | succ n ih =>
      rintro hn v ⟨z, hz, -, t, ht, rfl⟩
      obtain ⟨w, hw, rfl⟩ := ih (by omega) z hz
      exact ⟨t * w, by rw [pow_succ']; exact Finset.mul_mem_mul ht hw, by
        rw [hφmul _ (hTB ht) _ (hBM (Finset.pow_subset_pow_right h1T (by omega) hw)), mul_assoc]⟩
  have hlift : ∀ v ∈ Comp c₀, ∃ w ∈ T ^ M, φ w * c₀ = v := fun v hv => by
    obtain ⟨⟨n, hn⟩, -⟩ := (Finset.mem_filter.1 hv).2
    obtain ⟨m, hm, h⟩ := (Finset.mem_filter.1 (hRk n v hn)).2
    obtain ⟨w, hw, hwv⟩ := hlift0 m (by omega) v h
    exact ⟨w, Finset.pow_subset_pow_right h1T (by omega) hw, hwv⟩
  set F : Finset Γ := (T ^ M).filter fun w => φ w * c₀ ∈ Comp c₀
  obtain ⟨s, hs, hsgt⟩ := hNoF F ⟨1, Finset.mem_filter.2 ⟨Finset.one_mem_pow h1T, by
    rw [hφ1, one_mul]; exact hrefl c₀ hc₀V⟩⟩
  have hCF : (Comp c₀).card ≤ F.card := Finset.card_le_card_of_surjOn (φ · * c₀) fun v hv => by
    obtain ⟨w, hw, rfl⟩ := hlift v hv
    exact ⟨w, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hw, hv⟩), rfl⟩
  have hsB : ∀ x ∈ F.image (s * ·) \ F, x ∈ T * T ^ M := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hx).1
    exact Finset.mul_mem_mul (hST hs) (Finset.mem_filter.1 hw).1
  have hFC : (F.image (s * ·) \ F).card ≤ ((Comp c₀).image (φ s * ·) \ Comp c₀).card := by
    refine Finset.card_le_card_of_injOn (φ · * c₀) (fun x hx => ?_)
      fun x hx y hy h => hφinj (hsB x hx) (hsB y hy) (mul_right_cancel h)
    obtain ⟨hx, hxF⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)
    obtain ⟨w, hwF, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hw, hwC⟩ := Finset.mem_filter.1 hwF
    have e : φ (s * w) * c₀ = φ s * (φ w * c₀) := by
      rw [hφmul _ (hTB (hST hs)) _ (hBM hw), mul_assoc]
    refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨Finset.mem_image.2 ⟨_, hwC, e.symm⟩,
      fun h => hxF ?_⟩)
    obtain ⟨w', hw', h'⟩ := hlift _ h
    rw [← hφinj (hBM hw') (Finset.mul_mem_mul (hST hs) hw) (mul_right_cancel h')]
    exact Finset.mem_filter.2 ⟨hw', by rwa [h']⟩
  have h1 : ((F.image (s * ·) \ F).card : ℝ) ≤ ((Comp c₀).image (φ s * ·) \ Comp c₀).card := by
    exact_mod_cast hFC
  have h2 : ((Comp c₀).card : ℝ) ≤ F.card := by exact_mod_cast hCF
  have h3 : (((Comp c₀).image (φ s * ·) \ Comp c₀).card : ℝ) ≤
      ∑ s ∈ S, (((Comp c₀).image (φ s * ·) \ Comp c₀).card : ℝ) :=
    Finset.single_le_sum (f := fun s => (((Comp c₀).image (φ s * ·) \ Comp c₀).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hs
  linarith [mul_le_mul_of_nonneg_left h2 hε.le]

end OMA.P_mo_359491_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_359491_R1_H1_R1.H2 :=
  OMA.P_mo_359491_R1_H1_R1_H2.solution_proof
