import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology
open Set OMA.S_mo_496032

namespace OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]

private def badTimes (F : ℝ → S → E3) : Set ℝ := {t | ¬ Function.Injective (F t)}

private def embeddingEdge (f g : S → E3) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (fun x => f x + t • (g x - f x)) ∧
    Function.Injective (fun x => f x + t • (g x - f x))

private def safelyJoined (f g : S → E3) : Prop :=
  ∃ F : ℝ → S → E3, SafeFamily F ∧ F 0 = f ∧ F 1 = g

private def timeEdge (B : Set ℝ) (a b : ℝ) : Prop :=
  a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
    a ∉ B ∧ b ∉ B ∧ a < b ∧ OrdConnected (B ∩ Icc a b)

private def rescale (a b t : ℝ) : ℝ := a + t * (b - a)

private theorem rescale_zero (a b : ℝ) : rescale a b 0 = a := by simp [rescale]

private theorem rescale_one (a b : ℝ) : rescale a b 1 = b := by unfold rescale; ring

private theorem rescale_mem {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rescale a b t ∈ Set.uIcc a b := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab]
    have hlo := mul_nonneg ht.1 (sub_nonneg.mpr hab)
    have hhi := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hab)
    constructor <;> dsimp [rescale] <;> linarith
  · rw [uIcc_of_ge hba]
    have hlo := mul_le_mul_of_nonpos_right ht.2 (sub_nonpos.mpr hba)
    have hhi := mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr hba)
    constructor <;> dsimp [rescale] <;> linarith

private theorem reparametrize {F : ℝ → S → E3} (hF : SafeFamily F)
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (hmem : MapsTo c (Icc 0 1) (Icc 0 1)) :
    SafeFamily (fun t => F (c t)) := by
  let C (p : ℝ × S) : ℝ × S := (c p.1, p.2)
  have hC : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2)))
      ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) ∞ C :=
    (hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hm : MapsTo C (Icc 0 1 ×ˢ (univ : Set S)) (Icc 0 1 ×ˢ (univ : Set S)) :=
    fun _ hp => ⟨hmem hp.1, hp.2⟩
  obtain ⟨hs, hi, ν, hv, hnorm, hsep⟩ := hF
  exact ⟨hs.comp hC.contMDiffOn hm, fun t ht => hi _ (hmem ht),
    fun t => ν (c t), hv.comp hC.continuous.continuousOn hm,
    fun t ht => hnorm _ (hmem ht), fun t ht => hsep _ (hmem ht)⟩

private theorem safe_subinterval {F : ℝ → S → E3} (hs : SafeFamily F)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    SafeFamily (fun t => F (rescale a b t)) :=
  reparametrize hs _ (contDiff_const.add (contDiff_id.mul contDiff_const))
    fun _ ht => ordConnected_Icc.uIcc_subset ha hb (rescale_mem ht)

private theorem safe_symm {f g : S → E3} (h : safelyJoined f g) : safelyJoined g f := by
  obtain ⟨F, hs, h0, h1⟩ := h
  refine ⟨fun t => F (rescale 1 0 t), safe_subinterval hs (by simp) (by simp), ?_, ?_⟩
  · simpa only [rescale_zero] using h1
  · simpa only [rescale_one] using h0

private theorem safeEdge_joined {f g : S → E3}
    (h : SafeFamily (fun (t : ℝ) x => f x + t • (g x - f x))) :
    safelyJoined f g := by
  refine ⟨_, h, ?_, ?_⟩
  · funext x
    simp
  · funext x
    simp

private theorem join_walk
    (concatenate : ∀ f g h : S → E3, safelyJoined f g → safelyJoined g h → safelyJoined f h)
    {f g : S → E3}
    (walk : Relation.ReflTransGen (Relation.SymmGen (fun f g : S → E3 =>
      SafeFamily (fun (t : ℝ) x => f x + t • (g x - f x)))) f g) :
    f = g ∨ safelyJoined f g := by
  induction walk with
  | refl => exact Or.inl rfl
  | @tail a b _ hedge ih =>
    rcases hedge with hedge | hedge
    · have hj := safeEdge_joined (f := a) (g := b) hedge
      rcases ih with heq | hj'
      · exact Or.inr (by simpa only [heq] using hj)
      · exact Or.inr (concatenate _ _ _ hj' hj)
    · have hj := safe_symm (safeEdge_joined (f := b) (g := a) hedge)
      rcases ih with heq | hj'
      · exact Or.inr (by simpa only [heq] using hj)
      · exact Or.inr (concatenate _ _ _ hj' hj)

-- Choose a safe representative with finitely many excursions into noninjective slices.
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F : ℝ → S → E3), SafeFamily F → Function.Injective (F 0) → Function.Injective (F 1) →
    ∃ (G : ℝ → S → E3) (n : ℕ) (lo hi : ℕ → ℝ),
      SafeFamily G ∧ G 0 = F 0 ∧ G 1 = F 1 ∧
      ((∀ i < n, 0 < lo i ∧ lo i ≤ hi i ∧ hi i < 1) ∧
        (∀ i j, i < j → j < n → hi i < lo j)) ∧
      {t | ¬ Function.Injective (G t)} ∩ Icc 0 1 = ⋃ i : Fin n, Icc (lo i) (hi i)

-- Bypass a single interval of noninjective slices.
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F : ℝ → S → E3), SafeFamily F → Function.Injective (F 0) → Function.Injective (F 1) →
    OrdConnected ({t | ¬ Function.Injective (F t)} ∩ Icc 0 1) →
    Relation.ReflTransGen
      (fun f g : S → E3 => ∀ t ∈ Icc (0 : ℝ) 1,
        IsImmersion (fun x => f x + t • (g x - f x)) ∧
          Function.Injective (fun x => f x + t • (g x - f x))) (F 0) (F 1)

-- Cut between successive components of the bad-time set.
def H3 : Prop :=
  ∀ (B : Set ℝ) (n : ℕ) (lo hi : ℕ → ℝ),
    ((∀ i < n, 0 < lo i ∧ lo i ≤ hi i ∧ hi i < 1) ∧
      (∀ i j, i < j → j < n → hi i < lo j)) →
    B = (⋃ i : Fin n, Icc (lo i) (hi i)) →
    Relation.ReflTransGen (fun a b : ℝ =>
      a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
      a ∉ B ∧ b ∉ B ∧ a < b ∧ OrdConnected (B ∩ Icc a b)) 0 1

-- Match the two continuous normals at the common slice and concatenate.
def H4 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ConnectedSpace S] [ChartedSpace E2 S]
    (f g h : S → E3),
    (∃ F : ℝ → S → E3, SafeFamily F ∧ F 0 = f ∧ F 1 = g) →
    (∃ F : ℝ → S → E3, SafeFamily F ∧ F 0 = g ∧ F 1 = h) →
    ∃ F : ℝ → S → E3, SafeFamily F ∧ F 0 = f ∧ F 1 = h

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro finiteTimes oneInterval cut concatenate S _ _ _ _ _ _ _
  dsimp only
  intro f g hf hg walk
  change Relation.ReflTransGen embeddingEdge f g
  have joined := join_walk (concatenate S) walk
  rcases joined with rfl | ⟨F, hF, h0, h1⟩
  · exact Relation.ReflTransGen.refl
  subst f
  subst g
  obtain ⟨G, n, lo, hi, hG, g0, g1, hs, hbad⟩ := finiteTimes S F hF hf.2 hg.2
  let B := badTimes G ∩ Icc 0 1
  have route := cut B n lo hi hs hbad
  have edges {a b : ℝ} (hab : timeEdge B a b) :
      Relation.ReflTransGen embeddingEdge (G a) (G b) := by
    obtain ⟨ha, hb, haB, hbB, hab, hsingle⟩ := hab
    have haI : Function.Injective (G a) := by
      by_contra h
      exact haB ⟨h, ha⟩
    have hbI : Function.Injective (G b) := by
      by_contra h
      exact hbB ⟨h, hb⟩
    let A := fun t => G (rescale a b t)
    have hA : OrdConnected (badTimes A ∩ Icc 0 1) := by
      refine ordConnected_def.mpr ?_
      intro x hx y hy z hz
      have hmap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
          rescale a b t ∈ Icc a b := by
        simpa only [uIcc_of_le hab.le] using (rescale_mem (a := a) (b := b) ht)
      have hsend {t : ℝ} (ht : t ∈ badTimes A ∩ Icc 0 1) :
          rescale a b t ∈ B ∩ Icc a b :=
        ⟨⟨ht.1, Icc_subset_Icc ha.1 hb.2 (hmap ht.2)⟩, hmap ht.2⟩
      have hm : Monotone (rescale a b) := by
        intro t u htu
        have hm' := mul_le_mul_of_nonneg_right htu (sub_nonneg.mpr hab.le)
        dsimp [rescale]
        linarith
      exact ⟨(hsingle.out (hsend hx) (hsend hy) ⟨hm hz.1, hm hz.2⟩).1.1,
        ⟨hx.2.1.trans hz.1, hz.2.trans hy.2.2⟩⟩
    have he := oneInterval S A (safe_subinterval hG ha hb)
      (by simpa only [A, rescale_zero] using haI)
      (by simpa only [A, rescale_one] using hbI) hA
    delta embeddingEdge
    simpa only [A, rescale_zero, rescale_one] using he
  rw [← g0, ← g1]
  exact Relation.ReflTransGen.lift' G (fun _ _ h => edges h) 0 1 route

end OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
