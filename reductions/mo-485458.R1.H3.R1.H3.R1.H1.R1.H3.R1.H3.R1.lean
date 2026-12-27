import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter MeasureTheory OMA.S_mo_485458
open scoped BigOperators Classical ENNReal Topology


namespace OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1

/-- Strictly lower density gives uniformly large copy scales. -/
def H1 : Prop :=
  ∀ (K : ℕ) (r B : ℝ), 0 < r → 0 < B → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : Set.Icc (0 : ℝ) 1,
    let P := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)
    let v := fun J : P => J.1.val
    let e := fun J : P => J.2.edgeSet.ncard
    let s := fun J : P => (n : ℝ) ^ v J * (p : ℝ) ^ e J
    ∀ J L : P, v J * e L < v L * e J → r < s J → B ≤ s L

/-- The copy count of extensions concentrates conditional on the fixed core. -/
def H2 : Prop :=
  ∀ (K : ℕ) (M ε : ℝ), 0 < M → 0 < ε → ∃ B : ℝ, 0 < B ∧
    ∀ (n : ℕ), 2 * K ≤ n → ∀ (p : Set.Icc (0 : ℝ) 1), 0 < (p : ℝ) →
    let P := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)
    let v := fun J : P => J.1.val
    let e := fun J : P => J.2.edgeSet.ncard
    let s := fun J : P => (n : ℝ) ^ v J * (p : ℝ) ^ e J
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let C := fun (J : P) (f : Fin (v J) ↪ Fin n) => Set.Ici (J.2.map f)
    let sub := fun (L F : P) => (∃ a b, L.2.Adj a b) ∧
      ∃ f : Fin (v L) ↪ Fin (v F), L.2.map f ≤ F.2
    ∀ (J F : P) (i : Fin (v J) ↪ Fin (v F)), J.2.map i ≤ F.2 →
      v J < e J → (∀ L, sub L F → v J * e L ≤ v L * e J) → s J ≤ M →
      (∀ L, sub L F → v J < v L → B ≤ s L) →
      ∀ g : Fin (v J) ↪ Fin n,
        let E := {f : Fin (v F) ↪ Fin n // i.trans f = g}
        let m := ∑ f : E, μ.real (C F f.1)
        μ.real (C J g) * (∑ f : E, ∑ h : E, μ.real (C F f.1 ∩ C F h.1)) - m ^ 2 ≤
          (ε * m) ^ 2

/-- Conditional variance controls copy weighting on every measurable event. -/
def H3 : Prop :=
  ∀ (n : ℕ) (p : Set.Icc (0 : ℝ) 1) (A S : Set (SimpleGraph (Fin n)))
    (ι : Type) [Fintype ι] (C : ι → Set (SimpleGraph (Fin n))),
      (∀ i, C i ⊆ A) →
      ∀ (c ε : ℝ), 0 < ε →
        let μ := SimpleGraph.binomialRandom (Fin n) p
        let m := ∑ i, μ.real (C i)
        μ.real A * (∑ i, ∑ j, μ.real (C i ∩ C j)) - m ^ 2 ≤ (ε * m) ^ 2 →
        c * μ.real A ≤ μ.real (A ∩ S) →
        (c - ε) * m ≤ ∑ i, μ.real (C i ∩ S)

/-- Critical planting for a pattern attaining its own maximum subpattern density. -/
def H4 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    ∃ c : ℝ, 0 < c ∧ ∀ (K : ℕ) (r M : ℝ), 0 < r → 0 < M →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
        (p : ℝ) < (n : ℝ) ^ (-(1 : ℝ) / (4 * (d : ℝ))) →
        δ ≤ (rigidityProbability n d p).toReal →
        (rigidityProbability n d p).toReal ≤ 1 - δ →
        let P := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)
        let v := fun J : P => J.1.val
        let e := fun J : P => J.2.edgeSet.ncard
        let s := fun J : P => (n : ℝ) ^ v J * (p : ℝ) ^ e J
        let μ := SimpleGraph.binomialRandom (Fin n) p
        let C := fun (J : P) (f : Fin (v J) ↪ Fin n) => Set.Ici (J.2.map f)
        let W := fun J : P => ∑ f, μ.real (C J f ∩ Set.univ)
        let sub := fun (L J : P) => (∃ a b, L.2.Adj a b) ∧
          ∃ f : Fin (v L) ↪ Fin (v J), L.2.map f ≤ J.2
        let S := {G : SimpleGraph (Fin n) | ¬ GenericallyUniversallyRigid G d}
        ∀ J : P, v J < e J → e J ≤ 4 * d * v J → (∀ L, sub L J → v J * e L ≤ v L * e J) →
          (∀ L, sub L J → r < W L) → r < s J → s J ≤ M →
          r < μ.real (⋃ f, C J f) →
          ∀ g, c * μ.real (C J g) ≤ μ.real (C J g ∩ S)

open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1 (upward_cylinder mapped_edges)

private theorem sub_trans {K : ℕ} {J L F : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val))}
    (hJL : ((∃ a b, J.2.Adj a b) ∧ ∃ i : Fin J.1.val ↪ Fin L.1.val, J.2.map i ≤ L.2)) (hLF : ((∃ a b, L.2.Adj a b) ∧ ∃ i : Fin L.1.val ↪ Fin F.1.val, L.2.map i ≤ F.2)) : ((∃ a b, J.2.Adj a b) ∧ ∃ i : Fin J.1.val ↪ Fin F.1.val, J.2.map i ≤ F.2) := by
  obtain ⟨he, f, hf⟩ := hJL
  obtain ⟨_, g, hg⟩ := hLF
  refine ⟨he, f.trans g, ?_⟩
  rw [show J.2.map (f.trans g) = (J.2.map f).map g from (SimpleGraph.map_map J.2 f g).symm]
  exact (SimpleGraph.map_monotone g hf).trans hg

private theorem cylinder_mono {K n : ℕ} {J F : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val))} {i : (Fin J.1.val ↪ Fin F.1.val)}
    (hi : J.2.map i ≤ F.2) (f : (Fin F.1.val ↪ Fin n)) :
    Set.Ici (F.2.map f) ⊆ Set.Ici (J.2.map (i.trans f)) := by
  intro G hG
  change J.2.map (i.trans f) ≤ G
  rw [show J.2.map (i.trans f) = (J.2.map i).map f from (SimpleGraph.map_map J.2 i f).symm]
  exact (SimpleGraph.map_monotone f hi).trans hG

private theorem occurs_mono {K n : ℕ} {J F : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val))} (h : ((∃ a b, J.2.Adj a b) ∧ ∃ i : Fin J.1.val ↪ Fin F.1.val, J.2.map i ≤ F.2)) :
    (⋃ f : Fin F.1.val ↪ Fin n, Set.Ici (F.2.map f)) ⊆
      ⋃ g : Fin J.1.val ↪ Fin n, Set.Ici (J.2.map g) := by
  obtain ⟨_, i, hi⟩ := h
  intro G hG
  obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hG
  exact Set.mem_iUnion.mpr ⟨i.trans f, cylinder_mono hi f hf⟩

private theorem vertex_pos {K : ℕ} {J F : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val))} (h : ((∃ a b, J.2.Adj a b) ∧ ∃ i : Fin J.1.val ↪ Fin F.1.val, J.2.map i ≤ F.2)) : 0 < J.1.val := by
  obtain ⟨u, _, _⟩ := h.1
  exact Nat.zero_lt_of_lt u.isLt

private theorem choose_core {K : ℕ} {J F : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val))}
    (hJF : ((∃ a b, J.2.Adj a b) ∧ ∃ i : Fin J.1.val ↪ Fin F.1.val, J.2.map i ≤ F.2)) (hMax : (∀ L : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val)), ((∃ a b, L.2.Adj a b) ∧ ∃ i : Fin L.1.val ↪ Fin F.1.val, L.2.map i ≤ F.2) → J.1.val * L.2.edgeSet.ncard ≤ L.1.val * J.2.edgeSet.ncard)) :
    ∃ T : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val)), ((∃ a b, T.2.Adj a b) ∧ ∃ i : Fin T.1.val ↪ Fin F.1.val, T.2.map i ≤ F.2) ∧ (∀ L : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val)), ((∃ a b, L.2.Adj a b) ∧ ∃ i : Fin L.1.val ↪ Fin F.1.val, L.2.map i ≤ F.2) → T.1.val * L.2.edgeSet.ncard ≤ L.1.val * T.2.edgeSet.ncard) ∧
      J.1.val * T.2.edgeSet.ncard = T.1.val * J.2.edgeSet.ncard ∧
      ∀ L : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val)), ((∃ a b, L.2.Adj a b) ∧ ∃ i : Fin L.1.val ↪ Fin F.1.val, L.2.map i ≤ F.2) → T.1.val < L.1.val → T.1.val * L.2.edgeSet.ncard < L.1.val * T.2.edgeSet.ncard := by
  let den (U : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val))) : ℝ := (U.2.edgeSet.ncard : ℝ) / (U.1.val : ℝ)
  have compare (U V : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val))) (hU : ((∃ a b, U.2.Adj a b) ∧ ∃ i : Fin U.1.val ↪ Fin F.1.val, U.2.map i ≤ F.2)) (hV : ((∃ a b, V.2.Adj a b) ∧ ∃ i : Fin V.1.val ↪ Fin F.1.val, V.2.map i ≤ F.2)) :
      den U ≤ den V ↔ V.1.val * U.2.edgeSet.ncard ≤ U.1.val * V.2.edgeSet.ncard := by
    have hu : (0 : ℝ) < U.1.val := by exact_mod_cast vertex_pos hU
    have hv : (0 : ℝ) < V.1.val := by exact_mod_cast vertex_pos hV
    dsimp [den]
    rw [div_le_div_iff₀ hu hv]
    simpa only [mul_comm, ← Nat.cast_mul, Nat.cast_le]
  let choices : Finset ((Σ k : Fin (K + 1), SimpleGraph (Fin k.val))) := Finset.univ.filter fun U =>
    ((∃ a b, U.2.Adj a b) ∧ ∃ i : Fin U.1.val ↪ Fin F.1.val, U.2.map i ≤ F.2) ∧ den U = den J
  have hj : J ∈ choices := by simp [choices, hJF]
  obtain ⟨T, ht, hLargest⟩ := Finset.exists_max_image choices (fun L => L.1.val) ⟨J, hj⟩
  have ⟨hTF, hEq⟩ : ((∃ a b, T.2.Adj a b) ∧ ∃ i : Fin T.1.val ↪ Fin F.1.val, T.2.map i ≤ F.2) ∧ den T = den J := by simpa [choices] using ht
  have hDens (L : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val))) (hLF : ((∃ a b, L.2.Adj a b) ∧ ∃ i : Fin L.1.val ↪ Fin F.1.val, L.2.map i ≤ F.2)) : den L ≤ den J :=
    (compare L J hLF hJF).mpr (hMax L hLF)
  refine ⟨T, hTF, fun L hLF => (compare L T hLF hTF).mp (by rw [hEq]; exact hDens L hLF), ?_, ?_⟩
  · exact le_antisymm ((compare T J hTF hJF).mp hEq.le)
      ((compare J T hJF hTF).mp hEq.ge)
  · intro L hLF hLarge
    refine lt_of_le_of_ne ((compare L T hLF hTF).mp (by rw [hEq]; exact hDens L hLF)) ?_
    intro h
    have hDen : den L = den T := le_antisymm
      ((compare L T hLF hTF).mpr h.le) ((compare T L hTF hLF).mpr h.ge)
    have hL : L ∈ choices := by simp [choices, hLF, hDen.trans hEq]
    exact (not_le_of_gt hLarge) (hLargest L hL)

private theorem same_density_scale {K n : ℕ} (p : Set.Icc (0 : ℝ) 1) {J T : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val))}
    (hJ : 0 < J.1.val) (hD : J.1.val * T.2.edgeSet.ncard = T.1.val * J.2.edgeSet.ncard) {M : ℝ}
    (hBound : ((n : ℝ) ^ J.1.val * (p : ℝ) ^ J.2.edgeSet.ncard) ≤ M) :
    ((n : ℝ) ^ T.1.val * (p : ℝ) ^ T.2.edgeSet.ncard) ≤ max 1 M ^ K := by
  have hbase : 1 ≤ max 1 M := le_max_left _ _
  apply le_of_pow_le_pow_left₀ hJ.ne' (by positivity)
  calc
    (((n : ℝ) ^ T.1.val * (p : ℝ) ^ T.2.edgeSet.ncard)) ^ J.1.val = (((n : ℝ) ^ J.1.val * (p : ℝ) ^ J.2.edgeSet.ncard)) ^ T.1.val := by
      simp only [mul_pow, ← pow_mul]
      rw [Nat.mul_comm (T.1.val) (J.1.val), Nat.mul_comm (T.2.edgeSet.ncard) (J.1.val), hD, Nat.mul_comm (T.1.val) (J.2.edgeSet.ncard)]
    _ ≤ (max 1 M) ^ T.1.val := pow_le_pow_left₀
      (mul_nonneg (by positivity) (pow_nonneg p.2.1 _)) (hBound.trans (le_max_right _ _)) _
    _ ≤ (max 1 M) ^ K := pow_le_pow_right₀ hbase (Nat.lt_succ_iff.mp T.1.isLt)
    _ ≤ ((max 1 M) ^ K) ^ J.1.val := le_self_pow₀ (one_le_pow₀ hbase) hJ.ne'

private theorem weight_le_scale {K n : ℕ} (p : Set.Icc (0 : ℝ) 1) (T : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val))) :
    (∑ f : Fin T.1.val ↪ Fin n, (SimpleGraph.binomialRandom (Fin n) p).real
      (Set.Ici (T.2.map f) ∩ Set.univ)) ≤ ((n : ℝ) ^ T.1.val * (p : ℝ) ^ T.2.edgeSet.ncard) := by
  have hc (f : (Fin T.1.val ↪ Fin n)) : (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici (T.2.map f)) = (p : ℝ) ^ T.2.edgeSet.ncard := by
    rw [upward_cylinder, mapped_edges]
  simp only [Set.inter_univ, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast n.descFactorial_le_pow (T.1.val))
    (pow_nonneg p.2.1 _)

set_option maxHeartbeats 1000000 in
private theorem sum_extensions {K n : ℕ} {J F : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val))} (i : (Fin J.1.val ↪ Fin F.1.val))
    (a : (Fin F.1.val ↪ Fin n) → ℝ) :
    (∑ g : (Fin J.1.val ↪ Fin n), ∑ f : {f : Fin F.1.val ↪ Fin n // i.trans f = g}, a f.1) = ∑ f : (Fin F.1.val ↪ Fin n), a f := by
  let f : (Fin F.1.val ↪ Fin n) → (Fin J.1.val ↪ Fin n) := fun x => i.trans x
  let w (u : Σ g : Fin J.1.val ↪ Fin n, {x // f x = g}) := a u.2.1
  calc
    _ = ∑ u, w u := (Fintype.sum_sigma w).symm
    _ = _ := (Equiv.sigmaFiberEquiv f).sum_comp a

private theorem eventual_density_cap (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (p : Set.Icc (0 : ℝ) 1) (a b : ℕ),
      (p : ℝ) < (n : ℝ) ^ (-(1 : ℝ) / (4 * (d : ℝ))) →
      r < (n : ℝ) ^ a * (p : ℝ) ^ b → b ≤ 4 * d * a := by
  let D : ℝ := 4 * (d : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / D)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hD)).comp tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 : ℝ) / D) < r :=
    hT.eventually (Iio_mem_nhds hr)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  refine ⟨max N 1, fun n hn p a b hp hs => ?_⟩
  have hnOne : (1 : ℝ) ≤ n := by
    exact_mod_cast (le_max_right N 1).trans hn
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnOne
  by_contra! hBig
  have hGap : (a : ℝ) * D + 1 ≤ b := by
    have hg : 4 * d * a + 1 ≤ b := hBig
    have hReal : (4 : ℝ) * (d : ℝ) * (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hg
    simpa only [D, mul_comm (a : ℝ)] using hReal
  have hExp : (a : ℝ) + (-(1 : ℝ) / D) * b ≤ -(1 : ℝ) / D := by
    rw [show (a : ℝ) + (-(1 : ℝ) / D) * b = ((a : ℝ) * D - b) / D by
      field_simp <;> ring]
    exact (div_le_div_iff_of_pos_right hD).mpr (by linarith)
  have hSmall : (n : ℝ) ^ a * (p : ℝ) ^ b ≤ (n : ℝ) ^ (-(1 : ℝ) / D) := calc
    _ ≤ (n : ℝ) ^ a * ((n : ℝ) ^ (-(1 : ℝ) / D)) ^ b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.2.1 hp.le _) (by positivity)
    _ = (n : ℝ) ^ ((a : ℝ) + (-(1 : ℝ) / D) * b) := by
      rw [Real.rpow_add hnPos, Real.rpow_natCast, Real.rpow_mul_natCast hnPos.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnOne hExp
  exact (not_lt_of_ge (hSmall.trans (hN n ((le_max_left _ _).trans hn)).le)) hs

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro hScale hVar hTransfer hCore d hd δ hδ hHalf
  obtain ⟨c, hc, hC⟩ := hCore d hd δ hδ hHalf
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro K r M hr hM
  let M' : ℝ := max 1 M ^ K
  have hMp : 0 < M' := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  obtain ⟨B, hB, hV⟩ := hVar K M' (c / 2) hMp (half_pos hc)
  obtain ⟨N₁, hS⟩ := hScale K r B hr hB
  obtain ⟨N₂, hP⟩ := hC K r M' hr hMp
  obtain ⟨N₃, hCap⟩ := eventual_density_cap d hd r hr
  refine ⟨max (2 * K) (max N₁ (max N₂ N₃)), ?_⟩
  intro n hn p hp hlo hhi
  dsimp only
  intro F J hJF hJ hD hW _ hUpper hOcc
  let S := {G : SimpleGraph (Fin n) | ¬ GenericallyUniversallyRigid G d}
  have hnK : 2 * K ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn₃ : N₃ ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨T, hTF, hMax, hRatio, hStrict⟩ := choose_core hJF hD
  have hTd : T.1.val < T.2.edgeSet.ncard := by
    by_contra! h
    have x := Nat.mul_le_mul_left (J.1.val) h
    have y := Nat.mul_lt_mul_of_pos_left hJ (vertex_pos hTF)
    rw [hRatio] at x
    exact (not_le_of_gt y) (x.trans_eq (Nat.mul_comm _ _))
  have hLower : r < ((n : ℝ) ^ T.1.val * (p : ℝ) ^ T.2.edgeSet.ncard) := (hW T hTF).trans_le (weight_le_scale p T)
  have hBound : ((n : ℝ) ^ T.1.val * (p : ℝ) ^ T.2.edgeSet.ncard) ≤ M' :=
    same_density_scale p (vertex_pos hJF) hRatio hUpper
  have hPos : 0 < (p : ℝ) := by
    by_contra! h
    have hz := le_antisymm h p.2.1
    have he : T.2.edgeSet.ncard ≠ 0 := by omega
    simp [hz, he] at hLower
    exact (not_lt_of_ge hr.le) hLower
  have hSharp : ∀ L : (Σ k : Fin (K + 1), SimpleGraph (Fin k.val)), ((∃ a b, L.2.Adj a b) ∧ ∃ i : Fin L.1.val ↪ Fin F.1.val, L.2.map i ≤ F.2) → T.1.val < L.1.val → B ≤ ((n : ℝ) ^ L.1.val * (p : ℝ) ^ L.2.edgeSet.ncard) :=
    fun L hLF hLarge => hS n hn₁ p T L (hStrict L hLF hLarge) hLower
  have hDensity := hCap n hn₃ p T.1.val T.2.edgeSet.ncard hp hLower
  have hPT := hP n hn₂ p hp hlo hhi T hTd hDensity
    (fun L hLT => hMax L (sub_trans hLT hTF))
    (fun L hLT => hW L (sub_trans hLT hTF)) hLower hBound
    (hOcc.trans_le (measureReal_mono (occurs_mono hTF)))
  obtain ⟨_, i, hi⟩ := hTF
  have hOne (g : (Fin T.1.val ↪ Fin n)) :
      (c / 2) * (∑ f : {f : Fin F.1.val ↪ Fin n // i.trans f = g}, (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici (F.2.map f.1))) ≤
        ∑ f : {f : Fin F.1.val ↪ Fin n // i.trans f = g}, (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici (F.2.map f.1) ∩ S) := by
    have hsub (f : {f : Fin F.1.val ↪ Fin n // i.trans f = g}) : Set.Ici (F.2.map f.1) ⊆ Set.Ici (T.2.map g) := by
      simpa only [f.2] using cylinder_mono hi f.1
    have hvar := hV n hnK p hPos T F i hi hTd hMax hBound hSharp g
    have h := hTransfer n p (Set.Ici (T.2.map g)) (S) ({f : Fin F.1.val ↪ Fin n // i.trans f = g})
      (fun f => Set.Ici (F.2.map f.1)) hsub c (c / 2) (half_pos hc) hvar (hPT g)
    rwa [show c - c / 2 = c / 2 by ring] at h
  change (c / 2) * (∑ f : (Fin F.1.val ↪ Fin n), (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici (F.2.map f) ∩ Set.univ)) ≤
    ∑ f : (Fin F.1.val ↪ Fin n), (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici (F.2.map f) ∩ S)
  simp only [Set.inter_univ]
  rw [← sum_extensions i (fun f => (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici (F.2.map f))),
    ← sum_extensions i (fun f => (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici (F.2.map f) ∩ S)), Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => hOne g

end OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
