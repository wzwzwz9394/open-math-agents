import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "Heilbronn's triangle problem" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/Geometry/HeilbronnTriangle, license Apache-2.0.
Statement wp-improving-lower-and-upper-bounds-for-the-heilbronn-triangle-problem credited to @whiteblueman;
reduction R1 credited to @queelius (Alexander Richard Towell).
This closed atomic reduction tree packages the 195-module (1.01 MB) formal proof of
Heilbronn's power-law lower bound together with a Bertrand-postulate interpolation bridge
for all sufficiently large n into 2 reductions and 3 leaf proofs (each <= 420 KB).
-/


namespace OAI.Problem355.LatticeMoment

private theorem cubic_divisor_moment_of_diagonal_form
    (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℕ)
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hg : ∀ x ∈ S, g x ∣ B ^ e)
    (hrows : ∀ x ∈ S, ∀ i, (g x : ℤ) ∣ (C.mulVec x) i) :
    ∑ x ∈ S, (g x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  let : NeZero B := ⟨hB.ne_zero⟩
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB.pos
  let T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)) := fun j =>
    Finset.univ.filter fun x => (C.map (Int.castRingHom (ZMod (B ^ j)))).mulVec x = 0
  apply cubic_divisor_moment_of_residue_counts S g B R b e hB hR T hbox hg
  · intro j hj x hx hjg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      cast_mulVec_eq_zero_of_dvd_rows C x (g x) (B ^ j) hjg (hrows x hx)⟩
  · intro j hj
    have hc := DiagonalKernel.card_kernel_reduction_density B k j b e
      (hj.trans hek) hj (C.map (Int.castRingHom (ZMod (B ^ k)))) P Q hC
    have hmap : (C.map (Int.castRingHom (ZMod (B ^ k)))).map
        (ZMod.castHom (pow_dvd_pow B (hj.trans hek)) (ZMod (B ^ j))) =
        C.map (Int.castRingHom (ZMod (B ^ j))) := by
      ext i l
      simp
    rw [hmap] at hc
    have htc : (T j).card = Nat.card
        (DiagonalKernel.Kernel (C.map (Int.castRingHom (ZMod (B ^ j))))) := by
      simp [T, DiagonalKernel.Kernel, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc' : (T j).card * B ^ (j + (j - b)) = B ^ (3 * j) := by
      rw [htc]
      simpa only [← pow_mul, Nat.mul_comm j 3] using hc
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ (j + (j - b)))).mpr
    exact_mod_cast hc'.le

end OAI.Problem355.LatticeMoment


-- === MOD: OAI.Geometry.HeilbronnTriangle.PairingDivisor ===
section

namespace OAI


namespace Problem355.PairingDivisor

variable {ι : Type*} [Fintype ι]

def dotHom (x : ι → ℤ) : (ι → ℤ) →+ ℤ :=
  (dotProductBilin ℤ ℤ x).toAddMonoidHom

@[simp] theorem dotHom_apply (x v : ι → ℤ) : dotHom x v = dotProduct x v := rfl

theorem exists_pairing_divisor
    (L : AddSubgroup (ι → ℤ)) (x z : ι → ℤ) (hprimitive : dotProduct x z = 1)
    (E : ℕ) (hE : 0 < E) (hcontain : ∀ v : ι → ℤ, E • v ∈ L) :
    ∃ g : ℕ, 0 < g ∧ g ∣ E ∧
      L.map (dotHom x) = AddSubgroup.zmultiples (g : ℤ) ∧
      (∀ v ∈ L, (g : ℤ) ∣ dotProduct x v) ∧
      ∃ u ∈ L, dotProduct x u = (g : ℤ) := by
  have hEimage : (E : ℤ) ∈ L.map (dotHom x) := by
    apply AddSubgroup.mem_map.mpr
    refine ⟨E • z, hcontain z, ?_⟩
    change dotProduct x (E • z) = (E : ℤ)
    rw [dotProduct_smul, hprimitive]
    simp
  obtain ⟨a, ha⟩ :=
    (L.map (dotHom x)).isAddCyclic_iff_exists_zmultiples_eq_top.mp inferInstance
  have ha0 : a ≠ 0 := by
    intro hz
    have hbad := hEimage
    rw [← ha, hz] at hbad
    have heq : (E : ℤ) = 0 := by simpa using hbad
    exact (Nat.ne_of_gt hE) (by exact_mod_cast heq)
  have hmap : L.map (dotHom x) = AddSubgroup.zmultiples (a.natAbs : ℤ) :=
    ((Int.zmultiples_natAbs a).trans ha).symm
  have hdivE : (a.natAbs : ℤ) ∣ (E : ℤ) := by
    apply Int.mem_zmultiples_iff.mp
    rw [← hmap]
    exact hEimage
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, by exact_mod_cast hdivE, hmap, ?_, ?_⟩
  · intro v hv
    apply Int.mem_zmultiples_iff.mp
    rw [← hmap]
    exact AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩
  · have hgmem : (a.natAbs : ℤ) ∈ L.map (dotHom x) := by
      rw [hmap]
      exact AddSubgroup.mem_zmultiples _
    obtain ⟨u, hu, heq⟩ := AddSubgroup.mem_map.mp hgmem
    exact ⟨u, hu, heq⟩

theorem integer_subgroup_eq_zmultiples_index (H : AddSubgroup ℤ) :
    H = AddSubgroup.zmultiples (H.index : ℤ) := by
  obtain ⟨a, ha⟩ := H.isAddCyclic_iff_exists_zmultiples_eq_top.mp inferInstance
  have hindex : H.index = a.natAbs := by rw [← ha, Int.index_zmultiples]
  rw [hindex, Int.zmultiples_natAbs]
  exact ha.symm

noncomputable def pairingDivisor (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) : ℕ :=
  (L.map (dotHom x)).index

theorem pairing_image (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) :
    L.map (dotHom x) = AddSubgroup.zmultiples (pairingDivisor L x : ℤ) :=
  integer_subgroup_eq_zmultiples_index _

theorem pairingDivisor_dvd_pairing (L : AddSubgroup (ι → ℤ)) (x v : ι → ℤ)
    (hv : v ∈ L) : (pairingDivisor L x : ℤ) ∣ dotProduct x v := by
  apply Int.mem_zmultiples_iff.mp
  rw [← pairing_image]
  exact AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩

theorem exists_pairing_eq_divisor (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) :
    ∃ u ∈ L, dotProduct x u = (pairingDivisor L x : ℤ) := by
  have hgmem : (pairingDivisor L x : ℤ) ∈ L.map (dotHom x) := by
    rw [pairing_image]
    exact AddSubgroup.mem_zmultiples _
  exact AddSubgroup.mem_map.mp hgmem

theorem dvd_pairingDivisor_iff (L : AddSubgroup (ι → ℤ)) (x : ι → ℤ) (d : ℕ) :
    d ∣ pairingDivisor L x ↔ ∀ v ∈ L, (d : ℤ) ∣ dotProduct x v := by
  constructor
  · intro hd v hv
    have hdInt : (d : ℤ) ∣ (pairingDivisor L x : ℤ) := by exact_mod_cast hd
    exact hdInt.trans (pairingDivisor_dvd_pairing L x v hv)
  · intro hd
    obtain ⟨u, hu, heq⟩ := exists_pairing_eq_divisor L x
    have h := hd u hu
    rw [heq] at h
    exact_mod_cast h

theorem pairingDivisor_pos_and_dvd
    (L : AddSubgroup (ι → ℤ)) (x z : ι → ℤ) (hprimitive : dotProduct x z = 1)
    (E : ℕ) (hE : 0 < E) (hcontain : ∀ v : ι → ℤ, E • v ∈ L) :
    0 < pairingDivisor L x ∧ pairingDivisor L x ∣ E := by
  obtain ⟨g, hg, hdiv, himage, _, _⟩ :=
    exists_pairing_divisor L x z hprimitive E hE hcontain
  have heq : pairingDivisor L x = g := by
    unfold pairingDivisor
    rw [himage, Int.index_zmultiples, Int.natAbs_natCast]
  exact heq.symm ▸ ⟨hg, hdiv⟩

end Problem355.PairingDivisor

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PairingMoment ===
section

namespace OAI


namespace Problem355.LatticeMoment

open PairingDivisor

theorem pairing_divisor_moment_of_diagonal_form
    (S : Finset (Fin 3 → ℤ)) (L : AddSubgroup (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hprimitive : ∀ x ∈ S, ∃ z : Fin 3 → ℤ, dotProduct x z = 1)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L) :
    ∑ x ∈ S, (pairingDivisor L x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  apply cubic_divisor_moment_of_diagonal_form S (pairingDivisor L) C
    B R b e k hB hR hek P Q hC hbox
  · intro x hx
    obtain ⟨z, hz⟩ := hprimitive x hx
    exact (pairingDivisor_pos_and_dvd L x z hz (B ^ e)
      (pow_pos hB.pos _) hcontain).2
  · intro x hx i
    simpa only [Matrix.mulVec, dotProduct_comm] using
      pairingDivisor_dvd_pairing L x (C i) (hrows i)

theorem pairing_divisor_cube_div_index_le
    (L : AddSubgroup (Fin 3 → ℤ)) (x z : Fin 3 → ℤ)
    (B b e k : ℕ) (hB : 0 < B) (hek : e ≤ k)
    (hprimitive : dotProduct x z = 1)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L) :
    (pairingDivisor L x : ℝ) ^ 3 / ((B : ℝ) ^ b * (B : ℝ) ^ e) ≤
      ((B : ℝ) ^ k) ^ 2 := by
  exact divisor_cube_div_index_le_modulus_sq B b e k (pairingDivisor L x) hB hek
    (pairingDivisor_pos_and_dvd L x z hprimitive (B ^ e)
      (pow_pos hB _) hcontain).2

end Problem355.LatticeMoment

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZeroAffineShell ===
section

namespace OAI


namespace Problem355.ZeroAffineShell

open scoped BigOperators Matrix
open PairingDivisor PrimitiveNormal

theorem pairing_moment_euclidean_shell
    (S : Finset (Fin 3 → ℤ)) (L : AddSubgroup (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hR : B ^ e ≤ 2 * R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hnorm : ∀ x ∈ S, ‖toEuclidean x‖ < 2 * (R : ℝ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L) :
    ∑ x ∈ S, (pairingDivisor L x : ℝ) ^ 3 ≤
      1024 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  have hbox : ∀ x ∈ S, ∀ i, -((2 * R : ℕ) : ℤ) ≤ x i ∧
      x i ≤ ((2 * R : ℕ) : ℤ) := by
    intro x hx i
    have hcoord : |(x i : ℝ)| ≤ ‖toEuclidean x‖ := by
      change ‖(toEuclidean x).ofLp i‖ ≤ ‖toEuclidean x‖
      exact PiLp.norm_apply_le _ _
    have hbound : |(x i : ℝ)| ≤ (2 * R : ℕ) := by
      push_cast
      exact hcoord.trans (hnorm x hx).le
    have hz : |x i| ≤ ((2 * R : ℕ) : ℤ) := by exact_mod_cast hbound
    exact abs_le.mp hz
  have hm := LatticeMoment.pairing_divisor_moment_of_diagonal_form
    S L C B (2 * R) b e k hB hR hek P Q hC hbox
    (fun x hx => (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx))
    hcontain hrows
  convert hm using 1
  push_cast
  ring

private lemma row_cubic_constant (W N J : ℝ) :
    W * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 =
      (W * (144 * Real.pi) ^ 3 * N ^ 6) / J ^ 3 := by
  ring

theorem weighted_spanning_triples_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (T : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ a ∈ T, W a ≤ W₀)
    (hshort : ∀ a ∈ T, ∀ i, ‖(a i : E)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ T, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)]) :
    (∑ a ∈ T, W a) ≤ (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) /
      ZLattice.covolume L ^ 3 := by
  have hc := LatticePacking.plane_spanning_triples_card_le hdim L T (4 * N)
    (by positivity) hshort hpair
  generalize hJ : ZLattice.covolume L MeasureTheory.volume = J at hc ⊢
  calc
    (∑ a ∈ T, W a) ≤ ∑ _a ∈ T, W₀ := Finset.sum_le_sum hW
    _ = W₀ * (T.card : ℝ) := by simp [mul_comm]
    _ ≤ W₀ * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW₀
    _ = _ := row_cubic_constant W₀ N (J)

theorem weighted_lattice_fibre_le
    (x z : Fin 3 → ℤ) (hz : dotProduct x z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (T : Finset (Fin 3 → IntegralPlaneLattice.latticeIn x L))
    (W : (Fin 3 → IntegralPlaneLattice.latticeIn x L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ a ∈ T, W a ≤ W₀)
    (hshort : ∀ a ∈ T, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ T, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)]) :
    (∑ a ∈ T, W a) ≤ (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) /
      ZLattice.covolume (IntegralPlaneLattice.latticeIn x L) ^ 3 := by
  let := IntegralPlaneLattice.latticeIn_isZLattice x z hz L
    (E : ℤ) (by exact_mod_cast Nat.ne_of_gt hE)
    (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
  exact weighted_spanning_triples_le (IntegralPlaneLattice.plane_finrank x z hz)
    (IntegralPlaneLattice.latticeIn x L) T W N W₀ hN hW₀ hW hshort hpair

theorem canonical_pairing_covolume
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    ZLattice.covolume (IntegralPlaneLattice.latticeIn x L) =
      (L.toAddSubgroup.index : ℝ) * ‖toEuclidean x‖ /
        (pairingDivisor L.toAddSubgroup x : ℝ) := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  have hg := (pairingDivisor_pos_and_dvd L.toAddSubgroup x z hz E hE hcontain).1
  obtain ⟨u, hu, hval⟩ := exists_pairing_eq_divisor L.toAddSubgroup x
  have hc := IntegralPlaneLattice.latticeIn_covolume x z hz L (E : ℤ)
    (by exact_mod_cast Nat.ne_of_gt hE)
    (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
    (pairingDivisor L.toAddSubgroup x : ℤ) (by exact_mod_cast hg)
    (fun v => pairingDivisor_dvd_pairing L.toAddSubgroup x v v.property)
    ⟨u, hu⟩ hval
  simpa only [Int.cast_natCast, IntegralPlaneLattice.castVec,
    PrimitiveNormal.toEuclidean] using hc

theorem weighted_lattice_shell_le
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
    (hR : B ^ e ≤ 2 * R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L)
    (T : ∀ x : Fin 3 → ℤ, Finset (Fin 3 → IntegralPlaneLattice.latticeIn x L))
    (W : ∀ x : Fin 3 → ℤ, (Fin 3 → IntegralPlaneLattice.latticeIn x L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ a ∈ T x, W x a ≤ W₀)
    (hshort : ∀ x ∈ S, ∀ a ∈ T x, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ 4 * N)
    (hpair : ∀ x ∈ S, ∀ a ∈ T x, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)])
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ a ∈ T x, W x a) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  classical
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB.pos
  have hE : (B ^ e : ℕ) > 0 := pow_pos hB.pos _
  apply ZeroShell.affine_shell_sum_le S
    (fun x => ∑ a ∈ T x, W x a)
    (fun x => (pairingDivisor L.toAddSubgroup x : ℝ))
    (fun x => ‖toEuclidean x‖)
    (fun x => ZLattice.covolume (IntegralPlaneLattice.latticeIn x L))
    (R : ℝ) ((B : ℝ) ^ (b + e))
    (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) 1024
    (by exact_mod_cast hRpos) (by positivity) (by positivity)
  · intro x hx
    obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx)
    exact_mod_cast (pairingDivisor_pos_and_dvd L.toAddSubgroup x z hz
      (B ^ e) hE hcontain).1
  · exact fun x hx => (hnorm x hx).1
  · intro x hx
    rw [canonical_pairing_covolume x (hprimitive x hx) L (B ^ e) hE hcontain,
      hindex, Nat.cast_pow]
  · intro x hx
    obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx)
    exact weighted_lattice_fibre_le x z hz L (B ^ e) hE hcontain
      (T x) (W x) N W₀ hN hW₀ (hW x hx) (hshort x hx) (hpair x hx)
  · exact pairing_moment_euclidean_shell S L.toAddSubgroup C B R b e k
      hB hR hek P Q hC (fun x hx => (hnorm x hx).2) hprimitive hcontain hrows

theorem weighted_lattice_shell_le_of_short_exclusion
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
    (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L)
    (T : ∀ x : Fin 3 → ℤ, Finset (Fin 3 → IntegralPlaneLattice.latticeIn x L))
    (W : ∀ x : Fin 3 → ℤ, (Fin 3 → IntegralPlaneLattice.latticeIn x L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ a ∈ T x, W x a ≤ W₀)
    (hshort : ∀ x ∈ S, ∀ a ∈ T x, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ 4 * N)
    (hpair : ∀ x ∈ S, ∀ a ∈ T x, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)])
    (hexclude : ∀ x ∈ S, ∀ a ∈ T x, 0 < W x a →
      ((B : ℝ) ^ k) ^ 2 < ‖toEuclidean x‖)
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ a ∈ T x, W x a) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  by_cases hR : B ^ e ≤ 2 * R
  · exact weighted_lattice_shell_le S L C B R b e k hB hRpos hR hek
      P Q hC hnorm hprimitive hcontain hrows T W N W₀ hN hW₀
      hW hshort hpair hindex
  · have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB.one_le
    have hpow1 : (1 : ℝ) ≤ (B : ℝ) ^ k := one_le_pow₀ hB1
    have hEH : (B : ℝ) ^ e ≤ (B : ℝ) ^ k := pow_le_pow_right₀ hB1 hek
    have hsmall : (2 : ℝ) * (R : ℝ) < (B : ℝ) ^ e := by
      exact_mod_cast (Nat.lt_of_not_ge hR)
    have hwzero : ∀ x ∈ S, ∀ a ∈ T x, W x a ≤ 0 := by
      intro x hx a ha
      apply le_of_not_gt
      intro hw
      have hs := (hnorm x hx).2
      have hl := hexclude x hx a ha hw
      nlinarith
    calc
      (∑ x ∈ S, ∑ a ∈ T x, W x a) ≤ 0 :=
        Finset.sum_nonpos (fun x hx => Finset.sum_nonpos (hwzero x hx))
      _ ≤ _ := by positivity

end Problem355.ZeroAffineShell

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.MatrixAffineShell ===
section

namespace OAI


noncomputable section

namespace Problem355.MatrixAffineShell

open scoped BigOperators Matrix
open Matrix RowLatticeMatrices PrimitiveNormal

theorem weighted_matrix_shell_le
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : IntMatrix) (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
    (hR : B ^ e ≤ 2 * R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L)
    (F : (Fin 3 → ℤ) → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (W : (Fin 3 → ℤ) → IntMatrix → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W x A ≤ W₀)
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ A ∈ F x, W x A) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  let T := fun x => rowFamily x L (F x) (hF x)
  let V := fun x u => W x ((rowsEquiv x L).symm u).val
  have h := ZeroAffineShell.weighted_lattice_shell_le S L C B R b e k
    hB hRpos hR hek P Q hC hnorm hprimitive hcontain hrows T V N W₀
    hN hW₀
    (fun x hx u hu => hW x hx _ ((mem_rowFamily x L (F x) (hF x) u).mp hu))
    (fun x hx => rowFamily_norm_le_four_mul x L (F x) (hF x) hN (hcoord x hx))
    (fun x hx => rowFamily_independent_of_projections x L (F x) (hF x) (hproj x hx))
    hindex
  have heq : (∑ x ∈ S, ∑ u ∈ T x, V x u) = ∑ x ∈ S, ∑ A ∈ F x, W x A := by
    apply Finset.sum_congr rfl
    intro x hx
    exact sum_rowFamily x L (F x) (hF x) (W x)
  rw [heq] at h
  exact h

theorem weighted_matrix_shell_le_of_short_exclusion
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (C : IntMatrix) (B R b e k : ℕ) (hB : B.Prime) (hRpos : 0 < R)
    (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hrows : ∀ i, C i ∈ L)
    (F : (Fin 3 → ℤ) → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (W : (Fin 3 → ℤ) → IntMatrix → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W x A ≤ W₀)
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hexclude : ∀ x ∈ S, ∀ A ∈ F x, 0 < W x A →
      ((B : ℝ) ^ k) ^ 2 < ‖toEuclidean x‖)
    (hindex : L.toAddSubgroup.index = B ^ (b + e)) :
    (∑ x ∈ S, ∑ A ∈ F x, W x A) ≤
      (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) * 1024 /
        ((B : ℝ) ^ (b + e)) ^ 2 := by
  let T := fun x => rowFamily x L (F x) (hF x)
  let V := fun x u => W x ((rowsEquiv x L).symm u).val
  have h := ZeroAffineShell.weighted_lattice_shell_le_of_short_exclusion S L C B R b e k
    hB hRpos hek P Q hC hnorm hprimitive hcontain hrows T V N W₀
    hN hW₀
    (fun x hx u hu => hW x hx _ ((mem_rowFamily x L (F x) (hF x) u).mp hu))
    (fun x hx => rowFamily_norm_le_four_mul x L (F x) (hF x) hN (hcoord x hx))
    (fun x hx => rowFamily_independent_of_projections x L (F x) (hF x) (hproj x hx))
    (fun x hx u hu hpos => hexclude x hx _
      ((mem_rowFamily x L (F x) (hF x) u).mp hu) hpos)
    hindex
  have heq : (∑ x ∈ S, ∑ u ∈ T x, V x u) = ∑ x ∈ S, ∑ A ∈ F x, W x A := by
    apply Finset.sum_congr rfl
    intro x hx
    exact sum_rowFamily x L (F x) (hF x) (W x)
  rw [heq] at h
  exact h

end Problem355.MatrixAffineShell

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LatticeResidues ===
section

namespace OAI


namespace Problem355.LatticeResidues

open Finset

theorem eq_of_ediv_eq_of_emod_eq {a b q : ℤ}
    (hdiv : a / q = b / q) (hmod : a % q = b % q) : a = b := by
  calc
    a = a / q * q + a % q := (Int.ediv_mul_add_emod a q).symm
    _ = b / q * q + b % q := by rw [hdiv, hmod]
    _ = b := Int.ediv_mul_add_emod b q

theorem card_residue_interval_le (S : Finset ℤ) (lo hi q r : ℤ)
    (hq : 0 < q)
    (hS : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi ∧ x % q = r) :
    S.card ≤ (hi / q - lo / q + 1).toNat := by
  have hinj : Set.InjOn (fun x : ℤ => x / q) S := by
    intro a ha b hb hab
    exact eq_of_ediv_eq_of_emod_eq hab ((hS a ha).2.2.trans (hS b hb).2.2.symm)
  have hsub : S.image (fun x : ℤ => x / q) ⊆ Icc (lo / q) (hi / q) := by
    intro x hx
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    exact mem_Icc.mpr ⟨Int.ediv_le_ediv hq (hS a ha).1,
      Int.ediv_le_ediv hq (hS a ha).2.1⟩
  calc
    S.card = (S.image (fun x : ℤ => x / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (Icc (lo / q) (hi / q)).card := card_le_card hsub
    _ = (hi / q - lo / q + 1).toNat := by
      rw [Int.card_Icc]
      congr 1
      omega

theorem card_residue_box_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℤ)) (lo hi r : ι → ℤ) (q : ℤ)
    (hq : 0 < q)
    (hS : ∀ x ∈ S, ∀ i, lo i ≤ x i ∧ x i ≤ hi i ∧ x i % q = r i) :
    S.card ≤ ∏ i, (hi i / q - lo i / q + 1).toNat := by
  classical
  let T : ι → Finset ℤ := fun i => (Icc (lo i) (hi i)).filter (fun x => x % q = r i)
  have hsub : S ⊆ Fintype.piFinset T := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hS x hx i).1, (hS x hx i).2.1⟩,
      (hS x hx i).2.2⟩
  calc
    S.card ≤ (Fintype.piFinset T).card := card_le_card hsub
    _ = ∏ i, (T i).card := Fintype.card_piFinset T
    _ ≤ ∏ i, (hi i / q - lo i / q + 1).toNat := by
      apply prod_le_prod'
      intro i _
      apply card_residue_interval_le (T i) (lo i) (hi i) q (r i) hq
      intro x hx
      rcases mem_filter.mp hx with ⟨hbox, hmod⟩
      exact ⟨(mem_Icc.mp hbox).1, (mem_Icc.mp hbox).2, hmod⟩

theorem card_residue_cube_le (d : ℕ) (S : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (r : Fin d → ℤ) (hq : 0 < q)
    (hS : ∀ x ∈ S, ∀ i, lo ≤ x i ∧ x i ≤ hi ∧ x i % q = r i) :
    S.card ≤ (hi / q - lo / q + 1).toNat ^ d := by
  simpa using card_residue_box_le S (fun _ => lo) (fun _ => hi) r q hq hS

theorem card_residue_classes_cube_le (d : ℕ) (S A : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (hq : 0 < q)
    (hbox : ∀ x ∈ S, ∀ i, lo ≤ x i ∧ x i ≤ hi)
    (hres : ∀ x ∈ S, (fun i => x i % q) ∈ A) :
    S.card ≤ A.card * (hi / q - lo / q + 1).toNat ^ d := by
  classical
  calc
    S.card = ∑ r ∈ A, (S.filter (fun x => (fun i => x i % q) = r)).card :=
      card_eq_sum_card_fiberwise hres
    _ ≤ ∑ _r ∈ A, (hi / q - lo / q + 1).toNat ^ d := by
      apply sum_le_sum
      intro r _hr
      apply card_residue_cube_le d _ lo hi q r hq
      intro x hx i
      rcases mem_filter.mp hx with ⟨hxS, hxres⟩
      exact ⟨(hbox x hxS i).1, (hbox x hxS i).2, congrFun hxres i⟩
    _ = A.card * (hi / q - lo / q + 1).toNat ^ d := by simp

theorem symmetric_quotient_bound (R q : ℤ) (_hR : 0 ≤ R) (hq : 0 < q) :
    (R / q - (-R) / q + 1).toNat ≤ (2 * (R / q) + 2).toNat := by
  apply Int.toNat_le_toNat
  rw [Int.neg_ediv]
  have hsign : q.sign = 1 := Int.sign_eq_one_of_pos hq
  rw [hsign]
  split_ifs <;> omega

theorem card_symmetric_residue_classes_le (d : ℕ) (S A : Finset (Fin d → ℤ))
    (R q : ℤ) (hR : 0 ≤ R) (hq : 0 < q)
    (hbox : ∀ x ∈ S, ∀ i, -R ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ S, (fun i => x i % q) ∈ A) :
    S.card ≤ A.card * (2 * (R / q) + 2).toNat ^ d := by
  exact (card_residue_classes_cube_le d S A (-R) R q hq hbox hres).trans
    (Nat.mul_le_mul_left A.card (Nat.pow_le_pow_left (symmetric_quotient_bound R q hR hq) d))

theorem card_symmetric_residue_classes_mul_pow_le (d : ℕ)
    (S A : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hres : ∀ x ∈ S, (fun i => x i % (q : ℤ)) ∈ A) :
    S.card * q ^ d ≤ A.card * (4 * R) ^ d := by
  have hs : S.card ≤ A.card * (2 * (R / q) + 2) ^ d := by
    have h := card_symmetric_residue_classes_le d S A (R : ℤ) (q : ℤ)
      (by positivity) (by exact_mod_cast hq) hbox hres
    rw [← Int.natCast_ediv, ← Nat.cast_ofNat, ← Nat.cast_mul,
      ← Nat.cast_ofNat, ← Nat.cast_add, Int.toNat_natCast] at h
    exact h
  have hscale : (2 * (R / q) + 2) * q ≤ 4 * R := by
    have hfloor : R / q * q ≤ R := Nat.div_mul_le_self R q
    nlinarith
  calc
    S.card * q ^ d ≤ (A.card * (2 * (R / q) + 2) ^ d) * q ^ d :=
      Nat.mul_le_mul_right (q ^ d) hs
    _ = A.card * ((2 * (R / q) + 2) * q) ^ d := by rw [mul_pow]; ring
    _ ≤ A.card * (4 * R) ^ d :=
      Nat.mul_le_mul_left A.card (Nat.pow_le_pow_left hscale d)

theorem card_thin_residue_classes_mul_sq_le
    (S A : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (hA : A.card ≤ q)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hres : ∀ x ∈ S, (fun i => x i % (q : ℤ)) ∈ A) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  have h := card_symmetric_residue_classes_mul_pow_le 3 S A R q hq hqR hbox hres
  have h' : (S.card * q ^ 2) * q ≤ ((4 * R) ^ 3) * q := by
    calc
      (S.card * q ^ 2) * q = S.card * q ^ 3 := by ring
      _ ≤ A.card * (4 * R) ^ 3 := h
      _ ≤ q * (4 * R) ^ 3 := Nat.mul_le_mul_right _ hA
      _ = ((4 * R) ^ 3) * q := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right h' hq

theorem card_modular_line_mul_sq_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (delta : Fin 3 → ZMod q)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hline : ∀ x ∈ S, ∃ a : ZMod q, ∀ i, (x i : ZMod q) = a * delta i) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  classical
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let A : Finset (Fin 3 → ℤ) :=
    univ.image (fun a : ZMod q => fun i => ((a * delta i).val : ℤ))
  apply card_thin_residue_classes_mul_sq_le S A R q hq hqR
  · calc
      A.card ≤ (univ : Finset (ZMod q)).card := card_image_le
      _ = q := by simp
  · exact hbox
  · intro x hx
    obtain ⟨a, ha⟩ := hline x hx
    apply mem_image.mpr
    refine ⟨a, mem_univ _, ?_⟩
    funext i
    rw [← ha i, ZMod.val_intCast]

end Problem355.LatticeResidues

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SpecialNormals ===
section

namespace OAI


namespace Problem355.SpecialNormals

variable {ι : Type*} [DecidableEq ι]

theorem outside_coordinate_zero {R : Type*} [CommRing R]
    (v : ι → R) (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j)
    (hv : v ∈ Submodule.span R {Pi.single i (1 : R) - Pi.single j 1}) :
    v k = 0 := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
  have hk := congrFun ha k
  simpa [hki, hkj, Ne.symm hki, Ne.symm hkj] using hk.symm

theorem outside_coordinate_dvd (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    (q : ℤ) ∣ x k := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x k) q).mp
    (outside_coordinate_zero _ i j k hki hkj hx)

theorem modulus_le_outside_natAbs (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j) (hxk : x k ≠ 0)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    q ≤ (x k).natAbs := by
  simpa using Int.natAbs_le_of_dvd_ne_zero
    (outside_coordinate_dvd q x i j k hki hkj hx) hxk

theorem half_modulus_lt_shell (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j) (hxk : x k ≠ 0)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (R : ℝ) (hR : ((x k).natAbs : ℝ) < 2 * R) :
    (q : ℝ) / 2 < R := by
  have hq : (q : ℝ) ≤ (x k).natAbs := by
    exact_mod_cast modulus_le_outside_natAbs q x i j k hki hkj hxk hx
  linarith

theorem card_difference_line {q : ℕ} [Fact q.Prime]
    {i j : ι} (hij : i ≠ j) :
    Nat.card (Submodule.span (ZMod q)
      {(Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q)}) = q := by
  have hd : (Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q) ≠ 0 := by
    intro hz
    have hi := congrFun hz i
    simp [hij] at hi
  rw [← Nat.card_congr (LinearEquiv.toSpanNonzeroSingleton (ZMod q)
    (ι → ZMod q) _ hd).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem card_le_modulus_mul_fiber_bound [Fintype ι]
    {q : ℕ} [Fact q.Prime] {i j : ι} (hij : i ≠ j)
    (S : Finset (ι → ℤ)) (M : ℕ)
    (hS : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (hbound : ∀ y : ι → ZMod q,
      (S.filter fun x => (fun t => (x t : ZMod q)) = y).card ≤ M) :
    S.card ≤ q * M := by
  classical
  let L : Set (ι → ZMod q) :=
    ↑(Submodule.span (ZMod q)
      {(Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q)})
  have hcard : L.toFinset.card = q := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact card_difference_line hij
  by_contra hn
  have hlt : L.toFinset.card * M < S.card := by
    rw [hcard]
    exact lt_of_not_ge hn
  obtain ⟨y, hy, hlarge⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := S) (t := L.toFinset) (f := fun x => fun t => (x t : ZMod q))
      (fun x hx => Set.mem_toFinset.mpr (hS x hx)) hlt
  exact (not_lt_of_ge (hbound y)) hlarge

theorem card_exceptional_normals_mul_sq_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t, -(R : ℤ) ≤ x t ∧ x t ≤ (R : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
  · simp [hS]
  have hheight : (x k).natAbs ≤ R := by
    have h := abs_le.mpr (hbox x hx k)
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hqR : q ≤ R :=
    (modulus_le_outside_natAbs q x i j k hki hkj (hnonzero x hx) (hline x hx)).trans hheight
  apply LatticeResidues.card_modular_line_mul_sq_le S R q hq hqR
    (Pi.single i 1 - Pi.single j 1) hbox
  intro y hy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hline y hy)
  refine ⟨a, fun t => ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul] using (congrFun ha t).symm

theorem card_exceptional_normals_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t, -(R : ℤ) ≤ x t ∧ x t ≤ (R : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    (S.card : ℝ) ≤ 64 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  apply (le_div_iff₀ (sq_pos_of_pos hqpos)).mpr
  have h := card_exceptional_normals_mul_sq_le S R q hq i j k hki hkj hbox hnonzero hline
  have hreal : (S.card : ℝ) * (q : ℝ) ^ 2 ≤ (4 * (R : ℝ)) ^ 3 := by
    exact_mod_cast h
  nlinarith

end Problem355.SpecialNormals

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SpecialRankTwo ===
section

namespace OAI


namespace Problem355.SpecialRankTwo

open scoped BigOperators

theorem sum_weights_le {α : Type*} (A : Finset α) (W : α → ℝ)
    (M C : ℝ) (hM : 0 ≤ M) (hW : ∀ a ∈ A, W a ≤ M)
    (hc : (A.card : ℝ) ≤ C) : ∑ a ∈ A, W a ≤ M * C := by
  calc
    ∑ a ∈ A, W a ≤ ∑ _a ∈ A, M := Finset.sum_le_sum hW
    _ = M * (A.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_comm _ _
    _ ≤ M * C := mul_le_mul_of_nonneg_left hc hM

theorem weighted_bound_of_covol_cube {T N R I h M J : ℝ}
    (_hN : 0 ≤ N) (hR : 0 < R) (hI : 0 < I) (hM : 0 ≤ M)
    (hJ : 0 < J) (hcov : I ^ 2 * R ^ 3 ≤ h ^ 2 * J ^ 3)
    (hcount : T ≤ M * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3) :
    T ≤ (144 * Real.pi) ^ 3 * M * N ^ 6 * h ^ 2 / (I ^ 2 * R ^ 3) := by
  have hden : 0 < I ^ 2 * R ^ 3 := by positivity
  have hinv : 1 / J ^ 3 ≤ h ^ 2 / (I ^ 2 * R ^ 3) := by
    apply (div_le_div_iff₀ (by positivity) hden).mpr
    simpa using hcov
  calc
    T ≤ M * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 := hcount
    _ = ((144 * Real.pi) ^ 3 * M * N ^ 6) * (1 / J ^ 3) := by ring
    _ ≤ ((144 * Real.pi) ^ 3 * M * N ^ 6) *
        (h ^ 2 / (I ^ 2 * R ^ 3)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

section OnePlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weighted_spanning_triples_le
    (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)])
    (hW : ∀ a ∈ A, W a ≤ M) :
    ∑ a ∈ A, W a ≤ M * (9 * Real.pi * R ^ 2 / ZLattice.covolume L) ^ 3 := by
  have hc : (A.card : ℝ) ≤ (9 * Real.pi * R ^ 2 / ZLattice.covolume L) ^ 3 :=
    LatticePacking.plane_spanning_triples_card_le (E := E) hdim L A R hR hA hpair
  exact sum_weights_le A W M _ hM hW hc

theorem weighted_spanning_triples_le_shell
    (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (N R I h M : ℝ) (hN : 0 ≤ N) (hR : 0 < R) (hI : 0 < I)
    (hM : 0 ≤ M)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)])
    (hW : ∀ a ∈ A, W a ≤ M)
    (hcov : I ^ 2 * R ^ 3 ≤ h ^ 2 * ZLattice.covolume L ^ 3) :
    ∑ a ∈ A, W a ≤ (144 * Real.pi) ^ 3 * M * N ^ 6 * h ^ 2 /
      (I ^ 2 * R ^ 3) := by
  exact weighted_bound_of_covol_cube hN hR hI hM
    (ZLattice.covolume_pos L MeasureTheory.volume) hcov
    (weighted_spanning_triples_le hdim L A W (4 * N) M
      (by positivity) hM hA hpair hW)

end OnePlane

theorem covolume_cube_lower {I R r g h J : ℝ}
    (hI : 0 < I) (hR : 0 ≤ R) (hr : R ≤ r) (hg : 0 < g)
    (hJ : J = I * r / g) (hg3 : g ^ 3 ≤ I * h ^ 2) :
    I ^ 2 * R ^ 3 ≤ h ^ 2 * J ^ 3 := by
  have hr0 : 0 ≤ r := hR.trans hr
  have hpow : R ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hR hr 3
  have hmul : I ^ 2 * R ^ 3 * g ^ 3 ≤ I ^ 3 * r ^ 3 * h ^ 2 := by
    calc
      I ^ 2 * R ^ 3 * g ^ 3 ≤ I ^ 2 * r ^ 3 * g ^ 3 := by gcongr
      _ ≤ I ^ 2 * r ^ 3 * (I * h ^ 2) :=
        mul_le_mul_of_nonneg_left hg3 (by positivity)
      _ = _ := by ring
  rw [hJ, div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < g ^ 3)).mpr
  nlinarith only [hmul]

theorem special_rank_two_shell
    (E : (Fin 3 → ℤ) → Type*)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)]
    [∀ x, MeasurableSpace (E x)] [∀ x, BorelSpace (E x)]
    (L : ∀ x, Submodule ℤ (E x))
    [∀ x, DiscreteTopology (L x)] [∀ x, IsZLattice ℝ (L x)]
    (S : Finset (Fin 3 → ℤ))
    (A : ∀ x, Finset (Fin 3 → L x))
    (W : ∀ x, (Fin 3 → L x) → ℝ)
    (R q : ℕ) (hR : 0 < R) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (N I h Cw : ℝ) (hN : 0 ≤ N) (hI : 0 < I) (hCw : 0 ≤ Cw)
    (hparam : h ^ 14 ≤ (q : ℝ))
    (hdim : ∀ x ∈ S, Module.finrank ℝ (E x) = 2)
    (hA : ∀ x ∈ S, ∀ a ∈ A x, ∀ t, ‖(a t : E x)‖ ≤ 4 * N)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ s t : Fin 3,
      LinearIndependent ℝ ![(a s : E x), (a t : E x)])
    (hW : ∀ x ∈ S, ∀ a ∈ A x, W x a ≤ Cw * (q : ℝ) * h ^ 12)
    (hcov : ∀ x ∈ S,
      I ^ 2 * (R : ℝ) ^ 3 ≤ h ^ 2 * ZLattice.covolume (L x) ^ 3) :
    ∑ x ∈ S, ∑ a ∈ A x, W x a ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2 := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  let F : ℝ := (144 * Real.pi) ^ 3 * (Cw * (q : ℝ) * h ^ 12) *
    N ^ 6 * h ^ 2 / (I ^ 2 * (R : ℝ) ^ 3)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hfiber : ∀ x ∈ S, ∑ a ∈ A x, W x a ≤ F := by
    intro x hx
    exact weighted_spanning_triples_le_shell (hdim x hx) (L x) (A x) (W x)
      N R I h (Cw * (q : ℝ) * h ^ 12) hN hRreal hI (by positivity)
      (hA x hx) (hpair x hx) (hW x hx) (hcov x hx)
  have hcard : (S.card : ℝ) ≤ 512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) ≤ 64 * ((2 * R : ℕ) : ℝ) ^ 3 / (q : ℝ) ^ 2 :=
        SpecialNormals.card_exceptional_normals_le S (2 * R) q hq
          i j k hki hkj hbox hnonzero hline
      _ = _ := by push_cast; ring
  have hratio : h ^ 14 / (q : ℝ) ≤ 1 :=
    (div_le_one hqreal).mpr hparam
  calc
    ∑ x ∈ S, ∑ a ∈ A x, W x a ≤ ∑ _x ∈ S, F :=
      Finset.sum_le_sum hfiber
    _ = (S.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2) * F :=
      mul_le_mul_of_nonneg_right hcard hF
    _ = (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) *
        (h ^ 14 / (q : ℝ)) := by
      dsimp [F]
      field_simp
    _ ≤ (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := mul_one _

theorem special_rank_two_shell_subtype
    (S : Finset (Fin 3 → ℤ)) (E : S → Type*)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)]
    [∀ x, MeasurableSpace (E x)] [∀ x, BorelSpace (E x)]
    (L : ∀ x, Submodule ℤ (E x))
    [∀ x, DiscreteTopology (L x)] [∀ x, IsZLattice ℝ (L x)]
    (A : ∀ x, Finset (Fin 3 → L x))
    (W : ∀ x, (Fin 3 → L x) → ℝ)
    (R q : ℕ) (hR : 0 < R) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (N I h Cw : ℝ) (hN : 0 ≤ N) (hI : 0 < I) (hCw : 0 ≤ Cw)
    (hparam : h ^ 14 ≤ (q : ℝ))
    (hdim : ∀ x, Module.finrank ℝ (E x) = 2)
    (hA : ∀ x, ∀ a ∈ A x, ∀ t, ‖(a t : E x)‖ ≤ 4 * N)
    (hpair : ∀ x, ∀ a ∈ A x, ∃ s t : Fin 3,
      LinearIndependent ℝ ![(a s : E x), (a t : E x)])
    (hW : ∀ x, ∀ a ∈ A x, W x a ≤ Cw * (q : ℝ) * h ^ 12)
    (hcov : ∀ x,
      I ^ 2 * (R : ℝ) ^ 3 ≤ h ^ 2 * ZLattice.covolume (L x) ^ 3) :
    ∑ x : S, ∑ a ∈ A x, W x a ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2 := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  let F : ℝ := (144 * Real.pi) ^ 3 * (Cw * (q : ℝ) * h ^ 12) *
    N ^ 6 * h ^ 2 / (I ^ 2 * (R : ℝ) ^ 3)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hfiber : ∀ x : S, ∑ a ∈ A x, W x a ≤ F := by
    intro x
    exact weighted_spanning_triples_le_shell (hdim x) (L x) (A x) (W x)
      N R I h (Cw * (q : ℝ) * h ^ 12) hN hRreal hI (by positivity)
      (hA x) (hpair x) (hW x) (hcov x)
  have hcard : (S.card : ℝ) ≤ 512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) ≤ 64 * ((2 * R : ℕ) : ℝ) ^ 3 / (q : ℝ) ^ 2 :=
        SpecialNormals.card_exceptional_normals_le S (2 * R) q hq
          i j k hki hkj hbox hnonzero hline
      _ = _ := by push_cast; ring
  have hratio : h ^ 14 / (q : ℝ) ≤ 1 :=
    (div_le_one hqreal).mpr hparam
  calc
    ∑ x : S, ∑ a ∈ A x, W x a ≤ ∑ _x : S, F :=
      Finset.sum_le_sum (fun x _ => hfiber x)
    _ = (S.card : ℝ) * F := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2) * F :=
      mul_le_mul_of_nonneg_right hcard hF
    _ = (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) *
        (h ^ 14 / (q : ℝ)) := by
      dsimp [F]
      field_simp
    _ ≤ (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := mul_one _

end Problem355.SpecialRankTwo

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.MatrixSpecialRankTwo ===
section

namespace OAI


noncomputable section

namespace Problem355.MatrixSpecialRankTwo

open scoped BigOperators Matrix
open Matrix RowLatticeMatrices PrimitiveNormal IntegralPlaneLattice PairingDivisor

theorem canonical_covolume_cube_lower
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E I : ℕ)
    (hE : 0 < E) (hI : 0 < I)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hindex : L.toAddSubgroup.index = I)
    (R h : ℝ) (hR : 0 ≤ R) (hnorm : R ≤ ‖toEuclidean x‖)
    (hcube : (E : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2) :
    (I : ℝ) ^ 2 * R ^ 3 ≤ h ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  obtain ⟨hgpos, hgdvd⟩ := pairingDivisor_pos_and_dvd L.toAddSubgroup x z hz
    E hE hcontain
  have hgE : (pairingDivisor L.toAddSubgroup x : ℝ) ≤ E := by
    exact_mod_cast Nat.le_of_dvd hE hgdvd
  have hg3 : (pairingDivisor L.toAddSubgroup x : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hgE 3).trans hcube
  apply SpecialRankTwo.covolume_cube_lower (by exact_mod_cast hI) hR hnorm
    (by exact_mod_cast hgpos) _ hg3
  rw [ZeroAffineShell.canonical_pairing_covolume x hx L E hE hcontain, hindex]

theorem canonical_covolume_cube_lower_of_bounds
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E h : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hEindex : E ≤ L.toAddSubgroup.index) (hEh : E ≤ h)
    (R : ℝ) (hR : 0 ≤ R) (hr : R ≤ ‖toEuclidean x‖) :
    (L.toAddSubgroup.index : ℝ) ^ 2 * R ^ 3 ≤
      (h : ℝ) ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  apply canonical_covolume_cube_lower x hx L E L.toAddSubgroup.index hE
    (hE.trans_le hEindex) hcontain rfl R h hR hr
  have hEI : (E : ℝ) ≤ L.toAddSubgroup.index := by exact_mod_cast hEindex
  have hEhR : (E : ℝ) ≤ h := by exact_mod_cast hEh
  calc
    (E : ℝ) ^ 3 = (E : ℝ) * (E : ℝ) ^ 2 := by ring
    _ ≤ (L.toAddSubgroup.index : ℝ) * (h : ℝ) ^ 2 := by gcongr

theorem prime_power_cube_bound (B b e k : ℕ) (hB : 1 ≤ B) (hek : e ≤ k) :
    ((B ^ e : ℕ) : ℝ) ^ 3 ≤ ((B ^ (b + e) : ℕ) : ℝ) *
      (((B ^ k : ℕ) : ℝ)) ^ 2 := by
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hexp : e * 3 ≤ b + e + k * 2 := by omega
  have hp := pow_le_pow_right₀ hBR hexp
  push_cast
  simpa only [← pow_mul, ← pow_add] using hp

theorem canonical_covolume_cube_lower_prime_power
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (B b e k : ℕ)
    (hB : 0 < B) (hek : e ≤ k)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hindex : L.toAddSubgroup.index = B ^ (b + e))
    (R : ℝ) (hR : 0 ≤ R) (hnorm : R ≤ ‖toEuclidean x‖) :
    ((B : ℝ) ^ (b + e)) ^ 2 * R ^ 3 ≤
      ((B : ℝ) ^ k) ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  have h := canonical_covolume_cube_lower x hx L (B ^ e) (B ^ (b + e))
    (pow_pos hB _) (pow_pos hB _) hcontain hindex R (B ^ k : ℕ) hR hnorm
    (prime_power_cube_bound B b e k hB hek)
  simpa only [Nat.cast_pow] using h

theorem weighted_matrix_shell_le
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (E I R q : ℕ) (hE : 0 < E) (hI : 0 < I) (hR : 0 < R) (hq : 0 < q)
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hindex : L.toAddSubgroup.index = I)
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (F : (Fin 3 → ℤ) → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ a, A a ∈ L)
    (W : (Fin 3 → ℤ) → IntMatrix → ℝ)
    (N h Cw : ℝ) (hN : 0 ≤ N) (hCw : 0 ≤ Cw)
    (hparam : h ^ 14 ≤ (q : ℝ))
    (hcube : (E : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W x A ≤ Cw * (q : ℝ) * h ^ 12)
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ a b, |(A a b : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t) :
    (∑ x ∈ S, ∑ A ∈ F x, W x A) ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / (I : ℝ) ^ 2 := by
  classical
  have hz : ∀ x : S, ∃ z : Fin 3 → ℤ, dotProduct (x : Fin 3 → ℤ) z = 1 :=
    fun x => (isPrimitive_iff_exists_dot_eq_one x.val).mp (hprimitive x.val x.property)
  choose z hz using hz
  let : ∀ x : S, IsZLattice ℝ (latticeIn x.val L) := fun x =>
    latticeIn_isZLattice x.val (z x) (hz x) L (E : ℤ)
      (by exact_mod_cast Nat.ne_of_gt hE)
      (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
  let T := fun x : S => rowFamily x.val L (F x.val) (hF x.val)
  let V := fun (x : S) u => W x.val ((rowsEquiv x.val L).symm u).val
  have hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ) := by
    intro x hx t
    have hc : |(x t : ℝ)| ≤ ‖toEuclidean x‖ := by
      change ‖(toEuclidean x).ofLp t‖ ≤ ‖toEuclidean x‖
      exact PiLp.norm_apply_le _ _
    have hb : |(x t : ℝ)| ≤ (2 * R : ℕ) := by
      push_cast
      exact hc.trans (hnorm x hx).2.le
    exact abs_le.mp (show |x t| ≤ ((2 * R : ℕ) : ℤ) by exact_mod_cast hb)
  have hbound := SpecialRankTwo.special_rank_two_shell_subtype S
    (fun x => plane x.val) (fun x => latticeIn x.val L) T V
    R q hR hq i j k hki hkj hbox hnonzero hline N I h Cw hN
    (by exact_mod_cast hI) hCw hparam
    (fun x => plane_finrank x.val (z x) (hz x))
    (fun x => rowFamily_norm_le_four_mul x.val L (F x.val) (hF x.val)
      hN (hcoord x.val x.property))
    (fun x => rowFamily_independent_of_projections x.val L (F x.val) (hF x.val)
      (hproj x.val x.property))
    (fun x u hu => hW x.val x.property _
      ((mem_rowFamily x.val L (F x.val) (hF x.val) u).mp hu))
    (fun x => canonical_covolume_cube_lower x.val (hprimitive x.val x.property)
      L E I hE hI hcontain hindex R h (Nat.cast_nonneg R)
      (hnorm x.val x.property).1 hcube)
  have heq : (∑ x : S, ∑ u ∈ T x, V x u) = ∑ x ∈ S, ∑ A ∈ F x, W x A := by
    calc
      (∑ x : S, ∑ u ∈ T x, V x u) = ∑ x : S, ∑ A ∈ F x.val, W x.val A := by
        apply Finset.sum_congr rfl
        intro x hx
        exact sum_rowFamily x.val L (F x.val) (hF x.val) (W x.val)
      _ = _ := Finset.sum_attach S (fun x => ∑ A ∈ F x, W x A)
  rw [heq] at hbound
  exact hbound

end Problem355.MatrixSpecialRankTwo

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.FiniteIndexPlane ===
section

namespace OAI


namespace Problem355.FiniteIndexPlane

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E]

theorem discrete_of_le (Γ L : Submodule ℤ E) [DiscreteTopology L]
    (hΓL : Γ ≤ L) : DiscreteTopology Γ := by
  apply DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hΓL) _ (Submodule.inclusion_injective hΓL)
  change Continuous (fun x : Γ => (⟨x.1, hΓL x.2⟩ : L))
  fun_prop

theorem relIndex_nsmul_mem (Γ L : Submodule ℤ E) (x : E) (hx : x ∈ L) :
    Γ.toAddSubgroup.relIndex L.toAddSubgroup • x ∈ Γ := by
  exact (Γ.toAddSubgroup.addSubgroupOf L.toAddSubgroup).nsmul_index_mem
    (⟨x, hx⟩ : L.toAddSubgroup)

theorem isZLattice_of_relIndex_ne_zero [NormedSpace ℝ E] (Γ L : Submodule ℤ E)
    [DiscreteTopology Γ] [DiscreteTopology L] [IsZLattice ℝ L]
    (hindex : Γ.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0) :
    IsZLattice ℝ Γ := by
  constructor
  apply top_unique
  rw [← IsZLattice.span_top (K := ℝ) (L := L)]
  apply Submodule.span_le.mpr
  intro x hx
  change x ∈ Submodule.span ℝ (Γ : Set E)
  have hmem := Submodule.subset_span (R := ℝ) (relIndex_nsmul_mem Γ L x hx)
  have hreal : (Γ.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≠ 0 := by
    exact_mod_cast hindex
  have hscaled := (Submodule.span ℝ (Γ : Set E)).smul_mem
    (Γ.toAddSubgroup.relIndex L.toAddSubgroup : ℝ)⁻¹ hmem
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hreal, one_smul] using hscaled

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem covolume_eq_index_mul (Γ L : Submodule ℤ E)
    [DiscreteTopology Γ] [DiscreteTopology L] [IsZLattice ℝ Γ] [IsZLattice ℝ L]
    (hΓL : Γ ≤ L) :
    ZLattice.covolume Γ =
      (Γ.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) * ZLattice.covolume L := by
  have hvol := ZLattice.covolume_pos L volume
  exact (div_eq_iff hvol.ne').mp
    (ZLattice.covolume_div_covolume_eq_relIndex' Γ L hΓL)

theorem spanning_triples_card_le (hdim : Module.finrank ℝ E = 2)
    (Γ L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hΓL : Γ ≤ L) (m : ℕ) (hm : 0 < m)
    (hindex : Γ.toAddSubgroup.relIndex L.toAddSubgroup = m)
    (A : Finset (Fin 3 → Γ)) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)]) :
    (A.card : ℝ) ≤
      (9 * Real.pi * R ^ 2 / ((m : ℝ) * ZLattice.covolume L)) ^ 3 := by
  let : DiscreteTopology Γ := discrete_of_le Γ L hΓL
  let : IsZLattice ℝ Γ := isZLattice_of_relIndex_ne_zero Γ L (by omega)
  have h := LatticePacking.plane_spanning_triples_card_le hdim Γ A R hR hA hpair
  rwa [covolume_eq_index_mul Γ L hΓL, hindex] at h

end Problem355.FiniteIndexPlane

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PlaneFunctional ===
section

namespace OAI


noncomputable section

namespace Problem355.PlaneFunctional

variable {ι K : Type*} [Fintype ι] [Field K]

theorem exists_kernel_dot_eq_one (x d : ι → K) (hx : x ≠ 0)
    (hd : ¬ ∃ a : K, d = a • x) :
    ∃ v : ι → K, dotProduct x v = 0 ∧ dotProduct d v = 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    exact h i
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ (d i / x i) * x j := by
    by_contra! h
    apply hd
    refine ⟨d i / x i, ?_⟩
    funext j
    exact h j
  let u : ι → K := Pi.single j 1 - (x j / x i) • Pi.single i 1
  have hxu : dotProduct x u = 0 := by
    dsimp only [u]
    rw [dotProduct_sub, dotProduct_smul]
    simp only [dotProduct_single, mul_one, smul_eq_mul]
    rw [div_mul_cancel₀ _ hi, sub_self]
  have hduval : dotProduct d u = d j - (d i / x i) * x j := by
    dsimp only [u]
    rw [dotProduct_sub, dotProduct_smul]
    simp only [dotProduct_single, mul_one, smul_eq_mul]
    ring
  have hdu : dotProduct d u ≠ 0 := by
    rw [hduval]
    exact sub_ne_zero.mpr hj
  refine ⟨(dotProduct d u)⁻¹ • u, ?_, ?_⟩
  · rw [dotProduct_smul, hxu, smul_zero]
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hdu]

def modularDotHom (q : ℕ) (d : ι → ZMod q) : (ι → ℤ) →+ ZMod q where
  toFun u := dotProduct d (fun i => (u i : ZMod q))
  map_zero' := by simp [dotProduct]
  map_add' u v := by
    simp only [Pi.add_apply, Int.cast_add, dotProduct, mul_add, Finset.sum_add_distrib]

theorem modularDot_surjective_of_plane_surjective (q : ℕ) [Fact q.Prime]
    (x d : ι → ZMod q) (hx : x ≠ 0)
    (hd : ¬ ∃ a : ZMod q, d = a • x)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ i, ((w : ι → ℤ) i : ZMod q) = v i) :
    Function.Surjective ((modularDotHom q d).comp L.subtype) := by
  obtain ⟨v, hxv, hdv⟩ := exists_kernel_dot_eq_one x d hx hd
  intro a
  have hxa : dotProduct x (a • v) = 0 := by
    rw [dotProduct_smul, hxv, smul_zero]
  obtain ⟨w, hw⟩ := hL (a • v) hxa
  refine ⟨w, ?_⟩
  change dotProduct d (fun i => ((w : ι → ℤ) i : ZMod q)) = a
  simp only [hw]
  rw [dotProduct_smul, hdv, smul_eq_mul, mul_one]

theorem modular_equation_index (q : ℕ) [Fact q.Prime]
    (x d : ι → ZMod q) (hx : x ≠ 0)
    (hd : ¬ ∃ a : ZMod q, d = a • x)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ i, ((w : ι → ℤ) i : ZMod q) = v i) :
    (((modularDotHom q d).comp L.subtype).ker).index = q := by
  rw [AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr
      (modularDot_surjective_of_plane_surjective q x d hx hd L hL),
    AddSubgroup.card_top]
  simpa only [Nat.card_eq_fintype_card] using ZMod.card q

end Problem355.PlaneFunctional

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.EqualCoordinatePlane ===
section

namespace OAI


noncomputable section

namespace Problem355.PlaneFunctional

variable {ι K : Type*} [Fintype ι] [Field K]

def coordinateDifference (i j : ι) : ι → K := by
  classical
  exact Pi.single i 1 - Pi.single j 1

@[simp] theorem coordinateDifference_dot (i j : ι) (v : ι → K) :
    dotProduct (coordinateDifference i j) v = v i - v j := by
  classical
  simp only [coordinateDifference, sub_dotProduct, single_dotProduct, one_mul]

omit [Fintype ι] in
theorem coordinateDifference_ne_zero {i j : ι} (hij : i ≠ j) :
    (coordinateDifference i j : ι → K) ≠ 0 := by
  classical
  intro h
  have hi := congrFun h i
  simp [coordinateDifference, hij] at hi

omit [Fintype ι] in

theorem not_exists_smul_swap (x d : ι → K) (hd : d ≠ 0)
    (hx : ¬ ∃ a : K, x = a • d) : ¬ ∃ a : K, d = a • x := by
  rintro ⟨a, ha⟩
  have hapos : a ≠ 0 := by
    intro hz
    apply hd
    simpa [hz] using ha
  apply hx
  refine ⟨a⁻¹, ?_⟩
  rw [ha, smul_smul, inv_mul_cancel₀ hapos, one_smul]

def equalCoordinateSubgroup (q : ℕ) [Fact q.Prime] (L : AddSubgroup (ι → ℤ)) (i j : ι) :
    AddSubgroup L :=
  ((modularDotHom q (coordinateDifference i j)).comp L.subtype).ker

@[simp] theorem mem_equalCoordinateSubgroup (q : ℕ) [Fact q.Prime] (L : AddSubgroup (ι → ℤ))
    (i j : ι) (v : L) :
    v ∈ equalCoordinateSubgroup q L i j ↔
      (((v : ι → ℤ) i : ℤ) : ZMod q) = (((v : ι → ℤ) j : ℤ) : ZMod q) := by
  change dotProduct (coordinateDifference i j)
    (fun a => (((v : ι → ℤ) a : ℤ) : ZMod q)) = 0 ↔ _
  rw [coordinateDifference_dot, sub_eq_zero]

theorem equalCoordinateSubgroup_index (q : ℕ) [Fact q.Prime]
    (x : ι → ZMod q) (hx : x ≠ 0) (i j : ι) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, x = a • coordinateDifference i j)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ a, ((w : ι → ℤ) a : ZMod q) = v a) :
    (equalCoordinateSubgroup q L i j).index = q := by
  exact modular_equation_index q x (coordinateDifference i j) hx
    (not_exists_smul_swap x (coordinateDifference i j)
      (coordinateDifference_ne_zero hij) hspan) L hL

end Problem355.PlaneFunctional

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PlaneLines ===
section

namespace OAI


noncomputable section

namespace Problem355.PlaneLines

open scoped LinearAlgebra.Projectivization

variable {K V A : Type*} [Field K] [Finite K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup A]

omit [FiniteDimensional K V] in

theorem card_lines (hV : Module.finrank K V = 2) :
    Nat.card (ℙ K V) = Nat.card K + 1 :=
  Projectivization.card_of_finrank_two K V hV

theorem line_index (hV : Module.finrank K V = 2) (p : ℙ K V) :
    p.submodule.toAddSubgroup.index = Nat.card K := by
  have hp : Nat.card p.submodule = Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := K), p.finrank_submodule, pow_one]
  have hcardV : Nat.card V = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K), hV]
  have hindex := p.submodule.toAddSubgroup.card_mul_index
  change Nat.card p.submodule * p.submodule.toAddSubgroup.index = Nat.card V at hindex
  rw [hp, hcardV, pow_two] at hindex
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hindex

theorem line_preimage_index (hV : Module.finrank K V = 2)
    (f : A →+ V) (hf : Function.Surjective f) (p : ℙ K V) :
    (p.submodule.toAddSubgroup.comap f).index = Nat.card K := by
  rw [AddSubgroup.index_comap_of_surjective _ hf]
  exact line_index hV p

omit [Finite K] in

theorem exists_line_containing (hV : Module.finrank K V = 2)
    (W : Submodule K V) (hW : Module.finrank K W ≤ 1) :
    ∃ p : ℙ K V, W ≤ p.submodule := by
  by_cases hzero : Module.finrank K W = 0
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K V)
    obtain ⟨p⟩ : Nonempty (ℙ K V) := inferInstance
    exact ⟨p, by rw [Submodule.finrank_eq_zero.mp hzero]; exact bot_le⟩
  · have hone : Module.finrank K W = 1 := by omega
    exact ⟨Projectivization.mk'' W hone, by simp⟩

omit [Finite K] in

theorem exists_line_containing_rows {κ : Type*} (hV : Module.finrank K V = 2)
    (rows : κ → V)
    (hrows : Module.finrank K (Submodule.span K (Set.range rows)) ≤ 1) :
    ∃ p : ℙ K V, ∀ i, rows i ∈ p.submodule := by
  obtain ⟨p, hp⟩ := exists_line_containing hV (Submodule.span K (Set.range rows)) hrows
  exact ⟨p, fun i => hp (Submodule.subset_span (Set.mem_range_self i))⟩

def normalMap (x : Fin 3 → K) : (Fin 3 → K) →ₗ[K] K := dotProductBilin K K x

omit [Finite K] in

theorem normalMap_surjective (x : Fin 3 → K) (hx : x ≠ 0) :
    Function.Surjective (normalMap x) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    exact h i
  intro a
  refine ⟨Pi.single i (a / x i), ?_⟩
  change dotProduct x (Pi.single i (a / x i)) = a
  rw [dotProduct_single]
  field_simp

omit [Finite K] in

theorem normal_plane_finrank (x : Fin 3 → K) (hx : x ≠ 0) :
    Module.finrank K (normalMap x).ker = 2 := by
  have h := (normalMap x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (normalMap_surjective x hx),
    finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  norm_num at h
  omega

theorem card_normal_plane_lines (x : Fin 3 → K) (hx : x ≠ 0) :
    Nat.card (ℙ K (normalMap x).ker) = Nat.card K + 1 :=
  card_lines (normal_plane_finrank x hx)

def lineRows {κ : Type*} (s : Finset (κ → V)) (p : ℙ K V) : Finset (κ → V) := by
  classical
  exact s.filter fun rows => ∀ i, rows i ∈ p.submodule

theorem card_rows_le_lines_mul [Finite V] {κ : Type*}
    (hV : Module.finrank K V = 2) (s : Finset (κ → V)) (B : ℕ)
    (hrows : ∀ rows ∈ s,
      Module.finrank K (Submodule.span K (Set.range rows)) ≤ 1)
    (hcount : ∀ p : ℙ K V,
      (lineRows s p).card ≤ B) :
    s.card ≤ (Nat.card K + 1) * B := by
  classical
  let : Fintype (ℙ K V) := Fintype.ofFinite (ℙ K V)
  let parts : ℙ K V → Finset (κ → V) :=
    fun p => lineRows s p
  have hcover : s ⊆ Finset.univ.biUnion parts := by
    intro rows hrow
    obtain ⟨p, hp⟩ := exists_line_containing_rows hV rows (hrows rows hrow)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by
      change rows ∈ lineRows s p
      simp only [lineRows, Finset.mem_filter]
      exact ⟨hrow, hp⟩⟩
  calc
    s.card ≤ (Finset.univ.biUnion parts).card := Finset.card_le_card hcover
    _ ≤ (Finset.univ : Finset (ℙ K V)).card * B :=
      Finset.card_biUnion_le_card_mul _ parts B (fun p _ => hcount p)
    _ = (Nat.card K + 1) * B := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, card_lines hV]

def lineFiber {α κ : Type*} (s : Finset α) (rows : α → κ → V)
    (p : ℙ K V) : Finset α := by
  classical
  exact s.filter fun a => ∀ i, rows a i ∈ p.submodule

theorem card_family_le_lines_mul [Finite V] {α κ : Type*}
    (hV : Module.finrank K V = 2) (s : Finset α) (rows : α → κ → V) (B : ℕ)
    (hrank : ∀ a ∈ s,
      Module.finrank K (Submodule.span K (Set.range (rows a))) ≤ 1)
    (hcount : ∀ p : ℙ K V, (lineFiber (K := K) s rows p).card ≤ B) :
    s.card ≤ (Nat.card K + 1) * B := by
  classical
  let : Fintype (ℙ K V) := Fintype.ofFinite (ℙ K V)
  have hcover : s ⊆ Finset.univ.biUnion (lineFiber (K := K) s rows) := by
    intro a ha
    obtain ⟨p, hp⟩ := exists_line_containing_rows hV (rows a) (hrank a ha)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by
      simp only [lineFiber, Finset.mem_filter]
      exact ⟨ha, hp⟩⟩
  calc
    s.card ≤ (Finset.univ.biUnion (lineFiber (K := K) s rows)).card := Finset.card_le_card hcover
    _ ≤ (Finset.univ : Finset (ℙ K V)).card * B :=
      Finset.card_biUnion_le_card_mul _ _ B (fun p _ => hcount p)
    _ = (Nat.card K + 1) * B := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, card_lines hV]

end Problem355.PlaneLines

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegralPlaneReduction ===
section

namespace OAI


noncomputable section
namespace Problem355.IntegralPlaneReduction

abbrev Vector := Fin 3 → ℤ

def integralNormal (x : Vector) : Vector →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ x

def integralPlane (Λ : Submodule ℤ Vector) (x : Vector) : Submodule ℤ Vector :=
  Λ ⊓ (integralNormal x).ker

def reducedNormal (q : ℕ) (x : Vector) : Fin 3 → ZMod q := fun i => (x i : ZMod q)

@[simp] theorem mem_integralPlane (Λ : Submodule ℤ Vector) (x v : Vector) :
    v ∈ integralPlane Λ x ↔ v ∈ Λ ∧ dotProduct x v = 0 := Iff.rfl

def reductionHom (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector) :
    integralPlane Λ x →+ (PlaneLines.normalMap (reducedNormal q x)).ker where
  toFun v := ⟨fun i => ((v : Vector) i : ZMod q), by
    change dotProduct (reducedNormal q x) (fun i => ((v : Vector) i : ZMod q)) = 0
    have h := congrArg (fun z : ℤ => (z : ZMod q)) v.property.2
    simpa [integralNormal, reducedNormal, dotProduct] using h⟩
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

@[simp] theorem reductionHom_apply (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector)
    (v : integralPlane Λ x) (i : Fin 3) :
    ((reductionHom q Λ x v : (PlaneLines.normalMap (reducedNormal q x)).ker) :
      Fin 3 → ZMod q) i = ((v : Vector) i : ZMod q) := rfl

theorem reductionHom_surjective (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x z : Vector)
    (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ) :
    Function.Surjective (reductionHom q Λ x) := by
  intro v
  obtain ⟨w, hwΛ, hwx, hwred⟩ := PlaneReduction.lift_orthogonal_mem q x z hz E hE Λ hΛ
    (v : Fin 3 → ZMod q) v.property
  refine ⟨⟨w, hwΛ, hwx⟩, ?_⟩
  apply Subtype.ext
  exact funext hwred

theorem reducedNormal_ne_zero (q : ℕ) [Nontrivial (ZMod q)] (x z : Vector)
    (hz : dotProduct x z = 1) : reducedNormal q x ≠ 0 :=
  PlaneReduction.normal_reduction_ne_zero q x z hz

open scoped LinearAlgebra.Projectivization

def lineLattice (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector)
    (p : ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) :
    AddSubgroup (integralPlane Λ x) :=
  p.submodule.toAddSubgroup.comap (reductionHom q Λ x)

theorem lineLattice_index (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x z : Vector)
    (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ)
    (p : ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) :
    (lineLattice q Λ x p).index = q := by
  have h := PlaneLines.line_preimage_index
    (PlaneLines.normal_plane_finrank (reducedNormal q x) (reducedNormal_ne_zero q x z hz))
    (reductionHom q Λ x) (reductionHom_surjective q Λ x z hz E hE hΛ) p
  simpa [lineLattice, Nat.card_eq_fintype_card, ZMod.card] using h

theorem card_lines (q : ℕ) [Fact q.Prime] (x z : Vector) (hz : dotProduct x z = 1) :
    Nat.card (ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) = q + 1 := by
  simpa [Nat.card_eq_fintype_card, ZMod.card] using
    PlaneLines.card_normal_plane_lines (reducedNormal q x) (reducedNormal_ne_zero q x z hz)

theorem equalCoordinate_index (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector)
    (x z : Vector) (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q,
      reducedNormal q x = a • PlaneFunctional.coordinateDifference i j) :
    (PlaneFunctional.equalCoordinateSubgroup q (integralPlane Λ x).toAddSubgroup i j).index = q := by
  apply PlaneFunctional.equalCoordinateSubgroup_index q (reducedNormal q x)
    (reducedNormal_ne_zero q x z hz) i j hij hspan
  intro v hv
  obtain ⟨w, hwΛ, hwx, hwred⟩ :=
    PlaneReduction.lift_orthogonal_mem q x z hz E hE Λ hΛ v hv
  exact ⟨⟨w, hwΛ, hwx⟩, hwred⟩

end Problem355.IntegralPlaneReduction

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.EqualCoordinatePacking ===
section

namespace OAI


noncomputable section

namespace Problem355.EqualCoordinatePacking

open IntegralPlaneLattice

abbrev Vector := Fin 3 → ℤ

def embedding (x : Vector) (L : Submodule ℤ Vector) :
    integerPlaneIn x L →ₗ[ℤ] plane x :=
  (latticeIn x L).subtype.comp (kernelEquivIn x L).toLinearMap

theorem embedding_injective (x : Vector) (L : Submodule ℤ Vector) :
    Function.Injective (embedding x L) :=
  (Submodule.subtype_injective _).comp (kernelEquivIn x L).injective

@[simp] theorem embedding_coe (x : Vector) (L : Submodule ℤ Vector)
    (v : integerPlaneIn x L) :
    ((embedding x L v : plane x) : Ambient) = castVec v := rfl

def equalLattice (q : ℕ) [Fact q.Prime] (x : Vector)
    (L : Submodule ℤ Vector) (i j : Fin 3) : Submodule ℤ (plane x) :=
  ((PlaneFunctional.equalCoordinateSubgroup q (integerPlaneIn x L).toAddSubgroup i j).map
    (embedding x L).toAddMonoidHom).toIntSubmodule

theorem equalLattice_le (q : ℕ) [Fact q.Prime] (x : Vector)
    (L : Submodule ℤ Vector) (i j : Fin 3) :
    equalLattice q x L i j ≤ latticeIn x L := by
  rintro v ⟨w, hw, rfl⟩
  exact (kernelEquivIn x L w).property

theorem equalLattice_relIndex (q : ℕ) [Fact q.Prime]
    (x z : Vector) (hz : dotProduct x z = 1)
    (L : Submodule ℤ Vector) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hL : ∀ v : Vector, E • v ∈ L) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j) :
    (equalLattice q x L i j).toAddSubgroup.relIndex (latticeIn x L).toAddSubgroup = q := by
  have htop : (⊤ : AddSubgroup (integerPlaneIn x L)).map
      (embedding x L).toAddMonoidHom = (latticeIn x L).toAddSubgroup := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (kernelEquivIn x L w).property
    · intro hv
      refine ⟨(kernelEquivIn x L).symm ⟨v, hv⟩, trivial, ?_⟩
      exact congrArg (fun w : latticeIn x L => (w : plane x))
        ((kernelEquivIn x L).apply_symm_apply ⟨v, hv⟩)
  change ((PlaneFunctional.equalCoordinateSubgroup q
    (integerPlaneIn x L).toAddSubgroup i j).map (embedding x L).toAddMonoidHom).relIndex
      (latticeIn x L).toAddSubgroup = q
  rw [← htop, AddSubgroup.relIndex_map_map_of_injective _ _ (embedding_injective x L),
    AddSubgroup.relIndex_top_right]
  exact IntegralPlaneReduction.equalCoordinate_index q L x z hz E hE hL i j hij hspan

def row (q : ℕ) [Fact q.Prime] (x : Vector) (L : Submodule ℤ Vector)
    (i j : Fin 3) (v : integerPlaneIn x L)
    (hv : ((v : Vector) i : ZMod q) = ((v : Vector) j : ZMod q)) :
    equalLattice q x L i j :=
  ⟨embedding x L v, ⟨v,
    (PlaneFunctional.mem_equalCoordinateSubgroup q
      (integerPlaneIn x L).toAddSubgroup i j v).mpr hv, rfl⟩⟩

theorem matrices_card_le (q : ℕ) [Fact q.Prime]
    (x z : Vector) (hz : dotProduct x z = 1)
    (L : Submodule ℤ Vector) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hL : ∀ v : Vector, E • v ∈ L) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (A : Finset (Fin 3 → Vector)) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ a ∈ A, ∀ k, a k ∈ integerPlaneIn x L)
    (hcoord : ∀ a ∈ A, ∀ k, (a k i : ZMod q) = (a k j : ZMod q))
    (hnorm : ∀ a ∈ A, ∀ k, ‖castVec (a k)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (a k), castVec (a l)]) :
    (A.card : ℝ) ≤
      (9 * Real.pi * R ^ 2 / ((q : ℝ) * ZLattice.covolume (latticeIn x L))) ^ 3 := by
  classical
  have hEne : E ≠ 0 := by
    intro he
    have hu := hE.ne_zero
    simp [he] at hu
  let : IsZLattice ℝ (latticeIn x L) := latticeIn_isZLattice x z hz L E hEne hL
  let T : {a // a ∈ A} → Fin 3 → equalLattice q x L i j := fun a k =>
    row q x L i j ⟨a.val k, hrow a.val a.property k⟩ (hcoord a.val a.property k)
  have hTinj : Function.Injective T := by
    intro a b hab
    apply Subtype.ext
    funext k t
    have he := congrArg
      (fun v : equalLattice q x L i j => ((v : plane x) : Ambient) t)
      (congrFun hab k)
    change (a.val k t : ℝ) = (b.val k t : ℝ) at he
    exact_mod_cast he
  have hcard : (A.attach.image T).card = A.card := by
    rw [Finset.card_image_of_injective _ hTinj, Finset.card_attach]
  have hbound := FiniteIndexPlane.spanning_triples_card_le
    (plane_finrank x z hz) (equalLattice q x L i j) (latticeIn x L)
    (equalLattice_le q x L i j) q (Fact.out : q.Prime).pos
    (equalLattice_relIndex q x z hz L E hE hL i j hij hspan)
    (A.attach.image T) R hR
    (by
      intro b hb k
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact hnorm a.val a.property k)
    (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨k, l, hkl⟩ := hpair a.val a.property
      refine ⟨k, l, LinearIndependent.of_comp (plane x).subtype ?_⟩
      convert hkl using 1
      ext t
      fin_cases t <;> rfl)
  rwa [hcard] at hbound

end Problem355.EqualCoordinatePacking

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LatticeBox ===
section

namespace OAI


noncomputable section

namespace Problem355.LatticeBox

open Finset

def box (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(N : ℤ)) N)

@[simp] theorem mem_box {d N : ℕ} {v : Fin d → ℤ} :
    v ∈ box d N ↔ ∀ i, |v i| ≤ (N : ℤ) := by
  simp [box, abs_le]

@[simp] theorem card_box (d N : ℕ) :
    (box d N).card = (2 * N + 1) ^ d := by
  simp [box, Int.card_Icc]
  congr 1
  omega

theorem card_le_of_coord_bound {d N : ℕ} (S : Finset (Fin d → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |v i| ≤ (N : ℤ)) :
    S.card ≤ (2 * N + 1) ^ d := by
  rw [← card_box]
  exact Finset.card_le_card (fun v hv => mem_box.mpr (hS v hv))

theorem int_abs_le_floor {a : ℤ} {R : ℝ} (h : |(a : ℝ)| ≤ R) :
    |a| ≤ (⌊R⌋₊ : ℤ) := by
  have hcast : (a.natAbs : ℝ) = |(a : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs a)
  have hn : a.natAbs ≤ ⌊R⌋₊ := Nat.le_floor (hcast ▸ h)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hn

theorem card_le_of_real_coord_bound {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (S : Finset (Fin d → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |(v i : ℝ)| ≤ R) :
    (S.card : ℝ) ≤ (2 * R + 1) ^ d := by
  have hcount := card_le_of_coord_bound S
    (fun v hv i => int_abs_le_floor (hS v hv i))
  calc
    (S.card : ℝ) ≤ ((2 * ⌊R⌋₊ + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hcount
    _ = (2 * (⌊R⌋₊ : ℝ) + 1) ^ d := by norm_cast
    _ ≤ (2 * R + 1) ^ d := by
      gcongr
      exact Nat.floor_le hR

theorem card_le_twentyseven_mul_cube {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |(v i : ℝ)| ≤ R) :
    (S.card : ℝ) ≤ 27 * R ^ 3 := by
  calc
    (S.card : ℝ) ≤ (2 * R + 1) ^ 3 :=
      card_le_of_real_coord_bound (by linarith) S hS
    _ ≤ (3 * R) ^ 3 := by gcongr; linarith
    _ = 27 * R ^ 3 := by ring

theorem card_le_onehundredtwentyfive_mul_cube {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ∀ i, |(v i : ℝ)| ≤ 2 * R) :
    (S.card : ℝ) ≤ 125 * R ^ 3 := by
  calc
    (S.card : ℝ) ≤ (2 * (2 * R) + 1) ^ 3 :=
      card_le_of_real_coord_bound (by linarith) S hS
    _ ≤ (5 * R) ^ 3 := by gcongr; linarith
    _ = 125 * R ^ 3 := by ring

def realVector {d : ℕ} (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

theorem abs_coord_le_norm {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    |(v i : ℝ)| ≤ ‖realVector v‖ := by
  simpa [realVector, Real.norm_eq_abs] using PiLp.norm_apply_le (realVector v) i

theorem card_le_of_norm_bound {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ‖realVector v‖ ≤ R) :
    (S.card : ℝ) ≤ 27 * R ^ 3 :=
  card_le_twentyseven_mul_cube hR S
    (fun v hv i => (abs_coord_le_norm v i).trans (hS v hv))

theorem card_le_of_norm_bound_twice {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, ‖realVector v‖ ≤ 2 * R) :
    (S.card : ℝ) ≤ 125 * R ^ 3 :=
  card_le_onehundredtwentyfive_mul_cube hR S
    (fun v hv i => (abs_coord_le_norm v i).trans (hS v hv))

end Problem355.LatticeBox

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZeroEqualAdditional ===
section

namespace OAI


noncomputable section

open MeasureTheory

namespace Problem355.ZeroEqualAdditional

theorem fiber_bound {X I h q r g W : ℝ}
    (hI : 0 < I) (hq : 0 < q) (hr : 0 < r) (hg : 0 < g)
    (hW : 0 ≤ W) (hpairing : g ^ 3 ≤ I * h ^ 2) :
    W * (9 * Real.pi * X ^ 2 / (q * (I * r / g))) ^ 3 ≤
      W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2 * r ^ 3) := by
  have hid : W * (9 * Real.pi * X ^ 2 / (q * (I * r / g))) ^ 3 =
      (W * (9 * Real.pi) ^ 3 * X ^ 6 / (q ^ 3 * I ^ 3 * r ^ 3)) * g ^ 3 := by
    field_simp
  rw [hid]
  calc
    (W * (9 * Real.pi) ^ 3 * X ^ 6 / (q ^ 3 * I ^ 3 * r ^ 3)) * g ^ 3 ≤
        (W * (9 * Real.pi) ^ 3 * X ^ 6 / (q ^ 3 * I ^ 3 * r ^ 3)) * (I * h ^ 2) :=
      mul_le_mul_of_nonneg_left hpairing (by positivity)
    _ = W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2 * r ^ 3) := by
      field_simp

theorem sum_shell_bound (S : Finset (Fin 3 → ℤ)) (R X I h q W : ℝ)
    (hR : 1 ≤ R) (hI : 0 < I) (hq : 0 < q) (hW : 0 ≤ W)
    (g F : (Fin 3 → ℤ) → ℝ)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hF : ∀ x ∈ S, F x ≤
      W * (9 * Real.pi * X ^ 2 /
        (q * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3) :
    ∑ x ∈ S, F x ≤
      125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2) := by
  have hRp : 0 < R := by linarith
  let C := W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 /
    (q ^ 3 * I ^ 2 * R ^ 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (x : Fin 3 → ℤ) (hx : x ∈ S) : F x ≤ C := by
    have hr : 0 < ‖LatticeBox.realVector x‖ := hRp.trans_le (hshell x hx).1
    refine (hF x hx).trans ((fiber_bound hI hq hr (hg x hx) hW (hpairing x hx)).trans ?_)
    dsimp [C]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
    exact (hshell x hx).1
  have hc : (S.card : ℝ) ≤ 125 * R ^ 3 :=
    LatticeBox.card_le_onehundredtwentyfive_mul_cube hR S
      (fun x hx i => (LatticeBox.abs_coord_le_norm x i).trans (hshell x hx).2)
  calc
    ∑ x ∈ S, F x ≤ ∑ _x ∈ S, C := Finset.sum_le_sum hbound
    _ = (S.card : ℝ) * C := by simp
    _ ≤ (125 * R ^ 3) * C := mul_le_mul_of_nonneg_right hc hC
    _ = 125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2) := by
      dsimp [C]
      field_simp

theorem weighted_lattice_shell_bound
    (S : Finset (Fin 3 → ℤ)) (R X I h q W : ℝ)
    (hR : 1 ≤ R) (hX : 0 ≤ X) (hI : 0 < I) (hq : 0 < q) (hW : 0 ≤ W)
    (g : (Fin 3 → ℤ) → ℝ)
    (K : (x : Fin 3 → ℤ) → Submodule ℤ (IntegralPlaneLattice.plane x))
    [∀ x, DiscreteTopology (K x)] [∀ x, IsZLattice ℝ (K x)]
    (A : (x : Fin 3 → ℤ) → Finset (Fin 3 → K x))
    (weight : (x : Fin 3 → ℤ) → (Fin 3 → K x) → ℝ)
    (hdim : ∀ x ∈ S, Module.finrank ℝ (IntegralPlaneLattice.plane x) = 2)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hcovol : ∀ x ∈ S, ZLattice.covolume (K x) =
      q * (I * ‖LatticeBox.realVector x‖ / g x))
    (hweight : ∀ x ∈ S, ∀ a ∈ A x, weight x a ≤ W)
    (hnorm : ∀ x ∈ S, ∀ a ∈ A x, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ X)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)]) :
    ∑ x ∈ S, ∑ a ∈ A x, weight x a ≤
      125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2) := by
  apply sum_shell_bound S R X I h q W hR hI hq hW g
    (fun x => ∑ a ∈ A x, weight x a) hshell hg hpairing
  intro x hx
  have hc := LatticePacking.plane_spanning_triples_card_le
    (hdim x hx) (K x) (A x) X hX (hnorm x hx) (hpair x hx)
  rw [hcovol x hx] at hc
  calc
    ∑ a ∈ A x, weight x a ≤ ∑ _a ∈ A x, W :=
      Finset.sum_le_sum (hweight x hx)
    _ = W * ((A x).card : ℝ) := by simp [mul_comm]
    _ ≤ W * (9 * Real.pi * X ^ 2 /
        (q * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW

end Problem355.ZeroEqualAdditional

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZeroEqualMatrices ===
section

namespace OAI


noncomputable section

namespace Problem355.ZeroEqualAdditional

open IntegralPlaneLattice

theorem weighted_matrix_shell_bound
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℤ) (hE : IsUnit (E : ZMod q)) (hL : ∀ v, E • v ∈ L)
    (i j : Fin 3) (hij : i ≠ j)
    (S : Finset (Fin 3 → ℤ)) (z : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (hz : ∀ x ∈ S, dotProduct x (z x) = 1)
    (hspan : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (A : (Fin 3 → ℤ) → Finset (Fin 3 → Fin 3 → ℤ))
    (weight : (Fin 3 → Fin 3 → ℤ) → ℝ)
    (R X I h W : ℝ) (hR : 1 ≤ R) (hX : 0 ≤ X) (hI : 0 < I) (hW : 0 ≤ W)
    (g : (Fin 3 → ℤ) → ℝ)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hcovol : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x)
    (hrow : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, a k ∈ integerPlaneIn x L)
    (hcoord : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, (a k i : ZMod q) = (a k j : ZMod q))
    (hnorm : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, ‖castVec (a k)‖ ≤ X)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (a k), castVec (a l)])
    (hweight : ∀ x ∈ S, ∀ a ∈ A x, weight a ≤ W) :
    ∑ x ∈ S, ∑ a ∈ A x, weight a ≤
      125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / ((q : ℝ) ^ 3 * I ^ 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  apply sum_shell_bound S R X I h q W hR hI hq hW g
    (fun x => ∑ a ∈ A x, weight a) hshell hg hpairing
  intro x hx
  have hc := EqualCoordinatePacking.matrices_card_le q x (z x) (hz x hx)
    L E hE hL i j hij (hspan x hx) (A x) X hX
    (hrow x hx) (hcoord x hx) (hnorm x hx) (hpair x hx)
  rw [hcovol x hx] at hc
  calc
    ∑ a ∈ A x, weight a ≤ ∑ _a ∈ A x, W := Finset.sum_le_sum (hweight x hx)
    _ = W * ((A x).card : ℝ) := by simp [mul_comm]
    _ ≤ W * (9 * Real.pi * X ^ 2 /
        ((q : ℝ) * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW

end Problem355.ZeroEqualAdditional

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.RowLatticeEqualShell ===
section

namespace OAI


noncomputable section

namespace Problem355.RowLatticeEqualShell

open Matrix IntegralPlaneLattice PrimitiveNormal PairingDivisor
open scoped BigOperators

theorem weighted_matrix_shell_bound
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℕ) (hE : 0 < E) (hEq : IsUnit (E : ZMod q))
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (i j : Fin 3) (hij : i ≠ j)
    (S : Finset (Fin 3 → ℤ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hspan : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (F : (Fin 3 → ℤ) → Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hF : ∀ x ∈ S, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ k, A k ∈ L)
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ)
    (R N I h W₀ : ℝ) (hR : 1 ≤ R) (hN : 0 ≤ N)
    (hI : 0 < I) (hW₀ : 0 ≤ W₀)
    (hindex : (L.toAddSubgroup.index : ℝ) = I)
    (hEbound : (E : ℝ) ^ 3 ≤ I * h ^ 2)
    (hshell : ∀ x ∈ S, R ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ 2 * R)
    (hequal : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, (A k i : ZMod q) = (A k j : ZMod q))
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ k l, |(A k l : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W A ≤ W₀) :
    (∑ x ∈ S, ∑ A ∈ F x, W A) ≤
      125 * (144 * Real.pi) ^ 3 * W₀ * N ^ 6 * h ^ 2 /
        ((q : ℝ) ^ 3 * I ^ 2) := by
  classical
  let z : (Fin 3 → ℤ) → Fin 3 → ℤ := fun x =>
    if hx : IsPrimitive x then
      Classical.choose ((isPrimitive_iff_exists_dot_eq_one x).mp hx)
    else 0
  have hz : ∀ x ∈ S, dotProduct x (z x) = 1 := by
    intro x hx
    dsimp [z]
    rw [dif_pos (hprimitive x hx)]
    exact Classical.choose_spec ((isPrimitive_iff_exists_dot_eq_one x).mp
      (hprimitive x hx))
  let g : (Fin 3 → ℤ) → ℝ := fun x => (pairingDivisor L.toAddSubgroup x : ℝ)
  have hgdata (x : Fin 3 → ℤ) (hx : x ∈ S) :
      0 < pairingDivisor L.toAddSubgroup x ∧ pairingDivisor L.toAddSubgroup x ∣ E :=
    pairingDivisor_pos_and_dvd L.toAddSubgroup x (z x) (hz x hx) E hE hcontain
  have hg : ∀ x ∈ S, 0 < g x := by
    intro x hx
    dsimp [g]
    exact_mod_cast (hgdata x hx).1
  have hg3 : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2 := by
    intro x hx
    have hle : g x ≤ (E : ℝ) := by
      dsimp [g]
      exact_mod_cast Nat.le_of_dvd hE (hgdata x hx).2
    exact (pow_le_pow_left₀ (hg x hx).le hle 3).trans hEbound
  have hcov : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x := by
    intro x hx
    have hc := ZeroAffineShell.canonical_pairing_covolume x (hprimitive x hx)
      L E hE hcontain
    rw [hindex] at hc
    exact hc
  have hrow : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, A k ∈ integerPlaneIn x L := by
    intro x hx A hA k
    refine ⟨(hF x hx A hA).2 k, ?_⟩
    change x ⬝ᵥ A k = 0
    rw [dotProduct_comm]
    exact congrFun (hF x hx A hA).1 k
  have hnorm : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, ‖castVec (A k)‖ ≤ 4 * N := by
    intro x hx A hA k
    exact PlaneRowTransport.norm_rows_le_four_mul x
      ⟨A, (hF x hx A hA).1⟩ k hN (hcoord x hx A hA k)
  have hpair : ∀ x ∈ S, ∀ A ∈ F x, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (A k), castVec (A l)] := by
    intro x hx A hA
    obtain ⟨s, t, hs, ht, hne⟩ := hproj x hx A hA
    obtain ⟨k, _, hk⟩ := PlaneRowTransport.exists_minor_of_projected_columns_ne
      A s t hs ht hne
    refine ⟨k, 2, PlaneRowTransport.linearIndependent_of_minor_ne_zero
      (castVec (A k)) (castVec (A 2)) s t ?_⟩
    simp only [castVec_apply]
    exact_mod_cast hk
  have hb := ZeroEqualAdditional.weighted_matrix_shell_bound q L (E : ℤ)
    (by simpa using hEq) (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
    i j hij S z hz hspan F W R (4 * N) I h W₀ hR (by positivity) hI hW₀
    g hshell hg hg3 hcov hrow hequal hnorm hpair hW
  calc
    _ ≤ 125 * W₀ * (9 * Real.pi) ^ 3 * (4 * N) ^ 6 * h ^ 2 /
        ((q : ℝ) ^ 3 * I ^ 2) := hb
    _ = _ := by ring

end Problem355.RowLatticeEqualShell

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZeroThreeCasePartition ===
section

namespace OAI


noncomputable section
namespace Problem355.ZeroThreeCasePartition

open scoped BigOperators
open PlaneFunctional

variable {K V : Type*} [Field K]

theorem eq_zero_of_parallel_differences (x : Fin 3 → K)
    (h01 : ∃ a : K, x = a • coordinateDifference (0 : Fin 3) 1)
    (h02 : ∃ a : K, x = a • coordinateDifference (0 : Fin 3) 2) : x = 0 := by
  obtain ⟨a, ha⟩ := h01
  obtain ⟨b, hb⟩ := h02
  have h1 := congrFun (ha.symm.trans hb) 1
  have ha0 : a = 0 := by
    simpa [coordinateDifference, Pi.smul_apply] using h1
  simpa [ha0] using ha

theorem exists_nonspecial_pair (x : Fin 3 → K) (hx : x ≠ 0) :
    ∃ i j : Fin 3, i < j ∧ ¬ ∃ a : K, x = a • coordinateDifference i j := by
  classical
  by_cases h01 : ∃ a : K, x = a • coordinateDifference (0 : Fin 3) 1
  · refine ⟨0, 2, by decide, ?_⟩
    intro h02
    exact hx (eq_zero_of_parallel_differences x h01 h02)
  · exact ⟨0, 1, by decide, h01⟩

def Additional (x : Fin 3 → K) (p : Fin 3 → V) (i j : Fin 3) : Prop :=
  i < j ∧ p i = p j ∧ ¬ ∃ a : K, x = a • coordinateDifference i j

def SpecialDistinct (x : Fin 3 → K) (p : Fin 3 → V) (i j : Fin 3) : Prop :=
  i < j ∧ p i = p j ∧ (∃ a : K, x = a • coordinateDifference i j) ∧
    ∃ u v : Fin 3, p u ≠ p v

theorem additional_of_all_equal (x : Fin 3 → K) (hx : x ≠ 0)
    (p : Fin 3 → V) (hp : ∀ i j, p i = p j) :
    ∃ i j : Fin 3, Additional x p i j := by
  obtain ⟨i, j, hij, hn⟩ := exists_nonspecial_pair x hx
  exact ⟨i, j, hij, hp i j, hn⟩

theorem repeated_pair_cover (x : Fin 3 → K) (hx : x ≠ 0) (p : Fin 3 → V)
    (hp : ∃ i j : Fin 3, i ≠ j ∧ p i = p j) :
    (∃ i j : Fin 3, Additional x p i j) ∨
      ∃ i j : Fin 3, SpecialDistinct x p i j := by
  classical
  by_cases hadd : ∃ i j : Fin 3, Additional x p i j
  · exact Or.inl hadd
  right
  obtain ⟨i, j, hij, heq⟩ := hp
  have hordered : ∃ i j : Fin 3, i < j ∧ p i = p j := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hordered
  have hspecial : ∃ a : K, x = a • coordinateDifference i j := by
    by_contra hn
    exact hadd ⟨i, j, hij, heq, hn⟩
  refine ⟨i, j, hij, heq, hspecial, ?_⟩
  by_contra hn
  have hall : ∀ u v : Fin 3, p u = p v := by
    intro u v
    by_contra huv
    exact hn ⟨u, v, huv⟩
  exact hadd (additional_of_all_equal x hx p hall)

theorem support_cover [AddCommGroup V] [Module K V]
    (x : Fin 3 → K) (hx : x ≠ 0) (p : Fin 3 → V)
    (hp : AffineIndependent K p ∨ ∃ i j : Fin 3, i ≠ j ∧ p i = p j) :
    AffineIndependent K p ∨ (∃ i j : Fin 3, Additional x p i j) ∨
      ∃ i j : Fin 3, SpecialDistinct x p i j := by
  rcases hp with hp | hp
  · exact Or.inl hp
  · exact Or.inr (repeated_pair_cover x hx p hp)

end Problem355.ZeroThreeCasePartition

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZeroDeterminantCount ===
section

namespace OAI


noncomputable section

namespace Problem355.ZeroDeterminantCount

open Matrix PrimitiveNormal
open scoped Matrix BigOperators
open scoped Classical

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ
abbrev IntVector := Fin 3 → ℤ

structure RowData where
  B : ℕ
  b : ℕ
  e : ℕ
  k : ℕ
  prime : B.Prime
  e_le_k : e ≤ k
  L : Submodule ℤ IntVector
  C : IntMatrix
  P : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ
  Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ
  diagonal : C.map (Int.castRingHom (ZMod (B ^ k))) =
    (P : Matrix _ _ _) * Matrix.diagonal
      ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
      (Q : Matrix _ _ _)
  contains : ∀ v : IntVector, (B ^ e) • v ∈ L
  rows : ∀ i, C i ∈ L
  index_eq : L.toAddSubgroup.index = B ^ (b + e)

def RowData.h (D : RowData) : ℝ := (D.B : ℝ) ^ D.k
def RowData.I (D : RowData) : ℕ := D.B ^ (D.b + D.e)
def RowData.E (D : RowData) : ℕ := D.B ^ D.e

lemma RowData.h_one (D : RowData) : 1 ≤ D.h := one_le_pow₀ (by exact_mod_cast D.prime.one_le)
lemma RowData.I_pos (D : RowData) : 0 < D.I := pow_pos D.prime.pos _
lemma RowData.E_pos (D : RowData) : 0 < D.E := pow_pos D.prime.pos _
lemma RowData.cube (D : RowData) : (D.E : ℝ) ^ 3 ≤ (D.I : ℝ) * D.h ^ 2 := by
  simpa only [RowData.E, RowData.I, RowData.h, Nat.cast_pow] using
    MatrixSpecialRankTwo.prime_power_cube_bound D.B D.b D.e D.k D.prime.one_le D.e_le_k

def planeConstant : ℝ := (144 * Real.pi) ^ 3
lemma planeConstant_nonneg : 0 ≤ planeConstant := by unfold planeConstant; positivity

theorem affine_shell_le (D : RowData) (q R : ℕ)
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca : ℝ) (hN : 0 ≤ N) (hCa : 0 ≤ Ca)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col → W A ≤ Ca)
    (hexclude : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col), W A) ≤
      1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2 := by
  classical
  let F' := fun x => (F x).filter (fun A =>
    AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col)
  have hb := MatrixAffineShell.weighted_matrix_shell_le_of_short_exclusion
    T D.L D.C D.B R D.b D.e D.k D.prime hR D.e_le_k D.P D.Q D.diagonal
    hnorm hprimitive D.contains D.rows F'
    (fun x A hA => hF x A (Finset.mem_filter.mp hA).1)
    (fun _ A => W A) N Ca hN hCa
    (fun x hx A hA => hweight x hx A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2)
    (fun x hx A hA => hcoord x hx A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hproj x hx A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA hw => hexclude x hx A (Finset.mem_filter.mp hA).1
      (Finset.mem_filter.mp hA).2 hw) D.index_eq
  convert hb using 1 ; simp only [RowData.I, Nat.cast_pow, planeConstant] ; ring

theorem additional_shell_le (D : RowData) (q : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (i j : Fin 3) (hij : i ≠ j) (T : Finset IntVector)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hspan : ∀ x ∈ T, ¬ ∃ a : ZMod q, (fun s => (x s : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x ∈ T, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (R N Cg : ℝ) (hR : 1 ≤ R)
    (hN : 0 ≤ N) (hCg : 0 ≤ Cg)
    (hnorm : ∀ x ∈ T, R ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ 2 * R)
    (hequal : ∀ x ∈ T, ∀ A ∈ F x, ∀ s, (A s i : ZMod q) = (A s j : ZMod q))
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hI : (0 : ℝ) < D.I := by exact_mod_cast D.I_pos
  have hb := RowLatticeEqualShell.weighted_matrix_shell_bound q D.L D.E D.E_pos
    hEq D.contains i j hij T hprimitive hspan F hF W R N D.I D.h
    (Cg * (q : ℝ) ^ 2 * D.h ^ 24) hR hN hI (by positivity)
    (by rw [D.index_eq]; rfl) D.cube hnorm hequal hcoord hproj hweight
  have hratio : D.h ^ 26 / (q : ℝ) ≤ 1 := (div_le_one hq).mpr hparam
  calc
    _ ≤ 125 * (144 * Real.pi) ^ 3 * (Cg * (q : ℝ) ^ 2 * D.h ^ 24) *
        N ^ 6 * D.h ^ 2 / ((q : ℝ) ^ 3 * (D.I : ℝ) ^ 2) := hb
    _ = (125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) *
        (D.h ^ 26 / (q : ℝ)) := by
      unfold planeConstant
      field_simp
    _ ≤ (125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by unfold planeConstant; positivity)
    _ = _ := mul_one _

theorem special_shell_le (D : RowData) (q R : ℕ) (hq : 0 < q) (hR : 0 < R)
    (T : Finset IntVector) (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hnonzero : ∀ x ∈ T, x k ≠ 0)
    (hline : ∀ x ∈ T, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Cd : ℝ) (hN : 0 ≤ N) (hCd : 0 ≤ Cd)
    (hparam : D.h ^ 14 ≤ (q : ℝ))
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cd * (q : ℝ) * D.h ^ 12) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2 := by
  exact MatrixSpecialRankTwo.weighted_matrix_shell_le T D.L D.E D.I R q
    D.E_pos D.I_pos hR hq hprimitive D.contains D.index_eq hnorm
    i j k hki hkj hnonzero hline F hF (fun _ A => W A) N D.h Cd hN hCd
    hparam D.cube hweight hcoord hproj

end Problem355.ZeroDeterminantCount

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZeroCombinedShell ===
section

namespace OAI


noncomputable section

namespace Problem355.ZeroDeterminantCount

open Matrix PrimitiveNormal WeightedZeroPartition AuxiliaryThreeCase
open scoped BigOperators Matrix
open scoped Classical

private lemma sum_filter_normal {α β : Type*} (T : Finset β)
    (F : β → Finset α) (W : α → ℝ) (P : β → Prop) (Q : β → α → Prop) :
    (∑ x ∈ T, ∑ a ∈ (F x).filter (fun a => Q x a ∧ P x), W a) =
      ∑ x ∈ T.filter P, ∑ a ∈ (F x).filter (Q x), W a := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hp : P x <;> simp [hp]

private theorem additional_case_bound (D : RowData) (q R : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (_ : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (_ : 0 ≤ Ca) (hCg : 0 ≤ Cg) (_ : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖)
    (hwall : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12) (p : Fin 3) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A) ≤
    125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2 := by
  let T' := T.filter (fun x => ¬ ExceptionalVector (fun i => (x i : ZMod q)) p)
  let F' := fun x => (F x).filter (fun A => EqualPair (residueColumns q A) p)
  have hij : (columnPair p).1 ≠ (columnPair p).2 := by
    fin_cases p <;> decide
  have hspan : ∀ x ∈ T', ¬ ∃ a : ZMod q,
      (fun s => (x s : ZMod q)) =
        a • PlaneFunctional.coordinateDifference (columnPair p).1 (columnPair p).2 := by
    intro x hx he
    apply (Finset.mem_filter.mp hx).2
    obtain ⟨a, ha⟩ := he
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a, ?_⟩
    rw [ha]
    congr 1
    ext t
    simp only [PlaneFunctional.coordinateDifference, Pi.single_apply, Pi.sub_apply]
    split_ifs <;> rfl
  have hb := additional_shell_le D q hEq hparam (columnPair p).1 (columnPair p).2
    hij T' (fun x hx => hprimitive x (Finset.mem_filter.mp hx).1) hspan F'
    (fun x hx A hA => hF x A (Finset.mem_filter.mp hA).1) W (R : ℝ) N Cg
    (by exact_mod_cast hR) hN hCg
    (fun x hx => ⟨(hnorm x (Finset.mem_filter.mp hx).1).1,
      (hnorm x (Finset.mem_filter.mp hx).1).2.le⟩)
    (fun x hx A hA s => congrFun (Finset.mem_filter.mp hA).2 s)
    (fun x hx A hA => hcoord x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hproj x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hwall x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
  calc
    _ = ∑ x ∈ T', ∑ A ∈ F' x, W A := by
      simp only [T', F', Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hp : ExceptionalVector (fun i => (x i : ZMod q)) p
      · simp [hp]
      · simp [hp]
    _ ≤ _ := hb

private theorem special_case_bound (D : RowData) (q R : ℕ) [Fact q.Prime]
    (_ : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnonzero : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (_ : 0 ≤ Ca) (_ : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (hwdist : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12) (p : Fin 3) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) ≤
    512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2 := by
  let T' := T.filter (fun x => ExceptionalVector (fun i => (x i : ZMod q)) p)
  let F' := fun x => (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
    ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j)
  let l : Fin 3 := ![2, 1, 0] p
  have hli : l ≠ (columnPair p).1 := by fin_cases p <;> decide
  have hlj : l ≠ (columnPair p).2 := by fin_cases p <;> decide
  have h14 : D.h ^ 14 ≤ (q : ℝ) :=
    (pow_le_pow_right₀ D.h_one (by norm_num : 14 ≤ 26)).trans hparam
  have hb := special_shell_le D q R (Fact.out : q.Prime).pos hR T'
    (fun x hx => hprimitive x (Finset.mem_filter.mp hx).1)
    (fun x hx => hnorm x (Finset.mem_filter.mp hx).1)
    (columnPair p).1 (columnPair p).2 l hli hlj
    (fun x hx => hnonzero x (Finset.mem_filter.mp hx).1 l)
    (fun x hx => (Finset.mem_filter.mp hx).2) F'
    (fun x A hA => hF x A (Finset.mem_filter.mp hA).1) W N Cd hN hCd h14
    (fun x hx A hA => hcoord x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hproj x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hwdist x (Finset.mem_filter.mp hx).1 A
      (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2.2)
  have heq : (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) =
      ∑ x ∈ T', ∑ A ∈ F' x, W A := by
    simp only [T', F', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hp : ExceptionalVector (fun i => (x i : ZMod q)) p
    · simp [hp]
    · simp [hp]
  rw [heq]
  exact hb

private theorem combine_case_bounds (D : RowData) (q : ℕ) [Fact q.Prime]
    (T : Finset IntVector) (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (F : IntVector → Finset IntMatrix) (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hW : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (hcap : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (haff : (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => AffineIndependent (ZMod q)
      (A.map (Int.castRingHom (ZMod q))).col), W A) ≤
      1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2)
    (hadd : ∀ p : Fin 3,
      (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
        ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A) ≤
      125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2)
    (hspecial : ∀ p : Fin 3,
      (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) ≤
      512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant * N ^ 6 /
        (D.I : ℝ) ^ 2 := by
  let faff := fun x => ∑ A ∈ (F x).filter
    (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A
  let fadd := fun p x => ∑ A ∈ (F x).filter (fun A =>
    EqualPair (residueColumns q A) p ∧
      ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A
  let fspecial := fun p x => ∑ A ∈ (F x).filter (fun A =>
    EqualPair (residueColumns q A) p ∧
      ExceptionalVector (fun i => (x i : ZMod q)) p ∧
      ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A
  have hpoint (x : IntVector) (hx : x ∈ T) :
      (∑ A ∈ F x, W A) ≤ faff x + ∑ p : Fin 3, (fadd p x + fspecial p x) := by
    have hh := matrix_sum_le_three_case_sums q x (hprimitive x hx) (F x) W
      (hW x hx) (hcap x hx)
    simpa only [faff, fadd, fspecial, exceptionalVector_reduction] using hh
  have haff' : (∑ x ∈ T, faff x) ≤
      1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2 := by
    calc
      _ = ∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => AffineIndependent (ZMod q)
          (A.map (Int.castRingHom (ZMod q))).col), W A := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr
        · apply Finset.filter_congr
          intro A hA
          rfl
        · intro A hA
          rfl
      _ ≤ _ := haff
  calc
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
        ∑ x ∈ T, (faff x + ∑ p : Fin 3, (fadd p x + fspecial p x)) :=
      Finset.sum_le_sum hpoint
    _ = (∑ x ∈ T, faff x) + ∑ p : Fin 3,
        ((∑ x ∈ T, fadd p x) + (∑ x ∈ T, fspecial p x)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ (1024 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2) +
        ∑ _p : Fin 3, ((125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) +
          (512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2)) := by
      apply add_le_add haff'
      exact Finset.sum_le_sum fun p _ => add_le_add (hadd p) (hspecial p)
    _ = _ := by simp; ring

theorem combined_shell_le (D : RowData) (q R : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (hparam : D.h ^ 26 ≤ (q : ℝ))
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnonzero : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (hCa : 0 ≤ Ca) (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hW : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (hcap : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (hwaff : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (hexclude : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖)
    (hwall : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (hwdist : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant * N ^ 6 /
        (D.I : ℝ) ^ 2 := by
  have haff := affine_shell_le D q R T hR hprimitive hnorm F hF W N Ca hN hCa
    hcoord hproj hwaff hexclude
  have hadd := additional_case_bound D q R hEq hparam T hR hprimitive hnonzero hnorm F hF W N Ca Cg Cd hN hCa hCg hCd hcoord hproj hW hcap hwaff hexclude hwall hwdist
  have hspecial := special_case_bound D q R hEq hparam T hR hprimitive hnonzero hnorm F hF W N Ca Cg Cd hN hCa hCg hCd hcoord hproj hW hcap hwaff hexclude hwall hwdist
  exact combine_case_bounds D q T hprimitive F W N Ca Cg Cd hW hcap haff hadd hspecial

end Problem355.ZeroDeterminantCount

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AnisotropicDyadic ===
section

namespace OAI


noncomputable section

open scoped BigOperators

namespace Problem355.Anisotropic

theorem card_dyadic_indices_le (S : Finset ℕ) {R : ℝ} (hR : 1 ≤ R)
    (hS : ∀ i ∈ S, (2 : ℝ) ^ i ≤ R) :
    (S.card : ℝ) ≤ Real.log (2 * R) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hquot : 0 ≤ Real.log R / Real.log 2 := div_nonneg hlogR hlog2.le
  have hi (i : ℕ) (hi : i ∈ S) : i ≤ ⌊Real.log R / Real.log 2⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ hlog2).mpr
    calc
      (i : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ i) := (Real.log_pow 2 i).symm
      _ ≤ Real.log R := Real.log_le_log (by positivity) (hS i hi)
  have hs : S ⊆ Finset.range (⌊Real.log R / Real.log 2⌋₊ + 1) := by
    intro i hmem
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hi i hmem))
  have hc : (S.card : ℝ) ≤ (⌊Real.log R / Real.log 2⌋₊ : ℝ) + 1 := by
    exact_mod_cast (show S.card ≤ ⌊Real.log R / Real.log 2⌋₊ + 1 by
      simpa using Finset.card_le_card hs)
  calc
    (S.card : ℝ) ≤ (⌊Real.log R / Real.log 2⌋₊ : ℝ) + 1 := hc
    _ ≤ Real.log R / Real.log 2 + 1 := by
      linarith [Nat.floor_le hquot]
    _ = Real.log (2 * R) / Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by linarith : R ≠ 0)]
      field_simp
      ring

theorem card_dyadic_pairs_le (S : Finset (ℕ × ℕ)) {R T : ℝ}
    (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, (2 : ℝ) ^ p.1 ≤ R ∧ (2 : ℝ) ^ p.2 ≤ T) :
    (S.card : ℝ) ≤
      (Real.log (2 * R) / Real.log 2) * (Real.log (2 * T) / Real.log 2) := by
  have hfst : ∀ i ∈ S.image Prod.fst, (2 : ℝ) ^ i ≤ R := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact (hS p hp).1
  have hsnd : ∀ i ∈ S.image Prod.snd, (2 : ℝ) ^ i ≤ T := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact (hS p hp).2
  have hsub : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := by
    intro p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hc : (S.card : ℝ) ≤
      ((S.image Prod.fst).card : ℝ) * ((S.image Prod.snd).card : ℝ) := by
    exact_mod_cast (show S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card by
      simpa using Finset.card_le_card hsub)
  exact hc.trans (mul_le_mul (card_dyadic_indices_le _ hR hfst)
    (card_dyadic_indices_le _ hT hsnd) (by positivity)
    ((Nat.cast_nonneg _).trans (card_dyadic_indices_le _ hR hfst)))

theorem sum_le_of_dyadic_fibers {α : Type*} [DecidableEq α]
    (S : Finset α) (index : α → ℕ × ℕ) (weight : α → ℝ)
    {R T A : ℝ} (hR : 1 ≤ R) (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hindex : ∀ x ∈ S, (2 : ℝ) ^ (index x).1 ≤ R ∧
      (2 : ℝ) ^ (index x).2 ≤ T)
    (hgroup : ∀ p ∈ S.image index,
      ∑ x ∈ S with index x = p, weight x ≤ A) :
    ∑ x ∈ S, weight x ≤
      A * (Real.log (2 * R) / Real.log 2) * (Real.log (2 * T) / Real.log 2) := by
  have hscales : ∀ p ∈ S.image index,
      (2 : ℝ) ^ p.1 ≤ R ∧ (2 : ℝ) ^ p.2 ≤ T := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hindex x hx
  calc
    ∑ x ∈ S, weight x = ∑ p ∈ S.image index,
        ∑ x ∈ S with index x = p, weight x := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun x hx => Finset.mem_image_of_mem index hx) weight
    _ ≤ ∑ _p ∈ S.image index, A := Finset.sum_le_sum hgroup
    _ = A * ((S.image index).card : ℝ) := by simp [mul_comm]
    _ ≤ A * ((Real.log (2 * R) / Real.log 2) *
        (Real.log (2 * T) / Real.log 2)) :=
      mul_le_mul_of_nonneg_left (card_dyadic_pairs_le _ hR hT hscales) hA
    _ = _ := by ring

theorem thin_group_numeric {U Z R₁ R₂ R₃ C : ℝ}
    (hU : 0 < U) (hZ : 0 < Z) (hR : 0 ≤ R₃) (hUR : U ≤ R₃)
    (hC : 0 ≤ C) :
    C * U ^ 4 * Z ^ 2 * (R₁ ^ 2 / (U * Z)) *
        (R₂ ^ 2 / (U * Z)) * (R₃ / U) ≤ C * (R₁ * R₂ * R₃) ^ 2 := by
  have heq : C * U ^ 4 * Z ^ 2 * (R₁ ^ 2 / (U * Z)) *
      (R₂ ^ 2 / (U * Z)) * (R₃ / U) = C * R₁ ^ 2 * R₂ ^ 2 * R₃ * U := by
    field_simp
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hUR
    (show 0 ≤ C * R₁ ^ 2 * R₂ ^ 2 * R₃ by positivity)
  nlinarith

theorem thin_normal_group_numeric {U Y R₁ R₂ R₃ C : ℝ}
    (hU : 0 < U) (hY : 0 < Y) (hR : 0 ≤ R₃) (hUR : U ≤ R₃)
    (hC : 0 ≤ C) :
    C * U ^ 2 * Y ^ 2 * (R₁ ^ 2 / Y) *
        (R₂ ^ 2 / Y) * (R₃ / U) ≤ C * (R₁ * R₂ * R₃) ^ 2 := by
  have heq : C * U ^ 2 * Y ^ 2 * (R₁ ^ 2 / Y) *
      (R₂ ^ 2 / Y) * (R₃ / U) = C * R₁ ^ 2 * R₂ ^ 2 * R₃ * U := by
    field_simp
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hUR
    (show 0 ≤ C * R₁ ^ 2 * R₂ ^ 2 * R₃ by positivity)
  nlinarith

theorem dyadic_log_product_le {R₁ R₂ R₃ : ℝ}
    (h₂ : 1 ≤ R₂) (h₃ : 1 ≤ R₃) (h₂₁ : R₂ ≤ R₁) (h₃₁ : R₃ ≤ R₁) :
    (Real.log (2 * R₃) / Real.log 2) *
      (Real.log (2 * (R₂ * R₃)) / Real.log 2) ≤
        2 * (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
  have h₁ : 1 ≤ R₁ := h₂.trans h₂₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ Real.log (2 * R₁) / Real.log 2 := by
    apply div_nonneg _ hlog2.le
    exact Real.log_nonneg (by linarith)
  have hleft : Real.log (2 * R₃) / Real.log 2 ≤
      Real.log (2 * R₁) / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hlog2.le
    exact Real.log_le_log (by linarith) (by linarith)
  have hmul : R₂ * R₃ ≤ R₁ * R₁ :=
    mul_le_mul h₂₁ h₃₁ (by linarith) (by linarith)
  have hright : Real.log (2 * (R₂ * R₃)) / Real.log 2 ≤
      2 * (Real.log (2 * R₁) / Real.log 2) := by
    have hp : 0 < 2 * (R₂ * R₃) := by positivity
    have hr : Real.log (2 * (R₂ * R₃)) ≤ 2 * Real.log (2 * R₁) := by
      calc
        Real.log (2 * (R₂ * R₃)) ≤ Real.log ((2 * R₁) ^ 2) :=
          Real.log_le_log hp (by nlinarith [sq_nonneg R₁])
        _ = _ := by rw [Real.log_pow]; norm_num
    have := div_le_div_of_nonneg_right hr hlog2.le
    simpa [mul_div_assoc] using this
  have hright0 : 0 ≤ Real.log (2 * (R₂ * R₃)) / Real.log 2 := by
    apply div_nonneg _ hlog2.le
    apply Real.log_nonneg
    nlinarith
  have hprod := mul_le_mul hleft hright hright0 hL
  nlinarith

theorem sum_le_of_dyadic_shell_estimates {α : Type*} [DecidableEq α]
    (S : Finset α) (u v weight : α → ℝ) {R T A : ℝ}
    (hR : 1 ≤ R) (hT : 1 ≤ T) (hA : 0 ≤ A)
    (hweight : ∀ x ∈ S, 0 ≤ weight x)
    (hvalue : ∀ x ∈ S, 1 ≤ u x ∧ u x ≤ R ∧ 1 ≤ v x ∧ v x ≤ T)
    (hshell : ∀ i j : ℕ,
      ∑ x ∈ S with ((2 : ℝ) ^ i ≤ u x ∧ u x < 2 ^ (i + 1) ∧
        (2 : ℝ) ^ j ≤ v x ∧ v x < 2 ^ (j + 1)), weight x ≤ A) :
    ∑ x ∈ S, weight x ≤
      A * (Real.log (2 * R) / Real.log 2) * (Real.log (2 * T) / Real.log 2) := by
  classical
  have hex : ∀ x : α, ∃ p : ℕ × ℕ, x ∈ S →
      (2 : ℝ) ^ p.1 ≤ u x ∧ u x < 2 ^ (p.1 + 1) ∧
      (2 : ℝ) ^ p.2 ≤ v x ∧ v x < 2 ^ (p.2 + 1) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near (hvalue x hx).1 (by norm_num : (1 : ℝ) < 2)
      obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (hvalue x hx).2.2.1 (by norm_num : (1 : ℝ) < 2)
      exact ⟨(i,j), fun _ => ⟨hi, hi', hj, hj'⟩⟩
    · exact ⟨(0,0), fun h => (hx h).elim⟩
  choose index hindex using hex
  apply sum_le_of_dyadic_fibers S index weight hR hT hA
  · intro x hx
    exact ⟨(hindex x hx).1.trans (hvalue x hx).2.1,
      (hindex x hx).2.2.1.trans (hvalue x hx).2.2.2⟩
  · intro p hp
    have hsub : (S.filter fun x => index x = p) ⊆
        (S.filter fun x => (2 : ℝ) ^ p.1 ≤ u x ∧ u x < 2 ^ (p.1 + 1) ∧
          (2 : ℝ) ^ p.2 ≤ v x ∧ v x < 2 ^ (p.2 + 1)) := by
      intro x hx
      obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨hxS, ?_⟩
      simpa [hxp] using hindex x hxS
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x hx _ => hweight x (Finset.mem_filter.mp hx).1)).trans (hshell p.1 p.2)

theorem sum_le_of_single_dyadic_shell_estimates {α : Type*} [DecidableEq α]
    (S : Finset α) (u weight : α → ℝ) {R A : ℝ}
    (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hweight : ∀ x ∈ S, 0 ≤ weight x)
    (hvalue : ∀ x ∈ S, 1 ≤ u x ∧ u x ≤ R)
    (hshell : ∀ i : ℕ,
      ∑ x ∈ S with ((2 : ℝ) ^ i ≤ u x ∧ u x < 2 ^ (i + 1)), weight x ≤ A) :
    ∑ x ∈ S, weight x ≤ A * (Real.log (2 * R) / Real.log 2) := by
  have h := sum_le_of_dyadic_shell_estimates S u (fun _ => 1) weight
    hR (by norm_num : (1 : ℝ) ≤ 1) hA hweight
    (fun x hx => ⟨(hvalue x hx).1, (hvalue x hx).2, le_rfl, le_rfl⟩)
  have hs : ∀ i j : ℕ,
      ∑ x ∈ S with ((2 : ℝ) ^ i ≤ u x ∧ u x < 2 ^ (i + 1) ∧
        (2 : ℝ) ^ j ≤ 1 ∧ (1 : ℝ) < 2 ^ (j + 1)), weight x ≤ A := by
    intro i j
    apply le_trans _ (hshell i)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨hxS, hx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2.1⟩
    · intro x hx _
      exact hweight x (Finset.mem_filter.mp hx).1
  simpa [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))] using h hs

end Problem355.Anisotropic

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.WeightedNormalReduction ===
section

namespace OAI


namespace Problem355.PrimitiveNormal

open Matrix
open scoped Matrix BigOperators

noncomputable def normalBox (X : ℤ) : Finset Vector := by
  classical
  exact (Finset.Icc (fun _ => -(2 * X ^ 2)) (fun _ => 2 * X ^ 2)).filter
    (fun w => IsPrimitive w ∧ ∀ i, w i ≠ 0)

lemma mem_normalBox (X : ℤ) (w : Vector) : w ∈ normalBox X ↔
    IsPrimitive w ∧ (∀ i, w i ≠ 0) ∧ (∀ i, |w i| ≤ 2 * X ^ 2) := by
  simp only [normalBox, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp, hn⟩
    exact ⟨hp, hn, fun i => abs_le.mpr ⟨hlo i, hhi i⟩⟩
  · rintro ⟨hp, hn, hb⟩
    exact ⟨⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩, hp, hn⟩

lemma normalBox_norm_bounds {X : ℤ} {w : Vector} (hw : w ∈ normalBox X) :
    1 ≤ ‖toEuclidean w‖ ∧ ‖toEuclidean w‖ ≤ 6 * (X : ℝ) ^ 2 := by
  obtain ⟨hp, _, hb⟩ := (mem_normalBox X w).mp hw
  refine ⟨one_le_norm_of_ne_zero w hp.ne_zero, ?_⟩
  have h := norm_le_three_mul_of_coordinate_bound w (2 * (X : ℝ) ^ 2)
    (by positivity) (fun i => by exact_mod_cast hb i)
  nlinarith

lemma exists_normalBox_kernel (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0) (hheight : ∀ i, A 2 i ≠ 0)
    (hproj : ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w ∈ normalBox X, A *ᵥ w = 0 := by
  obtain ⟨w, hp, hk, hn, hb⟩ :=
    exists_primitive_right_null_of_projections A hdet hheight hproj X hX hbound
  exact ⟨w, (mem_normalBox X w).mpr ⟨hp, hn, hb⟩, hk⟩

theorem weighted_count_le_sum_normal_fibers
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X) :
    (∑ A ∈ S, W A) ≤
      ∑ w ∈ normalBox X, ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A := by
  classical
  calc
    (∑ A ∈ S, W A) ≤ ∑ A ∈ S, ∑ w ∈ normalBox X,
        if A *ᵥ w = 0 then W A else 0 := by
      apply Finset.sum_le_sum
      intro A hA
      obtain ⟨w, hw, hk⟩ := exists_normalBox_kernel A (hdet A hA) (hheight A hA)
        (hproj A hA) X hX (hbound A hA)
      have hs := Finset.single_le_sum (s := normalBox X)
        (f := fun w => if A *ᵥ w = 0 then W A else 0)
        (fun x hx => by split_ifs <;> first | exact hW A hA | rfl) hw
      simpa [hk] using hs
    _ = ∑ w ∈ normalBox X, ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.sum_filter]

end Problem355.PrimitiveNormal

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZeroNormalDyadic ===
section

namespace OAI


namespace Problem355.PrimitiveNormal

open Matrix
open scoped Matrix BigOperators

theorem weighted_count_le_of_normal_shell_bound
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 1 ≤ X) (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X)
    {K : ℝ} (hK : 0 ≤ K)
    (hshell : ∀ i : ℕ,
      ∑ w ∈ (normalBox X).filter (fun w =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean w‖ ∧ ‖toEuclidean w‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A ≤ K) :
    ∑ A ∈ S, W A ≤ K * (Real.log (12 * (X : ℝ) ^ 2) / Real.log 2) := by
  classical
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hR : (1 : ℝ) ≤ 6 * (X : ℝ) ^ 2 := by nlinarith
  have hagg := Anisotropic.sum_le_of_single_dyadic_shell_estimates
    (normalBox X) (fun w => ‖toEuclidean w‖)
    (fun w => ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A)
    hR hK
    (fun w _ => Finset.sum_nonneg (fun A hA => hW A (Finset.mem_filter.mp hA).1))
    (fun w hw => normalBox_norm_bounds hw) hshell
  have hcover := weighted_count_le_sum_normal_fibers S W hW hdet hheight hproj
    X (by omega) hbound
  simpa only [show (2 : ℝ) * (6 * (X : ℝ) ^ 2) = 12 * (X : ℝ) ^ 2 by ring] using
    hcover.trans hagg

lemma normal_range_log_le {X : ℝ} (hX : 1 ≤ X) :
    Real.log (12 * X ^ 2) / Real.log 2 ≤
      4 * (Real.log (2 * X) / Real.log 2) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpos : 0 < 12 * X ^ 2 := by positivity
  have hsq : 1 ≤ X ^ 2 := by nlinarith
  have hfour : 12 * X ^ 2 ≤ (2 * X) ^ 4 := by
    nlinarith [sq_nonneg (X ^ 2 - 1)]
  have hlog := Real.log_le_log hpos hfour
  rw [Real.log_pow] at hlog
  have hquot := div_le_div_of_nonneg_right hlog hlog2.le
  simpa [mul_div_assoc] using hquot

theorem weighted_count_le_log_of_normal_shell_bound
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 1 ≤ X) (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X)
    {K : ℝ} (hK : 0 ≤ K)
    (hshell : ∀ i : ℕ,
      ∑ w ∈ (normalBox X).filter (fun w =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean w‖ ∧ ‖toEuclidean w‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A ≤ K) :
    ∑ A ∈ S, W A ≤ 4 * K * (Real.log (2 * (X : ℝ)) / Real.log 2) := by
  have h := weighted_count_le_of_normal_shell_bound S W hW hdet hheight hproj
    X hX hbound hK hshell
  have hxR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hmul := mul_le_mul_of_nonneg_left (normal_range_log_le hxR) hK
  calc
    _ ≤ K * (Real.log (12 * (X : ℝ) ^ 2) / Real.log 2) := h
    _ ≤ K * (4 * (Real.log (2 * (X : ℝ)) / Real.log 2)) := hmul
    _ = _ := by ring

end Problem355.PrimitiveNormal

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZeroGlobalCount ===
section

namespace OAI


noncomputable section
namespace Problem355.ZeroGlobalCount

open Matrix PrimitiveNormal ZeroDeterminantCount
open scoped BigOperators
open scoped Classical

def countConstant (Ca Cg Cd : ℝ) : ℝ :=
  4 * (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant

lemma countConstant_nonneg {Ca Cg Cd : ℝ}
    (ha : 0 ≤ Ca) (hg : 0 ≤ Cg) (hd : 0 ≤ Cd) :
    0 ≤ countConstant Ca Cg Cd := by
  unfold countConstant planeConstant
  positivity

theorem weighted_count_le_log
    (D : RowData) (q N : ℕ) [Fact q.Prime]
    (hN : 1 ≤ N) (hEq : IsUnit (D.E : ZMod q))
    (hparam : D.h ^ 26 ≤ (q : ℝ))
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ)
    (Ca Cg Cd : ℝ) (hCa : 0 ≤ Ca) (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ D.L)
    (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ (2 * N : ℕ))
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, (A.map (Int.castRingHom (ZMod q))).col i ∈ T)
    (haffine : ∀ A ∈ S,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col → W A ≤ Ca)
    (hwide : ∀ A ∈ S, W A ≤ Cg * (q : ℝ) ^ 2 * D.h ^ 24)
    (hdistinct : ∀ A ∈ S,
      (∃ i j : Fin 3, (A.map (Int.castRingHom (ZMod q))).col i ≠
        (A.map (Int.castRingHom (ZMod q))).col j) →
      W A ≤ Cd * (q : ℝ) * D.h ^ 12)
    (hexclude : ∀ A ∈ S, ∀ x : Fin 3 → ℤ, IsPrimitive x → A *ᵥ x = 0 →
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col →
      0 < W A → D.h ^ 2 < ‖toEuclidean x‖) :
    (∑ A ∈ S, W A) ≤ countConstant Ca Cg Cd * (N : ℝ) ^ 6 /
      (D.I : ℝ) ^ 2 * (Real.log (4 * (N : ℝ)) / Real.log 2) := by
  classical
  let K : ℝ := (1024 * Ca + 3 * (125 * Cg + 512 * Cd)) *
    planeConstant * (N : ℝ) ^ 6 / (D.I : ℝ) ^ 2
  have hK : 0 ≤ K := by dsimp [K, planeConstant]; positivity
  have htotal := PrimitiveNormal.weighted_count_le_log_of_normal_shell_bound
    S W hW hdet hheight hproj (2 * N) (by omega)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbound) hK
  have hshell : ∀ i : ℕ,
      ∑ x ∈ (normalBox (2 * N)).filter (fun x =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ x = 0), W A ≤ K := by
    intro i
    let T := (normalBox (2 * N)).filter (fun x =>
      (2 : ℝ) ^ i ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ < 2 ^ (i + 1))
    let F := fun x => S.filter (fun A => A *ᵥ x = 0)
    have hp : ∀ x ∈ T, IsPrimitive x := by
      intro x hx
      exact ((mem_normalBox _ x).mp (Finset.mem_filter.mp hx).1).1
    have hxne : ∀ x ∈ T, ∀ j, x j ≠ 0 := by
      intro x hx
      exact ((mem_normalBox _ x).mp (Finset.mem_filter.mp hx).1).2.1
    have hn : ∀ x ∈ T, ((2 ^ i : ℕ) : ℝ) ≤ ‖toEuclidean x‖ ∧
        ‖toEuclidean x‖ < 2 * ((2 ^ i : ℕ) : ℝ) := by
      intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm] using hh
    have hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ j, A j ∈ D.L := by
      intro x A hA
      exact ⟨(Finset.mem_filter.mp hA).2, hrows A (Finset.mem_filter.mp hA).1⟩
    have hc : ∀ x ∈ T, ∀ A ∈ F x, ∀ j k, |(A j k : ℝ)| ≤ 2 * (N : ℝ) := by
      intro x hx A hA j k
      exact_mod_cast hbound A (Finset.mem_filter.mp hA).1 j k
    have hpr : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
        A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
        PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t := by
      intro x hx A hA
      have ha := (Finset.mem_filter.mp hA).1
      exact ⟨0, 1, hheight A ha 0, hheight A ha 1, hproj A ha 0 1 (by decide)⟩
    exact ZeroDeterminantCount.combined_shell_le D q (2 ^ i) hEq hparam T
      (pow_pos (by decide) _) hp hxne hn F hF W (N : ℝ) Ca Cg Cd
      (Nat.cast_nonneg _) hCa hCg hCd
      hc hpr
      (fun x hx A hA => hW A (Finset.mem_filter.mp hA).1)
      (fun x hx A hA hw => hcap A (Finset.mem_filter.mp hA).1 hw)
      (fun x hx A hA ha => haffine A (Finset.mem_filter.mp hA).1 ha)
      (fun x hx A hA ha hw => hexclude A (Finset.mem_filter.mp hA).1 x
        (hp x hx) (Finset.mem_filter.mp hA).2 ha hw)
      (fun x hx A hA => hwide A (Finset.mem_filter.mp hA).1)
      (fun x hx A hA hne => hdistinct A (Finset.mem_filter.mp hA).1 hne)
  have hb := htotal hshell
  convert hb using 1 ; dsimp [K, countConstant] ; push_cast ; ring_nf

end Problem355.ZeroGlobalCount

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AuxiliaryZeroCount ===
section

namespace OAI


noncomputable section

namespace Problem355.AuxiliaryZeroCount

open Matrix PrimitiveNormal ZeroDeterminantCount LiftingProbability
open scoped BigOperators

def countConstant : ℝ :=
  ZeroGlobalCount.countConstant 8 (2 * 2000 ^ 6) (4 * 2000 ^ 3)

lemma countConstant_nonneg : 0 ≤ countConstant :=
  ZeroGlobalCount.countConstant_nonneg (by norm_num) (by positivity) (by positivity)

theorem weighted_count_le_log
    (D : RowData) (q N : ℕ) [Fact q.Prime]
    (hN : 1 ≤ N) (hEq : IsUnit (D.E : ZMod q))
    (hparam : D.h ^ 26 ≤ (q : ℝ))
    (L : AuxiliarySampling.Law q ((D.B ^ D.k) ^ 2))
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hdet : ∀ A ∈ S, A.det = 0)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ D.L)
    (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ (2 * N : ℕ)) :
    (∑ A ∈ S, auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col) ≤
      countConstant * (N : ℝ) ^ 6 / (D.I : ℝ) ^ 2 *
        (Real.log (4 * (N : ℝ)) / Real.log 2) := by
  apply ZeroGlobalCount.weighted_count_le_log D q N hN hEq hparam S
    (fun A => auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    8 (2 * 2000 ^ 6) (4 * 2000 ^ 3)
    (by norm_num) (by positivity) (by positivity)
    (fun A _ => auxiliaryWeight_nonneg q L.size L.weight L.sets L.weight_nonneg _)
    hdet hrows hheight hproj hbound
  · intro A hA hpositive
    obtain ⟨ω, hω⟩ := L.exists_outcome_of_weight_pos
      (A.map (Int.castRingHom (ZMod q))).col hpositive
    exact ⟨L.sets ω, L.isCap ω, hω⟩
  · intro A hA hAI
    exact L.weight_le_eight _ hAI
  · intro A hA
    simpa only [RowData.h, Nat.cast_pow] using
      L.weight_le_two_main_square (A.map (Int.castRingHom (ZMod q))).col
  · intro A hA hne
    simpa only [RowData.h, Nat.cast_pow] using
      L.weight_le_four_main_square (A.map (Int.castRingHom (ZMod q))).col hne
  · intro A hA x hx hkernel hAI hpositive
    simpa only [RowData.h, Nat.cast_pow] using
      L.kernel_norm_gt_main_square A hpositive hAI hx.ne_zero hkernel

end Problem355.AuxiliaryZeroCount

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.CrossNormal ===
section

namespace OAI


namespace Problem355.CrossNormal

open Matrix
open scoped Matrix
open PrimitiveNormal

lemma toEuclidean_zsmul (g : ℤ) (w : Vector) :
    toEuclidean (g • w) = (g : ℝ) • toEuclidean w := by
  ext i
  simp [PrimitiveNormal.toEuclidean, Pi.smul_apply, smul_eq_mul]

theorem norm_cross_le (u v : Vector) :
    ‖toEuclidean (u ⨯₃ v)‖ ≤ ‖toEuclidean u‖ * ‖toEuclidean v‖ := by
  let d : ℝ := ∑ i : Fin 3, (u i : ℝ) * (v i : ℝ)
  have hlagrange : ‖toEuclidean (u ⨯₃ v)‖ ^ 2 + d ^ 2 =
      ‖toEuclidean u‖ ^ 2 * ‖toEuclidean v‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    simp [PrimitiveNormal.toEuclidean, d, Fin.sum_univ_three, cross_apply]
    ring
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  calc
    ‖toEuclidean (u ⨯₃ v)‖ ^ 2 ≤
        ‖toEuclidean u‖ ^ 2 * ‖toEuclidean v‖ ^ 2 := by nlinarith [sq_nonneg d]
    _ = (‖toEuclidean u‖ * ‖toEuclidean v‖) ^ 2 := by ring

theorem norm_le_of_positive_factor {v w : Vector} {g : ℤ}
    (hg : 0 < g) (hscale : v = g • w) : ‖toEuclidean w‖ ≤ ‖toEuclidean v‖ := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [hscale, toEuclidean_zsmul, norm_smul, Real.norm_eq_abs, abs_of_pos hgR]
  nlinarith [norm_nonneg (toEuclidean w)]

theorem determinant_eq_factor_dot {u v w : Vector} {g : ℤ}
    (hscale : u ⨯₃ v = g • w) (x : Vector) :
    Matrix.det ![x, u, v] = g * (x ⬝ᵥ w) := by
  rw [← triple_product_eq_det, hscale, dotProduct_smul, smul_eq_mul]

theorem determinant_eq_iff_difference_dot_zero {u v w : Vector} {g : ℤ}
    (hg : g ≠ 0) (hscale : u ⨯₃ v = g • w) (x z : Vector) :
    Matrix.det ![x, u, v] = Matrix.det ![z, u, v] ↔ (x - z) ⬝ᵥ w = 0 := by
  rw [determinant_eq_factor_dot hscale, determinant_eq_factor_dot hscale,
    sub_dotProduct, sub_eq_zero]
  constructor
  · exact mul_left_cancel₀ hg
  · intro h
    rw [h]

theorem exists_bounded_primitive_cross_factor (u v : Vector) (huv : u ⨯₃ v ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ ∃ w : Vector, IsPrimitive w ∧ u ⨯₃ v = g • w ∧
      u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0 ∧
      ‖toEuclidean w‖ ≤ ‖toEuclidean u‖ * ‖toEuclidean v‖ ∧
      (∀ x z : Vector, Matrix.det ![x, u, v] = Matrix.det ![z, u, v] ↔
        (x - z) ⬝ᵥ w = 0) := by
  obtain ⟨g, hg, w, hw, hscale⟩ := exists_primitive_factor (u ⨯₃ v) huv
  have horth (x : Vector) (hx : x ⬝ᵥ u ⨯₃ v = 0) : x ⬝ᵥ w = 0 := by
    rw [hscale, dotProduct_smul, smul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left (ne_of_gt hg)
  refine ⟨g, hg, w, hw, hscale, horth u (dot_self_cross u v),
    horth v (dot_cross_self u v), ?_, ?_⟩
  · exact (norm_le_of_positive_factor hg hscale).trans (norm_cross_le u v)
  · exact determinant_eq_iff_difference_dot_zero (ne_of_gt hg) hscale

end Problem355.CrossNormal

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LatticeReciprocal ===
section

namespace OAI


noncomputable section

namespace Problem355.LatticeBox

open Finset

theorem one_le_norm_realVector {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) :
    1 ≤ ‖realVector v‖ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    ext i
    simpa using not_exists.mp h i
  have ha : (1 : ℤ) ≤ |v i| := Int.one_le_abs hi
  have har : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast ha
  exact har.trans (abs_coord_le_norm v i)

theorem reciprocal_cube_shell_le {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, R ≤ ‖realVector v‖ ∧ ‖realVector v‖ ≤ 2 * R) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hcount := card_le_of_norm_bound_twice hR S (fun v hv => (hS v hv).2)
  calc
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ ∑ _v ∈ S, 1 / R ^ 3 := by
      apply Finset.sum_le_sum
      intro v hv
      apply one_div_le_one_div_of_le (pow_pos hRpos 3)
      exact pow_le_pow_left₀ hRpos.le (hS v hv).1 3
    _ = (S.card : ℝ) / R ^ 3 := by simp [div_eq_mul_inv]
    _ ≤ 125 := (div_le_iff₀ (pow_pos hRpos 3)).mpr hcount

theorem reciprocal_cube_sum_lt_pow_le (m : ℕ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, 1 ≤ ‖realVector v‖ ∧ ‖realVector v‖ < (2 : ℝ) ^ m) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (m : ℝ) := by
  induction m generalizing S with
  | zero =>
      have hempty : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have h := hS v hv
        simpa using not_lt_of_ge h.1 h.2
      simp [hempty]
  | succ m ih =>
      let A := S.filter (fun v => ‖realVector v‖ < (2 : ℝ) ^ m)
      let B := S.filter (fun v => ¬ ‖realVector v‖ < (2 : ℝ) ^ m)
      have hA : ∑ v ∈ A, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (m : ℝ) := by
        apply ih
        intro v hv
        exact ⟨(hS v (Finset.mem_filter.mp hv).1).1, (Finset.mem_filter.mp hv).2⟩
      have hB : ∑ v ∈ B, 1 / ‖realVector v‖ ^ 3 ≤ 125 := by
        apply reciprocal_cube_shell_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvS, hvB⟩
        refine ⟨le_of_not_gt hvB, ?_⟩
        have hh := (hS v hvS).2.le
        simpa [pow_succ, mul_comm] using hh
      have hsplit : (∑ v ∈ A, 1 / ‖realVector v‖ ^ 3) +
          (∑ v ∈ B, 1 / ‖realVector v‖ ^ 3) =
          ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 := by
        exact Finset.sum_filter_add_sum_filter_not S _ _
      rw [← hsplit]
      push_cast
      linarith

theorem reciprocal_cube_sum_le_logb {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖realVector v‖ ≤ R) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤
      125 * (Real.logb 2 R + 1) := by
  let m := ⌊Real.logb 2 R⌋₊ + 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hlog : 0 ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR
  have hpow : R < (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    apply (Real.logb_lt_iff_lt_rpow (by norm_num) hRpos).mp
    simpa [m] using Nat.lt_floor_add_one (Real.logb 2 R)
  calc
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (m : ℝ) := by
      apply reciprocal_cube_sum_lt_pow_le
      intro v hv
      exact ⟨one_le_norm_realVector (hS v hv).1, (hS v hv).2.trans_lt hpow⟩
    _ ≤ 125 * (Real.logb 2 R + 1) := by
      have hfloor := Nat.floor_le hlog
      dsimp [m]
      push_cast
      nlinarith

theorem reciprocal_cube_sum_le_log {R : ℝ} (hR : 1 ≤ R)
    (S : Finset (Fin 3 → ℤ))
    (hS : ∀ v ∈ S, v ≠ 0 ∧ ‖realVector v‖ ≤ R) :
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤
      (125 / Real.log 2) * Real.log (2 * R) := by
  calc
    ∑ v ∈ S, 1 / ‖realVector v‖ ^ 3 ≤ 125 * (Real.logb 2 R + 1) :=
      reciprocal_cube_sum_le_logb hR S hS
    _ = (125 / Real.log 2) * Real.log (2 * R) := by
      rw [Real.log_mul (by norm_num) (by linarith : R ≠ 0), Real.logb]
      field_simp
      ring

end Problem355.LatticeBox

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.NormalGroupCount ===
section

namespace OAI


noncomputable section

namespace Problem355.LatticeBox

open Finset

theorem card_le_sum_card_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (r : α → β → Prop) [DecidableRel r]
    (hcover : ∀ a ∈ S, ∃ b ∈ T, r a b) :
    S.card ≤ ∑ b ∈ T, (S.filter (fun a => r a b)).card := by
  calc
    S.card ≤ (T.biUnion (fun b => S.filter (fun a => r a b))).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨b, hb, hab⟩ := hcover a ha
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
    _ ≤ ∑ b ∈ T, (S.filter (fun a => r a b)).card := Finset.card_biUnion_le

theorem normal_group_card_le {U Z C : ℝ} (hU : 1 ≤ U) (hC : 0 ≤ C)
    (P : (Fin 3 → ℤ) → Prop) (S : Finset (Fin 3 → ℤ))
    (hcover : ∀ y ∈ S, ∃ z : Fin 3 → ℤ,
      P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U ∧ dotProduct z y = 0)
    (hplane : ∀ z, P z → U ≤ ‖realVector z‖ → ‖realVector z‖ ≤ 2 * U →
      ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) ≤ C * U * Z ^ 2) :
    (S.card : ℝ) ≤ 125 * C * U ^ 4 * Z ^ 2 := by
  classical
  let T := (box 3 ⌊2 * U⌋₊).filter (fun z =>
    P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U)
  have hT : ∀ z ∈ T, P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hTcard : (T.card : ℝ) ≤ 125 * U ^ 3 :=
    card_le_of_norm_bound_twice hU T (fun z hz => (hT z hz).2.2)
  have hcoverT : ∀ y ∈ S, ∃ z ∈ T, dotProduct z y = 0 := by
    intro y hy
    obtain ⟨z, hzP, hzU, hz2U, hzy⟩ := hcover y hy
    refine ⟨z, Finset.mem_filter.mpr ⟨?_, hzP, hzU, hz2U⟩, hzy⟩
    apply mem_box.mpr
    intro i
    exact int_abs_le_floor ((abs_coord_le_norm z i).trans hz2U)
  have hnat := card_le_sum_card_cover S T (fun y z => dotProduct z y = 0) hcoverT
  have hreal : (S.card : ℝ) ≤
      ∑ z ∈ T, ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) := by
    exact_mod_cast hnat
  calc
    (S.card : ℝ) ≤ ∑ z ∈ T, ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) := hreal
    _ ≤ ∑ _z ∈ T, C * U * Z ^ 2 := by
      apply Finset.sum_le_sum
      intro z hz
      exact hplane z (hT z hz).1 (hT z hz).2.1 (hT z hz).2.2
    _ = (T.card : ℝ) * (C * U * Z ^ 2) := by simp
    _ ≤ (125 * U ^ 3) * (C * U * Z ^ 2) := by
      apply mul_le_mul_of_nonneg_right hTcard
      positivity
    _ = 125 * C * U ^ 4 * Z ^ 2 := by ring

theorem normal_group_card_le_of_plane_estimate {U Z C : ℝ}
    (hU : 1 ≤ U) (hC : 0 ≤ C)
    (P : (Fin 3 → ℤ) → Prop) (S : Finset (Fin 3 → ℤ))
    (hcover : ∀ y ∈ S, ∃ z : Fin 3 → ℤ,
      P z ∧ U ≤ ‖realVector z‖ ∧ ‖realVector z‖ ≤ 2 * U ∧ dotProduct z y = 0)
    (hplane : ∀ z, P z → U ≤ ‖realVector z‖ → ‖realVector z‖ ≤ 2 * U →
      ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) ≤
        C * (4 * U * Z) ^ 2 / ‖realVector z‖) :
    (S.card : ℝ) ≤ 2000 * C * U ^ 4 * Z ^ 2 := by
  have hUpos : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hbound : (S.card : ℝ) ≤ 125 * (16 * C) * U ^ 4 * Z ^ 2 := by
    apply normal_group_card_le hU (by positivity) P S hcover
    intro z hzP hzU hz2U
    calc
      ((S.filter (fun y => dotProduct z y = 0)).card : ℝ) ≤
          C * (4 * U * Z) ^ 2 / ‖realVector z‖ := hplane z hzP hzU hz2U
      _ ≤ C * (4 * U * Z) ^ 2 / U :=
        div_le_div_of_nonneg_left (by positivity) hUpos hzU
      _ = (16 * C) * U * Z ^ 2 := by field_simp; ring
  nlinarith [hbound]

end Problem355.LatticeBox

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AnisotropicGeometry ===
section

namespace OAI


noncomputable section

namespace Problem355.Anisotropic

open Matrix
open scoped Matrix
open PrimitiveNormal

abbrev IntVector := Fin 3 → ℤ

abbrev length (v : IntVector) : ℝ := ‖LatticeBox.realVector v‖

structure PlaneData (y : IntVector) where
  first : ℝ
  second : ℝ
  one_le_first : 1 ≤ first
  first_le_second : first ≤ second
  second_le_length : second ≤ length y
  first_le : ∀ v : IntVector, v ⬝ᵥ y = 0 → v ≠ 0 → first ≤ length v
  second_le : ∀ v w : IntVector, v ⬝ᵥ y = 0 → w ⬝ᵥ y = 0 →
    v ⨯₃ w ≠ 0 → second ≤ max (length v) (length w)
  shortest : ∃ z : IntVector, IsPrimitive z ∧ z ⬝ᵥ y = 0 ∧ length z = first
  large_count : ∀ (S : Finset IntVector) (R : ℝ), second ≤ R →
    (∀ v ∈ S, v ⬝ᵥ y = 0 ∧ length v ≤ R) →
    (S.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / length y
  small_count : ∀ (S : Finset IntVector) (R : ℝ), first ≤ R → R < second →
    (∀ v ∈ S, v ⬝ᵥ y = 0 ∧ length v ≤ R) →
    (S.card : ℝ) ≤ 3 * R / first

theorem affine_plane_card_le (y : IntVector) (d : PlaneData y)
    (S : Finset IntVector) (center : EuclideanSpace ℝ (Fin 3))
    (R : ℝ) (hR : d.second ≤ R)
    (hsize : ∀ v ∈ S, ‖LatticeBox.realVector v - center‖ ≤ R)
    (hplane : ∀ v ∈ S, ∀ w ∈ S, (v - w) ⬝ᵥ y = 0) :
    (S.card : ℝ) ≤ 36 * Real.pi * R ^ 2 / length y := by
  classical
  have hR0 : 0 ≤ R := (show (0 : ℝ) ≤ 1 by norm_num).trans
    (d.one_le_first.trans (d.first_le_second.trans hR))
  by_cases hS : S.Nonempty
  · obtain ⟨w, hw⟩ := hS
    let T := S.image (fun v => v - w)
    have hcard : T.card = S.card := Finset.card_image_of_injective _
      (fun _ _ h => sub_left_inj.mp h)
    have hT (v : IntVector) (hv : v ∈ T) :
        v ⬝ᵥ y = 0 ∧ length v ≤ 2 * R := by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨hplane u hu w hw, ?_⟩
      have hcast : LatticeBox.realVector (u - w) =
          LatticeBox.realVector u - LatticeBox.realVector w := by
        ext i
        simp [LatticeBox.realVector]
      change ‖LatticeBox.realVector (u - w)‖ ≤ 2 * R
      rw [hcast]
      rw [show LatticeBox.realVector u - LatticeBox.realVector w =
        (LatticeBox.realVector u - center) - (LatticeBox.realVector w - center) by abel]
      exact (norm_sub_le _ _).trans (by linarith [hsize u hu, hsize w hw])
    have h := d.large_count T (2 * R) (by linarith) hT
    rw [hcard] at h
    convert h using 1; ring
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hzero]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end Problem355.Anisotropic

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PrimitiveLine ===
section

namespace OAI


noncomputable section

namespace Problem355.PrimitiveLine

theorem integral_scalar_of_bezout {ι : Type*} [Fintype ι]
    (x z w : ι → ℤ) (hx : (∑ i, x i * z i) = 1)
    (r : ℝ) (hw : ∀ i, (w i : ℝ) = r * (x i : ℝ)) :
    ∃ a : ℤ, (a : ℝ) = r ∧ ∀ i, w i = a * x i := by
  let a : ℤ := ∑ i, w i * z i
  have ha : (a : ℝ) = r := by
    dsimp [a]
    push_cast
    simp_rw [hw, mul_assoc]
    rw [← Finset.mul_sum]
    have hxR : (∑ i, (x i : ℝ) * (z i : ℝ)) = 1 := by exact_mod_cast hx
    rw [hxR, mul_one]
  refine ⟨a, ha, fun i => ?_⟩
  have hwi : (w i : ℝ) = ((a * x i : ℤ) : ℝ) := by
    push_cast
    rw [ha]
    exact hw i
  exact_mod_cast hwi

theorem card_integral_multiples_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (hv : v ≠ 0) (R : ℝ) (hR : 0 ≤ R) (S : Finset E)
    (hline : ∀ p ∈ S, ∃ z : ℤ, p = (z : ℝ) • v)
    (hball : ∀ p ∈ S, ‖p‖ ≤ R) :
    (S.card : ℝ) ≤ 1 + 2 * R / ‖v‖ := by
  classical
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let T : ℝ := R / ‖v‖
  let Q : Finset ℤ := Finset.Icc (-⌊T⌋) ⌊T⌋
  have hT : 0 ≤ T := div_nonneg hR hvnorm.le
  have hf : (0 : ℤ) ≤ ⌊T⌋ := Int.le_floor.mpr (by simpa using hT)
  have hsubset : S ⊆ Q.image (fun z : ℤ => (z : ℝ) • v) := by
    intro p hp
    obtain ⟨z, hz⟩ := hline p hp
    have hzabs : |(z : ℝ)| ≤ T := by
      apply (le_div_iff₀ hvnorm).mpr
      simpa only [hz, norm_smul, Real.norm_eq_abs] using hball p hp
    have hzu : z ≤ ⌊T⌋ := Int.le_floor.mpr ((le_abs_self _).trans hzabs)
    have hzl : -z ≤ ⌊T⌋ := Int.le_floor.mpr (by
      simpa only [Int.cast_neg] using (neg_le_abs (z : ℝ)).trans hzabs)
    apply Finset.mem_image.mpr
    refine ⟨z, ?_, hz.symm⟩
    change z ∈ Finset.Icc (-⌊T⌋) ⌊T⌋
    simp only [Finset.mem_Icc]
    omega
  have hcard : S.card ≤ Q.card :=
    (Finset.card_le_card hsubset).trans Finset.card_image_le
  have hnat : 0 ≤ ⌊T⌋ + 1 - (-⌊T⌋) := by omega
  calc
    (S.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hcard
    _ = 2 * (⌊T⌋ : ℝ) + 1 := by
      dsimp [Q]
      rw [Int.card_Icc]
      have heq := Int.toNat_of_nonneg hnat
      have heqR : (((⌊T⌋ + 1 - (-⌊T⌋)).toNat : ℕ) : ℝ) =
          ((⌊T⌋ + 1 - (-⌊T⌋) : ℤ) : ℝ) := by exact_mod_cast heq
      rw [heqR]
      push_cast
      ring
    _ ≤ 1 + 2 * T := by linarith [Int.floor_le T]
    _ = 1 + 2 * R / ‖v‖ := by dsimp [T]; ring

theorem integer_multiple_of_shortest {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AddSubgroup E) {v w : E} (hv : v ≠ 0) (hvL : v ∈ L)
    (hshort : ∀ u ∈ L, u ≠ 0 → ‖v‖ ≤ ‖u‖)
    (hwL : w ∈ L) (hline : ∃ r : ℝ, w = r • v) :
    ∃ z : ℤ, w = (z : ℝ) • v := by
  obtain ⟨r, hr⟩ := hline
  let u : E := (r - (⌊r⌋ : ℝ)) • v
  have humem : u ∈ L := by
    change (r - (⌊r⌋ : ℝ)) • v ∈ L
    rw [sub_smul, ← hr, Int.cast_smul_eq_zsmul]
    exact L.sub_mem hwL (L.zsmul_mem hvL _)
  have hnonneg : 0 ≤ r - (⌊r⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le r)
  have hlt : r - (⌊r⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one r]
  have hunorm : ‖u‖ < ‖v‖ := by
    change ‖(r - (⌊r⌋ : ℝ)) • v‖ < ‖v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    nlinarith [norm_pos_iff.mpr hv]
  have hu : u = 0 := by
    by_contra hne
    exact (not_lt_of_ge (hshort u humem hne)) hunorm
  refine ⟨⌊r⌋, sub_eq_zero.mp ?_⟩
  calc
    w - (⌊r⌋ : ℝ) • v = u := by rw [hr, ← sub_smul]
    _ = 0 := hu

theorem card_lattice_line_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AddSubgroup E) (v : E) (hv : v ≠ 0) (hvL : v ∈ L)
    (hshort : ∀ u ∈ L, u ≠ 0 → ‖v‖ ≤ ‖u‖)
    (R : ℝ) (hR : 0 ≤ R) (S : Finset E)
    (hmem : ∀ p ∈ S, p ∈ L)
    (hline : ∀ p ∈ S, ∃ r : ℝ, p = r • v)
    (hball : ∀ p ∈ S, ‖p‖ ≤ R) :
    (S.card : ℝ) ≤ 1 + 2 * R / ‖v‖ := by
  apply card_integral_multiples_le v hv R hR S _ hball
  intro p hp
  exact integer_multiple_of_shortest L hv hvL hshort (hmem p hp) (hline p hp)

theorem card_short_lattice_vectors_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AddSubgroup E) (v : E) (hv : v ≠ 0) (hvL : v ∈ L)
    (hshort : ∀ u ∈ L, u ≠ 0 → ‖v‖ ≤ ‖u‖)
    (lambda₂ : ℝ)
    (hsecond : ∀ p ∈ L, ‖p‖ < lambda₂ → ∃ r : ℝ, p = r • v)
    (R : ℝ) (hR : 0 ≤ R) (hRsecond : R < lambda₂) (S : Finset E)
    (hmem : ∀ p ∈ S, p ∈ L) (hball : ∀ p ∈ S, ‖p‖ ≤ R) :
    (S.card : ℝ) ≤ 1 + 2 * R / ‖v‖ := by
  apply card_lattice_line_le L v hv hvL hshort R hR S hmem _ hball
  intro p hp
  exact hsecond p (hmem p hp) ((hball p hp).trans_lt hRsecond)

end Problem355.PrimitiveLine

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LatticeLowerProduct ===
section

namespace OAI


noncomputable section

open MeasureTheory Module Submodule
open scoped BigOperators

namespace Problem355.LatticeLowerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ}

theorem volumeReal_fundamentalDomain_orthonormal (o : OrthonormalBasis (Fin n) ℝ E) :
    volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
  rw [measureReal_def,
    measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
  change (volume (parallelepiped o)).toReal = 1
  rw [o.volume_parallelepiped]
  simp

theorem covolume_span_basis_le_prod_norm (b : Basis (Fin n) ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) ≤ ∏ i, ‖b i‖ := by
  let o := InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 :=
    volumeReal_fundamentalDomain_orthonormal o
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume o.toBasis, hvol, mul_one]
  change |(InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b).toBasis.det b| ≤ _
  rw [InnerProductSpace.gramSchmidtOrthonormalBasis_det, Finset.abs_prod]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro i _
  calc
    |@inner ℝ E _ (o i) (b i)| ≤ ‖o i‖ * ‖b i‖ := abs_real_inner_le_norm _ _
    _ = ‖b i‖ := by rw [o.norm_eq_one]; ring

theorem covolume_mono_reverse (L₁ L₂ : Submodule ℤ E)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (hL : L₁ ≤ L₂) :
    ZLattice.covolume L₂ ≤ ZLattice.covolume L₁ := by
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex' L₁ L₂ hL
  have hpos : 0 < (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) := by
    rw [← hratio]
    exact div_pos (ZLattice.covolume_pos L₁) (ZLattice.covolume_pos L₂)
  have hnat : 1 ≤ L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by
    have : 0 < L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by exact_mod_cast hpos
    omega
  have hone : (1 : ℝ) ≤ ZLattice.covolume L₁ / ZLattice.covolume L₂ := by
    rw [hratio]
    exact_mod_cast hnat
  have hh := (le_div_iff₀ (ZLattice.covolume_pos L₂)).mp hone
  simpa only [one_mul] using hh

theorem covolume_le_prod_norm (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ L) :
    ZLattice.covolume L ≤ ∏ i, ‖b i‖ := by
  have hspan : Submodule.span ℤ (Set.range b) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hb i
  exact (covolume_mono_reverse _ _ hspan).trans (covolume_span_basis_le_prod_norm b)

theorem relIndex_span_basis_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ L) :
    ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≤
      (∏ i, ‖b i‖) / ZLattice.covolume L := by
  have hspan : Submodule.span ℤ (Set.range b) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hb i
  rw [← ZLattice.covolume_div_covolume_eq_relIndex' _ _ hspan]
  exact div_le_div_of_nonneg_right (covolume_span_basis_le_prod_norm b)
    (ZLattice.covolume_pos L).le

end Problem355.LatticeLowerProduct

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SuccessiveBox ===
section

namespace OAI


namespace Problem355.SuccessiveBox

open MeasureTheory Set
open scoped BigOperators

theorem box_volume_le {ι : Type*} [Fintype ι]
    (L : AddSubgroup (ι → ℝ)) [Countable L] (F : Set (ι → ℝ))
    (hF : IsAddFundamentalDomain L F volume) (w : ι → ℝ)
    (hempty : ∀ x : L, (∀ i, |(x : ι → ℝ) i| < w i) → x = 0) :
    (∏ i, ENNReal.ofReal (2 * w i)) ≤ volume F * 2 ^ Fintype.card ι := by
  let S : Set (ι → ℝ) := Set.pi Set.univ (fun i => Set.Ioo (-w i) (w i))
  have hsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx i hi
    have hxi := hx i hi
    change -w i < -x i ∧ -x i < w i
    constructor <;> linarith [hxi.1, hxi.2]
  have hconv : Convex ℝ S := convex_pi (by intro i hi; exact convex_Ioo _ _)
  have hvol : volume S ≤ volume F * 2 ^ Module.finrank ℝ (ι → ℝ) := by
    by_contra h
    obtain ⟨x, hx, hxS⟩ :=
      exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
        hF hsymm hconv (lt_of_not_ge h)
    apply hx
    apply hempty x
    intro i
    exact abs_lt.mpr (hxS i (Set.mem_univ i))
  simpa [S, Real.volume_pi_Ioo, sub_neg_eq_add, ← two_mul,
    Module.finrank_pi] using hvol

theorem width_product_le {ι : Type*} [Fintype ι]
    (L : AddSubgroup (ι → ℝ)) [Countable L] (F : Set (ι → ℝ))
    (hF : IsAddFundamentalDomain L F volume) (hfinite : volume F ≠ ⊤)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hempty : ∀ x : L, (∀ i, |(x : ι → ℝ) i| < w i) → x = 0) :
    (∏ i, w i) ≤ volume.real F := by
  have he := box_volume_le L F hF w hempty
  have ht : volume F * 2 ^ Fintype.card ι ≠ ⊤ := by finiteness
  have hr := ENNReal.toReal_mono ht he
  have hreal (i : ι) : (ENNReal.ofReal (2 * w i)).toReal = 2 * w i :=
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (hw i))
  simp only [ENNReal.toReal_prod, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, hreal] at hr
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hr
  have hp : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  change (∏ i, w i) ≤ (volume F).toReal
  nlinarith

theorem successive_box_empty {n : ℕ} (hn : 0 < n)
    (L : AddSubgroup (Fin n → ℝ)) (ℓ : Fin n → ℝ)
    (hpositive : ∀ i, 0 < ℓ i) (hmono : Monotone ℓ)
    (hlength : ∀ (x : L) (j : Fin n), (x : Fin n → ℝ) j ≠ 0 →
      (∀ i, j < i → (x : Fin n → ℝ) i = 0) →
      ℓ j ^ 2 ≤ ∑ i, (x : Fin n → ℝ) i ^ 2) :
    ∀ x : L, (∀ i, |(x : Fin n → ℝ) i| < ℓ i / Real.sqrt n) → x = 0 := by
  classical
  intro x hx
  by_contra hx0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  let S : Finset (Fin n) := Finset.univ.filter (fun i => (x : Fin n → ℝ) i ≠ 0)
  have hS : S.Nonempty := by
    by_contra hs
    apply hx0
    apply Subtype.ext
    funext i
    have hi : i ∉ S := by simp [Finset.not_nonempty_iff_eq_empty.mp hs]
    simpa [S] using hi
  let j := S.max' hS
  have hj : (x : Fin n → ℝ) j ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hlast : ∀ i, j < i → (x : Fin n → ℝ) i = 0 := by
    intro i hji
    by_contra hi
    have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hij : i ≤ j := S.le_max' i himem
    exact (not_lt_of_ge hij) hji
  have hb (i : Fin n) : |(x : Fin n → ℝ) i| < ℓ j / Real.sqrt n := by
    by_cases hij : i ≤ j
    · exact lt_of_lt_of_le (hx i) ((div_le_div_iff_of_pos_right hc).mpr (hmono hij))
    · rw [hlast i (lt_of_not_ge hij), abs_zero]
      exact div_pos (hpositive j) hc
  have hsq (i : Fin n) : (x : Fin n → ℝ) i ^ 2 < (ℓ j / Real.sqrt n) ^ 2 := by
    apply sq_lt_sq.mpr
    rw [abs_of_pos (div_pos (hpositive j) hc)]
    exact hb i
  have hsum := Finset.sum_lt_sum_of_nonempty
    (s := Finset.univ) (⟨j, Finset.mem_univ j⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
    (fun i _ => hsq i)
  have heq : (n : ℝ) * (ℓ j / Real.sqrt n) ^ 2 = ℓ j ^ 2 := by
    rw [div_pow, Real.sq_sqrt hnR.le]
    field_simp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [heq] at hsum
  exact (not_lt_of_ge (hlength x j hj hlast)) hsum

theorem successive_product_le {n : ℕ} (hn : 0 < n)
    (L : AddSubgroup (Fin n → ℝ)) [Countable L] (F : Set (Fin n → ℝ))
    (hF : IsAddFundamentalDomain L F volume) (hfinite : volume F ≠ ⊤)
    (ℓ : Fin n → ℝ) (hpositive : ∀ i, 0 < ℓ i) (hmono : Monotone ℓ)
    (hlength : ∀ (x : L) (j : Fin n), (x : Fin n → ℝ) j ≠ 0 →
      (∀ i, j < i → (x : Fin n → ℝ) i = 0) →
      ℓ j ^ 2 ≤ ∑ i, (x : Fin n → ℝ) i ^ 2) :
    (∏ i, ℓ i) ≤ Real.sqrt n ^ n * volume.real F := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hw (i : Fin n) : 0 ≤ ℓ i / Real.sqrt n := (div_pos (hpositive i) hc).le
  have hprod := width_product_le L F hF hfinite
    (fun i => ℓ i / Real.sqrt n) hw (successive_box_empty hn L ℓ hpositive hmono hlength)
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have hpow : 0 < Real.sqrt n ^ n := pow_pos hc n
  exact (div_le_iff₀ hpow).mp hprod |>.trans_eq (mul_comm _ _)

end Problem355.SuccessiveBox

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SuccessiveTransport ===
section

namespace OAI


namespace Problem355.SuccessiveBox

open MeasureTheory Set Module InnerProductSpace
open scoped BigOperators

theorem gramSchmidt_coordinate_zero_of_mem_span
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hdim : finrank ℝ E = Fintype.card (Fin n))
    (v : Fin n → E) (j : Fin n) {x : E}
    (hx : x ∈ Submodule.span ℝ (v '' Set.Iio j)) :
    (gramSchmidtOrthonormalBasis hdim v).repr x j = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact gramSchmidtOrthonormalBasis_inv_triangular' hdim v hi
  | zero => simp
  | add x y hx hy hx' hy' => simp [map_add, hx', hy']
  | smul a x hx hx' => simp [map_smul, hx']

theorem successive_norm_product_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 0 < n) (hdim : finrank ℝ E = Fintype.card (Fin n))
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin n → E) (hpositive : ∀ i, 0 < ‖v i‖)
    (hmono : Monotone (fun i => ‖v i‖))
    (hmin : ∀ j (x : E), x ∈ L → x ∉ Submodule.span ℝ (v '' Set.Iio j) →
      ‖v j‖ ≤ ‖x‖) :
    (∏ i, ‖v i‖) ≤ Real.sqrt n ^ n * ZLattice.covolume L := by
  classical
  let b := gramSchmidtOrthonormalBasis hdim v
  let f : (Fin n → ℝ) ≃L[ℝ] E :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.trans b.repr.toContinuousLinearEquiv.symm
  have hf : MeasurePreserving f :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin n))
  let L' := ZLattice.comap ℝ L f.toLinearMap
  let b' := IsZLattice.basis L'
  let : Countable L'.toAddSubgroup := b'.equivFun.injective.countable
  let F := ZSpan.fundamentalDomain (b'.ofZLatticeBasis ℝ)
  have hF : IsAddFundamentalDomain L'.toAddSubgroup F volume :=
    ZLattice.isAddFundamentalDomain b' volume
  have hfinite : volume F ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded (b'.ofZLatticeBasis ℝ)).measure_lt_top.ne
  have hlen : ∀ (x : L'.toAddSubgroup) (j : Fin n), (x : Fin n → ℝ) j ≠ 0 →
      (∀ i, j < i → (x : Fin n → ℝ) i = 0) →
      ‖v j‖ ^ 2 ≤ ∑ i, (x : Fin n → ℝ) i ^ 2 := by
    intro x j hxj _
    have hxmem : f (x : Fin n → ℝ) ∈ L := x.property
    have hcoord : b.repr (f (x : Fin n → ℝ)) j = (x : Fin n → ℝ) j := by
      simp [f]
    have hout : f (x : Fin n → ℝ) ∉ Submodule.span ℝ (v '' Set.Iio j) := by
      intro h
      have hz := gramSchmidt_coordinate_zero_of_mem_span hdim v j h
      change b.repr (f (x : Fin n → ℝ)) j = 0 at hz
      exact hxj (hcoord.symm.trans hz)
    have hle := hmin j _ hxmem hout
    have hnorm : ‖f (x : Fin n → ℝ)‖ ^ 2 = ∑ i, (x : Fin n → ℝ) i ^ 2 := by
      calc
        ‖f (x : Fin n → ℝ)‖ ^ 2 = ‖b.repr (f (x : Fin n → ℝ))‖ ^ 2 := by simp
        _ = ∑ i, ‖b.repr (f (x : Fin n → ℝ)) i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
        _ = ∑ i, (x : Fin n → ℝ) i ^ 2 := by simp [f, Real.norm_eq_abs, sq_abs]
    rw [← hnorm]
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
  have hresult := successive_product_le hn L'.toAddSubgroup F hF hfinite
    (fun i => ‖v i‖) hpositive hmono hlen
  have hcov : volume.real F = ZLattice.covolume L := by
    rw [← ZLattice.covolume_eq_measure_fundamentalDomain L' volume
      (ZLattice.isAddFundamentalDomain b' volume)]
    exact ZLattice.covolume_comap L volume volume hf
  rwa [hcov] at hresult

end Problem355.SuccessiveBox

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SuccessiveVectors ===
section

namespace OAI


namespace Problem355.SuccessiveVectors

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

theorem exists_shortest_with_property (L : Submodule ℤ E) [DiscreteTopology L]
    (P : E → Prop) (hP : ∃ v ∈ L, P v) :
    ∃ v ∈ L, P v ∧ ∀ w ∈ L, P w → ‖v‖ ≤ ‖w‖ := by
  classical
  obtain ⟨x, hxL, hxP⟩ := hP
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have hf : (Metric.closedBall (0 : E) ‖x‖ ∩ (L : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall (AddSubgroup.isClosed_of_discrete : IsClosed (L.toAddSubgroup : Set E))
  let S : Set E := {v | v ∈ L ∧ P v ∧ ‖v‖ ≤ ‖x‖}
  have hSfin : S.Finite := hf.subset (by
    intro v hv
    exact ⟨by simpa using hv.2.2, hv.1⟩)
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image S norm hSfin ⟨x, hxL, hxP, le_rfl⟩
  refine ⟨v, hv.1, hv.2.1, ?_⟩
  intro w hwL hwP
  by_cases hw : ‖w‖ ≤ ‖x‖
  · exact hmin w ⟨hwL, hwP, hw⟩
  · exact hv.2.2.trans (le_of_not_ge hw)

variable [NormedSpace ℝ E]

theorem exists_shortest_outside (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (W : Submodule ℝ E) (hW : W ≠ ⊤) :
    ∃ v ∈ L, v ∉ W ∧ 0 < ‖v‖ ∧
      ∀ w ∈ L, w ∉ W → ‖v‖ ≤ ‖w‖ := by
  have hex : ∃ v ∈ L, v ∉ W := by
    by_contra h
    have hle : Submodule.span ℝ (L : Set E) ≤ W := by
      apply Submodule.span_le.mpr
      intro v hv
      by_contra hvW
      exact h ⟨v, hv, hvW⟩
    rw [IsZLattice.span_top] at hle
    exact hW (top_le_iff.mp hle)
  obtain ⟨v, hvL, hvW, hmin⟩ := exists_shortest_with_property L (fun v => v ∉ W) hex
  refine ⟨v, hvL, hvW, norm_pos_iff.mpr ?_, hmin⟩
  intro hv0
  exact hvW (hv0 ▸ W.zero_mem)

def earlier {n : ℕ} (v : Fin n → E) (i : Fin n) : Set E :=
  v '' {j | j < i}

omit [NormedAddCommGroup E] [ProperSpace E] [NormedSpace ℝ E] in
lemma earlier_snoc_castSucc {n : ℕ} (v : Fin n → E) (x : E) (i : Fin n) :
    earlier (Fin.snoc v x) i.castSucc = earlier v i := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    revert hj
    refine Fin.lastCases ?_ (fun k hj => ?_) j
    · intro hj
      exact (not_lt_of_ge (Fin.le_last _) hj).elim
    · exact ⟨k, hj, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.castSucc, hj, by simp⟩

omit [NormedAddCommGroup E] [ProperSpace E] [NormedSpace ℝ E] in
lemma earlier_snoc_last {n : ℕ} (v : Fin n → E) (x : E) :
    earlier (Fin.snoc v x) (Fin.last n) = Set.range v := by
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    revert hj
    refine Fin.lastCases ?_ (fun k _ => ?_) j
    · intro hj
      simp at hj
    · exact ⟨k, by simp⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.castSucc, Fin.castSucc_lt_last j, by simp⟩

structure IsSuccessive (L : Submodule ℤ E) {n : ℕ} (v : Fin n → E) : Prop where
  mem_lattice : ∀ i, v i ∈ L
  independent : LinearIndependent ℝ v
  minimal : ∀ i, ∀ w ∈ L, w ∉ Submodule.span ℝ (earlier v i) → ‖v i‖ ≤ ‖w‖

theorem exists_successive (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] [FiniteDimensional ℝ E] (n : ℕ)
    (hn : n ≤ Module.finrank ℝ E) :
    ∃ v : Fin n → E, IsSuccessive L v := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    exact ⟨by intro i; exact i.elim0, linearIndependent_empty_type, by intro i; exact i.elim0⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hn)
    have hW : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
      intro htop
      have hdim := finrank_span_eq_card hv.independent
      rw [htop] at hdim
      have hdim' : Module.finrank ℝ E = n := by simpa using hdim
      omega
    obtain ⟨x, hxL, hxW, _, hxmin⟩ := exists_shortest_outside L _ hW
    refine ⟨Fin.snoc v x, ?_⟩
    refine ⟨?_, linearIndependent_finSnoc.mpr ⟨hv.independent, hxW⟩, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hxL
      · simpa using hv.mem_lattice j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [earlier_snoc_last, Fin.snoc_last] using hxmin
      · simpa only [earlier_snoc_castSucc, Fin.snoc_castSucc] using hv.minimal j

theorem exists_successive_basis (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] [FiniteDimensional ℝ E] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, IsSuccessive L b := by
  obtain ⟨v, hv⟩ := exists_successive L (Module.finrank ℝ E) le_rfl
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hv.independent (by simp), ?_⟩
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using hv

omit [ProperSpace E] in

theorem IsSuccessive.monotone_norm {L : Submodule ℤ E} {n : ℕ} {v : Fin n → E}
    (hv : IsSuccessive L v) : Monotone (fun i => ‖v i‖) := by
  intro i j hij
  apply hv.minimal i (v j) (hv.mem_lattice j)
  exact hv.independent.notMem_span_image (not_lt_of_ge hij)

omit [ProperSpace E] in

theorem IsSuccessive.norm_pos {L : Submodule ℤ E} {n : ℕ} {v : Fin n → E}
    (hv : IsSuccessive L v) (i : Fin n) : 0 < ‖v i‖ :=
  norm_pos_iff.mpr (hv.independent.ne_zero i)

end Problem355.SuccessiveVectors

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SuccessiveEstimates ===
section

namespace OAI


noncomputable section

open Module Submodule
open scoped BigOperators

namespace Problem355.SuccessiveEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

theorem monotone_norm_of_minimizing_basis (L : Submodule ℤ E)
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ L)
    (hmin : ∀ j (x : E), x ∈ L → x ∉ Submodule.span ℝ (b '' Set.Iio j) →
      ‖b j‖ ≤ ‖x‖) : Monotone (fun i => ‖b i‖) := by
  intro i j hij
  apply hmin i (b j) (hb j)
  rw [b.self_mem_span_image]
  exact not_lt_of_ge hij

theorem successive_basis_estimates (hn : 0 < n) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ L)
    (hmin : ∀ j (x : E), x ∈ L → x ∉ Submodule.span ℝ (b '' Set.Iio j) →
      ‖b j‖ ≤ ‖x‖) :
    ZLattice.covolume L ≤ ∏ i, ‖b i‖ ∧
      (∏ i, ‖b i‖) ≤ Real.sqrt n ^ n * ZLattice.covolume L ∧
      ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≤
        Real.sqrt n ^ n := by
  have hpositive : ∀ i, 0 < ‖b i‖ := fun i => norm_pos_iff.mpr (b.ne_zero i)
  have hupper := SuccessiveBox.successive_norm_product_le hn
    (Module.finrank_eq_card_basis b) L b hpositive
    (monotone_norm_of_minimizing_basis L b hb hmin) hmin
  refine ⟨LatticeLowerProduct.covolume_le_prod_norm L b hb, hupper, ?_⟩
  calc
    ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≤
        (∏ i, ‖b i‖) / ZLattice.covolume L :=
      LatticeLowerProduct.relIndex_span_basis_le L b hb
    _ ≤ Real.sqrt n ^ n := (div_le_iff₀ (ZLattice.covolume_pos L)).mpr hupper

theorem exists_successive_basis_estimates (hdim : 0 < Module.finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Basis (Fin (Module.finrank ℝ E)) ℝ E,
      SuccessiveVectors.IsSuccessive L b ∧
      ZLattice.covolume L ≤ ∏ i, ‖b i‖ ∧
      (∏ i, ‖b i‖) ≤ Real.sqrt (Module.finrank ℝ E) ^ Module.finrank ℝ E *
        ZLattice.covolume L ∧
      ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≤
        Real.sqrt (Module.finrank ℝ E) ^ Module.finrank ℝ E := by
  obtain ⟨b, hb⟩ := SuccessiveVectors.exists_successive_basis L
  refine ⟨b, hb, ?_⟩
  exact successive_basis_estimates hdim L b hb.mem_lattice hb.minimal

theorem relIndex_le_five (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 3) ℝ E) (hb : ∀ i, b i ∈ L)
    (hmin : ∀ j (x : E), x ∈ L → x ∉ Submodule.span ℝ (b '' Set.Iio j) →
      ‖b j‖ ≤ ‖x‖) :
    (Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup ≤ 5 := by
  have hbound := (successive_basis_estimates (by norm_num : 0 < 3) L b hb hmin).2.2
  have hsqrt : Real.sqrt (3 : ℝ) < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  have hcub : Real.sqrt (3 : ℝ) ^ 3 < 6 := by
    calc
      Real.sqrt (3 : ℝ) ^ 3 = 3 * Real.sqrt (3 : ℝ) := by
        rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ < 6 := by linarith
  have hlt : ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) < 6 :=
    hbound.trans_lt hcub
  have hint : (Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup < 6 := by
    exact_mod_cast hlt
  omega

end Problem355.SuccessiveEstimates

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PlaneCount ===
section

namespace OAI


noncomputable section

namespace Problem355.PlaneCount

open MeasureTheory

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem plane_lattice_count
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E) (hbL : ∀ i, b i ∈ L)
    (hfirst : ∀ u ∈ L, u ≠ 0 → ‖b 0‖ ≤ ‖u‖)
    (hsecond : ∀ u ∈ L, u ∉ Submodule.span ℝ {b 0} → ‖b 1‖ ≤ ‖u‖)
    (A : Finset L) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖(a : E)‖ ≤ R) :
    (‖b 1‖ ≤ R →
      (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L) ∧
    (R < ‖b 1‖ →
      (∀ a ∈ A, ∃ z : ℤ, (a : E) = (z : ℝ) • b 0) ∧
      (A.card : ℝ) ≤ 1 + 2 * R / ‖b 0‖) := by
  classical
  have hv : b 0 ≠ 0 := b.ne_zero 0
  have horder : ‖b 0‖ ≤ ‖b 1‖ := hfirst (b 1) (hbL 1) (b.ne_zero 1)
  have hshort : ∀ u ∈ L.toAddSubgroup, u ≠ 0 → ‖b 0‖ ≤ ‖u‖ := hfirst
  constructor
  · intro hlarge
    apply LatticePacking.plane_card_le_of_short_basis L b hbL A 0 R hR
    · intro a ha
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hA a ha
    · intro i
      fin_cases i
      · exact horder.trans hlarge
      · exact hlarge
  · intro hsmall
    have hline (u : E) (hu : u ∈ L) (hnorm : ‖u‖ ≤ R) :
        ∃ r : ℝ, u = r • b 0 := by
      have hspan : u ∈ Submodule.span ℝ {b 0} := by
        by_contra hout
        exact (not_lt_of_ge (hsecond u hu hout)) (hnorm.trans_lt hsmall)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hspan
      exact ⟨r, hr.symm⟩
    have hinteger (a : L) (ha : a ∈ A) :
        ∃ z : ℤ, (a : E) = (z : ℝ) • b 0 :=
      PrimitiveLine.integer_multiple_of_shortest L.toAddSubgroup hv (hbL 0)
        hshort a.property (hline a a.property (hA a ha))
    refine ⟨hinteger, ?_⟩
    let e : L ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
    let S : Finset E := A.map e
    have hSmult : ∀ p ∈ S, ∃ z : ℤ, p = (z : ℝ) • b 0 := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
      exact hinteger a ha
    have hSnorm : ∀ p ∈ S, ‖p‖ ≤ R := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
      exact hA a ha
    have hcount := PrimitiveLine.card_integral_multiples_le
      (b 0) hv R hR S hSmult hSnorm
    simpa only [S, Finset.card_map] using hcount

theorem thin_plane_lattice_count
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E) (hbL : ∀ i, b i ∈ L)
    (hfirst : ∀ u ∈ L, u ≠ 0 → ‖b 0‖ ≤ ‖u‖)
    (hsecond : ∀ u ∈ L, u ∉ Submodule.span ℝ {b 0} → ‖b 1‖ ≤ ‖u‖)
    (A : Finset L) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖(a : E)‖ ≤ R)
    (hsmall : R < ‖b 1‖) (hone : ‖b 0‖ ≤ R) :
    (A.card : ℝ) ≤ 3 * R / ‖b 0‖ := by
  have h := ((plane_lattice_count L b hbL hfirst hsecond A R hR hA).2 hsmall).2
  have hpos : 0 < ‖b 0‖ := norm_pos_iff.mpr (b.ne_zero 0)
  have hratio : 1 ≤ R / ‖b 0‖ := (le_div_iff₀ hpos).mpr (by simpa using hone)
  calc
    (A.card : ℝ) ≤ 1 + 2 * R / ‖b 0‖ := h
    _ ≤ 3 * R / ‖b 0‖ := by
      simp only [mul_div_assoc]
      linarith

omit [MeasurableSpace E] [BorelSpace E] in

theorem exists_successive_plane_basis
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : Module.finrank ℝ E = 2) :
    ∃ b : Module.Basis (Fin 2) ℝ E,
      (∀ i, b i ∈ L) ∧
      (∀ u ∈ L, u ≠ 0 → ‖b 0‖ ≤ ‖u‖) ∧
      (∀ u ∈ L, u ∉ Submodule.span ℝ {b 0} → ‖b 1‖ ≤ ‖u‖) := by
  obtain ⟨v, hv⟩ := SuccessiveVectors.exists_successive L 2 (by omega)
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv.independent (by simp [hdim])
  have hb : (b : Fin 2 → E) = v := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hzero : SuccessiveVectors.earlier v 0 = ∅ := by
    simp [SuccessiveVectors.earlier]
  have hone : SuccessiveVectors.earlier v 1 = {v 0} := by
    simp [SuccessiveVectors.earlier]
  refine ⟨b, ?_, ?_, ?_⟩
  · simpa only [hb] using hv.mem_lattice
  · intro u hu hne
    rw [hb]
    apply hv.minimal 0 u hu
    simpa only [hzero, Submodule.span_empty, Submodule.mem_bot] using hne
  · intro u hu hout
    rw [hb] at hout ⊢
    apply hv.minimal 1 u hu
    simpa only [hone] using hout

theorem exists_plane_lattice_count
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : Module.finrank ℝ E = 2) :
    ∃ b : Module.Basis (Fin 2) ℝ E,
      (∀ i, b i ∈ L) ∧ 0 < ‖b 0‖ ∧ ‖b 0‖ ≤ ‖b 1‖ ∧
      ∀ (A : Finset L) (R : ℝ), 0 ≤ R →
        (∀ a ∈ A, ‖(a : E)‖ ≤ R) →
        (‖b 1‖ ≤ R →
          (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L) ∧
        (R < ‖b 1‖ →
          (∀ a ∈ A, ∃ z : ℤ, (a : E) = (z : ℝ) • b 0) ∧
          (A.card : ℝ) ≤ 1 + 2 * R / ‖b 0‖) := by
  obtain ⟨b, hbL, hfirst, hsecond⟩ := exists_successive_plane_basis L hdim
  refine ⟨b, hbL, norm_pos_iff.mpr (b.ne_zero 0),
    hfirst (b 1) (hbL 1) (b.ne_zero 1), ?_⟩
  intro A R hR hA
  exact plane_lattice_count L b hbL hfirst hsecond A R hR hA

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

lemma isSuccessive_of_plane_minima
    (L : Submodule ℤ E) (b : Module.Basis (Fin 2) ℝ E)
    (hbL : ∀ i, b i ∈ L)
    (hfirst : ∀ u ∈ L, u ≠ 0 → ‖b 0‖ ≤ ‖u‖)
    (hsecond : ∀ u ∈ L, u ∉ Submodule.span ℝ {b 0} → ‖b 1‖ ≤ ‖u‖) :
    SuccessiveVectors.IsSuccessive L b := by
  refine ⟨hbL, b.linearIndependent, ?_⟩
  intro i u hu hout
  fin_cases i
  · apply hfirst u hu
    simpa [SuccessiveVectors.earlier] using hout
  · apply hsecond u hu
    simpa [SuccessiveVectors.earlier] using hout

theorem plane_covolume_bounds
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E) (hbL : ∀ i, b i ∈ L)
    (hfirst : ∀ u ∈ L, u ≠ 0 → ‖b 0‖ ≤ ‖u‖)
    (hsecond : ∀ u ∈ L, u ∉ Submodule.span ℝ {b 0} → ‖b 1‖ ≤ ‖u‖) :
    ZLattice.covolume L ≤ ‖b 0‖ * ‖b 1‖ ∧
      ‖b 0‖ * ‖b 1‖ ≤ 2 * ZLattice.covolume L ∧
      ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≤ 2 := by
  have hs := isSuccessive_of_plane_minima L b hbL hfirst hsecond
  have h := SuccessiveEstimates.successive_basis_estimates (by decide : 0 < 2)
    L b hbL hs.minimal
  simpa only [Fin.prod_univ_two, Nat.cast_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    using h

theorem exists_plane_lattice_estimates
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : Module.finrank ℝ E = 2) :
    ∃ b : Module.Basis (Fin 2) ℝ E,
      SuccessiveVectors.IsSuccessive L b ∧
      ZLattice.covolume L ≤ ‖b 0‖ * ‖b 1‖ ∧
      ‖b 0‖ * ‖b 1‖ ≤ 2 * ZLattice.covolume L ∧
      ∀ (A : Finset L) (R : ℝ), 0 ≤ R →
        (∀ a ∈ A, ‖(a : E)‖ ≤ R) →
        (‖b 1‖ ≤ R →
          (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L) ∧
        (R < ‖b 1‖ →
          (∀ a ∈ A, ∃ z : ℤ, (a : E) = (z : ℝ) • b 0) ∧
          (A.card : ℝ) ≤ 1 + 2 * R / ‖b 0‖) := by
  obtain ⟨b, hbL, hfirst, hsecond⟩ := exists_successive_plane_basis L hdim
  have hb := isSuccessive_of_plane_minima L b hbL hfirst hsecond
  obtain ⟨hlower, hupper, _⟩ := plane_covolume_bounds L b hbL hfirst hsecond
  refine ⟨b, hb, hlower, hupper, ?_⟩
  intro A R hR hA
  exact plane_lattice_count L b hbL hfirst hsecond A R hR hA

end Problem355.PlaneCount

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SuccessiveMinima ===
section

namespace OAI


namespace Problem355.SuccessiveMinima

open Module
open scoped BigOperators

theorem exists_basis_product_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 0 < finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
      SuccessiveVectors.IsSuccessive L b ∧
      (∏ i, ‖b i‖) ≤ Real.sqrt (finrank ℝ E) ^ finrank ℝ E * ZLattice.covolume L := by
  obtain ⟨b, hb⟩ := SuccessiveVectors.exists_successive_basis L
  refine ⟨b, hb, ?_⟩
  apply SuccessiveBox.successive_norm_product_le hn (by simp) L b
    hb.norm_pos hb.monotone_norm
  intro j x hx hxspan
  exact hb.minimal j x hx hxspan

theorem product_bound_of_successive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℝ E) (hb : SuccessiveVectors.IsSuccessive L b) :
    (∏ i, ‖b i‖) ≤ Real.sqrt n ^ n * ZLattice.covolume L := by
  apply SuccessiveBox.successive_norm_product_le hn
    (finrank_eq_card_basis b) L b hb.norm_pos hb.monotone_norm
  intro j x hx hxspan
  exact hb.minimal j x hx hxspan

end Problem355.SuccessiveMinima

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PlaneRadius ===
section

namespace OAI


namespace Problem355.PlaneRadius

open Module

theorem exists_short_basis_of_minimum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {δ : ℝ} (hδ : 0 < δ)
    (hminimum : ∀ x ∈ L, x ≠ 0 → δ ≤ ‖x‖) :
    ∃ b : Basis (Fin 2) ℝ E,
      (∀ i, b i ∈ L) ∧ (∀ i, ‖b i‖ ≤ 2 * ZLattice.covolume L / δ) := by
  have hex := SuccessiveMinima.exists_basis_product_bound (L := L)
    (show 0 < finrank ℝ E by omega)
  rw [hdim] at hex
  obtain ⟨b, hb, hp⟩ := hex
  have hp' : ‖b 0‖ * ‖b 1‖ ≤ 2 * ZLattice.covolume L := by
    simpa only [Fin.prod_univ_two, Nat.cast_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hp
  have hzero : δ ≤ ‖b 0‖ := hminimum (b 0) (hb.mem_lattice 0) (b.ne_zero 0)
  have hmono : ‖b 0‖ ≤ ‖b 1‖ := hb.monotone_norm (by decide)
  have hone : ‖b 1‖ ≤ 2 * ZLattice.covolume L / δ := by
    apply (le_div_iff₀ hδ).mpr
    nlinarith [norm_nonneg (b 1)]
  refine ⟨b, hb.mem_lattice, ?_⟩
  intro i
  fin_cases i
  · exact hmono.trans hone
  · exact hone

theorem card_le_of_covolume_radius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {δ R : ℝ} (hδ : 0 < δ)
    (hminimum : ∀ x ∈ L, x ≠ 0 → δ ≤ ‖x‖)
    (hR : 2 * ZLattice.covolume L / δ ≤ R)
    (A : Finset L) (c : E)
    (hA : ∀ x ∈ A, (x : E) ∈ Metric.closedBall c R) :
    (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
  obtain ⟨b, hbL, hb⟩ := exists_short_basis_of_minimum hdim L hδ hminimum
  have hR0 : 0 ≤ R := (norm_nonneg (b 0)).trans ((hb 0).trans hR)
  exact LatticePacking.plane_card_le_of_short_basis L b hbL A c R hR0 hA
    (fun i => (hb i).trans hR)

end Problem355.PlaneRadius

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PrimitiveVector ===
section

namespace OAI


namespace Problem355.PrimitiveVector

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem exists_factorization (x : ι → ℤ) (hx : x ≠ 0) :
    ∃ (g : ℤ) (y z : ι → ℤ),
      0 < g ∧ (∀ i, x i = g * y i) ∧ (∑ i, y i * z i = 1) ∧
      (∀ i, |y i| ≤ |x i|) ∧ (∀ i, y i = 0 ↔ x i = 0) := by
  classical
  have hxi : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hxi
  let g : ℤ := Finset.univ.gcd x
  have hg_nonneg : 0 ≤ g :=
    Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  have hg_ne : g ≠ 0 := by
    intro hg
    exact hi ((Finset.gcd_eq_zero_iff.mp hg) i (Finset.mem_univ i))
  have hg_pos : 0 < g := lt_of_le_of_ne hg_nonneg (Ne.symm hg_ne)
  obtain ⟨y, hxy, hy⟩ := Finset.extract_gcd x
    (show (Finset.univ : Finset ι).Nonempty from ⟨i, Finset.mem_univ i⟩)
  have hfactor : ∀ i, x i = g * y i := fun i => hxy i (Finset.mem_univ i)
  obtain ⟨z, hz⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset ι) y
  have hbezout : ∑ i, y i * z i = 1 := by
    simpa only [hy] using hz.symm
  refine ⟨g, y, z, hg_pos, hfactor, hbezout, ?_, ?_⟩
  · intro j
    rw [hfactor j, abs_mul, abs_of_pos hg_pos]
    have hg_one : 1 ≤ g := hg_pos
    nlinarith [abs_nonneg (y j)]
  · intro j
    rw [hfactor j]
    simp [hg_ne]

theorem dot_eq_zero_of_factor {g : ℤ} (hg : g ≠ 0)
    {x y : ι → ℤ} (hxy : ∀ i, x i = g * y i)
    (a : ι → ℤ) (ha : ∑ i, a i * x i = 0) :
    ∑ i, a i * y i = 0 := by
  have hmul : g * (∑ i, a i * y i) = 0 := by
    calc
      _ = ∑ i, a i * x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hxy i]
        ring
      _ = 0 := ha
  exact (mul_eq_zero.mp hmul).resolve_left hg

theorem exists_factorization_mem_ker {κ : Type*}
    (A : Matrix κ ι ℤ) (x : ι → ℤ) (hx : x ≠ 0)
    (hAx : A.mulVec x = 0) :
    ∃ (g : ℤ) (y z : ι → ℤ),
      0 < g ∧ (∀ i, x i = g * y i) ∧ (∑ i, y i * z i = 1) ∧
      (∀ i, |y i| ≤ |x i|) ∧ (∀ i, y i = 0 ↔ x i = 0) ∧
      A.mulVec y = 0 := by
  obtain ⟨g, y, z, hg, hxy, hyz, hbound, hzero⟩ := exists_factorization x hx
  refine ⟨g, y, z, hg, hxy, hyz, hbound, hzero, ?_⟩
  funext k
  apply dot_eq_zero_of_factor hg.ne' hxy (A k)
  exact congrFun hAx k

end Problem355.PrimitiveVector

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ShortestIntegralVector ===
section

namespace OAI


namespace Problem355.IntegralMinima

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def toEuclidean (x : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

def normSq (x : ι → ℤ) : ℕ := ∑ i, (x i).natAbs ^ 2

lemma norm_sq_eq (x : ι → ℤ) :
    ‖toEuclidean x‖ ^ 2 = (normSq x : ℝ) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [toEuclidean, PiLp.toLp_apply, normSq, Nat.cast_sum, Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i _
  have habs : ((x i).natAbs : ℝ) = |(x i : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (x i))
  rw [habs, sq_abs]

lemma norm_le_norm_iff (x y : ι → ℤ) :
    ‖toEuclidean x‖ ≤ ‖toEuclidean y‖ ↔ normSq x ≤ normSq y := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
  exact Nat.cast_le

theorem exists_shortest (S : Set (ι → ℤ)) (hS : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ‖toEuclidean x‖ ≤ ‖toEuclidean y‖ := by
  classical
  have hex : ∃ n : ℕ, ∃ x ∈ S, normSq x = n := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨normSq x, x, hx, rfl⟩
  obtain ⟨x, hx, hn⟩ := Nat.find_spec hex
  refine ⟨x, hx, fun y hy => (norm_le_norm_iff x y).mpr ?_⟩
  rw [hn]
  exact Nat.find_min' hex ⟨y, hy, rfl⟩

theorem one_le_norm {x : ι → ℤ} (hx : x ≠ 0) :
    1 ≤ ‖toEuclidean x‖ := by
  classical
  have hxi : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hxi
  have hi_pos : 0 < (x i).natAbs := Int.natAbs_pos.mpr hi
  have hsq : 1 ≤ (x i).natAbs ^ 2 := Nat.pow_pos hi_pos
  have hsum : (x i).natAbs ^ 2 ≤ normSq x := by
    exact Finset.single_le_sum (f := fun j => (x j).natAbs ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hnormSq : (1 : ℝ) ≤ normSq x := by exact_mod_cast hsq.trans hsum
  have hnorm := norm_sq_eq x
  nlinarith [norm_nonneg (toEuclidean x)]

theorem exists_shortest_outside (S : Set (ι → ℤ))
    (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (h : ∃ x ∈ S, toEuclidean x ∉ W) :
    ∃ x ∈ S, toEuclidean x ∉ W ∧ 1 ≤ ‖toEuclidean x‖ ∧
      ∀ y ∈ S, toEuclidean y ∉ W → ‖toEuclidean x‖ ≤ ‖toEuclidean y‖ := by
  obtain ⟨x, hx, hmin⟩ := exists_shortest
    {x ∈ S | toEuclidean x ∉ W} h
  have hne : x ≠ 0 := by
    intro hzero
    apply hx.2
    have hz : toEuclidean x = 0 := by
      ext i
      simp [toEuclidean, hzero]
    rw [hz]
    exact W.zero_mem
  exact ⟨x, hx.1, hx.2, one_le_norm hne, fun y hy hW => hmin y ⟨hy, hW⟩⟩

theorem exists_shortest_outside_of_independent
    {α β : Type*} [Fintype α] [Fintype β]
    (S : Set (ι → ℤ)) (f : α → ι → ℤ)
    (hfmem : ∀ i, f i ∈ S)
    (hfind : LinearIndependent ℝ (fun i => toEuclidean (f i)))
    (w : β → EuclideanSpace ℝ ι)
    (hcard : Fintype.card β < Fintype.card α)
    (R : ℝ) (hR : ∀ i, ‖toEuclidean (f i)‖ ≤ R) :
    ∃ x ∈ S, toEuclidean x ∉ Submodule.span ℝ (Set.range w) ∧
      1 ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ R ∧
      ∀ y ∈ S, toEuclidean y ∉ Submodule.span ℝ (Set.range w) →
        ‖toEuclidean x‖ ≤ ‖toEuclidean y‖ := by
  classical
  have hex : ∃ i, toEuclidean (f i) ∉ Submodule.span ℝ (Set.range w) := by
    by_contra! hall
    have hs : Submodule.span ℝ (Set.range (fun i => toEuclidean (f i))) ≤
        Submodule.span ℝ (Set.range w) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hall i
    have hd : Fintype.card α ≤ Fintype.card β := calc
      _ = Module.finrank ℝ (Submodule.span ℝ
          (Set.range (fun i => toEuclidean (f i)))) :=
        (finrank_span_eq_card hfind).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range w)) :=
        Submodule.finrank_mono hs
      _ ≤ Fintype.card β := finrank_range_le_card w
    exact (not_le_of_gt hcard) hd
  obtain ⟨i, hi⟩ := hex
  obtain ⟨x, hx, hxout, hxone, hxmin⟩ := exists_shortest_outside S
    (Submodule.span ℝ (Set.range w)) ⟨f i, hfmem i, hi⟩
  exact ⟨x, hx, hxout, hxone, (hxmin (f i) (hfmem i) hi).trans (hR i), hxmin⟩

theorem shortest_kernel_has_bezout {κ : Type*}
    (A : Matrix κ ι ℤ) (x : ι → ℤ) (hx : x ≠ 0)
    (hAx : A.mulVec x = 0)
    (hmin : ∀ y : ι → ℤ, y ≠ 0 → A.mulVec y = 0 →
      ‖toEuclidean x‖ ≤ ‖toEuclidean y‖) :
    ∃ z : ι → ℤ, ∑ i, x i * z i = 1 := by
  obtain ⟨g, y, z, hg, hxy, hyz, _, hzero, hAy⟩ :=
    PrimitiveVector.exists_factorization_mem_ker A x hx hAx
  have hyne : y ≠ 0 := by
    intro hy
    apply hx
    funext i
    rw [hxy i]
    simp [hy]
  have heq : toEuclidean x = (g : ℝ) • toEuclidean y := by
    ext i
    simp only [toEuclidean, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hxy i, Int.cast_mul]
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hnorm := hmin y hyne hAy
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hgR] at hnorm
  have hypos : 0 < ‖toEuclidean y‖ := lt_of_lt_of_le zero_lt_one (one_le_norm hyne)
  have hgleR : (g : ℝ) ≤ 1 := by nlinarith
  have hgle : g ≤ 1 := by exact_mod_cast hgleR
  have hgone : g = 1 := by omega
  refine ⟨z, ?_⟩
  simpa only [hxy, hgone, one_mul] using hyz

end Problem355.IntegralMinima

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegerPlaneEstimates ===
section

namespace OAI


noncomputable section

namespace Problem355.IntegerPlaneEstimates

open Module Matrix IntegralPlaneLattice

abbrev Vec := Fin 3 → ℤ

@[simp] lemma castVec_zero : castVec (0 : Vec) = 0 := by
  ext i
  simp [castVec]

def toLattice (y v : Vec) (hv : y ⬝ᵥ v = 0) : lattice y :=
  kernelMap y ⟨v, hv⟩

@[simp] lemma toLattice_coe (y v : Vec) (hv : y ⬝ᵥ v = 0) :
    ((toLattice y v hv : plane y) : Ambient) = castVec v := rfl

@[simp] lemma norm_toLattice (y v : Vec) (hv : y ⬝ᵥ v = 0) :
    ‖(toLattice y v hv : plane y)‖ = ‖LatticeBox.realVector v‖ := rfl

lemma toLattice_injective (y v w : Vec) (hv : y ⬝ᵥ v = 0) (hw : y ⬝ᵥ w = 0)
    (h : toLattice y v hv = toLattice y w hw) : v = w := by
  exact congrArg Subtype.val (kernelMap_injective y h)

def liftFinset (y : Vec) (S : Finset Vec) (hS : ∀ v ∈ S, y ⬝ᵥ v = 0) :
    Finset (lattice y) :=
  S.attach.map ⟨fun v : {v // v ∈ S} => toLattice y v (hS v v.property), by
    intro v w h
    apply Subtype.ext
    exact toLattice_injective y v w _ _ h⟩

@[simp] lemma card_liftFinset (y : Vec) (S : Finset Vec)
    (hS : ∀ v ∈ S, y ⬝ᵥ v = 0) :
    (liftFinset y S hS).card = S.card := by simp [liftFinset]

lemma norm_liftFinset_le (y : Vec) (S : Finset Vec)
    (hS : ∀ v ∈ S, y ⬝ᵥ v = 0) (R : ℝ)
    (hR : ∀ v ∈ S, ‖LatticeBox.realVector v‖ ≤ R) :
    ∀ a ∈ liftFinset y S hS, ‖(a : plane y)‖ ≤ R := by
  intro a ha
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp ha
  exact hR v v.property

lemma one_le_norm_of_int_ne_zero (v : Vec) (hv : v ≠ 0) :
    1 ≤ ‖LatticeBox.realVector v‖ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have habs : (1 : ℤ) ≤ |v i| := Int.one_le_abs hi
  have hreal : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast habs
  exact hreal.trans (LatticeBox.abs_coord_le_norm v i)

lemma one_le_norm_of_lattice_ne_zero (y : Vec) (v : plane y)
    (hv : v ∈ lattice y) (hne : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨w, hw⟩ := kernelMap_surjective y ⟨v, hv⟩
  have hcast : castVec (w : Vec) = (v : Ambient) :=
    congrArg (fun a : lattice y => ((a : plane y) : Ambient)) hw
  have hwne : (w : Vec) ≠ 0 := by
    intro hzero
    apply hne
    apply Subtype.ext
    rw [← hcast, hzero]
    ext i
    simp [castVec]
  have hn := one_le_norm_of_int_ne_zero w hwne
  change 1 ≤ ‖(v : Ambient)‖
  rw [← hcast]
  exact hn

def successiveBasis (y z : Vec) (hz : y ⬝ᵥ z = 1) : Basis (Fin 2) ℝ (plane y) := by
  letI := isZLattice y z hz
  exact Classical.choose (PlaneCount.exists_successive_plane_basis (lattice y)
    (plane_finrank y z hz))

lemma successiveBasis_spec (y z : Vec) (hz : y ⬝ᵥ z = 1) :
    (∀ i, successiveBasis y z hz i ∈ lattice y) ∧
    (∀ v ∈ lattice y, v ≠ 0 → ‖successiveBasis y z hz 0‖ ≤ ‖v‖) ∧
    (∀ v ∈ lattice y, v ∉ Submodule.span ℝ {successiveBasis y z hz 0} →
      ‖successiveBasis y z hz 1‖ ≤ ‖v‖) := by
  let := isZLattice y z hz
  exact Classical.choose_spec (PlaneCount.exists_successive_plane_basis (lattice y)
    (plane_finrank y z hz))

def first (y z : Vec) (hz : y ⬝ᵥ z = 1) : ℝ := ‖successiveBasis y z hz 0‖
def second (y z : Vec) (hz : y ⬝ᵥ z = 1) : ℝ := ‖successiveBasis y z hz 1‖

lemma one_le_first (y z : Vec) (hz : y ⬝ᵥ z = 1) : 1 ≤ first y z hz :=
  one_le_norm_of_lattice_ne_zero y _ ((successiveBasis_spec y z hz).1 0)
    (by exact (successiveBasis y z hz).ne_zero 0)

lemma first_le_second (y z : Vec) (hz : y ⬝ᵥ z = 1) :
    first y z hz ≤ second y z hz :=
  (successiveBasis_spec y z hz).2.1 _ ((successiveBasis_spec y z hz).1 1)
    ((successiveBasis y z hz).ne_zero 1)

def fromLattice (y : Vec) (v : lattice y) : Vec :=
  ((kernelEquiv y).symm v : integerPlane y)

lemma fromLattice_dot (y : Vec) (v : lattice y) : y ⬝ᵥ fromLattice y v = 0 :=
  ((kernelEquiv y).symm v).property

lemma cast_fromLattice (y : Vec) (v : lattice y) :
    castVec (fromLattice y v) = ((v : plane y) : Ambient) := by
  exact congrArg (fun a : lattice y => ((a : plane y) : Ambient))
    ((kernelEquiv y).apply_symm_apply v)

lemma toLattice_ne_zero (y v : Vec) (hv : y ⬝ᵥ v = 0) (hne : v ≠ 0) :
    (toLattice y v hv : plane y) ≠ 0 := by
  intro h
  apply hne
  have he : toLattice y v hv = toLattice y 0 (by simp) := by
    apply Subtype.ext
    apply Subtype.ext
    simpa only [toLattice_coe, castVec_zero, Submodule.coe_zero] using congrArg Subtype.val h
  exact toLattice_injective y v 0 hv (by simp) he

lemma first_le_norm (y z : Vec) (hz : y ⬝ᵥ z = 1)
    (v : Vec) (hv : y ⬝ᵥ v = 0) (hne : v ≠ 0) :
    first y z hz ≤ ‖LatticeBox.realVector v‖ := by
  have h := (successiveBasis_spec y z hz).2.1
    (toLattice y v hv : plane y) (toLattice y v hv).property
    (toLattice_ne_zero y v hv hne)
  rw [norm_toLattice] at h
  exact h

theorem exists_shortest_integer (y z : Vec) (hz : y ⬝ᵥ z = 1) :
    ∃ v : Vec, v ≠ 0 ∧ y ⬝ᵥ v = 0 ∧
      ‖LatticeBox.realVector v‖ = first y z hz := by
  let a : lattice y := ⟨successiveBasis y z hz 0, (successiveBasis_spec y z hz).1 0⟩
  refine ⟨fromLattice y a, ?_, fromLattice_dot y a, ?_⟩
  · intro hzero
    have hcast := cast_fromLattice y a
    rw [hzero] at hcast
    have hb : successiveBasis y z hz 0 = 0 := by
      apply Subtype.ext
      simpa only [a, castVec_zero, Submodule.coe_zero] using hcast.symm
    exact (successiveBasis y z hz).ne_zero 0 hb
  · change ‖castVec (fromLattice y a)‖ = ‖successiveBasis y z hz 0‖
    rw [cast_fromLattice]
    rfl

theorem product_bounds (y z : Vec) (hz : y ⬝ᵥ z = 1) :
    ZLattice.covolume (lattice y) ≤ first y z hz * second y z hz ∧
    first y z hz * second y z hz ≤ 2 * ZLattice.covolume (lattice y) := by
  let := isZLattice y z hz
  obtain ⟨hb, hf, hs⟩ := successiveBasis_spec y z hz
  exact (PlaneCount.plane_covolume_bounds (lattice y) (successiveBasis y z hz)
    hb hf hs).imp_right And.left

theorem plane_counts (y z : Vec) (hz : y ⬝ᵥ z = 1)
    (S : Finset Vec) (hS : ∀ v ∈ S, y ⬝ᵥ v = 0)
    (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ v ∈ S, ‖LatticeBox.realVector v‖ ≤ R) :
    (second y z hz ≤ R →
      (S.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume (lattice y)) ∧
    (R < second y z hz → (S.card : ℝ) ≤ 1 + 2 * R / first y z hz) := by
  let := isZLattice y z hz
  obtain ⟨hb, hf, hs⟩ := successiveBasis_spec y z hz
  have h := PlaneCount.plane_lattice_count (lattice y) (successiveBasis y z hz)
    hb hf hs (liftFinset y S hS) R hR (norm_liftFinset_le y S hS R hbound)
  constructor
  · intro hlarge
    simpa only [card_liftFinset] using h.1 hlarge
  · intro hsmall
    simpa only [card_liftFinset, first] using (h.2 hsmall).2

theorem count_of_covolume_radius (y z : Vec) (hz : y ⬝ᵥ z = 1)
    (S : Finset Vec) (hS : ∀ v ∈ S, y ⬝ᵥ v = 0)
    (R : ℝ) (hR : 2 * ZLattice.covolume (lattice y) ≤ R)
    (hbound : ∀ v ∈ S, ‖LatticeBox.realVector v‖ ≤ R) :
    (S.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume (lattice y) := by
  let := isZLattice y z hz
  have h := PlaneRadius.card_le_of_covolume_radius (plane_finrank y z hz)
    (lattice y) (by norm_num : (0 : ℝ) < 1)
    (one_le_norm_of_lattice_ne_zero y) (by simpa using hR)
    (liftFinset y S hS) 0 (by
      intro a ha
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using
        norm_liftFinset_le y S hS R hbound a ha)
  simpa only [card_liftFinset] using h

theorem exists_primitive_shortest_integer (y z : Vec) (hz : y ⬝ᵥ z = 1) :
    ∃ v : Vec, v ≠ 0 ∧ y ⬝ᵥ v = 0 ∧
      ‖LatticeBox.realVector v‖ = first y z hz ∧ ∃ w : Vec, v ⬝ᵥ w = 1 := by
  obtain ⟨v, hv, hyv, hnorm⟩ := exists_shortest_integer y z hz
  have hker : Matrix.mulVec (fun _ : Unit => y) v = 0 := by
    funext i
    exact hyv
  obtain ⟨w, hw⟩ := IntegralMinima.shortest_kernel_has_bezout
    (fun _ : Unit => y) v hv hker (by
      intro u hu hku
      change ‖LatticeBox.realVector v‖ ≤ ‖LatticeBox.realVector u‖
      rw [hnorm]
      exact first_le_norm y z hz u (congrFun hku ()) hu)
  exact ⟨v, hv, hyv, hnorm, w, hw⟩

theorem second_le_of_independent (y z : Vec) (hz : y ⬝ᵥ z = 1)
    (w : Fin 2 → Vec) (hw : ∀ i, y ⬝ᵥ w i = 0)
    (hind : LinearIndependent ℝ (fun i => LatticeBox.realVector (w i)))
    (R : ℝ) (hR : ∀ i, ‖LatticeBox.realVector (w i)‖ ≤ R) :
    second y z hz ≤ R := by
  let f : Fin 2 → plane y := fun i => toLattice y (w i) (hw i)
  have hfind : LinearIndependent ℝ f := by
    apply LinearIndependent.of_comp (plane y).subtype
    exact hind
  have hex : ∃ i, f i ∉ Submodule.span ℝ {successiveBasis y z hz 0} := by
    by_contra! hall
    have hle : Submodule.span ℝ (Set.range f) ≤
        Submodule.span ℝ {successiveBasis y z hz 0} := by
      apply Submodule.span_le.mpr
      rintro u ⟨i, rfl⟩
      exact hall i
    have hd := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hfind,
      finrank_span_singleton ((successiveBasis y z hz).ne_zero 0)] at hd
    norm_num at hd
  obtain ⟨i, hi⟩ := hex
  have hmin := (successiveBasis_spec y z hz).2.2 (f i)
    (toLattice y (w i) (hw i)).property hi
  exact hmin.trans (hR i)

theorem thin_count (y z : Vec) (hz : y ⬝ᵥ z = 1)
    (S : Finset Vec) (hS : ∀ v ∈ S, y ⬝ᵥ v = 0)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ v ∈ S, ‖LatticeBox.realVector v‖ ≤ R)
    (hsmall : R < second y z hz) (hone : first y z hz ≤ R) :
    (S.card : ℝ) ≤ 3 * R / first y z hz := by
  have h := (plane_counts y z hz S hS R hR hbound).2 hsmall
  have hp : 0 < first y z hz := lt_of_lt_of_le zero_lt_one (one_le_first y z hz)
  have hr : 1 ≤ R / first y z hz := (le_div_iff₀ hp).mpr (by simpa using hone)
  calc
    (S.card : ℝ) ≤ 1 + 2 * R / first y z hz := h
    _ ≤ 3 * R / first y z hz := by
      simp only [mul_div_assoc]
      linarith

end Problem355.IntegerPlaneEstimates

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ShortKernelVectors ===
section

namespace OAI


namespace Problem355.ShortKernelVectors

theorem pair_independent_of_coordinates {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) (i j : ι)
    (hu : u i ≠ 0) (hv : v i = 0) (hvj : v j ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  apply linearIndependent_fin2.mpr
  change v ≠ 0 ∧ ∀ a : ℝ, a • v ≠ u
  constructor
  · intro h
    apply hvj
    simp only [h, PiLp.zero_apply]
  · intro a h
    have hi := congrArg (fun x : EuclideanSpace ℝ ι => x i) h
    simp only [PiLp.smul_apply, smul_eq_mul, hv, mul_zero] at hi
    exact hu hi.symm

theorem short_kernel_pair_zero (x : Fin 3 → ℤ) (hx : x 0 ≠ 0) :
    ∃ u v : Fin 3 → ℤ,
      dotProduct x u = 0 ∧ dotProduct x v = 0 ∧
      LinearIndependent ℝ ![IntegralMinima.toEuclidean u, IntegralMinima.toEuclidean v] ∧
      ‖IntegralMinima.toEuclidean u‖ ≤ ‖IntegralMinima.toEuclidean x‖ ∧
      ‖IntegralMinima.toEuclidean v‖ ≤ ‖IntegralMinima.toEuclidean x‖ := by
  let u : Fin 3 → ℤ := ![-x 1, x 0, 0]
  let v : Fin 3 → ℤ := ![-x 2, 0, x 0]
  have hxR : (x 0 : ℝ) ≠ 0 := by exact_mod_cast hx
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u, dotProduct, Fin.sum_univ_three]
    ring
  · simp [v, dotProduct, Fin.sum_univ_three]
    ring
  · apply pair_independent_of_coordinates (IntegralMinima.toEuclidean u) (IntegralMinima.toEuclidean v) 1 2
    · simpa [IntegralMinima.toEuclidean, u] using hxR
    · simp [IntegralMinima.toEuclidean, v]
    · simpa [IntegralMinima.toEuclidean, v] using hxR
  · have hsq : ‖IntegralMinima.toEuclidean u‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, u]; nlinarith [sq_nonneg (x 2 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean u), norm_nonneg (IntegralMinima.toEuclidean x)]
  · have hsq : ‖IntegralMinima.toEuclidean v‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, v]; nlinarith [sq_nonneg (x 1 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean v), norm_nonneg (IntegralMinima.toEuclidean x)]

theorem short_kernel_pair_one (x : Fin 3 → ℤ) (hx : x 1 ≠ 0) :
    ∃ u v : Fin 3 → ℤ,
      dotProduct x u = 0 ∧ dotProduct x v = 0 ∧
      LinearIndependent ℝ ![IntegralMinima.toEuclidean u, IntegralMinima.toEuclidean v] ∧
      ‖IntegralMinima.toEuclidean u‖ ≤ ‖IntegralMinima.toEuclidean x‖ ∧
      ‖IntegralMinima.toEuclidean v‖ ≤ ‖IntegralMinima.toEuclidean x‖ := by
  let u : Fin 3 → ℤ := ![x 1, -x 0, 0]
  let v : Fin 3 → ℤ := ![0, -x 2, x 1]
  have hxR : (x 1 : ℝ) ≠ 0 := by exact_mod_cast hx
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u, dotProduct, Fin.sum_univ_three]
    ring
  · simp [v, dotProduct, Fin.sum_univ_three]
    ring
  · apply pair_independent_of_coordinates (IntegralMinima.toEuclidean u) (IntegralMinima.toEuclidean v) 0 2
    · simpa [IntegralMinima.toEuclidean, u] using hxR
    · simp [IntegralMinima.toEuclidean, v]
    · simpa [IntegralMinima.toEuclidean, v] using hxR
  · have hsq : ‖IntegralMinima.toEuclidean u‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, u]; nlinarith [sq_nonneg (x 2 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean u), norm_nonneg (IntegralMinima.toEuclidean x)]
  · have hsq : ‖IntegralMinima.toEuclidean v‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, v]; nlinarith [sq_nonneg (x 0 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean v), norm_nonneg (IntegralMinima.toEuclidean x)]

theorem short_kernel_pair_two (x : Fin 3 → ℤ) (hx : x 2 ≠ 0) :
    ∃ u v : Fin 3 → ℤ,
      dotProduct x u = 0 ∧ dotProduct x v = 0 ∧
      LinearIndependent ℝ ![IntegralMinima.toEuclidean u, IntegralMinima.toEuclidean v] ∧
      ‖IntegralMinima.toEuclidean u‖ ≤ ‖IntegralMinima.toEuclidean x‖ ∧
      ‖IntegralMinima.toEuclidean v‖ ≤ ‖IntegralMinima.toEuclidean x‖ := by
  let u : Fin 3 → ℤ := ![x 2, 0, -x 0]
  let v : Fin 3 → ℤ := ![0, x 2, -x 1]
  have hxR : (x 2 : ℝ) ≠ 0 := by exact_mod_cast hx
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u, dotProduct, Fin.sum_univ_three]
    ring
  · simp [v, dotProduct, Fin.sum_univ_three]
    ring
  · apply pair_independent_of_coordinates (IntegralMinima.toEuclidean u) (IntegralMinima.toEuclidean v) 0 1
    · simpa [IntegralMinima.toEuclidean, u] using hxR
    · simp [IntegralMinima.toEuclidean, v]
    · simpa [IntegralMinima.toEuclidean, v] using hxR
  · have hsq : ‖IntegralMinima.toEuclidean u‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, u]; nlinarith [sq_nonneg (x 1 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean u), norm_nonneg (IntegralMinima.toEuclidean x)]
  · have hsq : ‖IntegralMinima.toEuclidean v‖ ^ 2 ≤ ‖IntegralMinima.toEuclidean x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, IntegralMinima.toEuclidean,
        Fin.sum_univ_three, v]; nlinarith [sq_nonneg (x 0 : ℝ)]
    nlinarith [norm_nonneg (IntegralMinima.toEuclidean v), norm_nonneg (IntegralMinima.toEuclidean x)]

theorem exists_short_kernel_pair (x : Fin 3 → ℤ) (hx : x ≠ 0) :
    ∃ u v : Fin 3 → ℤ,
      dotProduct x u = 0 ∧ dotProduct x v = 0 ∧
      LinearIndependent ℝ ![IntegralMinima.toEuclidean u, IntegralMinima.toEuclidean v] ∧
      ‖IntegralMinima.toEuclidean u‖ ≤ ‖IntegralMinima.toEuclidean x‖ ∧
      ‖IntegralMinima.toEuclidean v‖ ≤ ‖IntegralMinima.toEuclidean x‖ := by
  by_cases h0 : x 0 ≠ 0
  · exact short_kernel_pair_zero x h0
  by_cases h1 : x 1 ≠ 0
  · exact short_kernel_pair_one x h1
  have h2 : x 2 ≠ 0 := by
    intro h2
    apply hx
    funext i
    fin_cases i <;> simp_all
  exact short_kernel_pair_two x h2

end Problem355.ShortKernelVectors

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AnisotropicPlaneData ===
section

namespace OAI


noncomputable section

namespace Problem355.Anisotropic

open Matrix
open scoped Matrix
open PrimitiveNormal IntegerPlaneEstimates

lemma independent_realVector_of_cross_ne_zero (u v : IntVector)
    (huv : u ⨯₃ v ≠ 0) :
    LinearIndependent ℝ (fun i : Fin 2 => LatticeBox.realVector (![u, v] i)) := by
  let uR : Fin 3 → ℝ := fun i => (u i : ℝ)
  let vR : Fin 3 → ℝ := fun i => (v i : ℝ)
  have hcross : uR ⨯₃ vR ≠ 0 := by
    intro h
    apply huv
    ext i
    have hi := congrFun h i
    fin_cases i <;>
      simp [cross_apply, uR, vR] at hi ⊢ <;> exact_mod_cast hi
  have hind := crossProduct_ne_zero_iff_linearIndependent.mp hcross
  apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  have hfun : (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘
      (fun i : Fin 2 => LatticeBox.realVector (![u, v] i)) = ![uR, vR] := by
    funext i
    fin_cases i <;> rfl
  rw [hfun]
  exact hind

lemma second_le_normal_length (y z : IntVector) (hz : y ⬝ᵥ z = 1)
    (hy : y ≠ 0) : second y z hz ≤ length y := by
  obtain ⟨u, v, hu, hv, hind, hnu, hnv⟩ :=
    ShortKernelVectors.exists_short_kernel_pair y hy
  apply second_le_of_independent y z hz ![u, v]
  · intro i
    fin_cases i
    · exact hu
    · exact hv
  · convert hind using 1
    funext i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · exact hnu
    · exact hnv

theorem exists_planeData (y : IntVector) (hy : IsPrimitive y) :
    Nonempty (PlaneData y) := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one y).mp hy
  refine ⟨{
    first := first y z hz
    second := second y z hz
    one_le_first := one_le_first y z hz
    first_le_second := first_le_second y z hz
    second_le_length := second_le_normal_length y z hz hy.ne_zero
    first_le := ?_
    second_le := ?_
    shortest := ?_
    large_count := ?_
    small_count := ?_
  }⟩
  · intro v hv hne
    exact first_le_norm y z hz v (by simpa only [dotProduct_comm] using hv) hne
  · intro u v hu hv huv
    apply second_le_of_independent y z hz ![u, v]
    · intro i
      fin_cases i
      · change y ⬝ᵥ u = 0
        simpa only [dotProduct_comm] using hu
      · change y ⬝ᵥ v = 0
        simpa only [dotProduct_comm] using hv
    · exact independent_realVector_of_cross_ne_zero u v huv
    · intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
  · obtain ⟨v, _, hv, he, hw⟩ := exists_primitive_shortest_integer y z hz
    exact ⟨v, (isPrimitive_iff_exists_dot_eq_one v).mpr hw,
      by simpa only [dotProduct_comm] using hv, he⟩
  · intro S R hR hS
    have hR0 : 0 ≤ R := by
      have h1 := one_le_first y z hz
      have h2 := first_le_second y z hz
      linarith
    have hc := (plane_counts y z hz S
      (fun v hv => by simpa only [dotProduct_comm] using (hS v hv).1)
      R hR0 (fun v hv => (hS v hv).2)).1 hR
    rw [IntegralPlaneLattice.lattice_covolume y z hz] at hc
    exact hc
  · intro S R hfirst hsecond hS
    have hR0 : 0 ≤ R := by linarith [one_le_first y z hz]
    exact thin_count y z hz S
      (fun v hv => by simpa only [dotProduct_comm] using (hS v hv).1)
      R hR0 (fun v hv => (hS v hv).2) hsecond hfirst

end Problem355.Anisotropic

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegerNormalGroups ===
section

namespace OAI


noncomputable section

namespace Problem355.Anisotropic

open Matrix PrimitiveNormal

theorem normal_group_card_le_of_data
    (hplanes : ∀ y : IntVector, IsPrimitive y → Nonempty (PlaneData y))
    {U Y : ℝ} (hU : 1 ≤ U) (hY : 0 ≤ Y) (S : Finset IntVector)
    (hS : ∀ y ∈ S, IsPrimitive y ∧ length y ≤ 2 * Y ∧
      (∀ w : IntVector, w ⬝ᵥ y = 0 → w ≠ 0 → U ≤ length w) ∧
      ∃ w : IntVector, w ⬝ᵥ y = 0 ∧ w ≠ 0 ∧ length w ≤ 2 * U) :
    (S.card : ℝ) ≤ 18000 * Real.pi * U ^ 2 * Y ^ 2 := by
  classical
  let P : IntVector → Prop := fun z => IsPrimitive z ∧ length z ≤ 2 * Y
  have hcover : ∀ y ∈ S, ∃ z : IntVector,
      P z ∧ U ≤ length z ∧ length z ≤ 2 * U ∧ z ⬝ᵥ y = 0 := by
    intro y hy
    obtain ⟨hyp, hyl, hlow, w, hwy, hw0, hwU⟩ := hS y hy
    let d := Classical.choice (hplanes y hyp)
    obtain ⟨z, hzp, hzy, hzlen⟩ := d.shortest
    have hzY : length z ≤ 2 * Y := by
      rw [hzlen]
      exact d.first_le_second.trans (d.second_le_length.trans hyl)
    have hzU : length z ≤ 2 * U := by
      rw [hzlen]
      exact (d.first_le w hwy hw0).trans hwU
    exact ⟨z, ⟨hzp, hzY⟩, hlow z hzy hzp.ne_zero, hzU, hzy⟩
  have hplane : ∀ z, P z → U ≤ length z → length z ≤ 2 * U →
      ((S.filter (fun y => z ⬝ᵥ y = 0)).card : ℝ) ≤
        (9 * Real.pi) * (4 * Y) ^ 2 / length z := by
    intro z hz _ _
    let d := Classical.choice (hplanes z hz.1)
    apply d.large_count _ (4 * Y)
    · exact d.second_le_length.trans (hz.2.trans (by linarith))
    · intro y hy
      obtain ⟨hyS, hzy⟩ := Finset.mem_filter.mp hy
      exact ⟨by simpa only [dotProduct_comm] using hzy,
        (hS y hyS).2.1.trans (by linarith)⟩
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have h := LatticeBox.normal_group_card_le (Z := Y / U) hU
    (show 0 ≤ 144 * Real.pi by positivity) P S hcover (by
      intro z hz hzU hz2U
      calc
        ((S.filter (fun y => z ⬝ᵥ y = 0)).card : ℝ) ≤
            (9 * Real.pi) * (4 * Y) ^ 2 / length z := hplane z hz hzU hz2U
        _ ≤ (9 * Real.pi) * (4 * Y) ^ 2 / U :=
          div_le_div_of_nonneg_left (by positivity) hU0 hzU
        _ = (144 * Real.pi) * U * (Y / U) ^ 2 := by field_simp; ring)
  have heq : 125 * (144 * Real.pi) * U ^ 4 * (Y / U) ^ 2 =
      18000 * Real.pi * U ^ 2 * Y ^ 2 := by field_simp; ring
  simpa only [heq] using h

theorem normal_shell_card_le
    (hplanes : ∀ y : IntVector, IsPrimitive y → Nonempty (PlaneData y))
    {U Y : ℝ} (hU : 1 ≤ U) (hY : 0 ≤ Y) (S : Finset IntVector)
    (hS : ∀ y ∈ S, IsPrimitive y ∧ length y ≤ 2 * Y ∧
      ∃ d : PlaneData y, U ≤ d.first ∧ d.first ≤ 2 * U) :
    (S.card : ℝ) ≤ 18000 * Real.pi * U ^ 2 * Y ^ 2 := by
  apply normal_group_card_le_of_data hplanes hU hY S
  intro y hy
  obtain ⟨hyp, hyl, d, hUd, hdU⟩ := hS y hy
  refine ⟨hyp, hyl, fun w hw hw0 => hUd.trans (d.first_le w hw hw0), ?_⟩
  obtain ⟨z, hzp, hzy, hzlen⟩ := d.shortest
  exact ⟨z, hzy, hzp.ne_zero, hzlen.le.trans hdU⟩

theorem normal_group_card_le_unconditional
    {U Y : ℝ} (hU : 1 ≤ U) (hY : 0 ≤ Y) (S : Finset IntVector)
    (hS : ∀ y ∈ S, IsPrimitive y ∧ length y ≤ 2 * Y ∧
      (∀ w : IntVector, w ⬝ᵥ y = 0 → w ≠ 0 → U ≤ length w) ∧
      ∃ w : IntVector, w ⬝ᵥ y = 0 ∧ w ≠ 0 ∧ length w ≤ 2 * U) :
    (S.card : ℝ) ≤ 18000 * Real.pi * U ^ 2 * Y ^ 2 :=
  normal_group_card_le_of_data exists_planeData hU hY S hS

theorem normal_shell_card_le_unconditional
    {U Y : ℝ} (hU : 1 ≤ U) (hY : 0 ≤ Y) (S : Finset IntVector)
    (hS : ∀ y ∈ S, IsPrimitive y ∧ length y ≤ 2 * Y ∧
      ∃ d : PlaneData y, U ≤ d.first ∧ d.first ≤ 2 * U) :
    (S.card : ℝ) ≤ 18000 * Real.pi * U ^ 2 * Y ^ 2 :=
  normal_shell_card_le exists_planeData hU hY S hS

end Problem355.Anisotropic

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DeterminantFibers ===
section

namespace OAI


namespace Problem355.DeterminantFibers

open scoped Matrix
open LatticeBox

@[simp] theorem realVector_sub {d : ℕ} (u v : Fin d → ℤ) :
    realVector (u - v) = realVector u - realVector v := by
  ext i
  simp [realVector]

theorem exists_translate_into_plane {d : ℕ} (S : Finset (Fin d → ℤ))
    (y : Fin d → ℤ) (c : ℤ) (R : ℝ)
    (hS : S.Nonempty)
    (hdot : ∀ u ∈ S, u ⬝ᵥ y = c)
    (hnorm : ∀ u ∈ S, ‖realVector u‖ ≤ R) :
    ∃ T : Finset (Fin d → ℤ), ∃ center : EuclideanSpace ℝ (Fin d),
      T.card = S.card ∧
      ∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R := by
  classical
  obtain ⟨u₀, hu₀⟩ := hS
  refine ⟨S.image (fun u => u - u₀), -realVector u₀, ?_, ?_⟩
  · exact Finset.card_image_of_injective _ (fun u v h => sub_left_injective h)
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    constructor
    · rw [sub_dotProduct, hdot u hu, hdot u₀ hu₀, sub_self]
    · simpa using hnorm u hu

theorem card_dot_fiber_le {d : ℕ} (S : Finset (Fin d → ℤ))
    (y : Fin d → ℤ) (c : ℤ) (R B : ℝ) (hB : 0 ≤ B)
    (hdot : ∀ u ∈ S, u ⬝ᵥ y = c)
    (hnorm : ∀ u ∈ S, ‖realVector u‖ ≤ R)
    (hplane : ∀ T : Finset (Fin d → ℤ), ∀ center : EuclideanSpace ℝ (Fin d),
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R) →
      (T.card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ B := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hB
  · obtain ⟨T, center, hcard, hT⟩ := exists_translate_into_plane S y c R hS hdot hnorm
    simpa only [hcard] using hplane T center hT

theorem dot_eq_of_fixed_triple_product
    (u u₀ v w y : Fin 3 → ℤ) (a : ℤ) (ha : a ≠ 0)
    (hcross : v ⨯₃ w = a • y)
    (hdet : u ⬝ᵥ (v ⨯₃ w) = u₀ ⬝ᵥ (v ⨯₃ w)) :
    u ⬝ᵥ y = u₀ ⬝ᵥ y := by
  rw [hcross, dotProduct_smul, dotProduct_smul] at hdet
  exact mul_left_cancel₀ ha hdet

theorem card_determinant_fiber_le
    (S : Finset (Fin 3 → ℤ)) (v w y : Fin 3 → ℤ) (a t : ℤ)
    (ha : a ≠ 0) (hcross : v ⨯₃ w = a • y)
    (R B : ℝ) (hB : 0 ≤ B)
    (hdet : ∀ u ∈ S, u ⬝ᵥ (v ⨯₃ w) = t)
    (hnorm : ∀ u ∈ S, ‖realVector u‖ ≤ R)
    (hplane : ∀ T : Finset (Fin 3 → ℤ), ∀ center : EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R) →
      (T.card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ B := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hB
  · obtain ⟨u₀, hu₀⟩ := hS
    apply card_dot_fiber_le S y (u₀ ⬝ᵥ y) R B hB _ hnorm hplane
    intro u hu
    exact dot_eq_of_fixed_triple_product u u₀ v w y a ha hcross
      ((hdet u hu).trans (hdet u₀ hu₀).symm)

end Problem355.DeterminantFibers

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.NormalFiberCount ===
section

namespace OAI


namespace Problem355.NormalFiberCount

theorem card_le_sum_fiber_bounds {α β : Type*} [DecidableEq β]
    (S : Finset α) (Y : Finset β) (f : α → β) (bound : β → ℝ)
    (hf : ∀ x ∈ S, f x ∈ Y)
    (hbound : ∀ y ∈ Y, ((S.filter (fun x => f x = y)).card : ℝ) ≤ bound y) :
    (S.card : ℝ) ≤ ∑ y ∈ Y, bound y := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise hf
  calc
    (S.card : ℝ) = ∑ y ∈ Y, ((S.filter (fun x => f x = y)).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ _ := Finset.sum_le_sum hbound

theorem card_le_card_mul_fiber_bound {α β : Type*} [DecidableEq β]
    (S : Finset α) (Y : Finset β) (f : α → β) (bound : ℝ)
    (hf : ∀ x ∈ S, f x ∈ Y)
    (hbound : ∀ y ∈ Y, ((S.filter (fun x => f x = y)).card : ℝ) ≤ bound) :
    (S.card : ℝ) ≤ (Y.card : ℝ) * bound := by
  simpa using card_le_sum_fiber_bounds S Y f (fun _ => bound) hf hbound

theorem card_triples_le_mul {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset (α × β × γ)) (Y : Finset β) (Z : Finset γ)
    (B₁ B₂ B₃ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hY : (Y.card : ℝ) ≤ B₂) (hZ : (Z.card : ℝ) ≤ B₃)
    (hproj : ∀ x ∈ S, x.2.1 ∈ Y ∧ x.2.2 ∈ Z)
    (hfirst : ∀ y ∈ Y, ∀ z ∈ Z,
      ((S.filter (fun x => x.2 = (y, z))).card : ℝ) ≤ B₁) :
    (S.card : ℝ) ≤ B₁ * B₂ * B₃ := by
  have hcount := card_le_card_mul_fiber_bound S (Y.product Z)
    (fun x => x.2) B₁ (fun x hx => Finset.mem_product.mpr (hproj x hx))
    (fun yz hyz => hfirst yz.1 (Finset.mem_product.mp hyz).1
      yz.2 (Finset.mem_product.mp hyz).2)
  have hprod : ((Y.product Z).card : ℝ) = (Y.card : ℝ) * (Z.card : ℝ) := by
    exact_mod_cast Finset.card_product Y Z
  have hcount' : (S.card : ℝ) ≤ (Y.card : ℝ) * (Z.card : ℝ) * B₁ := by
    rwa [hprod] at hcount
  calc
    (S.card : ℝ) ≤ (Y.card : ℝ) * (Z.card : ℝ) * B₁ := hcount'
    _ ≤ B₂ * B₃ * B₁ := by
      apply mul_le_mul_of_nonneg_right _ hB₁
      exact mul_le_mul hY hZ (Nat.cast_nonneg _) hB₂
    _ = B₁ * B₂ * B₃ := by ring

theorem count_le_log_of_normal_fibers {α : Type*}
    (S : Finset α) (Y : Finset (Fin 3 → ℤ)) (normal : α → Fin 3 → ℤ)
    (C R : ℝ) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hnormal : ∀ x ∈ S, normal x ∈ Y)
    (hY : ∀ y ∈ Y, y ≠ 0 ∧ ‖LatticeBox.realVector y‖ ≤ R)
    (hfiber : ∀ y ∈ Y,
      ((S.filter (fun x => normal x = y)).card : ℝ) ≤
        C / ‖LatticeBox.realVector y‖ ^ 3) :
    (S.card : ℝ) ≤ C * ((125 / Real.log 2) * Real.log (2 * R)) := by
  calc
    (S.card : ℝ) ≤ ∑ y ∈ Y, C / ‖LatticeBox.realVector y‖ ^ 3 :=
      card_le_sum_fiber_bounds S Y normal _ hnormal hfiber
    _ = C * ∑ y ∈ Y, 1 / ‖LatticeBox.realVector y‖ ^ 3 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (LatticeBox.reciprocal_cube_sum_le_log hR Y hY) hC

theorem count_shortest_shell {α : Type*}
    (S : Finset α) (Y : Finset (Fin 3 → ℤ)) (normal : α → Fin 3 → ℤ)
    (C₀ C₁ R₁ R₂ R₃ U Z : ℝ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hR₃ : 0 ≤ R₃)
    (hU : 0 < U) (hZ : 0 < Z) (hUR : U ≤ R₃)
    (hnormal : ∀ x ∈ S, normal x ∈ Y)
    (hY : (Y.card : ℝ) ≤ C₀ * U ^ 4 * Z ^ 2)
    (hfiber : ∀ y ∈ Y,
      ((S.filter (fun x => normal x = y)).card : ℝ) ≤
        C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2)) :
    (S.card : ℝ) ≤ C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 := by
  have hB : 0 ≤ C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2) := by positivity
  calc
    (S.card : ℝ) ≤ (Y.card : ℝ) *
        (C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2)) :=
      card_le_card_mul_fiber_bound S Y normal _ hnormal hfiber
    _ ≤ (C₀ * U ^ 4 * Z ^ 2) *
        (C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (U ^ 3 * Z ^ 2)) :=
      mul_le_mul_of_nonneg_right hY hB
    _ = (C₀ * C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃) * U := by
      field_simp
    _ ≤ (C₀ * C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃) * R₃ :=
      mul_le_mul_of_nonneg_left hUR (by positivity)
    _ = C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 := by ring

end Problem355.NormalFiberCount

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PlaneFiberAssembly ===
section

namespace OAI


namespace Problem355.PlaneFiberAssembly

open scoped Matrix
open LatticeBox

abbrev Vec := Fin 3 → ℤ
abbrev Triple := Vec × Vec × Vec

theorem triple_count_of_plane_counts
    (S : Finset Triple) (y : Vec) (t : ℤ) (R₁ R₂ R₃ B₁ B₂ B₃ : ℝ)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hcross : ∀ x ∈ S, ∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • y)
    (hplane : ∀ x ∈ S, x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0)
    (hnorm : ∀ x ∈ S, ‖realVector x.1‖ ≤ R₁ ∧
      ‖realVector x.2.1‖ ≤ R₂ ∧ ‖realVector x.2.2‖ ≤ R₃)
    (hcount₁ : ∀ T : Finset Vec, ∀ center : EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z - center‖ ≤ R₁) →
      (T.card : ℝ) ≤ B₁)
    (hcount₂ : ∀ T : Finset Vec,
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z‖ ≤ R₂) → (T.card : ℝ) ≤ B₂)
    (hcount₃ : ∀ T : Finset Vec,
      (∀ z ∈ T, z ⬝ᵥ y = 0 ∧ ‖realVector z‖ ≤ R₃) → (T.card : ℝ) ≤ B₃) :
    (S.card : ℝ) ≤ B₁ * B₂ * B₃ := by
  classical
  let Y := S.image (fun x => x.2.1)
  let Z := S.image (fun x => x.2.2)
  have hY : (Y.card : ℝ) ≤ B₂ := by
    apply hcount₂
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(hplane x hx).1, (hnorm x hx).2.1⟩
  have hZ : (Z.card : ℝ) ≤ B₃ := by
    apply hcount₃
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨(hplane x hx).2, (hnorm x hx).2.2⟩
  apply NormalFiberCount.card_triples_le_mul S Y Z B₁ B₂ B₃ hB₁ hB₂ hY hZ
  · intro x hx
    exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  · intro v hv w hw
    let F := S.filter (fun x => x.2 = (v, w))
    change (F.card : ℝ) ≤ B₁
    rcases F.eq_empty_or_nonempty with hF | hF
    · simpa [hF] using hB₁
    · obtain ⟨x₀, hx₀⟩ := hF
      have hx₀S := (Finset.mem_filter.mp hx₀).1
      have htail₀ := (Finset.mem_filter.mp hx₀).2
      obtain ⟨a, ha, haxy⟩ := hcross x₀ hx₀S
      have haxy' : v ⨯₃ w = a • y := by
        simpa only [htail₀] using haxy
      let U := F.image Prod.fst
      have hcard : U.card = F.card := by
        apply Finset.card_image_of_injOn
        intro x hx x' hx' hfirst
        apply Prod.ext hfirst
        exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm
      have hU : (U.card : ℝ) ≤ B₁ := by
        apply DeterminantFibers.card_determinant_fiber_le U v w y a t ha haxy'
          R₁ B₁ hB₁ _ _ hcount₁
        · intro u hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          have hd := hdet x (Finset.mem_filter.mp hx).1
          simpa only [(Finset.mem_filter.mp hx).2] using hd
        · intro u hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          exact (hnorm x (Finset.mem_filter.mp hx).1).1
      simpa only [hcard] using hU

end Problem355.PlaneFiberAssembly

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AnisotropicCount ===
section

namespace OAI


noncomputable section

namespace Problem355.Anisotropic

open Matrix
open scoped Matrix
open PrimitiveNormal

abbrev Triple := PlaneFiberAssembly.Triple

theorem thick_fiber_card_le
    (S : Finset Triple) (y : IntVector) (d : PlaneData y) (t : ℤ)
    (R₁ R₂ R₃ : ℝ) (h₂₁ : R₂ ≤ R₁) (h₃₂ : R₃ ≤ R₂)
    (hlarge : d.second ≤ R₃)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hcross : ∀ x ∈ S, ∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • y)
    (hplane : ∀ x ∈ S, x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0)
    (hnorm : ∀ x ∈ S, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    (S.card : ℝ) ≤ 2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2 / length y ^ 3 := by
  have h := PlaneFiberAssembly.triple_count_of_plane_counts S y t R₁ R₂ R₃
    (36 * Real.pi * R₁ ^ 2 / length y)
    (9 * Real.pi * R₂ ^ 2 / length y)
    (9 * Real.pi * R₃ ^ 2 / length y)
    (by positivity) (by positivity) hdet hcross hplane hnorm
    (fun T center hT => affine_plane_card_le y d T center R₁
      (hlarge.trans (h₃₂.trans h₂₁)) (fun v hv => (hT v hv).2)
      (fun v hv w hw => by rw [sub_dotProduct, (hT v hv).1, (hT w hw).1, sub_self]))
    (fun T hT => d.large_count T R₂ (hlarge.trans h₃₂) hT)
    (fun T hT => d.large_count T R₃ hlarge hT)
  convert h using 1; ring

theorem thin_fiber_card_le
    (S : Finset Triple) (y : IntVector) (d : PlaneData y) (t : ℤ)
    (R₁ R₂ R₃ : ℝ) (h₂₁ : R₂ ≤ R₁)
    (hlarge : d.second ≤ R₂) (hfirst : d.first ≤ R₃) (hthin : R₃ < d.second)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hcross : ∀ x ∈ S, ∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • y)
    (hplane : ∀ x ∈ S, x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0)
    (hnorm : ∀ x ∈ S, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    (S.card : ℝ) ≤ 972 * Real.pi ^ 2 * R₁ ^ 2 * R₂ ^ 2 * R₃ /
      (length y ^ 2 * d.first) := by
  have h := PlaneFiberAssembly.triple_count_of_plane_counts S y t R₁ R₂ R₃
    (36 * Real.pi * R₁ ^ 2 / length y)
    (9 * Real.pi * R₂ ^ 2 / length y) (3 * R₃ / d.first)
    (by positivity) (by positivity) hdet hcross hplane hnorm
    (fun T center hT => affine_plane_card_le y d T center R₁
      (hlarge.trans h₂₁) (fun v hv => (hT v hv).2)
      (fun v hv w hw => by rw [sub_dotProduct, (hT v hv).1, (hT w hw).1, sub_self]))
    (fun T hT => d.large_count T R₂ hlarge hT)
    (fun T hT => d.small_count T R₃ hfirst hthin hT)
  convert h using 1; ring

theorem scales_le_of_nonempty
    (S : Finset Triple) (y : IntVector) (d : PlaneData y) (t : ℤ) (ht : t ≠ 0)
    (R₂ R₃ : ℝ) (h₃₂ : R₃ ≤ R₂) (hS : S.Nonempty)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hplane : ∀ x ∈ S, x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0)
    (hnorm : ∀ x ∈ S, length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    d.first ≤ R₃ ∧ d.second ≤ R₂ := by
  obtain ⟨x, hx⟩ := hS
  have hc : x.2.1 ⨯₃ x.2.2 ≠ 0 := by
    intro hc
    apply ht
    have h := hdet x hx
    simpa [hc] using h.symm
  have hv : x.2.2 ≠ 0 := by
    intro hv
    apply hc
    simp [hv]
  refine ⟨(d.first_le _ (hplane x hx).2 hv).trans (hnorm x hx).2, ?_⟩
  exact (d.second_le _ _ (hplane x hx).1 (hplane x hx).2 hc).trans
    (max_le (hnorm x hx).1 ((hnorm x hx).2.trans h₃₂))

theorem thin_shell_sum_le
    (S : Finset IntVector) (first weight : IntVector → ℝ)
    (R₁ R₂ R₃ U Y C₀ C₁ : ℝ)
    (hU : 0 < U) (hY : 0 < Y) (hR₃ : 0 ≤ R₃) (hUR : U ≤ R₃)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hcard : (S.card : ℝ) ≤ C₀ * U ^ 2 * Y ^ 2)
    (hrange : ∀ y ∈ S, U ≤ first y ∧ Y ≤ length y)
    (hweight : ∀ y ∈ S, weight y ≤
      C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (length y ^ 2 * first y)) :
    ∑ y ∈ S, weight y ≤ C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 := by
  have hB : 0 ≤ C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (Y ^ 2 * U) := by positivity
  calc
    ∑ y ∈ S, weight y ≤
        ∑ _y ∈ S, C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (Y ^ 2 * U) := by
      apply Finset.sum_le_sum
      intro y hy
      apply (hweight y hy).trans
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ hY.le (hrange y hy).2 2)
        (hrange y hy).1 hU.le (sq_nonneg _)
    _ = (S.card : ℝ) * (C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (Y ^ 2 * U)) := by simp
    _ ≤ (C₀ * U ^ 2 * Y ^ 2) *
        (C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (Y ^ 2 * U)) :=
      mul_le_mul_of_nonneg_right hcard hB
    _ = (C₀ * C₁) * U ^ 2 * Y ^ 2 * (R₁ ^ 2 / Y) *
        (R₂ ^ 2 / Y) * (R₃ / U) := by field_simp
    _ ≤ (C₀ * C₁) * (R₁ * R₂ * R₃) ^ 2 :=
      thin_normal_group_numeric hU hY hR₃ hUR (mul_nonneg hC₀ hC₁)

theorem thin_normal_sum_le
    (S : Finset IntVector) (first weight : IntVector → ℝ)
    (R₁ R₂ R₃ C₀ C₁ : ℝ)
    (h₂ : 1 ≤ R₂) (h₃ : 1 ≤ R₃)
    (h₂₁ : R₂ ≤ R₁) (h₃₁ : R₃ ≤ R₁)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hweight0 : ∀ y ∈ S, 0 ≤ weight y)
    (hrange : ∀ y ∈ S, 1 ≤ first y ∧ first y ≤ R₃ ∧
      1 ≤ length y ∧ length y ≤ R₂ * R₃)
    (hweight : ∀ y ∈ S, weight y ≤
      C₁ * R₁ ^ 2 * R₂ ^ 2 * R₃ / (length y ^ 2 * first y))
    (hgroup : ∀ (T : Finset IntVector), T ⊆ S → ∀ U Y : ℝ,
      1 ≤ U → 1 ≤ Y →
      (∀ y ∈ T, U ≤ first y ∧ first y ≤ 2 * U ∧
        Y ≤ length y ∧ length y ≤ 2 * Y) →
      (T.card : ℝ) ≤ C₀ * U ^ 2 * Y ^ 2) :
    ∑ y ∈ S, weight y ≤
      2 * C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 *
        (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
  classical
  have hprod : 1 ≤ R₂ * R₃ := by nlinarith
  have hA : 0 ≤ C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2 := by positivity
  have h := sum_le_of_dyadic_shell_estimates S first length weight h₃ hprod hA
    hweight0 hrange (by
      intro i j
      let T := S.filter fun y => (2 : ℝ) ^ i ≤ first y ∧ first y < 2 ^ (i + 1) ∧
        (2 : ℝ) ^ j ≤ length y ∧ length y < 2 ^ (j + 1)
      have hU : 1 ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      have hY : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hTS : T ⊆ S := Finset.filter_subset _ _
      have hT (y : IntVector) (hy : y ∈ T) :
          (2 : ℝ) ^ i ≤ first y ∧ first y ≤ 2 * 2 ^ i ∧
          (2 : ℝ) ^ j ≤ length y ∧ length y ≤ 2 * 2 ^ j := by
        obtain ⟨_, h₁, h₂, h₃, h₄⟩ := Finset.mem_filter.mp hy
        exact ⟨h₁, by simpa [pow_succ, mul_comm] using h₂.le,
          h₃, by simpa [pow_succ, mul_comm] using h₄.le⟩
      change ∑ y ∈ T, weight y ≤ _
      by_cases hne : T.Nonempty
      · obtain ⟨y, hy⟩ := hne
        exact thin_shell_sum_le T first weight R₁ R₂ R₃ _ _ C₀ C₁
          (by positivity) (by positivity) (by linarith)
          ((hT y hy).1.trans (hrange y (hTS hy)).2.1) hC₀ hC₁
          (hgroup T hTS _ _ hU hY hT)
          (fun z hz => ⟨(hT z hz).1, (hT z hz).2.2.1⟩)
          (fun z hz => hweight z (hTS hz))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simpa using hA)
  calc
    ∑ y ∈ S, weight y ≤
        (C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2) *
          ((Real.log (2 * R₃) / Real.log 2) *
          (Real.log (2 * (R₂ * R₃)) / Real.log 2)) := by
      simpa only [mul_assoc] using h
    _ ≤ (C₀ * C₁ * (R₁ * R₂ * R₃) ^ 2) *
        (2 * (Real.log (2 * R₁) / Real.log 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (dyadic_log_product_le h₂ h₃ h₂₁ h₃₁) hA
    _ = _ := by ring

theorem triple_card_le_of_normal_assignment
    (hplanes : ∀ y : IntVector, IsPrimitive y → Nonempty (PlaneData y))
    (S : Finset Triple) (normal : Triple → IntVector) (t : ℤ) (ht : t ≠ 0)
    (R₁ R₂ R₃ : ℝ) (h₃ : 1 ≤ R₃) (h₃₂ : R₃ ≤ R₂) (h₂₁ : R₂ ≤ R₁)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hprim : ∀ x ∈ S, IsPrimitive (normal x))
    (hcross : ∀ x ∈ S, ∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • normal x)
    (hplane : ∀ x ∈ S, x.2.1 ⬝ᵥ normal x = 0 ∧ x.2.2 ⬝ᵥ normal x = 0)
    (hnormal : ∀ x ∈ S, length (normal x) ≤ R₂ * R₃)
    (hnorm : ∀ x ∈ S, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    (S.card : ℝ) ≤ 35721000 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2 *
      (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
  classical
  let Y := S.image normal
  let F (y : IntVector) := S.filter (fun x => normal x = y)
  let weight (y : IntVector) : ℝ := (F y).card
  let data (y : IntVector) (hy : IsPrimitive y) : PlaneData y :=
    Classical.choice (hplanes y hy)
  let first (y : IntVector) := if hy : IsPrimitive y then (data y hy).first else 1
  let second (y : IntVector) := if hy : IsPrimitive y then (data y hy).second else 1
  have hY (y : IntVector) (hy : y ∈ Y) : IsPrimitive y ∧
      1 ≤ length y ∧ length y ≤ R₂ * R₃ ∧ (F y).Nonempty := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨hprim x hx, LatticeBox.one_le_norm_realVector (hprim x hx).ne_zero,
      hnormal x hx, ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
  have hFdet (y : IntVector) : ∀ x ∈ F y,
      x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t :=
    fun x hx => hdet x (Finset.mem_filter.mp hx).1
  have hFcross (y : IntVector) : ∀ x ∈ F y,
      ∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • y := by
    intro x hx
    obtain ⟨hxS, hxy⟩ := Finset.mem_filter.mp hx
    simpa only [hxy] using hcross x hxS
  have hFplane (y : IntVector) : ∀ x ∈ F y,
      x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0 := by
    intro x hx
    obtain ⟨hxS, hxy⟩ := Finset.mem_filter.mp hx
    simpa only [hxy] using hplane x hxS
  have hFnorm (y : IntVector) : ∀ x ∈ F y, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃ :=
    fun x hx => hnorm x (Finset.mem_filter.mp hx).1
  have hscale (y : IntVector) (hy : y ∈ Y) :
      1 ≤ first y ∧ first y ≤ R₃ ∧ second y ≤ R₂ := by
    have hp := (hY y hy).1
    have hs := scales_le_of_nonempty (F y) y (data y hp) t ht R₂ R₃ h₃₂
      (hY y hy).2.2.2 (hFdet y) (hFplane y) (fun x hx => (hFnorm y x hx).2)
    simpa only [first, second, dif_pos hp] using
      And.intro (data y hp).one_le_first hs
  let E := Y.filter (fun y => second y ≤ R₃)
  let T := Y.filter (fun y => ¬ second y ≤ R₃)
  have h₂ : 1 ≤ R₂ := h₃.trans h₃₂
  have h₁ : 1 ≤ R₁ := h₂.trans h₂₁
  have hRprod : 1 ≤ R₂ * R₃ := by nlinarith
  have hthin : ∑ y ∈ T, weight y ≤
      2 * (18000 * Real.pi) * (972 * Real.pi ^ 2) * (R₁ * R₂ * R₃) ^ 2 *
        (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
    apply thin_normal_sum_le T first weight R₁ R₂ R₃ _ _ h₂ h₃ h₂₁ (h₃₂.trans h₂₁)
      (by positivity) (by positivity)
    · intro y hy
      exact Nat.cast_nonneg _
    · intro y hy
      have hyY := (Finset.mem_filter.mp hy).1
      exact ⟨(hscale y hyY).1, (hscale y hyY).2.1,
        (hY y hyY).2.1, (hY y hyY).2.2.1⟩
    · intro y hy
      obtain ⟨hyY, hyt⟩ := Finset.mem_filter.mp hy
      have hp := (hY y hyY).1
      have hlarge : (data y hp).second ≤ R₂ := by
        simpa only [second, dif_pos hp] using (hscale y hyY).2.2
      have hfirst : (data y hp).first ≤ R₃ := by
        simpa only [first, dif_pos hp] using (hscale y hyY).2.1
      have hlow : R₃ < (data y hp).second := by
        simpa only [second, dif_pos hp] using lt_of_not_ge hyt
      simpa only [first, dif_pos hp, weight] using
        thin_fiber_card_le (F y) y (data y hp) t R₁ R₂ R₃ h₂₁
          hlarge hfirst hlow (hFdet y) (hFcross y) (hFplane y) (hFnorm y)
    · intro A hAT U Z hU hZ hA
      apply normal_shell_card_le hplanes hU (by linarith) A
      intro y hy
      have hyY := (Finset.mem_filter.mp (hAT hy)).1
      have hp := (hY y hyY).1
      refine ⟨hp, (hA y hy).2.2.2, data y hp, ?_, ?_⟩
      · simpa only [first, dif_pos hp] using (hA y hy).1
      · simpa only [first, dif_pos hp] using (hA y hy).2.1
  have heasy : ∑ y ∈ E, weight y ≤
      (2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2) *
        ((125 / Real.log 2) * Real.log (2 * (R₂ * R₃))) := by
    calc
      ∑ y ∈ E, weight y ≤ ∑ y ∈ E,
          (2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2) / length y ^ 3 := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨hyY, hye⟩ := Finset.mem_filter.mp hy
        have hp := (hY y hyY).1
        have hlarge : (data y hp).second ≤ R₃ := by
          simpa only [second, dif_pos hp] using hye
        exact thick_fiber_card_le (F y) y (data y hp) t R₁ R₂ R₃ h₂₁ h₃₂
          hlarge (hFdet y) (hFcross y) (hFplane y) (hFnorm y)
      _ = (2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2) *
          ∑ y ∈ E, 1 / length y ^ 3 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (LatticeBox.reciprocal_cube_sum_le_log hRprod E (by
          intro y hy
          have h := hY y (Finset.mem_filter.mp hy).1
          exact ⟨h.1.ne_zero, h.2.2.1⟩)) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogprod : 0 ≤ Real.log (2 * (R₂ * R₃)) / Real.log 2 := by
    apply div_nonneg _ hlog2.le
    exact Real.log_nonneg (by nlinarith)
  have hlog3 : 1 ≤ Real.log (2 * R₃) / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 * R₃)
  have hlogbound : Real.log (2 * (R₂ * R₃)) / Real.log 2 ≤
      2 * (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
    exact (le_mul_of_one_le_left hlogprod hlog3).trans
      (dyadic_log_product_le h₂ h₃ h₂₁ (h₃₂.trans h₂₁))
  have heasy' : ∑ y ∈ E, weight y ≤
      250 * 2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2 *
        (Real.log (2 * R₁) / Real.log 2) ^ 2 := by
    calc
      ∑ y ∈ E, weight y ≤ _ := heasy
      _ = (125 * 2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2) *
          (Real.log (2 * (R₂ * R₃)) / Real.log 2) := by ring
      _ ≤ (125 * 2916 * Real.pi ^ 3 * (R₁ * R₂ * R₃) ^ 2) *
          (2 * (Real.log (2 * R₁) / Real.log 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hlogbound (by positivity)
      _ = _ := by ring
  have hcard : (S.card : ℝ) = ∑ y ∈ Y, weight y := by
    dsimp only [weight, F]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (s := S) (t := Y) (f := normal) (fun x hx => Finset.mem_image_of_mem normal hx))
  have hsplit : (∑ y ∈ E, weight y) + (∑ y ∈ T, weight y) =
      ∑ y ∈ Y, weight y := Finset.sum_filter_add_sum_filter_not Y _ _
  rw [hcard, ← hsplit]
  calc
    _ ≤ _ := add_le_add heasy' hthin
    _ = _ := by ring

theorem anisotropic_count_of_planeData
    (hplanes : ∀ y : IntVector, IsPrimitive y → Nonempty (PlaneData y))
    (S : Finset Triple) (t : ℤ) (ht : t ≠ 0)
    (R₁ R₂ R₃ : ℝ) (h₃ : 1 ≤ R₃) (h₃₂ : R₃ ≤ R₂) (h₂₁ : R₂ ≤ R₁)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hnorm : ∀ x ∈ S, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    (S.card : ℝ) ≤ (35721000 * Real.pi ^ 3 / (Real.log 2) ^ 2) *
      (R₁ * R₂ * R₃) ^ 2 * Real.log (2 * R₁) ^ 2 := by
  classical
  have hex : ∀ x : Triple, ∃ y : IntVector, x ∈ S →
      IsPrimitive y ∧ (∃ a : ℤ, a ≠ 0 ∧ x.2.1 ⨯₃ x.2.2 = a • y) ∧
      (x.2.1 ⬝ᵥ y = 0 ∧ x.2.2 ⬝ᵥ y = 0) ∧ length y ≤ R₂ * R₃ := by
    intro x
    by_cases hx : x ∈ S
    · have hnz : x.2.1 ⨯₃ x.2.2 ≠ 0 := by
        intro hc
        apply ht
        have hd := hdet x hx
        simpa [hc] using hd.symm
      obtain ⟨a, ha, y, hyp, hfactor, horth₁, horth₂, hyl, _⟩ :=
        CrossNormal.exists_bounded_primitive_cross_factor x.2.1 x.2.2 hnz
      refine ⟨y, fun _ => ⟨hyp, ⟨a, ne_of_gt ha, hfactor⟩, ⟨horth₁, horth₂⟩, ?_⟩⟩
      exact hyl.trans (mul_le_mul (hnorm x hx).2.1 (hnorm x hx).2.2
        (norm_nonneg _) ((norm_nonneg _).trans (hnorm x hx).2.1))
    · exact ⟨0, fun h => (hx h).elim⟩
  choose normal hnormal using hex
  have h := triple_card_le_of_normal_assignment hplanes S normal t ht
    R₁ R₂ R₃ h₃ h₃₂ h₂₁ hdet (fun x hx => (hnormal x hx).1)
    (fun x hx => (hnormal x hx).2.1) (fun x hx => (hnormal x hx).2.2.1)
    (fun x hx => (hnormal x hx).2.2.2) hnorm
  convert h using 1; simp only [div_pow]; ring

theorem anisotropic_count
    (S : Finset Triple) (t : ℤ) (ht : t ≠ 0)
    (R₁ R₂ R₃ : ℝ) (h₃ : 1 ≤ R₃) (h₃₂ : R₃ ≤ R₂) (h₂₁ : R₂ ≤ R₁)
    (hdet : ∀ x ∈ S, x.1 ⬝ᵥ (x.2.1 ⨯₃ x.2.2) = t)
    (hnorm : ∀ x ∈ S, length x.1 ≤ R₁ ∧
      length x.2.1 ≤ R₂ ∧ length x.2.2 ≤ R₃) :
    (S.card : ℝ) ≤ (35721000 * Real.pi ^ 3 / (Real.log 2) ^ 2) *
      (R₁ * R₂ * R₃) ^ 2 * Real.log (2 * R₁) ^ 2 :=
  anisotropic_count_of_planeData exists_planeData S t ht R₁ R₂ R₃
    h₃ h₃₂ h₂₁ hdet hnorm

theorem anisotropic_constant_pos :
    0 < 35721000 * Real.pi ^ 3 / (Real.log 2) ^ 2 := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

end Problem355.Anisotropic

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LatticeCoordinates ===
section

namespace OAI


namespace Problem355.LatticeCoordinates

open scoped BigOperators
open Matrix

variable {n : Type*} [finiteIndex : Fintype n] [decidableIndex : DecidableEq n]

theorem relIndex_nsmul_mem_span {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℝ)
    (Λ : Submodule ℤ (n → ℝ)) {u : n → ℝ} (hu : u ∈ Λ) :
    (Submodule.span ℤ (Set.range V)).toAddSubgroup.relIndex Λ.toAddSubgroup • u ∈
      Submodule.span ℤ (Set.range V) := by
  exact (Submodule.span ℤ (Set.range V)).toAddSubgroup.nsmul_relIndex_mem hu

theorem exists_integer_coordinates_of_mem_span {n : Type*} [Fintype n] [DecidableEq n] (V A : Matrix n n ℝ) (m : ℕ)
    (hA : ∀ i, m • A i ∈ Submodule.span ℤ (Set.range V)) :
    ∃ Q : Matrix n n ℤ, Q.map (Int.castRingHom ℝ) * V = (m : ℝ) • A := by
  classical
  choose Q hQ using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hA i)
  refine ⟨Matrix.of Q, ?_⟩
  ext i j
  have h := congrFun (hQ i) j
  simpa [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, nsmul_eq_mul,
    zsmul_eq_mul] using h

theorem exists_integer_coordinates (V A : Matrix n n ℝ)
    (Λ : Submodule ℤ (n → ℝ)) (hA : ∀ i, A i ∈ Λ) :
    ∃ Q : Matrix n n ℤ, Q.map (Int.castRingHom ℝ) * V =
      ((Submodule.span ℤ (Set.range V)).toAddSubgroup.relIndex
        Λ.toAddSubgroup : ℝ) • A := by
  apply exists_integer_coordinates_of_mem_span
  intro i
  exact relIndex_nsmul_mem_span V Λ (hA i)

theorem coordinates_eq_scaled_mul_inv (V A : Matrix n n ℝ) (m : ℝ)
    (hV : V.det ≠ 0) (Q : Matrix n n ℤ)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A) :
    Q.map (Int.castRingHom ℝ) = m • (A * V⁻¹) := by
  have h := congrArg (fun M : Matrix n n ℝ => M * V⁻¹) hQ
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hV),
    Matrix.smul_mul] using h

theorem coordinates_det (V A : Matrix n n ℝ) (m : ℝ)
    (hV : V.det ≠ 0) (Q : Matrix n n ℤ)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A) :
    (Q.det : ℝ) = m ^ Fintype.card n * A.det / V.det := by
  apply (eq_div_iff hV).mpr
  have h := congrArg Matrix.det hQ
  have hcast : (Q.map (Int.castRingHom ℝ)).det = (Q.det : ℝ) := by
    exact ((Int.castRingHom ℝ).map_det Q).symm
  rw [Matrix.det_mul, hcast, Matrix.det_smul] at h
  exact h

theorem coordinates_injective {n : Type*} [Fintype n] [DecidableEq n] (V A A' : Matrix n n ℝ) (m : ℝ)
    (hm : m ≠ 0) (Q : Matrix n n ℤ)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A)
    (hQ' : Q.map (Int.castRingHom ℝ) * V = m • A') : A = A' := by
  have h : m • A = m • A' := hQ.symm.trans hQ'
  exact (smul_right_injective _ hm) h

theorem abs_det_le_factorial_prod (V : Matrix n n ℝ) (R : n → ℝ)
    (hV : ∀ i j, |V i j| ≤ R i) :
    |V.det| ≤ (Nat.factorial (Fintype.card n) : ℝ) * ∏ i, R i := by
  calc
    |V.det| = ‖∑ σ : Equiv.Perm n, σ.sign • ∏ i, V (σ i) i‖ := by
      rw [← Matrix.det_apply, Real.norm_eq_abs]
    _ ≤ ∑ σ : Equiv.Perm n, ‖σ.sign • ∏ i, V (σ i) i‖ :=
      norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm n, ∏ i, |V (σ i) i| := by
      simp only [norm_units_zsmul, norm_prod, Real.norm_eq_abs]
    _ ≤ ∑ σ : Equiv.Perm n, ∏ i, R i := by
      apply Finset.sum_le_sum
      intro σ hσ
      rw [← Equiv.prod_comp σ R]
      exact Finset.prod_le_prod (fun i hi => abs_nonneg _) (fun i hi => hV (σ i) i)
    _ = (Nat.factorial (Fintype.card n) : ℝ) * ∏ i, R i := by
      simp [Fintype.card_perm]

theorem coordinate_abs_bound (V : Matrix n n ℝ) (α u : n → ℝ)
    (R : n → ℝ) (X : ℝ) (hV : V.det ≠ 0)
    (hR : ∀ i j, |V i j| ≤ R i) (hu : ∀ j, |u j| ≤ X)
    (hα : ∑ i, α i • V i = u) (j : n) :
    |α j| ≤ ((Nat.factorial (Fintype.card n) : ℝ) * X *
      ∏ i ∈ Finset.univ.erase j, R i) / |V.det| := by
  have hdet : (V.updateRow j u).det = α j * V.det := by
    rw [← hα, Matrix.det_updateRow_sum, smul_eq_mul]
  have hbound := abs_det_le_factorial_prod (V.updateRow j u) (Function.update R j X) ?_
  · rw [hdet, abs_mul, Finset.prod_update_of_mem (Finset.mem_univ j)] at hbound
    apply (le_div_iff₀ (abs_pos.mpr hV)).mpr
    simpa [Finset.sdiff_singleton_eq_erase, mul_assoc] using hbound
  · intro i k
    by_cases hi : i = j
    · subst i
      simpa using hu k
    · simpa [Matrix.updateRow_ne hi, Function.update_of_ne hi] using hR i k

theorem coordinate_abs_bound_of_product_bound
    (V : Matrix n n ℝ) (α u R : n → ℝ) (X C : ℝ)
    (hV : V.det ≠ 0) (hR : ∀ i j, |V i j| ≤ R i)
    (hu : ∀ j, |u j| ≤ X) (hX : 0 ≤ X)
    (hα : ∑ i, α i • V i = u) (j : n) (hRj : 0 < R j)
    (hprod : (∏ i, R i) ≤ C * |V.det|) :
    |α j| ≤ (Nat.factorial (Fintype.card n) : ℝ) * C * X / R j := by
  have hd : 0 < |V.det| := abs_pos.mpr hV
  have hp : (∏ i ∈ Finset.univ.erase j, R i) / |V.det| ≤ C / R j := by
    apply (div_le_div_iff₀ hd hRj).mpr
    calc
      (∏ i ∈ Finset.univ.erase j, R i) * R j = ∏ i, R i := by
        rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      _ ≤ C * |V.det| := hprod
  calc
    |α j| ≤ ((Nat.factorial (Fintype.card n) : ℝ) * X *
        ∏ i ∈ Finset.univ.erase j, R i) / |V.det| :=
      coordinate_abs_bound V α u R X hV hR hu hα j
    _ = ((Nat.factorial (Fintype.card n) : ℝ) * X) *
        ((∏ i ∈ Finset.univ.erase j, R i) / |V.det|) := by ring
    _ ≤ ((Nat.factorial (Fintype.card n) : ℝ) * X) * (C / R j) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg _) hX)
    _ = (Nat.factorial (Fintype.card n) : ℝ) * C * X / R j := by ring

theorem integer_coordinates_entry_bound
    (V A : Matrix n n ℝ) (Q : Matrix n n ℤ) (m X C : ℝ) (R : n → ℝ)
    (hV : V.det ≠ 0) (hR : ∀ i j, |V i j| ≤ R i)
    (hA : ∀ i j, |A i j| ≤ X) (hX : 0 ≤ X)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A)
    (hprod : (∏ i, R i) ≤ C * |V.det|) (i j : n) (hRj : 0 < R j) :
    |(Q i j : ℝ)| ≤
      (Nat.factorial (Fintype.card n) : ℝ) * C * (|m| * X) / R j := by
  apply coordinate_abs_bound_of_product_bound V (fun k => (Q i k : ℝ))
    ((m • A) i) R (|m| * X) C hV hR _ (mul_nonneg (abs_nonneg _) hX)
    _ j hRj hprod
  · intro k
    change |m * A i k| ≤ |m| * X
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hA i k) (abs_nonneg _)
  · ext k
    have h := congrFun (congrFun hQ i) k
    simpa [Matrix.mul_apply, Matrix.map_apply] using h

theorem exists_coordinate_family (V : Matrix n n ℝ) (m : ℝ) (hm : m ≠ 0)
    (S : Finset (Matrix n n ℝ))
    (hS : ∀ A ∈ S, ∃ Q : Matrix n n ℤ,
      Q.map (Int.castRingHom ℝ) * V = m • A) :
    ∃ T : Finset (Matrix n n ℤ), T.card = S.card ∧
      (∀ Q ∈ T, ∃ A ∈ S, Q.map (Int.castRingHom ℝ) * V = m • A) ∧
      (∀ A ∈ S, ∃ Q ∈ T, Q.map (Int.castRingHom ℝ) * V = m • A) := by
  classical
  choose f hf using fun A : S => hS A A.property
  have hinj : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    apply coordinates_injective V A B m hm (f A) (hf A)
    rw [h]
    exact hf B
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro Q hQ
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨A, A.property, hf A⟩
  · intro A hA
    exact ⟨f ⟨A, hA⟩, Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_univ _, rfl⟩,
      hf ⟨A, hA⟩⟩

theorem coordinates_det_ne_zero (V A : Matrix n n ℝ) (m : ℝ)
    (hm : m ≠ 0) (hA : A.det ≠ 0) (Q : Matrix n n ℤ)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A) : Q.det ≠ 0 := by
  intro hzero
  have h := congrArg Matrix.det hQ
  have hcast : (Q.map (Int.castRingHom ℝ)).det = (Q.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det Q).symm
  rw [Matrix.det_mul, hcast, hzero, Int.cast_zero, zero_mul, Matrix.det_smul] at h
  exact (mul_ne_zero (pow_ne_zero _ hm) hA) h.symm

theorem euclidean_norm_le_of_coord_bound {n : Type*} [Fintype n] [DecidableEq n] (v : EuclideanSpace ℝ n) (B : ℝ)
    (hB : 0 ≤ B) (hv : ∀ i, |v i| ≤ B) :
    ‖v‖ ≤ Real.sqrt (Fintype.card n) * B := by
  have hsum : (∑ i, ‖v i‖ ^ 2) ≤ (Fintype.card n : ℝ) * B ^ 2 := by
    calc
      (∑ i, ‖v i‖ ^ 2) ≤ ∑ _i : n, B ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (Fintype.card n : ℝ) * B ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤
        Real.sqrt ((Fintype.card n : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card n) * B := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]

theorem integer_coordinates_column_bound
    (V A : Matrix n n ℝ) (Q : Matrix n n ℤ) (m X C : ℝ) (R : n → ℝ)
    (hV : V.det ≠ 0) (hR : ∀ i j, |V i j| ≤ R i)
    (hA : ∀ i j, |A i j| ≤ X) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hQ : Q.map (Int.castRingHom ℝ) * V = m • A)
    (hprod : (∏ i, R i) ≤ C * |V.det|) (j : n) (hRj : 0 < R j) :
    ‖(WithLp.toLp 2 (fun i => (Q i j : ℝ)) : EuclideanSpace ℝ n)‖ ≤
      Real.sqrt (Fintype.card n) *
        ((Nat.factorial (Fintype.card n) : ℝ) * C * (|m| * X) / R j) := by
  apply euclidean_norm_le_of_coord_bound
  · positivity
  · intro i
    exact integer_coordinates_entry_bound V A Q m X C R hV hR hA hX hQ hprod i j hRj

theorem exists_fixed_det_coordinate_family
    (V : Matrix n n ℝ) (m : ℕ) (hm : 0 < m) (R : n → ℝ) (X C : ℝ)
    (hV : V.det ≠ 0) (hR : ∀ i j, |V i j| ≤ R i)
    (hRpos : ∀ j, 0 < R j) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hprod : (∏ i, R i) ≤ C * |V.det|)
    (S : Finset (Matrix n n ℝ)) (hne : S.Nonempty)
    (hspan : ∀ A ∈ S, ∀ i, m • A i ∈ Submodule.span ℤ (Set.range V))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X)
    (t : ℝ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    ∃ u : ℤ, u ≠ 0 ∧ (u : ℝ) = (m : ℝ) ^ Fintype.card n * t / V.det ∧
      ∃ T : Finset (Matrix n n ℤ), T.card = S.card ∧
        ∀ Q ∈ T, Q.det = u ∧ ∀ j,
          ‖(WithLp.toLp 2 (fun i => (Q i j : ℝ)) : EuclideanSpace ℝ n)‖ ≤
            Real.sqrt (Fintype.card n) *
              ((Nat.factorial (Fintype.card n) : ℝ) * C * ((m : ℝ) * X) / R j) := by
  classical
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  obtain ⟨T, hcard, hforward, hback⟩ := exists_coordinate_family V (m : ℝ) hmR S
    (fun A hA => exists_integer_coordinates_of_mem_span V A m (hspan A hA))
  obtain ⟨A₀, hA₀⟩ := hne
  obtain ⟨Q₀, hQ₀, hcoord₀⟩ := hback A₀ hA₀
  have ht₀ : A₀.det ≠ 0 := by rw [hdet A₀ hA₀]; exact ht
  have hdet₀ : (Q₀.det : ℝ) = (m : ℝ) ^ Fintype.card n * t / V.det := by
    simpa [hdet A₀ hA₀] using coordinates_det V A₀ (m : ℝ) hV Q₀ hcoord₀
  refine ⟨Q₀.det, coordinates_det_ne_zero V A₀ (m : ℝ) hmR ht₀ Q₀ hcoord₀,
    hdet₀, T, hcard, ?_⟩
  intro Q hQ
  obtain ⟨A, hA, hcoord⟩ := hforward Q hQ
  constructor
  · have hdetQ : (Q.det : ℝ) = (m : ℝ) ^ Fintype.card n * t / V.det := by
      simpa [hdet A hA] using coordinates_det V A (m : ℝ) hV Q hcoord
    exact_mod_cast hdetQ.trans hdet₀.symm
  · intro j
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m)] using
      integer_coordinates_column_bound V A Q (m : ℝ) X C R hV hR
        (hbound A hA) hX hC hcoord hprod j (hRpos j)

end Problem355.LatticeCoordinates

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.FixedDetReduction ===
section

namespace OAI


noncomputable section

namespace Problem355.FixedDetReduction

open scoped BigOperators

def radius (X : ℝ) (ℓ : Fin 3 → ℝ) (j : Fin 3) : ℝ := 1000 * X / ℓ j

lemma log_radius_bound (X r : ℝ) (hX : 1 ≤ X) (hr : 1 ≤ r)
    (hrX : r ≤ 1000 * X) :
    Real.log (2 * r) ≤ 12 * Real.log (2 * X) := by
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlog2 : Real.log 2 ≤ Real.log (2 * X) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hlogX : Real.log X ≤ Real.log (2 * X) :=
    Real.log_le_log hXp (by nlinarith)
  have hlog2000 : Real.log 2000 ≤ 11 * Real.log 2 := by
    have h := Real.log_le_log (show (0 : ℝ) < 2000 by norm_num)
      (show (2000 : ℝ) ≤ 2 ^ 11 by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  calc
    Real.log (2 * r) ≤ Real.log (2000 * X) :=
      Real.log_le_log (by positivity) (by nlinarith)
    _ = Real.log 2000 + Real.log X := Real.log_mul (by norm_num) hXp.ne'
    _ ≤ 11 * Real.log (2 * X) + Real.log (2 * X) :=
      add_le_add (hlog2000.trans (mul_le_mul_of_nonneg_left hlog2 (by norm_num))) hlogX
    _ = 12 * Real.log (2 * X) := by ring

lemma radius_antitone (X : ℝ) (ℓ : Fin 3 → ℝ) (hX : 0 ≤ X)
    (hℓ : ∀ j, 0 < ℓ j) (hmono : Monotone ℓ) : Antitone (radius X ℓ) := by
  intro i j hij
  exact div_le_div_of_nonneg_left (by positivity) (hℓ i) (hmono hij)

lemma one_le_radius (X : ℝ) (ℓ : Fin 3 → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    (hℓX : ∀ j, ℓ j ≤ X) (j : Fin 3) : 1 ≤ radius X ℓ j := by
  apply (le_div_iff₀ (hℓ j)).mpr
  have hXp : 0 < X := lt_of_lt_of_le (hℓ j) (hℓX j)
  nlinarith [hℓX j]

lemma radius_product_bound (X I : ℝ) (ℓ : Fin 3 → ℝ)
    (hX : 0 ≤ X) (hI : 0 < I) (hℓ : ∀ j, 0 < ℓ j)
    (hIℓ : I ≤ ∏ j, ℓ j) :
    (∏ j, radius X ℓ j) ≤ (1000 * X) ^ 3 / I := by
  have hprod : 0 < ∏ j, ℓ j := Finset.prod_pos fun j hj => hℓ j
  calc
    (∏ j, radius X ℓ j) = (1000 * X) ^ 3 / (∏ j, ℓ j) := by
      simp [radius, Finset.prod_div_distrib]
    _ ≤ (1000 * X) ^ 3 / I :=
      div_le_div_of_nonneg_left (by positivity) hI hIℓ

theorem radius_count_factor_bound (X I : ℝ) (ℓ : Fin 3 → ℝ)
    (hX : 1 ≤ X) (hI : 0 < I) (hℓ1 : ∀ j, 1 ≤ ℓ j)
    (hℓX : ∀ j, ℓ j ≤ X) (hIℓ : I ≤ ∏ j, ℓ j) :
    (∏ j, radius X ℓ j) ^ 2 * Real.log (2 * radius X ℓ 0) ^ 2 ≤
      (1000 : ℝ) ^ 6 * 144 * (X ^ 6 / I ^ 2) * Real.log (2 * X) ^ 2 := by
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hℓ : ∀ j, 0 < ℓ j := fun j => lt_of_lt_of_le zero_lt_one (hℓ1 j)
  have hr : ∀ j, 1 ≤ radius X ℓ j := one_le_radius X ℓ hℓ hℓX
  have hrX : radius X ℓ 0 ≤ 1000 * X := by
    apply (div_le_iff₀ (hℓ 0)).mpr
    nlinarith [hℓ1 0]
  have hlog := log_radius_bound X (radius X ℓ 0) hX (hr 0) hrX
  have hlognonneg : 0 ≤ Real.log (2 * radius X ℓ 0) :=
    Real.log_nonneg (by nlinarith [hr 0])
  have hprodnonneg : 0 ≤ ∏ j, radius X ℓ j :=
    Finset.prod_nonneg fun j hj => le_trans zero_le_one (hr j)
  have hprod := radius_product_bound X I ℓ hXp.le hI hℓ hIℓ
  calc
    (∏ j, radius X ℓ j) ^ 2 * Real.log (2 * radius X ℓ 0) ^ 2 ≤
        ((1000 * X) ^ 3 / I) ^ 2 * (12 * Real.log (2 * X)) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hprodnonneg hprod 2)
        (pow_le_pow_left₀ hlognonneg hlog 2) (sq_nonneg _) (sq_nonneg _)
    _ = (1000 : ℝ) ^ 6 * 144 * (X ^ 6 / I ^ 2) * Real.log (2 * X) ^ 2 := by
      ring

lemma coordinate_radius_le (X l : ℝ) (m : ℕ)
    (hX : 0 ≤ X) (hl : 0 < l) (hm : m ≤ 6) :
    Real.sqrt (Fintype.card (Fin 3)) *
      ((Nat.factorial (Fintype.card (Fin 3)) : ℝ) * 6 * ((m : ℝ) * X) / l) ≤
        1000 * X / l := by
  have hsqrt : Real.sqrt (3 : ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have hmR : (m : ℝ) ≤ 6 := by exact_mod_cast hm
  norm_num only [Fintype.card_fin, Nat.factorial, Nat.cast_ofNat]
  have hnum : Real.sqrt (3 : ℝ) * (36 * ((m : ℝ) * X)) ≤ 1000 * X := by
    calc
      Real.sqrt (3 : ℝ) * (36 * ((m : ℝ) * X)) ≤
          2 * (36 * (6 * X)) := by gcongr
      _ ≤ 1000 * X := by nlinarith
  calc
    Real.sqrt (3 : ℝ) * (36 * ((m : ℝ) * X) / l) =
        (Real.sqrt (3 : ℝ) * (36 * ((m : ℝ) * X))) / l := by ring
    _ ≤ 1000 * X / l := div_le_div_of_nonneg_right hnum hl.le

def AnisotropicEstimate (a : ℝ) : Prop :=
  ∀ (r : Fin 3 → ℝ) (u : ℤ) (T : Finset (Matrix (Fin 3) (Fin 3) ℤ)),
    Antitone r → 1 ≤ r 2 → u ≠ 0 →
    (∀ Q ∈ T, Q.det = u ∧ ∀ j,
      ‖(WithLp.toLp 2 (fun i => (Q i j : ℝ)) : EuclideanSpace ℝ (Fin 3))‖ ≤ r j) →
    (T.card : ℝ) ≤ a * (∏ j, r j) ^ 2 * Real.log (2 * r 0) ^ 2

theorem fixed_det_count_of_short_basis
    (a : ℝ) (ha : 0 ≤ a) (hanis : AnisotropicEstimate a)
    (V : Matrix (Fin 3) (Fin 3) ℝ) (m : ℕ) (hm : 0 < m) (hm6 : m ≤ 6)
    (ℓ : Fin 3 → ℝ) (X I : ℝ)
    (hV : V.det ≠ 0) (hℓ : ∀ i j, |V i j| ≤ ℓ i)
    (hℓ1 : ∀ j, 1 ≤ ℓ j) (hℓX : ∀ j, ℓ j ≤ X) (hmono : Monotone ℓ)
    (hX : 1 ≤ X) (hI : 0 < I) (hIℓ : I ≤ ∏ j, ℓ j)
    (hprod : (∏ j, ℓ j) ≤ 6 * |V.det|)
    (S : Finset (Matrix (Fin 3) (Fin 3) ℝ))
    (hspan : ∀ A ∈ S, ∀ i, m • A i ∈ Submodule.span ℤ (Set.range V))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X)
    (t : ℝ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    (S.card : ℝ) ≤ (a * 1000 ^ 6 * 144) * Real.log (2 * X) ^ 2 * X ^ 6 / I ^ 2 := by
  classical
  by_cases hne : S.Nonempty
  · have hXp : 0 < X := lt_of_lt_of_le zero_lt_one hX
    have hℓpos : ∀ j, 0 < ℓ j := fun j => lt_of_lt_of_le zero_lt_one (hℓ1 j)
    obtain ⟨u, hu, huvalue, T, hcard, hT⟩ :=
      LatticeCoordinates.exists_fixed_det_coordinate_family V m hm ℓ X 6 hV hℓ
        hℓpos hXp.le (by norm_num) hprod S hne hspan hbound t ht hdet
    have hcols : ∀ Q ∈ T, Q.det = u ∧ ∀ j,
        ‖(WithLp.toLp 2 (fun i => (Q i j : ℝ)) : EuclideanSpace ℝ (Fin 3))‖ ≤
          radius X ℓ j := by
      intro Q hQ
      refine ⟨(hT Q hQ).1, ?_⟩
      intro j
      exact ((hT Q hQ).2 j).trans (coordinate_radius_le X (ℓ j) m hXp.le (hℓpos j) hm6)
    have hcount := hanis (radius X ℓ) u T (radius_antitone X ℓ hXp.le hℓpos hmono)
      (one_le_radius X ℓ hℓpos hℓX 2) hu hcols
    have hfactor := radius_count_factor_bound X I ℓ hX hI hℓ1 hℓX hIℓ
    calc
      (S.card : ℝ) ≤ a * ((∏ j, radius X ℓ j) ^ 2 *
          Real.log (2 * radius X ℓ 0) ^ 2) := by
        simpa only [hcard, mul_assoc] using hcount
      _ ≤ a * (1000 ^ 6 * 144 * (X ^ 6 / I ^ 2) * Real.log (2 * X) ^ 2) :=
        mul_le_mul_of_nonneg_left hfactor ha
      _ = (a * 1000 ^ 6 * 144) * Real.log (2 * X) ^ 2 * X ^ 6 / I ^ 2 := by ring
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hS, Finset.card_empty, Nat.cast_zero]
    positivity

end Problem355.FixedDetReduction

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.FixedDetLattice ===
section

namespace OAI


noncomputable section

namespace Problem355.FixedDetLattice

open Module Submodule MeasureTheory
open scoped BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)

def basisMatrix (b : Basis (Fin 3) ℝ E) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => b i j

lemma orthonormal_det_eq (b : Basis (Fin 3) ℝ E) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det b = (basisMatrix b).det := by
  rw [Basis.det_apply]
  have hmat : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix b =
      (basisMatrix b).transpose := by
    ext i j
    rfl
  rw [hmat, Matrix.det_transpose]

lemma covolume_span_basis_eq_det (b : Basis (Fin 3) ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |(basisMatrix b).det| := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    LatticeLowerProduct.volumeReal_fundamentalDomain_orthonormal,
    mul_one, orthonormal_det_eq]

lemma basisMatrix_det_ne_zero (b : Basis (Fin 3) ℝ E) : (basisMatrix b).det ≠ 0 := by
  apply abs_pos.mp
  rw [← covolume_span_basis_eq_det]
  exact ZLattice.covolume_pos (Submodule.span ℤ (Set.range b)) volume

lemma basisMatrix_coord_bound (b : Basis (Fin 3) ℝ E) (i j : Fin 3) :
    |basisMatrix b i j| ≤ ‖b i‖ := by
  simpa only [basisMatrix, Real.norm_eq_abs] using PiLp.norm_apply_le (b i) j

lemma relIndex_clears_rows (L : Submodule ℤ E) (b : Basis (Fin 3) ℝ E)
    (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ i, (WithLp.toLp 2 (A i) : E) ∈ L) :
    ∀ i, (Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex L.toAddSubgroup • A i ∈
      Submodule.span ℤ (Set.range (basisMatrix b)) := by
  intro i
  have h := (Submodule.span ℤ (Set.range b)).toAddSubgroup.nsmul_relIndex_mem
    (K := L.toAddSubgroup) (g := (WithLp.toLp 2 (A i) : E)) (hA i)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp h
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
  refine ⟨c, ?_⟩
  ext j
  have hh := congrArg (fun x : E => x j) hc
  simpa [basisMatrix] using hh

theorem fixed_det_count_of_successive_basis
    (a : ℝ) (ha : 0 ≤ a) (hanis : FixedDetReduction.AnisotropicEstimate a)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hunit : ∀ x ∈ L, x ≠ 0 → 1 ≤ ‖x‖)
    (b : Basis (Fin 3) ℝ E) (hb : SuccessiveVectors.IsSuccessive L b)
    (X : ℝ) (hX : 1 ≤ X) (hlast : ‖b 2‖ ≤ X)
    (S : Finset (Matrix (Fin 3) (Fin 3) ℝ))
    (hrows : ∀ A ∈ S, ∀ i, (WithLp.toLp 2 (A i) : E) ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖(WithLp.toLp 2 (A i) : E)‖ ≤ X)
    (t : ℝ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    (S.card : ℝ) ≤ (a * 1000 ^ 6 * 144) * Real.log (2 * X) ^ 2 * X ^ 6 /
      ZLattice.covolume L ^ 2 := by
  let L₀ := Submodule.span ℤ (Set.range b)
  let m := L₀.toAddSubgroup.relIndex L.toAddSubgroup
  have hsub : L₀ ≤ L := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact hb.mem_lattice i
  have hratio : ZLattice.covolume L₀ / ZLattice.covolume L = (m : ℝ) :=
    ZLattice.covolume_div_covolume_eq_relIndex' L₀ L hsub
  have hm : 0 < m := by
    have hmR : (0 : ℝ) < m := by
      rw [← hratio]
      exact div_pos (ZLattice.covolume_pos L₀) (ZLattice.covolume_pos L)
    exact_mod_cast hmR
  have hm6 : m ≤ 6 := (SuccessiveEstimates.relIndex_le_five L b
    hb.mem_lattice hb.minimal).trans (by norm_num)
  have hest := SuccessiveEstimates.successive_basis_estimates
    (by norm_num : 0 < 3) L b hb.mem_lattice hb.minimal
  have hsqrt : Real.sqrt (3 : ℝ) ^ 3 ≤ 6 := by
    have hs : Real.sqrt (3 : ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
    have heq : Real.sqrt (3 : ℝ) ^ 3 = 3 * Real.sqrt (3 : ℝ) := by
      rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [heq]
    linarith
  have hprod : (∏ i, ‖b i‖) ≤ 6 * |(basisMatrix b).det| := by
    calc
      (∏ i, ‖b i‖) ≤ Real.sqrt (3 : ℝ) ^ 3 * ZLattice.covolume L := hest.2.1
      _ ≤ 6 * ZLattice.covolume L :=
        mul_le_mul_of_nonneg_right hsqrt (ZLattice.covolume_pos L).le
      _ ≤ 6 * ZLattice.covolume L₀ :=
        mul_le_mul_of_nonneg_left (LatticeLowerProduct.covolume_mono_reverse L₀ L hsub)
          (by norm_num)
      _ = 6 * |(basisMatrix b).det| := by rw [covolume_span_basis_eq_det]
  apply FixedDetReduction.fixed_det_count_of_short_basis a ha hanis (basisMatrix b) m hm hm6
    (fun i => ‖b i‖) X (ZLattice.covolume L volume) (basisMatrix_det_ne_zero b)
    (basisMatrix_coord_bound b) _ _ hb.monotone_norm hX (ZLattice.covolume_pos L volume)
    hest.1 hprod S _ _ t ht hdet
  · intro i
    exact hunit (b i) (hb.mem_lattice i) (b.ne_zero i)
  · intro i
    exact (hb.monotone_norm (Fin.le_last i)).trans hlast
  · intro A hA
    exact relIndex_clears_rows L b A (hrows A hA)
  · intro A hA i j
    have hcoord : |A i j| ≤ ‖(WithLp.toLp 2 (A i) : E)‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (A i) : E) j
    exact hcoord.trans (hnorm A hA i)

lemma last_norm_le_of_matrix (L : Submodule ℤ E)
    (b : Basis (Fin 3) ℝ E) (hb : SuccessiveVectors.IsSuccessive L b)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0)
    (hrows : ∀ i, (WithLp.toLp 2 (A i) : E) ∈ L)
    (X : ℝ) (hnorm : ∀ i, ‖(WithLp.toLp 2 (A i) : E)‖ ≤ X) :
    ‖b 2‖ ≤ X := by
  classical
  let v : Fin 3 → E := fun i => WithLp.toLp 2 (A i)
  have hv : LinearIndependent ℝ v := by
    convert! (Matrix.linearIndependent_rows_of_det_ne_zero hA).map'
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
        (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.injective) using 1
  let c : Basis (Fin 3) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' v hv (by simp [E])
  let W := Submodule.span ℝ (SuccessiveVectors.earlier b 2)
  have hbW : b 2 ∉ W :=
    hb.independent.notMem_span_image (by simp)
  have hex : ∃ i, v i ∉ W := by
    by_contra h
    have hall : ∀ i, v i ∈ W := by simpa using h
    have hle : Submodule.span ℝ (Set.range c) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      convert! hall i using 1
      exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hv (by simp [E])) i
    rw [c.span_eq] at hle
    exact hbW (hle (by trivial))
  obtain ⟨i, hi⟩ := hex
  exact (hb.minimal 2 (v i) (hrows i) hi).trans (hnorm i)

theorem fixed_det_count
    (a : ℝ) (ha : 0 ≤ a) (hanis : FixedDetReduction.AnisotropicEstimate a)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hunit : ∀ x ∈ L, x ≠ 0 → 1 ≤ ‖x‖)
    (X : ℝ) (hX : 1 ≤ X)
    (S : Finset (Matrix (Fin 3) (Fin 3) ℝ))
    (hrows : ∀ A ∈ S, ∀ i, (WithLp.toLp 2 (A i) : E) ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖(WithLp.toLp 2 (A i) : E)‖ ≤ X)
    (t : ℝ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    (S.card : ℝ) ≤ (a * 1000 ^ 6 * 144) * Real.log (2 * X) ^ 2 * X ^ 6 /
      ZLattice.covolume L ^ 2 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨A, hA⟩ := hS
    have hex : ∃ b : Basis (Fin 3) ℝ E, SuccessiveVectors.IsSuccessive L b := by
      obtain ⟨v, hv⟩ := SuccessiveVectors.exists_successive L 3 (by simp [E])
      refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hv.independent (by simp [E]), ?_⟩
      simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using hv
    obtain ⟨b, hb⟩ := hex
    have hlast : ‖b 2‖ ≤ X :=
      last_norm_le_of_matrix L b hb A (by simpa only [hdet A hA] using ht)
        (hrows A hA) X (hnorm A hA)
    exact fixed_det_count_of_successive_basis a ha hanis L hunit b hb X hX hlast
      S hrows hnorm t ht hdet
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem integer_fixed_det_count
    (a : ℝ) (ha : 0 ≤ a) (hanis : FixedDetReduction.AnisotropicEstimate a)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hunit : ∀ x ∈ L, x ≠ 0 → 1 ≤ ‖x‖)
    (X : ℝ) (hX : 1 ≤ X)
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hrows : ∀ A ∈ S, ∀ i, (WithLp.toLp 2 (fun j => (A i j : ℝ)) : E) ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖(WithLp.toLp 2 (fun j => (A i j : ℝ)) : E)‖ ≤ X)
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    (S.card : ℝ) ≤ (a * 1000 ^ 6 * 144) * Real.log (2 * X) ^ 2 * X ^ 6 /
      ZLattice.covolume L ^ 2 := by
  classical
  let f : Matrix (Fin 3) (Fin 3) ℤ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun A => A.map (Int.castRingHom ℝ)
  have hf : Function.Injective f := by
    intro A B h
    ext i j
    have hh := congrArg (fun C => C i j) h
    change (A i j : ℝ) = (B i j : ℝ) at hh
    exact_mod_cast hh
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injective S hf
  rw [← hcard]
  refine fixed_det_count a ha hanis L hunit X hX (S.image f) ?_ ?_ (t : ℝ)
    (by exact_mod_cast ht) ?_
  · intro A hA i
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact hrows B hB i
  · intro A hA i
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact hnorm B hB i
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    change (B.map (Int.castRingHom ℝ)).det = (t : ℝ)
    have hd := (Int.castRingHom ℝ).map_det B
    change (B.det : ℝ) = (B.map (Int.castRingHom ℝ)).det at hd
    rw [← hd, hdet B hB]

end Problem355.FixedDetLattice

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegralAmbientLattice ===
section

namespace OAI


noncomputable section
namespace Problem355.IntegralPlaneLattice
open Module MeasureTheory

instance standardLattice_isZLattice : IsZLattice ℝ standardLattice := by
  unfold standardLattice
  infer_instance

lemma castLinear_injective : Function.Injective castLinear := by
  intro v w h
  funext i
  have hi := congrArg (fun u : Ambient => u i) h
  change (v i : ℝ) = (w i : ℝ) at hi
  exact_mod_cast hi

lemma realLattice_top : realLattice ⊤ = standardLattice := by
  apply le_antisymm (realLattice_le_standard _)
  intro v hv
  choose z hz using (mem_standardLattice v).mp hv
  refine ⟨z, trivial, ?_⟩
  ext i
  exact hz i

lemma realLattice_spans (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    Submodule.span ℝ (realLattice L : Set Ambient) = ⊤ := by
  apply top_unique
  rw [← stdBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro v ⟨i, rfl⟩
  have hi : castVec (Pi.single i 1) = stdBasis i := by
    ext j
    simp [castVec, stdBasis, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hm : E • stdBasis i ∈ realLattice L := by
    refine ⟨E • Pi.single i 1, hL _, ?_⟩
    rw [map_smul]
    exact congrArg (fun u : Ambient => E • u) hi
  have hs : (E : ℝ) • stdBasis i ∈ Submodule.span ℝ (realLattice L : Set Ambient) := by
    rw [Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.subset_span hm
  exact (Submodule.smul_mem_iff _ (by exact_mod_cast hE : (E : ℝ) ≠ 0)).mp hs

lemma realLattice_isZLattice (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) : IsZLattice ℝ (realLattice L) :=
  ⟨realLattice_spans L E hE hL⟩

lemma standardLattice_covolume : ZLattice.covolume standardLattice = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain standardLattice volume
    (ZSpan.isAddFundamentalDomain stdBasis volume)]
  rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped stdBasis volume)]
  change (volume (parallelepiped (EuclideanSpace.basisFun (Fin 3) ℝ))).toReal = 1
  rw [OrthonormalBasis.volume_parallelepiped]
  simp

lemma realLattice_relIndex (L : Submodule ℤ (Fin 3 → ℤ)) :
    (realLattice L).toAddSubgroup.relIndex standardLattice.toAddSubgroup =
      L.toAddSubgroup.index := by
  rw [← realLattice_top]
  change (L.toAddSubgroup.map castLinear.toAddMonoidHom).relIndex
      ((⊤ : AddSubgroup (Fin 3 → ℤ)).map castLinear.toAddMonoidHom) = _
  rw [AddSubgroup.relIndex_map_map_of_injective _ _ castLinear_injective]
  simp

lemma one_le_norm_of_mem_standardLattice (v : Ambient) (hv : v ∈ standardLattice)
    (hv0 : v ≠ 0) : 1 ≤ ‖v‖ := by
  have hi : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv0
    ext i
    exact not_not.mp (fun hn => h ⟨i, hn⟩)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨z, hz⟩ := (mem_standardLattice v).mp hv i
  have hz0 : z ≠ 0 := by
    intro h
    apply hi
    simpa [h] using hz.symm
  have ha : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz0
  calc
    (1 : ℝ) ≤ |v i| := by simpa [hz] using ha
    _ ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

lemma one_le_norm_of_mem_realLattice (L : Submodule ℤ (Fin 3 → ℤ))
    (v : Ambient) (hv : v ∈ realLattice L) (hv0 : v ≠ 0) : 1 ≤ ‖v‖ :=
  one_le_norm_of_mem_standardLattice v (realLattice_le_standard L hv) hv0

lemma realLattice_covolume (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    ZLattice.covolume (realLattice L) = (L.toAddSubgroup.index : ℝ) := by
  let := realLattice_isZLattice L E hE hL
  have h := ZLattice.covolume_div_covolume_eq_relIndex'
    (realLattice L) standardLattice (realLattice_le_standard L)
  simpa [standardLattice_covolume, realLattice_relIndex] using h

end Problem355.IntegralPlaneLattice

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.FullIntegralLattice ===
section

namespace OAI


noncomputable section
namespace Problem355.FullIntegralLattice
open IntegralPlaneLattice

theorem fixed_det_count
    (a : ℝ) (ha : 0 ≤ a) (hanis : FixedDetReduction.AnisotropicEstimate a)
    (L : Submodule ℤ (Fin 3 → ℤ)) (m : ℤ) (hm : m ≠ 0)
    (hL : ∀ v, m • v ∈ L)
    (X : ℝ) (hX : 1 ≤ X) (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖castVec (A i)‖ ≤ X)
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    (S.card : ℝ) ≤ (a * 1000 ^ 6 * 144) * Real.log (2 * X) ^ 2 * X ^ 6 /
      (L.toAddSubgroup.index : ℝ) ^ 2 := by
  let := realLattice_isZLattice L m hm hL
  have h := FixedDetLattice.integer_fixed_det_count a ha hanis (realLattice L)
    (one_le_norm_of_mem_realLattice L) X hX S
    (fun A hA i => ⟨A i, hrows A hA i, rfl⟩) hnorm t ht hdet
  rw [realLattice_covolume L m hm hL] at h
  exact h

end Problem355.FullIntegralLattice

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.NonzeroWeightedCount ===
section

namespace OAI


noncomputable section
namespace Problem355.NonzeroWeightedCount

open Matrix
open scoped BigOperators Matrix

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

def columnTriple (A : IntMatrix) : Anisotropic.Triple :=
  (A.col 0, A.col 1, A.col 2)

lemma columnTriple_injective : Function.Injective columnTriple := by
  intro A B h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun x : Anisotropic.Triple => x.2.1) h
  have h2 := congrArg (fun x : Anisotropic.Triple => x.2.2) h
  ext i j
  fin_cases j
  · exact congrFun h0 i
  · exact congrFun h1 i
  · exact congrFun h2 i

lemma columnTriple_det (A : IntMatrix) :
    (columnTriple A).1 ⬝ᵥ ((columnTriple A).2.1 ⨯₃ (columnTriple A).2.2) = A.det := by
  simp [columnTriple, Matrix.det_fin_three, dotProduct, Fin.sum_univ_succ,
    crossProduct, Matrix.col]
  ring

def anisotropicConstant : ℝ := 35721000 * Real.pi ^ 3 / (Real.log 2) ^ 2

lemma anisotropicConstant_pos : 0 < anisotropicConstant :=
  Anisotropic.anisotropic_constant_pos

theorem anisotropic_estimate :
    FixedDetReduction.AnisotropicEstimate anisotropicConstant := by
  classical
  intro r u T hr hr2 hu hT
  have hcount := Anisotropic.anisotropic_count (T.image columnTriple) u hu
    (r 0) (r 1) (r 2) hr2 (hr (by decide : (1 : Fin 3) ≤ 2))
    (hr (by decide : (0 : Fin 3) ≤ 1))
    (by
      intro x hx
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
      rw [columnTriple_det]
      exact (hT A hA).1)
    (by
      intro x hx
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hT A hA).2 0, (hT A hA).2 1, (hT A hA).2 2⟩)
  simpa [anisotropicConstant, Finset.card_image_of_injective _ columnTriple_injective,
    Fin.prod_univ_succ, mul_assoc] using hcount

def latticeConstant : ℝ := anisotropicConstant * 1000 ^ 6 * 144

lemma latticeConstant_pos : 0 < latticeConstant := by
  unfold latticeConstant
  exact mul_pos (mul_pos anisotropicConstant_pos (by positivity)) (by norm_num)

theorem lattice_count
    (L : Submodule ℤ (Fin 3 → ℤ)) (m : ℤ) (hm : m ≠ 0)
    (hL : ∀ v, m • v ∈ L)
    (X : ℝ) (hX : 1 ≤ X) (S : Finset IntMatrix)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖IntegralPlaneLattice.castVec (A i)‖ ≤ X)
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t) :
    (S.card : ℝ) ≤ latticeConstant * Real.log (2 * X) ^ 2 * X ^ 6 /
      (L.toAddSubgroup.index : ℝ) ^ 2 :=
  FullIntegralLattice.fixed_det_count anisotropicConstant anisotropicConstant_pos.le
    anisotropic_estimate L m hm hL X hX S hrows hnorm t ht hdet

theorem weighted_lattice_count
    (L : Submodule ℤ (Fin 3 → ℤ)) (m : ℤ) (hm : m ≠ 0)
    (hL : ∀ v, m • v ∈ L)
    (X : ℝ) (hX : 1 ≤ X) (S : Finset IntMatrix)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖IntegralPlaneLattice.castVec (A i)‖ ≤ X)
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t)
    (W : IntMatrix → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hW : ∀ A ∈ S, W A ≤ w) :
    (∑ A ∈ S, W A) ≤ (w * latticeConstant) * Real.log (2 * X) ^ 2 * X ^ 6 /
      (L.toAddSubgroup.index : ℝ) ^ 2 := by
  calc
    (∑ A ∈ S, W A) ≤ ∑ _A ∈ S, w := Finset.sum_le_sum hW
    _ = w * (S.card : ℝ) := by simp [mul_comm]
    _ ≤ w * (latticeConstant * Real.log (2 * X) ^ 2 * X ^ 6 /
        (L.toAddSubgroup.index : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (lattice_count L m hm hL X hX S hrows hnorm t ht hdet) hw
    _ = _ := by ring

def boxConstant : ℝ := latticeConstant * 144 * 4 ^ 6

lemma boxConstant_pos : 0 < boxConstant := by
  unfold boxConstant
  exact mul_pos (mul_pos latticeConstant_pos (by norm_num)) (by positivity)

theorem weighted_box_count
    (L : Submodule ℤ (Fin 3 → ℤ)) (m : ℤ) (hm : m ≠ 0)
    (hL : ∀ v, m • v ∈ L)
    (N : ℝ) (hN : 1 ≤ N) (S : Finset IntMatrix)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ L)
    (hnorm : ∀ A ∈ S, ∀ i, ‖IntegralPlaneLattice.castVec (A i)‖ ≤ 4 * N)
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t)
    (W : IntMatrix → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hW : ∀ A ∈ S, W A ≤ w) :
    (∑ A ∈ S, W A) ≤ (w * boxConstant) * Real.log (2 * N) ^ 2 * N ^ 6 /
      (L.toAddSubgroup.index : ℝ) ^ 2 := by
  have hcount := weighted_lattice_count L m hm hL (4 * N) (by linarith)
    S hrows hnorm t ht hdet W w hw hW
  have hlog := FixedDetReduction.log_radius_bound N (4 * N) hN
    (by linarith) (by nlinarith)
  have hlog0 : 0 ≤ Real.log (2 * (4 * N)) := Real.log_nonneg (by linarith)
  have hlog2 := pow_le_pow_left₀ hlog0 hlog 2
  have hfactor : 0 ≤ w * latticeConstant := mul_nonneg hw latticeConstant_pos.le
  calc
    (∑ A ∈ S, W A) ≤ _ := hcount
    _ ≤ (w * latticeConstant) * (12 * Real.log (2 * N)) ^ 2 * (4 * N) ^ 6 /
        (L.toAddSubgroup.index : ℝ) ^ 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog2 hfactor) (by positivity)) (sq_nonneg _)
    _ = _ := by unfold boxConstant; ring

lemma row_norm_le_four_mul (A : IntMatrix) (N : ℝ) (hN : 0 ≤ N)
    (hbox : ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ))) (i : Fin 3) :
    ‖IntegralPlaneLattice.castVec (A i)‖ ≤ 4 * N := by
  have hcoord : ∀ j, |(IntegralPlaneLattice.castVec (A i)) j| ≤ 2 * N := by
    intro j
    have hj := hbox j
    fin_cases i
    · change |(A 0 j : ℝ)| ≤ 2 * N
      rw [abs_of_nonneg hj.1]
      linarith [hj.2.1]
    · change |(A 1 j : ℝ)| ≤ 2 * N
      rw [abs_of_nonneg hj.2.2.1]
      linarith [hj.2.2.2.1]
    · change |(A 2 j : ℝ)| ≤ 2 * N
      rw [abs_of_nonneg (hN.trans hj.2.2.2.2.1)]
      exact hj.2.2.2.2.2.le
  have h := LatticeCoordinates.euclidean_norm_le_of_coord_bound
    (IntegralPlaneLattice.castVec (A i)) (2 * N) (by positivity) hcoord
  have hs : Real.sqrt (3 : ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
  simp only [Fintype.card_fin] at h
  apply h.trans
  calc
    Real.sqrt (3 : ℝ) * (2 * N) ≤ 2 * (2 * N) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 4 * N := by ring

theorem weighted_orbit_count
    (B k b e : ℕ) (hB : 0 < B) (hb : b ≤ k) (he : e ≤ k) (hbe : b ≤ e)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hC : C = (P : Matrix _ _ _) *
      DiagonalStabilizer.diagonal3 (R := ZMod (B ^ k)) (B ^ b) (B ^ e) *
        (Q : Matrix _ _ _))
    (N : ℝ) (hN : 1 ≤ N) (S : Finset IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ)))
    (t : ℤ) (ht : t ≠ 0) (hdet : ∀ A ∈ S, A.det = t)
    (W : IntMatrix → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hW : ∀ A ∈ S, W A ≤ w) :
    (∑ A ∈ S, W A) ≤ (w * boxConstant) * Real.log (2 * N) ^ 2 * N ^ 6 /
      ((B : ℝ) ^ b * (B : ℝ) ^ e) ^ 2 := by
  let : NeZero B := ⟨ne_of_gt hB⟩
  let L := (RowLattice.integerRowLattice (B ^ k) C).toIntSubmodule
  have hL : ∀ v, (B ^ e : ℤ) • v ∈ L := by
    intro v
    change (B ^ e : ℤ) • v ∈ RowLattice.integerRowLattice (B ^ k) C
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact RowLattice.nsmul_mem_integerRowLattice_prime_power B k b e hbe C P Q hC v
  have hm : (B ^ e : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero e (ne_of_gt hB)
  have hc := weighted_box_count L (B ^ e : ℤ) hm hL N hN S
    (fun A hA i => OrbitRowLattice.row_mem_integerRowLattice_of_reduction_mem_slOrbit
      (B ^ k) C A (horbit A hA) i)
    (fun A hA i => row_norm_le_four_mul A N (by linarith) (hbox A hA) i)
    t ht hdet W w hw hW
  have hi : L.toAddSubgroup.index = B ^ b * B ^ e :=
    RowLattice.integerRowLattice_index_prime_power B k b e hb he C P Q hC
  simpa only [hi, Nat.cast_mul, Nat.cast_pow] using hc

end Problem355.NonzeroWeightedCount

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SmallDeterminantReduction ===
section

namespace OAI


namespace Problem355.SmallDeterminantReduction

theorem cast_ne_zero_of_abs_lt (q : ℕ) (t : ℤ) (ht : t ≠ 0)
    (hsmall : |t| < (q : ℤ)) : (t : ZMod q) ≠ 0 := by
  intro hzero
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd t q).mp hzero
  have hdabs : (q : ℤ) ∣ |t| := by
    obtain ⟨z, hz⟩ := hd
    refine ⟨|z|, ?_⟩
    rw [hz, abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
  have hle : (q : ℤ) ≤ |t| := Int.le_of_dvd (abs_pos.mpr ht) hdabs
  omega

theorem reduction_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) (A : Matrix n n ℤ) (hdet : A.det ≠ 0)
    (hsmall : |A.det| < (q : ℤ)) :
    (A.map (Int.castRingHom (ZMod q))).det ≠ 0 := by
  change ((Int.castRingHom (ZMod q)).mapMatrix A).det ≠ 0
  rw [← (Int.castRingHom (ZMod q)).map_det]
  exact cast_ne_zero_of_abs_lt q A.det hdet hsmall

theorem reduction_columns_linearIndependent {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) [Fact q.Prime] (A : Matrix n n ℤ) (hdet : A.det ≠ 0)
    (hsmall : |A.det| < (q : ℤ)) :
    LinearIndependent (ZMod q) (fun j i => (A i j : ZMod q)) := by
  exact Matrix.linearIndependent_cols_of_det_ne_zero
    (reduction_det_ne_zero q A hdet hsmall)

theorem reduction_columns_affineIndependent {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℕ) [Fact q.Prime] (A : Matrix n n ℤ) (hdet : A.det ≠ 0)
    (hsmall : |A.det| < (q : ℤ)) :
    AffineIndependent (ZMod q) (fun j i => (A i j : ZMod q)) :=
  (reduction_columns_linearIndependent q A hdet hsmall).affineIndependent

end Problem355.SmallDeterminantReduction

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SmallDeterminantWeight ===
section

namespace OAI


noncomputable section

namespace Problem355.SmallDeterminantWeight

theorem intCast_ne_zero_of_abs_lt {q : ℕ} {t : ℤ}
    (ht : t ≠ 0) (hsmall : |t| < (q : ℤ)) : (t : ZMod q) ≠ 0 := by
  intro hzero
  have hdvd : (q : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t q).mp hzero
  have hle := Int.le_abs_of_dvd ht hdvd
  omega

theorem det_map_ne_zero {q : ℕ} (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    (A.map (Int.castRingHom (ZMod q))).det ≠ 0 := by
  have hd := (Int.castRingHom (ZMod q)).map_det A
  change (A.det : ZMod q) = (A.map (Int.castRingHom (ZMod q))).det at hd
  rw [← hd]
  exact intCast_ne_zero_of_abs_lt hdet hsmall

theorem affineIndependent_columns {q : ℕ} [Fact q.Prime]
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    AffineIndependent (ZMod q) (fun j i => (A i j : ZMod q)) := by
  exact (Matrix.linearIndependent_cols_of_det_ne_zero
    (det_map_ne_zero A hdet hsmall)).affineIndependent

theorem weight_le_eight {q : ℕ} [Fact q.Prime]
    [Fintype ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))]
    (S : Finset (Fin 3 → ZMod q)) (hS : S.Nonempty)
    (T : Finset ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)))
    (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)) ≤
      2 * T.card)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det ≠ 0) (hsmall : |A.det| < (q : ℤ)) :
    AuxiliaryWeights.affineInclusionWeight S T (fun j i => (A i j : ZMod q)) ≤ 8 :=
  AuxiliaryWeights.affineInclusionWeight_le_eight S hS T hT hsize _
    (affineIndependent_columns A hdet hsmall)

theorem sum_weight_le_eight_mul_card {q : ℕ} [Fact q.Prime]
    [Fintype ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))]
    (S : Finset (Fin 3 → ZMod q)) (hS : S.Nonempty)
    (T : Finset ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)))
    (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)) ≤
      2 * T.card)
    (F : Finset (Matrix (Fin 3) (Fin 3) ℤ)) (t : ℤ)
    (ht : t ≠ 0) (hsmall : |t| < (q : ℤ))
    (hdet : ∀ A ∈ F, A.det = t) :
    (∑ A ∈ F, AuxiliaryWeights.affineInclusionWeight S T
      (fun j i => (A i j : ZMod q))) ≤ 8 * (F.card : ℝ) := by
  calc
    (∑ A ∈ F, AuxiliaryWeights.affineInclusionWeight S T
      (fun j i => (A i j : ZMod q))) ≤ ∑ _A ∈ F, (8 : ℝ) := by
      apply Finset.sum_le_sum
      intro A hA
      exact weight_le_eight S hS T hT hsize A
        (by simpa only [hdet A hA] using ht)
        (by simpa only [hdet A hA] using hsmall)
    _ = 8 * (F.card : ℝ) := by simp [mul_comm]

abbrev Space (q : ℕ) := Fin 3 → ZMod q
abbrev AffineGroup (q : ℕ) := Space q ≃ᵃ[ZMod q] Space q

variable (q : ℕ) [Fact q.Prime] [Fintype (AffineGroup q)]

theorem normalized_affine_weight_le_eight
    (M : Matrix (Fin 3) (Fin 3) ℤ) (hdet : M.det ≠ 0)
    (hsmall : |M.det| < (q : ℤ))
    (S : Finset (Space q)) (hS : S.Nonempty)
    (G : Finset (AffineGroup q)) (hG : G.Nonempty)
    (hsize : Fintype.card (AffineGroup q) ≤ 2 * G.card) :
    ((q : ℝ) ^ 3 / S.card) ^ 3 *
      (((G.filter (fun e => ∀ j, e.symm (fun i => (M i j : ZMod q)) ∈ S)).card : ℝ) /
        G.card) ≤ 8 := by
  classical
  let p : AuxiliaryWeights.AffineFamily (ZMod q) (Space q) (Fin 3) :=
    ⟨fun j i => (M i j : ZMod q),
      SmallDeterminantReduction.reduction_columns_affineIndependent q M hdet hsmall⟩
  simpa only [ZMod.card, p] using
    AuxiliaryWeights.affine_triple_weight_le_eight p S hS G hG hsize

theorem sum_normalized_affine_weight_le
    (T : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hdet : ∀ M ∈ T, M.det ≠ 0 ∧ |M.det| < (q : ℤ))
    (S : Finset (Space q)) (hS : S.Nonempty)
    (G : Finset (AffineGroup q)) (hG : G.Nonempty)
    (hsize : Fintype.card (AffineGroup q) ≤ 2 * G.card) :
    (∑ M ∈ T, ((q : ℝ) ^ 3 / S.card) ^ 3 *
      (((G.filter (fun e => ∀ j, e.symm (fun i => (M i j : ZMod q)) ∈ S)).card : ℝ) /
        G.card)) ≤ 8 * T.card := by
  classical
  calc
    _ ≤ ∑ _M ∈ T, (8 : ℝ) := by
      apply Finset.sum_le_sum
      intro M hM
      exact normalized_affine_weight_le_eight q M (hdet M hM).1 (hdet M hM).2
        S hS G hG hsize
    _ = 8 * T.card := by simp [mul_comm]

end Problem355.SmallDeterminantWeight

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.NonzeroAuxiliaryCount ===
section

namespace OAI


noncomputable section
namespace Problem355.NonzeroAuxiliaryCount

open NonzeroWeightedCount
open scoped BigOperators

def countConstant : ℝ := 8 * boxConstant

lemma countConstant_pos : 0 < countConstant := mul_pos (by norm_num) boxConstant_pos

theorem weighted_orbit_count
    {B k q : ℕ} (hB : 0 < B) [Fact q.Prime]
    [Fintype ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (U : Finset (Fin 3 → ZMod q)) (hU : U.Nonempty)
    (T : Finset ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)))
    (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)) ≤
      2 * T.card)
    (N : ℝ) (hN : 1 ≤ N) (S : Finset IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ)))
    (t : ℤ) (ht : t ≠ 0) (htq : |t| < (q : ℤ)) (hdet : ∀ A ∈ S, A.det = t) :
    (∑ A ∈ S, AuxiliaryWeights.affineInclusionWeight U T
      (fun j i => (A i j : ZMod q))) ≤
        countConstant * Real.log (2 * N) ^ 2 * N ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  apply NonzeroWeightedCount.weighted_orbit_count B k d.b d.e hB d.b_le_k d.e_le_k
    d.b_le_e C d.left d.right _ N hN S horbit hbox t ht hdet _ 8 (by norm_num)
  · intro A hA
    exact SmallDeterminantWeight.weight_le_eight U hU T hT hsize A
      (by simpa only [hdet A hA] using ht) (by simpa only [hdet A hA] using htq)
  · simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

theorem weighted_law_count
    {B k q H : ℕ} (hB : 0 < B) [Fact q.Prime]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (aux : AuxiliarySampling.Law q H)
    (N : ℝ) (hN : 1 ≤ N) (S : Finset IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ)))
    (t : ℤ) (ht : t ≠ 0) (htq : |t| < (q : ℤ)) (hdet : ∀ A ∈ S, A.det = t) :
    (∑ A ∈ S, LiftingProbability.auxiliaryWeight q aux.size aux.weight aux.sets
      (fun j i => (A i j : ZMod q))) ≤
        countConstant * Real.log (2 * N) ^ 2 * N ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  apply NonzeroWeightedCount.weighted_orbit_count B k d.b d.e hB d.b_le_k d.e_le_k
    d.b_le_e C d.left d.right _ N hN S horbit hbox t ht hdet _ 8 (by norm_num)
  · intro A hA
    apply aux.weight_le_eight
    exact SmallDeterminantWeight.affineIndependent_columns A
      (by simpa only [hdet A hA] using ht) (by simpa only [hdet A hA] using htq)
  · simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

end Problem355.NonzeroAuxiliaryCount

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZeroCountNormalization ===
section

namespace OAI


noncomputable section
namespace Problem355.ZeroCountNormalization

open Matrix
open scoped BigOperators Matrix

open scoped Classical

theorem log_four_mul_le_two_log_two_mul {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) ≤ 2 * Real.log (2 * N) := by
  have hpos : 0 < 4 * N := by positivity
  have hscale : 4 * N ≤ (2 * N) ^ 2 := by nlinarith
  have h := Real.log_le_log hpos hscale
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

theorem normal_log_le_squared_log {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) / Real.log 2 ≤
      (2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlower : Real.log (2 : ℝ) ≤ Real.log (2 * N) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hratio : 1 ≤ Real.log (2 * N) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by simpa using hlower)
  calc
    Real.log (4 * N) / Real.log 2 ≤
        (2 * Real.log (2 * N)) / Real.log 2 :=
      div_le_div_of_nonneg_right (log_four_mul_le_two_log_two_mul hN) hlog2.le
    _ = 2 * (Real.log (2 * N) / Real.log 2) := by ring
    _ ≤ 2 * (Real.log (2 * N) / Real.log 2) ^ 2 := by nlinarith
    _ = (2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2 := by ring

theorem count_le_squared_log_of_one_log {mass C N I : ℝ}
    (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hcount : mass ≤ 4 * (C * N ^ 6 / I ^ 2) *
      (Real.log (4 * N) / Real.log 2)) :
    mass ≤ (8 * C / (Real.log 2) ^ 2) *
      (Real.log (2 * N)) ^ 2 * N ^ 6 / I ^ 2 := by
  calc
    mass ≤ 4 * (C * N ^ 6 / I ^ 2) *
        (Real.log (4 * N) / Real.log 2) := hcount
    _ ≤ 4 * (C * N ^ 6 / I ^ 2) *
        ((2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2) :=
      mul_le_mul_of_nonneg_left (normal_log_le_squared_log hN) (by positivity)
    _ = _ := by ring

theorem weighted_count_le_squared_log_of_normal_shell_bound
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (N : ℕ) (hN : 1 ≤ N)
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ 2 * (N : ℤ))
    (C I : ℝ) (hC : 0 ≤ C)
    (hshell : ∀ i : ℕ,
      ∑ w ∈ (PrimitiveNormal.normalBox (2 * (N : ℤ))).filter (fun w =>
        (2 : ℝ) ^ i ≤ ‖PrimitiveNormal.toEuclidean w‖ ∧
          ‖PrimitiveNormal.toEuclidean w‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A ≤ C * (N : ℝ) ^ 6 / I ^ 2) :
    ∑ A ∈ S, W A ≤ (8 * C / (Real.log 2) ^ 2) *
      (Real.log (2 * (N : ℝ))) ^ 2 * (N : ℝ) ^ 6 / I ^ 2 := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply count_le_squared_log_of_one_log hNR hC
  have hX : (1 : ℤ) ≤ 2 * (N : ℤ) := by omega
  have h := PrimitiveNormal.weighted_count_le_log_of_normal_shell_bound S W hW
    hdet hheight hproj (2 * (N : ℤ)) hX hbound
    (show 0 ≤ C * (N : ℝ) ^ 6 / I ^ 2 by positivity) hshell
  have harg : (2 : ℝ) * ((2 * (N : ℤ) : ℤ) : ℝ) = 4 * (N : ℝ) := by
    push_cast
    ring
  rw [harg] at h
  exact h

theorem normalization_constant_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ 8 * C / (Real.log 2) ^ 2 := by positivity

theorem normalization_constant_pos {C : ℝ} (hC : 0 < C) :
    0 < 8 * C / (Real.log 2) ^ 2 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  positivity

end Problem355.ZeroCountNormalization

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PrimePowerRowData ===
section

namespace OAI


noncomputable section

namespace Problem355.PrimePowerRowData

open Matrix PrimitiveNormal PairingDivisor

def integerLift {h : ℕ} (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  C.map (fun z => (z.val : ℤ))

@[simp] theorem integerLift_reduction {h : ℕ} [NeZero h]
    (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    (integerLift C).map (Int.castRingHom (ZMod h)) = C := by
  ext i j
  simp [integerLift]

abbrev rowModule {h : ℕ} (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    Submodule ℤ (Fin 3 → ℤ) :=
  (RowLattice.integerRowLattice h C).toIntSubmodule

variable {B k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))}

theorem integerLift_row_mem (hB : B.Prime) (i : Fin 3) :
    integerLift C i ∈ rowModule C := by
  let : NeZero B := ⟨hB.ne_zero⟩
  exact RowLattice.row_mem_integerRowLattice_of_reduction_eq (B ^ k)
    (integerLift C) C 1 (by simpa only [Matrix.one_mul] using integerLift_reduction C) i

theorem integerLift_diagonalization (d : PrimePowerData B k C) (hB : B.Prime) :
    (integerLift C).map (Int.castRingHom (ZMod (B ^ k))) =
      (d.left : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ d.b, (B : ZMod (B ^ k)) ^ d.e] *
          (d.right : Matrix _ _ _) := by
  let : NeZero B := ⟨hB.ne_zero⟩
  rw [integerLift_reduction]
  simpa only [Nat.cast_pow] using d.diagonalization

theorem rowModule_index (d : PrimePowerData B k C) (hB : B.Prime) :
    (rowModule C).toAddSubgroup.index = B ^ (d.b + d.e) := by
  change (RowLattice.integerRowLattice (B ^ k) C).index = _
  rw [d.row_lattice_index hB.ne_zero, pow_add]

theorem larger_divisor_nsmul_mem (d : PrimePowerData B k C) (v : Fin 3 → ℤ) :
    (B ^ d.e) • v ∈ rowModule C :=
  d.multiple_mem_row_lattice v

theorem larger_divisor_zsmul_mem (d : PrimePowerData B k C) (v : Fin 3 → ℤ) :
    ((B ^ d.e : ℕ) : ℤ) • v ∈ rowModule C := by
  simpa only [Nat.cast_smul_eq_nsmul] using larger_divisor_nsmul_mem d v

theorem larger_divisor_isUnit (d : PrimePowerData B k C) {q : ℕ}
    (hcop : (B ^ k).Coprime q) :
    IsUnit (((B ^ d.e : ℕ) : ℤ) : ZMod q) := by
  have he : (B ^ d.e).Coprime q :=
    hcop.of_dvd_left (Nat.pow_dvd_pow B d.e_le_k)
  simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime (B ^ d.e) q).mpr he

theorem pairing_pos_and_dvd (d : PrimePowerData B k C) (hB : B.Prime)
    (x : Fin 3 → ℤ) (hx : IsPrimitive x) :
    0 < pairingDivisor (rowModule C).toAddSubgroup x ∧
      pairingDivisor (rowModule C).toAddSubgroup x ∣ B ^ d.e := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  exact pairingDivisor_pos_and_dvd (rowModule C).toAddSubgroup x z hz
    (B ^ d.e) (pow_pos hB.pos _) (larger_divisor_nsmul_mem d)

theorem pairing_cube_le (d : PrimePowerData B k C) (hB : B.Prime)
    (x : Fin 3 → ℤ) (hx : IsPrimitive x) :
    (pairingDivisor (rowModule C).toAddSubgroup x : ℝ) ^ 3 ≤
      ((B : ℝ) ^ (d.b + d.e)) * ((B : ℝ) ^ k) ^ 2 := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  have h := LatticeMoment.pairing_divisor_cube_div_index_le
    (rowModule C).toAddSubgroup x z B d.b d.e k hB.pos d.e_le_k hz
    (larger_divisor_nsmul_mem d)
  have hpos : 0 < (B : ℝ) ^ d.b * (B : ℝ) ^ d.e := by
    have : (0 : ℝ) < B := by exact_mod_cast hB.pos
    positivity
  have hd := (div_le_iff₀ hpos).mp h
  simpa only [pow_add, mul_comm] using hd

theorem plane_covolume (d : PrimePowerData B k C) (hB : B.Prime)
    (x : Fin 3 → ℤ) (hx : IsPrimitive x) :
    ZLattice.covolume (IntegralPlaneLattice.latticeIn x (rowModule C)) =
      ((B : ℝ) ^ (d.b + d.e)) * ‖toEuclidean x‖ /
        (pairingDivisor (rowModule C).toAddSubgroup x : ℝ) := by
  rw [ZeroAffineShell.canonical_pairing_covolume x hx (rowModule C)
    (B ^ d.e) (pow_pos hB.pos _) (larger_divisor_nsmul_mem d),
    rowModule_index d hB]
  push_cast
  rfl

theorem orbit_rows_mem (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod (B ^ k))) ∈ Section04Orbit.slOrbit C)
    (i : Fin 3) : A i ∈ rowModule C :=
  OrbitRowLattice.row_mem_integerRowLattice_of_reduction_mem_slOrbit (B ^ k) C A hA i

end Problem355.PrimePowerRowData

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZeroRowData ===
section

namespace OAI


noncomputable section

namespace Problem355.PrimePowerData

open ZeroDeterminantCount

variable {B k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))}

def toZeroRowData (d : PrimePowerData B k C) (hB : B.Prime) : RowData where
  B := B
  b := d.b
  e := d.e
  k := k
  prime := hB
  e_le_k := d.e_le_k
  L := PrimePowerRowData.rowModule C
  C := PrimePowerRowData.integerLift C
  P := d.left
  Q := d.right
  diagonal := PrimePowerRowData.integerLift_diagonalization d hB
  contains := PrimePowerRowData.larger_divisor_nsmul_mem d
  rows := PrimePowerRowData.integerLift_row_mem hB
  index_eq := PrimePowerRowData.rowModule_index d hB

@[simp] theorem toZeroRowData_L (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).L =
      (RowLattice.integerRowLattice (B ^ k) C).toIntSubmodule := rfl

@[simp] theorem toZeroRowData_h (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).h = (B : ℝ) ^ k := rfl

@[simp] theorem toZeroRowData_I (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).I = B ^ (d.b + d.e) := rfl

@[simp] theorem toZeroRowData_E (d : PrimePowerData B k C) (hB : B.Prime) :
    (d.toZeroRowData hB).E = B ^ d.e := rfl

theorem toZeroRowData_index_real (d : PrimePowerData B k C) (hB : B.Prime) :
    ((d.toZeroRowData hB).I : ℝ) = (B : ℝ) ^ d.b * (B : ℝ) ^ d.e := by
  simp only [toZeroRowData_I, pow_add, Nat.cast_mul, Nat.cast_pow]

theorem orbit_rows_mem_toZeroRowData (d : PrimePowerData B k C) (hB : B.Prime)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod (B ^ k))) ∈ Section04Orbit.slOrbit C)
    (i : Fin 3) : A i ∈ (d.toZeroRowData hB).L :=
  PrimePowerRowData.orbit_rows_mem A hA i

theorem toZeroRowData_E_isUnit (d : PrimePowerData B k C) (hB : B.Prime)
    {q : ℕ} (hcop : (B ^ k).Coprime q) :
    IsUnit ((d.toZeroRowData hB).E : ZMod q) := by
  simpa only [toZeroRowData_E, Int.cast_natCast] using
    PrimePowerRowData.larger_divisor_isUnit d hcop

end Problem355.PrimePowerData

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.UniformFixedFiberCount ===
section

namespace OAI


noncomputable section

namespace Problem355.UniformFixedFiberCount

open Finset

lemma log_four_mul_le {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) ≤ 2 * Real.log (2 * N) :=
  ZeroCountNormalization.log_four_mul_le_two_log_two_mul hN

lemma normal_log_le_log_square {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) / Real.log 2 ≤
      (2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2 :=
  ZeroCountNormalization.normal_log_le_squared_log hN

def commonConstant (Czero Cnonzero : ℝ) : ℝ :=
  Cnonzero + 2 * Czero / (Real.log 2) ^ 2

lemma commonConstant_nonneg {Czero Cnonzero : ℝ}
    (hzero : 0 ≤ Czero) (hnonzero : 0 ≤ Cnonzero) :
    0 ≤ commonConstant Czero Cnonzero := by
  unfold commonConstant
  positivity

theorem sum_fiber_le {α : Type*} (S : Finset α) (d : α → ℤ) (W : α → ℝ)
    {N U Czero Cnonzero : ℝ} (hN : 1 ≤ N) (hU : 0 ≤ U)
    (hCzero : 0 ≤ Czero) (hCnonzero : 0 ≤ Cnonzero)
    (hzero : (∑ x ∈ S.filter (fun x => d x = 0), W x) ≤
      Czero * (Real.log (4 * N) / Real.log 2) * U)
    (t : ℤ) (hnonzero : t ≠ 0 →
      (∑ x ∈ S.filter (fun x => d x = t), W x) ≤
        Cnonzero * (Real.log (2 * N)) ^ 2 * U) :
    (∑ x ∈ S.filter (fun x => d x = t), W x) ≤
      commonConstant Czero Cnonzero * (Real.log (2 * N)) ^ 2 * U := by
  classical
  by_cases ht : t = 0
  · subst t
    apply hzero.trans
    have habs := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (normal_log_le_log_square hN) hCzero) hU
    have hextra : 0 ≤ Cnonzero * (Real.log (2 * N)) ^ 2 * U := by positivity
    unfold commonConstant
    simp only [div_eq_mul_inv] at habs ⊢
    nlinarith only [habs, hextra]
  · apply (hnonzero ht).trans
    have hextra : 0 ≤ (2 * Czero / (Real.log 2) ^ 2) *
        (Real.log (2 * N)) ^ 2 * U := by positivity
    unfold commonConstant
    simp only [div_eq_mul_inv] at hextra ⊢
    nlinarith only [hextra]

theorem lifted_small_event_le_of_cases
    {X A Ω B : Type*} [DecidableEq X] [DecidableEq A] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (hw : ∀ ω, 0 ≤ w ω) (S : Finset X)
    {τ : ℤ} (hwidth : 2 * τ < h) (c : ZMod h)
    (hres : ∀ x ∈ S, f x ∈ O → (d x : ZMod h) = c)
    {D E c₀ Czero Cnonzero : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hc₀ : 0 < c₀)
    (hCzero : 0 ≤ Czero) (hCnonzero : 0 ≤ Cnonzero)
    (horbit : c₀ * (h : ℝ) ^ 8 / (D ^ 3 * E ^ 2) ≤ (O.card : ℝ))
    (hzero :
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = 0),
        LiftingProbability.auxiliaryWeight q s w V (g x)) ≤
          Czero * (Real.log (4 * ((L * (h * q) : ℕ) : ℝ)) / Real.log 2) *
            ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2))
    (hnonzero : ∀ t : ℤ, |t| ≤ τ → t ≠ 0 →
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = t),
        LiftingProbability.auxiliaryWeight q s w V (g x)) ≤
          Cnonzero * (Real.log (2 * ((L * (h * q) : ℕ) : ℝ))) ^ 2 *
            ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2)) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ),
      LiftingProbability.liftedMass f g O w V s (L ^ 9) x) ≤
        (commonConstant Czero Cnonzero / c₀) *
          (Real.log (2 * ((L * (h * q) : ℕ) : ℝ))) ^ 2 * (h : ℝ) * D /
            ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  classical
  apply LiftingProbability.lifted_small_event_le f g d O hO w V s h q L
    hs hh hq hL hw S hwidth c hres hD hE hc₀
    (commonConstant_nonneg hCzero hCnonzero) horbit
  intro t ht
  have hN : (1 : ℝ) ≤ ((L * (h * q) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hL (Nat.mul_pos hh hq)
  have hz :
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = 0),
        LiftingProbability.auxiliaryWeight q s w V (g x)) ≤
          Czero * (Real.log (4 * ((L * (h * q) : ℕ) : ℝ)) / Real.log 2) *
            (((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2)) := by
    simpa only [mul_div_assoc] using hzero
  have hb := sum_fiber_le (S.filter (fun x => f x ∈ O)) d
    (fun x => LiftingProbability.auxiliaryWeight q s w V (g x))
    hN (show 0 ≤ ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2) by positivity)
    hCzero hCnonzero hz t (fun hne => by
      simpa only [mul_div_assoc] using hnonzero t ht hne)
  simpa only [mul_div_assoc] using hb

theorem matrix_fiber_le_of_zero_count
    {B k q : ℕ} (hB : 0 < B) [Fact q.Prime]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (N : ℝ) (hN : 1 ≤ N) (S : Finset NonzeroWeightedCount.IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox N (fun i => (A i j : ℝ)))
    (W : NonzeroWeightedCount.IntMatrix → ℝ) (w Czero : ℝ)
    (hw : 0 ≤ w) (hCzero : 0 ≤ Czero)
    (hW : ∀ A ∈ S,
      AffineIndependent (ZMod q) (fun j i => (A i j : ZMod q)) → W A ≤ w)
    (hzero : (∑ A ∈ S.filter (fun A => A.det = 0), W A) ≤
      Czero * (Real.log (4 * N) / Real.log 2) * N ^ 6 /
        ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ A ∈ S.filter (fun A => A.det = t), W A) ≤
      commonConstant Czero (w * NonzeroWeightedCount.boxConstant) *
        Real.log (2 * N) ^ 2 * N ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  classical
  have hz : (∑ A ∈ S.filter (fun A => A.det = 0), W A) ≤
      Czero * (Real.log (4 * N) / Real.log 2) *
        (N ^ 6 / ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2) := by
    simpa only [mul_div_assoc] using hzero
  have hdiag : C = (d.left : Matrix _ _ _) *
      DiagonalStabilizer.diagonal3 (R := ZMod (B ^ k)) (B ^ d.b) (B ^ d.e) *
        (d.right : Matrix _ _ _) := by
    simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization
  have hb := sum_fiber_le S Matrix.det W hN
    (show 0 ≤ N ^ 6 / ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 by positivity)
    hCzero (mul_nonneg hw NonzeroWeightedCount.boxConstant_pos.le) hz t (by
      intro ht
      have hc := NonzeroWeightedCount.weighted_orbit_count B k d.b d.e hB
        d.b_le_k d.e_le_k d.b_le_e C d.left d.right hdiag N hN
        (S.filter (fun A => A.det = t))
        (fun A hA => horbit A (Finset.mem_filter.mp hA).1)
        (fun A hA => hbox A (Finset.mem_filter.mp hA).1)
        t ht (fun A hA => (Finset.mem_filter.mp hA).2) W w hw (by
          intro A hA
          obtain ⟨hAS, hAt⟩ := Finset.mem_filter.mp hA
          exact hW A hAS (SmallDeterminantWeight.affineIndependent_columns A
            (by simpa only [hAt] using ht) (by simpa only [hAt] using htq)))
      simpa only [mul_div_assoc] using hc)
  simpa only [mul_div_assoc] using hb

lemma box_height_ne_zero {N : ℕ} (hN : 1 ≤ N)
    (A : NonzeroWeightedCount.IntMatrix)
    (hbox : ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)))
    (j : Fin 3) : A 2 j ≠ 0 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hp : (0 : ℝ) < A 2 j := hNp.trans_le (hbox j).2.2.2.2.1
  intro hz
  simp only [hz, Int.cast_zero, lt_self_iff_false] at hp

lemma box_abs_le_two_mul {N : ℕ} (A : NonzeroWeightedCount.IntMatrix)
    (hbox : ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)))
    (i j : Fin 3) : |A i j| ≤ (2 * N : ℕ) := by
  have hr : |(A i j : ℝ)| ≤ 2 * (N : ℝ) := by
    have hj := hbox j
    fin_cases i
    · change |(A 0 j : ℝ)| ≤ 2 * (N : ℝ)
      rw [abs_of_nonneg hj.1]
      linarith [hj.2.1, Nat.cast_nonneg (α := ℝ) N]
    · change |(A 1 j : ℝ)| ≤ 2 * (N : ℝ)
      rw [abs_of_nonneg hj.2.2.1]
      linarith [hj.2.2.2.1, Nat.cast_nonneg (α := ℝ) N]
    · change |(A 2 j : ℝ)| ≤ 2 * (N : ℝ)
      rw [abs_of_nonneg ((Nat.cast_nonneg N).trans hj.2.2.2.2.1)]
      exact hj.2.2.2.2.2.le
  exact_mod_cast hr

def countConstant : ℝ :=
  commonConstant AuxiliaryZeroCount.countConstant (8 * NonzeroWeightedCount.boxConstant)

lemma countConstant_nonneg : 0 ≤ countConstant :=
  commonConstant_nonneg AuxiliaryZeroCount.countConstant_nonneg
    (mul_nonneg (by norm_num) NonzeroWeightedCount.boxConstant_pos.le)

lemma countConstant_pos : 0 < countConstant := by
  unfold countConstant commonConstant
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) NonzeroWeightedCount.boxConstant_pos)
    (by have := AuxiliaryZeroCount.countConstant_nonneg; positivity)

theorem matrix_fiber_le
    {B k q : ℕ} (hB : B.Prime) [Fact q.Prime]
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) (d : PrimePowerData B k C)
    (L : AuxiliarySampling.Law q ((B ^ k) ^ 2))
    (hcop : (B ^ k).Coprime q) (hparam : ((B : ℝ) ^ k) ^ 26 ≤ (q : ℝ))
    (N : ℕ) (hN : 1 ≤ N) (S : Finset NonzeroWeightedCount.IntMatrix)
    (horbit : ∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
      Section04Orbit.slOrbit C)
    (hbox : ∀ A ∈ S, ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)))
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      PlaneRowTransport.projectedColumn A i ≠ PlaneRowTransport.projectedColumn A j)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ A ∈ S.filter (fun A => A.det = t),
      LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
        (A.map (Int.castRingHom (ZMod q))).col) ≤
      countConstant * Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
        ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  classical
  have hz := AuxiliaryZeroCount.weighted_count_le_log (d.toZeroRowData hB) q N hN
    (d.toZeroRowData_E_isUnit hB hcop)
    (by simpa only [PrimePowerData.toZeroRowData_h] using hparam) L
    (S.filter (fun A => A.det = 0))
    (fun A hA => (Finset.mem_filter.mp hA).2)
    (fun A hA i => d.orbit_rows_mem_toZeroRowData hB A
      (horbit A (Finset.mem_filter.mp hA).1) i)
    (fun A hA => box_height_ne_zero hN A (hbox A (Finset.mem_filter.mp hA).1))
    (fun A hA => hproj A (Finset.mem_filter.mp hA).1)
    (fun A hA => box_abs_le_two_mul A (hbox A (Finset.mem_filter.mp hA).1))
  have hzero : (∑ A ∈ S.filter (fun A => A.det = 0),
      LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
        (A.map (Int.castRingHom (ZMod q))).col) ≤
      AuxiliaryZeroCount.countConstant * (Real.log (4 * (N : ℝ)) / Real.log 2) *
        (N : ℝ) ^ 6 / ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
    rw [d.toZeroRowData_index_real hB] at hz
    convert hz using 1
    ring
  exact matrix_fiber_le_of_zero_count hB.pos C d (N : ℝ)
    (by exact_mod_cast hN) S horbit hbox
    (fun A => LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    8 AuxiliaryZeroCount.countConstant (by norm_num)
    AuxiliaryZeroCount.countConstant_nonneg
    (fun A _ hAI => L.weight_le_eight _ hAI) hzero t htq

end Problem355.UniformFixedFiberCount

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.TypedFixedFiberCount ===
section

namespace OAI


noncomputable section
namespace Problem355.TypedFixedFiberCount

open Matrix IntegerSampling OrbitSampling IntegerMatrixEvents
open scoped BigOperators
open scoped Classical

def orbitEvent (N h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) : Finset IntMatrix :=
  (matrices N (samplingShift N)).filter (fun A =>
    Homogeneous.projectedDistinct (Homogeneous.integerColumn A 0)
      (Homogeneous.integerColumn A 1) (Homogeneous.integerColumn A 2) ∧
    (fun j i => (A i j : ZMod h)) ∈ orbitFinset (MainGroup h) C)

theorem orbitEvent_filter_det (N h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ) :
    (orbitEvent N h C).filter (fun A => A.det = t) = fixedDetEvent N h C t := by
  ext A
  simp only [orbitEvent, fixedDetEvent, fixedDetProperty, Finset.mem_filter]
  tauto

theorem orbitEvent_reduction {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {A : IntMatrix}
    (hA : A ∈ orbitEvent N h C) :
    A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit (transpose C) := by
  exact fixedDetProperty_reduction
    (show fixedDetProperty h C A.det A from ⟨(Finset.mem_filter.mp hA).2.1,
      (Finset.mem_filter.mp hA).2.2, rfl⟩)

theorem orbitEvent_box {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {A : IntMatrix}
    (hA : A ∈ orbitEvent N h C) (j : Fin 3) :
    Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ)) := by
  have hAm := (Finset.mem_filter.mp hA).1
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hAm
  exact IntegerPointLaw.column_inBox (x j)

theorem orbitEvent_projections {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {A : IntMatrix}
    (hA : A ∈ orbitEvent N h C) (i j : Fin 3) (hij : i ≠ j) :
    Homogeneous.project (Homogeneous.integerColumn A i) ≠
      Homogeneous.project (Homogeneous.integerColumn A j) := by
  apply fixedDetEvent_projections (t := A.det) (h := h) (C := C) (N := N) _ i j hij
  rw [← orbitEvent_filter_det]
  exact Finset.mem_filter.mpr ⟨hA, rfl⟩

theorem raw_fiber_le_of_zero_count
    {B k q H N : ℕ} (hB : 0 < B) [NeZero B] [Fact q.Prime]
    (C : Fin 3 → Fin 3 → ZMod (B ^ k))
    (d : PrimePowerData B k (transpose C)) (aux : AuxiliarySampling.Law q H)
    (hN : 0 < N) (Czero : ℝ) (hCzero : 0 ≤ Czero)
    (hzero : (∑ A ∈ fixedDetEvent N (B ^ k) C 0,
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        Czero * (Real.log (4 * (N : ℝ)) / Real.log 2) * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ A ∈ fixedDetEvent N (B ^ k) C t,
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        UniformFixedFiberCount.commonConstant Czero NonzeroAuxiliaryCount.countConstant *
          Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
            ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
  have hz : (∑ A ∈ (orbitEvent N (B ^ k) C).filter (fun A => A.det = 0),
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        Czero * (Real.log (4 * (N : ℝ)) / Real.log 2) * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2 := by
    simpa only [orbitEvent_filter_det] using hzero
  have hb := UniformFixedFiberCount.matrix_fiber_le_of_zero_count hB
    (transpose C) d (N : ℝ) (by exact_mod_cast hN) (orbitEvent N (B ^ k) C)
    (fun A hA => orbitEvent_reduction hA) (fun A hA j => orbitEvent_box hA j)
    (matrixWeight q aux.size aux.weight aux.sets) 8 Czero (by norm_num) hCzero
    (fun A _ hAI => aux.weight_le_eight _ hAI) hz t htq
  simpa only [orbitEvent_filter_det, NonzeroAuxiliaryCount.countConstant] using hb

theorem typed_fiber_le_of_zero_count
    {B k q H N : ℕ} (hB : 0 < B) [NeZero B] [Fact q.Prime]
    (C : Fin 3 → Fin 3 → ZMod (B ^ k))
    (d : PrimePowerData B k (transpose C)) (aux : AuxiliarySampling.Law q H)
    (hN : 0 < N) (Czero : ℝ) (hCzero : 0 ≤ Czero)
    (hzero : (∑ A ∈ fixedDetEvent N (B ^ k) C 0,
      matrixWeight q aux.size aux.weight aux.sets A) ≤
        Czero * (Real.log (4 * (N : ℝ)) / Real.log 2) * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    (t : ℤ) (htq : |t| < (q : ℤ)) :
    (∑ x ∈ (((Finset.univ : Finset (Fin 3 → Box N 3 (samplingShift N))).filter
      (fun x => project (x 0) ≠ project (x 1) ∧ project (x 0) ≠ project (x 2) ∧
        project (x 1) ≠ project (x 2))).filter
      (fun x => (fun j => residue (B ^ k) (x j)) ∈ orbitFinset (MainGroup (B ^ k)) C)).filter
      (fun x => (integralMatrix x).det = t),
      LiftingProbability.auxiliaryWeight q aux.size aux.weight aux.sets
        (fun j => residue q (x j))) ≤
      UniformFixedFiberCount.commonConstant Czero NonzeroAuxiliaryCount.countConstant *
        Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
          (((B : ℝ) ^ d.b) ^ 2 * ((B : ℝ) ^ d.e) ^ 2) := by
  rw [sum_fixedDet_nested_event]
  simpa only [mul_pow] using raw_fiber_le_of_zero_count hB C d aux hN Czero hCzero
    hzero t htq

end Problem355.TypedFixedFiberCount

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ActualWeightedFiberCount ===
section

namespace OAI


noncomputable section

namespace Problem355.ActualPointLaw

open Matrix Parameters IntegerSampling OrbitSampling IntegerMatrixEvents
open TypedFixedFiberCount
open scoped BigOperators
open scoped Classical

theorem weightedFiberBound_of_matrix_count (K : ℝ)
    (hraw : ∀ {B k q : ℕ} (_ : B.Prime) [Fact q.Prime],
      ∀ (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
        (d : PrimePowerData B k C)
        (L : AuxiliarySampling.Law q ((B ^ k) ^ 2)),
      (B ^ k).Coprime q → ((B : ℝ) ^ k) ^ 26 ≤ (q : ℝ) →
      ∀ (N : ℕ), 1 ≤ N → ∀ (S : Finset IntMatrix),
      (∀ A ∈ S, A.map (Int.castRingHom (ZMod (B ^ k))) ∈
        Section04Orbit.slOrbit C) →
      (∀ A ∈ S, ∀ j, Homogeneous.InBox (N : ℝ) (fun i => (A i j : ℝ))) →
      (∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
        PlaneRowTransport.projectedColumn A i ≠ PlaneRowTransport.projectedColumn A j) →
      ∀ t : ℤ, |t| < (q : ℤ) →
      (∑ A ∈ S.filter (fun A => A.det = t),
        LiftingProbability.auxiliaryWeight q L.size L.weight L.sets
          (A.map (Int.castRingHom (ZMod q))).col) ≤
        K * Real.log (2 * (N : ℝ)) ^ 2 * (N : ℝ) ^ 6 /
          ((B : ℝ) ^ d.b * (B : ℝ) ^ d.e) ^ 2)
    {r : ℕ} [Fact r.Prime] (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (aux : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    WeightedFiberBound D aux K := by
  classical
  let : NeZero D.B := ⟨D.base_prime.ne_zero⟩
  let : NeZero (D.B ^ heilbronnK) := ⟨pow_ne_zero _ D.base_prime.ne_zero⟩
  unfold WeightedFiberBound
  intro z t ht
  have hparam : ((D.B : ℝ) ^ heilbronnK) ^ 26 ≤ (D.q : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (pow_pos D.base_prime.pos heilbronnK)
      (by norm_num : 26 ≤ 100)).trans D.auxiliary_lower.le
  have htq : |t| < (D.q : ℤ) :=
    ht.trans_lt (by exact_mod_cast D.tau_lt_q)
  have hb := hraw D.base_prime
    (transpose (fun j => MainDigitLaw.column D (z j))) (latentSmith D z) aux
    D.coprime hparam D.N D.N_pos
    (orbitEvent D.N (D.B ^ heilbronnK) (fun j => MainDigitLaw.column D (z j)))
    (fun A hA => orbitEvent_reduction hA)
    (fun A hA j => orbitEvent_box hA j)
    (fun A hA i j hij => orbitEvent_projections hA i j hij) t htq
  change (∑ A ∈ (orbitEvent D.N (D.B ^ heilbronnK)
      (fun j => MainDigitLaw.column D (z j))).filter (fun A => A.det = t),
      matrixWeight D.q aux.size aux.weight aux.sets A) ≤ _ at hb
  rw [orbitEvent_filter_det, ← sum_fixedDet_nested_event] at hb
  have hden : ((D.B : ℝ) ^ (latentSmith D z).b *
      (D.B : ℝ) ^ (latentSmith D z).e) ^ 2 =
      (((D.B ^ (latentSmith D z).b : ℕ) : ℝ) ^ 2 *
        ((D.B ^ (latentSmith D z).e : ℕ) : ℝ) ^ 2) := by
    rw [Nat.cast_pow, Nat.cast_pow, mul_pow]
  rw [hden] at hb
  exact hb

theorem weightedFiberBound {r : ℕ} [Fact r.Prime]
    (D : PrimeParameterData heilbronnK r) [Fact D.q.Prime]
    (aux : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    WeightedFiberBound D aux UniformFixedFiberCount.countConstant :=
  weightedFiberBound_of_matrix_count _ UniformFixedFiberCount.matrix_fiber_le D aux

end Problem355.ActualPointLaw

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PowerGap ===
section

namespace OAI


namespace Problem355

theorem eventually_mul_rpow_lt_rpow {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ j in Filter.atTop,
      C * Real.rpow (n j : ℝ) a < Real.rpow (n j : ℝ) b := by
  simp only [Real.rpow_eq_pow]
  have hnR : Filter.Tendsto (fun j => (n j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp hnR
  filter_upwards [hp.eventually (Filter.eventually_gt_atTop C),
    hn.eventually (Filter.eventually_ge_atTop 1)] with j hj hjn
  have hpos : 0 < (n j : ℝ) := by exact_mod_cast (show 0 < n j by omega)
  have hpowpos : 0 < Real.rpow (n j : ℝ) a := Real.rpow_pos_of_pos hpos a
  calc
    C * Real.rpow (n j : ℝ) a <
        Real.rpow (n j : ℝ) (b - a) * Real.rpow (n j : ℝ) a :=
      mul_lt_mul_of_pos_right hj hpowpos
    _ = Real.rpow (n j : ℝ) b := by
      simpa only [Real.rpow_eq_pow, sub_add_cancel] using (Real.rpow_add hpos (b - a) a).symm

end Problem355

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.Refutation ===
section

namespace OAI


namespace Problem355

theorem not_eventualAlmostUpperBound_of_sequence
    {c epsilon : ℝ} (he : epsilon < c)
    {n : ℕ → ℕ} {P : ℕ → Finset Point}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hP : ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
      triangleAreasAtLeast (P j) (Real.rpow (n j : ℝ) (-2 + c))) :
    ¬ eventualAlmostUpperBound epsilon := by
  rintro ⟨C, hC, n0, hupper⟩
  have hgap := eventually_mul_rpow_lt_rpow hn
    (show (-2 + epsilon : ℝ) < -2 + c by linarith) C
  obtain ⟨j, hjgap, hjn⟩ :=
    (hgap.and (hn.eventually (Filter.eventually_ge_atTop n0))).exists
  obtain ⟨hn3, hcard, hsquare, hlower⟩ := hP j
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr, harea⟩ :=
    hupper (n j) hjn hn3 (P j) hcard hsquare
  exact (not_lt_of_ge ((hlower p hp q hq r hr hpq hpr hqr).trans harea)) hjgap

end Problem355

end OAI
end


theorem OMA.solution : OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2_H2_R1.H2 := by
  intro _h1
  open OAI.Problem355 in
  let Ct : ℝ := (128 / 7 : ℝ) * UniformFixedFiberCount.countConstant
  have hCt : 0 ≤ Ct :=
    mul_nonneg (by norm_num) OAI.Problem355.UniformFixedFiberCount.countConstant_nonneg
  obtain ⟨r1, hr1⟩ := exists_nat_gt
    (4 * (8 : ℝ) + 24 * Ct * (31620 * (OAI.Problem355.heilbronnK : ℝ) + 1) ^ 2)
  refine ⟨r1, ?_⟩
  intro r hr hp _ho D
  letI : Fact r.Prime := ⟨hp⟩
  letI : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  have hlarge : 4 * (8 : ℝ) + 24 * Ct * (31620 * (OAI.Problem355.heilbronnK : ℝ) + 1) ^ 2 < r :=
    hr1.trans_le (by exact_mod_cast hr)
  exact OAI.Problem355.ParameterSampling.configuration_of_law D
    (OAI.Problem355.ActualPointLaw.pointLaw D) (by norm_num) hCt hlarge
    (OAI.Problem355.ActualPointLaw.pairProbability_le D)
    (OAI.Problem355.ActualPointLaw.tripleProbability_le_of_count D
      OAI.Problem355.UniformFixedFiberCount.countConstant_nonneg
      (fun A => OAI.Problem355.ActualPointLaw.weightedFiberBound_of_matrix_count
        OAI.Problem355.UniformFixedFiberCount.countConstant
        @OAI.Problem355.UniformFixedFiberCount.matrix_fiber_le D A))
