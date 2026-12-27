import OMAReductions.R_optimal_qutrit_projective_simulability_R1

/-!
# Independent rank-one qutrit measurements

Credit: @pavel-voronin

Split each effect into outer products. A real relation between the nonzero
terms gives two normalized measurements with smaller supports. Iteration
leaves only independent frames. Hermitian symmetry bounds their size by nine.
Grouping the outcomes preserves each projective measurement in the mixture.
-/

namespace OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1

open OMA.S_optimal_qutrit_projective_simulability
open Matrix Finset
open scoped ComplexOrder MatrixOrder

private lemma real_action (t : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (t : ℂ) • A = t • A := by
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

/-- A relation splits into real and imaginary relations by taking adjoints. -/
private lemma frame_size {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (h : LinearIndependent ℝ A) :
    Fintype.card ι ≤ 9 := by
  have hre (z : ι → ℂ) (hz : ∑ i, z i • A i = 0) : ∀ i, (z i).re = 0 := by
    apply Fintype.linearIndependent_iff.mp h (fun i => (z i).re)
    have hc : ∑ i, star (z i) • A i = 0 := by
      have hc := congrArg Matrix.conjTranspose hz
      simpa only [conjTranspose_sum, conjTranspose_smul, fun i => (hA i).eq,
        conjTranspose_zero] using hc
    calc
      ∑ i, (z i).re • A i =
          (2 : ℂ)⁻¹ • ∑ i, (z i • A i + star (z i) • A i) := by
        rw [Finset.smul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← real_action, Complex.re_eq_add_conj, ← add_smul, smul_smul, div_eq_inv_mul]
        rfl
      _ = 0 := by rw [sum_add_distrib, hz, hc, add_zero, smul_zero]
  have hi : LinearIndependent ℂ A := by
    refine Fintype.linearIndependent_iff.mpr fun z hz i => ?_
    have him := hre (fun j => Complex.I * z j) (by
      simp only [mul_smul, ← Finset.smul_sum, hz, smul_zero]) i
    exact Complex.ext (hre z hz i) (by simpa using him)
  simpa [Module.finrank_matrix] using hi.fintype_card_le_finrank

private lemma scale_outer (t : ℝ) (ht : 0 ≤ t) (v : Fin 3 → ℂ) :
    ∃ w : Fin 3 → ℂ, t • vecMulVec (star v) v = vecMulVec (star w) w := by
  refine ⟨fun i => (Real.sqrt t : ℂ) * v i, ?_⟩
  have hs : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
    exact_mod_cast Real.sq_sqrt ht
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Complex.real_smul,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [← hs]
  ring

private lemma split_effect (A : Matrix (Fin 3) (Fin 3) ℂ) (ha : A.PosSemidef) :
    ∃ v : Fin 3 → Fin 3 → ℂ, ∑ i, vecMulVec (star (v i)) (v i) = A := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  refine ⟨fun i j => B i j, ?_⟩
  ext i j
  simp [Matrix.sum_apply, vecMulVec_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply]

/-- Stop at the first zero weight along a real relation. -/
private lemma boundary {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hp : ∀ i, (A i).PosSemidef) (hn : ∀ i, A i ≠ 0)
    (z : ι → ℝ) (hz : ∑ i, z i • A i = 0) (hne : ∃ i, z i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ 1 + t * z i) ∧ ∃ i, 1 + t * z i = 0 := by
  obtain ⟨k, hk⟩ := hne
  have hneg : ∃ i, z i < 0 := by
    by_contra! hall
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ univ) => ((hp i).smul (hall i)).nonneg)).mp hz k (mem_univ _)
    exact (smul_ne_zero hk (hn k)) hzero
  obtain ⟨j, hj⟩ := hneg
  obtain ⟨i, _, hmin⟩ := exists_min_image univ z ⟨j, mem_univ _⟩
  have hi := lt_of_le_of_lt (hmin j (mem_univ _)) hj
  have ht : 0 < -1 / z i := div_pos_of_neg_of_neg (by norm_num) hi
  have he : 1 + -1 / z i * z i = 0 := by
    rw [div_mul_cancel₀ _ hi.ne]
    norm_num
  refine ⟨_, ht, fun a => ?_, i, he⟩
  exact he.ge.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (hmin a (mem_univ _)) ht.le) _)

private lemma blend {ι : Type} [Fintype ι] {β : Type} [DecidableEq β]
    (g : ι → β) (C : Set (β → Matrix (Fin 3) (Fin 3) ℂ)) (hc : Convex ℝ C)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (z : ι → ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (h₁ : (fun b => ∑ i, if g i = b then (1 + t * z i) • A i else 0) ∈ C)
    (h₂ : (fun b => ∑ i, if g i = b then (1 + u * -z i) • A i else 0) ∈ C) :
    (fun b => ∑ i, if g i = b then A i else 0) ∈ C := by
  have hpos := add_pos ht hu
  have h := hc h₁ h₂ (div_nonneg hu.le hpos.le) (div_nonneg ht.le hpos.le)
    (by rw [← add_div, add_comm u t, div_self hpos.ne'])
  convert h using 1
  funext b
  simp only [Pi.add_apply, Pi.smul_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [smul_smul, smul_smul, ← add_smul]
    have hw : u / (t + u) * (1 + t * z i) + t / (t + u) * (1 + u * -z i) = 1 := by
      field_simp
      ring
    rw [hw, one_smul]
  · simp

private lemma omit_zero {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (hj : A j = 0) :
    ∑ i : {i // i ≠ j}, A i = ∑ i, A i := by
  rw [← Finset.sum_subtype (univ.erase j) (p := fun i => i ≠ j) (by simp) A]
  simp [hj]

/-- Any convex test on grouped frames reduces to the independent case.
The outcome type changes when a zero term is deleted. -/
private lemma independent_test {β : Type} [DecidableEq β]
    (C : Set (β → Matrix (Fin 3) (Fin 3) ℂ)) (hc : Convex ℝ C)
    (base : ∀ (ι : Type) [Fintype ι] (g : ι → β) (A : ι → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (fun b => ∑ i, if g i = b then A i else 0) ∈ C)
    (n : ℕ) (ι : Type) [Fintype ι] (hcard : Fintype.card ι = n) (g : ι → β)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v)
    (ha : ∑ i, A i = 1) :
    (fun b => ∑ i, if g i = b then A i else 0) ∈ C := by
  classical
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    have smaller (B : ι → Matrix (Fin 3) (Fin 3) ℂ)
        (hb : ∀ i, ∃ v : Fin 3 → ℂ, B i = vecMulVec (star v) v)
        (hs : ∑ i, B i = 1) (j : ι) (hj : B j = 0) :
        (fun b => ∑ i, if g i = b then B i else 0) ∈ C := by
      have hlt : Fintype.card {i // i ≠ j} < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := j) (by simp)
      have h := ih _ hlt {i // i ≠ j} rfl (fun i => g i) (fun i => B i)
        (fun i => hb i) ((omit_zero j B hj).trans hs)
      convert h using 1
      funext b
      exact (omit_zero j (fun i => if g i = b then B i else 0) (by simp [hj])).symm
    by_cases hn : ∀ i, A i ≠ 0
    · by_cases hi : LinearIndependent ℝ A
      · exact base ι g A hv ha hi
      rw [Fintype.linearIndependent_iff] at hi
      push Not at hi
      obtain ⟨z, hz, hnz⟩ := hi
      have hp : ∀ i, (A i).PosSemidef := by
        intro i
        obtain ⟨v, he⟩ := hv i
        rw [he]
        exact posSemidef_vecMulVec_star_self _
      have move (d : ι → ℝ) (hd : ∑ i, d i • A i = 0) (hdn : ∃ i, d i ≠ 0) :
          ∃ t : ℝ, 0 < t ∧
            (fun b => ∑ i, if g i = b then (1 + t * d i) • A i else 0) ∈ C := by
        obtain ⟨t, ht, hpos, j, hj⟩ := boundary A hp hn d hd hdn
        refine ⟨t, ht, smaller (fun i => (1 + t * d i) • A i) ?_ ?_ j ?_⟩
        · intro i
          obtain ⟨v, he⟩ := hv i
          rw [he]
          exact scale_outer _ (hpos i) v
        · simp only [add_smul, one_smul, mul_smul, sum_add_distrib,
            ← Finset.smul_sum, ha, hd, smul_zero, add_zero]
        · rw [hj, zero_smul]
      obtain ⟨t, ht, htC⟩ := move z hz hnz
      obtain ⟨u, hu, huC⟩ := move (fun i => -z i)
        (by simp only [neg_smul, sum_neg_distrib, hz, neg_zero]) (by simpa)
      exact blend g C hc A z ht hu htC huC
    · push Not at hn
      obtain ⟨j, hj⟩ := hn
      exact smaller A hv ha j hj

/-- Coarse graining sends projective measurements to projective measurements. -/
private lemma group_pvm {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (g : ι → β) (P : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hp : (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1) :
    let Q := fun b => ∑ i, if g i = b then P i else 0
    (∀ b, (Q b)ᴴ = Q b ∧ Q b * Q b = Q b) ∧
      (∀ a b, a ≠ b → Q a * Q b = 0) ∧ ∑ b, Q b = 1 := by
  classical
  intro Q
  have mul (i : ι) (b : β) : P i * Q b = if g i = b then P i else 0 := by
    unfold Q
    rw [Finset.mul_sum, sum_eq_single i]
    · split
      · exact (hp.1 i).2
      · exact mul_zero _
    · intro j _ hji
      split
      · exact hp.2.1 i j hji.symm
      · exact mul_zero _
    · simp
  refine ⟨fun b => ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold Q
    rw [conjTranspose_sum]
    refine sum_congr rfl fun i _ => ?_
    split
    · exact (hp.1 i).1
    · exact conjTranspose_zero
  · change (∑ i, if g i = b then P i else 0) * Q b = ∑ i, if g i = b then P i else 0
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split
    · rename_i he
      rw [mul, if_pos he]
    · exact zero_mul _
  · intro a b hab
    change (∑ i, if g i = a then P i else 0) * Q b = 0
    rw [Finset.sum_mul]
    refine sum_eq_zero fun i _ => ?_
    split
    · rename_i he
      rw [mul, he, if_neg hab]
    · exact zero_mul _
  · simpa only [Q, Finset.sum_filter] using
      (Finset.sum_fiberwise univ g P).trans hp.2.2

private lemma group_mixture {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (g : ι → β) (D : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ) (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (h : (fun i => D (A i)) ∈ convexHull ℝ {P : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1}) :
    (fun b => D (∑ i, if g i = b then A i else 0)) ∈
    convexHull ℝ {Q : β → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  obtain ⟨κ, _, w, P, hw, hs, hp, he⟩ := mem_convexHull_iff_exists_fintype.mp h
  refine mem_convexHull_of_exists_fintype w
    (fun k b => ∑ i, if g i = b then P k i else 0) hw hs
    (fun k => group_pvm g (P k) (hp k)) ?_
  funext b
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : g i = b
  · simpa only [if_pos hi, Finset.sum_apply, Pi.smul_apply] using congrFun he i
  · simp [hi]

private lemma read_mixture {β : Type} [Fintype β] (X : β → Matrix (Fin 3) (Fin 3) ℂ)
    (h : X ∈ convexHull ℝ {P : β → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1}) :
    ∃ (L : ℕ) (p : Fin L → ℝ) (P : β → Fin L → Matrix (Fin 3) (Fin 3) ℂ),
      0 < L ∧ (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
      (∀ a l, (P a l)ᴴ = P a l ∧ P a l * P a l = P a l) ∧
      (∀ a b l, a ≠ b → P a l * P b l = 0) ∧
      (∀ l, ∑ a, P a l = 1) ∧ ∀ a, X a = ∑ l, (p l : ℂ) • P a l := by
  obtain ⟨κ, _, w, P, hw, hs, hp, he⟩ := mem_convexHull_iff_exists_fintype.mp h
  let e := (Fintype.equivFin κ).symm
  have hne : Nonempty κ := by
    by_contra hempty
    have : IsEmpty κ := not_nonempty_iff.mp hempty
    simp at hs
  refine ⟨Fintype.card κ, fun l => w (e l), fun a l => P (e l) a, Fintype.card_pos,
    fun l => hw _, (e.sum_comp w).trans hs, fun a l => (hp (e l)).1 a,
    fun a b l => (hp (e l)).2.1 a b, fun l => (hp (e l)).2.2, fun a => ?_⟩
  rw [← he, ← e.sum_comp (fun k => w k • P k)]
  simp only [Finset.sum_apply, Pi.smul_apply, real_action]

/-- With at most three rows, a normalized rank-one frame is a square
isometry. Its effects are orthogonal projectors of trace one. -/
private lemma small_frame {ι : Type} [Fintype ι] (hk : Fintype.card ι ≤ 3)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v)
    (hs : ∑ i, A i = 1) :
    Fintype.card ι = 3 ∧ (∀ i, (A i).trace = 1) ∧
      (∀ i, (A i)ᴴ = A i ∧ A i * A i = A i) ∧
      (∀ i j, i ≠ j → A i * A j = 0) := by
  classical
  choose v he using hv
  let V : Matrix ι (Fin 3) ℂ := Matrix.of v
  have hV : Vᴴ * V = 1 := by
    rw [← hs]
    ext i j
    simp [Matrix.sum_apply, he, Matrix.mul_apply, V, vecMulVec_apply]
  have hc : Fintype.card ι = 3 := by
    have h := (rank_mul_le_left Vᴴ V).trans (rank_le_card_width Vᴴ)
    rw [hV, rank_one, Fintype.card_fin] at h
    exact le_antisymm hk h
  have hh : V * Vᴴ = 1 :=
    (mul_eq_one_comm_of_card_eq (Fin 3) ι ℂ (by rw [hc, Fintype.card_fin])).mp hV
  have hd (i j : ι) : v i ⬝ᵥ star (v j) = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, V, dotProduct] using
      congrArg (fun B => B i j) hh
  refine ⟨hc, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · rw [he, trace_vecMulVec, dotProduct_comm, hd, if_pos rfl]
  · rw [he]
    refine ⟨(posSemidef_vecMulVec_star_self _).isHermitian.eq, ?_⟩
    rw [vecMulVec_mul_vecMulVec, hd, if_pos rfl, one_smul]
  · rw [he, he, vecMulVec_mul_vecMulVec, hd, if_neg hij, zero_smul]
    simp

/-- At zero visibility, choose one deterministic outcome uniformly.
Mix this strategy with the original projective measurement. -/
private lemma small_mixture {ι : Type} [Fintype ι] (hk : Fintype.card ι ≤ 3)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v)
    (hs : ∑ i, A i = 1) :
    (fun i => (c : ℂ) • A i +
      ((1 - c : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
      convexHull ℝ {P : ι → Matrix (Fin 3) (Fin 3) ℂ |
        (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
        (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1} := by
  classical
  obtain ⟨hc, htr, hp, ho⟩ := small_frame hk A hv hs
  let S := {P : ι → Matrix (Fin 3) (Fin 3) ℂ |
    (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
    (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1}
  let U : ι → Matrix (Fin 3) (Fin 3) ℂ := fun _ => (1 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hu : U ∈ convexHull ℝ S := by
    refine mem_convexHull_of_exists_fintype (fun _ : ι => (1 / 3 : ℝ))
      (fun i j => if i = j then 1 else 0) (fun _ => by norm_num) ?_ ?_ ?_
    · norm_num [hc]
    · intro i
      refine ⟨fun j => ?_, fun j k hjk => ?_, ?_⟩
      · by_cases hij : i = j <;> simp [hij]
      · by_cases hij : i = j
        · simp [hij, hjk]
        · simp [hij]
      · simp
    · funext j
      simp only [Finset.sum_apply, Pi.smul_apply, U]
      rw [sum_eq_single j]
      · simp [← real_action]
      · intro k _ hkj
        simp [hkj]
      · simp
  have ca : 0 ≤ c := by
    have hpi := Real.pi_pos
    have hcos := Real.cos_pos_of_mem_Ioo (x := Real.pi / 9) ⟨by linarith, by linarith⟩
    unfold c
    linarith
  have cb : 0 ≤ 1 - c := by
    unfold c
    linarith [Real.cos_le_one (Real.pi / 9)]
  have hA : A ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨hp, ho, hs⟩
  have h := convex_convexHull ℝ S hA hu ca cb (by ring)
  convert h using 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, htr, U, real_action]

/-- Independent rank-one frames with four to eight outcomes. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι], 4 ≤ Fintype.card ι → Fintype.card ι ≤ 8 →
    ∀ E : ι → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i, ∃ v : Fin 3 → ℂ, E i = vecMulVec (star v) v) →
      ∑ i, E i = 1 → LinearIndependent ℝ E →
      (fun i => (c : ℂ) • E i +
        ((1 - c : ℝ) : ℂ) • (((E i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
        convexHull ℝ {P : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
          (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1}

/-- Independent rank-one frames with nine outcomes. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι = 9 →
    ∀ E : ι → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i, ∃ v : Fin 3 → ℂ, E i = vecMulVec (star v) v) →
      ∑ i, E i = 1 → LinearIndependent ℝ E →
      (fun i => (c : ℂ) • E i +
        ((1 - c : ℝ) : ℂ) • (((E i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
        convexHull ℝ {P : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
          (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1}

theorem main : H1 → H2 → OMA.R_optimal_qutrit_projective_simulability_R1.H2 := by
  intro h₁ h₂ N _ _ E hp he
  classical
  let D : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun A => (c : ℂ) • A +
        ((1 - c : ℝ) : ℂ) • ((A.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
      map_add' := by
        intro A B
        simp only [trace_add, add_div, add_smul, smul_add]
        abel
      map_smul' := by
        intro r A
        simp only [RingHom.id_apply, ← real_action, trace_smul, smul_eq_mul]
        rw [mul_div_assoc, mul_smul, smul_add, smul_comm (c : ℂ),
          smul_comm ((1 - c : ℝ) : ℂ) (r : ℂ)] }
  let S := {P : Fin N → Matrix (Fin 3) (Fin 3) ℂ |
    (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
    (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1}
  let C := {A : Fin N → Matrix (Fin 3) (Fin 3) ℂ | (fun i => D (A i)) ∈ convexHull ℝ S}
  have hc : Convex ℝ C := by
    intro A hA B hB a b ha hb hab
    change (fun i => D ((a • A + b • B) i)) ∈ convexHull ℝ S
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    exact convex_convexHull ℝ S (x := fun i => D (A i)) hA
      (y := fun i => D (B i)) hB ha hb hab
  have base (ι : Type) [Fintype ι] (g : ι → Fin N) (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
      (hv : ∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v)
      (hs : ∑ i, A i = 1) (hi : LinearIndependent ℝ A) :
      (fun b => ∑ i, if g i = b then A i else 0) ∈ C := by
    apply group_mixture g D A
    have hle := frame_size A (fun i => by
      obtain ⟨v, heq⟩ := hv i
      rw [heq]
      exact (posSemidef_vecMulVec_star_self v).isHermitian) hi
    by_cases h : Fintype.card ι ≤ 8
    · by_cases hk : Fintype.card ι ≤ 3
      · exact small_mixture hk A hv hs
      · exact h₁ ι (by omega) h A hv hs hi
    · exact h₂ ι (by omega) A hv hs hi
  choose v hv using fun a => split_effect (E a) (hp a)
  let A := fun i : Fin N × Fin 3 => vecMulVec (star (v i.1 i.2)) (v i.1 i.2)
  have hsum : ∑ i, A i = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [A, hv, he]
  have hgroup : (fun b => ∑ i : Fin N × Fin 3, if i.1 = b then A i else 0) = E := by
    funext b
    rw [Fintype.sum_prod_type, sum_eq_single b]
    · simpa only [if_true, A] using hv b
    · intro a _ hab
      simp [hab]
    · simp
  have h := independent_test C hc base _ (Fin N × Fin 3) rfl Prod.fst A
    (fun i => ⟨v i.1 i.2, rfl⟩) hsum
  rw [hgroup] at h
  exact read_mixture (fun a => D (E a)) h

end OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1
