import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2_H2_R1


-- Credit: @para1lel


section

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

namespace McMullenSix

noncomputable section

/-- The six planar points in the obstruction. -/
def points : Fin 6 → (Fin 2 → ℝ) :=
  ![![0, 2], ![3, 2], ![3, 0], ![2, 1], ![2, 0], ![1, 3]]

/-- The rows are the points with a leading homogeneous coordinate. -/
def homogeneousMatrix {d : ℕ} (p : Fin (d + 1) → (Fin d → ℝ)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i => Matrix.vecCons 1 (p i)

theorem affineIndependent_of_homogeneousDet_ne_zero {d : ℕ}
    {p : Fin (d + 1) → (Fin d → ℝ)}
    (h : (homogeneousMatrix p).det ≠ 0) : AffineIndependent ℝ p := by
  have hli : LinearIndependent ℝ (fun i => homogeneousMatrix p i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero h
  refine affineIndependent_iff.mpr fun s w hw hp => (linearIndependent_iff'.mp hli) s w ?_
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa only [homogeneousMatrix, Finset.sum_apply, Pi.zero_apply, Pi.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_one] using hw
  · simpa only [homogeneousMatrix, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_succ,
      Pi.zero_apply] using congrFun hp k

/-- Nonzero homogeneous determinants for the increasing subfamilies imply general position. -/
theorem genPos_of_homogeneousDet_ne_zero {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (h : ∀ e : Fin (d + 1) → Fin n, StrictMono e →
      (homogeneousMatrix (fun i => x (e i))).det ≠ 0) : GenPos x := by
  intro s hs
  let e := s.orderIsoOfFin hs
  have hmono : StrictMono (fun i => (e i : Fin n)) := fun _ _ hij => e.strictMono hij
  have hi := (affineIndependent_of_homogeneousDet_ne_zero (h _ hmono)).comp_embedding
    e.symm.toOrderEmbedding.toEmbedding
  convert hi using 1
  funext i
  exact congrArg (fun j : s => x j) (e.apply_symm_apply i).symm

/-- Every three of the six obstruction points are affinely independent. -/
theorem points_genPos : GenPos points := by
  apply genPos_of_homogeneousDet_ne_zero
  intro e he
  have hp : (fun i => points (e i)) = ![points (e 0), points (e 1), points (e 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [hp, Matrix.det_fin_three]
  have h01 : e 0 < e 1 := he (by decide : (0 : Fin 3) < 1)
  have h12 : e 1 < e 2 := he (by decide : (1 : Fin 3) < 2)
  generalize e 0 = i at h01 ⊢
  generalize e 1 = j at h01 h12 ⊢
  generalize e 2 = k at h12 ⊢
  clear hp he e
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | (exfalso; exact (by decide : ¬ _ < _) h01)
    | (exfalso; exact (by decide : ¬ _ < _) h12)
    | norm_num [homogeneousMatrix, points, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

end

end McMullenSix

end

section

/- # General position from executable homogeneous integer minors -/

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

namespace McMullenIntMinor

def laplace : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n+1), (-1) ^ (j : ℕ) * A 0 j * laplace n (A.submatrix Fin.succ j.succAbove)

theorem laplace_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : laplace n A = A.det := by
  induction n with
  | zero => simp [laplace]
  | succ n ih => rw [laplace, Matrix.det_succ_row_zero]; simp only [ih]

def minor {n d : ℕ} (x : Fin n → Fin d → ℤ) (e : Fin (d+1) → Fin n) :=
  laplace (d+1) (fun i => Matrix.vecCons 1 (x (e i)))

theorem genPos {n d : ℕ} (x : Fin n → Fin d → ℤ)
    (h : ∀ e : Fin (d+1) → Fin n, StrictMono e → minor x e ≠ 0) :
    GenPos (fun j k => (x j k : ℝ)) := by
  apply McMullenSix.genPos_of_homogeneousDet_ne_zero
  intro e he
  let B : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := fun i => Matrix.vecCons 1 (x (e i))
  have hB : B.det ≠ 0 := by rw [← laplace_eq]; exact h e he
  have heq : McMullenSix.homogeneousMatrix (fun i k => (x (e i) k : ℝ)) = (Int.castRingHom ℝ).mapMatrix B := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (1 : ℝ) = ((1 : ℤ) : ℝ); norm_num
    · rfl
  rw [heq, ← RingHom.map_det]
  change (B.det : ℝ) ≠ 0
  exact_mod_cast hB

end McMullenIntMinor

end

section

open scoped BigOperators Matrix

namespace OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

lemma not_projToConvex_of_signed_weights {d n : ℕ} (x : Fin n → (Fin d → ℝ))
    (h : ∀ s : Fin n → Bool, ∃ (w : Fin n → ℝ) (i : Fin n),
      (∑ j, w j) = 0 ∧ (∑ j, w j • x j) = 0 ∧
      (∀ j ≠ i, 0 ≤ if s j then w j else -w j) ∧
      (∃ j ≠ i, 0 < if s j then w j else -w j)) : ¬ ProjToConvex x := by
  rintro ⟨A, b, c, δ, _, hne, hconv⟩
  let den (j : Fin n) := c ⬝ᵥ x j + δ
  let y (j : Fin n) := (den j)⁻¹ • (A.mulVec (x j) + b)
  let s (j : Fin n) := decide (0 < den j)
  obtain ⟨w, i, hw, hwx, hnonneg, hpos⟩ := h s
  let v (j : Fin n) := w j * den j
  have hv_sum : ∑ j, v j = 0 := by
    have hdot : (∑ j, w j * (c ⬝ᵥ x j)) = 0 := by
      simpa only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] using
        congrArg (fun z => c ⬝ᵥ z) hwx
    simp only [v, den, mul_add, Finset.sum_add_distrib, hdot, ← Finset.sum_mul,
      hw, zero_mul, add_zero]
  have hvy_sum : ∑ j, v j • y j = 0 := by
    have hcancel (j : Fin n) : v j • y j = w j • (A.mulVec (x j) + b) := by
      dsimp only [v, y]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hne j), mul_one]
    have hmulVec : ∑ j, w j • A.mulVec (x j) = 0 := by
      simpa only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] using
        congrArg A.mulVec hwx
    simp only [hcancel, smul_add, Finset.sum_add_distrib, hmulVec, ← Finset.sum_smul,
      hw, zero_smul, add_zero]
  have hv_sign (j : Fin n) : v j = (if s j then w j else -w j) * |den j| := by
    by_cases hd : 0 < den j
    · simp [v, s, hd, abs_of_pos hd]
    · simp [v, s, hd, abs_of_nonpos (le_of_not_gt hd)]
  let t := Finset.univ.erase i
  have hv_nonneg (j : Fin n) (hj : j ∈ t) : 0 ≤ v j := by
    rw [hv_sign]
    exact mul_nonneg (hnonneg j (Finset.mem_erase.mp hj).1) (abs_nonneg _)
  let W := ∑ j ∈ t, v j
  have hW_pos : 0 < W := by
    obtain ⟨j, hji, hj⟩ := hpos
    refine Finset.sum_pos' hv_nonneg ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩
    rw [hv_sign]
    exact mul_pos hj (abs_pos.mpr (hne j))
  have hW : W = -v i := by
    apply eq_neg_of_add_eq_zero_left
    exact (Finset.sum_erase_add _ v (Finset.mem_univ i)).trans hv_sum
  have hweighted : ∑ j ∈ t, v j • y j = W • y i := by
    have hsplit := (Finset.sum_erase_add _ (fun j => v j • y j) (Finset.mem_univ i)).trans hvy_sum
    change (∑ j ∈ t, v j • y j) + v i • y i = 0 at hsplit
    rw [eq_neg_of_add_eq_zero_left hsplit, hW, neg_smul]
  have hnormalized : (∑ j ∈ t, (W⁻¹ * v j) • y j) = y i := by
    simp_rw [← smul_smul]
    rw [← Finset.smul_sum, hweighted, smul_smul, inv_mul_cancel₀ hW_pos.ne', one_smul]
  apply hconv i
  change y i ∈ convexHull ℝ (y '' {j | j ≠ i})
  rw [← hnormalized]
  refine (convex_convexHull ℝ _).sum_mem
    (fun j hj => mul_nonneg (inv_nonneg.mpr hW_pos.le) (hv_nonneg j hj)) ?_ ?_
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hW_pos.ne']
  · intro j hj
    exact subset_convexHull ℝ _ ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩

end OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

end

section

open scoped BigOperators

namespace OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

lemma not_projToConvex_of_integer_certificate {d n m : ℕ}
    (x : Fin n → Fin d → ℤ) (w : Fin m → Fin n → ℤ)
    (hw : ∀ r, (∑ j, w r j) = 0)
    (hwx : ∀ r t, (∑ j, w r j * x j t) = 0)
    (h : ∀ s : Fin n → Bool, ∃ (r : Fin m) (neg : Bool) (i : Fin n),
      (∀ j ≠ i, 0 ≤ if s j != neg then w r j else -w r j) ∧
      (∃ j ≠ i, 0 < if s j != neg then w r j else -w r j)) :
    ¬ ProjToConvex (fun j t => (x j t : ℝ)) := by
  apply not_projToConvex_of_signed_weights
  intro s
  obtain ⟨r, neg, i, hnonneg, hpos⟩ := h s
  let v (j : Fin n) : ℤ := if neg then -w r j else w r j
  have hv : (∑ j, v j) = 0 := by
    cases neg <;> simp [v, hw r]
  have hvx (t : Fin d) : (∑ j, v j * x j t) = 0 := by
    cases neg <;> simp [v, neg_mul, hwx r t]
  have hsigned (j : Fin n) :
      (if s j then (v j : ℝ) else -(v j : ℝ)) =
        ((if s j != neg then w r j else -w r j : ℤ) : ℝ) := by
    cases neg <;> cases s j <;> simp [v]
  refine ⟨fun j => (v j : ℝ), i, ?_, ?_, ?_, ?_⟩
  · change (∑ j, (v j : ℝ)) = 0
    exact_mod_cast hv
  · ext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact_mod_cast hvx t
  · intro j hji
    rw [hsigned]
    exact_mod_cast hnonneg j hji
  · obtain ⟨j, hji, hj⟩ := hpos
    refine ⟨j, hji, ?_⟩
    rw [hsigned]
    exact_mod_cast hj

end OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

end

section

/- # Three affine dependencies obstruct every sign choice for six planar points -/

namespace McMullenSix

def circuit : Fin 3 → Fin 6 → ℤ :=
  ![![-2,-1,-3,6,0,0], ![-1,0,0,-4,3,2], ![0,-3,5,0,-4,2]]

def signs (a b c d e f : Bool) : Fin 6 → Bool := ![a,b,c,d,e,f]

def signed (s : Fin 6 → Bool) (r : Fin 3) (neg : Bool) (j : Fin 6) : ℤ :=
  if s j != neg then circuit r j else -circuit r j

def separates (s : Fin 6 → Bool) : Prop := ∃ (r : Fin 3) (neg : Bool) (i : Fin 6),
  (∀ j : Fin 6, j ≠ i → 0 ≤ signed s r neg j) ∧ ∃ j : Fin 6, j ≠ i ∧ 0 < signed s r neg j

instance (s : Fin 6 → Bool) : Decidable (separates s) := by unfold separates; infer_instance

/-- After any reorientation one of the three dependencies has at most one negative entry. -/
theorem separates_all (s : Fin 6 → Bool) : separates s := by
  have h : ∀ a b c d e f : Bool, separates (signs a b c d e f) := by decide +kernel
  have eq : signs (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) = s := by
    funext j; fin_cases j <;> rfl
  exact eq ▸ h _ _ _ _ _ _

end McMullenSix

end

section

/- # A six-point planar configuration with no convex projective image -/

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

namespace McMullenSix

def intPoints : Fin 6 → Fin 2 → ℤ := ![![0,2],![3,2],![3,0],![2,1],![2,0],![1,3]]

theorem planar : ¬ McMullenProp 2 6 := by
  intro h
  have eq : points = fun j k => (intPoints j k : ℝ) := by
    funext j k; fin_cases j <;> fin_cases k <;> norm_num [intPoints, points]
  apply not_projToConvex_of_integer_certificate intPoints circuit (by decide +kernel)
    (by decide +kernel) separates_all
  rw [← eq]
  exact h points points_genPos

end McMullenSix

end

section

/- # Eight spatial points with no convex projective image -/

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio
namespace McMullenEight

def points : Fin 8 → Fin 3 → ℤ := ![![-6,-7,5],![2,7,-2],![-1,4,1],![-8,-2,-6],![4,7,-2],![-5,5,6],![7,-6,-6],![-1,-7,-5]]

def rows : Fin 7 → Fin 8 → ℤ :=
  ![![78,457,-238,-42,-255,0,0,0], ![-213,-702,1173,-3,0,-255,0,0],
    ![-1143,-975,0,-330,0,1275,0,1173], ![1728,0,0,-91,2091,-2281,-1447,0],
    ![363,-450,0,1005,0,0,1275,-2193], ![0,-371,0,34,363,0,-58,32], ![0,41,-236,0,57,102,0,36]]

theorem general : GenPos (fun j k => (points j k : ℝ)) := by
  apply McMullenIntMinor.genPos
  intro e he
  have eq : ![e 0,e 1,e 2,e 3] = e := by funext k; fin_cases k <;> rfl
  rw [← eq]
  have h : ∀ a b c d : Fin 8, a < b → b < c → c < d → McMullenIntMinor.minor points ![a,b,c,d] ≠ 0 := by decide +kernel
  exact h _ _ _ _ (he (by decide : (0 : Fin 4) < 1)) (he (by decide : (1 : Fin 4) < 2)) (he (by decide : (2 : Fin 4) < 3))

def witness (s : Fin 8 → Bool) : Prop := ∃ (r : Fin 7) (neg : Bool) (i : Fin 8),
  (∀ j ≠ i, 0 ≤ if s j != neg then rows r j else -rows r j) ∧
    (∃ j ≠ i, 0 < if s j != neg then rows r j else -rows r j)

instance (s : Fin 8 → Bool) : Decidable (witness s) := by unfold witness; infer_instance

theorem spatial : ¬ McMullenProp 3 8 := by
  intro hh
  apply not_projToConvex_of_integer_certificate points rows (by decide +kernel) (by decide +kernel) _ (hh _ general)
  intro s
  have eq : ![s 0,s 1,s 2,s 3,s 4,s 5,s 6,s 7] = s := by funext j; fin_cases j <;> rfl
  change witness s
  rw [← eq]
  have h : ∀ a b c d e f g h : Bool, witness ![a,b,c,d,e,f,g,h] := by decide +kernel
  exact h _ _ _ _ _ _ _ _

end McMullenEight

end

section

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

namespace McMullenTen

/-- The integer coordinates of the ten points in dimension four. -/
def intPoints : Fin 10 → Fin 4 → ℤ :=
  ![![-1, 5, -5, 4], ![-6, 13, -26, 14], ![16, 28, -5, 13], ![-19, 11, 7, -7],
    ![1, 14, 14, 15], ![1, -8, -1, 15], ![0, -14, 18, 10], ![4, -1, 14, 37],
    ![-2, -6, 5, -12], ![9, 3, -9, 12]]

private theorem ofFn_mem_sublistsLen {k n : ℕ} (e : Fin k → Fin n) (he : StrictMono e) :
    List.ofFn e ∈ (List.finRange n).sublistsLen k := by
  let p : Fin n → Bool := fun i => decide (∃ j : Fin k, e j = i)
  have hsorted : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simpa [List.get_finRange] using hij
  have hfilter : List.ofFn e = (List.finRange n).filter p := by
    apply List.Pairwise.eq_of_mem_iff (List.pairwise_ofFn.mpr he)
      (hsorted.sublist List.filter_sublist)
    intro i
    simp [p, List.mem_finRange, List.mem_ofFn]
  refine List.mem_sublistsLen.mpr ⟨?_, List.length_ofFn⟩
  rw [hfilter]
  exact List.filter_sublist

private def checkMinor (indices : List (Fin 10)) : Bool :=
  decide (McMullenIntMinor.minor intPoints (fun i => indices[i.val]?.getD 0) ≠ 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem allMinors : ((List.finRange 10).sublistsLen 5).all checkMinor = true := by
  decide +kernel

/-- Every five of the ten points are affinely independent. -/
theorem points_genPos : GenPos (fun j k => (intPoints j k : ℝ)) := by
  apply McMullenIntMinor.genPos
  intro e he
  have hcheck := List.all_eq_true.mp allMinors (List.ofFn e) (ofFn_mem_sublistsLen e he)
  have hlookup : (fun i : Fin 5 => (List.ofFn e)[i.val]?.getD 0) = e := by
    funext i
    rw [List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
  unfold checkMinor at hcheck
  rw [hlookup] at hcheck
  exact of_decide_eq_true hcheck

end McMullenTen

end

section

open scoped BigOperators
open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

namespace McMullenTen

-- Each row is a cofactor relation on six of the ten points.
private def weights : Fin 21 → Fin 10 → ℤ :=
  ![![-401041, -24239, 181987, 185078, -197521, 255736, 0, 0, 0, 0],
    ![-556370, 208826, 12662, -46316, 125462, 0, 0, 0, 255736, 0],
    ![-783008, 8588, -35080, 273740, 0, 0, 0, -41804, 0, 577564],
    ![221061, 0, 57033, 20195, 0, 0, 409706, -287292, -420703, 0],
    ![0, -136167, -44277, 0, 388106, 646562, 0, -475281, -378943, 0],
    ![0, 0, -94599, 8129, 45637, -172612, 0, 25199, 0, 188246],
    ![0, 151173, 0, -63521, -24322, -314311, 246673, 0, 0, 4308],
    ![-1306554, 409706, 156788, 37034, 0, 0, 0, 125462, 577564, 0],
    ![246673, 3474, 0, -98678, 27138, 3380, 0, 0, 0, -181987],
    ![-1809, 0, -80424, 0, 60176, -115072, 0, 0, -9610, 146739],
    ![0, 213912, 0, -106176, 0, -389822, 333826, -24322, 0, -27418],
    ![48612, -73470, -126606, 0, 126078, 0, -142104, 0, 0, 167490],
    ![-95479, 18810, 0, 0, -2573, 0, -61618, 50279, 90581, 0],
    ![-74610, 0, 0, 0, 73656, 117936, 0, -80424, -34956, -1602],
    ![264658, -31520, -3728, -62144, 0, 0, 0, 0, -41804, -125462],
    ![-101972, -126204, 261300, 288704, -577564, 0, 0, 255736, 0, 0],
    ![-207925, -156, -27138, 79502, 0, -41804, 0, 0, 0, 197521],
    ![1029993, -420703, -241396, -66497, 0, 0, -577564, 276167, 0, 0],
    ![360440, 3780, 0, -141380, 35080, 0, 0, 3380, 0, -261300],
    ![10178, 3024, 0, -7648, 3728, 0, 0, 0, 3380, -12662],
    ![11034, 0, 0, 0, -12132, -18810, -1602, 14166, 7344, 0]]

private theorem weightSums : ∀ r, (∑ j, weights r j) = 0 := by
  decide +kernel

private theorem weightedCoordinates : ∀ r t, (∑ j, weights r j * intPoints j t) = 0 := by
  decide +kernel

private def signMask : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, s => Nat.bit (s 0) (signMask fun j : Fin n => s j.succ)

private theorem signMask_lt {n : ℕ} (s : Fin n → Bool) : signMask s < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    rw [signMask, Nat.bit_val, Nat.pow_succ]
    have htail := ih (fun j : Fin n => s j.succ)
    have hbit := Bool.toNat_lt (s 0)
    omega

private theorem signMask_testBit {n : ℕ} (s : Fin n → Bool) (j : Fin n) :
    (signMask s).testBit j.val = s j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · exact Nat.testBit_bit_zero _ _
    · exact (Nat.testBit_bit_succ _ _ _).trans (ih _ _)

-- These masks select candidate rows. Verification below checks their actual coefficients.
private def rowMasks : Fin 21 → ℕ × ℕ :=
  ![(63, 44), (287, 278), (655, 522), (461, 77), (438, 48), (700, 664), (634, 578),
    (399, 398), (571, 51), (821, 528), (746, 66), (599, 529), (467, 386), (945, 48),
    (783, 1), (159, 140), (559, 520), (207, 129), (667, 147), (795, 275), (497, 385)]

private abbrev Witness := Fin 21 × Bool × Fin 10

private def findWitness (mask : ℕ) : Option Witness :=
  (List.finRange 21).findSome? fun r =>
    let (support, positive) := rowMasks r
    let bad := (mask ^^^ positive) &&& support
    let badFlipped := support ^^^ bad
    if bad &&& (bad - 1) == 0 then
      some (r, false, Fin.ofNat 10 bad.log2)
    else if badFlipped &&& (badFlipped - 1) == 0 then
      some (r, true, Fin.ofNat 10 badFlipped.log2)
    else none

private def WitnessFor (s : Fin 10 → Bool) (w : Witness) : Prop :=
  let (r, neg, i) := w
  (∀ j ≠ i, 0 ≤ if s j != neg then weights r j else -weights r j) ∧
  (∃ j ≠ i, 0 < if s j != neg then weights r j else -weights r j)

private instance (s : Fin 10 → Bool) (w : Witness) : Decidable (WitnessFor s w) := by
  rcases w with ⟨r, neg, i⟩
  unfold WitnessFor
  infer_instance

private def verifies (mask : ℕ) : Bool :=
  match findWitness mask with
  | none => false
  | some w => decide (WitnessFor (fun j => mask.testBit j.val) w)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem masksVerified : ∀ hi : Fin 32,
    ((List.finRange 32).all fun lo => verifies (32 * hi.val + lo.val)) = true := by
  decide +kernel

/-- The ten points admit no projective transformation into convex position. -/
theorem points_not_projToConvex : ¬ ProjToConvex (fun j k => (intPoints j k : ℝ)) := by
  apply not_projToConvex_of_integer_certificate intPoints weights weightSums weightedCoordinates
  intro s
  let mask := signMask s
  let hi : Fin 32 := ⟨mask / 32, Nat.div_lt_of_lt_mul (signMask_lt s)⟩
  let lo : Fin 32 := ⟨mask % 32, Nat.mod_lt _ (by decide)⟩
  have hsplit : 32 * hi.val + lo.val = mask := Nat.div_add_mod _ _
  have hcheck := List.all_eq_true.mp (masksVerified hi) lo (List.mem_finRange lo)
  change verifies (32 * hi.val + lo.val) = true at hcheck
  rw [hsplit] at hcheck
  unfold verifies at hcheck
  cases hlookup : findWitness mask with
  | none => simp [hlookup] at hcheck
  | some w =>
    rw [hlookup] at hcheck
    have hw : WitnessFor (fun j => mask.testBit j.val) w := of_decide_eq_true hcheck
    rw [show (fun j : Fin 10 => mask.testBit j.val) = s from funext (signMask_testBit s)] at hw
    rcases w with ⟨r, neg, i⟩
    exact ⟨r, neg, i, hw⟩

end McMullenTen

end

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

theorem OMA.solution : OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2_H2_R1.H1 := by
  intro d hd hu
  interval_cases d
  · exact McMullenSix.planar
  · exact McMullenEight.spatial
  · intro hp
    exact McMullenTen.points_not_projToConvex (hp _ McMullenTen.points_genPos)
