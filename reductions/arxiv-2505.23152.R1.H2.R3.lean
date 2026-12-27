import OMAReductions.R_arxiv_2505_23152_R1

/-!
# Sweep energy and two correlation regimes for the RPCD covariance bound

For a unit-diagonal matrix A let E be the sum of squared correlations over
unordered pairs. Each sweep contracts squared norm by at most E/(σ+E).
A component vanishes at its update. Its subsequent drift is bounded by
Cauchy-Schwarz using just the later correlations and the energy lost in
the remaining steps. Summing counts each unordered pair once.

The deterministic bound settles all inputs with E(1-q) ≤ σq, where q is
the desired rate. For the remaining inputs the two hypotheses are tests
on n-by-n matrices, distinguished by whether any single pair violates the
same inequality. Both regimes occur at n=3 and σ=1/4, with common off-diagonal
entries -3/8 and 3/4 respectively.
-/

namespace OMA.R_arxiv_2505_23152_R1_H2_R3

open Matrix Finset
open scoped Kronecker MatrixOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem run_cons (u : ι → ι → ℝ) (i : ι) (L : List ι) (x : ι → ℝ) :
    (List.prod (List.reverse (List.map (fun k => (1 - vecMulVec (u k) (u k))) (i::L)))) *ᵥ x = (List.prod (List.reverse (List.map (fun k => (1 - vecMulVec (u k) (u k))) L))) *ᵥ ((1 - vecMulVec (u i) (u i)) *ᵥ x) := by
  simp [mulVec_mulVec]

theorem step (v x : ι → ℝ) : (1 - vecMulVec v v) *ᵥ x = x - (v ⬝ᵥ x) • v := by
  rw [sub_mulVec,one_mulVec,vecMulVec_mulVec]
  congr 1
  ext
  exact mul_comm _ _

theorem loss {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) (x : ι → ℝ) :
    (x ⬝ᵥ x) - (((1 - vecMulVec v v) *ᵥ x) ⬝ᵥ ((1 - vecMulVec v v) *ᵥ x)) = (v ⬝ᵥ x)^2 := by
  rw [step]
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hv,dotProduct_comm x v]
  ring

theorem extinct {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) (x : ι → ℝ) :
    v ⬝ᵥ ((1 - vecMulVec v v) *ᵥ x) = 0 := by
  simp [step,dotProduct_sub,dotProduct_smul,hv]

theorem join_sq {a b d R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : d^2 ≤ R*L) :
    (a*b+d)^2 ≤ (b^2+R)*(a^2+L) := by
  have h : 2*a*b*d ≤ b^2*L + a^2*R := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq_nonneg (b^2*L-a^2*R),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*a^2*b^2 by positivity)]
  nlinarith only [h,hd]

variable {u : ι → ι → ℝ}

theorem contraction (unit : ∀ i, u i ⬝ᵥ u i = 1) (L : List ι) (x : ι → ℝ) :
    (((List.prod (List.reverse (List.map (fun k => (1 - vecMulVec (u k) (u k))) L))) *ᵥ x) ⬝ᵥ ((List.prod (List.reverse (List.map (fun k => (1 - vecMulVec (u k) (u k))) L))) *ᵥ x)) ≤ (x ⬝ᵥ x) := by
  induction L generalizing x with
  | nil => simp
  | cons i L ih =>
    rw [run_cons]
    exact (ih _).trans (sub_nonneg.mp ((loss (unit i) x).symm ▸ sq_nonneg _))

omit [DecidableEq ι] in
theorem row_nonneg (u : ι → ι → ℝ) (i : ι) (s : Finset ι) : 0 ≤ (∑ t ∈ s, (u i ⬝ᵥ u t)^2) :=
  sum_nonneg (fun _ _ => sq_nonneg _)

/-- The drift of a component is controlled by the incident correlations
and the total energy lost by this part of the sweep. -/
theorem drift (unit : ∀ i, u i ⬝ᵥ u i = 1) (i : ι) (L : List ι) (nd : L.Nodup)
    (x : ι → ℝ) :
    (u i ⬝ᵥ x - u i ⬝ᵥ ((List.prod (List.reverse (List.map (fun k => (1 - vecMulVec (u k) (u k))) L))) *ᵥ x))^2 ≤
      (∑ t ∈ (L.toFinset), (u i ⬝ᵥ u t)^2) * ((x ⬝ᵥ x) - (((List.prod (List.reverse (List.map (fun k => (1 - vecMulVec (u k) (u k))) L))) *ᵥ x) ⬝ᵥ ((List.prod (List.reverse (List.map (fun k => (1 - vecMulVec (u k) (u k))) L))) *ᵥ x))) := by
  induction L generalizing x with
  | nil => simp
  | cons j L ih =>
    obtain ⟨hne,nd⟩ := List.nodup_cons.mp nd
    let y := (1 - vecMulVec (u j) (u j)) *ᵥ x
    have hy : u i ⬝ᵥ x = (u j ⬝ᵥ x) * (u i ⬝ᵥ u j) + u i ⬝ᵥ y := by
      simp [y,step,dotProduct_sub,dotProduct_smul]
    have hsq : (x ⬝ᵥ x) = (u j ⬝ᵥ x)^2 + (y ⬝ᵥ y) := by
      exact (sub_eq_iff_eq_add.mp (loss (unit j) x))
    rw [run_cons,List.toFinset_cons,sum_insert (by simpa using hne)]
    rw [hy,hsq,add_sub_assoc,add_sub_assoc]
    exact join_sq (row_nonneg _ _ _) (sub_nonneg.mpr (contraction unit L y)) (ih nd y)

theorem energy_step (unit : ∀ i, u i ⬝ᵥ u i = 1) {i : ι} {s : Finset ι} (hi : i ∉ s) :
    (((∑ k ∈ (insert i s), (∑ t ∈ (insert i s), (u k ⬝ᵥ u t)^2)) - (Finset.card (insert i s) : ℝ)) / 2) = (∑ t ∈ s, (u i ⬝ᵥ u t)^2) + (((∑ k ∈ s, (∑ t ∈ s, (u k ⬝ᵥ u t)^2)) - (Finset.card s : ℝ)) / 2) := by
  have r (j : ι) : (∑ t ∈ (insert i s), (u j ⬝ᵥ u t)^2) = (u j ⬝ᵥ u i)^2 + (∑ t ∈ s, (u j ⬝ᵥ u t)^2) := by
    rw [sum_insert hi]

  rw [sum_insert hi,card_insert_of_notMem hi]
  simp_rw [r,unit,Finset.sum_add_distrib]
  have eq : (∑ j ∈ s, (u j ⬝ᵥ u i)^2) = (∑ t ∈ s, (u i ⬝ᵥ u t)^2) :=
    sum_congr rfl fun j _ => by rw [dotProduct_comm]
  rw [eq]
  push_cast
  ring

theorem residual (unit : ∀ i, u i ⬝ᵥ u i = 1) (L : List ι) (nd : L.Nodup)
    (x : ι → ℝ) :
    (∑ i ∈ L.toFinset, (u i ⬝ᵥ ((List.prod (List.reverse (List.map (fun k => (1 - vecMulVec (u k) (u k))) L))) *ᵥ x))^2) ≤
      (((∑ k ∈ (L.toFinset), (∑ t ∈ (L.toFinset), (u k ⬝ᵥ u t)^2)) - (Finset.card (L.toFinset) : ℝ)) / 2) * ((x ⬝ᵥ x) - (((List.prod (List.reverse (List.map (fun k => (1 - vecMulVec (u k) (u k))) L))) *ᵥ x) ⬝ᵥ ((List.prod (List.reverse (List.map (fun k => (1 - vecMulVec (u k) (u k))) L))) *ᵥ x))) := by
  induction L generalizing x with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hne,nd⟩ := List.nodup_cons.mp nd
    have ni : i ∉ L.toFinset := by simpa using hne
    let y := (1 - vecMulVec (u i) (u i)) *ᵥ x
    have d := drift unit i L nd y
    rw [show u i ⬝ᵥ y = 0 from extinct (unit i) x,zero_sub,neg_sq] at d
    rw [run_cons,List.toFinset_cons,sum_insert ni,energy_step unit ni]
    have hle : (y ⬝ᵥ y) ≤ (x ⬝ᵥ x) := by
      apply sub_nonneg.mp
      rw [show (x ⬝ᵥ x) - (y ⬝ᵥ y) = _ from loss (unit i) x]
      exact sq_nonneg _
    have hn : 0 ≤ (((∑ k ∈ (L.toFinset), (∑ t ∈ (L.toFinset), (u k ⬝ᵥ u t)^2)) - (Finset.card (L.toFinset) : ℝ)) / 2) := by
      apply div_nonneg _ (by norm_num)
      apply sub_nonneg.mpr
      calc
        _ = ∑ _i ∈ L.toFinset, (1:ℝ) := by simp
        _ ≤ _ := sum_le_sum (fun j hj => by
          have h := single_le_sum (f := fun k => (u j ⬝ᵥ u k)^2) (fun _ _ => sq_nonneg _) hj
          simpa only [unit,one_pow] using h)
    apply (add_le_add d (ih nd y)).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_sub hle le_rfl) (add_nonneg (row_nonneg _ _ _) hn)

variable {A : Matrix ι ι ℝ}

theorem gram (hp : A.PosDef) (i j : ι) :
    (CFC.sqrt A *ᵥ Pi.single i 1) ⬝ᵥ (CFC.sqrt A *ᵥ Pi.single j 1) = A i j := by
  have ht : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa [Matrix.IsHermitian] using (CFC.sqrt_nonneg A).posSemidef.isHermitian
  rw [mulVec_single_one,mulVec_single_one]
  change ((CFC.sqrt A)ᵀ * CFC.sqrt A) i j = A i j
  rw [ht,CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg]

theorem frame (hp : A.PosDef) {σ : ℝ}
    (hσ : IsLeast (Set.range hp.isHermitian.eigenvalues) σ) (x : ι → ℝ) :
    σ * (x ⬝ᵥ x) ≤ ∑ i, ((CFC.sqrt A *ᵥ Pi.single i 1) ⬝ᵥ x)^2 := by
  have hle : algebraMap ℝ (Matrix ι ι ℝ) σ ≤ A := by
    apply (algebraMap_le_iff_le_spectrum hp.isHermitian).mpr
    rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact fun _ hx => hσ.2 hx
  have ht : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa [Matrix.IsHermitian] using (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have eq : ∀ i, (CFC.sqrt A *ᵥ Pi.single i 1) ⬝ᵥ x = (CFC.sqrt A *ᵥ x) i := by
    intro i
    rw [mulVec_single_one]
    exact congrArg (fun M => (M *ᵥ x) i) ht
  simp_rw [eq,pow_two]
  change σ * (x ⬝ᵥ x) ≤ (CFC.sqrt A *ᵥ x) ⬝ᵥ (CFC.sqrt A *ᵥ x)
  have e : x ⬝ᵥ (A *ᵥ x) = (CFC.sqrt A *ᵥ x) ⬝ᵥ (CFC.sqrt A *ᵥ x) := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self A hp.posSemidef.nonneg, ← mulVec_mulVec,
      dotProduct_mulVec,← mulVec_transpose,ht]
  rw [← e]
  have h := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
  simpa [Algebra.algebraMap_eq_smul_one,sub_mulVec,smul_mulVec,dotProduct_sub,
    dotProduct_smul,sub_nonneg] using h

/-- A pointwise bound for every individual sweep. -/
theorem sweep (hp : A.PosDef) (hd : ∀ i, A i i = 1) {σ : ℝ}
    (hσ : IsLeast (Set.range hp.isHermitian.eigenvalues) σ) (L : List ι)
    (nd : L.Nodup) (all : L.toFinset = univ) (x : ι → ℝ) :
    σ * (((L.map (fun k => 1 - vecMulVec (CFC.sqrt A *ᵥ Pi.single k 1) (CFC.sqrt A *ᵥ Pi.single k 1))).reverse.prod *ᵥ x) ⬝ᵥ ((L.map (fun k => 1 - vecMulVec (CFC.sqrt A *ᵥ Pi.single k 1) (CFC.sqrt A *ᵥ Pi.single k 1))).reverse.prod *ᵥ x)) ≤
      (((∑ i, ∑ j, (A i j)^2) - (Fintype.card ι : ℝ)) / 2) * ((x ⬝ᵥ x) - (((L.map (fun k => 1 - vecMulVec (CFC.sqrt A *ᵥ Pi.single k 1) (CFC.sqrt A *ᵥ Pi.single k 1))).reverse.prod *ᵥ x) ⬝ᵥ ((L.map (fun k => 1 - vecMulVec (CFC.sqrt A *ᵥ Pi.single k 1) (CFC.sqrt A *ᵥ Pi.single k 1))).reverse.prod *ᵥ x))) := by
  have unit (i : ι) : (CFC.sqrt A *ᵥ Pi.single i 1) ⬝ᵥ (CFC.sqrt A *ᵥ Pi.single i 1) = 1 := (gram hp _ _).trans (hd i)
  have h := residual unit L nd x
  rw [all] at h
  apply (frame hp hσ _).trans
  simpa only [gram hp,card_univ] using h
omit [DecidableEq ι] in
theorem sq_nonnegative (x : ι → ℝ) : 0 ≤ (x ⬝ᵥ x) :=
  sum_nonneg (fun _ _ => mul_self_nonneg _)

omit [DecidableEq ι] in
theorem mass_nonneg (hd : ∀ i, A i i = 1) : 0 ≤ (((∑ i, ∑ j, (A i j)^2) - (Fintype.card ι : ℝ)) / 2) := by
  apply div_nonneg _ (by norm_num)
  apply sub_nonneg.mpr
  calc
    _ = ∑ _i : ι, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => by
      simpa only [hd,one_pow] using
        single_le_sum (f := fun j => (A i j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

omit [DecidableEq ι] in
theorem sq_vec_left {T : Matrix ι ι ℝ} {q : ℝ}
    (h : ∀ x, ((T *ᵥ x) ⬝ᵥ (T *ᵥ x)) ≤ q * (x ⬝ᵥ x)) (M : Matrix ι ι ℝ) :
    (((T * M).vec) ⬝ᵥ ((T * M).vec)) ≤ q * ((M.vec) ⬝ᵥ (M.vec)) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  exact sum_le_sum fun i _ => h (fun j => M j i)

omit [DecidableEq ι] in
theorem sq_vec_transpose (M : Matrix ι ι ℝ) : ((Mᵀ.vec) ⬝ᵥ (Mᵀ.vec)) = ((M.vec) ⬝ᵥ (M.vec)) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

omit [DecidableEq ι] in
theorem tensor {T : Matrix ι ι ℝ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ x, ((T *ᵥ x) ⬝ᵥ (T *ᵥ x)) ≤ q * (x ⬝ᵥ x)) (x : ι × ι → ℝ) :
    (((T ⊗ₖ T) *ᵥ x) ⬝ᵥ ((T ⊗ₖ T) *ᵥ x)) ≤ q^2 * (x ⬝ᵥ x) := by
  obtain ⟨M,rfl⟩ := (Matrix.vec_bijective (m := ι) (n := ι) (R := ℝ)).surjective x
  rw [kronecker_mulVec_vec, Matrix.mul_assoc,pow_two,mul_assoc]
  apply (sq_vec_left h _).trans
  apply mul_le_mul_of_nonneg_left _ hq
  rw [← sq_vec_transpose (M * Tᵀ),transpose_mul,transpose_transpose]
  exact (sq_vec_left h _).trans_eq (by rw [sq_vec_transpose])

theorem tensor_norm {T : Matrix ι ι ℝ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ x, ((T *ᵥ x) ⬝ᵥ (T *ᵥ x)) ≤ q * (x ⬝ᵥ x)) :
    ‖(T ⊗ₖ T).toEuclideanLin.toContinuousLinearMap‖ ≤ q := by
  apply ContinuousLinearMap.opNorm_le_bound _ hq
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [pow_two]
  simpa only [pow_two,dotProduct] using! tensor hq h (WithLp.ofLp x)

theorem average {α : Type*} [Fintype α] [Nonempty α]
    (T : α → Matrix ι ι ℝ) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ p x, ((T p *ᵥ x) ⬝ᵥ (T p *ᵥ x)) ≤ q * (x ⬝ᵥ x)) :
    ‖(((Fintype.card α : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p).toEuclideanLin.toContinuousLinearMap‖ ≤ q := by
  have npos : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [map_smul,map_sum,map_smul,map_sum,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (inv_mul_le_iff₀ npos).mpr
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum fun p _ => tensor_norm hq (h p)).trans_eq (by simp)

theorem pointwise (hp : A.PosDef) (hd : ∀ i, A i i = 1) {σ : ℝ}
    (hs : 0 < σ) (hσ : IsLeast (Set.range hp.isHermitian.eigenvalues) σ) {q : ℝ}
    (he : (((∑ i, ∑ j, (A i j)^2) - (Fintype.card ι : ℝ)) / 2) * (1-q) ≤ σ*q) (L : List ι)
    (nd : L.Nodup) (all : L.toFinset = univ) (x : ι → ℝ) :
    (((L.map (fun k => 1 - vecMulVec (CFC.sqrt A *ᵥ Pi.single k 1) (CFC.sqrt A *ᵥ Pi.single k 1))).reverse.prod *ᵥ x) ⬝ᵥ ((L.map (fun k => 1 - vecMulVec (CFC.sqrt A *ᵥ Pi.single k 1) (CFC.sqrt A *ᵥ Pi.single k 1))).reverse.prod *ᵥ x)) ≤ q * (x ⬝ᵥ x) := by
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hs (mass_nonneg hd))
  nlinarith only [sweep hp hd hσ L nd all x,
    mul_le_mul_of_nonneg_right he (sq_nonnegative x)]

theorem bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hp : A.PosDef)
    (hd : ∀ i, A i i = 1) {σ q : ℝ} (hs : 0 < σ)
    (hσ : IsLeast (Set.range hp.isHermitian.eigenvalues) σ) (hq : 0 ≤ q)
    (he : (((∑ i, ∑ j, (A i j)^2) - (Fintype.card (Fin n) : ℝ)) / 2) * (1-q) ≤ σ*q) :
    let B := CFC.sqrt A
    let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    let C := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
    ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤ q := by
  intro B P T C
  apply average T hq
  intro p x
  have all : (List.ofFn p).toFinset = univ := by
    ext i
    simp only [List.mem_toFinset,List.mem_ofFn',mem_univ,iff_true]
    exact p.surjective i
  have h := pointwise hp hd hs hσ he (List.ofFn p) (List.nodup_ofFn.mpr p.injective) all x
  rw [List.map_ofFn] at h
  exact h

theorem floor_step (n : ℕ) (hn : 2 ≤ n) :
    (1 - 1 / (n : ℝ))^n ≤ (1 - 1 / ((n : ℝ)+1))^(n+1) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  have hsq : 0 < (n:ℝ)^2-1 := by nlinarith
  let a := 1 / ((n:ℝ)^2-1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hy : 0 ≤ 1 - 1/((n:ℝ)+1) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]; linarith
  have hx : 0 ≤ 1 - 1/(n:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ hpos]; linarith
  have e : 1 - 1 / ((n : ℝ)+1) = (1-1/(n:ℝ))*(1+a) := by
    unfold a
    field_simp
    ring
  have hb : 1 ≤ (1+a)^n * (1 - 1/((n:ℝ)+1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (show -2 ≤ a by linarith) n) hy)
    unfold a
    field_simp
    nlinarith
  rw [pow_succ]
  conv_rhs => lhs; rw [e,mul_pow]
  rw [mul_assoc]
  exact le_mul_of_one_le_right (pow_nonneg hx _) hb

theorem floor_rate (n : ℕ) (hn : 2 ≤ n) : (1:ℝ)/4 ≤ (1 - 1 / (n : ℝ))^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => simpa using ih.trans (floor_step n hn)

/-- The requested covariance bound on every dimension ≥2 whenever
the total squared pairwise correlation is at most one third of σ. -/
theorem small_mass (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hp : A.PosDef) (σ : ℝ)
    (hn : 2 ≤ n) (hd : ∀ i, A i i = 1) (hs : 0 < σ)
    (hσ : IsLeast (Set.range hp.isHermitian.eigenvalues) σ) (he : (((∑ i, ∑ j, (A i j)^2) - (Fintype.card (Fin n) : ℝ)) / 2) ≤ σ/3) :
    let B := CFC.sqrt A
    let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    let C := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
    ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤
      max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2*n)) := by
  exact (bound A hp hd hs hσ (by norm_num : (0:ℝ) ≤ 1/4) (by linarith)).trans
    ((floor_rate n hn).trans (le_max_left _ _))

theorem entry_sq (hp : A.PosDef) (hd : ∀ i, A i i = 1) {σ : ℝ}
    (hσ : IsLeast (Set.range hp.isHermitian.eigenvalues) σ) {i j : ι}
    (hne : i ≠ j) : A i j ^ 2 ≤ (1-σ)^2 := by
  have hle : algebraMap ℝ (Matrix ι ι ℝ) σ ≤ A := by
    apply (algebraMap_le_iff_le_spectrum hp.isHermitian).mpr
    rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact fun _ hx => hσ.2 hx
  have e : A j i = A i j := by simpa using hp.isHermitian.apply i j
  have hu := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg
    (Pi.single i (1:ℝ) - Pi.single j 1)
  have hl := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg
    (Pi.single i (1:ℝ) + Pi.single j 1)
  simp [Algebra.algebraMap_eq_smul_one,mulVec_sub,mulVec_add,
    sub_dotProduct,add_dotProduct,single_dotProduct,hd,hne,hne.symm,e] at hu hl
  nlinarith

theorem mass_le (hp : A.PosDef) (hd : ∀ i, A i i = 1) {σ : ℝ}
    (hσ : IsLeast (Set.range hp.isHermitian.eigenvalues) σ) :
    (((∑ i, ∑ j, (A i j)^2) - (Fintype.card ι : ℝ)) / 2) ≤ (Fintype.card ι : ℝ) * (Fintype.card ι - (1:ℝ)) * (1-σ)^2 / 2 := by
  have r (i : ι) : (∑ j, A i j ^ 2) ≤ 1 + ((Fintype.card ι : ℝ)-1)*(1-σ)^2 := by
    have h := sum_le_sum (s := univ.erase i)
      (f := fun j => A i j ^ 2) (g := fun _ => (1-σ)^2)
      (fun _ hj => entry_sq hp hd hσ (mem_erase.mp hj).1.symm)
    have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i),card_univ,
      Nat.cast_sub hn, Nat.cast_one] at h
    rw [← add_sum_erase univ (fun j => A i j ^ 2) (mem_univ i), hd, one_pow]
    exact add_le_add le_rfl h
  have b := sum_le_sum (s := univ) (fun i _ => r i)
  rw [sum_const,card_univ,nsmul_eq_mul] at b

  linarith

theorem high_sigma_mass {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hp : A.PosDef)
    (hd : ∀ i, A i i = 1) {σ : ℝ} (hσ : IsLeast (Set.range hp.isHermitian.eigenvalues) σ)
    (hn : 0 < n) (h1 : σ ≤ 1) (h : 1-1/(2*(n:ℝ)) ≤ σ) :
    (((∑ i, ∑ j, (A i j)^2) - (Fintype.card (Fin n) : ℝ)) / 2) ≤ σ/3 := by
  have e := mass_le hp hd hσ
  conv_rhs at e => rw [Fintype.card_fin]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have b : (n:ℝ)*(1-σ) ≤ 1/2 := by
    have h' : 1-σ ≤ 1/(2*(n:ℝ)) := by linarith
    rw [le_div_iff₀ (by positivity)] at h'
    linarith
  have hs : 1/2 ≤ σ := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr h1)]
  have bb : ((n:ℝ)*(1-σ))^2 ≤ (1/2:ℝ)^2 :=
    pow_le_pow_left₀ (mul_nonneg hpos.le (sub_nonneg.mpr h1)) b _
  nlinarith only [e,bb,hs,mul_nonneg hpos.le (sq_nonneg (1-σ))]

/-- Explicit covariance bound valid for every positive definite unit-diagonal matrix. -/
theorem ratio (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hp : A.PosDef) (σ : ℝ)
    (hd : ∀ i, A i i = 1) (hs : 0 < σ)
    (hσ : IsLeast (Set.range hp.isHermitian.eigenvalues) σ) :
    let B := CFC.sqrt A
    let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    let C := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
    ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤ (((∑ i, ∑ j, (A i j)^2) - (Fintype.card (Fin n) : ℝ)) / 2) / (σ + (((∑ i, ∑ j, (A i j)^2) - (Fintype.card (Fin n) : ℝ)) / 2)) := by
  have h := mass_nonneg hd
  apply bound A hp hd hs hσ (by positivity)
  have he := div_mul_cancel₀ ((((∑ i, ∑ j, (A i j)^2) - (Fintype.card (Fin n) : ℝ)) / 2)) (show σ + (((∑ i, ∑ j, (A i j)^2) - (Fintype.card (Fin n) : ℝ)) / 2) ≠ 0 by positivity)
  linarith

/-- A sufficient test using only n-by-n real matrices. -/
theorem covariance_test {α : Type*} [Fintype α] (T : α → Matrix ι ι ℝ) {q : ℝ}
    (hq : 0 ≤ q)
    (h : ∀ X : Matrix ι ι ℝ,
      let Y := ((Fintype.card α : ℝ)⁻¹) • ∑ p, T p * X * (T p)ᵀ
      (Yᵀ * Y).trace ≤ q^2 * (Xᵀ * X).trace) :
    ‖(((Fintype.card α : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p).toEuclideanLin.toContinuousLinearMap‖ ≤ q := by
  have hv (x : ι × ι → ℝ) :
      (((((Fintype.card α : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p) *ᵥ x) ⬝ᵥ ((((Fintype.card α : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p) *ᵥ x)) ≤ q^2 * (x ⬝ᵥ x) := by
    obtain ⟨X,rfl⟩ := (Matrix.vec_bijective (m := ι) (n := ι) (R := ℝ)).surjective x
    rw [smul_mulVec,Matrix.sum_mulVec]
    simp_rw [kronecker_mulVec_vec]
    rw [← Matrix.vec_sum,← Matrix.vec_smul,vec_dotProduct_vec,vec_dotProduct_vec]
    exact h X
  apply ContinuousLinearMap.opNorm_le_bound _ hq
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simpa only [pow_two,dotProduct] using! hv (WithLp.ofLp x)

/-- Distributed correlations. Total squared correlations exceed the deterministic
threshold, yet no individual pair exceeds it. Test the averaged sweep on n-by-n
matrices with the squared Frobenius norm. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (σ : ℝ),
    2 ≤ n → (∀ i, A i i = 1) → 0 < σ → σ ≤ 1 →
    IsLeast (Set.range hA.isHermitian.eigenvalues) σ →
    σ < 1 - 1 / (2 * (n:ℝ)) →
    let q := max ((1 - 1/(n:ℝ))^n) ((1 - σ/(n:ℝ))^(2*n))
    σ*q < (((∑ i, ∑ j, (A i j)^2) - (Fintype.card (Fin n) : ℝ)) / 2) * (1-q) →
    (∀ i j, i ≠ j → A i j ^ 2 * (1-q) ≤ σ*q) →
    let B := CFC.sqrt A
    let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    ∀ X : Matrix (Fin n) (Fin n) ℝ,
      let Y := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p * X * (T p)ᵀ
      (Yᵀ * Y).trace ≤ q^2 * (Xᵀ * X).trace

/-- Large individual correlation. At least one pair already exceeds
the threshold, forcing a further scalar restriction on the least eigenvalue. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (σ : ℝ),
    2 ≤ n → (∀ i, A i i = 1) → 0 < σ → σ ≤ 1 →
    IsLeast (Set.range hA.isHermitian.eigenvalues) σ →
    σ < 1 - 1 / (2 * (n:ℝ)) →
    let q := max ((1 - 1/(n:ℝ))^n) ((1 - σ/(n:ℝ))^(2*n))
    σ*q < (((∑ i, ∑ j, (A i j)^2) - (Fintype.card (Fin n) : ℝ)) / 2) * (1-q) →
    (∃ i j, i ≠ j ∧ σ*q < A i j ^ 2 * (1-q)) →
    σ*q < (1-σ)^2 * (1-q) →
    let B := CFC.sqrt A
    let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
      let u := B *ᵥ Pi.single i 1
      1 - vecMulVec u u
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    ∀ X : Matrix (Fin n) (Fin n) ℝ,
      let Y := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p * X * (T p)ᵀ
      (Yᵀ * Y).trace ≤ q^2 * (Xᵀ * X).trace

theorem main : H1 → H2 → OMA.R_arxiv_2505_23152_R1.H2 := by
  intro h₁ h₂ n A hp σ hn hd hs h1 hσ
  let q := max ((1 - 1/(n:ℝ))^n) ((1 - σ/(n:ℝ))^(2*n))
  have hq : 0 ≤ q := le_max_of_le_right (by rw [pow_mul]; positivity)
  rcases le_or_gt ((((∑ i, ∑ j, (A i j)^2) - (Fintype.card (Fin n) : ℝ)) / 2) * (1-q)) (σ*q) with good|bad
  · exact bound A hp hd hs hσ hq good
  have hn2 : 2 ≤ n := by
    by_contra h
    have ne : n = 1 := by omega
    have e := mass_le hp hd hσ
    conv_rhs at e => rw [Fintype.card_fin]
    conv_rhs at e => rw [ne]
    conv_rhs at e => norm_num
    have hz := e.antisymm (mass_nonneg hd)
    rw [hz,zero_mul] at bad
    exact (not_lt_of_ge (mul_nonneg hs.le hq)) bad
  rcases lt_or_ge σ (1 - 1/(2*(n:ℝ))) with low|high
  · intro B P T C
    apply covariance_test T hq
    by_cases each : ∀ i j, i ≠ j → A i j ^ 2 * (1-q) ≤ σ*q
    · exact h₁ n A hp σ hn2 hd hs h1 hσ low bad each
    · push Not at each
      obtain ⟨i,j,ne,large⟩ := each
      have hq' : 0 ≤ 1-q := by
        by_contra! h
        exact (not_lt_of_ge (mul_nonneg hs.le hq)) (large.trans_le
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.le))
      have severe := large.trans_le (mul_le_mul_of_nonneg_right (entry_sq hp hd hσ ne) hq')
      exact h₂ n A hp σ hn2 hd hs h1 hσ low bad ⟨i,j,ne,large⟩ severe
  · exact small_mass n A hp σ hn2 hd hs hσ (high_sigma_mass A hp hd hσ hn h1 high)

end
end OMA.R_arxiv_2505_23152_R1_H2_R3
