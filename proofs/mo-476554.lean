import OMAStatements.S_mo_476554

open OMA.S_mo_476554
noncomputable section
namespace SOHom

/- 在超越基上取对数坐标导子。多项式代数到复数域的扩张由局部化和
可分代数扩张组成，因而可用 Kähler 微分的基变换延拓这些导子。 -/
open KaehlerDifferential

private lemma extendD (R : Type) [CommRing R] [Algebra ℚ R] [Algebra R ℂ]
    [IsScalarTower ℚ R ℂ] [Algebra.FormallyEtale R ℂ] (d : Derivation ℚ R R) :
    ∃ D' : Derivation ℚ ℂ ℂ, ∀ x : R, D' (algebraMap R ℂ x) = algebraMap R ℂ (d x) := by
  let f := (Algebra.linearMap R ℂ).comp d.liftKaehlerDifferential
  let F := (f.liftBaseChange ℂ).comp
    (tensorKaehlerEquivOfFormallyEtale ℚ R ℂ).symm.toLinearMap
  refine ⟨F.compDer (D ℚ ℂ), fun x => ?_⟩
  change F (D ℚ ℂ (algebraMap R ℂ x)) = _
  simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, f, Derivation.liftKaehlerDifferential_comp_D]
  rfl

private def pushD {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (e : R ≃ₐ[ℚ] S) (d : Derivation ℚ R R) : Derivation ℚ S S where
  toLinearMap := e.toLinearMap.comp (d.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz]

open scoped IntermediateField.algebraAdjoinAdjoin
open MvPolynomial

private lemma basisD {ι : Type} {x : ι → ℂ} (hx : IsTranscendenceBasis ℚ x)
    (a : ι) [DecidableEq ι] :
    ∃ d : Derivation ℚ ℂ ℂ, ∀ j, d (x j) = if j = a then x j else 0 := by
  let R := Algebra.adjoin ℚ (Set.range x)
  let K := IntermediateField.adjoin ℚ (Set.range x)
  have : Algebra.IsAlgebraic K ℂ := hx.isAlgebraic_field
  have : Algebra.FormallyEtale K ℂ := Algebra.FormallyEtale.of_isSeparable K ℂ
  have : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale R ℂ := Algebra.FormallyEtale.comp R K ℂ
  let e := hx.1.aevalEquiv
  let d := mkDerivation ℚ (fun j : ι => if j = a then (X j : MvPolynomial ι ℚ) else 0)
  obtain ⟨D',h⟩ := extendD R (pushD e d)
  refine ⟨D', fun j => ?_⟩
  have h' : algebraMap R ℂ (e (X j)) = x j := by
    rw [show algebraMap R ℂ (e (X j)) = aeval x (X j) from rfl, aeval_X]
  rw [← h', h]
  change algebraMap R ℂ (e (d (e.symm (e (X j))))) = _
  rw [e.symm_apply_apply]
  by_cases hja : j = a <;> simp [d, mkDerivation_X, hja]

private lemma parameters :
    ∃ (t : ℕ → ℂ) (d : ℕ → Derivation ℚ ℂ ℂ), (∀ j, t j ≠ 0) ∧
      ∀ i j, d i (t j) = if j = i then t j else 0 := by
  classical
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have H := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_mk
  have : Uncountable s := Cardinal.aleph0_lt_mk_iff.mp (H ▸ Cardinal.aleph0_lt_mk (α := ℂ))
  let u := Infinite.natEmbedding s
  choose d hd using fun i => basisD hs (u i)
  refine ⟨fun j => u j, d, fun j => hs.1.ne_zero (u j), fun i j => ?_⟩
  simpa using hd i (u j)

open Matrix
private abbrev G := ↥(SO21 ℂ)
private abbrev M := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Der := Derivation ℚ ℂ ℂ
private def mat (g : G) : M := g.val.val
private lemma mat_mul (g h : G) : mat (g * h) = mat g * mat h := rfl
private lemma mat_inv (g : G) : mat g⁻¹ * mat g = 1 := Units.inv_mul g.val
private lemma mat_inv' (g : G) : mat g * mat g⁻¹ = 1 := Units.mul_inv g.val

private def dm (d : Der) (A : M) : M := A.map d

private lemma dm_mul (d : Der) (A B : M) : dm d (A * B) = dm d A * B + A * dm d B := by
  ext i j
  simp only [dm, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

private def L (d : Der) (g : G) := mat g⁻¹ * dm d (mat g)
private def R (d : Der) (g : G) := dm d (mat g) * mat g⁻¹

private lemma L_mul (d : Der) (g h : G) :
    L d (g * h) = mat h⁻¹ * L d g * mat h + L d h := by
  unfold L
  rw [_root_.mul_inv_rev, mat_mul, mat_mul, dm_mul, mul_add]
  rw [← Matrix.mul_assoc (mat h⁻¹ * mat g⁻¹) (mat g), Matrix.mul_assoc (mat h⁻¹) (mat g⁻¹) (mat g), mat_inv, mul_one]
  simp only [Matrix.mul_assoc]

private lemma R_mul (d : Der) (g h : G) :
    R d (g * h) = R d g + mat g * R d h * mat g⁻¹ := by
  unfold R
  rw [_root_.mul_inv_rev, mat_mul, mat_mul, dm_mul, add_mul]
  rw [Matrix.mul_assoc (dm d (mat g)) (mat h), ← Matrix.mul_assoc (mat h) (mat h⁻¹), mat_inv', one_mul]
  simp only [Matrix.mul_assoc]

-- 左、右对数导数作迹配对，乘法公式中的共轭项由迹的循环性抵消。
private def pair (d e : Der) (g h : G) := trace (L d g * R e h)

private lemma pair_cocycle (d e : Der) (g h k : G) :
    pair d e h k - pair d e (g*h) k + pair d e g (h*k) = pair d e g h := by
  unfold pair
  rw [L_mul, R_mul, add_mul, mul_add, trace_add, trace_add]
  have eq : trace (mat h⁻¹ * L d g * mat h * R e k) =
      trace (L d g * (mat h * R e k * mat h⁻¹)) := by
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (mat h⁻¹)]
    simp only [Matrix.mul_assoc]
  rw [eq]
  ring

private def block (a b : ℂ) : M := !![a,0,b; 0,1,0; b,0,a]
private def boost (t : ℂ) := block ((t+t⁻¹)/2) ((t-t⁻¹)/2)

private lemma block_ok (a b : ℂ) (h : a*a - b*b = 1) :
    (block a b)ᵀ * formMatrix ℂ * block a b = formMatrix ℂ ∧ (block a b).det = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block, formMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
      first | ring1 | linear_combination h | linear_combination -h
  · simp [block, Matrix.det_fin_three]
    linear_combination h

private def tor (t : ℂ) (ht : t ≠ 0) : G := by
  have h : (t+t⁻¹)/2 * ((t+t⁻¹)/2) - (t-t⁻¹)/2 * ((t-t⁻¹)/2) = 1 := by
    field_simp
    ring
  have ok := block_ok _ _ h
  exact ⟨GeneralLinearGroup.mkOfDetNeZero (boost t) (ok.2.trans_ne one_ne_zero), ok⟩

private lemma tor_comm (t u : ℂ) (ht : t ≠ 0) (hu : u ≠ 0) :
    tor t ht * tor u hu = tor u hu * tor t ht := by
  apply Subtype.ext
  apply Units.ext
  change boost t * boost u = boost u * boost t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boost, block, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private def dir (c : ℂ) : M := !![0,0,c; 0,0,0; c,0,0]

private lemma tor_der (d : Der) (t c : ℂ) (ht : t ≠ 0) (hd : d t = c*t) :
    L d (tor t ht) = dir c ∧ R d (tor t ht) = dir c := by
  have hi : d t⁻¹ = -c*t⁻¹ := by
    rw [Derivation.leibniz_inv, hd, smul_eq_mul]
    field_simp
  have h2 : d 2 = 0 := by rw [show (2:ℂ) = 1 + 1 by ring, map_add]; simp
  have hm : mat (tor t ht) = boost t := rfl
  have eq : dm d (mat (tor t ht)) = mat (tor t ht) * dir c ∧
      dm d (mat (tor t ht)) = dir c * mat (tor t ht) := by
    rw [hm]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [dm, boost, block, dir, Matrix.mul_apply, Fin.sum_univ_succ,
        Derivation.leibniz_div_const _ _ _ h2, hd, hi] <;> ring
  constructor
  · rw [L, eq.1, ← Matrix.mul_assoc, mat_inv, one_mul]
  · rw [R, eq.2, Matrix.mul_assoc, mat_inv', mul_one]

private lemma dir_trace (a b : ℂ) : trace (dir a * dir b) = 2*a*b := by
  simp [Matrix.trace, dir, Fin.sum_univ_succ]
  ring

private lemma detectors :
    ∃ (g : ℕ → G) (d : ℕ → Der), (∀ i j, g i * g j = g j * g i) ∧
      ∀ i j a b, pair (d i) (d j) (g a) (g b) ≠ 0 ↔ a = i ∧ b = j := by
  obtain ⟨t,d,ht,hd⟩ := parameters
  refine ⟨fun i => tor (t i) (ht i), d, fun i j => tor_comm _ _ _ _, ?_⟩
  have h (i j : ℕ) := tor_der (d i) (t j) (if j = i then 1 else 0) (ht j)
    (by rw [hd]; split <;> simp)
  intro i j a b
  rw [pair, (h i a).1, (h j b).2, dir_trace]
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha,hb]

section Cochains
variable {n : ℕ}

private def rest {α : Type} (v : Fin (n+1) → α) (i : Fin n) := v i.succ
private def joinAt (j : Fin (n+1)) (v : Fin (n+1) → G) :=
  Fin.contractNth j (· * ·) v

private lemma join_s (j : Fin (n+1)) (a : G) (v : Fin (n+1) → G) :
    joinAt j.succ (Fin.cons a v) = Fin.cons a (joinAt j v) := by
  funext k
  cases k using Fin.cases with
  | zero => simp [joinAt, Fin.contractNth]
  | succ k => simp [joinAt, Fin.contractNth]

private lemma join_z (a b : G) (v : Fin n → G) :
    joinAt 0 (Fin.cons a (Fin.cons b v)) = Fin.cons (a*b) v := by
  funext k
  cases k using Fin.cases with
  | zero => simp [joinAt, Fin.contractNth]
  | succ k => simp [joinAt, Fin.contractNth]

private lemma rest_cons {α : Type} (a : α) (v : Fin n → α) :
    rest (Fin.cons a v) = v := funext (fun _ => Fin.cons_succ _ _ _)

private def Closed (f : (Fin n → G) → ℂ) : Prop :=
  ∀ v : Fin (n+1) → G, f (rest v) + ∑ j : Fin (n+1), (-1 : ℂ)^(j.val+1) * f (joinAt j v) = 0

private def cup (d e : Der) (f : (Fin n → G) → ℂ) (v : Fin (n+2) → G) : ℂ :=
  pair d e (v 0) (v (Fin.succ 0)) * f (rest (rest v))

private lemma cup_cons (d e : Der) (f : (Fin n → G) → ℂ) (a b : G) (v : Fin n → G) :
    cup d e f (Fin.cons a (Fin.cons b v)) = pair d e a b * f v := by
  simp only [cup, Fin.cons_zero, Fin.cons_succ, rest_cons]

private lemma closed_cup (d e : Der) {f : (Fin n → G) → ℂ} (hf : Closed f) :
    Closed (cup d e f) := by
  intro v
  obtain ⟨a, v, rfl⟩ := Fin.exists_cons v
  obtain ⟨b, v, rfl⟩ := Fin.exists_cons v
  obtain ⟨c, w, rfl⟩ := Fin.exists_cons v
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [rest_cons, join_s, join_z, cup_cons, Fin.val_succ, Fin.val_zero]
  have sign (j : Fin (n+1)) : (-1 : ℂ)^(j.val+1+1+1) = (-1 : ℂ)^(j.val+1) := by
    rw [pow_succ, pow_succ _ (j.val+1)]
    ring
  simp only [sign, show (0+1 : ℕ) = 1 by rfl, pow_one, show (-1:ℂ)^(1+1) = 1 by norm_num]
  simp_rw [← mul_assoc, mul_comm _ (pair d e a b), mul_assoc (pair d e a b)]
  rw [← Finset.mul_sum]
  have h := hf (Fin.cons c w)
  rw [rest_cons] at h
  linear_combination (f w) * pair_cocycle d e a b c + pair d e a b * h

-- 杯积只在按指定顺序排列的参数上非零。
private def Detect (g : ℕ → G) (n : ℕ) : Prop :=
  ∀ k : ℕ, ∃ f : (Fin n → G) → ℂ, Closed f ∧
    ∀ s : Fin n → ℕ, f (fun i => g (s i)) ≠ 0 ↔ ∀ i, s i = k + i.val

private lemma detect_zero (g : ℕ → G) : Detect g 0 := by
  intro k
  refine ⟨fun _ => 1, ?_, fun s => ?_⟩
  · intro v
    simp
  · simp

private lemma detect_step {g : ℕ → G} (d : ℕ → Der)
    (hd : ∀ i j a b, pair (d i) (d j) (g a) (g b) ≠ 0 ↔ a = i ∧ b = j)
    (H : Detect g n) : Detect g (n+2) := by
  intro k
  obtain ⟨f,hf,h⟩ := H (k+2)
  refine ⟨cup (d k) (d (k+1)) f, closed_cup _ _ hf, fun s => ?_⟩
  rw [cup, mul_ne_zero_iff, hd]
  change (_ ∧ f (fun i => g (s i.succ.succ)) ≠ 0) ↔ _
  rw [h (fun i => s i.succ.succ)]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩ i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i =>
      cases i using Fin.cases with
      | zero => exact h1
      | succ i => rw [h2]; simp only [Fin.val_succ]; omega
  · intro hs
    refine ⟨⟨hs 0, hs (Fin.succ 0)⟩, fun i => ?_⟩
    rw [hs]; simp only [Fin.val_succ]; omega

end Cochains

section Chains
open Equiv Finsupp groupHomology
variable {m n : ℕ}

private abbrev C (n : ℕ) := (Fin n → G) →₀ ℚ
private abbrev V := Rep.trivial ℚ G ℚ
private def bd (n : ℕ) : C (n+1) →ₗ[ℚ] C n := (inhomogeneousChains.d V n).hom
private def gen (v : Fin n → G) : C n := single v 1

private lemma bd_gen (v : Fin (n+1) → G) :
    bd n (gen v) = gen (rest v) +
      ∑ j : Fin (n+1), (-1:ℚ)^(j.val+1) • gen (joinAt j v) :=
  inhomogeneousChains.d_single (A := V) n v (1 : ℚ)

private lemma annihilate {f : (Fin n → G) → ℂ} (hf : Closed f) (x : C (n+1)) :
    Finsupp.linearCombination ℚ f (bd n x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single v q =>
    have h : linearCombination ℚ f (bd n (gen v)) = 0 := by
      rw [bd_gen]
      simpa only [map_add, map_sum, map_smul, gen, linearCombination_single, one_smul,
        Rat.smul_def, Rat.cast_pow, Rat.cast_neg, Rat.cast_one] using! hf v
    rw [← Finsupp.smul_single_one, map_smul, map_smul, show single v (1:ℚ) = gen v from rfl,
      h, smul_zero]

private def sg (σ : Perm (Fin m)) : ℚ := ((Perm.sign σ : ℤ) : ℚ)
private def alt (f : Perm (Fin m) → C n) : C n := ∑ σ, sg σ • f σ

private lemma alt_reindex (p : Perm (Fin m)) (f : Perm (Fin m) → C n) :
    alt f = sg p • alt (fun σ => f (σ*p)) := by
  unfold alt
  rw [← Equiv.sum_comp (Equiv.mulRight p) (fun σ => sg σ • f σ), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change sg (σ*p) • f (σ*p) = _
  rw [smul_smul, mul_comm]
  simp [sg]

private lemma join_swap (v : Fin (n+1) → G) (hc : ∀ i j, v i * v j = v j * v i)
    (j : Fin n) :
    joinAt j.castSucc (v ∘ swap j.castSucc j.succ) = joinAt j.castSucc v := by
  funext k
  unfold joinAt
  rcases lt_trichotomy k.val j.val with h|h|h
  · have lt : k.castSucc < j.castSucc := h
    rw [Fin.contractNth_apply_of_lt _ _ _ _ h, Fin.contractNth_apply_of_lt _ _ _ _ h,
      Function.comp_apply, swap_apply_of_ne_of_ne lt.ne (lt.trans j.castSucc_lt_succ).ne]
  · have : k = j := Fin.ext h
    subst k
    rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    simp [hc j.succ j.castSucc]
  · have lt : j.succ < k.succ := Nat.succ_lt_succ h
    rw [Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.contractNth_apply_of_gt _ _ _ _ h,
      Function.comp_apply, swap_apply_of_ne_of_ne (j.castSucc_lt_succ.trans lt).ne' lt.ne']

private lemma middle (v : Fin (n+1) → G) (hc : ∀ i j, v i * v j = v j * v i)
    (j : Fin n) :
    alt (fun σ => gen (joinAt j.castSucc (v ∘ σ))) = 0 := by
  let p := swap j.castSucc j.succ
  let f := fun σ : Perm (Fin (n+1)) => gen (joinAt j.castSucc (v ∘ σ))
  have h : (fun σ => f (σ*p)) = f := by
    funext σ
    exact congrArg gen (join_swap (v ∘ σ) (fun i k => hc (σ i) (σ k)) j)
  have e := alt_reindex p f
  have hn : j.castSucc ≠ j.succ := fun h => Nat.ne_of_lt j.val.lt_succ_self (congrArg Fin.val h)
  rw [h, show sg p = -1 by simp [sg, p, hn],
    neg_one_smul] at e
  change alt f = 0
  ext x
  have hx := congrArg (fun y : C n => y x) e
  simp only [Finsupp.neg_apply] at hx
  exact eq_zero_of_neg_eq hx.symm

private lemma endpoints (v : Fin (n+1) → G) :
    alt (fun σ => gen (joinAt (Fin.last n) (v ∘ σ))) =
      (-1:ℚ)^n • alt (fun σ => gen (rest (v ∘ σ))) := by
  rw [alt_reindex (finRotate (n+1))]
  have h : sg (finRotate (n+1)) = (-1:ℚ)^n := by simp [sg]
  rw [h]
  congr 2
  funext σ
  apply congrArg gen
  funext k
  rw [joinAt, Fin.contractNth_apply_of_lt _ _ _ _ k.isLt]
  change v (σ (finRotate (n+1) k.castSucc)) = v (σ k.succ)
  rw [show finRotate (n+1) k.castSucc = k.succ from finRotate_of_lt k.isLt]

-- 交换元组的交错和是循环。相邻对换消去内部面，循环置换配对首尾两面。
private def cyc (v : Fin n → G) := alt (fun σ => gen (v ∘ σ))

private lemma cycle_ok (v : Fin (n+1) → G) (hc : ∀ i j, v i * v j = v j * v i) :
    bd n (cyc v) = 0 := by
  have h : bd n (cyc v) = alt (fun σ => gen (rest (v ∘ σ))) +
      ∑ j : Fin (n+1), (-1:ℚ)^(j.val+1) • alt (fun σ => gen (joinAt j (v ∘ σ))) := by
    simp only [cyc, alt, map_sum, map_smul, bd_gen, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm _ _ _
  rw [h, Fin.sum_univ_castSucc]
  simp only [middle v hc, smul_zero, Finset.sum_const_zero, zero_add, endpoints, Fin.val_last,
    smul_smul, pow_succ, mul_right_comm _ (-1:ℚ), ← pow_add, ← two_mul, pow_mul]
  norm_num

-- 交错和中只有恒等置换贡献非零值，因此该有理循环不可能是边界。
private lemma eval_cyc {g : ℕ → G} {f : (Fin n → G) → ℂ}
    (hf : ∀ s : Fin n → ℕ, f (fun i => g (s i)) ≠ 0 ↔ ∀ i, s i = 0 + i.val) :
    linearCombination ℚ f (cyc (fun i => g i.val)) ≠ 0 := by
  unfold cyc alt
  rw [map_sum, Finset.sum_eq_single (1 : Perm (Fin n))]
  · have h : f (fun i => g i.val) ≠ 0 := (hf Fin.val).mpr (by simp)
    simpa [sg, gen, Function.comp_def] using h
  · intro σ _ hσ
    have h : f (fun i => g (σ i).val) = 0 := by
      by_contra hn
      apply hσ
      ext i
      simpa using (hf (fun j => (σ j).val)).mp hn i
    simp [gen, Function.comp_def, h]
  · simp

private lemma boundary_of_subsingleton (h : Subsingleton (groupHomology V (n+1)))
    (z : C (n+1)) (hz : bd n z = 0) : ∃ x : C (n+2), bd (n+1) x = z := by
  have he : (inhomogeneousChains V).ExactAt (n+1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      (ModuleCat.isZero_iff_subsingleton.mpr h)
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp),
    CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at he
  change Function.Exact ((inhomogeneousChains V).d (n+2) (n+1))
    ((inhomogeneousChains V).d (n+1) n) at he
  rw [inhomogeneousChains.d_def, inhomogeneousChains.d_def] at he
  exact (he z).mp hz

private lemma nonzero {g : ℕ → G} (hg : ∀ i j, g i * g j = g j * g i)
    (h : Detect g (n+1)) : ¬ Subsingleton (groupHomology V (n+1)) := by
  intro hzero
  obtain ⟨f, hf, hd⟩ := h 0
  let v : Fin (n+1) → G := fun i => g i.val
  obtain ⟨x,hx⟩ := boundary_of_subsingleton hzero (cyc v)
    (cycle_ok v (fun i j => hg i.val j.val))
  apply eval_cyc hd
  change linearCombination ℚ f (cyc v) = 0
  rw [← hx]
  exact annihilate hf x

end Chains

theorem unbounded (N : ℕ) :
    ¬ Subsingleton (groupHomology (Rep.trivial ℚ (SO21 ℂ) ℚ) (2*N+2)) := by
  obtain ⟨g,d,hg,hd⟩ := detectors
  have h (m : ℕ) : Detect g (2*m) := by
    induction m with
    | zero => simpa using detect_zero g
    | succ m ih =>
      rw [Nat.mul_succ]
      exact detect_step d hd ih
  exact nonzero hg (detect_step d hd (h N))

end SOHom

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476554.main) := by
  rintro ⟨_, N, hN⟩
  exact SOHom.unbounded N (hN (2*N+2) (by omega))
