import OMAStatements.S_arxiv_2512_23204
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-
Hickman, Srivastava and Wright, Conjecture 1.4.

We prove the endpoint upper bound by estimating the sum of the absolute
values of the local Fourier sums for each denominator separately. Write
H = √q. On a box at scale H the derivatives of order four and above of
the rescaled phase are bounded. A linear change of shape chosen from its
cubic derivative gives two complementary tests by differencing.

Two differences give a linear resonance problem governed by a cubic
tensor. One difference gives resonances for the Hessian in many long
directions. Comparing these last resonances at a common center for two
frequencies uses the nondegeneracy of the pencil. All localizations and
the inverse estimate for linear phases use finite sums.
-/

open OMA.S_arxiv_2512_23204
namespace OMA.RationalPoints
open scoped ContDiff
open Filter Topology
noncomputable section

variable {n d : ℕ}
/- Sharpness. Use a split version of the complex quadratic example of
Hickman, Srivastava and Wright (Example 1.7). Counting exact solutions
over prime denominators already suffices to exclude every exponent > 2. -/
abbrev Idx (d : ℕ) := Fin 2 ⊕ Fin d
abbrev Coord (n d : ℕ) := (Idx d × Fin 2) ≃ Fin n
def swapFirst (d : ℕ) : Equiv.Perm (Idx d) :=
  Equiv.sumCongr (Equiv.swap 0 1) (Equiv.refl _)

lemma invol (i : Idx d) : swapFirst d (swapFirst d i) = i := by
  cases i <;> simp [swapFirst]

def pair {R : Type} [CommRing R] (a b c e : R) (l : Fin 2) : R :=
  if l = 0 then a * c - b * e else a * e + b * c

def bil {R : Type} [CommRing R] (e : Coord n d) (x y : Fin n → R) (l : Fin 2) : R :=
  ∑ i : Idx d, pair (x (e (i,0))) (x (e (i,1)))
    (y (e (swapFirst d i,0))) (y (e (swapFirst d i,1))) l

lemma bil_symm {R : Type} [CommRing R] (e : Coord n d) (x y : Fin n → R) (l : Fin 2) :
    bil e x y l = bil e y x l := by
  unfold bil
  refine Fintype.sum_equiv (swapFirst d) _ _ (fun i => ?_)
  rw [invol]
  unfold pair
  split <;> ring

lemma isbil (e : Coord n d) (l : Fin 2) :
    IsBilinearMap ℝ (fun x y : Domain n => bil e x y l) := by
  constructor
  all_goals
    intros
    simp only [bil, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold pair
    split <;> ring

def quadratic (e : Coord n d) (x : Domain n) : Values := bil e x x

lemma smooth (e : Coord n d) : ContDiff ℝ ∞ (quadratic e) := by
  apply contDiff_pi.mpr
  intro l
  let B := (isbil e l).toContinuousBilinearMap
  change ContDiff ℝ ∞ (fun x => B x x)
  exact B.contDiff.clm_apply contDiff_id

lemma second (B : Domain n →L[ℝ] Domain n →L[ℝ] ℝ) (x v w : Domain n) :
    iteratedFDeriv ℝ 2 (fun z => B z z) x ![v,w] = B v w + B w v := by
  have h : fderiv ℝ (fun z => B z z) = ⇑(B + B.flip) := by
    funext y
    change fderiv ℝ (fun z => B (id z) (id z)) y = _
    rw [(B.hasFDerivAt_of_bilinear (hasFDerivAt_id y) (hasFDerivAt_id y)).fderiv]
    rfl
  rw [iteratedFDeriv_two_apply,h,ContinuousLinearMap.fderiv]
  rfl

lemma hessEval (e : Coord n d) (x v : Domain n) (t : Values) (i : Fin n) :
    (hessian (quadratic e) x t).mulVec v i =
      2 * ∑ l, t l * bil e (Pi.single i (1:ℝ)) v l := by
  have hh (j : Fin n) (l : Fin 2) :
      iteratedFDeriv ℝ 2 (fun y => quadratic e y l) x
        ![Pi.single i (1:ℝ),Pi.single j (1:ℝ)] =
      2 * bil e (Pi.single i (1:ℝ)) (Pi.single j 1) l := by
    have h := second (isbil e l).toContinuousBilinearMap x (Pi.single i 1) (Pi.single j 1)
    change _ = bil e (Pi.single i (1:ℝ)) (Pi.single j 1) l +
      bil e (Pi.single j (1:ℝ)) (Pi.single i 1) l at h
    rw [bil_symm e (Pi.single j (1:ℝ)),← two_mul] at h
    exact h
  simp only [Matrix.mulVec, dotProduct, hessian, Matrix.of_apply, hh, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hv : ∑ j, v j • Pi.single j (1:ℝ) = v := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  let B := (isbil e l).toContinuousBilinearMap (Pi.single i 1)
  have hb : ∑ j, v j * bil e (Pi.single i (1:ℝ)) (Pi.single j 1) l =
      bil e (Pi.single i 1) v l := by
    have a := congrArg B hv
    simp only [map_sum,map_smul,smul_eq_mul] at a
    exact a
  rw [← hb, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

lemma single_eval (e : Coord n d) (v : Domain n) (i : Idx d) (j l : Fin 2) :
    bil e (Pi.single (e (i,j)) 1) v l =
    pair (if j = 0 then 1 else 0) (if j = 1 then 1 else 0)
      (v (e (swapFirst d i,0))) (v (e (swapFirst d i,1))) l := by
  unfold bil
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply,eq_comm]
  · intro b _ hb
    simp [hb,pair]
  · simp

lemma nonsingular (e : Coord n d) (x : Domain n) (t : Values)
    (ht : (∑ i, t i ^ 2) = 1) : (hessian (quadratic e) x t).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hv
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective k
  have h0 := congrFun he (e (swapFirst d i,0))
  have h1 := congrFun he (e (swapFirst d i,1))
  simp [hessEval,Fin.sum_univ_two,single_eval,pair,invol] at h0 h1 ht
  fin_cases j
  · change v (e (i,0)) = 0
    linear_combination t 0 * h0 + t 1 * h1 - v (e (i,0)) * ht
  · change v (e (i,1)) = 0
    linear_combination t 1 * h0 - t 0 * h1 - v (e (i,1)) * ht

abbrev Free (d : ℕ) (R : Type) := (Fin 2 → R) × (Fin d × Fin 2 → R)

def fill {R : Type} (e : Coord n d) (a b : Fin 2 → R) (w : Fin d × Fin 2 → R)
    (j : Fin n) : R :=
  match e.symm j with
  | (.inl i, r) => if i = 0 then a r else b r
  | (.inr i, r) => w (i,r)

def remForm {R : Type} [CommRing R] (w : Fin d × Fin 2 → R) (l : Fin 2) : R :=
  ∑ i : Fin d, pair (w (i,0)) (w (i,1)) (w (i,0)) (w (i,1)) l

lemma fill_val {R : Type} [CommRing R] (e : Coord n d) (a b : Fin 2 → R)
    (w : Fin d × Fin 2 → R) (l : Fin 2) :
    bil e (fill e a b w) (fill e a b w) l =
      2 * pair (a 0) (a 1) (b 0) (b 1) l + remForm w l := by
  simp [bil, Fintype.sum_sum_type, Fin.sum_univ_two, fill, swapFirst, Equiv.swap_apply_def, remForm]
  unfold pair
  split <;> ring

lemma avoidZero {R : Type} [Field R] (h : (2:R) ≠ 0) (u v : R) :
    ∃ j : Fin 3, (u + (j.val:R))^2 + v^2 ≠ 0 := by
  by_contra! hh
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  norm_num at h0 h1 h2
  apply h
  linear_combination h2 - 2 * h1 + h0

lemma solvePair {R : Type} [Field R] (h : (2:R) ≠ 0) (a c : Fin 2 → R)
    (ha : (a 0)^2 + (a 1)^2 ≠ 0) :
    ∃ b : Fin 2 → R, ∀ l, 2 * pair (a 0) (a 1) (b 0) (b 1) l + c l = 0 := by
  let r := 2 * ((a 0)^2 + (a 1)^2)
  have hr : r ≠ 0 := mul_ne_zero h ha
  refine ⟨![(-(a 0) * c 0 - a 1 * c 1) / r, (a 1 * c 0 - a 0 * c 1) / r],?_⟩
  intro l
  fin_cases l <;> simp [pair] <;> field_simp <;> unfold r <;> ring

def zeros (e : Coord n d) (q : ℕ) :=
  {x : Fin n → ZMod q // ∀ l, bil e x x l = 0}

lemma modCount (e : Coord n d) (q : ℕ) [hp : Fact q.Prime] (hq : 2 < q) :
    q ^ (2 + d * 2) ≤ 3 * Nat.card (zeros e q) := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    have h := (ZMod.natCast_eq_zero_iff (2:ℕ) q).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hq)
    simpa using h
  let A (u : Free d (ZMod q)) (j : Fin 3) : Fin 2 → ZMod q :=
    ![u.1 0 + j.val, u.1 1]
  have ex (u : Free d (ZMod q)) :
      ∃ (j : Fin 3) (b : Fin 2 → ZMod q),
        ∀ l, bil e (fill e (A u j) b u.2) (fill e (A u j) b u.2) l = 0 := by
    obtain ⟨j, hj⟩ := avoidZero h2 (u.1 0) (u.1 1)
    obtain ⟨b,hb⟩ := solvePair h2 (A u j) (remForm u.2) hj
    exact ⟨j,b,fun l => (fill_val _ _ _ _ _).trans (hb l)⟩
  choose j b hb using ex
  let F : Free d (ZMod q) → Fin 3 × zeros e q :=
    fun u => (j u, ⟨fill e (A u (j u)) (b u) u.2,hb u⟩)
  have inj : Function.Injective F := by
    intro u v he
    have hj : j u = j v := congrArg Prod.fst he
    have hx := congrArg (fun z => z.2.val) he
    apply Prod.ext
    · funext k
      have t := congrFun hx (e (.inl 0,k))
      fin_cases k <;> simpa [F,fill,A,hj] using t
    · funext ik
      obtain ⟨i,k⟩ := ik
      simpa [F,fill] using congrFun hx (e (.inr i,k))
  let : Finite (zeros e q) := by unfold zeros; infer_instance
  have h := Nat.card_le_card_of_injective F inj
  simpa [Free,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,
    ZMod.card,pow_add] using h

def liftMod {q : ℕ} (x : Fin n → ZMod q) : Fin n → ℤ := fun i => (x i).val

lemma liftMod_inj (q : ℕ) [NeZero q] : Function.Injective (@liftMod n q) := by
  intro a b he
  funext i
  have hi : (a i).val = (b i).val := Int.natCast_inj.mp (congrFun he i)
  rw [← ZMod.natCast_zmod_val (a i),hi,ZMod.natCast_zmod_val]

lemma liftSolution (e : Coord n d) (q : ℕ) [NeZero q] (x : zeros e q) :
    ∃ b : Fin 2 → ℤ, ∀ l, bil e (liftMod x.val) (liftMod x.val) l = q * b l := by
  have h (l : Fin 2) : (q:ℤ) ∣ bil e (liftMod x.val) (liftMod x.val) l := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [bil,pair,liftMod, apply_ite (Int.cast : ℤ → ZMod q)] using x.property l
  choose b hb using h
  exact ⟨b,hb⟩

lemma quadScale (e : Coord n d) (q : ℕ) (hq : q ≠ 0) (a : Fin n → ℤ) (b : Fin 2 → ℤ)
    (h : ∀ l, bil e a a l = q * b l) :
    quadratic e (fun i => (a i : ℝ)/q) = (fun i => (b i : ℝ)/q) := by
  funext l
  have hc : ((bil e a a l : ℤ) : ℝ) = (q:ℝ) * b l := by exact_mod_cast h l
  have eq : quadratic e (fun i => (a i : ℝ)/q) l = ((bil e a a l : ℤ) : ℝ) / (q:ℝ)^2 := by
    unfold quadratic bil
    rw [Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold pair
    split <;> push_cast <;> ring
  rw [eq,hc]
  have hp : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  field_simp

abbrev Numer (n : ℕ) := (Fin n → ℤ) × (Fin 2 → ℤ)
def pt (m : Numer n) (q : ℕ) : Domain n × Values :=
  ((fun i => (m.1 i : ℝ)/q),(fun i => (m.2 i : ℝ)/q))
abbrev RatSet (M : Set (Domain n × Values)) (Q : ℕ) (δ : ℝ) :=
  {a : Numer n × ℕ | 1 ≤ a.2 ∧ a.2 ≤ Q ∧ Metric.infDist (pt a.1 a.2) M ≤ δ / (a.2:ℝ)}

lemma ratFinite {M : Set (Domain n × Values)} (hb : Bornology.IsBounded M) (hne : M.Nonempty)
    (Q : ℕ) {δ : ℝ} (hδ : δ < 1) : (RatSet M Q δ).Finite := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have cp : 0 ≤ C := (norm_nonneg _).trans (hC _ hne.choose_spec)
  have hfin : (Metric.closedBall (0:Numer n) ((C+1)*Q)).Finite :=
    (isCompact_closedBall _ _).finite (by rw [isDiscrete_iff_discreteTopology]; infer_instance)
  apply (hfin.prod (Set.finite_Iic Q)).subset
  rintro ⟨m,q⟩ ⟨h1,h2,h3⟩
  change 1 ≤ q at h1
  change q ≤ Q at h2
  change Metric.infDist (pt m q) M ≤ δ / (q:ℝ) at h3
  have hq : (1:ℝ) ≤ q := by exact_mod_cast h1
  have hq' : (0:ℝ) < q := by linarith
  obtain ⟨y,hy,hd⟩ := (Metric.infDist_lt_iff hne).mp
    (h3.trans_lt ((div_lt_iff₀ hq').mpr (by linarith : δ < 1 * (q:ℝ))))
  have h : ‖pt m q‖ ≤ C+1 := by
    have h4 := dist_triangle (pt m q) y 0
    rw [dist_zero_right,dist_zero_right] at h4
    linarith [hC y hy]
  refine ⟨?_,h2⟩
  change m ∈ Metric.closedBall (0:Numer n) _
  rw [Metric.mem_closedBall,dist_zero_right]
  have hQ : (q:ℝ) ≤ Q := by exact_mod_cast h2
  apply le_trans _ (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ C+1))
  rw [Prod.norm_def] at h ⊢
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have u := (norm_le_pi_norm (pt m q).1 i).trans (max_le_iff.mp h).1
    simpa [pt,Real.norm_eq_abs,abs_div,abs_of_pos hq',div_le_iff₀ hq',Int.norm_eq_abs] using u
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have u := (norm_le_pi_norm (pt m q).2 i).trans (max_le_iff.mp h).2
    simpa [pt,Real.norm_eq_abs,abs_div,abs_of_pos hq',div_le_iff₀ hq',Int.norm_eq_abs] using u

def piece (e : Coord n d) := graph (Metric.ball 0 2) (quadratic e)

lemma pieceBound (e : Coord n d) : Bornology.IsBounded (piece e) := by
  have hc : Continuous (fun x => (x,quadratic e x)) :=
    continuous_id.prodMk (smooth e).continuous
  refine ((isCompact_closedBall (0:Domain n) 2).image hc).isBounded.subset ?_
  rintro ⟨x,y⟩ ⟨hx,he⟩
  change y = quadratic e x at he
  exact ⟨x,Metric.ball_subset_closedBall hx,Prod.ext rfl he.symm⟩

lemma atPrime (e : Coord n d) (Q q : ℕ) {δ : ℝ} (hδ : 0 < δ) (h : q ≤ Q)
    (hq : 2 < q) (x : zeros e q) :
    ∃ b, ((liftMod x.val,b),q) ∈ RatSet (piece e) Q δ := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨b,hb⟩ := liftSolution e q x
  refine ⟨b,?_,h,?_⟩
  · change 1 ≤ q
    omega
  have hm : pt (liftMod x.val,b) q ∈ piece e := by
    refine ⟨?_,(quadScale e q (by omega) _ _ hb).symm⟩
    rw [Metric.mem_ball,dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr ?_)
      (by norm_num)
    intro i
    have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    simp only [pt,liftMod,Int.cast_natCast,Real.norm_eq_abs,abs_div,Nat.abs_cast]
    rw [div_le_iff₀ hp,one_mul]
    exact_mod_cast (ZMod.val_lt (x.val i)).le
  change Metric.infDist (pt (liftMod x.val,b) q) (piece e) ≤ δ / q
  rw [Metric.infDist_zero_of_mem hm]
  positivity

lemma lowerCount (e : Coord n d) (Q : ℕ) (P : Finset ℕ)
    (hp : ∀ q ∈ P, q.Prime ∧ 2 < q ∧ q ≤ Q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∑ q ∈ P, q^(2+d*2) ≤ 3 * rationalCount (piece e) Q δ := by
  classical
  have hn : (piece e).Nonempty := ⟨(0,quadratic e 0),Metric.mem_ball_self (by norm_num),rfl⟩
  let : Finite (RatSet (piece e) Q δ) := (ratFinite (pieceBound e) hn Q hδ').to_subtype
  have ex (q : P) (x : zeros e q.val) :=
    atPrime e Q q.val hδ (hp q q.property).2.2 (hp q q.property).2.1 x
  choose b hb using ex
  let F : (Σ q : P, zeros e q.val) → RatSet (piece e) Q δ :=
    fun x => ⟨((liftMod x.2.val,b x.1 x.2),x.1.val),hb _ _⟩
  have hi : Function.Injective F := by
    rintro ⟨q,x⟩ ⟨r,y⟩ hh
    have eq : q = r := Subtype.ext (congrArg (fun z => z.val.2) hh)
    subst r
    have hq := (hp q q.property).2.1
    let : NeZero q.val := ⟨by omega⟩
    have eq' : x = y := Subtype.ext (liftMod_inj q.val (congrArg (fun z => z.val.1.1) hh))
    subst y
    rfl
  let : ∀ q : P, Finite (zeros e q.val) := by
    intro q
    let : Fact q.val.Prime := ⟨(hp q q.property).1⟩
    unfold zeros
    infer_instance
  have hu := Nat.card_le_card_of_injective F hi
  rw [Nat.card_sigma] at hu
  apply le_trans _ (Nat.mul_le_mul_left 3 hu)
  rw [Finset.mul_sum, ← Finset.sum_attach]
  apply Finset.sum_le_sum
  intro q _
  let : Fact q.val.Prime := ⟨(hp q q.property).1⟩
  exact modCount e q (hp q q.property).2.1

lemma manyPrimes (v : ℝ) (hv : 0 < v) (hv' : v < 1) :
    ∀ᶠ Q : ℕ in atTop, ∃ P : Finset ℕ, (Q:ℝ)^v ≤ P.card ∧
      ∀ q ∈ P, q.Prime ∧ 2 < q ∧ q ≤ Q ∧ (Q:ℝ)^v ≤ q := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := ht.eventually ((isLittleO_log_rpow_atTop (show 0 < 1-v by linarith)).bound
    (show 0 < Real.log 2 / 8 by positivity))
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun n => by simp) ht
  have hl' := ht'.eventually ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).bound (show 0 < Real.log 2 / 4 by positivity))
  filter_upwards [hl,hl', ht.eventually (eventually_gt_atTop 1),
    ht.eventually ((tendsto_rpow_atTop hv).eventually (eventually_gt_atTop 2))] with Q h h' hQ hu
  change 1 < (Q:ℝ) at hQ
  change (2:ℝ) < (Q:ℝ)^v at hu
  have hq : (0:ℝ) < Q := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos (Real.log_pos hQ),
    abs_of_pos (Real.rpow_pos_of_pos hq (1-v))] at h
  simp only [Real.rpow_one,Real.norm_eq_abs, abs_of_pos (show 0 < (Q:ℝ)+1 by positivity),
    abs_of_pos (Real.log_pos (show 1 < (Q:ℝ)+1 by linarith))] at h'
  have hπ : 3 * (Q:ℝ)^v ≤ Q.primeCounting := by
    apply le_trans _ (Chebyshev.pi_ge Q)
    rw [le_div_iff₀ (Real.log_pos hQ)]
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * (Q:ℝ)^v by positivity)
    rw [show 3 * (Q:ℝ)^v * (Real.log 2 / 8 * (Q:ℝ)^(1-v)) = 3 * Real.log 2 / 8 * Q by
      rw [show 3 * (Q:ℝ)^v * (Real.log 2 / 8 * (Q:ℝ)^(1-v)) = (3 * Real.log 2 / 8) * ((Q:ℝ)^v * (Q:ℝ)^(1-v)) by ring,
        ← Real.rpow_add hq,show v+(1-v) = 1 by ring,Real.rpow_one]] at hh
    nlinarith
  let P := Q.primesLE.filter (fun q : ℕ => (Q:ℝ)^v ≤ q)
  refine ⟨P,?_,?_⟩
  · have hc : Q.primesLE ⊆ P ∪ Finset.range (⌊(Q:ℝ)^v⌋₊+1) := by
      intro q hq'
      by_cases hl : (Q:ℝ)^v ≤ q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq',hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_ge hl))))
    have hp := (Finset.card_le_card hc).trans (Finset.card_union_le _ _)
    rw [Nat.primesLE_card_eq_primeCounting, Finset.card_range] at hp
    have ha : (Q.primeCounting:ℝ) ≤ (P.card:ℝ) + (⌊(Q:ℝ)^v⌋₊ + 1 : ℝ) := by exact_mod_cast hp
    linarith [Nat.floor_le (show 0 ≤ (Q:ℝ)^v by positivity)]
  · intro q hq'
    obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hq'
    obtain ⟨hl,ha⟩ := Nat.mem_primesLE.mp hm
    exact ⟨ha,by exact_mod_cast hu.trans_le hb,hl,hb⟩

lemma countPow (e : Coord n d) (Q : ℕ) (P : Finset ℕ) {X : ℝ} (hx : 0 ≤ X)
    (hc : X ≤ P.card)
    (hp : ∀ q ∈ P, q.Prime ∧ 2 < q ∧ q ≤ Q ∧ X ≤ q)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    X^(2+d*2+1) ≤ 3 * (rationalCount (piece e) Q δ : ℝ) := by
  have h := lowerCount e Q P (fun q hq => ⟨(hp q hq).1,(hp q hq).2.1,
    (hp q hq).2.2.1⟩) hδ hδ'
  calc
    _ = X * X^(2+d*2) := pow_succ' _ _
    _ ≤ P.card * X^(2+d*2) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ∑ _q ∈ P, X^(2+d*2) := by simp
    _ ≤ ∑ q ∈ P, (q:ℝ)^(2+d*2) := Finset.sum_le_sum fun q hq =>
      pow_le_pow_left₀ hx (hp q hq).2.2.2 _
    _ ≤ _ := by exact_mod_cast h

lemma sharpness (hn : n = 4 + 2*d) {b : ℝ} (hb : AdmissibleExponent n b) : b ≤ 2 := by
  by_contra! h
  let e : Coord n d := Fintype.equivOfCardEq (by simp [Idx,hn]; omega)
  obtain ⟨C,hC,hbnd⟩ := hb Set.univ (Metric.ball 0 2) (quadratic e) isOpen_univ
    Metric.isOpen_ball ⟨0,Metric.mem_ball_self (by norm_num)⟩
    (isCompact_closedBall _ _ |>.of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
    (Set.subset_univ _) (smooth e).contDiffOn (fun x _ => nonsingular e x)
  let k : ℕ := 2+d*2+1
  let t : ℝ := n+1-b
  have hk : 0 < (k:ℝ) := by unfold k; positivity
  have ht : t < k := by
    unfold k t
    rw [hn]
    push_cast
    linarith
  obtain ⟨v,hv,hv'⟩ := exists_between (show max 0 (t / k) < 1 from
    max_lt (by norm_num) ((div_lt_iff₀ hk).mpr (by simpa using ht)))
  obtain ⟨hv0,hvt⟩ := max_lt_iff.mp hv
  have he : 0 < v * k - t := sub_pos.mpr ((div_lt_iff₀ hk).mp hvt)
  have hg : ∀ᶠ Q : ℕ in atTop, 3 * C < (Q:ℝ)^(v*k-t) :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop he).eventually (eventually_gt_atTop _))
  obtain ⟨Q,hQ,hl,P,hP,hP'⟩ := ((eventually_ge_atTop 1).and
    (hg.and (manyPrimes v hv0 hv'))).exists
  have hq : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hu : (Q:ℝ)^(v*k) ≤ 3 * (C * (0^2 * (Q:ℝ)^(n+1) + (Q:ℝ)^t)) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (show Tendsto (fun δ : ℝ => 3 * (C * (δ^2 * (Q:ℝ)^(n+1) + (Q:ℝ)^t)))
        (𝓝[>] 0) _ from (by fun_prop : Continuous (fun δ : ℝ =>
          3 * (C * (δ^2 * (Q:ℝ)^(n+1) + (Q:ℝ)^t)))).continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1/4 by norm_num))]
      with δ hp hu'
    change (0:ℝ) < δ at hp
    change δ < (1:ℝ)/4 at hu'
    rw [Real.rpow_mul_natCast hq.le]
    exact (countPow e Q P (by positivity) hP hP' hp (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hbnd Q δ hQ hp hu') (by norm_num))
  rw [Real.rpow_sub hq] at hl
  have hl' := (lt_div_iff₀ (Real.rpow_pos_of_pos hq t)).mp hl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add] at hu
  linarith

/- A product of two Fejér kernels converts a weighted frequency estimate
into a count for fixed q. The graph neighborhood and the finitely many
small denominators are handled before summing in q. -/
abbrev Freq := ℤ × ℤ
open scoped ComplexConjugate
def char (x : ℝ) := Complex.exp ((x:ℂ) * (2 * (Real.pi:ℂ) * Complex.I))
def phase (k : Freq) (y : Values) := char (k.1 * y 0 + k.2 * y 1)
def box (J : ℕ) : Finset Freq :=
  (Finset.Ico (0:ℤ) J) ×ˢ (Finset.Ico (0:ℤ) J)
def band (q : ℕ) : Finset Freq :=
  (Finset.Icc (-(q:ℤ)) q) ×ˢ (Finset.Icc (-(q:ℤ)) q)

lemma cardBox (J : ℕ) : (box J).card = J^2 := by
  simp [box,Int.card_Ico,sq]

lemma phase_sub (k j : Freq) (y : Values) :
    phase (k-j) y = phase k y * conj (phase j y) := by
  simp only [phase, char, Prod.fst_sub, Prod.snd_sub, Int.cast_sub,Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sub, ← Complex.exp_conj,map_mul,map_add,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, ← Complex.exp_add]
  congr 1
  ring

lemma phase_pos (y : Values) (b : Fin 2 → ℤ) (J : ℕ) {r : ℝ}
    (_hr : 0 ≤ r) (hy : ∀ i, |y i - b i| ≤ r)
    (hJ : J = 1 ∨ (J:ℝ)*r ≤ 1/16) (k : Freq) (hk : k ∈ box J) :
    Real.cos 1 ≤ (phase k y).re := by
  simp only [box,Finset.mem_product,Finset.mem_Ico] at hk
  rcases hJ with rfl|hJ
  · have h1 : k.1 = 0 := by omega
    have h2 : k.2 = 0 := by omega
    simpa [phase,char,h1,h2] using Real.cos_le_one 1
  let t := k.1 * (y 0 - b 0) + k.2 * (y 1 - b 1)
  have eq : phase k y = Complex.exp ((↑(t * (2*Real.pi)):ℂ) * Complex.I) := by
    rw [← mul_one (Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I (k.1*b 0 + k.2*b 1),
      ← Complex.exp_add]
    unfold phase char t
    congr 1
    push_cast
    ring
  rw [eq,Complex.exp_ofReal_mul_I_re,← Real.cos_abs (t * (2 * Real.pi))]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three])
  have ha (u : ℤ) (hu : 0 ≤ u ∧ u < (J:ℤ)) (i : Fin 2) :
      |u * (y i - b i)| ≤ (J:ℝ)*r := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (u:ℝ) by exact_mod_cast hu.1)]
    exact mul_le_mul (by exact_mod_cast hu.2.le) (hy i) (abs_nonneg _) (by positivity)
  have ht : |t| ≤ 1/8 := (abs_add_le _ _).trans
    ((add_le_add (ha _ hk.1 0) (ha _ hk.2 1)).trans (by linarith))
  rw [abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
  nlinarith [Real.pi_lt_four,abs_nonneg t]

def kernel (J : ℕ) (y : Values) := ‖∑ k ∈ box J, phase k y‖^2

lemma kernel_lower (y : Values) (b : Fin 2 → ℤ) (J : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hy : ∀ i, |y i - b i| ≤ r)
    (hJ : J = 1 ∨ (J:ℝ)*r ≤ 1/16) :
    ((J:ℝ)^2 * Real.cos 1)^2 ≤ kernel J y := by
  apply pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) Real.cos_one_pos.le)
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have h := Finset.sum_le_sum (phase_pos y b J hr hy hJ)
  simpa [cardBox] using h

lemma kernel_expansion (J : ℕ) (y : Values) :
    kernel J y = ∑ j ∈ box J, ∑ k ∈ box J, (phase (k-j) y).re := by
  rw [kernel,Complex.sq_norm]
  have h := congrArg Complex.re (Complex.mul_conj (∑ k ∈ box J, phase k y))
  simpa only [map_sum, Finset.mul_sum,Finset.sum_mul, Complex.re_sum,phase_sub,Complex.ofReal_re]
    using h.symm

variable {ι : Type}
def fourier (s : Finset ι) (w : ι → ℝ) (Y : ι → Values) (k : Freq) :=
  ∑ i ∈ s, (w i : ℂ) * phase k (Y i)

lemma band_cover (J q : ℕ) (hq : J ≤ q) (j : Freq) (hj : j ∈ box J)
    (S : Freq → ℂ) :
    ∑ k ∈ box J, (S (k-j)).re ≤ ∑ k ∈ band q, ‖S k‖ := by
  have h : (box J).image (fun k => k-j) ⊆ band q := by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    simp only [box,band,Finset.mem_Ico,Finset.mem_product,Finset.mem_Icc,Prod.fst_sub,
      Prod.snd_sub] at hj hk ⊢
    omega
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => norm_nonneg (S i)))
  rw [Finset.sum_image (by exact fun _ _ _ _ => sub_left_inj.mp)]
  exact Finset.sum_le_sum fun i _ => Complex.re_le_norm _

lemma majorant (J q : ℕ) (hq : J ≤ q) (s : Finset ι) (w : ι → ℝ) (Y : ι → Values) :
    ∑ i ∈ s, w i * kernel J (Y i) ≤
      (J:ℝ)^2 * ∑ k ∈ band q, ‖fourier s w Y k‖ := by
  conv_lhs => simp only [kernel_expansion,Finset.mul_sum]
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (fun j hj => band_cover J q hq j hj (fourier s w Y))
  simp only [Finset.sum_const,cardBox,nsmul_eq_mul,Nat.cast_pow] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_comm]
  simp [fourier,Complex.re_sum]

lemma chooseJ (q : ℕ) (hq : 1 ≤ q) (r : ℝ) (hr : 0 < r) :
    ∃ J : ℕ, 0 < J ∧ J ≤ q ∧ (J = 1 ∨ (J:ℝ)*r ≤ 1/16) ∧
      (q:ℝ) ≤ J * (1 + 32*r*q) := by
  let m := ⌊1/(16*r)⌋₊
  let J := min q (max 1 m)
  have hj : 0 < J := lt_min (by omega) (lt_of_lt_of_le (by decide) (le_max_left _ _))
  refine ⟨J,hj,min_le_left _ _,?_,?_⟩
  · by_cases hm : 1 ≤ m
    · right
      have h : (J:ℝ) ≤ 1/(16*r) :=
        (Nat.cast_le.mpr ((min_le_right q (max 1 m)).trans (max_eq_right hm).le)).trans
          (Nat.floor_le (by positivity))
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    · left
      unfold J
      omega
  · by_cases h : q ≤ max 1 m
    · simp only [J,min_eq_left h]
      nlinarith [show 0 ≤ 32*r*(q:ℝ)^2 by positivity]
    · have h1 := Nat.lt_floor_add_one (1/(16*r))
      have h2 : (m:ℝ)+1 ≤ 2*J := by exact_mod_cast (show m+1 ≤ 2*J by unfold J; omega)
      have h3 := (div_lt_iff₀ (by positivity : 0 < 16*r)).mp (h1.trans_le h2)
      nlinarith [mul_le_mul_of_nonneg_right h3.le (Nat.cast_nonneg (α:=ℝ) q)]

lemma kernel_count (q : ℕ) (hq : 1 ≤ q) {r : ℝ} (hr : 0 < r)
    (s t : Finset ι) (hs : t ⊆ s) (Y : ι → Values) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ t, 1 ≤ w i)
    (hy : ∀ i ∈ t, ∃ b : Fin 2 → ℤ, ∀ u, |Y i u - b u| ≤ r)
    {A : ℝ} (ha : ∑ k ∈ band q, ‖fourier s w Y k‖ ≤ A) :
    (t.card:ℝ) * (Real.cos 1)^2 * q^2 ≤ (1 + 32*r*q)^2 * A := by
  obtain ⟨J,hj,hq',hg,hb⟩ := chooseJ q hq r hr
  have h1 : (t.card:ℝ) * ((J:ℝ)^2 * Real.cos 1)^2 ≤
      (J:ℝ)^2 * A := by
    apply le_trans _ ((majorant J q hq' s w Y).trans (mul_le_mul_of_nonneg_left ha (by positivity)))
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun i h _ => mul_nonneg (hw i h) (sq_nonneg ‖∑ k ∈ box J, phase k (Y i)‖)))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨b,hb'⟩ := hy i hi
    exact (kernel_lower _ b _ hr.le hb' hg).trans
      (le_mul_of_one_le_left (sq_nonneg _) (ht i hi))
  have h2 : (t.card:ℝ) * (Real.cos 1)^2 * J^2 ≤ A := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<(J:ℝ)^2)
    linarith only [h1]
  calc
    _ ≤ (t.card:ℝ) * Real.cos 1 ^ 2 * ((J:ℝ) * (1 + 32*r*q))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    _ = (1 + 32*r*q)^2 * ((t.card:ℝ) * (Real.cos 1)^2 * J^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

def gphase (f : Domain n → Values) (q : ℕ) (a : Fin n → ℤ) : Values :=
  fun i => q * f (fun j => (a j : ℝ)/q) i

def WeylCover (f : Domain n → Values) (K : Set (Domain n)) (q : ℕ) (C : ℝ) : Prop :=
  ∃ (s : Finset (Fin n → ℤ)) (w : (Fin n → ℤ) → ℝ),
   (∀ a ∈ s, 0 ≤ w a) ∧
   (∀ a : Fin n → ℤ, (fun j => (a j : ℝ)/q) ∈ K → a ∈ s ∧ 1 ≤ w a) ∧
   ∑ k ∈ band q, ‖fourier s w (gphase f q) k‖ ≤ C * (q:ℝ)^n

lemma convert_bound {q : ℕ} (hq : 1 ≤ q) (hn : 2 ≤ n) {D L δ C : ℝ}
    (hL : 1 ≤ L) (hδ : 0 < δ) (hc : 0 < C)
    (h : D * (Real.cos 1)^2 * q^2 ≤ (1 + 32*(L*δ)*q)^2 * (C * (q:ℝ)^n)) :
    D ≤ (2048 * L^2 * C / (Real.cos 1)^2) *
      (δ^2 * (q:ℝ)^n + (q:ℝ)^(n-2)) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have h1 : (1+32*(L*δ)*q)^2 ≤ 2048 * L^2 * (δ^2*q^2+1) := by
    nlinarith only [sq_nonneg (1-32*L*δ*(q:ℝ)), show 1 ≤ L^2 by nlinarith]
  have h2 : (q:ℝ)^n = (q:ℝ)^(n-2) * (q:ℝ)^2 :=
    by rw [← pow_add,Nat.sub_add_cancel hn]
  apply le_of_mul_le_mul_right _ (show 0 < (Real.cos 1)^2*(q:ℝ)^2 from
    mul_pos (pow_pos Real.cos_one_pos _) (by positivity))
  rw [← mul_assoc D]
  apply le_trans h
  apply le_trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  have hcos := Real.cos_one_pos.ne'
  rw [h2]
  field_simp
  exact le_of_eq (by ring)

lemma graph_control {U X : Set (Domain n)} {f : Domain n → Values}
    (ho : IsOpen U) (hn : X.Nonempty) (hc : IsCompact (closure X))
    (hs : closure X ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ (K : Set (Domain n)) (L : ℝ), IsCompact K ∧ K ⊆ U ∧ 1 ≤ L ∧
      ∀ᶠ q : ℕ in atTop, ∀ (a : Fin n → ℤ) (b : Fin 2 → ℤ) (δ : ℝ), 0 < δ → δ < 1/4 →
      Metric.infDist (pt (a,b) q) (graph X f) ≤ δ / q →
      (fun j => (a j : ℝ)/q) ∈ K ∧ ∀ i, |gphase f q a i - b i| ≤ L * δ := by
  obtain ⟨r,hr,hk⟩ := hc.exists_cthickening_subset_open ho hs
  let K := Metric.cthickening r (closure X)
  have hK : IsCompact K := hc.cthickening
  have hloc : LocallyLipschitzOn K f := by
    intro x hx
    have h1 : ContDiffAt ℝ 1 f x :=
      (hf.contDiffAt (ho.mem_nhds (hk hx))).of_le (by simp)
    obtain ⟨C,t,ht,h⟩ := h1.exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,h⟩
  obtain ⟨C,hC⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨K, 2*(C+1:ℝ), hK, hk, by linarith [C.coe_nonneg],?_⟩
  have hu : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hu.eventually (eventually_gt_atTop (1/r))] with q hq
  change 1/r < (q:ℝ) at hq
  have hqp : (0:ℝ)<q := (by positivity : (0:ℝ)<1/r).trans hq
  intro a b δ hd hd' he
  have hg : (graph X f).Nonempty := ⟨(hn.choose,f hn.choose),hn.choose_spec,rfl⟩
  obtain ⟨⟨y,z⟩,⟨hy,hz⟩,ha⟩ := (Metric.infDist_lt_iff hg).mp
    (he.trans_lt (div_lt_div_of_pos_right (by linarith : δ < 2*δ) hqp))
  change z = f y at hz
  subst z
  rw [Prod.dist_eq] at ha
  obtain ⟨hx, hb⟩ := max_lt_iff.mp ha
  have hyK : y ∈ K := Metric.mem_cthickening_of_dist_le y y r (closure X)
    (subset_closure hy) (by simpa using hr.le)
  have hxK : (pt (a,b) q).1 ∈ K := Metric.mem_cthickening_of_dist_le _ y _ _
    (subset_closure hy) (hx.le.trans ((div_le_iff₀ hqp).mpr (by linarith [(div_lt_iff₀ hr).mp hq])))
  refine ⟨hxK,fun i => ?_⟩
  have hdist := (dist_triangle (f (pt (a,b) q).1) (f y) (pt (a,b) q).2).trans
    (add_le_add ((hC.dist_le_mul _ hxK _ hyK).trans
      (mul_le_mul_of_nonneg_left hx.le C.coe_nonneg)) (le_trans (le_of_eq (dist_comm _ _)) hb.le))
  have h := (dist_le_pi_dist (f (pt (a,b) q).1) (pt (a,b) q).2 i).trans hdist
  rw [Real.dist_eq] at h
  change |q * f (pt (a,b) q).1 i - b i| ≤ _
  rw [show (q:ℝ) * f (pt (a,b) q).1 i - b i =
    q * (f (pt (a,b) q).1 i - (pt (a,b) q).2 i) by simp [pt,mul_sub]; field_simp,
    abs_mul, abs_of_pos hqp]
  apply (mul_le_mul_of_nonneg_left h hqp.le).trans
  field_simp
  exact le_of_eq (by ring)

lemma vertical_limit (L : ℝ) (hL : 1 ≤ L) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : Finset (Numer n)) (Y : (Fin n → ℤ) → Values),
      (∀ m ∈ t, ∀ i, |Y m.1 i - m.2 i| ≤ L) →
      (t.card:ℝ) ≤ B * (t.image Prod.fst).card := by
  classical
  let B := Metric.closedBall (0:Fin 2 → ℤ) (L+1)
  have hf : B.Finite := (isCompact_closedBall _ _).finite
    (by rw [isDiscrete_iff_discreteTopology]; infer_instance)
  refine ⟨(hf.toFinset.card:ℝ)+1,by positivity,?_⟩
  intro t Y ht
  let F : Numer n → (Fin 2 → ℤ) × (Fin n → ℤ) :=
    fun m => (fun i => m.2 i - ⌊Y m.1 i⌋,m.1)
  have inj : Function.Injective F := by
    rintro ⟨a,b⟩ ⟨u,v⟩ h
    have he : a = u := congrArg Prod.snd h
    subst u
    refine Prod.ext rfl ?_
    funext i
    exact sub_left_inj.mp (congrFun (congrArg Prod.fst h) i)
  have hm : Set.MapsTo F (↑t : Set (Numer n))
      (↑(hf.toFinset ×ˢ t.image Prod.fst)) := by
    intro m h
    refine Finset.mem_product.mpr ⟨hf.mem_toFinset.mpr ?_, Finset.mem_image_of_mem Prod.fst h⟩
    change (F m).1 ∈ Metric.closedBall _ _
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ L+1)).mpr
    intro i
    simp only [Int.norm_eq_abs, F,Int.cast_sub]
    have hu := abs_le.mp (ht m h i)
    exact abs_le.mpr ⟨by linarith [Int.floor_le (Y m.1 i)],by linarith [Int.lt_floor_add_one (Y m.1 i)]⟩
  have hc := Finset.card_le_card_of_injOn F hm inj.injOn
  rw [Finset.card_product] at hc
  apply le_trans (show (t.card:ℝ) ≤ (hf.toFinset.card:ℝ) * (t.image Prod.fst).card by exact_mod_cast hc)
  gcongr
  linarith

lemma atDenom (hn : 2 ≤ n) (q : ℕ) (hq : 1 ≤ q)
    {K : Set (Domain n)} {f : Domain n → Values} {C L B δ : ℝ}
    (hc : 0 < C) (hl : 1 ≤ L) (hb : 0 < B) (hd : 0 < δ) (hd' : δ < 1/4)
    (hcov : WeylCover f K q C) (t : Finset (Numer n))
    (hv : ∀ (s : Finset (Numer n)) (Y : (Fin n → ℤ) → Values),
      (∀ m ∈ s, ∀ i, |Y m.1 i - m.2 i| ≤ L) →
      (s.card:ℝ) ≤ B * (s.image Prod.fst).card)
    (ht : ∀ m ∈ t, (fun j => (m.1 j : ℝ)/q) ∈ K ∧
      ∀ i, |gphase f q m.1 i - m.2 i| ≤ L * δ) :
    (t.card:ℝ) ≤ B * (2048 * L^2 * C / (Real.cos 1)^2) *
      (δ^2 * (q:ℝ)^n + (q:ℝ)^(n-2)) := by
  obtain ⟨s,w,hw,ha,hs⟩ := hcov
  have hl' : 0 < L := by linarith
  rw [mul_assoc B]
  apply le_trans (hv t (gphase f q) (fun m hm i =>
    ((ht m hm).2 i).trans (mul_le_of_le_one_right hl'.le (by linarith))))
  apply mul_le_mul_of_nonneg_left _ hb.le
  apply convert_bound hq hn hl hd hc
  have h1 : ∀ a ∈ t.image Prod.fst, a ∈ s ∧ 1 ≤ w a := by
    intro a h
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
    exact ha _ (ht m hm).1
  apply kernel_count q hq (mul_pos hl' hd) s _ (fun a h => (h1 a h).1)
    (gphase f q) w hw (fun a h => (h1 a h).2) _ hs
  intro a h
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
  exact ⟨m.2,(ht m hm).2⟩

lemma sum_denoms (hn : 2 ≤ n) {M : Set (Domain n × Values)}
    (hb : Bornology.IsBounded M) (hne : M.Nonempty)
    {D : ℝ} (hd : 0 < D)
    (h : ∀ᶠ q : ℕ in atTop, 1 ≤ q → ∀ (δ : ℝ), 0 < δ → δ < 1/4 →
       ∀ t : Finset (Numer n), (∀ m ∈ t, Metric.infDist (pt m q) M ≤ δ / q) →
       (t.card:ℝ) ≤ D * (δ^2 * (q:ℝ)^n + (q:ℝ)^(n-2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) (δ : ℝ), 1 ≤ Q → 0 < δ → δ < 1/4 →
      (rationalCount M Q δ : ℝ) ≤ C * (δ^2 * (Q:ℝ)^(n+1) + Real.rpow Q (n+1-(2:ℝ))) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let A := (ratFinite hb hne N (by norm_num : (1:ℝ)/4 < 1)).toFinset
  let C : ℝ := D + A.card
  refine ⟨C,by unfold C; positivity,?_⟩
  intro Q δ hQ hδ hδ'
  let hf : (RatSet M Q δ).Finite := ratFinite hb hne Q (show δ < 1 by linarith)
  let S := hf.toFinset
  let Z := δ^2 * (Q:ℝ)^n + (Q:ℝ)^(n-2)
  have hz : 1 ≤ Z := by
    apply le_add_of_nonneg_of_le (by positivity)
    exact one_le_pow₀ (by exact_mod_cast hQ : (1:ℝ) ≤ Q)
  have count (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      ∑ x ∈ S with x.2 = q, (1:ℝ) ≤ C * Z := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hq
    let T := S.filter (fun x => x.2 = q)
    have ht (x : Numer n × ℕ) (hx : x ∈ T) :
        x.2 = q ∧ Metric.infDist (pt x.1 x.2) M ≤ δ / (x.2:ℝ) :=
      ⟨(Finset.mem_filter.mp hx).2, (hf.mem_toFinset.mp (Finset.mem_filter.mp hx).1).2.2⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    change (T.card:ℝ) ≤ _
    by_cases hq' : N ≤ q
    · have he : Set.InjOn Prod.fst (T : Set (Numer n × ℕ)) := by
        intro x hx y hy hxy
        exact Prod.ext hxy ((ht x hx).1.trans (ht y hy).1.symm)
      rw [← Finset.card_image_of_injOn he]
      apply le_trans (hN q hq' h1 δ hδ hδ' _ ?_)
      · unfold C Z
        gcongr; linarith
      · intro m hm
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
        rw [← (ht x hx).1]
        exact (ht x hx).2
    · have hsub : T ⊆ A := by
        intro x hx
        obtain ⟨he,hdist⟩ := ht x hx
        apply (Set.Finite.mem_toFinset _).mpr
        exact ⟨by omega,by omega,hdist.trans (div_le_div_of_nonneg_right hδ'.le (by positivity))⟩
      have hcard := Finset.card_le_card hsub
      have hC : (T.card:ℝ) ≤ C := by unfold C; linarith [show (T.card:ℝ) ≤ A.card by exact_mod_cast hcard]
      exact hC.trans (le_mul_of_one_le_right (by unfold C; positivity) hz)
  have he : ∀ x ∈ S, x.2 ∈ Finset.Icc 1 Q := by
    intro x hx
    have h0 := hf.mem_toFinset.mp hx
    exact Finset.mem_Icc.mpr ⟨h0.1,h0.2.1⟩
  have hsum := Finset.sum_le_sum count
  rw [Finset.sum_fiberwise_of_maps_to he (fun _ => (1:ℝ))] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at hsum
  have hc : rationalCount M Q δ = S.card := by
    change Nat.card (RatSet M Q δ) = hf.toFinset.card
    exact Set.ncard_eq_toFinset_card _ hf
  rw [hc]
  apply le_trans hsum
  have hr : (n:ℝ)+1-2 = ((n-2+1 : ℕ):ℝ) := by rw [Nat.cast_add,Nat.cast_sub hn]; push_cast;ring
  rw [hr]
  change _ ≤ C * (δ^2 * (Q:ℝ)^(n+1) + (Q:ℝ)^((n-2+1 : ℕ):ℝ))
  rw [Real.rpow_natCast,pow_succ,pow_succ]
  unfold Z
  exact le_of_eq (by ring)

def Estimate (n : ℕ) : Prop :=
  ∀ (U K : Set (Domain n)) (f : Domain n → Values),
    IsOpen U → IsCompact K → K ⊆ U → ContDiffOn ℝ ∞ f U →
    (∀ x ∈ U, ∀ t : Values, (∑ i : Fin 2, (t i)^2) = 1 → (hessian f x t).det ≠ 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, WeylCover f K q C

lemma admiss (hn : 2 ≤ n) (hw : Estimate n) : AdmissibleExponent n 2 := by
  intro U X f hu _ hx hc hs hf ht
  have hb : Bornology.IsBounded (graph X f) := by
    have hcont : ContinuousOn (fun x => (x,f x)) (closure X) :=
      continuousOn_id.prodMk (hf.continuousOn.mono hs)
    refine (hc.image_of_continuousOn hcont).isBounded.subset ?_
    rintro ⟨x,y⟩ ⟨h1,h2⟩
    exact ⟨x,subset_closure h1,Prod.ext rfl h2.symm⟩
  have hne : (graph X f).Nonempty := ⟨(hx.choose,f hx.choose),hx.choose_spec,rfl⟩
  obtain ⟨K,L,hk,hs',hl,hg⟩ := graph_control hu hx hc hs hf
  obtain ⟨C,hC,hbound⟩ := hw U K f hu hk hs' hf ht
  obtain ⟨B,hB,hv⟩ := vertical_limit (n:=n) L hl
  have hl' : 0 < L := by linarith
  have hcos := Real.cos_one_pos
  apply sum_denoms hn hb hne
    (D:=B * (2048 * L^2 * C / (Real.cos 1)^2)) (by positivity)
  filter_upwards [hg,hbound] with q hq hQ
  intro h1 δ hd hd' t h
  exact atDenom hn q h1 hC hl hB hd hd' hQ t hv
    (fun m hm => hq m.1 m.2 δ hd hd' (h m hm))

lemma conclusion (N : ℕ) (hest : ∀ n, N ≤ n → Even n → Estimate n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      IsLUB {e : ℝ | AdmissibleExponent n e} (2 : ℝ) := by
  refine ⟨max N 4,?_⟩
  intro n hn he
  refine IsGreatest.isLUB ⟨admiss (by omega) (hest n (by omega) he), ?_⟩
  intro b hb
  obtain ⟨d, hd⟩ := he
  exact sharpness (d:=d-2) (by omega) hb
variable {n : ℕ}

abbrev TestSpace (n : ℕ) := Domain n →ₗ[ℝ] ℝ
abbrev Mean (n : ℕ) := (Domain n → ℝ) →ₗ[ℝ] ℝ

/- Inverse estimate. Average by independent lattice character tests. The
Fejér weights detect points near integer vectors. If every candidate
frequency fails, successive symmetrized translations annihilate every
term in a sum whose real part must be positive. -/
def wave (u : TestSpace n) (x : Domain n) := Real.cos (2 * Real.pi * u x)
def weightShift (v : Domain n) : (Domain n → ℝ) →ₗ[ℝ] (Domain n → ℝ) where
  toFun f := fun x => (2 * f x + f (x+v) + f (x-v))/4
  map_add' f g := by ext; simp; ring
  map_smul' a f := by ext; simp; ring

lemma wave_shift (v : Domain n) (u : TestSpace n) :
    weightShift v (wave u) = ((1+wave u v)/2) • wave u := by
  ext x
  simp [wave,weightShift,mul_add,mul_sub,Real.cos_add,Real.cos_sub]
  ring

lemma averaging {ι : Type} (p : Domain n → ℝ) (p0 : p 0 = 0)
    (pa : ∀ x y, p (x+y) ≤ p x + p y) (pn : ∀ x, p (-x) = p x)
    {r : ℝ} (hr : 0 ≤ r) (I : Finset ι) (z : ι → TestSpace n)
    (hz : ∀ i ∈ I, ∃ v, p v ≤ r ∧ z i v = 1/2) :
    ∃ P : Mean n, P 1 = 1 ∧
      (∀ f, (∀ x, p x ≤ I.card * r → 0 ≤ f x) → 0 ≤ P f) ∧
      (∀ u, 0 ≤ P (wave u)) ∧ (∀ i ∈ I, P (wave (z i)) = 0) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.proj (R:=ℝ) (φ:=fun _ : Domain n => ℝ) 0, rfl, ?_, ?_, by simp⟩
    · intro f hf
      exact hf 0 (by simp [p0])
    · intro u
      change 0 ≤ wave u 0
      simp [wave]
  | @insert i s hn ih =>
    obtain ⟨P,hP,hpos,hcos,hw⟩ := ih (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    obtain ⟨v,hv,hz'⟩ := hz i (Finset.mem_insert_self _ _)
    refine ⟨P.comp (weightShift v),?_,?_,?_,?_⟩
    · rw [LinearMap.comp_apply,show weightShift v 1 = 1 by ext; simp [weightShift];norm_num]
      exact hP
    · intro f hf
      apply hpos
      intro x hx
      rw [Finset.card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one] at hf
      have h0 := hf x (by linarith)
      have h1 := hf (x+v) (by linarith [pa x v])
      have h2 := hf (x-v) (by rw [sub_eq_add_neg];linarith [pa x (-v),pn v])
      change 0 ≤ (2*f x+f (x+v)+f (x-v))/4
      positivity
    · intro u
      rw [LinearMap.comp_apply,wave_shift,map_smul,smul_eq_mul]
      apply mul_nonneg _ (hcos u)
      unfold wave
      linarith [Real.neg_one_le_cos (2*Real.pi*u v)]
    · intro j hj
      rw [LinearMap.comp_apply,wave_shift,map_smul,smul_eq_mul]
      rcases Finset.mem_insert.mp hj with rfl|h
      · simp [wave,hz',show 2 * Real.pi * 2⁻¹ = Real.pi by ring]
      · rw [hw j h,mul_zero]

def fejer (J : ℕ) (t : ℝ) := ‖∑ a ∈ Finset.range J, (char t)^a‖^2

lemma char_spec (t : ℝ) : (char t).re = Real.cos (2*Real.pi*t) ∧ ‖char t‖ = 1 := by
  have h : char t = Complex.exp ((↑(2*Real.pi*t):ℂ)*Complex.I) := by
    unfold char
    congr 1
    push_cast
    ring
  rw [h]
  exact ⟨Complex.exp_ofReal_mul_I_re _,Complex.norm_exp_ofReal_mul_I _⟩

lemma fejer_expand (J : ℕ) (t : ℝ) :
    fejer J t = ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range J,
      Real.cos (2 * Real.pi * ((a:ℝ)-b)*t) := by
  have key (a b : ℕ) : ((char t)^a * conj ((char t)^b)).re =
      Real.cos (2 * Real.pi * ((a:ℝ)-b)*t) := by
    rw [show (char t)^a * conj ((char t)^b) = char (((a:ℝ)-b)*t) by
      simp only [char,← Complex.exp_nat_mul,← Complex.exp_conj, map_mul,
        Complex.conj_ofReal,Complex.conj_I,map_ofNat,Complex.conj_natCast,← Complex.exp_add]
      congr 1
      push_cast
      ring]
    rw [(char_spec _).1]
    congr 1
    ring
  unfold fejer
  rw [Complex.sq_norm]
  have h := congrArg Complex.re (Complex.mul_conj (∑ a ∈ Finset.range J, (char t)^a))
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,key,Complex.ofReal_re] at h
  rw [Finset.sum_comm]
  exact h.symm

lemma fejer_bound (J : ℕ) (t : ℝ) :
    fejer J t * (1-Real.cos (2*Real.pi*t)) ≤ 2 := by
  let z := char t
  have hz : ‖z‖ = 1 := (char_spec t).2
  have he : ‖z-1‖^2 = 2*(1-Real.cos (2*Real.pi*t)) := by
    rw [← (char_spec t).1]
    change ‖z-1‖^2 = 2 * (1-z.re)
    rw [Complex.sq_norm,Complex.normSq_sub]
    simp [← Complex.sq_norm,hz]
    ring
  have hm : ‖z^J-1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [norm_pow, hz];norm_num)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [← geom_sum_mul,norm_mul,mul_pow,he] at hh
  unfold fejer
  change ‖∑ a ∈ Finset.range J,z^a‖^2 * _ ≤ _
  linarith

def coordWave (i : Fin n) : TestSpace n := LinearMap.proj i
def adjust (u : TestSpace n) (i : Fin n) (a b : ℕ) : TestSpace n :=
  u + ((a:ℝ) - b) • coordWave i

lemma wave_fejer (J : ℕ) (x : Domain n) (i : Fin n) (u : TestSpace n) :
    fejer J (x i) * wave u x =
      ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range J, wave (adjust u i a b) x := by
  have h (a b : ℕ) :
      wave (adjust u i a b) x + wave (adjust u i b a) x =
        2 * (Real.cos (2 * Real.pi * ((a:ℝ)-b)*x i) * wave u x) := by
    simp only [wave, adjust, LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    change Real.cos (2*Real.pi*(u x + ((a:ℝ)-b)*x i)) +
      Real.cos (2*Real.pi*(u x + ((b:ℝ)-a)*x i)) = _
    rw [show 2*Real.pi*(u x + ((a:ℝ)-b)*x i) =
      2*Real.pi*u x + 2*Real.pi*((a:ℝ)-b)*x i by ring,
      show 2*Real.pi*(u x + ((b:ℝ)-a)*x i) =
      2*Real.pi*u x - 2*Real.pi*((a:ℝ)-b)*x i by ring,Real.cos_add,Real.cos_sub]
    ring
  have hh := Finset.sum_congr (s₁:=Finset.range J) rfl
    (fun a _ => Finset.sum_congr (s₁:=Finset.range J) rfl (fun b _ => h a b))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← fejer_expand] at hh
  conv_lhs at hh => rhs; rw [Finset.sum_comm]
  linarith

def score (P : Mean n) (J : ℕ) (S : Finset (Fin n)) (u : TestSpace n) :=
  P fun x => (∏ i ∈ S, fejer J (x i)) * wave u x

lemma score_insert (P : Mean n) (J : ℕ) (S : Finset (Fin n)) (u : TestSpace n)
    (i : Fin n) (hi : i ∉ S) :
    score P J (insert i S) u = ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range J,
      score P J S (adjust u i a b) := by
  unfold score
  simp only [← map_sum]
  congr 1
  ext x
  rw [Finset.prod_insert hi,mul_comm (fejer _ _),mul_assoc,wave_fejer]
  simp only [Finset.sum_apply,Finset.mul_sum]

lemma score_basic (P : Mean n) (h : ∀ u, 0 ≤ P (wave u)) (J : ℕ) (S : Finset (Fin n)) :
    ∀ u, 0 ≤ score P J S u := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [score]
  | insert i s hi ih =>
    intro u
    rw [score_insert P J _ _ _ hi]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ih _

lemma lower_score (P : Mean n) (h : ∀ u, 0 ≤ P (wave u)) (J : ℕ) (S : Finset (Fin n))
    (i : Fin n) (hi : i ∉ S) :
    (J:ℝ) * score P J S 0 ≤ score P J (insert i S) 0 := by
  rw [score_insert P J _ _ _ hi]
  have hd : (J:ℝ) * score P J S 0 =
      ∑ _a ∈ Finset.range J, score P J S 0 := by simp
  rw [hd]
  apply Finset.sum_le_sum
  intro a ha
  simpa [adjust] using (Finset.single_le_sum (f:=fun b => score P J S (adjust 0 i a b))
    (fun _ _ => score_basic P h J S _) ha)

lemma score_pos (P : Mean n) (hp : P 1 = 1) (h : ∀ u, 0 ≤ P (wave u)) (J : ℕ)
    (hj : 0 < J) (S : Finset (Fin n)) : 0 < score P J S 0 := by
  induction S using Finset.induction_on with
  | empty =>
    have eq : (fun _ : Domain n => (1:ℝ)) = 1 := rfl
    simp [score,wave,eq,hp]
  | insert i s hi ih =>
    exact lt_of_lt_of_le (mul_pos (by exact_mod_cast hj : (0:ℝ)<J) ih) (lower_score P h J s i hi)

lemma score_freq (P : Mean n) (J : ℕ) (S : Finset (Fin n)) (u : TestSpace n)
    (h : score P J S u ≠ 0) :
    ∃ b : Fin n → ℤ, (∀ i ∈ S, |b i| ≤ J) ∧
      P (wave (u + ∑ i ∈ S, (b i:ℝ) • coordWave i)) ≠ 0 := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty =>
    refine ⟨0,by simp,?_⟩
    simpa [score] using h
  | insert i s hi ih =>
    rw [score_insert _ _ _ _ _ hi] at h
    obtain ⟨a,ha,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨b,hb,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z,hz,hh⟩ := ih _ h
    rw [Finset.mem_range] at ha hb
    refine ⟨Function.update z i ((a:ℤ)-b),?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h'
      · rw [Function.update_self,abs_le]
        omega
      · rw [Function.update_of_ne (by rintro rfl; contradiction)]
        exact hz _ h'
    · rw [Finset.sum_insert hi,Function.update_self,← add_assoc]
      have he : ∑ j ∈ s, ((Function.update z i ((a:ℤ)-b) j:ℤ):ℝ) • coordWave j =
          ∑ j ∈ s, (z j:ℝ) • coordWave j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (by rintro rfl; contradiction)]
      rw [he,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      exact hh

lemma score_at (P : Mean n) (hp : P 1 = 1) (h : ∀ u, 0 ≤ P (wave u))
    {r : ℝ} (p : Domain n → ℝ)
    (ha : ∀ f, (∀ x, p x ≤ r → 0 ≤ f x) → 0 ≤ P f)
    {J : ℕ} {C : ℝ} (hC : 0 ≤ C) (hj : 4*C*n < J)
    (u : TestSpace n)
    (hu : ∀ x, p x ≤ r → 1/2 ≤ wave u x + C * ∑ i, (1-Real.cos (2*Real.pi*x i))) :
    0 < score P J Finset.univ u := by
  let w (x : Domain n) := ∏ i, fejer J (x i)
  let w' (i : Fin n) (x : Domain n) := ∏ j ∈ Finset.univ.erase i, fejer J (x j)
  have ht : (0:ℝ) < J := lt_of_le_of_lt (by positivity) hj
  have hs : 0 < P w := by
    simpa [score,wave,w] using score_pos P hp h J (by exact_mod_cast ht) Finset.univ
  have he (i : Fin n) : (J:ℝ) * P (w' i) ≤ P w := by
    simpa [score,wave,w,w',Finset.insert_erase (Finset.mem_univ i)] using
      lower_score P h J (Finset.univ.erase i) i (Finset.notMem_erase i _)
  have hb : (J:ℝ) * ∑ i, P (w' i) ≤ n * P w := by
    simpa [Finset.mul_sum] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => he i)
  have hi : 0 ≤ P ((fun x => w x * wave u x) + (2*C) • (∑ i, w' i) - (1/2:ℝ) • w) := by
    apply ha
    intro x hx
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    have hw : 0 ≤ w x := Finset.prod_nonneg fun i _ => sq_nonneg _
    have hlim : w x * ∑ i, (1-Real.cos (2*Real.pi*x i)) ≤ 2 * ∑ i, w' i x := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hn : 0 ≤ w' i x := Finset.prod_nonneg fun j _ => sq_nonneg _
      have heq : w x = w' i x * fejer J (x i) :=
        (Finset.prod_erase_mul _ (fun i => fejer J (x i)) (Finset.mem_univ i)).symm
      rw [heq,mul_assoc,mul_comm 2 (w' i x)]
      exact mul_le_mul_of_nonneg_left (fejer_bound _ _) hn
    linarith only [mul_le_mul_of_nonneg_left (hu x hx) hw, mul_le_mul_of_nonneg_left hlim hC]
  rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_sum] at hi
  change 0 < P (fun x => w x * wave u x)
  apply pos_of_mul_pos_right _ ht.le
  linarith only [mul_le_mul_of_nonneg_left hb hC,mul_lt_mul_of_pos_right hj hs,
    mul_nonneg ht.le hi]

lemma round_cos (x : ℝ) :
    |x - round x|^2 ≤ 1 - Real.cos (2 * Real.pi * x) := by
  let u := x - round x
  have he : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |u|) := by
    have h : 2 * Real.pi * |u| = |2 * Real.pi * u| := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    rw [h, Real.cos_abs]
    unfold u
    rw [mul_sub,mul_comm (2*Real.pi) ((round x):ℝ),Real.cos_sub_int_mul_two_pi]
  have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |u|)
    (by nlinarith [show |u| ≤ 1/2 from abs_sub_round x,Real.pi_pos])
  rw [show 2 / Real.pi * (Real.pi * |u|) = 2 * |u| by field_simp] at h
  rw [he,mul_assoc, Real.cos_two_mul,← Real.sin_sq_add_cos_sq (Real.pi * |u|)]
  change |u|^2 ≤ _
  nlinarith [pow_le_pow_left₀ (by positivity) h 2,Real.sin_sq_add_cos_sq (Real.pi * |u|)]

def linFreq (b : Fin n → ℤ) : TestSpace n :=
  ∑ i, (b i:ℝ) • coordWave i

lemma resonance (p : Domain n → ℝ) (p0 : p 0 = 0)
    (pa : ∀ x y, p (x+y) ≤ p x + p y) (pn : ∀ x, p (-x) = p x)
    (ph : ∀ (c : ℝ) x, p (c • x) = |c| * p x) (pos : ∀ x, 0 ≤ p x)
    (u : TestSpace n) (r τ : ℝ) (hr : 0 < r) (ht : 0 < τ)
    (hu : ∀ x, p x ≤ r → (∀ i, |x i - round (x i)| ≤ τ) → 1/2 ≤ wave u x)
    (J : ℕ) (hj : 4 * (2/τ^2) * n < J) :
    ∃ b : Fin n → ℤ, (∀ i, |b i| ≤ J) ∧ ∀ t, |(u + linFreq b) t| * r ≤
      ((2*(J:ℝ)+1)^n) * p t := by
  let I := Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(J:ℤ)) J)
  have card : (I.card:ℝ) = (2*(J:ℝ)+1)^n := by
    simp [I,Fintype.card_piFinset, Int.card_Icc,sub_neg_eq_add]
    rw [show ((J:ℤ)+1+J).toNat = 2*J+1 by omega]
    push_cast
    rfl
  have mem (b : Fin n → ℤ) : b ∈ I ↔ ∀ i, |b i| ≤ J := by
    simp [I,Fintype.mem_piFinset,abs_le]
  have hip : 0 < (I.card:ℝ) := by rw [card]; positivity
  by_contra! he
  have ex (b) (hb : b ∈ I) :
      ∃ v, p v ≤ r / I.card ∧ (u + linFreq b) v = 1/2 := by
    obtain ⟨t,h⟩ := he b ((mem b).mp hb)
    have h' : 0 < |(u+linFreq b) t| * r :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (pos t)) h
    have ht' := pos_of_mul_pos_left h' hr.le
    have hn := abs_pos.mp ht'
    refine ⟨(1/(2*((u+linFreq b) t))) • t,?_,?_⟩
    · rw [ph,abs_div,abs_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,div_le_div_iff₀
        (by positivity) hip, card]
      linarith
    · rw [map_smul, smul_eq_mul]
      field_simp
  obtain ⟨P,hP,hpos,hcos,hkill⟩ :=
    averaging p p0 pa pn (div_nonneg hr.le hip.le) I (fun b => u + linFreq b) ex
  rw [mul_div_cancel₀ _ hip.ne'] at hpos
  have ok (x) (hx : p x ≤ r) :
      1/2 ≤ wave u x + 2/τ^2 * ∑ i, (1-Real.cos (2*Real.pi*x i)) := by
    have hn (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ 1-Real.cos (2*Real.pi*x i) :=
      sub_nonneg.mpr (Real.cos_le_one _)
    by_cases h : ∀ i, |x i - round (x i)| ≤ τ
    · exact le_add_of_le_of_nonneg (hu x hx h)
        (mul_nonneg (by positivity) (Finset.sum_nonneg hn))
    push Not at h
    obtain ⟨i,hi⟩ := h
    have hs := (pow_le_pow_left₀ ht.le hi.le 2).trans ((round_cos _).trans
      (Finset.single_le_sum hn (Finset.mem_univ i)))
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 / τ^2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity : τ^2 ≠ 0)] at hh
    unfold wave
    linarith [Real.neg_one_le_cos (2*Real.pi*u x)]
  obtain ⟨b,hb,hne⟩ := score_freq P J Finset.univ u
    (score_at P hP hcos p hpos (by positivity) hj u ok).ne'
  exact hne (hkill b ((mem b).mpr (fun i => hb i (Finset.mem_univ i))))

abbrev Grid (n : ℕ) := Fin n → ℤ
def embed (a : Grid n) : Domain n := fun i => a i
lemma embed_sub (a b : Grid n) : embed (a-b) = embed a - embed b := by
  ext i
  simp [embed]

lemma char_add (x y : ℝ) : char (x+y) = char x * char y := by
  simp only [char,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma char_small (x : ℝ) (hx : |x| ≤ 1/64) : ‖char x - 1‖ ≤ 1/4 := by
  have hh : ‖(x:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)‖ ≤ 1/8 := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs, Complex.norm_I,mul_one,
      RCLike.norm_ofNat, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_lt_four, abs_nonneg x]
  exact (Complex.norm_exp_sub_one_le (hh.trans (by norm_num))).trans (by linarith)

def diffGrid (h : Grid n) (f : Grid n → ℂ) : Grid n → ℂ := fun a => f (a-h) - f a

def linearSum (u : TestSpace n) (f : Grid n → ℂ) :=
  ∑ᶠ a, f a * char (u (embed a))

open Function in
lemma diff_formula (h : Grid n) (u : TestSpace n) (f : Grid n → ℂ) (hf : HasFiniteSupport f) :
    linearSum u (diffGrid h f) = (char (u (embed h)) - 1) * linearSum u f := by
  let e : Equiv.Perm (Grid n) := Equiv.subRight h
  have hs : HasFiniteSupport (fun a => f (a-h) * char (u (embed a))) := by
    apply Set.Finite.subset _ (support_mul_subset_left (fun a => f (a-h)) _)
    change (support (f ∘ e)).Finite
    rw [support_comp_eq_preimage]
    exact Set.Finite.preimage e.injective.injOn hf
  have hs' : HasFiniteSupport (fun a => f a * char (u (embed a))) :=
    Set.Finite.subset hf (support_mul_subset_left _ _)
  unfold linearSum diffGrid
  simp only [sub_mul,one_mul]
  rw [finsum_sub_distrib hs hs']
  congr 1
  rw [mul_finsum, ← finsum_comp_equiv e (f:=fun a =>
    char (u (embed h)) * (f a * char (u (embed a))))]
  congr 1
  funext a
  change _ = _ * (f (a-h) * char (u (embed (a-h))))
  rw [embed_sub,map_sub, ← mul_assoc, mul_comm (char (u (embed h))),mul_assoc,← char_add]
  rw [add_sub_cancel]

lemma diff_iter (h : Grid n) (u : TestSpace n) (f : Grid n → ℂ)
    (hf : Function.HasFiniteSupport f) (N : ℕ) :
    Function.HasFiniteSupport ((diffGrid h)^[N] f) ∧
    linearSum u ((diffGrid h)^[N] f) = (char (u (embed h)) - 1)^N * linearSum u f := by
  induction N with
  | zero => simpa using hf
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · let e : Equiv.Perm (Grid n) := Equiv.subRight h
      have hs : Function.HasFiniteSupport (((diffGrid h)^[N] f) ∘ e) := by
        unfold Function.HasFiniteSupport
        rw [Function.support_comp_eq_preimage]
        exact Set.Finite.preimage e.injective.injOn ih.1
      exact hs.sub ih.1
    · rw [diff_formula h u _ ih.1,ih.2,pow_succ',mul_assoc]

lemma reduce_char (u : TestSpace n) (b : Grid n) (a : Grid n) :
    char ((u + linFreq b) (embed a)) = char (u (embed a)) := by
  have h : linFreq b (embed a) = ((∑ i, b i * a i : ℤ):ℝ) := by
    simp [linFreq,coordWave,embed,LinearMap.sum_apply]
  rw [LinearMap.add_apply,h,char_add]
  simp only [char,Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma coeffRound (u : TestSpace n) :
    ∃ b : Grid n, ∀ x, |(u+linFreq b) x| ≤ (n:ℝ) * ‖x‖ := by
  let e (i : Fin n) : Domain n := Pi.single i 1
  let b : Grid n := fun i => -round (u (e i))
  refine ⟨b, fun x => ?_⟩
  have hu : u x = ∑ i, x i * u (e i) := by
    have h : ∑ i, x i • e i = x := by ext j; simp [e,Finset.sum_apply,Pi.single_apply]
    simpa only [map_sum,map_smul, smul_eq_mul] using (congrArg u h).symm
  have he : (u + linFreq b) x = ∑ i, x i * (u (e i) - round (u (e i))) := by
    rw [LinearMap.add_apply,hu]
    simp only [linFreq,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ + ((-round (u (e i)):ℤ):ℝ)*x i = _
    rw [Int.cast_neg]
    ring
  rw [he]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have hh (i : Fin n) (_ : i ∈ Finset.univ) :
      |x i * (u (e i) - round (u (e i)))| ≤ ‖x‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((abs_sub_round _).trans
      (by norm_num))).trans (by simpa using norm_le_pi_norm x i)
  simpa using Finset.sum_le_sum hh

lemma near_wave (u : TestSpace n) (p : Domain n → ℝ)
    (pa : ∀ x y, p (x+y) ≤ p x + p y) (pn : ∀ x, p (-x) = p x)
    {C r τ : ℝ} (htp : 0 < τ) (hc : 0 ≤ C) (hb : ∀ x, p x ≤ C * ‖x‖)
    (hc' : C * τ ≤ r) (ht : n * τ ≤ 1/64)
    (hu : ∀ a, p (embed a) ≤ 2*r → ‖char (u (embed a)) - 1‖ ≤ 1/4) :
    ∃ b : Grid n, ∀ x, p x ≤ r → (∀ i, |x i - round (x i)| ≤ τ) → 1/2 ≤ wave (u + linFreq b) x := by
  obtain ⟨b,hb'⟩ := coeffRound u
  refine ⟨b,?_⟩
  intro x hx hr
  let a : Grid n := fun i => round (x i)
  let y := x - embed a
  have hy : ‖y‖ ≤ τ := by
    apply (pi_norm_le_iff_of_nonneg htp.le).mpr
    intro i
    exact hr i
  have hs : p (embed a) ≤ 2*r := by
    have he : embed a = x + -y := by simp [y]
    rw [he]
    linarith [pa x (-y),pn y,hb y,mul_le_mul_of_nonneg_left hy hc]
  have hu' := hu a hs
  have hd := char_small ((u+linFreq b) y) ((hb' y).trans
    ((mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)).trans ht))
  have he : ‖char ((u+linFreq b) x) - 1‖ ≤ 1/2 := by
    have hxy : x = y + embed a := by simp [y]
    rw [hxy,map_add,char_add,reduce_char]
    have h := norm_add_le ((char ((u+linFreq b) y) - 1) * char (u (embed a)))
      (char (u (embed a)) - 1)
    rw [norm_mul,(char_spec _).2,mul_one,sub_mul,one_mul,sub_add_sub_cancel] at h
    exact h.trans (by linarith)
  have hj := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re, Complex.one_re, (char_spec _).1] at hj
  unfold wave
  linarith [(abs_le.mp hj).1]

lemma lin_bound (u : TestSpace n) (f : Grid n → ℂ) (hf : Function.HasFiniteSupport f) :
    ‖linearSum u f‖ ≤ ∑ᶠ a, ‖f a‖ := by
  classical
  let S := (show (Function.support f).Finite from hf).toFinset
  have h1 : Function.support (fun a => f a * char (u (embed a))) ⊆ (S : Set (Grid n)) := by
    simpa only [S,Set.Finite.coe_toFinset] using
      Function.support_mul_subset_left f (fun a => char (u (embed a)))
  have h2 : Function.support (fun a => ‖f a‖) ⊆ (S : Set (Grid n)) := by
    intro a ha
    simp [S,Function.mem_support] at ha ⊢
    exact ha
  rw [linearSum,finsum_eq_finsetSum_of_support_subset _ h1, finsum_eq_finsetSum_of_support_subset _ h2]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro a _
  rw [norm_mul,(char_spec _).2,mul_one]

lemma inverse (u : TestSpace n) (f : Grid n → ℂ) (hf : Function.HasFiniteSupport f)
    (p : Domain n → ℝ) (p0 : p 0 = 0)
    (pa : ∀ x y, p (x+y) ≤ p x + p y) (pn : ∀ x, p (-x) = p x)
    (ph : ∀ (c : ℝ) x, p (c • x) = |c| * p x) (pos : ∀ x, 0 ≤ p x)
    {M C r τ : ℝ} (hm : 0 < M) (hc : 0 ≤ C) (hb : ∀ x, p x ≤ C * ‖x‖)
    (hr : 0 < r) (htp : 0 < τ) (hc' : C * τ ≤ r) (ht : n * τ ≤ 1/64)
    (J : ℕ) (hj : 4 * (2/τ^2) * n < J) (N : ℕ) (hn : 0 < N)
    (diff : ∀ a, (∑ᶠ x, ‖(diffGrid a)^[N] f x‖) ≤ M * p (embed a)^N)
    (big : M * (8*r)^N ≤ ‖linearSum u f‖) :
    ∃ b : Grid n, ∀ t, |(u + linFreq b) t| * r ≤ ((2*(J:ℝ)+1)^n) * p t := by
  have he (a : Grid n) (ha : p (embed a) ≤ 2*r) :
      ‖char (u (embed a)) - 1‖ ≤ 1/4 := by
    obtain ⟨h1,h2⟩ := diff_iter a u f hf N
    have hm' := (lin_bound u _ h1).trans (diff a)
    rw [h2,norm_mul,norm_pow] at hm'
    by_contra! h
    have hl := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 1/4) hn.ne')
      (by positivity : 0 < M * (8*r)^N)
    apply (hl.trans_le (mul_le_mul_of_nonneg_left big (by positivity))).not_ge
    apply hm'.trans
    rw [mul_left_comm,← mul_pow,show (1:ℝ)/4 * (8*r) = 2*r by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos _) ha _) hm.le
  obtain ⟨b,hbu⟩ := near_wave u p pa pn htp hc hb hc' ht he
  obtain ⟨a,_,ha⟩ := resonance p p0 pa pn ph pos (u+linFreq b) r τ hr htp hbu J hj
  have heq : linFreq (b+a) = linFreq b + linFreq a := by
    simp [linFreq,add_smul,Finset.sum_add_distrib]
  exact ⟨b+a,by rw [heq,← add_assoc]; exact ha⟩
open Module

lemma oneStep (V : Submodule ℝ (Domain n)) (h : 0 < finrank ℝ V) :
    ∃ (W : Submodule ℝ (Domain n)) (x : Domain n) (i : Fin n),
      x ∈ V ∧ ‖x‖ = 1 ∧ |x i| = 1 ∧ W ≤ V ∧
      (∀ y ∈ W, y i = 0) ∧ finrank ℝ V ≤ finrank ℝ W + 1 := by
  have : Nontrivial V := finrank_pos_iff.mp h
  obtain ⟨y,hy⟩ := exists_ne (0:V)
  have hne : y.val ≠ 0 := fun he => hy (Subtype.ext he)
  let x := ‖y.val‖⁻¹ • y.val
  have hx : ‖x‖ = 1 := by
    unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr hne)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hi : ∃ i, ‖x‖ ≤ ‖x i‖ := by
    by_contra! hh
    exact (lt_irrefl ‖x‖) ((pi_norm_lt_iff (by rw [hx];norm_num)).mpr hh)
  obtain ⟨i,hi⟩ := hi
  let F : V →ₗ[ℝ] ℝ := (LinearMap.proj i).comp V.subtype
  refine ⟨F.ker.map V.subtype,x,i,V.smul_mem _ y.property,hx,?_,?_,?_,?_⟩
  · exact (le_antisymm (norm_le_pi_norm x i) hi).trans hx
  · rintro z ⟨v,_,rfl⟩
    exact v.property
  · rintro z ⟨v,hv,rfl⟩
    exact LinearMap.mem_ker.mp hv
  · rw [Submodule.finrank_map_subtype_eq,← F.finrank_range_add_finrank_ker]
    have hh := F.range.finrank_le
    simp at hh
    omega

lemma grid_pack (k J : ℕ) {r : ℝ} (hr : 0 < r)
    (V : Submodule ℝ (Domain n)) (hk : k ≤ finrank ℝ V) :
    ∃ S : Finset (Domain n), S.card = J^k ∧
      (∀ x ∈ S, x ∈ V ∧ ‖x‖ ≤ k * J * r) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ ‖x-y‖ := by
  classical
  induction k generalizing V with
  | zero => exact ⟨{0},by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨W,v,i,hv,hv',hi,hle,hw,hk'⟩ := oneStep V (by omega)
    obtain ⟨S,hs,hs',hsep⟩ := ih W (by omega)
    let T := S ×ˢ Finset.range J
    let F : Domain n × ℕ → Domain n := fun u => u.1 + ((u.2:ℝ)*r) • v
    have hi0 (x : Domain n × ℕ) (hx : x ∈ T) :
        F x i = (x.2:ℝ)*r*v i := by
      simp [F,hw _ (hs' _ (Finset.mem_product.mp hx).1).1]
    have separate (x) (hx : x ∈ T) (y) (hy : y ∈ T) (he : x ≠ y) : r ≤ ‖F x-F y‖ := by
      by_cases h2 : x.2 = y.2
      · have h1 : x.1 ≠ y.1 := fun h => he (Prod.ext h h2)
        simpa only [F,h2,add_sub_add_right_eq_sub] using
          hsep _ (Finset.mem_product.mp hx).1 _ (Finset.mem_product.mp hy).1 h1
      apply le_trans _ (norm_le_pi_norm (F x - F y) i)
      rw [Pi.sub_apply,hi0 _ hx,hi0 _ hy,← sub_mul,← sub_mul,Real.norm_eq_abs,abs_mul,
        hi,mul_one,abs_mul,abs_of_pos hr]
      have h1 : (1:ℝ) ≤ |(x.2:ℝ)-y.2| := by
        rcases lt_or_gt_of_ne h2 with h|h
        · exact le_abs.mpr (.inr (by linarith [show (x.2:ℝ)+1 ≤ y.2 by exact_mod_cast h]))
        · exact le_abs.mpr (.inl (by linarith [show (y.2:ℝ)+1 ≤ x.2 by exact_mod_cast h]))
      exact le_mul_of_one_le_left hr.le h1
    have hiF : Set.InjOn F T := by
      intro x hx y hy he
      by_contra hn
      have h := separate x hx y hy hn
      rw [he,sub_self,norm_zero] at h
      linarith
    refine ⟨T.image F,?_,?_,?_⟩
    · rw [Finset.card_image_of_injOn hiF, Finset.card_product,hs,Finset.card_range,pow_succ]
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hu
      obtain ⟨hu1,hu2⟩ := hs' _ h1
      refine ⟨V.add_mem (hle hu1) (V.smul_mem _ hv),?_⟩
      apply le_trans (norm_add_le _ _)
      rw [norm_smul,hv',mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (u.2:ℝ)*r),
        Nat.cast_add_one]
      have h : (u.2:ℝ) < J := by exact_mod_cast Finset.mem_range.mp h2
      nlinarith
    · intro x hx y hy he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact separate _ ha _ hb (fun h => he (congrArg F h))

abbrev Operator (n : ℕ) := Domain n →ₗ[ℝ] Domain n

def snap (t : Domain n) : Grid n := fun i => round (t i)

lemma snap_error (t : Domain n) : ‖embed (snap t) - t‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm]
  exact (abs_sub_round (t i)).trans (by norm_num)

def longDirections (A : Operator n) (W : Submodule ℝ (Domain n)) :=
  W ⊓ W.comap A

lemma long_space (A : Operator n) (W Z : Submodule ℝ (Domain n))
    (hW : 10 * (n - finrank ℝ W) ≤ n) (hZ : 10 * (n - finrank ℝ Z) ≤ n) :
    n ≤ 2 * finrank ℝ (longDirections A (W ⊓ Z)) := by
  let U := W ⊓ Z
  let F := U.mkQ.comp A
  have h : F.ker = U.comap A := by
    ext x
    simp [F]
  have hn : finrank ℝ (Domain n) = n := by simp [Domain]
  have h₁ := F.finrank_range_add_finrank_ker
  have h₂ := F.range.finrank_le
  have h₃ := U.finrank_quotient_add_finrank
  rw [h] at h₁
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq W Z
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq U (U.comap A)
  have h₆ := (U ⊔ U.comap A).finrank_le
  have h₇ := (W ⊔ Z).finrank_le
  change n ≤ 2 * finrank ℝ ↥(U ⊓ U.comap A)
  change finrank ℝ _ + finrank ℝ U = _ at h₄
  omega

lemma norm_square (x : Domain n) : ‖x‖^2 ≤ x ⬝ᵥ x := by
  rcases eq_or_ne x 0 with h|h
  · simp [h]
  have hx := norm_pos_iff.mpr h
  obtain ⟨i,hi⟩ : ∃ i, ‖x‖ ≤ ‖x i‖ := by
    by_contra! hh
    exact (lt_irrefl ‖x‖) ((pi_norm_lt_iff hx).mpr hh)
  have he := pow_le_pow_left₀ hx.le hi 2
  rw [Real.norm_eq_abs,sq_abs,sq (x i)] at he
  exact he.trans (Finset.single_le_sum (f:=fun j => x j * x j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))

lemma dot_upper (x y : Domain n) : |x ⬝ᵥ y| ≤ n * ‖x‖ * ‖y‖ := by
  have hh (i : Fin n) (_ : i ∈ Finset.univ) : |x i * y i| ≤ ‖x‖ * ‖y‖ := by
    simpa [norm_mul] using norm_mul_le_of_le (norm_le_pi_norm x i) (norm_le_pi_norm y i)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hh).trans (by simp [mul_assoc]))

/-- Lattice information provided by a large local sum. -/
structure Hit (A : Operator n) (H B C : ℝ) where
  W : Submodule ℝ (Domain n)
  dim : 10 * (n - finrank ℝ W) ≤ n
  E : Finset (Grid n)
  D : Finset (Grid n)
  nonempty : E.Nonempty
  size : (D.card:ℝ) ≤ C * B^64 * E.card
  cover : ∀ t ∈ W, ‖t‖ ≤ H → ∀ h ∈ E, snap t + h ∈ D
  tag : Grid n → Grid n
  short : ∀ h ∈ E, ‖A (embed h) - embed (tag h)‖ ≤ C*B
  long : ∀ h ∈ E, ∀ x ∈ W, |(A (embed h) - embed (tag h)) ⬝ᵥ x| * H ≤ C*B*‖x‖

structure Elliptic (A : Operator n) (d C : ℝ) : Prop where
  lower : ∀ x, d*‖x‖ ≤ C*‖A x‖
  upper : ∀ x, ‖A x‖ ≤ C*d*‖x‖

/- Quantitative rank. A lower bound on a j-plane and failure of a weaker
bound on all (j+1)-planes give an approximation for each vector. For
nearby symmetric matrices, this controls the form on one common space. -/
def Strong (M : Operator n) (V : Submodule ℝ (Domain n)) (a : ℝ) : Prop :=
  ∀ v ∈ V, a * ‖v‖ ≤ ‖M v‖

def RankAt (M : Operator n) (j : ℕ) (a : ℝ) : Prop :=
  ∃ V : Submodule ℝ (Domain n), j ≤ finrank ℝ V ∧ Strong M V a

lemma rank_zero (M : Operator n) (a : ℝ) : RankAt M 0 a := by
  exact ⟨⊥,by simp,by simp [Strong]⟩

variable {M : Operator n} {V : Submodule ℝ (Domain n)} {α β : ℝ} {j : ℕ}

lemma rank_approx (h : Strong M V α) (hd : j ≤ finrank ℝ V) (hl : ¬ RankAt M (j+1) β)
    (hb : β ≤ α) (w : Domain n) :
    ∃ v ∈ V, ‖M (w-v)‖ ≤ β * ‖w-v‖ := by
  by_cases hw : w ∈ V
  · exact ⟨w,hw,by simp⟩
  by_contra! ht
  apply hl
  refine ⟨V ⊔ ℝ ∙ w, by rw [Submodule.finrank_sup_span_singleton hw]; omega,?_⟩
  intro x hx
  obtain ⟨v,hv,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  by_cases hc : c = 0
  · simp only [hc,zero_smul,add_zero]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg v)).trans (h v hv)
  have he : v + c • w = c • (w-(-c⁻¹) • v) := by
    rw [smul_sub,smul_smul,mul_neg,mul_inv_cancel₀ hc,neg_smul,one_smul,sub_neg_eq_add,add_comm]
  rw [he,map_smul,norm_smul,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ht _ (V.smul_mem _ hv)).le (norm_nonneg _)

lemma annihilator (V : Submodule ℝ (Domain n)) (M : Operator n) :
    ∃ W : Submodule ℝ (Domain n), n ≤ finrank ℝ W + finrank ℝ V ∧
      ∀ w ∈ W, ∀ v ∈ V, M w ⬝ᵥ M v = 0 := by
  let F : Domain n →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun w (v : V) => M w ⬝ᵥ M v)
      (by simp [add_dotProduct]) (by simp [smul_dotProduct])
      (by simp [dotProduct_add]) (by simp [dotProduct_smul])
  refine ⟨F.ker,?_,fun w hw v hv => LinearMap.congr_fun (LinearMap.mem_ker.mp hw) ⟨v,hv⟩⟩
  have h1 := F.range.finrank_le
  rw [finrank_linearMap] at h1
  have h2 := F.finrank_range_add_finrank_ker
  simp only [Domain,finrank_pi, Fintype.card_fin, finrank_self, mul_one] at h1 h2
  rw [add_comm]
  exact (le_of_eq h2.symm).trans (Nat.add_le_add_right h1 _)

lemma orth_error (x y : Domain n) (h : x ⬝ᵥ y = 0) : ‖x‖ ≤ n * ‖x-y‖ := by
  by_cases hx : x = 0
  · rw [hx,norm_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  have ht := (le_abs_self _).trans (dot_upper x (x-y))
  rw [dotProduct_sub,h,sub_zero] at ht
  nlinarith only [ht,norm_square x]

lemma rank_small (hp : 0 < β) (ha : 2*(n+1:ℝ)*β ≤ α)
    (hh : RankAt M j α) (hl : ¬RankAt M (j+1) β) :
    ∃ W : Submodule ℝ (Domain n), n ≤ finrank ℝ W + j ∧
      ∀ w ∈ W, ‖M w‖ ≤ 2*n*β*‖w‖ := by
  obtain ⟨V,hd,h⟩ := hh
  have hb : β ≤ α := by nlinarith [show 0 ≤ (n:ℝ) by positivity]
  have h' : finrank ℝ V ≤ j := by
    by_contra! ht
    exact hl ⟨V,ht,fun v hv => (mul_le_mul_of_nonneg_right hb (norm_nonneg v)).trans (h v hv)⟩
  obtain ⟨W,hw,ho⟩ := annihilator V M
  refine ⟨W,by omega,?_⟩
  intro w hW
  obtain ⟨v,hv,he⟩ := rank_approx h hd hl hb w
  rw [map_sub] at he
  have hs := (orth_error _ _ (ho w hW v hv)).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n))
  have hv' : 2*(n+1:ℝ)*β*‖v‖ ≤ ‖M v‖ :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg v)).trans (h v hv)
  have h1 : 2 * ‖v‖ ≤ ‖w-v‖ := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)+1)*β)
    have ht := norm_le_norm_sub_add (M v) (M w)
    rw [norm_sub_rev] at ht
    linarith only [ht,hs,hv',he]
  apply hs.trans
  have ht : ‖w-v‖ ≤ 2*‖w‖ := by linarith only [h1,norm_sub_le w v]
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (n:ℝ)*β by positivity)]

abbrev Tensor (n : ℕ) := Domain n →ₗ[ℝ] Operator n

def BoundedTensor (F : Tensor n) (T : ℝ) : Prop :=
  ∀ x y, ‖F x y‖ ≤ T * ‖x‖ * ‖y‖

def SymTensor (F : Tensor n) : Prop :=
  ∀ x y z, F x y ⬝ᵥ z = F x z ⬝ᵥ y

variable {F : Tensor n} {T r : ℝ} {x x₀ : Domain n}

lemma move_bound (hf : BoundedTensor F T) (ht : 0 ≤ T) (hx : ‖x-x₀‖ ≤ r)
    (w : Domain n) : ‖F x w‖ ≤ ‖F x₀ w‖ + T*r*‖w‖ := by
  have h := (hf (x-x₀) w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx ht) (norm_nonneg w))
  rw [map_sub,LinearMap.sub_apply] at h
  linarith only [h,norm_le_norm_sub_add (F x w) (F x₀ w)]

lemma near_rank (hp : 0 < β) (ha : 2*β ≤ α) (hr : β ≤ r) (hr' : r^2 ≤ α*β)
    (hh : RankAt M j α) (hl : ¬RankAt M (j+1) β)
    (hs : ∀ y z, M y ⬝ᵥ z = M z ⬝ᵥ y)
    {w z : Domain n} (hw : ‖M w‖ ≤ 2*r) (hz : ‖M z‖ ≤ 2*r)
    (hw' : ‖w‖ ≤ 1) (hz' : ‖z‖ ≤ 1) :
    |M w ⬝ᵥ z| ≤ 24*n*β := by
  obtain ⟨V,hd,h⟩ := hh
  obtain ⟨v,hv,he⟩ := rank_approx h hd hl (by linarith) w
  have hv' := h v hv
  have he' : ‖M (w-v)‖ ≤ β*(1+‖v‖) :=
    he.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by gcongr)) hp.le)
  have h1 : α * ‖v‖ ≤ 6*r := by
    rw [map_sub] at he'
    have ht := norm_le_norm_sub_add (M v) (M w)
    rw [norm_sub_rev] at ht
    linarith only [hv',he',ht,hw,hr,mul_le_mul_of_nonneg_right ha (norm_nonneg v)]
  have h2 : r*‖v‖ ≤ 6*β := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < α)
    linarith only [hr',mul_le_mul_of_nonneg_left h1 (show 0 ≤ r by linarith)]
  have h3 : ‖M (w-v)‖ ≤ 7*β := by
    linarith only [he',h2,mul_le_mul_of_nonneg_right hr (norm_nonneg v)]
  have h4 : |M (w-v) ⬝ᵥ z| ≤ n*(7*β)*1 :=
    (dot_upper _ _).trans (by gcongr)
  have h5 : |M v ⬝ᵥ z| ≤ n*(2*r)*‖v‖ := by
    rw [hs]
    exact (dot_upper _ _).trans (by gcongr)
  rw [map_sub,sub_dotProduct] at h4
  linarith only [h4,h5,abs_sub_abs_le_abs_sub (M w ⬝ᵥ z) (M v ⬝ᵥ z),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n),
    mul_nonneg (Nat.cast_nonneg n) hp.le]

lemma near_rank_set (hf : BoundedTensor F T) (hs : SymTensor F) (ht : 0 < T)
    (hp : 0 < β) (ha : 2*(n+1:ℝ)*β ≤ α)
    (hr : 2*(n+1:ℝ)*β ≤ r) (hr' : r^2 ≤ α*β)
    (hh : RankAt (F x₀) j α) (hl : ¬RankAt (F x₀) (j+1) β) :
    ∃ W : Submodule ℝ (Domain n), n ≤ finrank ℝ W + j ∧
      ∀ x, RankAt (F x) j α → ¬RankAt (F x) (j+1) β → T*‖x-x₀‖ ≤ r →
      ∀ w ∈ W, ∀ z ∈ W, ‖w‖ ≤ 1 → ‖z‖ ≤ 1 → |F x w ⬝ᵥ z| ≤ 24*n*β := by
  obtain ⟨W,hw,hw'⟩ := rank_small hp ha hh hl
  refine ⟨W,hw,?_⟩
  intro y hy hy' hxy w hw z hz hw'₁ hz'₁
  have h1 : 2*β ≤ r := by linarith [mul_nonneg (Nat.cast_nonneg n) hp.le]
  have upper (u) (hu : u ∈ W) (hu' : ‖u‖ ≤ 1) : ‖F y u‖ ≤ 2*r := by
    have hx := move_bound hf ht.le (le_refl ‖y-x₀‖) u
    have h2 := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 2*(n:ℝ)*β by positivity)
    have h3 := mul_le_mul_of_nonneg_left hu' (show 0 ≤ T * ‖y-x₀‖ by positivity)
    linarith only [hx,hw' u hu,h2,h3,hxy,hr,hp]
  exact near_rank hp (by linarith [mul_nonneg (Nat.cast_nonneg n) hp.le])
    (by linarith) hr' hy hy' (hs y) (upper w hw hw'₁) (upper z hz hz'₁) hw'₁ hz'₁

def Thick (F : Tensor n) (R : ℕ) (t : ℝ) : Prop :=
  ∀ W : Submodule ℝ (Domain n), n ≤ finrank ℝ W + R →
  ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧ t ≤ |F x y ⬝ᵥ z|

def slice (F : Tensor n) (y z : Domain n) : Domain n →ₗ[ℝ] ℝ where
  toFun x := F x y ⬝ᵥ z
  map_add' := by simp [add_dotProduct]
  map_smul' := by simp [smul_dotProduct]

lemma sliced_dim (W : Submodule ℝ (Domain n)) (f : Domain n →ₗ[ℝ] ℝ) :
    finrank ℝ W ≤ finrank ℝ (W ⊓ f.ker : Submodule ℝ (Domain n)) + 1 := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq W f.ker
  have h₂ := (W ⊔ f.ker).finrank_le
  have h₃ := f.finrank_range_add_finrank_ker
  have h₄ := f.range.finrank_le
  rw [finrank_self] at h₄
  omega

lemma thick_grid {R : ℕ} {t : ℝ} (ht : 0 < t) (hf : Thick F R t)
    (k J : ℕ) (hr : 0 < r) (V : Submodule ℝ (Domain n))
    (hk : n + k ≤ finrank ℝ V + R) :
    ∃ S : Finset (Domain n), S.card = J^k ∧
      (∀ x ∈ S, x ∈ V ∧ ‖x‖ ≤ k * J * r) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∃ w ∈ V, ∃ z ∈ V, ‖w‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧ r*t ≤ |F (x-y) w ⬝ᵥ z| := by
  classical
  induction k generalizing V with
  | zero => exact ⟨{0},by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨v,hv,w,hw,z,hz,hv',hw',hz',hvz⟩ := hf V (by omega)
    let f := slice F w z
    let W := V ⊓ f.ker
    have hd := sliced_dim V f
    obtain ⟨S,hs,hs',hsep⟩ := ih W (by unfold W; omega)
    let T := S ×ˢ Finset.range J
    let G : Domain n × ℕ → Domain n := fun u => u.1 + ((u.2:ℝ)*r) • v
    have hf0 (x : Domain n × ℕ) (hx : x ∈ T) :
        f (G x) = (x.2:ℝ)*r*f v := by
      have h : f x.1 = 0 := (hs' _ (Finset.mem_product.mp hx).1).1.2
      simp [G,h]
    have separate (x) (hx : x ∈ T) (y) (hy : y ∈ T) (he : x ≠ y) :
        ∃ w ∈ V, ∃ z ∈ V, ‖w‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧ r*t ≤ |F (G x-G y) w ⬝ᵥ z| := by
      by_cases h2 : x.2 = y.2
      · have h1 : x.1 ≠ y.1 := fun h => he (Prod.ext h h2)
        obtain ⟨a,ha,b,hb,ha',hb',hab⟩ :=
          hsep _ (Finset.mem_product.mp hx).1 _ (Finset.mem_product.mp hy).1 h1
        exact ⟨a,ha.1,b,hb.1,ha',hb',by simpa only [G,h2,add_sub_add_right_eq_sub] using hab⟩
      refine ⟨w,hw,z,hz,hw',hz',?_⟩
      change r*t ≤ |f (G x-G y)|
      rw [map_sub,hf0 _ hx,hf0 _ hy,← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_pos hr]
      have h1 : (1:ℝ) ≤ |(x.2:ℝ)-y.2| := by
        rcases lt_or_gt_of_ne h2 with h|h
        · exact le_abs.mpr (.inr (by linarith [show (x.2:ℝ)+1 ≤ y.2 by exact_mod_cast h]))
        · exact le_abs.mpr (.inl (by linarith [show (y.2:ℝ)+1 ≤ x.2 by exact_mod_cast h]))
      exact mul_le_mul (le_mul_of_one_le_left hr.le h1) hvz ht.le (by positivity)
    have hiG : Set.InjOn G T := by
      intro x hx y hy he
      by_contra hn
      obtain ⟨a,_,b,_,_,_,h⟩ := separate x hx y hy hn
      simp [he] at h
      exact (mul_pos hr ht).not_ge h
    refine ⟨T.image G,?_,?_,?_⟩
    · rw [Finset.card_image_of_injOn hiG, Finset.card_product,hs,Finset.card_range,pow_succ]
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hu
      obtain ⟨hu1,hu2⟩ := hs' _ h1
      refine ⟨V.add_mem hu1.1 (V.smul_mem _ hv),?_⟩
      apply le_trans (norm_add_le _ _)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (u.2:ℝ)*r),
        Nat.cast_add_one]
      have h : (u.2:ℝ) < J := by exact_mod_cast Finset.mem_range.mp h2
      linarith only [hu2,mul_le_mul_of_nonneg_left hv' (show 0 ≤ (u.2:ℝ)*r by positivity),
        mul_le_mul_of_nonneg_right h.le hr.le]
    · intro x hx y hy he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact separate _ ha _ hb (fun h => he (congrArg G h))
lemma embed_add (a b : Grid n) : embed (a+b) = embed a + embed b := by
  ext
  simp [embed]

def gridBox (n : ℕ) (R : ℝ) : Finset (Grid n) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(⌊R⌋₊:ℤ)) ⌊R⌋₊)

lemma in_gridBox (x : Grid n) (R : ℝ) (h : ‖embed x‖ ≤ R) :
    x ∈ gridBox n R := by
  rw [gridBox,Fintype.mem_piFinset]
  intro i
  have he := (norm_le_pi_norm (embed x) i).trans h
  have hn : ((x i).natAbs:ℝ) ≤ R := by simpa [embed] using he
  have h' := Nat.le_floor hn
  rw [Finset.mem_Icc]
  omega

lemma gridBox_card (R : ℝ) (hr : 1 ≤ R) :
    ((gridBox n R).card:ℝ) ≤ (3*R)^n := by
  simp [gridBox,Fintype.card_piFinset,Int.card_Icc,sub_neg_eq_add]
  rw [show ((⌊R⌋₊:ℤ)+1+⌊R⌋₊).toNat = 2*⌊R⌋₊+1 by omega]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (show 0 ≤ R by linarith)]) _

abbrev Shape (n : ℕ) := Domain n ≃ₗ[ℝ] Domain n

variable {L : Shape n}

def coord (L : Shape n) (h : Grid n) := L.symm (embed h)

lemma coord_add (L : Shape n) (h j : Grid n) : coord L (h+j) = coord L h + coord L j := by
  simp only [coord,embed_add,map_add]

lemma coord_sub (L : Shape n) (h j : Grid n) : coord L (h-j) = coord L h - coord L j := by
  simp only [coord,embed_sub,map_sub]

def lattice (L : Shape n) (r : ℝ) : Finset (Grid n) :=
  (gridBox n (‖L.toLinearMap.toContinuousLinearMap‖*r)).filter fun h => ‖coord L h‖ ≤ r

lemma lattice_iff {h : Grid n} {r : ℝ} : h ∈ lattice L r ↔ ‖coord L h‖ ≤ r := by
  refine ⟨fun hw => (Finset.mem_filter.mp hw).2,fun hw => Finset.mem_filter.mpr ⟨?_,hw⟩⟩
  apply in_gridBox
  have hh := L.toLinearMap.toContinuousLinearMap.le_opNorm (coord L h)
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  simpa [coord] using hh

lemma lattice_pos {r : ℝ} (hr : 0 ≤ r) : 0 < ((lattice L r).card:ℝ) := by
  have he : embed (0 : Grid n) = 0 := by ext; simp [embed]
  exact_mod_cast Finset.card_pos.mpr (show (lattice L r).Nonempty from
    ⟨0,lattice_iff.mpr (by simpa [coord,he])⟩)

lemma fibers {X Y : Type} [DecidableEq Y] (f : X → Y)
    (s : Finset X) (t : Finset Y) (ht : ∀ x ∈ s, f x ∈ t)
    (U A : ℝ) (_hp : 0 ≤ A)
    (h : ∀ y ∈ t, (((s.filter fun x => f x = y).card:ℝ) * A ≤ U)) :
    (s.card:ℝ) * A ≤ (t.card:ℝ) * U := by
  have he := Finset.card_eq_sum_card_fiberwise (s:=s) (t:=t) (f:=f) ht
  rw [he,Nat.cast_sum,Finset.sum_mul]
  simpa using Finset.sum_le_sum h

lemma lattice_double {r a : ℝ} (hr : 0 < r) (ha : 1 ≤ a) :
    ((lattice L (a*r)).card:ℝ) ≤ (9*a)^n * (lattice L r).card := by
  let s := lattice L (a*r)
  let f := fun x : Grid n => snap ((2/r) • coord L x)
  have hi (x) (hx : x ∈ s) : f x ∈ gridBox n (3*a) := by
    apply in_gridBox
    have ht := norm_le_norm_sub_add (embed (f x)) ((2/r) • coord L x)
    apply ht.trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2/r)]
    have hh := mul_le_mul_of_nonneg_left (lattice_iff.mp hx) (show 0 ≤ 2/r by positivity)
    rw [show 2/r*(a*r) = 2*a by field_simp] at hh
    exact (add_le_add (snap_error _) hh).trans (by linarith)
  have hh : s.card ≤ (lattice L r).card * (gridBox n (3*a)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (s:=s) (f:=f) hi
    intro y hy
    let u := s.filter fun x => f x = y
    by_cases hu : u.Nonempty
    · obtain ⟨v,hv⟩ := hu
      apply Finset.card_le_card_of_injOn (fun x => x-v)
      · intro x hx
        have h1 := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hv).2.symm
        have h2 : ‖(2/r) • (coord L x - coord L v)‖ ≤ 1+1 := by
          rw [smul_sub]
          have ha' := norm_sub_le_norm_sub_add_norm_sub ((2/r) • coord L x) (embed (f x))
            ((2/r) • coord L v)
          apply ha'.trans
          rw [norm_sub_rev _ (embed (f x))]
          refine add_le_add (snap_error _) ?_
          rw [h1]
          exact snap_error _
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2/r),
          div_mul_eq_mul_div,div_le_iff₀ hr,← coord_sub] at h2
        exact lattice_iff.mpr (by linarith)
      · exact fun _ _ _ _ he => sub_left_injective he
    · rw [show (s.filter fun x => f x = y) = ∅ from Finset.not_nonempty_iff_eq_empty.mp hu]
      simp
  have hg := gridBox_card (n:=n) (3*a) (by linarith)
  rw [show 3*(3*a)=9*a by ring] at hg
  rw [mul_comm ((9*a)^n)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))
  exact_mod_cast hh

def mass (L : Shape n) : ℝ := (lattice L 1).card

lemma mass_pos (L : Shape n) : 0 < mass L := lattice_pos (by norm_num)

lemma lattice_size (L : Shape n) {a : ℝ} (ha : 1 ≤ a) :
    ((lattice L a).card:ℝ) ≤ (9*a)^n * mass L := by
  simpa [mass] using lattice_double (L:=L) (by norm_num : (0:ℝ)<1) ha

def latConst (n : ℕ) (A : ℝ) : ℝ := (9*(A+1))^n * 18^n

lemma small_cells {r A : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ha : 1 ≤ A)
    (E : Finset (Grid n)) (he : ∀ x ∈ E, ‖coord L x‖ ≤ A) (J : ℕ)
    (pack : ∀ x₀ ∈ E, ∃ (S : Finset (Domain n)) (g : Domain n → Grid n),
      S.card = J ∧ (∀ v ∈ S, ‖coord L (g v)‖ ≤ r) ∧
      ∀ x ∈ E, ‖coord L x-coord L x₀‖ ≤ 2*r →
      ∀ y ∈ E, ‖coord L y-coord L x₀‖ ≤ 2*r →
      ∀ v ∈ S, ∀ w ∈ S, x-y = g v-g w → v=w) :
    (E.card:ℝ)*J ≤ latConst n A * mass L := by
  classical
  let U := lattice L r
  let D := lattice L (A+1)
  let f : Grid n × Grid n → Grid n := fun x => x.1 + x.2
  have h : (E ×ˢ U).card * J ≤ (lattice L (2*r)).card * D.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f:=f) (t:=D) (by
      intro x hx
      obtain ⟨hx,hu⟩ := Finset.mem_product.mp hx
      apply lattice_iff.mpr
      rw [show f x = x.1+x.2 by rfl,coord_add]
      exact (norm_add_le _ _).trans (add_le_add (he _ hx) ((lattice_iff.mp hu).trans hr'))),
      Finset.sum_mul,mul_comm _ D.card,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro y _
    let P := (E ×ˢ U).filter fun x => f x = y
    by_cases hp : P.Nonempty
    · obtain ⟨p,hp⟩ := hp
      have spec (x : Grid n × Grid n) (hx : x ∈ P) :
          x.1 ∈ E ∧ ‖coord L x.2‖ ≤ r ∧ x.1 + x.2 = y := by
        obtain ⟨hu,ht⟩ := Finset.mem_filter.mp hx
        exact ⟨(Finset.mem_product.mp hu).1,lattice_iff.mp (Finset.mem_product.mp hu).2,ht⟩
      have near (x) (hx : x ∈ P) : ‖coord L x.1 - coord L p.1‖ ≤ 2*r := by
        have ht : x.1 - p.1 = p.2 - x.2 := by
          rw [sub_eq_sub_iff_add_eq_add,add_comm p.2]
          exact (spec x hx).2.2.trans (spec p hp).2.2.symm
        rw [← coord_sub,ht,coord_sub,two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (spec p hp).2.1 (spec x hx).2.1)
      obtain ⟨S,g,hs,hg,hi⟩ := pack p.1 (spec p hp).1
      rw [← hs,← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun t => t.1.2 + g t.2)
      · intro t ht
        obtain ⟨hx,hv⟩ := Finset.mem_product.mp ht
        apply lattice_iff.mpr
        rw [coord_add,two_mul]
        exact (norm_add_le _ _).trans (add_le_add (spec _ hx).2.1 (hg _ hv))
      · rintro ⟨x,v⟩ hx ⟨z,w⟩ hz h'
        obtain ⟨hx,hv⟩ := Finset.mem_product.mp hx
        obtain ⟨hz,hw⟩ := Finset.mem_product.mp hz
        change x.2 + g v = z.2 + g w at h'
        have h1 := (spec x hx).2.2.trans (spec z hz).2.2.symm
        have h2 : x.1-z.1 = g v-g w := by
          rw [sub_eq_sub_iff_add_eq_add]
          apply add_left_cancel (a:=x.2)
          calc
            _ = x.1+x.2+g w := by abel
            _ = z.1+(z.2+g w) := by rw [h1,add_assoc]
            _ = _ := by rw [← h']; abel
        have h3 := hi x.1 (spec _ hx).1 (near _ hx) z.1 (spec _ hz).1 (near _ hz) v hv w hw h2
        subst w
        have h4 := add_right_cancel h'
        rw [h4] at h1
        exact Prod.ext (Prod.ext (add_right_cancel h1) h4) rfl
    · change P.card * J ≤ _
      simp [Finset.not_nonempty_iff_eq_empty.mp hp]
  rw [Finset.card_product] at h
  apply le_of_mul_le_mul_right _ (lattice_pos (L:=L) hr.le)
  have h1 := lattice_double (L:=L) hr (by norm_num : (1:ℝ) ≤ 2)
  norm_num at h1
  have h2 := lattice_size L (show 1 ≤ A+1 by linarith)
  have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  unfold latConst
  have h4 : (E.card:ℝ)*U.card*J ≤ ((lattice L (2*r)).card:ℝ) * D.card := by exact_mod_cast h
  unfold D U at h4
  linarith only [h4,h3]

variable {C Z : ℝ}

def Fits (L : Shape n) (T C : ℝ) : Prop :=
  ∀ x, T*‖L.symm x‖ ≤ C*‖x‖

def displace (L : Shape n) (v : Domain n) := snap (L v)

lemma displace_error (hl : Fits L T C) (hc : 1 ≤ C) (v : Domain n) :
    T * ‖coord L (displace L v) - v‖ ≤ C := by
  have h := (hl (embed (snap (L v))-L v)).trans
    (mul_le_of_le_one_right (show 0 ≤ C by linarith) (snap_error _))
  rw [map_sub,LinearEquiv.symm_apply_apply] at h
  exact h

lemma displace_size (hl : Fits L T C) (ht : 0 < T) (hc : 1 ≤ C) (v : Domain n)
    (hv : T*‖v‖ + C ≤ T*r) : ‖coord L (displace L v)‖ ≤ r := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [hv,displace_error hl hc v,mul_le_mul_of_nonneg_left
    (norm_le_norm_sub_add (coord L (displace L v)) v) ht.le]

lemma displace_eq (hl : Fits L T C) (ht : 0 < T) (hc : 1 ≤ C)
    {x y : Grid n} {v w : Domain n}
    (he : x-y = displace L v-displace L w) :
    T*‖(v-w)-(coord L x - coord L y)‖ ≤ 2*C := by
  rw [← coord_sub,he,coord_sub,norm_sub_rev,sub_sub_sub_comm]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le).trans
  rw [mul_add,two_mul]
  exact add_le_add (displace_error hl hc _) (displace_error hl hc _)

def stride (n : ℕ) (C : ℝ) := 64*((n:ℝ)+1)*C^2

lemma stride_pos (n : ℕ) (hc : 1 ≤ C) : 0 < stride n C := by
  have hp : 0 < C := by linarith
  unfold stride
  positivity

lemma low_test (hl : Fits L T C) (ht : 0 < T) (hc : 1 ≤ C)
    (hf : BoundedTensor F T) (hb : 1 ≤ β)
    {x y : Grid n} {v w a b : Domain n} (ha : ‖a‖ ≤ 1) (hbb : ‖b‖ ≤ 1)
    (hx : |F (coord L x) a ⬝ᵥ b| ≤ 24*n*β)
    (hy : |F (coord L y) a ⬝ᵥ b| ≤ 24*n*β)
    (he : x-y = displace L v-displace L w) :
    |F (v-w) a ⬝ᵥ b| < stride n C * β / T * (T/C) := by
  have hcp : 0 < C := by linarith
  have hbp : 0 < β := by linarith
  let u := (v-w)-(coord L x - coord L y)
  have hu : ‖F u a‖ ≤ 2*C := (hf _ _).trans
    (by simpa using mul_le_mul (displace_eq hl ht hc he) ha (norm_nonneg a) (by positivity))
  have hu' : |F u a ⬝ᵥ b| ≤ (n:ℝ)*(2*C) :=
    (dot_upper _ _).trans (by simpa using mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)) hbb (norm_nonneg b) (by positivity))
  change |slice F a b u| ≤ _ at hu'
  unfold u at hu'
  rw [map_sub,map_sub _ (coord L x)] at hu'
  change |slice F a b (coord L x)| ≤ _ at hx
  change |slice F a b (coord L y)| ≤ _ at hy
  change |slice F a b (v-w)| < _
  have h1 := abs_sub_le (slice F a b (coord L x)) 0 (slice F a b (coord L y))
  simp only [sub_zero,zero_sub,abs_neg] at h1
  rw [show stride n C * β / T * (T/C) = 64*((n:ℝ)+1)*C*β by unfold stride;field_simp]
  have h2 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hbp.le hc) (Nat.cast_nonneg n)
  have h3 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hcp.le hb) (Nat.cast_nonneg n)
  linarith only [abs_sub_abs_le_abs_sub (slice F a b (v-w))
    (slice F a b (coord L x)-slice F a b (coord L y)),hu',h1,hx,hy,h2,h3,mul_pos hcp hbp,mul_nonneg (Nat.cast_nonneg n) (mul_pos hcp hbp).le]

lemma low_set (hl : Fits L T C) (ht : 0 < T) (hc : 1 ≤ C)
    (hf : BoundedTensor F T) (hs : SymTensor F) {D R : ℕ} (htk : Thick F R (T/C))
    (hd : j + D ≤ R) (hb : 1 ≤ β) (ha : 2*(n+1:ℝ)*β ≤ α)
    (hr : 2*(n+1:ℝ)*β ≤ r) (hr' : r^2 ≤ α*β) (hrt : r ≤ T)
    (J : ℕ) (hj : 2*(D*J*stride n C*β + C) ≤ r)
    (E : Finset (Grid n)) (he : ∀ x ∈ E, ‖coord L x‖ ≤ C ∧
      RankAt (F (coord L x)) j α ∧ ¬ RankAt (F (coord L x)) (j+1) β) :
    (E.card:ℝ)*(J^D:ℕ) ≤ latConst n C * mass L := by
  have hcp : 0 < C := by linarith
  have hbp : 0 < β := by linarith
  have hrp : 0 < r := by linarith [mul_nonneg (Nat.cast_nonneg n) hbp.le]
  have hsp := stride_pos n hc
  apply small_cells (r:=r/(2*T)) (by positivity) (by rw [div_le_iff₀ (by positivity)];linarith)
    hc E (fun x hx => (he x hx).1)
  intro x₀ hx₀
  obtain ⟨W,hw,hw'⟩ := near_rank_set hf hs ht hbp ha hr hr'
    (he x₀ hx₀).2.1 (he x₀ hx₀).2.2
  obtain ⟨S,hs,hb',hg⟩ := thick_grid (div_pos ht hcp) htk D J
    (by positivity : 0 < stride n C * β/T) W (by omega)
  refine ⟨S,displace L,hs,?_,?_⟩
  · intro v hv
    apply displace_size hl ht hc
    have h1 := (hb' _ hv).2
    rw [← mul_div_assoc,le_div_iff₀ ht] at h1
    rw [show T*(r/(2*T)) = r/2 by field_simp]
    linarith only [h1,hj]
  · intro x hx hx' y hy hy' v hv w hw he'
    by_contra hn
    obtain ⟨a,ha,b,hb,ha',hb',hab⟩ := hg v hv w hw hn
    have near (x) (hx : x ∈ E) (hx' : ‖coord L x-coord L x₀‖ ≤ 2*(r/(2*T))) :=
      hw' (coord L x) (he _ hx).2.1 (he _ hx).2.2 (by
        rw [show 2*(r/(2*T))=r/T by field_simp,le_div_iff₀ ht] at hx'
        rwa [mul_comm]) a ha b hb ha' hb'
    exact hab.not_gt (low_test hl ht hc hf (by assumption) ha' hb' (near _ hx hx') (near _ hy hy') he')

lemma high_test (hl : Fits L T C) (ht : 0 < T) (hc : 1 ≤ C)
    (hf : BoundedTensor F T) (hz : 1 ≤ Z) (hx : ‖x‖ ≤ C)
    {a b : Grid n} {v w : Domain n}
    (hy : ‖F x (coord L a) - F x (coord L b)‖ ≤ 2*C*Z)
    (he : a-b = displace L v-displace L w) :
    ‖F x (v-w)‖ < stride n C * Z := by
  have hcp : 0 < C := by linarith
  let u := (v-w)-(coord L a - coord L b)
  have hu : ‖F x u‖ ≤ C * (2*C) := by
    apply (hf _ _).trans
    rw [mul_comm T,mul_assoc]
    exact mul_le_mul hx (displace_eq hl ht hc he) (by positivity) hcp.le
  unfold u at hu
  rw [map_sub,map_sub _ (coord L a)] at hu
  have h1 := norm_le_norm_sub_add (F x (v-w)) (F x (coord L a)-F x (coord L b))
  have h2 := le_mul_of_one_le_right (sq_nonneg C) hz
  have h3 := mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith) (show 0 ≤ Z by linarith)
  unfold stride
  have hzp : 0 < Z := by linarith
  have h4 := mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ C^2*Z by positivity)
  linarith only [hu,hy,h1,h2,h3,h4,mul_pos hcp (show 0 < Z by linarith)]

lemma high_set (hl : Fits L T C) (ht : 2*C ≤ T) (hc : 1 ≤ C)
    (hf : BoundedTensor F T) (hz : 1 ≤ Z) (hx : ‖x‖ ≤ C)
    (ha : 0 < α) (hh : RankAt (F x) j α)
    (J : ℕ) (hj : 2*(j*J*stride n C*Z) ≤ α)
    (E : Finset (Grid n)) (he : ∀ y ∈ E, ‖coord L y‖ ≤ C)
    (he' : ∀ a ∈ E, ∀ b ∈ E, ‖F x (coord L a) - F x (coord L b)‖ ≤ 2*C*Z) :
    (E.card:ℝ)*(J^j:ℕ) ≤ latConst n C * mass L := by
  have htp : 0 < T := by linarith
  have hzp : 0 < Z := by linarith
  have hsp := stride_pos n hc
  apply small_cells (r:=1) (by norm_num) (by norm_num) hc E he
  intro _ _
  obtain ⟨V,hd,hv⟩ := hh
  obtain ⟨S,hs,hs',sep⟩ := grid_pack j J (by positivity : 0 < stride n C * Z/α) V hd
  refine ⟨S,displace L,hs,?_,?_⟩
  · intro v hv
    apply displace_size hl htp hc
    have h1 := (hs' _ hv).2
    rw [← mul_div_assoc,le_div_iff₀ ha] at h1
    have ht' : ‖v‖ ≤ 1/2 := by
      apply le_of_mul_le_mul_right _ ha
      linarith only [hj,h1]
    linarith only [mul_le_mul_of_nonneg_left ht' htp.le,ht]
  · intro a ha' _ b hb _ v hv' w hw heq
    by_contra hn
    have h1 := sep _ hv' _ hw hn
    rw [div_le_iff₀ ha,mul_comm _ α] at h1
    exact (h1.trans (hv _ (V.sub_mem (hs' _ hv').1 (hs' _ hw).1))).not_gt
      (high_test hl htp hc hf hz hx (he' _ ha' _ hb) heq)

def steps (m : ℕ) := (m-1)*m

def gridScale (n m : ℕ) (C : ℝ) :=
  2*((n:ℝ)+1)+2*C+2*((steps m:ℝ)+m)*stride n C

def cut (T Z : ℝ) (j : ℕ) := T / (Z^2)^j

structure Separation (n m J : ℕ) (C Z T : ℝ) : Prop where
  one : 1 ≤ Z
  dim : 2*((n:ℝ)+1) ≤ Z
  thick : 2*C ≤ T
  grid : 2*((steps m:ℝ)*J*stride n C + C) ≤ Z
  grid' : 2*((m:ℝ)*(J^(m-1):ℕ)*stride n C*Z) ≤ cut T Z m
  cut_one : 1 ≤ cut T Z m
  param : J ≤ Z

lemma separation_make {m J : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ J) (hc : 1 ≤ C)
    (he : Z = gridScale n m C * J) (ht : Z^(3*m) ≤ T) : Separation n m J C Z T := by
  have hp := stride_pos n hc
  have hcp : 0 < C := by linarith
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hs : 2*((n:ℝ)+1)+2*C ≤ gridScale n m C := by unfold gridScale; simp only [le_add_iff_nonneg_right]; positivity
  have hs' : 1 ≤ gridScale n m C := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h1 : gridScale n m C ≤ Z := he ▸ le_mul_of_one_le_right (by linarith) hj'
  have hz : 1 ≤ Z := hs'.trans h1
  have hzp : 0 < Z := by linarith
  have hzj : (J:ℝ) ≤ Z := by rw [he]; exact le_mul_of_one_le_left (by positivity) hs'
  have hcut : Z^m ≤ cut T Z m := by
    rw [cut,le_div_iff₀ (by positivity),← pow_mul,← pow_add,show m+2*m = 3*m by omega]
    exact ht
  refine ⟨hz,by linarith,?_,?_,?_,(one_le_pow₀ hz).trans hcut,hzj⟩
  · apply le_trans _ ((le_self_pow₀ hz (show 3*m ≠ 0 by omega)).trans ht)
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · rw [he]
    unfold gridScale
    linarith only [le_mul_of_one_le_right hcp.le hj',
      show 0 ≤ ((n:ℝ)+1)*J by positivity,show 0 ≤ (m:ℝ)*J*stride n C by positivity]
  · apply le_trans _ hcut
    have h2 : 2*(m:ℝ)*stride n C * J ≤ Z := by
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg J)
      unfold gridScale
      linarith only [show 0 ≤ (steps m:ℝ)*stride n C by positivity,hcp,Nat.cast_nonneg (α:=ℝ) n]
    push_cast
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg J) hzj (m-2)
    rw [show m-1 = m-2+1 by omega,pow_succ]
    have h4 := mul_le_mul h2 h3 (by positivity) hzp.le
    have h5 := mul_le_mul_of_nonneg_right h4 hzp.le
    rw [mul_assoc Z _ Z,← pow_succ,← pow_succ',show m-2+1+1=m by omega] at h5
    linarith only [h5]

variable {m J : ℕ}

lemma cut_mono (hz : 1 ≤ Z) (ht : 0 ≤ T) {i j : ℕ} (hij : i ≤ j) : cut T Z j ≤ cut T Z i := by
  have hp : 0 < Z := by linarith
  exact div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_right₀ (one_le_pow₀ hz) hij)

lemma classified (T Z : ℝ) (M : Operator n) (m : ℕ) :
    ∃ j, j ≤ m ∧ RankAt M j (cut T Z j) ∧
      (j < m → ¬ RankAt M (j+1) (cut T Z (j+1))) := by
  induction m with
  | zero => exact ⟨0,le_rfl,rank_zero _ _,by omega⟩
  | succ m ih =>
    by_cases h : RankAt M (m+1) (cut T Z (m+1))
    · exact ⟨m+1,le_rfl,h,by omega⟩
    obtain ⟨j,hj,hh,hl⟩ := ih
    refine ⟨j,by omega,hh,fun _ => ?_⟩
    rcases lt_or_eq_of_le hj with h'|rfl
    · exact hl h'
    · exact h

lemma low_class (hl : Fits L T C) (hc : 1 ≤ C)
    (hf : BoundedTensor F T) (hs : SymTensor F) (htk : Thick F (m+steps m) (T/C))
    (hp : Separation n m J C Z T) (hj : j < m)
    (E : Finset (Grid n)) (he : ∀ x ∈ E, ‖coord L x‖ ≤ C ∧
      RankAt (F (coord L x)) j (cut T Z j) ∧
      ¬ RankAt (F (coord L x)) (j+1) (cut T Z (j+1))) :
    (E.card:ℝ)*(J^steps m:ℕ) ≤ latConst n C * mass L := by
  have ht : 0 < T := by linarith [hp.thick]
  let b := cut T Z (j+1)
  have hb : 1 ≤ b := hp.cut_one.trans (cut_mono hp.one ht.le hj)
  have hbp : 0 < b := by linarith
  have hz := hp.one
  have hzp : 0 < Z := by linarith
  have heq : cut T Z j = Z^2 * b := by
    unfold b cut
    rw [pow_succ (Z^2) j]
    field_simp
  apply low_set (r:=Z*b) hl ht hc hf hs htk (by omega) hb _ _ _ _ J _ E he
  · rw [heq]
    exact mul_le_mul_of_nonneg_right (hp.dim.trans (by nlinarith)) hbp.le
  · exact mul_le_mul_of_nonneg_right hp.dim hbp.le
  · rw [heq]
    exact le_of_eq (by ring)
  · have hu := cut_mono hp.one ht.le (Nat.zero_le j)
    rw [heq,show cut T Z 0=T by simp [cut]] at hu
    exact (mul_le_mul_of_nonneg_right (show Z ≤ Z^2 by nlinarith) hbp.le).trans hu
  · linarith only [mul_le_mul_of_nonneg_right hp.grid hbp.le,le_mul_of_one_le_right
      (show 0 ≤ C by linarith) hb]

lemma high_class (hl : Fits L T C) (hc : 1 ≤ C)
    (hf : BoundedTensor F T) (hp : Separation n m J C Z T)
    (hx : ‖x‖ ≤ C) (hh : RankAt (F x) m (cut T Z m))
    (E : Finset (Grid n)) (he : ∀ y ∈ E, ‖coord L y‖ ≤ C)
    (he' : ∀ a ∈ E, ∀ b ∈ E, ‖F x (coord L a) - F x (coord L b)‖ ≤ 2*C*Z) :
    (E.card:ℝ)*(J^steps m:ℕ) ≤ latConst n C * mass L := by
  rw [steps,pow_mul]
  exact high_set hl hp.thick hc hf hp.one hx (by linarith [hp.cut_one]) hh _ hp.grid' E he he'

def cubeConst (n m : ℕ) (C : ℝ) := (m+1:ℝ)*(9*C)^n*latConst n C

/- Classify the first lattice shift by rank at a sequence of thresholds.
For high rank, pack the second shifts along the large directions. For low
rank, pack the first shifts using the restriction of the cubic tensor.
The two grids both have J^((m-1)m) points. -/
lemma sublevel (hl : Fits L T C) (hc : 1 ≤ C)
    (hf : BoundedTensor F T) (hs : SymTensor F) (htk : Thick F (m+steps m) (T/C))
    (hp : Separation n m J C Z T) (z : Domain n)
    (E : Finset (Grid n × Grid n)) (he : ∀ x ∈ E, ‖coord L x.1‖ ≤ C ∧
      ‖coord L x.2‖ ≤ C ∧ ‖F (coord L x.1) (coord L x.2) - z‖ ≤ C*Z) :
    (E.card:ℝ)*(J:ℝ)^steps m ≤ cubeConst n m C * mass L ^ 2 := by
  classical
  let B := lattice L C
  let A := latConst n C * mass L
  have hc' : 0 < C := by linarith
  have hm := mass_pos L
  have ha : 0 ≤ A := by unfold A latConst; positivity
  choose f h1 h2 h3 using fun x : Grid n => classified T Z (F (coord L x)) m
  let g := fun x : Grid n × Grid n => f x.1
  have hmap (x) (_ : x ∈ E) : g x ∈ Finset.range (m+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (h1 x.1))
  have hsub (i) (hi : i ∈ Finset.range (m+1)) :
      ((E.filter fun x => g x = i).card:ℝ) * (J:ℝ)^steps m ≤ (B.card:ℝ) * A := by
    let U := E.filter fun x => g x = i
    have hU (x) (hx : x ∈ U) : x ∈ E ∧ f x.1 = i := Finset.mem_filter.mp hx
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) with hi'|hi'
    · let S := U.image Prod.fst
      have hs' := low_class hl hc hf hs htk hp hi' S (by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hy,heq⟩ := hU y hy
        rw [← heq]
        exact ⟨(he _ hy).1,h2 _,h3 _ (by omega)⟩)
      push_cast at hs'
      have hu : U ⊆ S ×ˢ B := fun x hx => Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hx,lattice_iff.mpr (he _ (hU _ hx).1).2.1⟩
      have hle := Finset.card_le_card hu
      rw [Finset.card_product] at hle
      have ht : (U.card:ℝ) ≤ (S.card:ℝ) * B.card := by exact_mod_cast hle
      apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (J:ℝ)^steps m)).trans
      rw [mul_comm (S.card:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg _)
    · subst i
      apply fibers Prod.fst U B (fun x hx => lattice_iff.mpr (he _ (hU _ hx).1).1) _ _ (by positivity)
      intro x hx
      let W := U.filter fun y => y.1 = x
      by_cases hw : W.Nonempty
      · obtain ⟨p,hp'⟩ := hw
        have hh : f x = m := (congrArg f (Finset.mem_filter.mp hp').2.symm).trans
          (hU p (Finset.mem_filter.mp hp').1).2
        have hh' := h2 x
        rw [hh] at hh'
        have spec (y) (hy : y ∈ W.image Prod.snd) :
            ‖coord L y‖ ≤ C ∧ ‖F (coord L x) (coord L y) - z‖ ≤ C*Z := by
          obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨ht,heq⟩ := Finset.mem_filter.mp ht
          rw [← heq]
          exact (he _ (hU _ ht).1).2
        have hb := high_class hl hc hf hp (lattice_iff.mp hx) hh' (W.image Prod.snd)
          (fun y hy => (spec y hy).1) (by
            intro a ha b hb
            apply (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
            rw [norm_sub_rev z, mul_assoc, two_mul]
            exact add_le_add (spec a ha).2 (spec b hb).2)
        have hw' : Set.InjOn Prod.snd (↑W : Set (Grid n × Grid n)) :=
          fun _ ha _ hb h => Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h
        rw [Finset.card_image_of_injOn hw',Nat.cast_pow] at hb
        exact hb
      · change (W.card:ℝ) * _ ≤ A
        simpa [Finset.not_nonempty_iff_eq_empty.mp hw]
  apply (fibers g E _ hmap _ _ (by positivity) hsub).trans
  rw [Finset.card_range,Nat.cast_add_one]
  have h4 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (lattice_size L hc) ha) (show 0 ≤ (m:ℝ)+1 by positivity)
  apply h4.trans
  unfold A cubeConst
  exact le_of_eq (by ring)

def tagBound (n : ℕ) (C : ℝ) := 1 + n*C^3 + C^2
def modularConst (n m : ℕ) (C : ℝ) := (3*tagBound n C)^n * cubeConst n m C
def dualVec (L : Shape n) (b : Grid n) : Domain n :=
  fun i => embed b ⬝ᵥ L (Pi.single i 1)

def modClose (L : Shape n) (v : Domain n) (b : Grid n) (Y : ℝ) :=
  ∀ t, |v ⬝ᵥ L.symm t - embed b ⬝ᵥ t| ≤ Y * ‖L.symm t‖

lemma mod_close {Y : ℝ} (hy : 0 ≤ Y) {v : Domain n} {b : Grid n}
    (h : modClose L v b Y) : ‖v - dualVec L b‖ ≤ Y := by
  apply (pi_norm_le_iff_of_nonneg hy).mpr
  intro i
  have ht := h (L (Pi.single i 1))
  simpa [dualVec,Pi.norm_single,dotProduct_single_one] using ht

lemma tag_bound (hl : Fits L T C) (_ht : 0 < T) (hc : 1 ≤ C)
    (hj : (J:ℝ) ≤ T) {v : Domain n} (hv : ‖v‖ ≤ T*C*C) {b : Grid n}
    (h : modClose L v b (C*J)) : ‖embed b‖ ≤ tagBound n C := by
  have hcp : 0 < C := by linarith
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ tagBound n C by unfold tagBound; positivity)).mpr
  intro i
  let e : Domain n := Pi.single i 1
  have he : T * ‖L.symm e‖ ≤ C := by simpa [e,Pi.norm_single] using hl e
  have h1 := h e
  have h2 := (dot_upper v (L.symm e)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)) (norm_nonneg _))
  have h3 := abs_sub_abs_le_abs_sub (embed b ⬝ᵥ e) (v ⬝ᵥ L.symm e)
  rw [abs_sub_comm] at h3
  have h4 := mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ)*C^2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hj (norm_nonneg _)).trans he) hcp.le
  rw [Real.norm_eq_abs,← dotProduct_single_one (embed b) i]
  change |embed b ⬝ᵥ e| ≤ _
  unfold tagBound
  linarith only [h1,h2,h3,h4,h5]

lemma modular_sublevel (hl : Fits L T C) (hc : 1 ≤ C)
    (hf : BoundedTensor F T) (hs : SymTensor F) (htk : Thick F (m+steps m) (T/C))
    (hm : 2 ≤ m) (hj : 1 ≤ J) (ht : (gridScale n m C * J)^(3*m) ≤ T)
    (E : Finset (Grid n × Grid n)) (he : ∀ x ∈ E, ‖coord L x.1‖ ≤ C ∧
      ‖coord L x.2‖ ≤ C ∧ ∃ b, modClose L (F (coord L x.1) (coord L x.2)) b (C*J)) :
    (E.card:ℝ)*(J:ℝ)^steps m ≤ modularConst n m C * mass L ^ 2 := by
  classical
  let Z := gridScale n m C * J
  have hcp : 0 < C := by linarith
  have hp : Separation n m J C Z T := separation_make hm hj hc rfl ht
  have ht' : 0 < T := by linarith [hp.thick]
  have hj' := hp.param.trans ((le_self_pow₀ hp.one (show 3*m ≠ 0 by omega)).trans ht)
  choose! f h using fun x hx => (he x hx).2.2
  have hmap (x) (hx : x ∈ E) : f x ∈ gridBox n (tagBound n C) := by
    apply in_gridBox
    apply tag_bound hl ht' hc hj' _ (h x hx)
    apply (hf _ _).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (he x hx).1 ht'.le) (he x hx).2.1
      (norm_nonneg _) (by positivity)
  have hb : 1 ≤ tagBound n C := by unfold tagBound; linarith [sq_nonneg C,show 0 ≤ (n:ℝ)*C^3 by positivity]
  apply (fibers f E _ hmap (cubeConst n m C * mass L^2) _ (by positivity) (by
    intro b _
    apply sublevel hl hc hf hs htk hp (dualVec L b)
    intro x hx
    obtain ⟨hx,heq⟩ := Finset.mem_filter.mp hx
    refine ⟨(he _ hx).1,(he _ hx).2.1,?_⟩
    rw [← heq]
    exact (mod_close (by positivity) (h _ hx)).trans (mul_le_mul_of_nonneg_left hp.param hcp.le))).trans
  rw [modularConst,mul_assoc]
  apply mul_le_mul_of_nonneg_right (gridBox_card _ hb)
  unfold cubeConst latConst
  positivity

def invDeg (n m : ℕ) := (2*n+1)*m*384
def invConst (n : ℕ) (C K : ℝ) : ℝ :=
  (2*(8*n*(64*(n+1:ℝ)*C*(8*K^2))^2+1)+1)^n * (8*K^2)

variable {m : ℕ} {C K t b : ℝ}

lemma inv_parameter (hk : 1 ≤ K) (hm : 1 ≤ m)
    (ht : 1 ≤ t) (hb : b = (t^(2*n+1))^m) :
    K * (8*(1/(8*K^2*t)))^invDeg n m * (K*b^384) ≤ 1 := by
  have hkp : 0 < K := by linarith
  have htp : 0 < t := by linarith
  have he : b^384 = t^invDeg n m := by rw [hb,← pow_mul,← pow_mul, invDeg,Nat.mul_assoc]
  rw [he,mul_mul_mul_comm,← mul_pow,show 8*(1/(8*K^2*t))*t = 1/K^2 by field_simp,
    div_pow,one_pow,← sq,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  apply le_self_pow₀ (one_le_pow₀ hk)
  unfold invDeg
  positivity

lemma inv_scale (n : ℕ) (hk : 1 ≤ K) (hc : 1 ≤ C) (ht : 1 ≤ t) :
    ∃ (τ : ℝ) (J : ℕ), 0 < τ ∧ C*τ ≤ 1/(8*K^2*t) ∧ n*τ ≤ 1/64 ∧
      4*(2/τ^2)*n < J ∧ (2*(J:ℝ)+1)^n * (8*K^2*t) ≤ invConst n C K * t^(2*n+1) := by
  have hkp : 0 < K := by linarith
  have hcp : 0 < C := by linarith
  have htp : 0 < t := by linarith
  let U := 64*(n+1:ℝ)*C*(8*K^2)
  have hu : 0 < U := by unfold U; positivity
  let J := ⌊8*n*U^2*t^2⌋₊+1
  refine ⟨1/(U*t),J,by positivity,?_,?_,?_,?_⟩
  · unfold U
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · have hu' : 64*(n:ℝ) ≤ U := by
      apply le_trans (show 64*(n:ℝ) ≤ 64*(n+1:ℝ) by linarith)
      unfold U
      rw [mul_assoc _ C]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hc (by nlinarith))
    have htt := hu'.trans (le_mul_of_one_le_right hu.le ht)
    field_simp
    linarith
  · rw [show 4*(2/(1/(U*t))^2)*n = 8*n*U^2*t^2 by field_simp;ring]
    unfold J
    push_cast
    exact Nat.lt_floor_add_one _
  · have h1 : 2*(J:ℝ)+1 ≤ (2*(8*n*U^2+1)+1)*t^2 := by
      unfold J
      push_cast
      linarith only [Nat.floor_le (show 0 ≤ 8*n*U^2*t^2 by positivity),one_le_pow₀ (n:=2) ht]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 n) (by positivity))
    rw [mul_pow,← pow_mul,pow_succ t (2*n)]
    change _ ≤ (2*(8*n*U^2+1)+1)^n * (8*K^2) * _
    exact le_of_eq (by ring)

def DiffEstimate (L : Shape n) (N : ℕ) (K P : ℝ) (u : TestSpace n) (R : ℝ) :=
  ∃ f : Grid n → ℂ, Function.HasFiniteSupport f ∧ R = ‖linearSum u f‖ ∧
   ∀ a, (∑ᶠ x, ‖(diffGrid a)^[N] f x‖) ≤
       K * mass L * (P * ‖coord L a‖)^N

lemma inverse_scaled (hm : 1 ≤ m) (hk : 1 ≤ K) (hc : 1 ≤ C)
    (ht : 1 ≤ t) {P R : ℝ} (hp : 0 < P) (hb : b = (t^(2*n+1))^m)
    (hf : ∀ x, P*‖L.symm x‖ ≤ C*‖x‖)
    (u : TestSpace n) (hd : DiffEstimate L (invDeg n m) K P u R)
    (hbig : mass L ≤ R * (K*b^384)) :
    ∃ a : Grid n, ∀ x, |u x - embed a ⬝ᵥ x| ≤ invConst n C K * t^(2*n+1) * (P * ‖L.symm x‖) := by
  have hkp : 0 < K := by linarith
  have hcp : 0 < C := by linarith
  have htp : 0 < t := by linarith
  have hbp : 0 < b := by rw [hb]; positivity
  have hm' := mass_pos L
  obtain ⟨τ,J,htp',ht1,ht2,hj,hj'⟩ := inv_scale n hk hc ht
  obtain ⟨f,hf',rfl,hd⟩ := hd
  let p : Domain n → ℝ := fun x => P * ‖L.symm x‖
  have h1 : K * mass L * (8*(1/(8*K^2*t)))^invDeg n m ≤ ‖linearSum u f‖ := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < K*b^384)
    apply le_trans _ hbig
    rw [mul_comm K (mass L),mul_assoc,mul_assoc]
    apply mul_le_of_le_one_right hm'.le
    rw [← mul_assoc]
    exact inv_parameter hk hm ht hb
  obtain ⟨a,ha⟩ := inverse u f hf' p (by simp [p]) (by
      intro x y
      simp only [p,map_add,← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hp.le)
    (by simp [p]) (by intro c x; simp [p,norm_smul,mul_left_comm])
    (fun x => mul_nonneg hp.le (norm_nonneg _)) (by positivity : 0 < K*mass L) hcp.le hf
    (by positivity : 0 < 1/(8*K^2*t)) htp' ht1 ht2 J hj (invDeg n m)
    (by unfold invDeg;positivity) hd h1
  refine ⟨-a,fun x => ?_⟩
  have he : (u+linFreq a) x = u x - embed (-a) ⬝ᵥ x := by
    simp [linFreq,coordWave,embed,dotProduct,LinearMap.sum_apply,sub_eq_add_neg]
  have hx := ha x
  rw [he,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hx
  apply hx.trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hj' (mul_nonneg hp.le (norm_nonneg _))

open scoped ComplexConjugate

/- Two applications of the correlation identity. A normalized sum at
least b^(-96) forces many resonances. The sublevel estimate for m ≥ 385
then forces the normalized cubic size to be at most a constant times b³. -/
def corr (f : Grid n → ℂ) (h : Grid n) : Grid n → ℂ :=
  fun x => f (x+h) * conj (f x)

def amp (f : Grid n → ℂ) := ‖∑ᶠ x, f x‖

def Supported (f : Grid n → ℂ) (L : Shape n) (C : ℝ) : Prop :=
  ∀ x, f x ≠ 0 → ‖coord L x‖ ≤ C

variable {f : Grid n → ℂ} {C : ℝ}

lemma corr_support (hf : Supported f L C) (h : Grid n) : Supported (corr f h) L C := by
  intro x hx
  exact hf _ (fun h' => hx (by simp [corr,h']))

lemma corr_unit (hf : ∀ x, ‖f x‖ ≤ 1) (h x : Grid n) : ‖corr f h x‖ ≤ 1 := by
  rw [corr,norm_mul,RCLike.norm_conj]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)

lemma amp_sum (hf : Supported f L C)
    : (∑ᶠ x, f x) = ∑ x ∈ lattice L C, f x :=
  finsum_eq_finsetSum_of_support_subset _ (fun _ hx => lattice_iff.mpr (hf _ hx))

lemma amp_bound (hf : Supported f L C) (h : ∀ x, ‖f x‖ ≤ 1) :
    amp f ≤ (lattice L C).card := by
  rw [amp,amp_sum hf]
  apply (norm_sum_le _ _).trans
  simpa using (Finset.sum_le_card_nsmul (lattice L C) (fun x => ‖f x‖) 1 (fun x _ => h x))

lemma difference_sq (hf : Supported f L C) :
    amp f ^ 2 ≤ ∑ h ∈ lattice L (2*C), amp (corr f h) := by
  let S := lattice L C
  let D := lattice L (2*C)
  have hi (x) (hx : x ∈ S) : ∑ h ∈ D, f (x+h) = ∑ᶠ y, f y := by
    have hs : Function.support (fun h => f (x+h)) ⊆ (D : Set (Grid n)) := by
      intro h hh
      apply lattice_iff.mpr
      have ht := hf (x+h) hh
      have h1 := (norm_sub_le (coord L (x+h)) (coord L x)).trans (add_le_add ht (lattice_iff.mp hx))
      simpa [coord_add,two_mul] using h1
    rw [← finsum_eq_finsetSum_of_support_subset _ hs]
    exact finsum_comp_equiv (f:=f) (Equiv.addLeft x)
  have he : (∑ h ∈ D, ∑ᶠ x, corr f h x) = ((amp f ^ 2 : ℝ):ℂ) := by
    simp_rw [amp_sum (corr_support hf _)]
    rw [Finset.sum_comm,amp,Complex.sq_norm,← Complex.mul_conj]
    conv_rhs => rhs; rw [amp_sum hf,map_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [corr,← Finset.sum_mul,hi x hx]
  have hh := norm_sum_le D (fun h => ∑ᶠ x, corr f h x)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hh
  exact hh

lemma difference_fourth (hf : Supported f L C) :
    amp f ^ 4 ≤ ((lattice L (2*C)).card:ℝ) *
      ∑ p ∈ (lattice L (2*C)) ×ˢ (lattice L (2*C)), amp (corr (corr f p.1) p.2) := by
  let D := lattice L (2*C)
  have h := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) (fun h => amp (corr f h))
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [show 4=2*2 by rfl,pow_mul]
  apply ((pow_le_pow_left₀ (by positivity) (difference_sq hf) 2).trans h).trans
  rw [Finset.sum_product]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun x _ => difference_sq (corr_support hf x))) (by positivity)

lemma many {ι : Type} (s : Finset ι) (g : ι → ℝ) {X M B d Y : ℝ}
    (hm : 0 < M) (hb : 0 < B) (hd : 1 ≤ d) (hy : 2*d*B ≤ Y)
    (hs : (s.card:ℝ) ≤ d*X) (hg : ∀ x ∈ s, g x ≤ d*M)
    (hl : X*M ≤ (∑ x ∈ s, g x) * B) :
    X ≤ ((s.filter fun x => M ≤ g x * Y).card:ℝ) * (2*d*B) := by
  have hdp : 0 < d := by linarith
  have hyp : 0 < Y := lt_of_lt_of_le (by positivity) hy
  let E := s.filter fun x => M ≤ g x * Y
  have h1 : (∑ x ∈ s, g x) ≤ (E.card:ℝ) * (d*M) + (s.card:ℝ) * (M/(2*d*B)) := by
    have hi (x) (hx : x ∈ s) : g x ≤ (if M ≤ g x*Y then d*M else 0) + M/(2*d*B) := by
      split
      · exact (hg x hx).trans (le_add_of_nonneg_right (by positivity))
      · rw [zero_add]
        exact (le_of_lt ((lt_div_iff₀ hyp).mpr (lt_of_not_ge (by assumption)))).trans
          (div_le_div_of_nonneg_left hm.le (by positivity) hy)
    apply (Finset.sum_le_sum hi).trans
    simp [Finset.sum_add_distrib,← Finset.sum_filter,E]
  have h2 := mul_le_mul_of_nonneg_right
    (h1.trans (add_le_add_right (mul_le_mul_of_nonneg_right hs
       (by positivity : 0 ≤ M/(2*d*B))) _)) hb.le
  rw [add_mul,show d*X*(M/(2*d*B))*B=X*M/2 by field_simp] at h2
  apply le_of_mul_le_mul_right _ hm
  change X * M ≤ (E.card:ℝ) * (2*d*B) * M
  linarith only [hl,h2]

def cap (n : ℕ) (C : ℝ) := ((9*C)^n)^2

lemma cap_one (n : ℕ) (hc : 1 ≤ C) : 1 ≤ cap n C :=
  one_le_pow₀ (one_le_pow₀ (by linarith))

lemma cap_size (L : Shape n) (hc : 1 ≤ C) :
    ((lattice L C).card:ℝ) ≤ cap n C * mass L :=
  (lattice_size L hc).trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (one_le_pow₀ (by linarith)) (by decide)) (mass_pos L).le)

lemma cap_pair (L : Shape n) (hc : 1 ≤ C) :
    (((lattice L C) ×ˢ (lattice L C)).card:ℝ) ≤ cap n C * mass L^2 := by
  rw [Finset.card_product,Nat.cast_mul,← sq,cap,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (lattice_size L hc) _

def goodFirst (L : Shape n) (C K b : ℝ) (f : Grid n → ℂ) :=
  (lattice L C).filter fun x => mass L ≤ amp (corr f x) * (K*b^384)

def goodSecond (L : Shape n) (C K b : ℝ) (f : Grid n → ℂ) :=
  ((lattice L C) ×ˢ (lattice L C)).filter fun x =>
    mass L ≤ amp (corr (corr f x.1) x.2) * (K*b^384)

variable {K b : ℝ}

lemma many_first (hc : 1 ≤ C) (hk : 2*(cap n C)^2 ≤ K) (hb : 1 ≤ b)
    (hf : Supported f L (C/2)) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hl : mass L ≤ amp f * b^96) :
    mass L ≤ ((goodFirst L C K b f).card:ℝ) * (2*cap n C*b^192) := by
  have hd := cap_one n hc
  have hdp : 0 < cap n C := by linarith
  have hbp : 0 < b := by linarith
  apply many (lattice L C) (fun x => amp (corr f x)) (mass_pos L) (by positivity) hd
    _ (cap_size L hc)
  · intro x _
    have hs : Supported (corr f x) L C := fun y hy => (corr_support hf x y hy).trans (by linarith)
    exact (amp_bound hs (corr_unit hu x)).trans (cap_size L hc)
  · rw [← sq]
    have h2 := difference_sq hf
    rw [mul_div_cancel₀ C (by norm_num : (2:ℝ) ≠ 0)] at h2
    apply (pow_le_pow_left₀ (mass_pos L).le hl 2).trans
    rw [mul_pow,← pow_mul,show 96*2=192 by rfl]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · exact mul_le_mul (by nlinarith) (pow_le_pow_right₀ hb (by decide)) (by positivity) (by nlinarith)

lemma many_second (hc : 1 ≤ C) (hk : 2*(cap n C)^2 ≤ K) (hb : 1 ≤ b)
    (hf : Supported f L (C/2)) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hl : mass L ≤ amp f * b^96) :
    mass L ^ 2 ≤ ((goodSecond L C K b f).card:ℝ) * (2*cap n C*(cap n C*b^384)) := by
  have hd := cap_one n hc
  have hdp : 0 < cap n C := by linarith
  have hbp : 0 < b := by linarith
  have hm := mass_pos L
  let g := fun x : Grid n × Grid n => amp (corr (corr f x.1) x.2)
  apply many _ g hm (by positivity) hd _ (cap_pair L hc)
  · intro x _
    have hs : Supported (corr (corr f x.1) x.2) L C := fun y hy =>
      (corr_support (corr_support hf _) _ y hy).trans (by linarith)
    exact (amp_bound hs (corr_unit (corr_unit hu x.1) x.2)).trans (cap_size L hc)
  · apply le_of_mul_le_mul_left _ hm
    rw [show mass L * (mass L ^ 2 * mass L) = mass L^4 by ring]
    apply (pow_le_pow_left₀ hm.le hl 4).trans
    have h2 := difference_fourth hf
    rw [mul_div_cancel₀ C (by norm_num : (2:ℝ) ≠ 0)] at h2
    rw [mul_pow,← pow_mul,show 96*4=384 by rfl]
    apply le_trans (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right
      (cap_size L hc) (Finset.sum_nonneg (fun i _ => norm_nonneg _)))) (by positivity))
    unfold g
    exact le_of_eq (by ring)
  · rw [← mul_assoc,show 2*cap n C*cap n C = 2*(cap n C)^2 by ring]
    exact mul_le_mul_of_nonneg_right hk (by positivity)

def dotMap (x : Domain n) : TestSpace n where
  toFun y := x ⬝ᵥ y
  map_add' := dotProduct_add x
  map_smul' := fun _ _ => dotProduct_smul _ _ _

def cubicFreq (L : Shape n) (F : Tensor n) (h k : Grid n) : TestSpace n :=
  (dotMap (F (coord L h) (coord L k))).comp L.symm.toLinearMap

def Wide (L : Shape n) (H C : ℝ) : Prop :=
  ∃ W : Submodule ℝ (Domain n), 10*(n-finrank ℝ W) ≤ n ∧ ∀ x ∈ W, H*‖L.symm x‖ ≤ C*‖x‖

structure LocalControl (L : Shape n) (F : Tensor n) (A : Operator n)
    (f : Grid n → ℂ) (m : ℕ) (H T C K : ℝ) : Prop where
  ht : 1 ≤ T
  fits : Fits L T C
  wide : Wide L H C
  bound : BoundedTensor F T
  symm : SymTensor F
  thick : 2*C ≤ T → Thick F (m+steps m) (T/C)
  support : Supported f L (C/2)
  unit : ∀ x, ‖f x‖ ≤ 1
  first : ∀ h ∈ lattice L C,
    DiffEstimate L (invDeg n m) K T (dotMap (A (embed h))) (amp (corr f h))
  second : ∀ h ∈ lattice L C, ∀ k ∈ lattice L C,
    DiffEstimate L (invDeg n m) K 1 (cubicFreq L F h k) (amp (corr (corr f h) k))

def cost (n m : ℕ) (C : ℝ) := modularConst n m C * (2*cap n C*cap n C)
def allowance (n m : ℕ) (C K : ℝ) := 1 + cost n m C + invConst n C K
def cubicLimit (n m : ℕ) (C K : ℝ) :=
  2 + (gridScale n m C * (allowance n m C K+1))^(3*m)

lemma inv_pos' (n : ℕ) (hc : 1 ≤ C) (hk : 1 ≤ K) : 0 < invConst n C K := by
  have hcp : 0 < C := by linarith
  have hkp : 0 < K := by linarith
  unfold invConst
  positivity

lemma cost_pos (n m : ℕ) (hc : 1 ≤ C) : 0 < cost n m C := by
  have hcp : 0 < C := by linarith
  unfold cost modularConst tagBound cubeConst latConst cap
  positivity

lemma gridScale_pos (n m : ℕ) (hc : 1 ≤ C) : 0 < gridScale n m C := by
  have hcp : 0 < C := by linarith
  unfold gridScale stride
  positivity

lemma cubicLimit_large (n m : ℕ) (hc : 1 ≤ C) (hk : 1 ≤ K) : 2 ≤ cubicLimit n m C K := by
  have h1 := gridScale_pos n m hc
  have h2 := cost_pos n m hc
  have h3 := inv_pos' n hc hk
  unfold cubicLimit allowance
  exact le_add_of_nonneg_right (by positivity)

lemma param_choice (n : ℕ) (hm : 385 ≤ m) (hc : 1 ≤ C) (hk : 1 ≤ K)
    {s : ℝ} (hs : 1 ≤ s) (hb : b = s^m) :
    ∃ J : ℕ, 1 ≤ J ∧ invConst n C K * s ≤ C*J ∧
      cost n m C * b^384 < (J:ℝ)^steps m ∧
      (gridScale n m C * J)^(3*m) ≤ cubicLimit n m C K * b^3 := by
  let P := allowance n m C K
  have h1 := gridScale_pos n m hc
  have h2 := cost_pos n m hc
  have h3 := inv_pos' n hc hk
  have hp : 1 ≤ P := by unfold P allowance; linarith
  have hpp : 0 < P := by linarith
  have hsp : 0 < s := by linarith
  let J := ⌊P*s⌋₊ + 1
  have hJ : P*s < (J:ℝ) := by unfold J; push_cast; exact Nat.lt_floor_add_one _
  have hJ' : (J:ℝ) ≤ (P+1)*s := by
    unfold J
    push_cast
    linarith only [hs,Nat.floor_le (show 0 ≤ P*s by positivity)]
  refine ⟨J,by unfold J;omega,?_,?_,?_⟩
  · apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg J) hc)
    exact (mul_le_mul_of_nonneg_right (by unfold P allowance;linarith) hsp.le).trans hJ.le
  · have h : m*384 ≤ steps m := by
      unfold steps
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    have hd : steps m ≠ 0 := by omega
    rw [hb,← pow_mul]
    apply lt_of_le_of_lt _ (pow_lt_pow_left₀ hJ (by positivity) hd)
    rw [mul_pow]
    exact mul_le_mul ((show cost n m C ≤ P by unfold P allowance; linarith).trans
      (le_self_pow₀ hp hd)) (pow_le_pow_right₀ hs h) (by positivity) (by positivity)
  · apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hJ' h1.le) _).trans
    rw [← mul_assoc,mul_pow,hb,← pow_mul,Nat.mul_comm m 3]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

variable {H : ℝ} {A : Operator n}

lemma mass_contra {X M U Y d : ℝ} (hm : 0 < M) (hb : 0 < b) (hy : 0 < Y) (hd : 0 < d)
    (h1 : M^2 ≤ X * (2*d*(d*Y))) (h2 : X * b ≤ U * M^2) (h3 : U*(2*d*d)*Y < b) :
    False := by
  have h4 := mul_lt_mul_of_pos_right h3 (pow_pos hm 2)
  have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2*d*(d*Y) by positivity)
  linarith only [h4,h5,mul_le_mul_of_nonneg_right h1 hb.le]

lemma cubic_bound (hm : 385 ≤ m) (hc : 1 ≤ C) (hk : 2*(cap n C)^2 ≤ K)
    (ht : 1 ≤ t) (hb : b = (t^(2*n+1))^m)
    (w : LocalControl L F A f m H T C K) (hl : mass L ≤ amp f * b^96) :
    T ≤ cubicLimit n m C K * b^3 := by
  have hk' : 1 ≤ K := by nlinarith [cap_one n hc]
  have hb' : 1 ≤ b := by rw [hb]; exact one_le_pow₀ (one_le_pow₀ ht)
  have hbp : 0 < b := by linarith
  obtain ⟨J,hj,hj₁,hj₂,hj₃⟩ := param_choice n hm hc hk' (one_le_pow₀ ht) hb
  by_contra! h
  have h2 : 2*C ≤ T := (separation_make (n:=n) (m:=m) (by omega) hj hc rfl (hj₃.trans h.le)).thick
  have hs : ∀ x, 1 * ‖L.symm x‖ ≤ C * ‖x‖ := fun x =>
    (mul_le_mul_of_nonneg_right w.ht (norm_nonneg _)).trans (w.fits x)
  have hsub := modular_sublevel w.fits hc w.bound w.symm (w.thick h2) (by omega) hj
    (hj₃.trans h.le) (goodSecond L C K b f) (by
      intro x hx
      obtain ⟨hx,hbig⟩ := Finset.mem_filter.mp hx
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hx
      obtain ⟨a,ha⟩ := inverse_scaled (by omega) hk' hc ht (by norm_num) hb hs _
        (w.second _ h₁ _ h₂) hbig
      refine ⟨lattice_iff.mp h₁,lattice_iff.mp h₂,a,fun y => ?_⟩
      have ha' := ha y
      rw [one_mul] at ha'
      exact ha'.trans (mul_le_mul_of_nonneg_right hj₁ (norm_nonneg _)))
  exact mass_contra (mass_pos L) (by positivity) (by positivity) (by linarith [cap_one n hc])
    (many_second hc hk hb' w.support w.unit hl) hsub hj₂

def hitCost (n m : ℕ) (C K : ℝ) :=
  1 + 2*cap n C*(9*(3*C))^n + invConst n C K * cubicLimit n m C K * C

lemma hit_cost (n m : ℕ) (hc : 1 ≤ C) (hk : 1 ≤ K) :
    1 ≤ hitCost n m C K ∧ 2*cap n C*(9*(3*C))^n ≤ hitCost n m C K ∧
    invConst n C K * cubicLimit n m C K * C ≤ hitCost n m C K := by
  have h1 := inv_pos' n hc hk
  have h2 : 0 < cubicLimit n m C K := by linarith [cubicLimit_large n m hc hk]
  have h3 : 0 < cap n C := by linarith [cap_one n hc]
  have hcp : 0 < C := by linarith
  have h4 : 0 ≤ 2*cap n C*(9*(3*C))^n := by positivity
  have h5 : 0 ≤ invConst n C K * cubicLimit n m C K * C := by positivity
  unfold hitCost
  exact ⟨by linarith,by linarith,by linarith⟩

lemma wide_cover (hH : 1 ≤ H) (hc : 1 ≤ C) (ht : 1 ≤ T)
    (hl : Fits L T C) {x : Domain n} (hw : H*‖L.symm x‖ ≤ C*‖x‖) (hx : ‖x‖ ≤ H)
    {h : Grid n} (hh : h ∈ lattice L C) : snap x + h ∈ lattice L (3*C) := by
  have hcp : 0 ≤ C := by linarith
  have h1 : ‖L.symm x‖ ≤ C := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < H)
    exact hw.trans (by rw [mul_comm H];exact mul_le_mul_of_nonneg_left hx hcp)
  have h2 := (le_mul_of_one_le_left (norm_nonneg _) ht).trans
    ((hl (embed (snap x)-x)).trans (mul_le_of_le_one_right hcp (snap_error _)))
  rw [map_sub] at h2
  apply lattice_iff.mpr
  rw [coord_add]
  apply (norm_add_le _ _).trans
  have h3 : ‖coord L (snap x)‖ ≤ C+C :=
    (norm_le_norm_sub_add _ _).trans (add_le_add h2 h1)
  linarith only [h3,lattice_iff.mp hh]

lemma first_wave (hm : 385 ≤ m) (hc : 1 ≤ C) (hk : 2*(cap n C)^2 ≤ K)
    (ht : 1 ≤ t) (hb : b = (t^(2*n+1))^m)
    (w : LocalControl L F A f m H T C K) (hl : mass L ≤ amp f * b^96)
    (h : Grid n) (hh : h ∈ goodFirst L C K b f) :
    ∃ a : Grid n, ∀ x, |(A (embed h) - embed a) ⬝ᵥ x| ≤
      invConst n C K * cubicLimit n m C K * b^4 * ‖L.symm x‖ := by
  have hk' : 1 ≤ K := by nlinarith [cap_one n hc]
  have h1 := cubic_bound hm hc hk ht hb w hl
  obtain ⟨hh,hb'⟩ := Finset.mem_filter.mp hh
  obtain ⟨a,ha⟩ := inverse_scaled (by omega) hk' hc ht (by linarith [w.ht]) hb w.fits _
    (w.first _ hh) hb'
  refine ⟨a,fun x => ?_⟩
  rw [sub_dotProduct]
  have hi := inv_pos' n hc hk'
  have htp : 0 < t := by linarith
  have h2 : t^(2*n+1) ≤ b := by
    rw [hb]
    exact le_self_pow₀ (one_le_pow₀ ht) (by omega)
  apply (ha x).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h2 hi.le) h1
    (by linarith [w.ht]) (mul_nonneg hi.le (by linarith [show 0 < t^(2*n+1) by positivity]))).trans
      (le_of_eq (by ring))

lemma hit_size (hc : 1 ≤ C) (hk : 2*(cap n C)^2 ≤ K) (hb : 1 ≤ b)
    (w : LocalControl L F A f m H T C K) (hl : mass L ≤ amp f * b^96)
    {U : ℝ} (hu : hitCost n m C K ≤ U) :
    ((lattice L (3*C)).card:ℝ) ≤ U * (b^4)^64 * (goodFirst L C K b f).card := by
  have h1 := many_first hc hk hb w.support w.unit hl
  have h2 := ((hit_cost n m hc (by nlinarith [cap_one n hc] : 1 ≤ K)).2.1).trans hu
  have hcp : 0 < C := by linarith
  have hdp : 0 < cap n C := by linarith [cap_one n hc]
  have hu' : 0 ≤ U := le_trans (by positivity) h2
  have h3 := pow_le_pow_right₀ hb (show 192 ≤ 4*64 by decide)
  apply (lattice_size L (by linarith : 1 ≤ 3*C)).trans
  apply (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
  rw [← pow_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity) hu') (by positivity))
  exact le_of_eq (by ring)

lemma actual_hit (hm : 385 ≤ m) (hc : 1 ≤ C) (hk : 2*(cap n C)^2 ≤ K)
    (hH : 1 ≤ H) (hb : 1 ≤ b)
    (w : LocalControl L F A f m H T C K) (hl : mass L ≤ amp f * b^96)
    {U : ℝ} (hu : hitCost n m C K ≤ U) : Nonempty (Hit A H (b^4) U) := by
  classical
  have hk' : 1 ≤ K := by nlinarith [cap_one n hc]
  have hh := hit_cost n m hc hk'
  have hu' : 0 < U := by linarith [hh.1]
  have hbp : 0 < b := by linarith
  have hH' : 0 < H := by linarith
  have hex : ∃ t : ℝ, 1 ≤ t ∧ b = (t^(2*n+1))^m := by
    refine ⟨b ^ (((((2*n+1)*m:ℕ):ℝ))⁻¹),Real.one_le_rpow hb (by positivity),?_⟩
    rw [← pow_mul,Real.rpow_inv_natCast_pow hbp.le (by positivity)]
  obtain ⟨t,ht,ht'⟩ := hex
  choose! tag spec using first_wave hm hc hk ht ht' w hl
  obtain ⟨W,hw,hw'⟩ := w.wide
  have hs := hit_size hc hk hb w hl hu
  have h1 : 0 < invConst n C K := inv_pos' n hc hk'
  have h2 : 0 < cubicLimit n m C K := by linarith [cubicLimit_large n m hc hk']
  have bound (h) (he : h ∈ goodFirst L C K b f) (x : Domain n) (r : ℝ) (hr : 0 ≤ r)
      (hx : r*‖L.symm x‖ ≤ C*‖x‖) :
      |(A (embed h) - embed (tag h)) ⬝ᵥ x| * r ≤ U*b^4*‖x‖ := by
    apply (mul_le_mul_of_nonneg_right (spec h he x) hr).trans
    rw [mul_assoc _ _ r,mul_comm _ r]
    apply (mul_le_mul_of_nonneg_left hx (by positivity)).trans
    rw [← mul_assoc, mul_right_comm _ (b^4) C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hh.2.2.trans hu) (by positivity)) (norm_nonneg _)
  refine ⟨⟨W,hw,goodFirst L C K b f,lattice L (3*C),?_,hs,?_,tag,?_,?_⟩⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero,mul_zero] at hs
    exact (lattice_pos (by linarith : 0 ≤ 3*C)).not_ge hs
  · intro x hx hx' h he
    exact wide_cover hH hc w.ht w.fits (hw' x hx) hx' (Finset.mem_filter.mp he).1
  · intro h he
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ U*b^4)).mpr
    intro i
    let x : Domain n := Pi.single i 1
    have ht := bound h he x 1 zero_le_one
      ((mul_le_mul_of_nonneg_right w.ht (norm_nonneg _)).trans (w.fits x))
    simpa [x,dotProduct_single_one,Pi.norm_single] using ht
  · exact fun h he x hx => bound h he x H hH'.le (hw' x hx)

variable {A A' : Operator n} {H C B d : ℝ}

def drift (w : Hit A H B C) (t : Domain n) (h : Grid n) :=
  A (embed (snap t + h)) - embed (w.tag h)

lemma drift_id (w : Hit A H B C) (t : Domain n) (h : Grid n) :
    drift w t h = A (embed (snap t)) + (A (embed h) - embed (w.tag h)) := by
  rw [drift,embed_add,map_add,add_sub_assoc]

lemma drift_small (w : Hit A H B C) (w' : Hit A' H B C)
    (hc : 1 ≤ C) (hb : 1 ≤ B) (hd : 0 < d) (hd' : d ≤ C)
    (hg : Elliptic (A-A') d C)
    (t : Domain n) (ht : d*‖t‖ ≤ 1)
    (h : Grid n) (hh : h ∈ w.E) (k : Grid n) (hk : k ∈ w'.E) :
    ‖drift w t h - drift w' t k‖ ≤ 4*C^2*B := by
  rw [drift_id,drift_id,add_sub_add_comm, ← LinearMap.sub_apply]
  apply (norm_add_le _ _).trans
  have h1 : ‖embed (snap t)‖ ≤ 1 + ‖t‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left (snap_error _) _)
  have h2 := (hg.upper (embed (snap t))).trans
    (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) hd.le))
  apply (add_le_add h2 ((norm_sub_le _ _).trans
    (add_le_add (w.short h hh) (w'.short k hk)))).trans
  have he : C * d * (1 + ‖t‖) ≤ C * (C+1) := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hd' ht) (show 0 ≤ C by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ C^2-C by nlinarith) (show 0 ≤ B by linarith)]

lemma drift_long (w : Hit A H B C) (w' : Hit A' H B C)
    (hc : 1 ≤ C) (hd : 0 < d) (hH : 1 ≤ H)
    (hg : Elliptic (A-A') d C)
    (t : Domain n) (x : Domain n) (hx : x ∈ w.W ⊓ w'.W)
    (h : Grid n) (hh : h ∈ w.E) (k : Grid n) (hk : k ∈ w'.E) :
    |(drift w t h - drift w' t k - (A-A') t) ⬝ᵥ x| * H ≤
      (n * C * d * H + 2*C*B) * ‖x‖ := by
  rw [drift_id,drift_id,add_sub_add_comm,← LinearMap.sub_apply,add_sub_right_comm,
    ← map_sub,add_dotProduct,sub_dotProduct]
  have h0 : 0 ≤ H := by linarith
  have h1 := (hg.upper (embed (snap t) - t)).trans
    (mul_le_of_le_one_right (mul_nonneg (by linarith) hd.le) (snap_error t))
  have h2 := (dot_upper ((A-A') (embed (snap t)-t)) x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add h2 (abs_sub _ _))) h0).trans
  linarith only [w.long _ hh x hx.1,w'.long _ hk x hx.2]

def mark (w : Hit A H B C) (w' : Hit A' H B C) (t : Domain n)
    (h k : Grid n) : Grid n :=
  (w.tag h - w'.tag k) - snap (A (embed (snap t + h)) - A' (embed (snap t + k)))

lemma mark_small (w : Hit A H B C) (w' : Hit A' H B C)
    (hc : 1 ≤ C) (hb : 1 ≤ B) (hd : 0 < d) (hd' : d ≤ C)
    (hg : Elliptic (A-A') d C)
    (t : Domain n) (ht : d*‖t‖ ≤ 1)
    (h : Grid n) (hh : h ∈ w.E) (k : Grid n) (hk : k ∈ w'.E) :
    ‖embed (mark w w' t h k)‖ ≤ 5*C^2*B := by
  let y := A (embed (snap t + h)) - A' (embed (snap t + k))
  have he : embed (mark w w' t h k) =
      -(drift w t h - drift w' t k) - (embed (snap y) - y) := by
    unfold mark y drift
    rw [embed_sub,embed_sub]
    abel
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  apply (add_le_add (drift_small w w' hc hb hd hd' hg _ ht _ hh _ hk) (snap_error y)).trans
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg C)]

def indexPair (w : Hit A H B C) (w' : Hit A' H B C)
    (x : Domain n × Grid n × Grid n) : Grid n × Grid n × Grid n :=
  (snap x.1 + x.2.1, snap x.1 + x.2.2, mark w w' x.1 x.2.1 x.2.2)

lemma mark_eq (w : Hit A H B C) (w' : Hit A' H B C)
    {t v : Domain n} {h k a b : Grid n}
    (he : indexPair w w' (t,h,k) = indexPair w w' (v,a,b)) :
    drift w t h - drift w' t k = drift w v a - drift w' v b := by
  simp only [indexPair,Prod.mk.injEq] at he
  obtain ⟨h1,h2,h3⟩ := he
  rw [mark,mark,h1,h2,sub_left_inj] at h3
  unfold drift
  rw [h1,h2]
  conv_lhs => rw [sub_sub_sub_comm,← embed_sub,h3,embed_sub]
  abel

lemma collision (w : Hit A H B C) (w' : Hit A' H B C)
    (hc : 1 ≤ C) (hd : 0 < d) (hH : 1 ≤ H)
    (hg : Elliptic (A-A') d C)
    (t v : Domain n) (ht : t ∈ longDirections (A-A') (w.W ⊓ w'.W))
    (hv : v ∈ longDirections (A-A') (w.W ⊓ w'.W))
    (h k a b : Grid n) (hh : h ∈ w.E) (hk : k ∈ w'.E) (ha : a ∈ w.E) (hb : b ∈ w'.E)
    (he : indexPair w w' (t,h,k) = indexPair w w' (v,a,b)) (hneq : t ≠ v) :
    d*H*‖t-v‖ ≤ 2*C*(n*C*d*H + 2*C*B) := by
  let x := (A-A') (t-v)
  have hx : x ∈ w.W ⊓ w'.W := by
    unfold x
    rw [map_sub]
    exact (w.W ⊓ w'.W).sub_mem ht.2 hv.2
  have hlo : d*‖t-v‖ ≤ C*‖x‖ := hg.lower _
  have hpos : 0 < ‖x‖ := pos_of_mul_pos_right
    ((mul_pos hd (norm_pos_iff.mpr (sub_ne_zero.mpr hneq))).trans_le hlo) (by linarith)
  have h1 := drift_long w w' hc hd hH hg t x hx _ hh _ hk
  have h2 := drift_long w w' hc hd hH hg v x hx _ ha _ hb
  rw [mark_eq w w' he] at h1
  have hsq : ‖x‖^2 * H ≤ 2*(n*C*d*H + 2*C*B) * ‖x‖ := by
    have hx' := mul_le_mul_of_nonneg_right (norm_square x) (show 0 ≤ H by linarith)
    apply hx'.trans
    have h3 := mul_le_mul_of_nonneg_right
      (le_abs_self ((drift w v a - drift w' v b - (A-A') v) ⬝ᵥ x)) (show 0 ≤ H by linarith)
    have h4 := mul_le_mul_of_nonneg_right
      (neg_le_abs ((drift w v a - drift w' v b - (A-A') t) ⬝ᵥ x)) (show 0 ≤ H by linarith)
    have h5 := h3.trans h2
    have h6 := h4.trans h1
    rw [sub_dotProduct] at h5 h6
    rw [show x ⬝ᵥ x = (A-A') t ⬝ᵥ x - (A-A') v ⬝ᵥ x by
      conv_lhs => lhs; unfold x; rw [map_sub]
      rw [sub_dotProduct]]
    linarith only [h5,h6]
  have h7 : ‖x‖ * H ≤ 2*(n*C*d*H + 2*C*B) :=
    le_of_mul_le_mul_right (by linarith only [hsq]) hpos
  linarith only [mul_le_mul_of_nonneg_right hlo (show 0 ≤ H by linarith),
    mul_le_mul_of_nonneg_left h7 (show 0 ≤ C by linarith)]
lemma separation_count (w : Hit A H B C) (w' : Hit A' H B C)
    (hc : 1 ≤ C) (hb : 1 ≤ B) (hd : 0 < d) (hd' : d ≤ C) (hH : 1 ≤ H)
    (hg : Elliptic (A-A') d C)
    {r : ℝ} (hr : 2*C*(n*C*d*H + 2*C*B) < d*H*r)
    (S : Finset (Domain n))
    (hs : ∀ t ∈ S, t ∈ longDirections (A-A') (w.W ⊓ w'.W))
    (hs1 : ∀ t ∈ S, ‖t‖ ≤ H)
    (hs2 : ∀ t ∈ S, d*‖t‖ ≤ 1)
    (sep : ∀ t ∈ S, ∀ v ∈ S, t ≠ v → r ≤ ‖t-v‖) :
    (S.card:ℝ) ≤ (C*B^64)^2 * (15*C^2*B)^n := by
  classical
  let T := S ×ˢ (w.E ×ˢ w'.E)
  let Y := w.D ×ˢ (w'.D ×ˢ gridBox n (5*C^2*B))
  have maps : Set.MapsTo (indexPair w w') T Y := by
    rintro ⟨t,h,k⟩ he
    simp only [T, Finset.mem_coe,Finset.mem_product] at he
    obtain ⟨ht,hh,hk⟩ := he
    exact Finset.mem_product.mpr ⟨w.cover t (hs _ ht).1.1 (hs1 _ ht) h hh,
      Finset.mem_product.mpr ⟨w'.cover t (hs _ ht).1.2 (hs1 _ ht) k hk,
      in_gridBox _ _ (mark_small w w' hc hb hd hd' hg t (hs2 _ ht) _ hh _ hk)⟩⟩
  have hj : Set.InjOn (indexPair w w') T := by
    rintro ⟨t,h,k⟩ ht ⟨v,a,b⟩ hv he
    simp only [T,Finset.mem_coe,Finset.mem_product] at ht hv
    obtain ⟨ht,hh,hk⟩ := ht
    obtain ⟨hv,ha,hb'⟩ := hv
    by_cases hne : t = v
    · subst v
      simp only [indexPair, Prod.mk.injEq, add_right_inj] at he
      rw [he.1,he.2.1]
    have hcol := collision w w' hc hd hH hg _ _ (hs _ ht) (hs _ hv)
      _ _ _ _ hh hk ha hb' he hne
    have hmul := mul_le_mul_of_nonneg_left (sep _ ht _ hv hne)
      (mul_nonneg hd.le (show 0 ≤ H by linarith))
    exact False.elim (hr.not_ge (hmul.trans hcol))
  have hcard : (T.card:ℝ) ≤ Y.card := by exact_mod_cast Finset.card_le_card_of_injOn _ maps hj
  simp only [T,Y,Finset.card_product,Nat.cast_mul] at hcard
  have hr1 : 1 ≤ 5*C^2*B := by
    have h := mul_le_mul_of_nonneg_left hb (sq_nonneg C)
    nlinarith
  have hE : (0:ℝ) < w.E.card := by exact_mod_cast w.nonempty.card_pos
  have hE' : (0:ℝ) < w'.E.card := by exact_mod_cast w'.nonempty.card_pos
  apply le_of_mul_le_mul_right _ (mul_pos hE hE')
  apply hcard.trans
  calc
    _ ≤ C*B^64*w.E.card * (C*B^64*w'.E.card * (3*(5*C^2*B))^n) := by
      have hcp : 0 < C := by linarith
      gcongr
      · exact w.size
      · exact w'.size
      · exact gridBox_card _ hr1
    _ = _ := by rw [show 3*(5*C^2*B) = 15*C^2*B by ring]; ring

def baseConst (n : ℕ) (C : ℝ) := C^2 * (15*C^2)^n
def scaleConst (n : ℕ) (C : ℝ) := 1 + 2*C^2*(n+2)
def gapConst (n : ℕ) (C : ℝ) :=
  1 + 2*n*(baseConst n C + 1)*scaleConst n C

lemma choose_grid (hn : 128 ≤ n) (hc : 1 ≤ C) (hb : 1 ≤ B)
    (k : ℕ) (hk : n ≤ 2*k) :
    ∃ J : ℕ, (J:ℝ) ≤ (baseConst n C + 1)*B^4 ∧
      (C*B^64)^2 * (15*C^2*B)^n < (J:ℝ)^k := by
  have hc' : 0 < C := by linarith
  have hb' : 0 < B := by linarith
  let J := ⌊baseConst n C * B^4⌋₊ + 1
  have hbc : 1 ≤ baseConst n C := by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc)
    exact one_le_pow₀ (by nlinarith)
  have hu : baseConst n C * B^4 < J := by
    push_cast [J]
    exact Nat.lt_floor_add_one _
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast (show 1 ≤ J by unfold J;omega)
  refine ⟨J,?_,?_⟩
  · have hh := Nat.floor_le (mul_nonneg (show 0 ≤ baseConst n C by linarith) (pow_nonneg hb'.le 4))
    unfold J
    push_cast
    linarith [one_le_pow₀ (n:=4) hb]
  · have h1 : baseConst n C ≤ (baseConst n C)^k :=
      le_self_pow₀ hbc (by omega)
    have h2 : B^(128+n) ≤ B^(4*k) := pow_le_pow_right₀ hb (by omega)
    calc
      _ = baseConst n C * B^(128+n) := by
        unfold baseConst
        rw [pow_add, mul_pow _ B n]
        ring
      _ ≤ (baseConst n C)^k * B^(4*k) :=
        mul_le_mul h1 h2 (by positivity) (one_le_pow₀ hbc |>.trans' zero_le_one)
      _ = (baseConst n C * B^4)^k := by rw [pow_mul,mul_pow]
      _ < _ := pow_lt_pow_left₀ hu (by unfold baseConst; positivity) (by omega)

lemma fit_grid {P : ℝ} (hp : 0 < P) (hb : 1 ≤ B) (hd : 0 < d) (hH : 1 ≤ H)
    (h1 : (1 + 2*P)*B^5 ≤ H)
    (h2 : (1 + 2*P)*B^5 ≤ d*H^2)
    (h3 : d*((1 + 2*P)*B^5) ≤ 1) :
    P*B^4*(1+B/(d*H)) ≤ H ∧ d*(P*B^4*(1+B/(d*H))) ≤ 1 := by
  have ht : 0 < H := by linarith
  have h4 : P*B^4 ≤ P*B^5 := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hb (by decide)) hp.le
  have h5 : 0 < B := by linarith
  have h6 : P*B^4*(B/(d*H)) ≤ H/2 := by
    field_simp
    linarith [show 0 < B^5 by positivity]
  have h7 : d*(P*B^4*(B/(d*H))) ≤ 1/2 := by
    field_simp
    linarith [show 0 < B^5 by positivity]
  constructor
  · linarith [show 0 < B^5 by positivity]
  · linarith [mul_le_mul_of_nonneg_left h4 hd.le,show 0 < d*B^5 by positivity]

/- Compare two sets of resonant integer shifts. On the intersection of
their wide spaces and its inverse image under the Hessian difference,
an injection counts rounded displacements and both shifts together.
The resulting gap gives the summable distribution of frequencies. -/
lemma gap (w : Hit A H B C) (w' : Hit A' H B C)
    (hn : 128 ≤ n) (hc : 1 ≤ C) (hb : 1 ≤ B) (hd : 0 < d) (hd' : d ≤ C) (hH : 1 ≤ H)
    (hg : Elliptic (A-A') d C) (h1 : gapConst n C * B^5 ≤ H) :
    d*H^2 < gapConst n C * B^5 ∨ 1 < d * (gapConst n C * B^5) := by
  by_contra! h
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc' : 0 < C := by linarith
  have hb' : 0 < B := by linarith
  have ht : 0 < H := by linarith
  let V := longDirections (A-A') (w.W ⊓ w'.W)
  let k := finrank ℝ V
  have hk : k ≤ n := by simpa [Domain] using V.finrank_le
  have hk' : n ≤ 2*k := long_space _ _ _ w.dim w'.dim
  obtain ⟨J,hJ,hJ'⟩ := choose_grid hn hc hb k hk'
  let P := (n:ℝ)*(baseConst n C + 1)*scaleConst n C
  let r := scaleConst n C * (1+B/(d*H))
  have he : gapConst n C = 1 + 2*P := by unfold P gapConst;ring
  rw [he] at h h1
  have hp : 0 < P := by unfold P scaleConst baseConst; positivity
  have hr : 0 < r := by unfold r scaleConst; positivity
  obtain ⟨h2,h3⟩ := fit_grid hp hb hd hH h1 h.1 h.2
  have h4 : (k:ℝ) * J * r ≤ P*B^4*(1+B/(d*H)) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (show (k:ℝ) ≤ n by exact_mod_cast hk) hJ (by positivity) hnp.le) hr.le)
    unfold P r
    exact le_of_eq (by ring)
  have h5 : 2*C*((n:ℝ)*C*d*H + 2*C*B) < d*H*r := by
    unfold r scaleConst
    field_simp
    linarith only [show 0 < d*H by positivity, show 0 < d*H*C^2 by positivity,
      show 0 < B by positivity, show 0 < n*C^2*B by positivity]
  obtain ⟨S,hs,hv,hsep⟩ := grid_pack k J hr V le_rfl
  have h6 := separation_count w w' hc hb hd hd' hH hg h5 S (fun t ht => (hv t ht).1)
    (fun t ht => (hv t ht).2.trans (h4.trans h2))
    (fun t ht => (mul_le_mul_of_nonneg_left ((hv t ht).2.trans h4) hd.le).trans h3) hsep
  rw [hs,Nat.cast_pow] at h6
  exact hJ'.not_ge h6

def digit (q : ℕ) (G : ℝ) (x : ℤ) : ℤ × ℤ :=
  (⌊(2*G*x)/(q:ℝ)⌋, x % (⌊G⌋+1))

def digitBox (G : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(⌊2*G⌋+1)) (⌊2*G⌋+1)) ×ˢ (Finset.Icc 0 ⌊G⌋)

lemma digit_bound (hG : 1 ≤ B) :
    ((digitBox B).card:ℝ) ≤ 14*B^2 := by
  have hb' : 0 ≤ B := by linarith
  have h1 : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hb'
  have h2 : 0 ≤ ⌊2*B⌋ := Int.floor_nonneg.mpr (by positivity)
  have ha (z : ℤ) (hz : 0 ≤ z) : (z.toNat:ℝ) = z := by
    exact_mod_cast Int.toNat_of_nonneg hz
  rw [digitBox,Finset.card_product,Int.card_Icc,Int.card_Icc,Nat.cast_mul,
    ha _ (by omega),ha _ (by omega)]
  push_cast
  have hh := mul_le_mul (Int.floor_le (2*B)) (Int.floor_le B)
    (by exact_mod_cast h1) (by positivity)
  nlinarith [Int.floor_le B, Int.floor_le (2*B)]

lemma digit_mem {q : ℕ} {x : ℤ} (hq : 1 ≤ q) (hg : 1 ≤ B)
    (hx : -(q:ℤ) ≤ x ∧ x ≤ q) : digit q B x ∈ digitBox B := by
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  have hb : 0 < B := by linarith
  have h1 : -(2*B) ≤ 2*B*x/(q:ℝ) := by
    rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left (show -(q:ℝ) ≤ x by exact_mod_cast hx.1) hb.le]
  have h2 : 2*B*x/(q:ℝ) ≤ 2*B := by
    rw [div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx.2) (by positivity)
  have hj : 0 < ⌊B⌋ + 1 := by have := Int.floor_nonneg.mpr hb.le;omega
  simp only [digit,digitBox, Finset.mem_product,Finset.mem_Icc]
  refine ⟨⟨Int.le_floor.mpr ?_,?_⟩,Int.emod_nonneg _ hj.ne',?_⟩
  · push_cast
    linarith [Int.lt_floor_add_one (2*B)]
  · linarith [Int.floor_mono h2]
  · linarith [Int.emod_lt_of_pos x hj]

lemma digit_eq {q : ℕ} {x y : ℤ} (hq : 1 ≤ q) (hg : 1 ≤ B)
    (he : digit q B x = digit q B y) :
    2*B * |(x:ℝ)-y| ≤ q ∧ (|(x:ℝ)-y| < B → x = y) := by
  simp only [digit,Prod.mk.injEq] at he
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  constructor
  · have h : |2*B*x/(q:ℝ) - 2*B*y/q| ≤ 1 := by
      have hx := Int.floor_le (2*B*x/(q:ℝ))
      have hx' := Int.lt_floor_add_one (2*B*x/(q:ℝ))
      rw [he.1] at hx hx'
      exact abs_le.mpr (by constructor <;> linarith [Int.floor_le (2*B*y/(q:ℝ)),
        Int.lt_floor_add_one (2*B*y/(q:ℝ))])
    rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos hp,
      abs_of_pos (by linarith : 0 < 2*B), div_le_iff₀ hp, one_mul] at h
    exact h
  · intro h
    have hd : ⌊B⌋ + 1 ∣ x-y := Int.ModEq.dvd he.2.symm
    by_contra hne
    have hu : ⌊B⌋ + 1 ≤ |x-y| :=
      Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) (by
        rcases le_total 0 (x-y) with h|h
        · rwa [abs_of_nonneg h]
        · rwa [abs_of_nonpos h,dvd_neg])
    have h' : (⌊B⌋:ℝ) + 1 ≤ |(x:ℝ)-y| := by exact_mod_cast hu
    linarith [Int.lt_floor_add_one B]

def l1 (k j : Freq) := |(k.1:ℝ)-j.1| + |(k.2:ℝ)-j.2|

lemma l1_pos {k j : Freq} (h : k ≠ j) : 0 < l1 k j := by
  by_contra! hc
  unfold l1 at hc
  have h1 := abs_nonneg ((k.1:ℝ)-j.1)
  have h2 := abs_nonneg ((k.2:ℝ)-j.2)
  apply h
  apply Prod.ext
  · exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp (by linarith : |(k.1:ℝ)-j.1| = 0))
  · exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp (by linarith : |(k.2:ℝ)-j.2| = 0))

def Regular (C H : ℝ) (q : ℕ) (a : Freq → Operator n) : Prop :=
  ∀ k ∈ band q, ∀ j ∈ band q, k ≠ j →
    l1 k j / H^2 ≤ C ∧ Elliptic (a k - a j) (l1 k j / H^2) C

lemma hit_count (hn : 128 ≤ n) (hc : 1 ≤ C) (hb : 1 ≤ B) (hH : 1 ≤ H)
    {q : ℕ} (hq : 1 ≤ q) (hq' : H^2 = q)
    (a : Freq → Operator n) (hr : Regular C H q a)
    (S : Finset Freq) (hs : S ⊆ band q)
    (hw : ∀ k ∈ S, Nonempty (Hit (a k) H B C)) :
    (S.card:ℝ) ≤ 196 * (gapConst n C)^4 * B^20 := by
  let G := gapConst n C * B^5
  have hh : 0 < H := by linarith
  have hcp : 0 < C := by linarith
  have hG : 1 ≤ G := by
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hb)
    unfold gapConst baseConst scaleConst
    exact le_add_of_nonneg_right (by positivity)
  let code (k : Freq) := (digit q G k.1,digit q G k.2)
  have hm : Set.MapsTo code S (↑(digitBox G ×ˢ digitBox G)) := by
    intro k hk
    have hk' := hs hk
    simp only [band,Finset.mem_product,Finset.mem_Icc] at hk'
    exact Finset.mem_product.mpr ⟨digit_mem hq hG hk'.1, digit_mem hq hG hk'.2⟩
  have hi : Set.InjOn code S := by
    intro k hk j hj he
    simp only [code,Prod.mk.injEq] at he
    obtain ⟨h1,h2⟩ := digit_eq hq hG he.1
    obtain ⟨h3,h4⟩ := digit_eq hq hG he.2
    have h5 : l1 k j * G ≤ H^2 := by unfold l1; linarith
    have hv : l1 k j < G := by
      by_contra! hne
      have hkj : k ≠ j := by rintro rfl; simp [l1] at hne; linarith
      have h6 : G ≤ H := by nlinarith [mul_le_mul_of_nonneg_right hne (show 0 ≤ G by linarith)]
      obtain ⟨hu,hg⟩ := hr k (hs hk) j (hs hj) hkj
      have h7 := gap (hw k hk).some (hw j hj).some hn hc hb
        (div_pos (l1_pos hkj) (by positivity)) hu hH hg h6
      rw [div_mul_cancel₀ _ (by positivity : H^2 ≠ 0), div_mul_eq_mul_div,
        lt_div_iff₀ (by positivity : 0 < H^2)] at h7
      change l1 k j < G ∨ 1 * H^2 < l1 k j * G at h7
      linarith [h7.resolve_left hne.not_gt]
    unfold l1 at hv
    exact Prod.ext (h2 (by linarith [abs_nonneg ((k.2:ℝ)-j.2)]))
      (h4 (by linarith [abs_nonneg ((k.1:ℝ)-j.1)]))
  have ha := Finset.card_le_card_of_injOn code hm hi
  rw [Finset.card_product, ← sq] at ha
  apply le_trans (show (S.card:ℝ) ≤ ((digitBox G).card:ℝ)^2 by exact_mod_cast ha)
  apply (pow_le_pow_left₀ (by positivity) (digit_bound hG) 2).trans
  unfold G
  exact le_of_eq (by ring)

def freqConst (n : ℕ) (C : ℝ) := 196 * (gapConst n C)^4 * 2^96 * 2

lemma total_bound (hn : 128 ≤ n) (hc : 1 ≤ C) (hH : 1 ≤ H)
    {q : ℕ} (hq : 1 ≤ q) (hq' : H^2 = q)
    (a : Freq → Operator n) (hr : Regular C H q a)
    (g : Freq → ℝ) (hg : ∀ k ∈ band q, 0 ≤ g k ∧ g k ≤ 1)
    (hd : ∀ b : ℝ, 1 ≤ b → ∀ k ∈ band q, 1 ≤ b^96 * g k →
        Nonempty (Hit (a k) H (b^4) C)) :
    ∑ k ∈ band q, g k ≤ freqConst n C := by
  classical
  let P (k : Freq) (i : ℕ) := 1 ≤ ((2:ℝ)^i)^96 * g k
  have ex (k : Freq) (hk : 0 < g k) : ∃ i, P k i := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (1 / g k) (by norm_num : 1 < (2:ℝ)^96)
    rw [div_lt_iff₀ hk, ← pow_mul, Nat.mul_comm, pow_mul] at hi
    exact ⟨i,hi.le⟩
  let l (k : Freq) := if h : 0 < g k then Nat.find (ex k h) else 0
  let T := (band q).filter fun k => 0 < g k
  let A := 196 * (gapConst n C)^4
  have hA : 0 ≤ A := by unfold A; positivity
  have main (i : ℕ) : (∑ k ∈ T with l k = i, g k) ≤ A * 2^96 * (1/2)^i := by
    let F := T.filter fun k => l k = i
    have spec (k) (hk : k ∈ F) : k ∈ band q ∧ ∃ h : 0 < g k, Nat.find (ex k h) = i := by
      obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hk
      obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hx
      exact ⟨hm,hp,by simpa only [l,dif_pos hp] using hy⟩
    have hi : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
    have hn' := hit_count hn hc (one_le_pow₀ (n:=4) hi) hH hq hq' a hr F
      (fun k hk => (spec k hk).1) (by
        intro k hk
        obtain ⟨hm,hp,he⟩ := spec k hk
        apply hd _ hi k hm
        rw [← he]
        exact Nat.find_spec (ex k hp))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^i)^96)
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _k ∈ F, (2:ℝ)^96 := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hm,hp,he⟩ := spec k hk
        cases i with
        | zero => simpa using (hg k hm).2.trans (show 1 ≤ (2:ℝ)^96 by norm_num)
        | succ j =>
          have h := lt_of_not_ge (Nat.find_min (ex k hp) (show j < Nat.find (ex k hp) by omega))
          rw [pow_succ (2:ℝ) j, mul_pow, mul_right_comm]
          exact mul_le_of_le_one_left (by positivity) h.le
      _ = (F.card:ℝ) * 2^96 := by simp
      _ ≤ A * (((2:ℝ)^i)^4)^20 * 2^96 := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ ≤ _ := by
        rw [← pow_mul, show 4*20 = 80 by rfl, one_div, inv_pow, ← div_eq_mul_inv]
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        have he : 81 ≤ 96 := by decide
        have hx := pow_le_pow_right₀ hi he
        rw [show 81 = 80+1 by rfl, pow_succ] at hx
        linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ A * 2^96 by positivity)]
  rw [← Finset.sum_subset (s₁:=T) (s₂:=band q) (Finset.filter_subset _ _) (by
    intro k hk hn'
    exact le_antisymm (le_of_not_gt (fun h => hn' (Finset.mem_filter.mpr ⟨hk,h⟩))) (hg k hk).1)]
  rw [← Finset.sum_fiberwise_of_maps_to (s:=T) (t:=T.image l) (g:=l)
    (fun k hk => Finset.mem_image_of_mem l hk) g]
  apply (Finset.sum_le_sum (fun i _ => main i)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Summable.sum_le_tsum _ (fun i _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))).trans
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

def Controlled (A : Operator n) (m : ℕ) (H C K g : ℝ) :=
  ∃ (L : Shape n) (F : Tensor n) (f : Grid n → ℂ) (T : ℝ),
    LocalControl L F A f m H T C K ∧ mass L * g ≤ amp f

lemma total_local (hn : 128 ≤ n) (hm : 385 ≤ m) (hc : 1 ≤ C) (hk : 2*(cap n C)^2 ≤ K)
    (hH : 1 ≤ H) {q : ℕ} (hq : 1 ≤ q) (hq' : H^2 = q)
    {U : ℝ} (hu : hitCost n m C K ≤ U) (a : Freq → Operator n) (hr : Regular U H q a)
    (g : Freq → ℝ) (hg : ∀ k ∈ band q, 0 ≤ g k ∧ g k ≤ 1)
    (hw : ∀ k ∈ band q, Controlled (a k) m H C K (g k)) :
    ∑ k ∈ band q, g k ≤ freqConst n U := by
  have hk' : 1 ≤ K := by nlinarith [cap_one n hc]
  apply total_bound hn ((hit_cost n m hc hk').1.trans hu) hH hq hq' a hr g hg
  intro b hb k hk₁ h
  obtain ⟨L,F,f,T,w,h'⟩ := hw k hk₁
  apply actual_hit hm hc hk hH hb w _ hu
  apply (le_mul_of_one_le_right (mass_pos L).le h).trans
  rw [mul_comm (b^96),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h' (by positivity)

def len (x : Domain n) := Real.sqrt (x ⬝ᵥ x)
lemma len_nonneg (x : Domain n) : 0 ≤ len x := Real.sqrt_nonneg _
lemma len_sq (x : Domain n) : len x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt ((sq_nonneg _).trans (norm_square x))

lemma norm_len (x : Domain n) : ‖x‖ ≤ len x :=
  Real.le_sqrt_of_sq_le (norm_square x)

lemma len_norm (x : Domain n) : len x ≤ ((n:ℝ)+1)*‖x‖ := by
  have h := (le_abs_self _).trans (dot_upper x x)
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hh := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n+1:ℝ)^2 by nlinarith) (sq_nonneg ‖x‖)
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by linarith only [hh,h]⟩

lemma orthogonal_pair (V : Submodule ℝ (Domain n)) :
    ∃ W : Submodule ℝ (Domain n), IsCompl V W ∧ ∀ v ∈ V, ∀ w ∈ W, v ⬝ᵥ w = 0 := by
  obtain ⟨W,hd,ho⟩ := annihilator V LinearMap.id
  have hi : Disjoint V W := by
    apply Submodule.disjoint_def.mpr
    intro x hv hw
    have h : x ⬝ᵥ x = 0 := ho x hw x hv
    apply norm_eq_zero.mp
    nlinarith [norm_square x]
  have hs : V ⊔ W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hi.eq_bot,finrank_bot,add_zero] at h
    rw [h,add_comm,show finrank ℝ (Domain n) = n by simp [Domain]]
    exact hd
  exact ⟨W,⟨hi,codisjoint_iff.mpr hs⟩,fun v hv w hw => by rw [dotProduct_comm];exact ho w hw v hv⟩

lemma axis_split (V : Submodule ℝ (Domain n)) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ c) (hb' : b ≤ c) :
    ∃ S : Operator n, S.det = a ^ finrank ℝ V * b ^ (n-finrank ℝ V) ∧
    ∀ x, ∃ v ∈ V, ∃ w, x = v+w ∧ S x = a • v + b • w ∧
      len v ≤ len x ∧ len w ≤ len x ∧ len (S x) ≤ c * len x := by
  obtain ⟨W,hw,ho⟩ := orthogonal_pair V
  let e := V.prodEquivOfIsCompl W hw
  let P := LinearMap.prodMap (a • (LinearMap.id : V →ₗ[ℝ] V)) (b • (LinearMap.id : W →ₗ[ℝ] W))
  let S := e.toLinearMap.comp (P.comp e.symm.toLinearMap)
  refine ⟨S,?_,?_⟩
  · have hd := Submodule.finrank_add_eq_of_isCompl hw
    rw [show finrank ℝ (Domain n) = n by simp [Domain]] at hd
    unfold S P
    rw [LinearMap.det_conj,LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_smul,
      LinearMap.det_id,LinearMap.det_id,mul_one,mul_one,show n-finrank ℝ V=finrank ℝ W by omega]
  intro x
  obtain ⟨⟨v,w⟩,rfl⟩ := e.surjective x
  let x := e (v,w)
  have he : x = v.val+w.val := rfl
  have hs : S x = a • v.val + b • w.val := by
    change e (P (e.symm (e (v,w)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hvw := ho _ v.property _ w.property
  have hwv : w.val ⬝ᵥ v.val = 0 := by rw [dotProduct_comm,hvw]
  have he' : len x ^ 2 = len v.val ^ 2 + len w.val ^ 2 := by
    simp [he,len_sq,add_dotProduct,dotProduct_add,hvw,hwv]
  have hs' : len (S x) ^ 2 = a^2*len v.val ^ 2 + b^2*len w.val ^ 2 := by
    simp [hs,len_sq,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,hvw,hwv]
    ring
  refine ⟨v.val,v.property,w.val,he,hs,?_,?_,?_⟩
  · change len v.val ≤ len x
    nlinarith [len_nonneg x,sq_nonneg (len w.val)]
  · change len w.val ≤ len x
    nlinarith [len_nonneg x,sq_nonneg (len v.val)]
  · change len (S x) ≤ c * len x
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha ha' 2) (sq_nonneg (len v.val))
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hb' 2) (sq_nonneg (len w.val))
    have h3 : len (S x)^2 ≤ (c*len x)^2 := by rw [mul_pow,he'];linarith only [h1,h2,hs']
    nlinarith only [h3,mul_nonneg (ha.trans ha') (len_nonneg x)]

abbrev Tri (n : ℕ) := Domain n →ₗ[ℝ] Domain n →ₗ[ℝ] Domain n →ₗ[ℝ] ℝ

def Small (G : Tri n) (A : ℝ) :=
  ∀ x y z, |G x y z| ≤ A*‖x‖*‖y‖*‖z‖

structure Feasible (G : Tri n) (S : Operator n) (T : ℝ) : Prop where
  one : 1 ≤ T
  contract : ∀ x, ‖S x‖ ≤ len x
  bound : ∀ x y z, |G (S x) (S y) (S z)| ≤ T*len x*len y*len z

/- Choose a contraction with determinant divided by T^p within a factor
two of the supremum. Shrinking a complement tests the cubic restriction.
Stretching small axes tests both their number and their minimum length. -/
structure Optimal (G : Tri n) (p : ℕ) (S : Operator n) (T : ℝ) : Prop extends Feasible G S T where
  nonsing : S.det ≠ 0
  compare : ∀ R : Operator n, ∀ U : ℝ, Feasible G (S.comp R) U → |R.det| * T^p ≤ 2*U^p

variable {G : Tri n} {S : Operator n} {A : ℝ} {p : ℕ}

lemma initial_feasible (ha : 1 ≤ A) (hg : Small G A) (s : ∀ x, ‖S x‖ ≤ len x) :
    Feasible G S A := by
  have hap : 0 < A := by linarith
  refine ⟨ha,s,fun x y z => (hg _ _ _).trans ?_⟩
  have hx := s x
  have hy := s y
  have hz := s z
  have hx' := len_nonneg x
  have hy' := len_nonneg y
  have hz' := len_nonneg z
  gcongr

lemma optimal_exists (ha : 1 ≤ A) (hg : Small G A) (p : ℕ) :
    ∃ (S : Operator n) (T : ℝ), Optimal G p S T := by
  let scores : Set ℝ := {r | ∃ (S : Operator n) (T : ℝ), Feasible G S T ∧ r = |S.det|/T^p}
  have hinit : 1/A^p ∈ scores := by
    exact ⟨LinearMap.id,A,initial_feasible ha hg norm_len,by simp⟩
  have hbound : BddAbove scores := by
    let D := Domain n →L[ℝ] Domain n
    have hcont : Continuous (fun s : D => |s.det|) := ContinuousLinearMap.continuous_det.abs
    obtain ⟨U,hu⟩ := (isCompact_closedBall (0:D) (n+1:ℝ)).bddAbove_image hcont.continuousOn
    refine ⟨U,?_⟩
    rintro _ ⟨s,t,h,rfl⟩
    apply le_trans (div_le_self (abs_nonneg _) (one_le_pow₀ h.one))
    apply hu
    refine ⟨s.toContinuousLinearMap,?_,by simp⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (fun x => (h.contract x).trans (len_norm x))
  have hap : 0 < A := by linarith
  have hm : 0 < sSup scores := lt_of_lt_of_le (by positivity) (le_csSup hbound hinit)
  obtain ⟨_,⟨s,t,h,rfl⟩,hst⟩ := exists_lt_of_lt_csSup (show scores.Nonempty from ⟨_,hinit⟩)
    (show sSup scores / 2 < sSup scores by linarith)
  have hns : s.det ≠ 0 := by
    intro hn
    rw [hn,abs_zero,zero_div] at hst
    linarith
  have htp : 0 < t := by linarith [h.one]
  refine ⟨s,t,h,hns,fun R u hu => ?_⟩
  have hup : 0 < u := by linarith [hu.one]
  have h1 : |(s.comp R).det| / u^p ≤ sSup scores :=
    le_csSup hbound ⟨_,_,hu,rfl⟩
  rw [LinearMap.det_comp,abs_mul] at h1
  have h2 : |s.det| * |R.det| / u^p ≤ 2*(|s.det|/t^p) := by linarith
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)] at h2
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hns)
  linarith only [h2]

lemma opt_upper (ha : 1 ≤ A) (hg : Small G A) (ho : Optimal G p S T) (hp : 1 ≤ p) :
    T ≤ 2*A := by
  have h := ho.compare LinearMap.id A (by simpa using initial_feasible ha hg ho.contract)
  rw [LinearMap.det_id,abs_one,one_mul] at h
  have hap : 0 < A := by linarith
  by_contra! hn
  have h1 := pow_lt_pow_left₀ hn (by positivity : 0 ≤ 2*A) (by omega : p ≠ 0)
  rw [mul_pow] at h1
  exact h1.not_ge (h.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num) (by omega)) (by positivity)))

lemma telescope (G : Tri n) (x y z v w u : Domain n) :
    |G x y z| ≤ |G v w u| + |G (x-v) y z| + |G v (y-w) z| + |G v w (z-u)| := by
  have h : G x y z = G v w u + G (x-v) y z + G v (y-w) z + G v w (z-u) := by
    simp only [map_sub,LinearMap.sub_apply]
    ring
  rw [h]
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  apply (abs_add_le _ _).trans
  exact add_le_add_left (abs_add_le _ _) _

lemma len_smul (a : ℝ) (x : Domain n) : len (a • x) = |a| * len x := by
  have h1 : len (a • x)^2 = (|a| * len x)^2 := by
    rw [mul_pow,sq_abs,len_sq,len_sq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]
  nlinarith only [h1,len_nonneg (a • x),mul_nonneg (abs_nonneg a) (len_nonneg x)]

lemma three_factors {x y z u v w a b c : ℝ} (ht : 0 ≤ T)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hx : u ≤ a*x) (hy : v ≤ b*y) (hz : w ≤ c*z) :
    T*u*v*w ≤ (a*b*c)*(T*x*y*z) := by
  apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx ht) hy hv
    (mul_nonneg ht (hu.trans hx))) hz hw
    (mul_nonneg (mul_nonneg ht (hu.trans hx)) (hv.trans hy))).trans
  exact le_of_eq (by ring)

lemma feasible_factors (ho : Feasible G S T)
    {x y z u v w : Domain n} {a b c : ℝ}
    (hx : len u ≤ a*len x) (hy : len v ≤ b*len y) (hz : len w ≤ c*len z) :
    |G (S u) (S v) (S w)| ≤ (a*b*c)*(T*len x*len y*len z) :=
  (ho.bound u v w).trans (three_factors (by linarith [ho.one]) (len_nonneg u)
    (len_nonneg v) (len_nonneg w) hx hy hz)

lemma raw_factors (ha : 1 ≤ A) (hg : Small G A)
    {x y z u v w : Domain n} {a b c : ℝ}
    (hx : ‖u‖ ≤ a*len x) (hy : ‖v‖ ≤ b*len y) (hz : ‖w‖ ≤ c*len z) :
    |G u v w| ≤ (a*b*c)*(A*len x*len y*len z) :=
  (hg u v w).trans (three_factors (by linarith) (norm_nonneg u)
    (norm_nonneg v) (norm_nonneg w) hx hy hz)

def Robust (G : Tri n) (S : Operator n) (d : ℕ) (T : ℝ) : Prop :=
  ∀ V : Submodule ℝ (Domain n), n ≤ finrank ℝ V + d →
    ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, T/4*len x*len y*len z < |G (S x) (S y) (S z)|

lemma shrink_ok (ho : Feasible G S T) (ht : 2 ≤ T)
    (h : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, |G (S x) (S y) (S z)| ≤ T/4*len x*len y*len z)
    (R : Operator n) (hr : ∀ x, ∃ v ∈ V, ∃ w, x = v+w ∧ R x = (1:ℝ) • v + (1/16:ℝ) • w ∧
      len v ≤ len x ∧ len w ≤ len x ∧ len (R x) ≤ 1 * len x) :
    Feasible G (S.comp R) (T/2) := by
  refine ⟨by linarith,fun x => (ho.contract _).trans ?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,h⟩ := hr x
    simpa only [one_mul] using h
  have spec (x) : ∃ v ∈ V, len v ≤ 1*len x ∧ len (R x-v) ≤ 1/16*len x ∧ len (R x) ≤ 1*len x := by
    obtain ⟨v,hv,w,_,hR,hv',hw,hr⟩ := hr x
    refine ⟨v,hv,by simpa using hv',?_,hr⟩
    rw [hR,one_smul,add_sub_cancel_left,len_smul,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  intro x y z
  obtain ⟨v,hv,h1,h2,h3⟩ := spec x
  obtain ⟨w,hw,h4,h5,h6⟩ := spec y
  obtain ⟨u,hu,h7,h8,h9⟩ := spec z
  apply (telescope G (S (R x)) (S (R y)) (S (R z)) (S v) (S w) (S u)).trans
  rw [← map_sub,← map_sub,← map_sub]
  have h0 := (h v hv w hw u hu).trans (three_factors (by linarith) (len_nonneg v)
    (len_nonneg w) (len_nonneg u) h1 h4 h7)
  have hm := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ T by linarith)
    (len_nonneg x)) (len_nonneg y)) (len_nonneg z)
  linarith only [h0,feasible_factors ho h2 h6 h9,feasible_factors ho h1 h5 h9,
    feasible_factors ho h1 h4 h8,hm]

lemma optimal_robust (ho : Optimal G p S T) (ht : 2 ≤ T) {d : ℕ} (hp : 4*d+2 ≤ p) :
    Robust G S d T := by
  intro V hd
  by_contra! h
  obtain ⟨R,hdet,hR⟩ := axis_split V 1 (1/16) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h1 := ho.compare R _ (shrink_ok ho.toFeasible ht h R hR)
  have htp : 0 < T := by linarith
  rw [hdet,one_pow,one_mul,abs_of_pos (by positivity : (0:ℝ)<(1/16:ℝ)^(n-finrank ℝ V)),
    div_pow,one_pow,div_pow,div_mul_eq_mul_div,one_mul,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)] at h1
  have h2 : (2:ℝ)^p ≤ 2*16^(n-finrank ℝ V) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < T^p)
    linarith only [h1]
  rw [show (16:ℝ) = 2^4 by norm_num,← pow_mul,← pow_succ'] at h2
  exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
    (show 4*(n-finrank ℝ V)+1 < p by omega)).not_ge h2

lemma stretch_ok (ho : Feasible G S T) (ha : 1 ≤ A) (hg : Small G A) (ht : T ≤ 2*A)
    {D : ℝ} (hd : 0 < D)
    (h : ∀ v ∈ V, D*‖S v‖ ≤ T/(8*A)*len v)
    (R : Operator n) (hr : ∀ x, ∃ v ∈ V, ∃ w, x = v+w ∧ R x = D • v + (1/2:ℝ) • w ∧
      len v ≤ len x ∧ len w ≤ len x ∧ len (R x) ≤ D * len x) :
    Feasible G (S.comp R) T := by
  have hap : 0 < A := by linarith
  have htp : 0 < T := by linarith [ho.one]
  have h1 : T/(8*A) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have spec (x) : ∃ w, len w ≤ 1/2*len x ∧ ‖S w‖ ≤ 1*len x ∧
      ‖S (R x)-S w‖ ≤ T/(8*A)*len x ∧ ‖S (R x)‖ ≤ 1*len x := by
    obtain ⟨v,hv,w,_,he,hv',hw,_⟩ := hr x
    let u := (1/2:ℝ) • w
    have hu : len u ≤ 1/2*len x := by
      rw [show u=(1/2:ℝ) • w by rfl,len_smul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      exact mul_le_mul_of_nonneg_left hw (by norm_num)
    have h2 : ‖S (R x)-S u‖ ≤ T/(8*A)*len x := by
      rw [he,map_add,show u=(1/2:ℝ) • w by rfl,add_sub_cancel_right,map_smul,norm_smul,
        Real.norm_eq_abs,abs_of_pos hd]
      exact (h v hv).trans (mul_le_mul_of_nonneg_left hv' (by positivity))
    exact ⟨u,hu,by linarith [ho.contract u,len_nonneg x],h2,
      by linarith only [h2,hu,ho.contract u,norm_le_norm_sub_add (S (R x)) (S u),
        mul_le_mul_of_nonneg_right h1 (len_nonneg x)]⟩
  refine ⟨ho.one,fun x => ?_,?_⟩
  · obtain ⟨_,_,_,_,h⟩ := spec x
    simpa only [one_mul,LinearMap.comp_apply] using h
  intro x y z
  obtain ⟨v,hv,h1,h2,h3⟩ := spec x
  obtain ⟨w,hw,h4,h5,h6⟩ := spec y
  obtain ⟨u,hu,h7,h8,h9⟩ := spec z
  apply (telescope G (S (R x)) (S (R y)) (S (R z)) (S v) (S w) (S u)).trans
  have hm := mul_nonneg (mul_nonneg (mul_nonneg htp.le (len_nonneg x)) (len_nonneg y)) (len_nonneg z)
  have hdiv : T/(8*A)*A = T/8 := by field_simp
  have hd' := congrArg (fun r => r*len x*len y*len z) hdiv
  linarith only [feasible_factors ho hv hw hu,raw_factors ha hg h2 h6 h9,
    raw_factors ha hg h1 h5 h9,raw_factors ha hg h1 h4 h8,hm,hd']

lemma optimal_lower (ho : Optimal G p S T) (ha : 1 ≤ A) (hg : Small G A) (hp : 1 ≤ p)
    (x : Domain n) : T*‖x‖ ≤ 8*A*2^(n+2)*‖S x‖ := by
  by_contra! hn
  let D := (2:ℝ)^(n+2)
  have hd : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hdp : 0 < D := by linarith
  have hap : 0 < A := by linarith
  have htp : 0 < T := by linarith [ho.one]
  have hx : x ≠ 0 := by rintro rfl; simp at hn
  let V := Submodule.span ℝ {x}
  have hdim : finrank ℝ V = 1 := finrank_span_singleton hx
  have hV : ∀ v ∈ V, D*‖S v‖ ≤ T/(8*A)*len v := by
    intro v hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul,norm_smul,Real.norm_eq_abs, len_smul,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    change 8*A*D*‖S x‖ < T*‖x‖ at hn
    linarith only [mul_le_mul_of_nonneg_left
      (hn.le.trans (mul_le_mul_of_nonneg_left (norm_len x) htp.le)) (abs_nonneg a)]
  obtain ⟨R,hR,hs⟩ := axis_split V D (1/2) D hdp.le (by norm_num) le_rfl (by linarith)
  have hh := ho.compare R T (stretch_ok ho.toFeasible ha hg (opt_upper ha hg ho hp) hdp hV R hs)
  have hle := le_of_mul_le_mul_right hh (by positivity : 0 < T^p)
  rw [hR,hdim,pow_one,one_div,inv_pow,← div_eq_mul_inv,abs_of_pos (by positivity),
    div_le_iff₀ (by positivity),← pow_succ'] at hle
  exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2)
    (by omega : n-1+1 < n+2)).not_ge hle

lemma expand_axes (ho : Feasible G S T) {D : ℝ} (hd : 1 ≤ D)
    (h : ∀ v ∈ V, D*‖S v‖ ≤ 1/2*len v)
    (R : Operator n) (hr : ∀ x, ∃ v ∈ V, ∃ w, x = v+w ∧ R x = D • v + (1/2:ℝ) • w ∧
      len v ≤ len x ∧ len w ≤ len x ∧ len (R x) ≤ D * len x) :
    Feasible G (S.comp R) (D^3*T) := by
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) ho.one,?_,?_⟩
  · intro x
    obtain ⟨v,hv,w,_,he,hv',hw,_⟩ := hr x
    rw [LinearMap.comp_apply,he,map_add,map_smul,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < D),
      abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [h _ hv,hv',hw,ho.contract w]
  · intro x y z
    have upper (u) : len (R u) ≤ D * len u := by
      obtain ⟨_,_,_,_,_,_,_,h⟩ := hr u
      exact h
    apply (feasible_factors ho (upper x) (upper y) (upper z)).trans
    exact le_of_eq (by ring)

lemma optimal_wide_dim (ho : Optimal G p S T) (hn : 60*p+1 ≤ n)
    (h : ∀ v ∈ V, 2^20*‖S v‖ ≤ 1/2*len v) :
    10*finrank ℝ V ≤ n := by
  let D := (2:ℝ)^20
  have hd : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hdp : 0 < D := by linarith
  have htp : 0 < T := by linarith [ho.one]
  obtain ⟨R,hdet,hr⟩ := axis_split V D (1/2) D hdp.le (by norm_num) le_rfl (by linarith)
  have h1 := ho.compare R _ (expand_axes ho.toFeasible hd h R hr)
  rw [mul_pow,← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 (by positivity : 0 < T^p)
  rw [hdet,one_div,inv_pow,← div_eq_mul_inv,abs_of_pos (by positivity),div_le_iff₀ (by positivity)] at h2
  unfold D at h2
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_succ',← pow_add] at h2
  have h3 := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h2
  omega

def widthBase (n : ℕ) : ℝ := 2^23*((n:ℝ)+1)
def widthCost (n : ℕ) : ℝ := ((widthBase n)^2)^n

lemma optimal_wide (ho : Optimal G p S T) (hn : 60*p+1 ≤ n) :
    ∃ V : Submodule ℝ (Domain n), 10*(n-finrank ℝ V) ≤ n ∧
      ∀ v ∈ V, ‖v‖ ≤ widthCost n * ‖S v‖ := by
  let Z := widthBase n
  have hZ : 1 ≤ Z := by unfold Z widthBase;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hzp : 0 < Z := by linarith
  obtain ⟨j,hj,hh,hl⟩ := classified 1 Z S n
  have hdim : 10*(n-j) ≤ n := by
    rcases lt_or_eq_of_le hj with h|rfl
    · let b := cut 1 Z (j+1)
      have hb : 0 < b := by unfold b cut; positivity
      have ha : cut 1 Z j = Z^2*b := by
        unfold b cut
        rw [pow_succ (Z^2) j]
        field_simp
      have h1 : 2*(n+1:ℝ) ≤ Z^2 := by
        apply le_trans _ (le_self_pow₀ hZ (by decide : (2:ℕ)≠0))
        unfold Z widthBase
        linarith [Nat.cast_nonneg (α:=ℝ) n]
      have h2 : 2*(n+1:ℝ)*b ≤ cut 1 Z j := by
        rw [ha]; exact mul_le_mul_of_nonneg_right h1 hb.le
      obtain ⟨W,hw,hw'⟩ := rank_small hb h2 hh (hl h)
      have h3 : b ≤ 1/Z^2 := by
        simpa [b,cut] using cut_mono hZ (by norm_num : (0:ℝ) ≤ 1) (Nat.succ_le_succ (Nat.zero_le j))
      have h4 : 2^20 * (2*(n:ℝ)*b) ≤ 1/2 := by
        apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
          (by positivity)) (by positivity))
        rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
        have h5 := le_self_pow₀ hZ (by decide : (2:ℕ)≠0)
        have h6 : Z = 2^23*((n:ℝ)+1) := rfl
        linarith only [h5,h6,Nat.cast_nonneg (α:=ℝ) n]
      have h5 := optimal_wide_dim ho hn (V:=W) (by
        intro v hv
        apply (mul_le_mul_of_nonneg_left (hw' v hv) (by norm_num : (0:ℝ) ≤ 2^20)).trans
        rw [← mul_assoc]
        exact mul_le_mul h4 (norm_len v) (norm_nonneg v) (by norm_num))
      omega
    · omega
  obtain ⟨V,hv,hV⟩ := hh
  refine ⟨V,by omega,fun v hv => ?_⟩
  have ht := (mul_le_mul_of_nonneg_right (cut_mono hZ (by norm_num : (0:ℝ) ≤ 1) hj)
    (norm_nonneg v)).trans (hV v hv)
  rw [cut,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm] at ht
  exact ht

def pull (G : Tri n) (S : Operator n) : Tensor n :=
  LinearMap.mk₂ ℝ (fun x y i => G (S x) (S y) (S (Pi.single i 1)))
    (by intro x y z; ext; simp) (by intro c x y;ext;simp)
    (by intro x y z;ext;simp) (by intro c x y;ext;simp)

lemma pull_dot (G : Tri n) (S : Operator n) (x y z : Domain n) :
    pull G S x y ⬝ᵥ z = G (S x) (S y) (S z) := by
  have hz : (∑ i, z i • (Pi.single i 1 : Domain n)) = z := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  nth_rw 2 [← hz]
  simp [dotProduct,pull,map_sum,mul_comm]

lemma len_single (i : Fin n) : len (Pi.single i 1 : Domain n) = 1 := by
  simp [len]

lemma pull_bound (ho : Feasible G S T) : BoundedTensor (pull G S) (((n:ℝ)+1)^2*T) := by
  intro x y
  have htp : 0 < T := by linarith [ho.one]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)^2*T*‖x‖*‖y‖)).mpr
  intro i
  change |G (S x) (S y) (S (Pi.single i 1))| ≤ _
  apply (ho.bound _ _ _).trans
  rw [len_single,mul_one]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (len_norm x) htp.le) (len_norm y)
    (len_nonneg y) (by positivity)).trans
  exact le_of_eq (by ring)

lemma len_pos {v : Domain n} (hv : v ≠ 0) : 0 < len v :=
  (norm_pos_iff.mpr hv).trans_le (norm_len v)

lemma robust_pull {d : ℕ} {C : ℝ} (ht : 1 ≤ T) (h : Robust G S d T)
    (hc : 4*((n:ℝ)+1)^2 ≤ C) :
    Thick (pull G S) d (((n:ℝ)+1)^2*T/C) := by
  intro W hw
  obtain ⟨x,hx,y,hy,z,hz,hh⟩ := h W hw
  have hxp := len_pos (v:=x) (by rintro rfl; simp [len] at hh)
  have hyp := len_pos (v:=y) (by rintro rfl; simp [len] at hh)
  have hzp := len_pos (v:=z) (by rintro rfl; simp [len] at hh)
  have hunit (v : Domain n) (hv : 0 < len v) : ‖(len v)⁻¹ • v‖ ≤ 1 := by
    apply (norm_len _).trans
    rw [len_smul,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
  refine ⟨_,W.smul_mem _ hx,_,W.smul_mem _ hy,_,W.smul_mem _ hz,hunit x hxp,
    hunit y hyp,hunit z hzp,?_⟩
  have hcp : 0 < C := lt_of_lt_of_le (by positivity) hc
  have htp : 0 < T := by linarith
  apply le_trans (b:=T/4)
  · rw [div_le_div_iff₀ hcp (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hc htp.le]
  rw [pull_dot]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos (inv_pos.mpr hxp),abs_of_pos (inv_pos.mpr hyp),abs_of_pos (inv_pos.mpr hzp)]
  field_simp
  linarith only [hh]

def normalShape (L : Shape n) (H : ℝ) : Operator n := H⁻¹ • L.toLinearMap

def shapeLimit (n : ℕ) (A : ℝ) :=
  (n+1:ℝ)^2 * (8*A*2^(n+2))

structure Adapted (L : Shape n) (G : Tri n) (m : ℕ) (H T C : ℝ) : Prop where
  ht : 1 ≤ T
  size : ∀ x, ‖L x‖ ≤ (n+1:ℝ)*H*‖x‖
  fits : Fits L T C
  wide : Wide L H C
  bound : BoundedTensor (pull G (normalShape L H)) T
  thick : 2*C ≤ T → Thick (pull G (normalShape L H)) (m+steps m) (T/C)

variable {C H : ℝ} {m : ℕ}

lemma shape_from_opt (ho : Optimal G p S T) (ha : 1 ≤ A) (hH : 1 ≤ H)
    (hg : Small G (A*H)) (hn : 60*p+1 ≤ n) (hp : 4*(m+steps m)+2 ≤ p)
    (hc : 4*(n+1:ℝ)^2 ≤ C) (hw : widthCost n ≤ C) (hlim : shapeLimit n A ≤ C) :
    ∃ (L : Shape n) (T' : ℝ), Adapted L G m H T' C := by
  have hHp : 0 < H := by linarith
  have ht := ho.one
  have hdet : (H • S).det ≠ 0 := by
    rw [LinearMap.det_smul]
    exact mul_ne_zero (by positivity) ho.nonsing
  let L := (H • S).equivOfDetNeZero hdet
  have he (x) : L x = H • S x := rfl
  have hnorm (x) : ‖L x‖ = H * ‖S x‖ := by rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hHp]
  have hid : normalShape L H = S := by
    ext x i
    simp [normalShape,he,inv_mul_cancel_left₀ hHp.ne']
  refine ⟨L,(n+1:ℝ)^2*T,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) ht,?_,?_,?_,?_,?_⟩
  · intro x
    rw [hnorm,mul_comm _ H,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ho.contract x).trans (len_norm x)) hHp.le
  · intro x
    obtain ⟨v,rfl⟩ := L.surjective x
    rw [LinearEquiv.symm_apply_apply]
    apply le_trans _ (mul_le_mul_of_nonneg_right hlim (norm_nonneg _))
    have hl := optimal_lower ho (one_le_mul_of_one_le_of_one_le ha hH) hg (by omega) v
    rw [hnorm]
    unfold shapeLimit
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg ((n:ℝ)+1))]
  · obtain ⟨V,hd,hv⟩ := optimal_wide ho hn
    refine ⟨V.map L.toLinearMap,?_,?_⟩
    · rwa [LinearEquiv.finrank_map_eq]
    · rintro _ ⟨v,hv',rfl⟩
      change H * ‖L.symm (L v)‖ ≤ C * ‖L v‖
      rw [LinearEquiv.symm_apply_apply,hnorm,mul_left_comm C]
      exact mul_le_mul_of_nonneg_left ((hv _ hv').trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))) hHp.le
  · rw [hid]
    exact pull_bound ho.toFeasible
  · intro h
    rw [hid]
    apply robust_pull ht _ hc
    apply optimal_robust ho _ hp
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)+1)^2)
    linarith only [h,hc,sq_nonneg ((n:ℝ)+1)]

def shapePower (m : ℕ) := 4*(m+steps m)+2

lemma shape_exists (ha : 1 ≤ A) (hH : 1 ≤ H)
    (hg : Small G (A*H)) (hn : 60*shapePower m+1 ≤ n)
    (hc : 4*(n+1:ℝ)^2 ≤ C) (hw : widthCost n ≤ C) (hlim : shapeLimit n A ≤ C) :
    ∃ (L : Shape n) (T : ℝ), Adapted L G m H T C := by
  obtain ⟨S,T,ho⟩ := optimal_exists (one_le_mul_of_one_le_of_one_le ha hH) hg (shapePower m)
  exact shape_from_opt ho ha hH hg hn le_rfl hc hw hlim

/- Smooth weights. If the derivative is uniformly near a linear map with
bounded higher derivatives, a difference is uniformly near that map
evaluated on the displacement. Use this twice, then apply the chain rule
and bound finite differences on the lattice by the mean value theorem. -/
section SmoothJets

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def delta (f : E → W) (h : E) (x : E) := f (x+h) - f x

variable {f : E → W} {R C K : ℝ} {h : E} {N : ℕ}

lemma smooth_fd (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (by simp)

lemma smooth_delta (hf : ContDiff ℝ ∞ f) (h : E) : ContDiff ℝ ∞ (delta f h) :=
  (hf.comp (contDiff_id.add contDiff_const)).sub hf

lemma fd_delta (hf : ContDiff ℝ ∞ f) (h : E) :
    fderiv ℝ (delta f h) = delta (fderiv ℝ f) h := by
  funext x
  unfold delta
  rw [fderiv_fun_sub _ (hf.differentiable (by simp) x),fderiv_comp_add_right]
  exact (hf.differentiable (by simp)).differentiableAt.comp x (by fun_prop)

lemma nat_smooth (i : ℕ) : (i : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (i:ℕ∞) ≤ ⊤ from le_top)

lemma delta_jet (hf : ContDiff ℝ ∞ f) (h x : E) (i : ℕ) :
    iteratedFDeriv ℝ i (delta f h) x = iteratedFDeriv ℝ i f (x+h) - iteratedFDeriv ℝ i f x := by
  have h1 : ContDiff ℝ i (fun y => f (y+h)) :=
    (hf.comp (contDiff_id.add contDiff_const)).of_le (nat_smooth i)
  change iteratedFDeriv ℝ i ((fun y => f (y+h))-f) x = _
  rw [iteratedFDeriv_sub_apply h1.contDiffAt (hf.of_le (nat_smooth i)).contDiffAt,
    iteratedFDeriv_comp_add_right]

lemma sub_const_jet (hf : ContDiff ℝ ∞ f) (b : W) (x : E) (i : ℕ) (hi : 0 < i) :
    iteratedFDeriv ℝ i (fun y => f y - b) x = iteratedFDeriv ℝ i f x := by
  change iteratedFDeriv ℝ i (f - fun _ => b) x = _
  rw [iteratedFDeriv_sub_apply (hf.of_le (nat_smooth i)).contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne hi.ne',Pi.zero_apply,sub_zero]

structure Jets (f : E → W) (N : ℕ) (R K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ x, ‖x‖ ≤ R → ∀ i : ℕ, i ≤ N → ‖iteratedFDeriv ℝ i f x‖ ≤ K

def Near (f : E → W) (b : W) (N : ℕ) (R K : ℝ) :=
  Jets (fun x => f x - b) N R K

lemma near_value {b : W} (hf : Near f b N R K) (x : E) (hx : ‖x‖ ≤ R) :
    ‖f x - b‖ ≤ K := by
  simpa using hf.bound x hx 0 (Nat.zero_le N)

lemma near_mvt (hf : ContDiff ℝ ∞ f) {b : E →L[ℝ] W} (hb : Near (fderiv ℝ f) b N R K)
    {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖f y - f x - b (y-x)‖ ≤ K * ‖y-x‖ := by
  apply (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hf.differentiable (by simp) x)
  · intro z hz
    exact near_value hb z (by simpa [Metric.mem_closedBall] using hz)
  · simpa [Metric.mem_closedBall]
  · simpa [Metric.mem_closedBall]

lemma peel (hf : ContDiff ℝ ∞ f) {b : E →L[ℝ] W} (hb : Near (fderiv ℝ f) b N (R+C) K)
    (hc : 2 ≤ C) (hk : 0 ≤ K) (hh : ‖h‖ ≤ C) :
    Near (delta f h) (b h) N R (C*K) := by
  refine ⟨(smooth_delta hf h).sub contDiff_const,?_⟩
  intro x hx i hi
  have hc' := (norm_add_le x h).trans (add_le_add hx hh)
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have h1 := near_mvt hf hb (show ‖x‖ ≤ R+C by linarith) hc'
    rw [add_sub_cancel_left] at h1
    exact h1.trans (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hh hk)
  | succ i =>
    rw [sub_const_jet (smooth_delta hf h) _ x _ (by omega),← norm_iteratedFDeriv_fderiv,fd_delta hf]
    have he : delta (fderiv ℝ f) h = delta (fun y => fderiv ℝ f y - b) h := by
      ext y z
      simp [delta]
    rw [he,delta_jet hb.smooth]
    apply (norm_sub_le _ _).trans
    exact (add_le_add (hb.bound _ hc' i (by omega))
      (hb.bound _ (by linarith : ‖x‖ ≤ R+C) i (by omega))).trans
      (by rw [← two_mul];exact mul_le_mul_of_nonneg_right hc hk)

lemma near_center (hf : ContDiff ℝ ∞ f) {b : E →L[ℝ] W}
    (hb : Near (fderiv ℝ f) b N R K) (hr : 1 ≤ R) (hk : 0 ≤ K) :
    Near f (f 0) N R (R*(K+‖b‖)) := by
  refine ⟨hf.sub contDiff_const,?_⟩
  intro x hx i hi
  have h0 : K + ‖b‖ ≤ R*(K+‖b‖) := le_mul_of_one_le_left (by positivity) hr
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have h1 := near_mvt hf hb (show ‖(0:E)‖ ≤ R by simp;linarith) hx
    rw [sub_zero] at h1
    apply (norm_le_norm_sub_add _ (b x)).trans
    apply (add_le_add h1 (b.le_opNorm x)).trans
    rw [← add_mul,mul_comm R]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  | succ i =>
    rw [sub_const_jet hf _ x _ (by omega),← norm_iteratedFDeriv_fderiv]
    apply le_trans _ h0
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (norm_le_norm_sub_add _ b).trans (add_le_add_left (near_value hb _ hx) _)
    | succ i =>
      have h1 := hb.bound x hx (i+1) (by omega)
      rw [sub_const_jet (smooth_fd hf) _ x _ (by omega)] at h1
      exact h1.trans (le_add_of_nonneg_right (norm_nonneg _))

structure AllJets (f : E → W) (N : ℕ) (K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ x i, i ≤ N → ‖iteratedFDeriv ℝ i f x‖ ≤ K

lemma jet_uniform (f : E → W) (hf : ContDiff ℝ ∞ f)
    (h : ∀ i : ℕ, ∃ K, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ K) (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ AllJets f N K := by
  choose c hc using h
  obtain ⟨j,_,hj⟩ := (Finset.range (N+1)).exists_max_image c ⟨0,by simp⟩
  exact ⟨max 1 (c j),le_max_left _ _,hf,fun x i hi =>
    (hc i x).trans ((hj i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_max_right _ _))⟩

lemma compact_jets (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ AllJets f N K :=
  jet_uniform _ hf (fun i => (hs.iteratedFDeriv i).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (nat_smooth i))) N

lemma char_smooth : ContDiff ℝ ∞ char :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

lemma char_jets (N : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ AllJets char N K := by
  apply jet_uniform _ char_smooth
  intro i
  obtain ⟨c,hc⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (char_smooth.continuous_iteratedFDeriv (nat_smooth i)).continuousOn
  refine ⟨c,fun x => ?_⟩
  have he : (fun y => char (y+(⌊x⌋:ℝ))) = char := by
    funext y
    rw [char_add]
    have h1 : char (⌊x⌋:ℝ) = 1 := by
      unfold char
      rw [Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I]
    rw [h1,mul_one]
  have h1 := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=char) i (⌊x⌋:ℝ) (Int.fract x)
  rw [he,Int.fract_add_floor] at h1
  rw [← h1]
  exact hc _ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

def prodCost (N : ℕ) (K A : ℝ) := 2^N * K * A

lemma prod_bound {A : ℝ} (hk : 0 ≤ K) (ha : 0 ≤ A) {i : ℕ} (hi : i ≤ N)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (x : E) (h1 : ∀ j, j ≤ i → ‖iteratedFDeriv ℝ j g x‖ ≤ K)
    (h2 : ∀ j, j ≤ i → ‖iteratedFDeriv ℝ j f x‖ ≤ A) :
    ‖iteratedFDeriv ℝ i (fun y => g y • f y) x‖ ≤ prodCost N K A := by
  apply (norm_iteratedFDeriv_smul_le hg hf x (nat_smooth i)).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*K*A := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h1 j (by simp at hj;omega)) (Nat.cast_nonneg _))
        (h2 _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
      unfold prodCost
      push_cast
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hk) ha

def corrW (w : E → ℝ) (h : E) (x : E) := w (x+h)*w x

lemma jets_corr {w : E → ℝ} (hw : AllJets w N K) (hk : 0 ≤ K) (h : E) :
    AllJets (corrW w h) N (prodCost N K K) := by
  have h1 : ContDiff ℝ ∞ (fun x => w (x+h)) := hw.smooth.comp (contDiff_id.add contDiff_const)
  refine ⟨h1.mul hw.smooth,fun x i hi => ?_⟩
  exact prod_bound hk hk hi h1 hw.smooth x
    (fun j hj => by rw [iteratedFDeriv_comp_add_right]; exact hw.bound _ j (hj.trans hi))
    (fun j hj => hw.bound x j (hj.trans hi))

lemma affine_jets {D : ℝ} (hd : 1 ≤ D) (hk : 0 ≤ K) (hf : AllJets f N K)
    (y : E) (L : E →L[ℝ] E) (hl : ‖L‖ ≤ D) :
    AllJets (fun x => f (L x+y)) N (K*D^N) := by
  have h1 : ContDiff ℝ ∞ (fun x => f (x+y)) := hf.smooth.comp (contDiff_id.add contDiff_const)
  refine ⟨h1.comp L.contDiff,fun x i hi => ?_⟩
  change ‖iteratedFDeriv ℝ i ((fun x => f (x+y)) ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right h1 _ (nat_smooth i),iteratedFDeriv_comp_add_right]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (hf.bound _ i hi)
    ((pow_le_pow_left₀ (norm_nonneg _) hl i).trans (pow_le_pow_right₀ hd hi)) (by positivity) hk

def jetCost (N : ℕ) (A K M : ℝ) := prodCost N M ((N.factorial:ℝ)*A*K^N)

def weighted (w g : E → ℝ) (u : E →L[ℝ] ℝ) (x : E) := w x • char (g x - u x)

lemma weighted_jets {A M P : ℝ} (ha : 1 ≤ A) (hm : 0 ≤ M) (hk : 1 ≤ K) (hp : 1 ≤ P)
    (hchar : AllJets char N A) {w g : E → ℝ} (hw : AllJets w N M)
    (hs : ∀ x, w x ≠ 0 → ‖x‖ ≤ R) (hg : ContDiff ℝ ∞ g)
    {u : E →L[ℝ] ℝ} (hu : Near (fderiv ℝ g) u N R (K*P)) :
    AllJets (weighted w g u) N (jetCost N A K M * P^N) := by
  let z := fun x => g x - u x
  have hzp : ContDiff ℝ ∞ z := hg.sub u.contDiff
  have hz : fderiv ℝ z = fun x => fderiv ℝ g x - u := by
    funext x
    unfold z
    rw [fderiv_fun_sub (hg.differentiable (by simp) x) u.differentiableAt, u.fderiv]
  have hkp : 0 < K := by linarith
  have hpp : 0 < P := by linarith
  have hap : 0 < A := by linarith
  refine ⟨hw.smooth.smul (hchar.smooth.comp hzp),fun x i hi => ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · have hz' (j : ℕ) (hj : j ≤ i) : ‖iteratedFDeriv ℝ j (char ∘ z) x‖ ≤
        (N.factorial:ℝ)*A*(K*P)^N := by
      apply (norm_iteratedFDeriv_comp_le hchar.smooth hzp (nat_smooth j) x
        (C:=A) (D:=K*P) (fun d hd => hchar.bound _ d (hd.trans (hj.trans hi))) ?_).trans
      · exact mul_le_mul (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.factorial_le (hj.trans hi)) hap.le)
          (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hk hp) (hj.trans hi))
          (by positivity) (by positivity)
      rintro (_|d) hd hd'
      · omega
      rw [← norm_iteratedFDeriv_fderiv,hz]
      exact (hu.bound _ hx d (by omega)).trans
        (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hk hp) (by omega))
    apply (prod_bound hm (by positivity) hi hw.smooth (hchar.smooth.comp hzp)
      x (fun j hj => hw.bound _ _ (hj.trans hi)) hz').trans
    unfold jetCost prodCost
    rw [mul_pow]
    exact le_of_eq (by ring)
  · have hz' : iteratedFDeriv ℝ i (weighted w g u) x = 0 := by
      by_contra h
      have ht := support_iteratedFDeriv_subset (𝕜:=ℝ) (f:=weighted w g u) i
        (show x ∈ Function.support _ from h)
      have hsub : tsupport (weighted w g u) ⊆ {x | ‖x‖ ≤ R} :=
        closure_minimal (fun y hy => hs y (fun he => hy (by simp [weighted,he])))
          (isClosed_le continuous_norm continuous_const)
      exact hx (hsub ht)
    rw [hz',norm_zero]
    unfold jetCost prodCost
    positivity

lemma delta_loss (hf : AllJets f (N+1) K) (h : E) :
    AllJets (delta f h) N (K*‖h‖) := by
  refine ⟨smooth_delta hf.smooth _,fun x i hi => ?_⟩
  rw [delta_jet hf.smooth]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ i f) :=
    hf.smooth.differentiable_iteratedFDeriv (by
      apply lt_of_lt_of_le _ (nat_smooth (i+1))
      exact_mod_cast Nat.lt_succ_self i)
  have h1 := (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (C:=K) (fun z _ => by
      rw [norm_fderiv_iteratedFDeriv]
      exact hf.bound _ _ (by omega)) (Set.mem_univ x) (Set.mem_univ (x+h))
  rwa [add_sub_cancel_left] at h1

lemma delta_power (hf : AllJets f N K) (h x : E) :
    ‖(delta · h)^[N] f x‖ ≤ K*‖h‖^N := by
  induction N generalizing K f with
  | zero => simpa using hf.bound x 0 (by simp)
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply (ih (delta_loss hf h)).trans
    exact le_of_eq (by ring)

end SmoothJets

variable {N : ℕ} {C K P : ℝ}

lemma diff_sup (f : Grid n → ℂ) (s : Finset (Grid n))
    (hf : ∀ x, f x ≠ 0 → x ∈ s) (a : Grid n) (N : ℕ) :
    ∃ t : Finset (Grid n), t.card ≤ 2^N*s.card ∧
      ∀ x, (diffGrid a)^[N] f x ≠ 0 → x ∈ t := by
  induction N with
  | zero => exact ⟨s,by simp,hf⟩
  | succ i ih =>
    obtain ⟨t,ht,hu⟩ := ih
    refine ⟨t ∪ t.image (·+a),?_,?_⟩
    · apply (Finset.card_union_le _ _).trans
      rw [pow_succ,mul_right_comm]
      have hi : (t.image (·+a)).card ≤ t.card := Finset.card_image_le
      omega
    intro x hx
    rw [Function.iterate_succ_apply',diffGrid] at hx
    by_cases h : (diffGrid a)^[i] f x = 0
    · rw [h,sub_zero] at hx
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x-a,hu _ hx,sub_add_cancel _ _⟩)
    exact Finset.mem_union_left _ (hu x h)

lemma sample_power (L : Shape n) (f : Domain n → ℂ) (a x : Grid n) (N : ℕ) :
    (diffGrid a)^[N] (fun y => f (coord L y)) x =
      (delta · (-coord L a))^[N] f (coord L x) := by
  induction N generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',diffGrid,delta,
      ih,ih,coord_sub,sub_eq_add_neg (coord L x)]

lemma sample_bound (L : Shape n) (hc : 1 ≤ C) (hk : 0 ≤ K) {f : Domain n → ℂ}
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ C)
    (hf : AllJets f N K) (a : Grid n) :
    (∑ᶠ x, ‖(diffGrid a)^[N] (fun y => f (coord L y)) x‖) ≤
      2^N*(9*C)^n*mass L * (K*‖coord L a‖^N) := by
  obtain ⟨t,ht,hu⟩ := diff_sup (fun y => f (coord L y)) (lattice L C)
    (fun _ h => lattice_iff.mpr (hs _ h)) a N
  have h1 : Function.support
      (fun x => ‖(diffGrid a)^[N] (fun y => f (coord L y)) x‖) ⊆ (t : Set (Grid n)) :=
    fun x hx => hu x (norm_ne_zero_iff.mp hx)
  rw [finsum_eq_finsetSum_of_support_subset _ h1]
  apply (Finset.sum_le_card_nsmul _ _ (K*‖coord L a‖^N) (by
    intro x _
    rw [sample_power]
    simpa only [norm_neg] using delta_power hf (-coord L a) (coord L x))).trans
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht' : (t.card:ℝ) ≤ 2^N*((lattice L C).card:ℝ) := by exact_mod_cast ht
  rw [mul_assoc]
  exact ht'.trans (mul_le_mul_of_nonneg_left (lattice_size L hc) (by positivity))

def waveSample (L : Shape n) (w g : Domain n → ℝ) (a : Grid n) :=
  (w (coord L a):ℂ) * char (g (coord L a))

lemma wave_corr (L : Shape n) (w g : Domain n → ℝ) (h : Grid n) :
    corr (waveSample L w g) h =
      waveSample L (corrW w (coord L h)) (delta g (coord L h)) := by
  funext x
  have he (u v : ℝ) : char (u-v) = char u * conj (char v) := by
    simp only [char,Complex.ofReal_sub,sub_mul,← Complex.exp_conj,map_mul,
      Complex.conj_ofReal,Complex.conj_I,map_ofNat,← Complex.exp_add]
    congr 1
    ring
  simp only [waveSample,corr,corrW,coord_add,delta,he,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul]
  ring

def sampleCost (n N : ℕ) (C A B M : ℝ) :=
  2^N*(9*C)^n*jetCost N A B M

lemma wave_diff {A B M : ℝ} (hc : 1 ≤ C) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hm : 0 ≤ M) (hp : 1 ≤ P) (hchar : AllJets char N A)
    {w g : Domain n → ℝ} (hw : AllJets w N M)
    (hs : ∀ x, w x ≠ 0 → ‖x‖ ≤ C) (hg : ContDiff ℝ ∞ g)
    {u : TestSpace n} {v : Domain n →L[ℝ] ℝ} (he : ∀ x, u (L x) = v x)
    (hv : Near (fderiv ℝ g) v N C (B*P)) (hk : sampleCost n N C A B M ≤ K) :
    DiffEstimate L N K P u (amp (waveSample L w g)) := by
  have hw' := weighted_jets ha hm hb hp hchar hw hs hg hv
  have hs' (x) (hx : weighted w g v x ≠ 0) : ‖x‖ ≤ C :=
    hs x (fun hy => hx (by simp [weighted,hy]))
  refine ⟨fun x => weighted w g v (coord L x),?_,?_,fun a => ?_⟩
  · apply Set.Finite.subset (lattice L C).finite_toSet
    exact fun _ hx => lattice_iff.mpr (hs' _ hx)
  · have h1 (x : Grid n) : v (coord L x) = u (embed x) := by
      rw [← he,coord,LinearEquiv.apply_symm_apply]
    have eq : (fun x => weighted w g v (coord L x)*char (u (embed x))) = waveSample L w g := by
      funext x
      rw [weighted,Complex.real_smul,mul_assoc,← char_add,h1,sub_add_cancel,waveSample]
    rw [linearSum,eq,amp]
  · have hap : 0 < A := by linarith
    have hbp : 0 < B := by linarith
    have hpp : 0 < P := by linarith
    have hj : 0 ≤ jetCost N A B M := by unfold jetCost prodCost; positivity
    apply (sample_bound L hc (by positivity) hs' hw' a).trans
    have hp' := mass_pos L
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk hp'.le) (by positivity))
    unfold sampleCost
    rw [mul_pow]
    exact le_of_eq (by ring)

abbrev BilForm (n : ℕ) := Domain n →L[ℝ] Domain n →L[ℝ] ℝ
abbrev CubForm (n : ℕ) := Domain n →L[ℝ] BilForm n
local instance bilNormed (n : ℕ) : NormedAddCommGroup (BilForm n) := inferInstance
local instance bilSpace (n : ℕ) : NormedSpace ℝ (BilForm n) := inferInstance

def grad₂ (g : Domain n → ℝ) := fderiv ℝ (fderiv ℝ g)
def grad₃ (g : Domain n → ℝ) := fderiv ℝ (grad₂ g)

variable {T Y : ℝ} {g : Domain n → ℝ} {B : CubForm n}

lemma coeff_bound {F : Tensor n} (ht : 1 ≤ T) (hf : BoundedTensor F T)
    (hb : ∀ x y z, B x y z = F x y ⬝ᵥ z) : ‖B‖ ≤ n*T := by
  have htp : 0 < T := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [Real.norm_eq_abs,hb]
  apply (dot_upper _ _).trans
  rw [mul_assoc (n:ℝ) T,mul_assoc (n:ℝ) (T*‖x‖)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf x y)
    (Nat.cast_nonneg n)) (norm_nonneg _)

def growth (n : ℕ) (C Y : ℝ) := 1 + 4*C^2*(Y+n)

lemma growth_one (n : ℕ) (hy : 0 ≤ Y) (C : ℝ) : 1 ≤ growth n C Y := by
  unfold growth
  exact le_add_of_nonneg_right (by positivity)

lemma near_mono {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → W} {b : W} {A A' R R' : ℝ}
    (h : Near f b N R A) (hr : R' ≤ R) (ha : A ≤ A') :
    Near f b N R' A' :=
  ⟨h.smooth,fun x hx i hi => (h.bound x (hx.trans hr) i hi).trans ha⟩

lemma first_near (hc : 2 ≤ C) (hy : 0 ≤ Y) (ht : 1 ≤ T)
    (hB : ‖B‖ ≤ n*T) (hg : ContDiff ℝ ∞ g)
    (h : Near (grad₃ g) B N (C+C+C) Y)
    (v : Domain n) (hv : ‖v‖ ≤ C) :
    Near (fderiv ℝ (delta g v)) (grad₂ g 0 v) N C (growth n C Y * T) := by
  rw [fd_delta hg]
  have h1 := near_center (smooth_fd (smooth_fd hg))
    (near_mono h (by linarith : C+C ≤ C+C+C) le_rfl) (by linarith) hy
  have hcp : 0 < C := by linarith
  apply near_mono (peel (smooth_fd hg) h1 hc (by positivity) hv) le_rfl
  have h2 : Y + ‖B‖ ≤ (Y+n)*T := by linarith [le_mul_of_one_le_right hy ht]
  have htp : 0 ≤ T := by linarith
  have h3 : 0 ≤ C^2*(Y+n)*T := by positivity
  unfold growth
  linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg C),h3,ht]

lemma second_near (hc : 2 ≤ C) (hy : 0 ≤ Y)
    (hg : ContDiff ℝ ∞ g) (h : Near (grad₃ g) B N (C+C+C) Y)
    (v w : Domain n) (hv : ‖v‖ ≤ C) (hw : ‖w‖ ≤ C) :
    Near (fderiv ℝ (delta (delta g v) w)) (B v w) N C (growth n C Y * 1) := by
  rw [fd_delta (smooth_delta hg v),fd_delta hg]
  have h1 := peel (smooth_fd (smooth_fd hg)) h hc hy hv
  have hcp : 0 < C := by linarith
  apply near_mono (peel (smooth_delta (smooth_fd hg) v) (b:=B v) _ hc
    (mul_nonneg hcp.le hy) hw) le_rfl
  · unfold growth
    linarith only [show 0 ≤ C^2*Y by positivity,show 0 ≤ C^2*(n:ℝ) by positivity]
  · rw [fd_delta (smooth_fd hg)]
    exact h1

def waveCost (n N : ℕ) (C Y Z M : ℝ) :=
  max (sampleCost n N C Z (growth n C Y) (prodCost N M M))
    (sampleCost n N C Z (growth n C Y)
      (prodCost N (prodCost N M M) (prodCost N M M)))

lemma corrW_zero {w : Domain n → ℝ} (hs : ∀ x, w x ≠ 0 → ‖x‖ ≤ C) (h : Domain n) :
    ∀ x, corrW w h x ≠ 0 → ‖x‖ ≤ C :=
  fun x hx => hs x (fun he => hx (by simp [corrW,he]))

lemma jet_local {H M Z : ℝ} {A : Operator n} {F : Tensor n} {m : ℕ} {w : Domain n → ℝ}
    (hc : 4 ≤ C) (hy : 0 ≤ Y) (hz : 1 ≤ Z) (hm : 0 ≤ M) (ht : 1 ≤ T)
    (hk : waveCost n (invDeg n m) C Y Z M ≤ K)
    (hchar : AllJets char (invDeg n m) Z)
    (hfit : Fits L T C) (hwide : Wide L H C) (hbound : BoundedTensor F T)
    (hsym : SymTensor F) (hthick : 2*C ≤ T → Thick F (m+steps m) (T/C))
    (hw : AllJets w (invDeg n m) M) (hw' : ∀ x, |w x| ≤ 1)
    (hs : ∀ x, w x ≠ 0 → ‖x‖ ≤ 2)
    (hg : ContDiff ℝ ∞ g)
    (hess : ∀ h x, A (embed h) ⬝ᵥ L x = grad₂ g 0 (coord L h) x)
    (hB : ∀ x y z, B x y z = F x y ⬝ᵥ z)
    (h : Near (grad₃ g) B (invDeg n m) (C+C+C) Y) :
    LocalControl L F A (waveSample L w g) m H T C K := by
  have hs' : ∀ x, w x ≠ 0 → ‖x‖ ≤ C := fun x hx => (hs _ hx).trans (by linarith)
  have hm' : 0 ≤ prodCost (invDeg n m) M M := by unfold prodCost; positivity
  refine ⟨ht,hfit,hwide,hbound,hsym,hthick,?_,?_,?_,?_⟩
  · intro a ha
    exact (hs _ (fun he => ha (by simp [waveSample,he]))).trans (by linarith)
  · intro x
    rw [waveSample,norm_mul,(char_spec _).2,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hw' _
  · intro a ha
    rw [wave_corr]
    exact wave_diff (by linarith) hz (growth_one n hy C) hm' ht hchar (jets_corr hw hm _)
      (corrW_zero hs' _) (smooth_delta hg _) (hess a)
      (first_near (by linarith) hy ht (coeff_bound ht hbound hB) hg h _ (lattice_iff.mp ha))
      ((le_max_left _ _).trans hk)
  · intro a ha b hb
    rw [wave_corr,wave_corr]
    have he (x : Domain n) : cubicFreq L F a b (L x) = B (coord L a) (coord L b) x := by
      change F _ _ ⬝ᵥ L.symm (L x) = _
      rw [LinearEquiv.symm_apply_apply,hB]
    exact wave_diff (by linarith) hz (growth_one n hy C) (by unfold prodCost; positivity)
      le_rfl hchar (jets_corr (jets_corr hw hm _) hm' _) (corrW_zero (corrW_zero hs' _) _)
      (smooth_delta (smooth_delta hg _) _) he
      (second_near (by linarith) hy hg h _ _ (lattice_iff.mp ha) (lattice_iff.mp hb))
      ((le_max_right _ _).trans hk)

variable {S : Domain n →L[ℝ] Domain n} {H A : ℝ}

def dil (H : ℝ) (S : Domain n →L[ℝ] Domain n) := H⁻¹ • S

def zoom (g : Domain n → ℝ) (H : ℝ) (S : Domain n →L[ℝ] Domain n) (z : Domain n) :=
  (H^4) • ((fun x => g (x+z)) ∘ dil H S)

lemma zoom_value (g : Domain n → ℝ) (z x : Domain n) :
    zoom g H S z x = H^4*g (H⁻¹ • S x + z) := rfl

lemma zoom_smooth (hg : ContDiff ℝ ∞ g) (z : Domain n) :
    ContDiff ℝ ∞ (zoom g H S z) := by
  exact contDiff_const.smul ((hg.comp (contDiff_id.add contDiff_const)).comp (dil H S).contDiff)

lemma zoom_rule (hg : ContDiff ℝ ∞ g) (z x : Domain n) (i : ℕ) :
    iteratedFDeriv ℝ i (zoom g H S z) x =
      (H^4) • (iteratedFDeriv ℝ i g (H⁻¹ • S x + z)).compContinuousLinearMap (fun _ => dil H S) := by
  have h : ContDiff ℝ ∞ (fun x => g (x+z)) := hg.comp (contDiff_id.add contDiff_const)
  unfold zoom
  rw [iteratedFDeriv_const_smul_apply ((h.comp (dil H S).contDiff).of_le
    (nat_smooth i)).contDiffAt, (dil H S).iteratedFDeriv_comp_right h _ (nat_smooth i),
    iteratedFDeriv_comp_add_right]
  rfl

lemma deriv3_eval (g : Domain n → ℝ) (x : Domain n) (m : Fin 3 → Domain n) :
    iteratedFDeriv ℝ 3 g x m = grad₃ g x (m 0) (m 1) (m 2) := by
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_two_apply]
  rfl

lemma zoom_third (hg : ContDiff ℝ ∞ g) (hh : 1 ≤ H) (z x a b c : Domain n) :
    grad₃ (zoom g H S z) x a b c = H * grad₃ g (H⁻¹ • S x+z) (S a) (S b) (S c) := by
  have hp : 0 < H := by linarith
  have he := congrArg (fun M => M ![a,b,c]) (zoom_rule (H:=H) (S:=S) hg z x 3)
  simp only [smul_apply,deriv3_eval,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at he
  change grad₃ (zoom g H S z) x a b c =
    H^4 * grad₃ g (H⁻¹ • S x+z) (H⁻¹ • S a) (H⁻¹ • S b) (H⁻¹ • S c) at he
  rw [he]
  simp only [map_smul,smul_apply,smul_eq_mul]
  field_simp

lemma zoom_second (hg : ContDiff ℝ ∞ g) (hh : 1 ≤ H) (z a b : Domain n) :
    grad₂ (zoom g H S z) 0 a b = grad₂ g z (H • S a) (H • S b) := by
  have hp : 0 < H := by linarith
  have he := congrArg (fun M => M ![a,b]) (zoom_rule (H:=H) (S:=S) hg z 0 2)
  simp only [smul_apply,iteratedFDeriv_two_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero,smul_zero,zero_add] at he
  change grad₂ (zoom g H S z) 0 a b = H^4 * grad₂ g z (H⁻¹ • S a) (H⁻¹ • S b) at he
  rw [he]
  simp only [map_smul,smul_apply,smul_eq_mul]
  field_simp

lemma grad₃_symm (hg : ContDiff ℝ ∞ g) (z x y w : Domain n) :
    grad₃ g z x y w = grad₃ g z x w y := by
  have h1 : Differentiable ℝ (grad₂ g) :=
    (smooth_fd (smooth_fd hg)).differentiable (by simp)
  have he (a b : Domain n) :
      fderiv ℝ (fun t => grad₂ g t a b) z x = grad₃ g z x a b := by
    have hd : DifferentiableAt ℝ (fun t => grad₂ g t a) z :=
      (h1 z).clm_apply (differentiableAt_const _)
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply (h1 z) (differentiableAt_const _)]
    simp [grad₃]
  have hf : (fun t => grad₂ g t y w) = fun t => grad₂ g t w y := by
    funext t
    exact (hg.contDiffAt.isSymmSndFDerivAt (by simp; exact_mod_cast nat_smooth 2)) y w
  rw [← he,← he w y,hf]

lemma grad₃_norm (g : Domain n → ℝ) (x : Domain n) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (grad₃ g) x‖ = ‖iteratedFDeriv ℝ (i+3) g x‖ := by
  unfold grad₃ grad₂
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]

lemma grad₃_move (hg : AllJets g (N+4) A) (x y : Domain n) :
    ‖grad₃ g x - grad₃ g y‖ ≤ A * ‖x-y‖ := by
  have hd := (smooth_fd (smooth_fd (smooth_fd hg.smooth))).differentiable (by simp)
  apply (convex_univ : Convex ℝ (Set.univ : Set (Domain n))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) _ (Set.mem_univ _) (Set.mem_univ _)
  intro z _
  change ‖fderiv ℝ (grad₃ g) z‖ ≤ _
  rw [← norm_iteratedFDeriv_one,grad₃_norm]
  exact hg.bound _ _ (by omega)

lemma zoom_high (ha : 1 ≤ A) (hh : 1 ≤ H) (hg : AllJets g (N+4) A)
    (hs : ‖S‖ ≤ (n:ℝ)+1) (x z : Domain n) (i : ℕ) (hi : 4 ≤ i) (hi' : i ≤ N+4) :
    ‖iteratedFDeriv ℝ i (zoom g H S z) x‖ ≤ A * ((n:ℝ)+1)^(N+4) := by
  have hp : 0 < H := by linarith
  have hap : 0 < A := by linarith
  rw [zoom_rule hg.smooth,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < H^4)]
  apply (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by positivity)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,dil,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hs i
  have h2 := h1.trans (pow_le_pow_right₀ (by simp) hi')
  rw [mul_pow,inv_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (hg.bound _ i hi')
    (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity) hap.le) (by positivity)).trans
  have hp' := pow_le_pow_right₀ hh hi
  calc
    _ ≤ H^i * (A*((H^i)⁻¹*((n:ℝ)+1)^(N+4))) := mul_le_mul_of_nonneg_right hp' (by positivity)
    _ = _ := by field_simp

lemma form_apply (B : CubForm n) (x y z : Domain n) :
    |B x y z| ≤ ‖B‖*‖x‖*‖y‖*‖z‖ := by
  exact ((B x y).le_opNorm z).trans (mul_le_mul_of_nonneg_right
    (((B x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y)))
    (norm_nonneg z))

lemma form_norm (B : CubForm n) (ha : 0 ≤ A)
    (h : ∀ x y z, |B x y z| ≤ A*‖x‖*‖y‖*‖z‖) : ‖B‖ ≤ A := by
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact h x y

def errCost (n N : ℕ) (A C D : ℝ) :=
  A*((n:ℝ)+1)^(N+4) * (1+C+C+C) + A*D*((n:ℝ)+1)^3

lemma zoom_gap (ha : 1 ≤ A) (hh : 1 ≤ H) (hg : AllJets g (N+4) A)
    (hs : ‖S‖ ≤ (n:ℝ)+1) {D : ℝ} (hd : 0 ≤ D)
    (z a : Domain n) (hz : H*‖z-a‖ ≤ D) :
    ‖grad₃ (zoom g H S z) 0 - grad₃ (zoom g H S a) 0‖ ≤ A*D*((n:ℝ)+1)^3 := by
  have hp : 0 < H := by linarith
  have hap : 0 < A := by linarith
  apply form_norm _ (by positivity)
  intro x y w
  simp only [sub_apply,zoom_third hg.smooth hh,map_zero,smul_zero,zero_add,
    ← mul_sub,abs_mul,abs_of_pos hp]
  have h1 : H * ‖grad₃ g z-grad₃ g a‖ ≤ A*D := by
    linarith only [mul_le_mul_of_nonneg_left (grad₃_move hg z a) hp.le,
      mul_le_mul_of_nonneg_left hz hap.le]
  have h2 (x) : ‖S x‖ ≤ ((n:ℝ)+1)*‖x‖ :=
    (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have h3 := form_apply (grad₃ g z - grad₃ g a) (S x) (S y) (S w)
  apply (mul_le_mul_of_nonneg_left h3 hp.le).trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  apply (mul_le_mul (mul_le_mul (mul_le_mul h1 (h2 x) (by positivity) (by positivity))
    (h2 y) (by positivity) (by positivity)) (h2 w) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

lemma zoom_near (ha : 1 ≤ A) (hh : 1 ≤ H) (hg : AllJets g (N+4) A)
    (hs : ‖S‖ ≤ (n:ℝ)+1) {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (z a : Domain n) (hz : H*‖z-a‖ ≤ D) :
    Near (grad₃ (zoom g H S z)) (grad₃ (zoom g H S a) 0) N (C+C+C) (errCost n N A C D) := by
  have hap : 0 < A := by linarith
  have hf : ContDiff ℝ ∞ (grad₃ (zoom g H S z)) := smooth_fd (smooth_fd (smooth_fd (zoom_smooth (S:=S) (H:=H) hg.smooth z)))
  refine ⟨hf.sub contDiff_const,fun x hx i hi => ?_⟩
  unfold errCost
  by_cases hi' : i = 0
  · subst i
    rw [norm_iteratedFDeriv_zero]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (grad₃ (zoom g H S z) 0) _).trans
    apply add_le_add _ (zoom_gap ha hh hg hs hd z a hz)
    have h1 : ‖grad₃ (zoom g H S z) x - grad₃ (zoom g H S z) 0‖ ≤
        A*((n:ℝ)+1)^(N+4)*‖x-0‖ := by
      apply (convex_univ : Convex ℝ (Set.univ : Set (Domain n))).norm_image_sub_le_of_norm_fderiv_le
        (fun t _ => hf.differentiable (by simp) t) _ (Set.mem_univ _) (Set.mem_univ _)
      intro y _
      rw [← norm_iteratedFDeriv_one,grad₃_norm]
      exact zoom_high ha hh hg hs _ _ _ (by decide) (by omega)
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [sub_const_jet hf _ x _ (by omega),grad₃_norm]
  apply (zoom_high ha hh hg hs _ _ _ (by omega) (by omega)).trans
  exact (le_mul_of_one_le_right (by positivity) (by linarith)).trans (le_add_of_nonneg_right (by positivity))

/- Freeze the cubic at the outer center. At every inner center the
normalized third derivative differs from that frozen tensor by a bounded
amount. Keep the Hessian at the inner center itself. -/
def cubicShape (g : Domain n → ℝ) (a : Domain n) (H : ℝ) : Tri n :=
  H • LinearMap.mk₂ ℝ (fun x y => (grad₃ g a x y).toLinearMap)
    (by intro x y z;ext;simp) (by intro c x y;ext;simp)
    (by intro x y z;ext;simp) (by intro c x y;ext;simp)

lemma cubic_eq (g : Domain n → ℝ) (a x y z : Domain n) :
    cubicShape g a H x y z = H * grad₃ g a x y z := rfl

lemma cubic_small (hh : 1 ≤ H) (hg : AllJets g (N+4) A) (a : Domain n) :
    Small (cubicShape g a H) (A*H) := by
  have hp : 0 < H := by linarith
  have h1 := hg.bound a 3 (by omega)
  rw [← show ‖iteratedFDeriv ℝ 0 (grad₃ g) a‖ = ‖iteratedFDeriv ℝ 3 g a‖ from
    grad₃_norm g a 0,norm_iteratedFDeriv_zero] at h1
  intro x y z
  rw [cubic_eq,abs_mul,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left (form_apply _ _ _ _) hp.le).trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_comm A]
  gcongr

def axes (L : Shape n) (H : ℝ) := (normalShape L H).toContinuousLinearMap

lemma axes_apply (hh : 1 ≤ H) (L : Shape n) (x : Domain n) :
    H • axes L H x = L x := by
  change H • H⁻¹ • L x = _
  rw [smul_inv_smul₀ (by linarith : H ≠ 0)]

lemma axes_norm (hh : 1 ≤ H) (hsize : ∀ x, ‖L x‖ ≤ (n+1:ℝ)*H*‖x‖) :
    ‖axes L H‖ ≤ (n:ℝ)+1 := by
  have hp : 0 < H := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h1 := hsize x
  rw [← axes_apply hh,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_comm _ H,mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 hp

def quadOp (g : Domain n → ℝ) (z : Domain n) : Operator n where
  toFun v := fun i => grad₂ g z v (Pi.single i 1)
  map_add' := by intros;ext;simp
  map_smul' := by intros;ext;simp

lemma quad_dot (g : Domain n → ℝ) (z v w : Domain n) :
    quadOp g z v ⬝ᵥ w = grad₂ g z v w := by
  have hw : (∑ i, w i • (Pi.single i 1 : Domain n)) = w := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  nth_rw 2 [← hw]
  simp [dotProduct,quadOp,map_sum,mul_comm]

lemma model_quad (hh : 1 ≤ H) (hg : ContDiff ℝ ∞ g) (z : Domain n) (L : Shape n)
    (h : Grid n) (x : Domain n) :
    quadOp g z (embed h) ⬝ᵥ L x = grad₂ (zoom g H (axes L H) z) 0 (coord L h) x := by
  rw [zoom_second hg hh,axes_apply hh,axes_apply hh,coord,LinearEquiv.apply_symm_apply,quad_dot]

lemma model_cubic (hh : 1 ≤ H) (hg : ContDiff ℝ ∞ g) (a : Domain n) (L : Shape n)
    (x y z : Domain n) :
    grad₃ (zoom g H (axes L H) a) 0 x y z =
      pull (cubicShape g a H) (normalShape L H) x y ⬝ᵥ z := by
  rw [zoom_third hg hh,pull_dot,cubic_eq,map_zero,smul_zero,zero_add]
  rfl

lemma model_local {m : ℕ} {D M Z : ℝ} {w : Domain n → ℝ}
    (hc : 4 ≤ C) (hd : 0 ≤ D) (ha : 1 ≤ A) (hz : 1 ≤ Z) (hm : 0 ≤ M) (hh : 1 ≤ H)
    (hk : waveCost n (invDeg n m) C (errCost n (invDeg n m) A C D) Z M ≤ K)
    (hchar : AllJets char (invDeg n m) Z)
    (hw : AllJets w (invDeg n m) M) (hw' : ∀ x, |w x| ≤ 1)
    (hs : ∀ x, w x ≠ 0 → ‖x‖ ≤ 2)
    (hg : AllJets g (invDeg n m+4) A)
    {a z : Domain n} (hza : H*‖z-a‖ ≤ D)
    (had : Adapted L (cubicShape g a H) m H T C) :
    LocalControl L (pull (cubicShape g a H) (normalShape L H))
      (quadOp g z) (waveSample L w (zoom g H (axes L H) z)) m H T C K := by
  have hcp : 0 < C := by linarith
  have hap : 0 < A := by linarith
  have hs' := axes_norm hh had.size
  have hb := model_cubic hh hg.smooth a L
  have hsym : SymTensor (pull (cubicShape g a H) (normalShape L H)) := by
    intro x y t
    rw [← hb,← hb]
    exact grad₃_symm (zoom_smooth hg.smooth _) _ _ _ _
  exact jet_local hc (by unfold errCost; positivity) hz hm had.ht hk hchar had.fits had.wide
    had.bound hsym had.thick hw hw' hs (zoom_smooth hg.smooth _) (model_quad hh hg.smooth z L)
    hb (zoom_near ha hh hg hs' hcp.le hd z a hza)

def projection (θ : Values) : Values →L[ℝ] ℝ :=
  (dotMap θ).toContinuousLinearMap

def scalar (f : Domain n → Values) (θ : Values) := (projection θ) ∘ f

def size₂ (θ : Values) := |θ 0| + |θ 1|

lemma scalar_at (f : Domain n → Values) (θ : Values) (x : Domain n) :
    scalar f θ x = θ 0*f x 0 + θ 1*f x 1 := by
  change θ ⬝ᵥ f x = _
  rw [dotProduct, Fin.sum_univ_two]

lemma projection_norm (θ : Values) : ‖projection θ‖ ≤ size₂ θ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold size₂; positivity)
  intro x
  change |θ ⬝ᵥ x| ≤ _
  rw [dotProduct,Fin.sum_univ_two,size₂,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm x 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm x 1) (abs_nonneg _))

lemma scalar_jets {f : Domain n → Values} {D : ℝ}
    (hf : AllJets f N D) (_hd : 0 ≤ D) (θ : Values) (hθ : size₂ θ ≤ 2) :
    AllJets (scalar f θ) N (2*D) := by
  refine ⟨(projection θ).contDiff.comp hf.smooth,fun x i hi => ?_⟩
  exact ((projection θ).norm_iteratedFDeriv_comp_left hf.smooth.contDiffAt (nat_smooth i)).trans
    (mul_le_mul ((projection_norm _).trans hθ) (hf.bound _ _ hi) (norm_nonneg _) (by norm_num))

def Curved (f : Domain n → Values) (U : Set (Domain n)) :=
  ∀ x ∈ U, ∀ θ : Values, (∑ i : Fin 2, (θ i)^2) = 1 → (hessian f x θ).det ≠ 0

variable {f : Domain n → Values} {U : Set (Domain n)}

lemma scalar_deriv (hf : ContDiff ℝ ∞ f) (z : Domain n) (θ : Values) (v w : Domain n) :
    grad₂ (scalar f θ) z v w = θ ⬝ᵥ (iteratedFDeriv ℝ 2 f z ![v,w]) := by
  have he : grad₂ (scalar f θ) z v w = iteratedFDeriv ℝ 2 (scalar f θ) z ![v,w] := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [he,scalar,ContinuousLinearMap.iteratedFDeriv_comp_left _
    hf.contDiffAt (by exact_mod_cast nat_smooth 2)]
  rfl

lemma hessian_entry (hf : ContDiff ℝ ∞ f) (z : Domain n) (θ : Values) (i j : Fin n) :
    hessian f z θ i j = grad₂ (scalar f θ) z (Pi.single i 1) (Pi.single j 1) := by
  rw [scalar_deriv hf,hessian,Matrix.of_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro l _
  let g : Values →L[ℝ] ℝ := ContinuousLinearMap.proj l
  change θ l * iteratedFDeriv ℝ 2 (g ∘ f) z _ = _
  rw [g.iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast nat_smooth 2)]
  rfl

lemma pencil_eq (hf : ContDiff ℝ ∞ f) (z v : Domain n) (θ : Values) :
    quadOp (scalar f θ) z v = Matrix.vecMul v (hessian f z θ) := by
  ext j
  have hv : (∑ i, v i • (Pi.single i 1 : Domain n)) = v := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  change grad₂ _ z v _ = _
  nth_rw 1 [← hv]
  simp [Matrix.vecMul,dotProduct,map_sum,hessian_entry hf]

lemma pencil_apply (hf : ContDiff ℝ ∞ f) (z v : Domain n) (θ : Values) (i : Fin n) :
    quadOp (scalar f θ) z v i = θ ⬝ᵥ (iteratedFDeriv ℝ 2 f z ![v,Pi.single i 1]) :=
  scalar_deriv hf _ _ _ _

lemma pencil_smul (hf : ContDiff ℝ ∞ f) (z v : Domain n) (θ : Values) (c : ℝ) :
    quadOp (scalar f (c • θ)) z v = c • quadOp (scalar f θ) z v := by
  ext
  simp only [pencil_apply hf,smul_dotProduct,Pi.smul_apply]

lemma pencil_sub (hf : ContDiff ℝ ∞ f) (z v : Domain n) (θ φ : Values) :
    (quadOp (scalar f θ) z - quadOp (scalar f φ) z) v =
      quadOp (scalar f (θ-φ)) z v := by
  ext
  simp only [pencil_apply hf,sub_dotProduct,LinearMap.sub_apply,Pi.sub_apply]

lemma pencil_nonzero (hf : ContDiff ℝ ∞ f) (hc : Curved f U) {z : Domain n} (hz : z ∈ U)
    (θ : Values) (v : Domain n) (hθ : size₂ θ = 1) (hv : ‖v‖ = 1) :
    quadOp (scalar f θ) z v ≠ 0 := by
  let t := ∑ i : Fin 2, (θ i)^2
  have ht : 0 < t := by
    unfold t
    rw [Fin.sum_univ_two]
    by_contra! h
    have h0 : θ 0 = 0 := by nlinarith [sq_nonneg (θ 1)]
    have h1 : θ 1 = 0 := by nlinarith [sq_nonneg (θ 0)]
    simp [size₂,h0,h1] at hθ
  let c := (Real.sqrt t)⁻¹
  have hu := hc z hz (c • θ) (by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    change c^2*t = 1
    rw [show c = (Real.sqrt t)⁻¹ by rfl,inv_pow,Real.sq_sqrt ht.le,inv_mul_cancel₀ ht.ne'])
  have hi := Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu))
  intro he
  have hh : v = 0 := hi (by dsimp; rw [← pencil_eq hf,pencil_smul hf,he,smul_zero,Matrix.zero_vecMul])
  simp [hh] at hv

lemma size₂_le (θ : Values) : ‖θ‖ ≤ size₂ θ := by
  apply (pi_norm_le_iff_of_nonneg (by unfold size₂; positivity : 0 ≤ size₂ θ)).mpr
  intro i
  fin_cases i
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

lemma size₂_smul (r : ℝ) (θ : Values) : size₂ (r • θ) = |r| * size₂ θ := by
  simp [size₂,mul_add,abs_mul]

lemma size₂_compact : IsCompact {θ : Values | size₂ θ = 1} := by
  apply (isCompact_closedBall (0:Values) 1).of_isClosed_subset
  · exact isClosed_eq (by unfold size₂;fun_prop) continuous_const
  · intro θ hθ
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (size₂_le θ).trans (le_of_eq hθ)

lemma pencil_cont (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x : Domain n × Values × Domain n =>
      quadOp (scalar f x.2.1) x.1 x.2.2) := by
  simp_rw [pencil_eq hf]
  apply Continuous.matrix_vecMul (by fun_prop)
  apply continuous_matrix
  intro i j
  simp_rw [hessian_entry hf,scalar_deriv hf]
  apply Continuous.dotProduct (by fun_prop)
  simp_rw [iteratedFDeriv_two_apply]
  exact ((((smooth_fd (smooth_fd hf)).continuous.comp continuous_fst).clm_apply continuous_const).clm_apply continuous_const)

lemma unit_control (hf : ContDiff ℝ ∞ f) (hc : Curved f U) (hu : IsCompact U) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ z ∈ U, ∀ θ : Values, size₂ θ = 1 →
      ∀ v : Domain n, ‖v‖ = 1 → 1 ≤ C*‖quadOp (scalar f θ) z v‖ ∧
        ‖quadOp (scalar f θ) z v‖ ≤ C := by
  let T := U ×ˢ ({θ : Values | size₂ θ = 1} ×ˢ Metric.sphere (0:Domain n) 1)
  have ht : IsCompact T := hu.prod (size₂_compact.prod (isCompact_sphere _ _))
  let g := fun x : Domain n × Values × Domain n =>
    ‖quadOp (scalar f x.2.1) x.1 x.2.2‖
  have hg : Continuous g := (pencil_cont hf).norm
  have hp (x) (hx : x ∈ T) : 0 < g x := by
    apply norm_pos_iff.mpr
    exact pencil_nonzero hf hc hx.1 x.2.1 x.2.2 hx.2.1
      (by simpa [Metric.mem_sphere] using hx.2.2)
  obtain ⟨A,hA⟩ := ht.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨B,hB⟩ := ht.exists_bound_of_continuousOn
    (hg.continuousOn.inv₀ (fun x hx => (hp x hx).ne'))
  refine ⟨max 4 (max A B),le_max_left _ _,?_⟩
  intro z hz θ hθ v hv
  let x := (z,θ,v)
  have hx : x ∈ T := ⟨hz,hθ,by simpa [Metric.mem_sphere] using hv⟩
  have h1 := hB x hx
  rw [Pi.inv_apply,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp x hx)),
    inv_le_iff_one_le_mul₀ (hp x hx)] at h1
  change 1 ≤ _ * g x ∧ g x ≤ _
  constructor
  · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (hp _ hx).le)
  · exact (le_abs_self _).trans ((hA x hx).trans (le_max_of_le_right (le_max_left _ _)))

def Pencils (f : Domain n → Values) (U : Set (Domain n)) (C : ℝ) :=
  ∀ z ∈ U, ∀ θ : Values, 0 < size₂ θ → Elliptic (quadOp (scalar f θ) z) (size₂ θ) C

lemma uniform_pencil (hf : ContDiff ℝ ∞ f) (hc : Curved f U) (hu : IsCompact U) :
    ∃ C : ℝ, 4 ≤ C ∧ Pencils f U C := by
  obtain ⟨C,hc,h⟩ := unit_control hf hc hu
  refine ⟨C,hc,?_⟩
  intro z hz θ hθ
  have bound (v : Domain n) :
      size₂ θ * ‖v‖ ≤ C * ‖quadOp (scalar f θ) z v‖ ∧
      ‖quadOp (scalar f θ) z v‖ ≤ C * size₂ θ * ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hp := norm_pos_iff.mpr hv
    obtain ⟨h1,h2⟩ := h z hz ((size₂ θ)⁻¹ • θ)
      (by rw [size₂_smul,abs_of_pos (inv_pos.mpr hθ),inv_mul_cancel₀ hθ.ne'])
      (‖v‖⁻¹ • v) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])
    rw [pencil_smul hf,map_smul,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hθ),abs_of_pos (inv_pos.mpr hp)] at h1 h2
    field_simp at h1 h2
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  exact ⟨fun v => (bound v).1,fun v => (bound v).2⟩

def direction (q : ℕ) (k : Freq) : Values := ![(k.1:ℝ)/q,(k.2:ℝ)/q]

lemma direction_size {q : ℕ} (hq : 1 ≤ q) {k : Freq} (hk : k ∈ band q) :
    size₂ (direction q k) ≤ 2 := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  simp only [band,Finset.mem_product,Finset.mem_Icc] at hk
  have h1 : |(k.1:ℝ)| ≤ q := abs_le.mpr (by exact_mod_cast hk.1)
  have h2 : |(k.2:ℝ)| ≤ q := abs_le.mpr (by exact_mod_cast hk.2)
  simp [direction,size₂,abs_div,← add_div]
  rw [div_le_iff₀ hp]
  linarith

lemma direction_diff (q : ℕ) (k j : Freq) :
    size₂ (direction q k - direction q j) = l1 k j / q := by
  simp [direction,size₂,l1,← sub_div,abs_div,add_div]

lemma regular_of_pencil (hf : ContDiff ℝ ∞ f)
    {C E H : ℝ} (hc : 4 ≤ C) (h : Pencils f U C) {z : Domain n} (hz : z ∈ U)
    {q : ℕ} (hq : 1 ≤ q) (hh : H^2 = q) (he : C ≤ E) :
    Regular E H q (fun k => quadOp (scalar f (direction q k)) z) := by
  intro k hk j hj hkj
  rw [hh,← direction_diff]
  have hp : 0 < size₂ (direction q k - direction q j) := by
    rw [direction_diff]
    exact div_pos (l1_pos hkj) (by exact_mod_cast (show 0 < q from hq))
  have h1 := h z hz _ hp
  refine ⟨?_,fun v => ?_,fun v => ?_⟩
  · apply le_trans (b:=size₂ (direction q k)+size₂ (direction q j))
    · simp only [size₂,Pi.sub_apply]
      linarith only [abs_sub (direction q k 0) (direction q j 0),
        abs_sub (direction q k 1) (direction q j 1)]
    linarith [direction_size hq hk,direction_size hq hj]
  · rw [pencil_sub hf]
    exact (h1.lower v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  · rw [pencil_sub hf]
    exact (h1.upper v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hp.le) (norm_nonneg _))

lemma hessian_local {f₁ f₂ : Domain n → Values} {z : Domain n} (he : f₁ =ᶠ[𝓝 z] f₂)
    (θ : Values) : hessian f₁ z θ = hessian f₂ z θ := by
  ext i j
  simp only [hessian,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro l _
  have h : (fun x => f₁ x l) =ᶠ[𝓝 z] (fun x => f₂ x l) :=
    he.mono (fun _ h => congrFun h l)
  rw [(h.iteratedFDeriv ℝ 2).eq_of_nhds]

lemma extend_graph {K : Set (Domain n)} (ho : IsOpen U) (hk : IsCompact K)
    (hu : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (hc : Curved f U) :
    ∃ (g : Domain n → Values) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      Curved g (Metric.cthickening r K) ∧ Set.EqOn g f (Metric.cthickening r K) := by
  obtain ⟨R,hR⟩ := hk.isBounded.subset_ball 0
  obtain ⟨u,h1,h2,_⟩ := (ho.inter (Metric.isOpen_ball (x:=(0:Domain n)) (ε:=R))).exists_contDiff_support_eq
    (n:=⊤)
  have hsm : ContDiff ℝ ∞ u := h2
  have hmem (x) : u x ≠ 0 ↔ x ∈ U ∩ Metric.ball 0 R := by
    rw [← h1]; rfl
  have hn (x) (hx : x ∈ K) : u x ≠ 0 := (hmem x).mpr ⟨hu hx,hR hx⟩
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (hsm.continuous.continuousOn.inv₀ hn)
  let B := max 1 (M+1)
  have hbp : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let V := {x | 1/B < ‖u x‖}
  have hop : IsOpen V := isOpen_lt continuous_const hsm.continuous.norm
  have hV : K ⊆ V := by
    intro x hx
    have hh := hM x hx
    rw [Pi.inv_apply,norm_inv] at hh
    have he : ‖u x‖⁻¹ < B := hh.trans_lt (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    rw [inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr (hn x hx))] at he
    change 1/B < ‖u x‖
    rw [div_lt_iff₀ hbp]
    nlinarith
  obtain ⟨r,hr,hr'⟩ := hk.exists_cthickening_subset_open hop hV
  let b : ContDiffBump (0:ℝ) :=
    ⟨(1/B)/2,1/B,by positivity,by linarith [show 0 < 1/B by positivity]⟩
  let g := fun x => (1-b (u x)) • f x
  have heq (x) (hx : x ∈ V) : g x = f x := by
    have hh : b.rOut ≤ dist (u x) 0 := by rw [dist_zero_right]; exact le_of_lt hx
    simp [g,b.zero_of_le_dist hh]
  have hne (x) (hx : x ∈ V) : u x ≠ 0 :=
    norm_pos_iff.mp (lt_trans (by positivity : 0 < 1/B) hx)
  refine ⟨g,r,hr,?_,?_,?_,fun x hx => heq x (hr' hx)⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : u x = 0
    · have hev : (fun y => b (u y)) =ᶠ[𝓝 x] (fun _ => (1:ℝ)) :=
        b.eventuallyEq_one.comp_tendsto (by rw [← h]; exact hsm.continuous.continuousAt)
      apply (contDiffAt_const (c:=(0:Values))).congr_of_eventuallyEq
      filter_upwards [hev] with y hy
      simp [g,hy]
    have hb : ContDiff ℝ ∞ b := b.contDiff
    exact (contDiffAt_const.sub (hb.comp hsm).contDiffAt).smul
      (hf.contDiffAt (ho.mem_nhds ((hmem x).mp h).1))
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Domain n) R)
    intro x hx
    apply Metric.ball_subset_closedBall
    apply ((hmem x).mp _).2
    intro h
    have hb := b.eventuallyEq_one.eq_of_nhds
    exact hx (by simp [g,h,hb])
  · intro x hx θ hθ
    have h := hr' hx
    have hh : g =ᶠ[𝓝 x] f := by
      filter_upwards [hop.mem_nhds h] with y hy
      exact heq _ hy
    rw [hessian_local hh]
    exact hc x ((hmem x).mp (hne x h)).1 θ hθ

/- Average the cutoff over integer outer centers at scale H. For each
frequency insert a second cutoff in its chosen box and divide by its
lattice mass. The inner centers range over a common set of size O(H^n). -/
def bump (n : ℕ) : ContDiffBump (0:Domain n) := ⟨1,2,by norm_num,by norm_num⟩

lemma bump_one {x : Domain n} (hx : ‖x‖ ≤ 1) : bump n x = 1 :=
  (bump n).one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right];exact hx)

lemma bump_sup {x : Domain n} (hx : bump n x ≠ 0) : ‖x‖ ≤ 2 := by
  by_contra! hc
  exact hx ((bump n).zero_of_le_dist (by rw [dist_zero_right]; exact hc.le))

lemma of_box {h : Grid n} {R : ℝ} (hr : 0 ≤ R) (hh : h ∈ gridBox n R) :
    ‖embed h‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  have hi := Fintype.mem_piFinset.mp hh i
  rw [Finset.mem_Icc] at hi
  have ht : (h i).natAbs ≤ ⌊R⌋₊ := by omega
  simpa [embed] using (show ((h i).natAbs:ℝ) ≤ R from (Nat.cast_le.mpr ht).trans (Nat.floor_le hr))

lemma box_lower (n : ℕ) {H : ℝ} (hh : 1 ≤ H) : H^n ≤ ((gridBox n H).card:ℝ) := by
  simp [gridBox,Fintype.card_piFinset,Int.card_Icc,sub_neg_eq_add]
  rw [show ((⌊H⌋₊:ℤ)+1+⌊H⌋₊).toNat = 2*⌊H⌋₊+1 by omega]
  push_cast
  exact pow_le_pow_left₀ (by linarith) (by linarith [Nat.lt_floor_add_one H,Nat.cast_nonneg (α:=ℝ) ⌊H⌋₊]) _

def nearBox (a : Grid n) (R : ℝ) := (gridBox n R).image (a+·)

lemma near_iff {a z : Grid n} {R : ℝ} (hr : 0 ≤ R) :
    z ∈ nearBox a R ↔ ‖embed z - embed a‖ ≤ R := by
  constructor
  · intro hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    rw [embed_add,add_sub_cancel_left]
    exact of_box hr hv
  · intro hz
    exact Finset.mem_image.mpr ⟨z-a,in_gridBox _ _ (by rw [embed_sub]; exact hz),add_sub_cancel _ _⟩

lemma near_card (a : Grid n) {R : ℝ} (hr : 1 ≤ R) : ((nearBox a R).card:ℝ) ≤ (3*R)^n := by
  exact (Nat.cast_le.mpr Finset.card_image_le).trans (gridBox_card _ hr)

def point (q : ℕ) (x : Grid n) : Domain n := fun i => (x i:ℝ)/q

lemma point_eq (q : ℕ) (x : Grid n) : point q x = (q:ℝ)⁻¹ • embed x := by
  ext i
  simp [point,embed,div_eq_inv_mul]

lemma point_norm {q : ℕ} (hq : 1 ≤ q) (x : Grid n) :
    (q:ℝ)*‖point q x‖ = ‖embed x‖ := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [point_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_inv_cancel_left₀ hp.ne']

lemma point_dist {q : ℕ} (hq : 1 ≤ q) (x y : Grid n) :
    (q:ℝ)*‖point q x-point q y‖ = ‖embed x-embed y‖ := by
  have h : point q (x-y) = point q x-point q y := by simp only [point_eq,embed_sub,smul_sub]
  rw [← h,point_norm hq,embed_sub]

def outerWeight (a : Grid n) (H : ℝ) (x : Grid n) :=
  bump n (H⁻¹ • (embed x-embed a))

lemma outer_one {a x : Grid n} {H : ℝ} (hh : 1 ≤ H) (hx : ‖embed x-embed a‖ ≤ H) :
    outerWeight a H x = 1 := by
  have hp : 0 < H := by linarith
  apply bump_one
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
  exact hx

lemma outer_sup {a x : Grid n} {H : ℝ} (hh : 1 ≤ H) (hx : outerWeight a H x ≠ 0) :
    ‖embed x-embed a‖ ≤ 2*H := by
  have hp : 0 < H := by linarith
  have h := bump_sup hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm H] at h
  exact h

variable {H D R : ℝ} {q : ℕ}

def reach (n : ℕ) : ℝ := 2*(n+1:ℝ)+2

lemma two_reach (n : ℕ) : 2 ≤ reach n := by
  unfold reach
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma point_gap (hh : 1 ≤ H) (hq : 1 ≤ q) (he : H^2 = q)
    {a z : Grid n} (hz : ‖embed z-embed a‖ ≤ D*H) :
    H*‖point q z-point q a‖ ≤ D := by
  apply le_of_mul_le_mul_right _ (by linarith : 0 < H)
  rw [mul_right_comm,← sq,he,point_dist hq]
  exact hz

def AtBox (f : Domain n → Values) (q : ℕ) (H : ℝ) (a : Grid n) (B : ℝ) :=
  ∀ s : Finset (Grid n), (∀ x, outerWeight a H x ≠ 0 → x ∈ s) →
    ∑ k ∈ band q, ‖fourier s (outerWeight a H) (gphase f q) k‖ ≤ B * H^n

lemma outer_norm (hh : 1 ≤ H) (s I : Finset (Grid n)) (Y : Grid n → Values)
    (k : Freq) :
    ‖fourier s (fun x => (∑ a ∈ I, outerWeight a H x) / H^n) Y k‖ * H^n ≤
      ∑ a ∈ I, ‖fourier s (outerWeight a H) Y k‖ := by
  have hp : 0 < H := by linarith
  have he :
      fourier s (fun x => (∑ a ∈ I, outerWeight a H x) / H^n) Y k * ((H^n:ℝ):ℂ) =
        ∑ a ∈ I, fourier s (outerWeight a H) Y k := by
    unfold fourier
    rw [Finset.sum_mul,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_right_comm,← Complex.ofReal_mul,div_mul_cancel₀ _ (by positivity),Complex.ofReal_sum,
      Finset.sum_mul]
  have h := norm_sum_le I (fun a => fourier s (outerWeight a H) Y k)
  rw [← he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < H^n)] at h
  exact h

lemma outer_cover (hh : 1 ≤ H) {K : Set (Domain n)} {f : Domain n → Values}
    {B F : ℝ} (hb : 0 < B)
    (I : Finset (Grid n)) (hi : (I.card:ℝ) ≤ F * (q:ℝ)^n)
    (hcover : ∀ x : Grid n, point q x ∈ K → nearBox x H ⊆ I)
    (hlocal : ∀ a ∈ I, AtBox f q H a B) :
    WeylCover f K q (F*B) := by
  let s := I.biUnion (fun a => nearBox a (2*H))
  let w := fun x => (∑ a ∈ I, outerWeight a H x) / H^n
  have hp : 0 < H := by linarith
  have h1 (a) (ha : a ∈ I) (x) (hx : outerWeight a H x ≠ 0) : x ∈ s :=
    Finset.mem_biUnion.mpr ⟨a,ha,(near_iff (by positivity)).mpr (outer_sup hh hx)⟩
  have h2 (a x : Grid n) : 0 ≤ outerWeight a H x := (bump n).nonneg
  refine ⟨s,w,fun x _ => div_nonneg (Finset.sum_nonneg (fun _ _ => h2 _ _)) (by positivity),?_,?_⟩
  · intro x hx
    have hc := hcover x hx
    constructor
    · exact h1 x (hc ((near_iff hp.le).mpr (by simp;linarith))) x (by
        rw [outer_one hh (by simp;linarith)]; norm_num)
    unfold w
    rw [le_div_iff₀ (by positivity),one_mul]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hc (fun a _ _ => h2 a x))
    have hi' : (nearBox x H).card = (gridBox n H).card :=
      Finset.card_image_of_injective _ (add_right_injective x)
    have ho (a) (ha : a ∈ nearBox x H) : outerWeight a H x = 1 :=
      outer_one hh (by rw [norm_sub_rev]; exact (near_iff hp.le).mp ha)
    rw [Finset.sum_congr rfl ho,Finset.sum_const,hi',nsmul_eq_mul,mul_one]
    exact box_lower n hh
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < H^n)
    rw [Finset.sum_mul]
    apply (Finset.sum_le_sum (fun k _ => outer_norm hh s I (gphase f q) k)).trans
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (fun a ha => hlocal a ha s (h1 a ha))).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hi (by positivity)).trans
    exact le_of_eq (by ring)

def BoxEstimate (f : Domain n → Values) (K : Set (Domain n)) (B : ℝ) :=
  ∀ (q : ℕ) (H : ℝ), 1 ≤ q → 1 ≤ H → H^2 = q → ∀ a : Grid n,
    (∀ z ∈ nearBox a (reach n*H), point q z ∈ K) → AtBox f q H a B

lemma from_boxes {K : Set (Domain n)} {f : Domain n → Values} {r B : ℝ}
    (hk : IsCompact K) (hr : 0 < r) (hb : 0 < B)
    (hbox : BoxEstimate f (Metric.cthickening r K) B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, WeylCover f K q C := by
  classical
  obtain ⟨A,hA⟩ := hk.isBounded.subset_closedBall 0
  let R := 1+|A|
  have hR : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg _)
  have hRp : 0 < R := by linarith
  refine ⟨(3*R)^n*B,by positivity,?_⟩
  have hu : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,hu.eventually (eventually_ge_atTop
    (((reach n+1)/r)^2))] with q hq hq'
  change ((reach n+1)/r)^2 ≤ (q:ℝ) at hq'
  let H := Real.sqrt (q:ℝ)
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hh : 1 ≤ H := Real.one_le_sqrt.mpr hq1
  have hp : 0 < H := by linarith
  have ht : H^2 = q := Real.sq_sqrt (by positivity)
  have hrr := Real.le_sqrt_of_sq_le hq'
  rw [div_le_iff₀ hr] at hrr
  change reach n + 1 ≤ H*r at hrr
  let I := (gridBox n (R*q)).filter (fun a =>
    ∃ x : Grid n, point q x ∈ K ∧ ‖embed x - embed a‖ ≤ H)
  have hi : (I.card:ℝ) ≤ (3*R)^n*(q:ℝ)^n := by
    rw [← mul_pow,mul_assoc]
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
      (gridBox_card _ (one_le_mul_of_one_le_of_one_le hR hq1))
  apply outer_cover hh hb I hi
  · intro x hx a ha
    have hxa := (near_iff hp.le).mp ha
    refine Finset.mem_filter.mpr ⟨in_gridBox a _ ?_,x,hx,by rwa [norm_sub_rev]⟩
    have hv := hA hx
    rw [Metric.mem_closedBall,dist_zero_right] at hv
    have h1 : ‖embed x‖ ≤ (q:ℝ)*|A| := by
      rw [← point_norm hq]
      exact mul_le_mul_of_nonneg_left (hv.trans (le_abs_self _)) (by positivity)
    have h2 : H ≤ (q:ℝ) := by nlinarith
    unfold R
    linarith only [h1,h2,hxa,norm_le_norm_sub_add (embed a) (embed x)]
  intro a ha
  apply hbox _ _ hq hh ht a
  intro z hz
  obtain ⟨x,hx,hxa⟩ := (Finset.mem_filter.mp ha).2
  have hreach := two_reach n
  have hza := (near_iff (show 0 ≤ reach n * H from mul_nonneg (by linarith) hp.le)).mp hz
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ hx
  rw [dist_eq_norm]
  have hzx : ‖embed z-embed x‖ ≤ (reach n+1)*H := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (embed z) (embed a) (embed x)
    rw [norm_sub_rev (embed a)] at h1
    linarith only [h1,hza,hxa]
  exact le_of_mul_le_mul_left ((point_gap hh hq ht hzx).trans hrr) hp

lemma boxes_transfer {K : Set (Domain n)} {f g : Domain n → Values} {B : ℝ}
    (he : Set.EqOn g f K) (hbox : BoxEstimate g K B) : BoxEstimate f K B := by
  intro q H hq hh ht a ha s hs
  have h1 (k : Freq) : fourier s (outerWeight a H) (gphase f q) k =
      fourier s (outerWeight a H) (gphase g q) k := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : outerWeight a H x = 0
    · simp [hx]
    have hp : 0 < H := by linarith
    have h2 := mul_le_mul_of_nonneg_right (two_reach n) hp.le
    have hy := he (ha x ((near_iff (by linarith)).mpr ((outer_sup hh hx).trans h2)))
    have h3 : gphase f q x = gphase g q x := by
      ext i
      change (q:ℝ)*f (point q x) i = (q:ℝ)*g (point q x) i
      rw [hy]
    rw [h3]
  simp_rw [h1]
  exact hbox q H hq hh ht a ha s hs

def bumpMass (L : Shape n) : ℝ := ∑ h ∈ lattice L 2, bump n (coord L h)

lemma bump_mass (L : Shape n) : mass L ≤ bumpMass L := by
  have hs : lattice L 1 ⊆ lattice L 2 := fun h hh =>
    lattice_iff.mpr ((lattice_iff.mp hh).trans (by norm_num))
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun h _ _ => (bump n).nonneg (x:=coord L h)))
  rw [Finset.sum_congr rfl (fun x hx => bump_one (lattice_iff.mp hx)),Finset.sum_const,
    nsmul_eq_mul,mul_one]
  exact le_rfl

lemma bump_mass_pos (L : Shape n) : 0 < bumpMass L := (mass_pos L).trans_le (bump_mass L)

def windowed (L : Shape n) (a z : Grid n) (H : ℝ) (Y : Grid n → Values) (k : Freq) :=
  ∑ h ∈ lattice L 2, (bump n (coord L h):ℂ) *
    ((outerWeight a H (z+h):ℂ) * phase k (Y (z+h)))

lemma shift_sum (s : Finset (Grid n)) (a : Grid n) (hh : 1 ≤ H)
    (hs : ∀ x, outerWeight a H x ≠ 0 → x ∈ s)
    (h : Grid n) (he : ‖embed h‖ ≤ 2*(n+1:ℝ)*H)
    (Y : Grid n → Values) (k : Freq) :
    (∑ z ∈ nearBox a (reach n*H), (outerWeight a H (z+h):ℂ) * phase k (Y (z+h))) =
      fourier s (outerWeight a H) Y k := by
  let Z := nearBox a (reach n*H)
  let u := fun x => (outerWeight a H x:ℂ) * phase k (Y x)
  have h1 (x) (hx : x ∈ Function.support u) : outerWeight a H x ≠ 0 :=
    fun ht => hx (by simp [u,ht])
  have h2 : Function.support u ⊆ (↑s : Set (Grid n)) := fun x hx => hs x (h1 _ hx)
  have h3 : Function.support u ⊆ (↑(Z.image (·+h)) : Set (Grid n)) := by
    intro x hx
    have hp : 0 < H := by linarith
    refine Finset.mem_image.mpr ⟨x-h,(near_iff (by unfold reach; positivity)).mpr ?_,sub_add_cancel _ _⟩
    rw [embed_sub,sub_right_comm]
    apply (norm_sub_le _ _).trans
    unfold reach
    linarith only [he,outer_sup hh (h1 x hx)]
  have h4 := (finsum_eq_finsetSum_of_support_subset u h3).symm.trans
    (finsum_eq_finsetSum_of_support_subset u h2)
  rw [Finset.sum_image (by exact fun _ _ _ _ h => add_right_cancel h)] at h4
  exact h4

lemma inner_sum (s : Finset (Grid n)) (a : Grid n) (hh : 1 ≤ H)
    (hs : ∀ x, outerWeight a H x ≠ 0 → x ∈ s)
    (hl : ∀ x, ‖L x‖ ≤ (n+1:ℝ)*H*‖x‖) (Y : Grid n → Values) (k : Freq) :
    (∑ z ∈ nearBox a (reach n*H), windowed L a z H Y k) =
      (bumpMass L:ℂ) * fourier s (outerWeight a H) Y k := by
  unfold windowed bumpMass
  rw [Finset.sum_comm,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hx
  rw [← Finset.mul_sum,shift_sum s a hh hs]
  have hp : 0 < H := by linarith
  have h1 := (hl (coord L h)).trans
    (mul_le_mul_of_nonneg_left (lattice_iff.mp hx) (by positivity))
  rw [coord,LinearEquiv.apply_symm_apply] at h1
  linarith only [h1]

def relative (L : Shape n) (a z : Grid n) (H : ℝ) (Y : Grid n → Values) (k : Freq) :=
  ‖windowed L a z H Y k‖ / bumpMass L

lemma relative_unit (L : Shape n) (a z : Grid n) (H : ℝ) (Y : Grid n → Values) (k : Freq) :
    0 ≤ relative L a z H Y k ∧ relative L a z H Y k ≤ 1 := by
  have hp := bump_mass_pos L
  unfold relative
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hp,one_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h _
  have hc : ‖phase k (Y (z+h))‖ = 1 := (char_spec _).2
  have hx : 0 ≤ outerWeight a H (z+h) := (bump n).nonneg
  rw [norm_mul,norm_mul,hc,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg (bump n).nonneg]
  exact mul_le_of_le_one_right (bump n).nonneg (bump n).le_one

lemma relative_sum (s : Finset (Grid n)) (a : Grid n) (hh : 1 ≤ H)
    (hs : ∀ x, outerWeight a H x ≠ 0 → x ∈ s)
    (hl : ∀ x, ‖L x‖ ≤ (n+1:ℝ)*H*‖x‖) (Y : Grid n → Values) (k : Freq) :
    ‖fourier s (outerWeight a H) Y k‖ ≤
      ∑ z ∈ nearBox a (reach n*H), relative L a z H Y k := by
  have hp := bump_mass_pos L
  unfold relative
  rw [← Finset.sum_div,le_div_iff₀ hp,mul_comm]
  apply le_trans _ (norm_sum_le _ _)
  rw [inner_sum s a hh hs hl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]

def centerCost (n : ℕ) (P : ℝ) := (3 * reach n)^n * P

lemma sum_boxes (a : Grid n) (hh : 1 ≤ H) (f : Domain n → Values)
    (L : Freq → Shape n) (hl : ∀ k ∈ band q, ∀ x, ‖L k x‖ ≤ (n+1:ℝ)*H*‖x‖)
    (P : ℝ) (hp : 0 ≤ P)
    (h : ∀ z ∈ nearBox a (reach n*H),
      (∑ k ∈ band q, relative (L k) a z H (gphase f q) k) ≤ P) :
    AtBox f q H a (centerCost n P) := by
  intro s hs
  apply (Finset.sum_le_sum (fun k hk => relative_sum s a hh hs (hl k hk) (gphase f q) k)).trans
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hr : 1 ≤ reach n*H := one_le_mul_of_one_le_of_one_le (by linarith [two_reach n]) hh
  apply (mul_le_mul_of_nonneg_right (near_card a hr) hp).trans
  rw [← mul_assoc,mul_pow,centerCost,mul_right_comm]

def blend (L : Shape n) (a z : Grid n) (H : ℝ) (x : Domain n) :=
  bump n x * bump n (axes L H x + H⁻¹ • (embed z-embed a))

lemma blend_unit (L : Shape n) (a z : Grid n) (H : ℝ) (x : Domain n) :
    |blend L a z H x| ≤ 1 := by
  unfold blend
  rw [abs_of_nonneg (mul_nonneg (bump n).nonneg (bump n).nonneg)]
  exact mul_le_one₀ (bump n).le_one (bump n).nonneg (bump n).le_one

lemma blend_sup (L : Shape n) (a z : Grid n) (H : ℝ) (x : Domain n) :
    blend L a z H x ≠ 0 → ‖x‖ ≤ 2 :=
  fun h => bump_sup (fun he => h (by simp [blend,he]))

def mixCost (n N : ℕ) (M : ℝ) := prodCost N M (M*((n:ℝ)+1)^N)

lemma blend_jets {M : ℝ} (hm : 1 ≤ M) (hw : AllJets (bump n) N M)
    (hs : ‖axes L H‖ ≤ (n:ℝ)+1) (a z : Grid n) :
    AllJets (blend L a z H) N (mixCost n N M) := by
  have hmp : 0 < M := by linarith
  have hf := affine_jets (by simp) hmp.le hw (H⁻¹ • (embed z-embed a)) (axes L H) hs
  refine ⟨hw.smooth.mul hf.smooth,fun x i hi => ?_⟩
  exact prod_bound hmp.le (by positivity) hi hw.smooth hf.smooth x
    (fun j hj => hw.bound x j (hj.trans hi)) (fun j hj => hf.bound x j (hj.trans hi))

lemma axes_coord (L : Shape n) (H : ℝ) (h : Grid n) :
    axes L H (coord L h) = H⁻¹ • embed h := by
  change H⁻¹ • L (L.symm (embed h)) = _
  rw [LinearEquiv.apply_symm_apply]

lemma blend_coord (L : Shape n) (a z h : Grid n) (H : ℝ) :
    blend L a z H (coord L h) = bump n (coord L h) * outerWeight a H (z+h) := by
  rw [blend,axes_coord,← smul_add,add_comm (embed h),sub_add_eq_add_sub,← embed_add,outerWeight]

lemma zoom_phase (f : Domain n → Values) (k : Freq) (hq : 1 ≤ q)
    (_hh : 1 ≤ H) (he : H^2 = q) (L : Shape n) (z h : Grid n) :
    char (zoom (scalar f (direction q k)) H (axes L H) (point q z) (coord L h)) =
      phase k (gphase f q (z+h)) := by
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  have h1 : H⁻¹ • axes L H (coord L h) + point q z = point q (z+h) := by
    rw [axes_coord,smul_smul,← sq,inv_pow,he,point_eq,point_eq,embed_add,smul_add,add_comm]
  rw [zoom_value,h1,scalar_at,phase,show H^4=(q:ℝ)^2 by rw [← he];ring]
  congr 1
  change (q:ℝ)^2 * ((k.1:ℝ)/q*f (point q (z+h)) 0 + (k.2:ℝ)/q*f (point q (z+h)) 1) =
    k.1*((q:ℝ)*f (point q (z+h)) 0) + k.2*((q:ℝ)*f (point q (z+h)) 1)
  field_simp

lemma relative_le_sample (f : Domain n → Values) (k : Freq) (hq : 1 ≤ q)
    (hh : 1 ≤ H) (he : H^2 = q) (L : Shape n) (a z : Grid n) :
    mass L * relative L a z H (gphase f q) k ≤ amp (waveSample L (blend L a z H)
      (zoom (scalar f (direction q k)) H (axes L H) (point q z))) := by
  let u := waveSample L (blend L a z H) (zoom (scalar f (direction q k)) H (axes L H) (point q z))
  have hs : Function.support u ⊆ (↑(lattice L 2) : Set (Grid n)) :=
    fun h hx => lattice_iff.mpr (blend_sup L a z H _ (fun he => hx (by simp [u,waveSample,he])))
  have h1 : (∑ᶠ h, u h) = windowed L a z H (gphase f q) k := by
    rw [finsum_eq_finsetSum_of_support_subset u hs]
    apply Finset.sum_congr rfl
    intro h _
    unfold u; rw [waveSample,blend_coord,zoom_phase f k hq hh he,Complex.ofReal_mul,mul_assoc]
  have hp := bump_mass_pos L
  change mass L * (_ / bumpMass L) ≤ ‖∑ᶠ h, u h‖
  rw [h1,← mul_div_assoc,div_le_iff₀ hp,mul_comm (mass L)]
  exact mul_le_mul_of_nonneg_left (bump_mass L) (norm_nonneg _)

lemma freq_pos (n : ℕ) {E : ℝ} (he : 1 ≤ E) : 0 < freqConst n E := by
  have hep : 0 < E := by linarith
  unfold freqConst gapConst baseConst scaleConst
  positivity

lemma box_main {m : ℕ} {f : Domain n → Values} {U : Set (Domain n)}
    {A C Z M K E F : ℝ} (hm : 385 ≤ m) (hn : 128 ≤ n) (hn' : 60*shapePower m+1 ≤ n)
    (ha : 1 ≤ A) (hg : AllJets f (invDeg n m + 4) A)
    (hc : 4 ≤ C) (hc' : 4*(n+1:ℝ)^2 ≤ C) (hcw : widthCost n ≤ C) (hcl : shapeLimit n (2*A) ≤ C)
    (hz : 1 ≤ Z) (hz' : AllJets char (invDeg n m) Z)
    (hm' : 1 ≤ M) (hb : AllJets (bump n) (invDeg n m) M)
    (hk : 2*(cap n C)^2 ≤ K)
    (hk' : waveCost n (invDeg n m) C (errCost n (invDeg n m) (2*A) C (reach n))
      Z (mixCost n (invDeg n m) M) ≤ K)
    (he : 4 ≤ E) (hp : Pencils f U E) (hef : E ≤ F) (hf : hitCost n m C K ≤ F) :
    BoxEstimate f U (centerCost n (freqConst n F)) := by
  classical
  intro q H hq hh ht a hlocal
  have hj (k) (h : k ∈ band q) : AllJets (scalar f (direction q k)) (invDeg n m+4) (2*A) :=
    scalar_jets hg (by linarith) _ (direction_size hq h)
  have hshape (k) (h : k ∈ band q) : ∃ (L : Shape n) (T : ℝ),
      Adapted L (cubicShape (scalar f (direction q k)) (point q a) H) m H T C :=
    shape_exists (by linarith : 1 ≤ 2*A) hh (cubic_small hh (hj k h) _) hn' hc' hcw hcl
  choose! L T had using hshape
  have hfp := freq_pos n (by linarith : 1 ≤ F)
  apply sum_boxes a hh f L (fun k h => (had k h).size) _ hfp.le
  intro z hz₁
  have hreg := regular_of_pencil hg.smooth he hp (hlocal z hz₁) hq ht hef
  apply total_local hn hm (by linarith) hk hh hq ht hf _ hreg _
    (fun k _ => relative_unit _ _ _ _ _ _)
  intro k h
  have hv := had k h
  have hD : 0 ≤ reach n := by linarith [two_reach n]
  have hH : 0 < H := by linarith
  have hza := point_gap hh hq ht ((near_iff (by positivity)).mp hz₁)
  have hmp : 0 < M := by linarith
  have hw := blend_jets hm' hb (axes_norm hh hv.size) a z
  have hw' : 0 ≤ mixCost n (invDeg n m) M := by unfold mixCost prodCost; positivity
  exact ⟨L k,_,_,T k,model_local hc hD (by linarith : 1 ≤ 2*A) hz hw' hh hk' hz'
    hw (blend_unit _ _ _ _) (blend_sup _ _ _ _) (hj k h) hza hv,
    relative_le_sample f k hq hh ht _ a z⟩

lemma estimate_all {m : ℕ} (hm : 385 ≤ m) (hn : 128 ≤ n) (hn' : 60*shapePower m+1 ≤ n) :
    Estimate n := by
  intro U X f ho hx hu hs hp
  obtain ⟨g,r,hr,hg,hgs,hc,he⟩ := extend_graph ho hx hu hs hp
  obtain ⟨E,hE,hp'⟩ := uniform_pencil hg hc hx.cthickening
  obtain ⟨A,hA,hg'⟩ := compact_jets hg hgs (invDeg n m+4)
  obtain ⟨Z,hZ,hz⟩ := char_jets (invDeg n m)
  obtain ⟨M,hM,hb⟩ := compact_jets (show ContDiff ℝ ∞ (bump n) from (bump n).contDiff)
    (bump n).hasCompactSupport (invDeg n m)
  let C := max (max 4 (4*(n+1:ℝ)^2)) (max (widthCost n) (shapeLimit n (2*A)))
  let K := max (2*(cap n C)^2) (waveCost n (invDeg n m) C
    (errCost n (invDeg n m) (2*A) C (reach n)) Z (mixCost n (invDeg n m) M))
  let F := max E (hitCost n m C K)
  have he' : E ≤ F := le_max_left _ _
  have hh : BoxEstimate g (Metric.cthickening r X) (centerCost n (freqConst n F)) :=
    box_main (A:=A) (C:=C) (K:=K) hm hn hn' hA hg'
      (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
      hZ hz hM hb (le_max_left _ _) (le_max_right _ _) hE hp' he' (le_max_right _ _)
  have hFP := freq_pos n (by linarith : 1 ≤ F)
  have hRP : 0 < reach n := by linarith [two_reach n]
  exact from_boxes hx hr (by unfold centerCost; positivity) (boxes_transfer he hh)

lemma full_bound :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      IsLUB {e : ℝ | AdmissibleExponent n e} (2 : ℝ) := by
  apply conclusion (max 128 (60*shapePower 385+1))
  intro n hn _
  exact estimate_all (le_refl 385) ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
end
end OMA.RationalPoints

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_23204.main := by
  exact OMA.RationalPoints.full_bound
