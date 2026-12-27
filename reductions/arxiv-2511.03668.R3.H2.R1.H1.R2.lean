import OMAReductions.R_arxiv_2511_03668_R3_H2_R1
import Mathlib

/-!
# A matching obstruction for two-distance Borsuk

Credit: @Antimony67. We use the spectral lemmas of the parent reduction.
Source question: Oleg Musin, https://arxiv.org/abs/2511.03668

Set k = b²/(b²-a²), where a < b are the distances. Join the pairs at
distance a. The objective in this file is to color by singletons and
pairs, with no assumption that the points are spherical.

Theorem pairing_theorem covers nonintegral k or n ≤ 4k(k−1)+3 in all
dimensions. Theorem obstruction_triangles gives at least 2k³ ordered
short triangles in a counterexample. For n ≤ 2d+2 and d ≤ 63 this
leaves just k=2 through 6, with restricted orders and triangle counts.

The weighted_pairing theorem applies to arbitrary distances. In particular,
almost_equidistant_pairing treats finite sets in which some two of
every three points are at the diameter, in arbitrary dimension.
-/

namespace OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2

open Matrix Polynomial
open OMA.R_arxiv_2511_03668_R3_H2_R1

section Spectrum

variable {V : Type} [Fintype V]

lemma null_rank (M : Matrix V V ℝ) :
    M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card V := by
  simpa only [Matrix.rank, Module.finrank_pi] using
    LinearMap.finrank_range_add_finrank_ker M.mulVecLin

lemma ker_mul {M : Matrix V V ℝ} {v : V → ℝ} :
    v ∈ LinearMap.ker M.mulVecLin ↔ M *ᵥ v = 0 := Iff.rfl

variable [DecidableEq V]

set_option maxHeartbeats 500000 in
/-- A nonintegral eigenvalue of an integer matrix uses at least two
degrees per copy in the characteristic polynomial. The second matrix
may be rational and have smaller rank at zero. -/
theorem poly_budget (A : Matrix V V ℤ) (C : Matrix V V ℚ) (x : ℝ)
    (hne : x ≠ 0) (hni : ¬ ∃ z : ℤ, (z : ℝ) = x)
    (ha : (A.map (algebraMap ℤ ℝ) - x • (1 : Matrix V V ℝ)).rank < Fintype.card V)
    (m t : ℕ)
    (hm : (C.map (algebraMap ℚ ℝ) - x • (1 : Matrix V V ℝ)).rank + m ≤ Fintype.card V)
    (ht : (C.map (algebraMap ℚ ℝ)).rank + t ≤ Fintype.card V) :
    2*m + t ≤ Fintype.card V := by
  have hab := mult_bound (A.map (algebraMap ℤ ℝ)) x
  rw [Matrix.charpoly_map] at hab
  have hi : IsIntegral ℤ x := by
    have hr := (rootMultiplicity_pos (A.charpoly_monic.map (algebraMap ℤ ℝ)).ne_zero
      (x := x)).mp (by omega)
    rw [IsRoot, eval_map_algebraMap] at hr
    exact ⟨_, A.charpoly_monic, hr⟩
  have hq : IsIntegral ℚ x := hi.tower_top
  have hd : 2 ≤ (minpoly ℚ x).natDegree := by
    by_contra! hg
    have he : (minpoly ℚ x).natDegree = 1 := by
      have := minpoly.natDegree_pos hq
      omega
    obtain ⟨r, rfl⟩ := minpoly.natDegree_eq_one_iff.mp he
    have hr : IsIntegral ℤ r := by
      obtain ⟨f, hm', he'⟩ := hi
      refine ⟨f, hm', (algebraMap ℚ ℝ).injective ?_⟩
      change (algebraMap ℚ ℝ) (aeval r f) = _
      rw [map_zero, ← aeval_algebraMap_apply]
      exact he'
    obtain ⟨z,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
    exact hni ⟨z, by simp⟩
  have hc := mult_bound (C.map (algebraMap ℚ ℝ)) x
  have hz := mult_bound (C.map (algebraMap ℚ ℝ)) 0
  rw [Matrix.charpoly_map] at hc hz
  rw [zero_smul, sub_zero] at hz
  have hf := C.charpoly_monic.ne_zero
  have hf' := (C.charpoly_monic.map (algebraMap ℚ ℝ)).ne_zero
  have hdiv := power_dvd (isIntegral_zero : IsIntegral ℚ (0 : ℝ)) t C.charpoly hf (by omega)
  rw [minpoly.zero] at hdiv
  obtain ⟨g,hg⟩ := hdiv
  rw [hg,Polynomial.map_mul,Polynomial.map_pow, map_X] at hf' hc
  have hr : ¬ IsRoot ((X : ℝ[X])^t) x := by
    simp [IsRoot, pow_ne_zero t hne]
  rw [rootMultiplicity_mul hf', rootMultiplicity_eq_zero hr, zero_add] at hc
  have hg' : g ≠ 0 := by intro h; apply hf; rw [hg,h,mul_zero]
  have hmg := natDegree_le_of_dvd (power_dvd hq m g hg' (by omega)) hg'
  rw [natDegree_pow] at hmg
  have he := C.charpoly_natDegree_eq_dim
  rw [hg,natDegree_mul (pow_ne_zero _ X_ne_zero) hg', natDegree_X_pow] at he
  have := Nat.mul_le_mul_left m hd
  omega

/-- A rational matrix with two specified zero columns has two degrees
reserved for zero. -/
lemma two_zero_columns (C : Matrix V V ℝ) (i j : V) (hij : i ≠ j)
    (hi : ∀ v, C v i = 0) (hj : ∀ v, C v j = 0) :
    C.rank + 2 ≤ Fintype.card V := by
  let T := Finset.univ \ ({i,j} : Finset V)
  have h : Cᵀ.rank ≤ T.card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro v hv
    have ho : v = i ∨ v = j := by simp [T] at hv; tauto
    ext w
    rcases ho with rfl | rfl
    · exact hi w
    · exact hj w
  rw [Matrix.rank_transpose] at h
  have he : T.card + 2 = Fintype.card V := by
    have h' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({i,j} : Finset V))
    simpa [T,hij] using h'
  omega


set_option maxHeartbeats 800000 in
/-- Two rational constraints on an eigenspace let us zero two columns
without moving that eigenspace. Use the mass constraint and a weighted one. -/
theorem remove_two (A : Matrix V V ℤ) (x : ℝ)
    (hne : x ≠ 0) (hni : ¬ ∃ z : ℤ, (z : ℝ) = x)
    (M : Matrix V V ℝ) (hM : M = A.map (algebraMap ℤ ℝ) - x • (1 : Matrix V V ℝ))
    (d : V → ℤ) (i j : V) (hij : d i ≠ d j)
    (hs : ∀ v, M *ᵥ v = 0 → ∑ u, v u = 0)
    (hw : ∀ v, M *ᵥ v = 0 → ∑ u, (d u : ℝ)*v u = 0) :
    2 * Module.finrank ℝ (LinearMap.ker M.mulVecLin) + 2 ≤ Fintype.card V := by
  have hne' : i ≠ j := fun he => hij (congrArg d he)
  let t (v : V) : ℚ := ((d v : ℚ)-d j)/((d i : ℚ)-d j)
  let C : Matrix V V ℚ := Matrix.of fun a b =>
    (A a b : ℚ) - ((A a i : ℚ) - A a j) * t b - A a j
  have hti : t i = 1 := div_self (sub_ne_zero.mpr (by exact_mod_cast hij))
  have htj : t j = 0 := by simp [t]
  let B := C.map (algebraMap ℚ ℝ)
  have hz : B.rank + 2 ≤ Fintype.card V := by
    apply two_zero_columns _ i j hne'
    · intro v
      simp [B,C,hti]
    · intro v
      simp [B,C,htj]
  by_cases h : M.rank < Fintype.card V
  · have ht (v : V → ℝ) (hv : M *ᵥ v = 0) : ∑ u, (t u : ℝ) * v u = 0 := by
      simp only [t, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, div_mul_eq_mul_div,
        ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib]
      rw [hw _ hv, ← Finset.mul_sum, hs _ hv]
      simp
    have hk : LinearMap.ker M.mulVecLin ≤
        LinearMap.ker (B - x • (1 : Matrix V V ℝ)).mulVecLin := by
      intro v hv
      rw [ker_mul] at hv ⊢
      have he : B *ᵥ v = (A.map (algebraMap ℤ ℝ)) *ᵥ v := by
        funext a
        change (∑ l, B a l * v l) = ∑ l, (A a l : ℝ) * v l
        have hb (l : V) : B a l = (A a l : ℝ) -
            ((A a i : ℝ) - A a j) * (t l : ℝ) - A a j := by
          change (((A a l : ℚ) - ((A a i : ℚ) - A a j) * t l - A a j : ℚ) : ℝ) = _
          simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast]
        calc
          _ = ∑ l, ((A a l : ℝ) * v l - ((A a i : ℝ) - A a j) * ((t l : ℝ) * v l)
              - (A a j : ℝ) * v l) := by
            apply Finset.sum_congr rfl
            intro l _
            rw [hb]
            ring
          _ = _ := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, ht _ hv, hs _ hv, mul_zero, mul_zero, sub_zero, sub_zero]
      rw [sub_mulVec,he,← sub_mulVec,← hM]
      exact hv
    have ha : (A.map (algebraMap ℤ ℝ) - x • (1 : Matrix V V ℝ)).rank < Fintype.card V := hM ▸ h
    apply poly_budget A C x hne hni ha _ 2 _ hz
    have hh := Submodule.finrank_mono hk
    have hb := null_rank (B - x • (1 : Matrix V V ℝ))
    change (B - x • (1 : Matrix V V ℝ)).rank + _ ≤ _
    omega
  · have := null_rank M
    omega

omit [DecidableEq V] in
/-- Symmetry lets us take moments of an eigenvector against a preimage
of the constant vector. -/
lemma symm_sum (M : Matrix V V ℝ) (h : Mᵀ = M) (v u : V → ℝ) :
    ∑ i, v i * (M *ᵥ u) i = ∑ i, u i * (M *ᵥ v) i := by
  simpa only [h, dotProduct] using Matrix.dotProduct_transpose_mulVec M v u

set_option maxHeartbeats 700000 in
/-- Saturation of the half-dimension bound makes the block regular if it
can solve a constant right-hand side with nonpositive total mass. That
is impossible for a nonempty block with positive row sums. -/
theorem strict_nonintegral [Nonempty V] (A : Matrix V V ℤ) (k : ℝ)
    (hk : 0 < k) (hni : ¬ ∃ z : ℤ, (z : ℝ) = -k)
    (M : Matrix V V ℝ) (hM : M = A.map (algebraMap ℤ ℝ) - (-k) • (1 : Matrix V V ℝ))
    (hsym : Mᵀ = M) (hpos : ∀ i j, 0 ≤ A i j)
    (u : V → ℝ) (hu : M *ᵥ u = fun _ => 1) (hm : ∑ i, u i ≤ 0) :
    2 * Module.finrank ℝ (LinearMap.ker M.mulVecLin) + 2 ≤ Fintype.card V := by
  let d i := ∑ j, A i j
  have hd i : (M *ᵥ (fun _ => 1)) i = (d i : ℝ) + k := by
    rw [hM, sub_mulVec, smul_mulVec, one_mulVec]
    simp [d, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
  have hdne : ∃ i j, d i ≠ d j := by
    by_contra! h
    obtain ⟨j⟩ := ‹Nonempty V›
    have hnn : 0 ≤ d j := Finset.sum_nonneg (fun i _ => hpos j i)
    have hp : 0 ≤ (d j : ℝ) + k := add_nonneg (by exact_mod_cast hnn) hk.le
    have he := symm_sum M hsym u (fun _ => 1)
    have hdi i : (M *ᵥ (fun _ => 1)) i = (d j : ℝ)+k := (hd i).trans (by rw [h i j])
    simp only [hu, hdi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.sum_mul] at he
    have hf := mul_nonpos_of_nonpos_of_nonneg hm hp
    have hp' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    linarith
  obtain ⟨i,j,hij⟩ := hdne
  have hz v (hv : M *ᵥ v = 0) : ∑ i, v i = 0 := by
    simpa [hu,hv] using symm_sum M hsym v u
  refine remove_two A (-k) (neg_ne_zero.mpr hk.ne') hni M hM d i j hij hz ?_
  intro v hv
  have he := symm_sum M hsym v (fun _ => 1)
  simp only [hd, hv, Pi.zero_apply, one_mul, Finset.sum_const_zero, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, hz _ hv, zero_mul, add_zero] at he
  simpa only [mul_comm] using he


omit [DecidableEq V] in
lemma ker_sum_zero {M : Matrix V V ℝ} (hsym : Mᵀ = M)
    {u : V → ℝ} (hu : M *ᵥ u = fun _ => 1)
    (v : V → ℝ) (hv : M *ᵥ v = 0) : ∑ i, v i = 0 := by
  simpa [hu,hv] using symm_sum M hsym v u

omit [DecidableEq V] in
lemma mass_loss (M S : Matrix V V ℝ)
    (h : ∀ v, M *ᵥ v = 0 → (∑ i, v i) = 0 → S *ᵥ v = 0) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker S.mulVecLin) + 1 := by
  let K := LinearMap.ker M.mulVecLin
  let f : K →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i, v.val i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  let g : (LinearMap.ker f) →ₗ[ℝ] LinearMap.ker S.mulVecLin :=
    { toFun := fun v => ⟨v.val.val, ker_mul.mpr (h _ (ker_mul.mp v.val.property) v.property)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective g := by
    intro x y hxy
    have he : x.val.val = y.val.val := congrArg (fun z : LinearMap.ker S.mulVecLin => z.val) hxy
    exact Subtype.ext (Subtype.ext he)
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  have hu : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  change Module.finrank ℝ K ≤ _
  have hf := f.finrank_range_add_finrank_ker
  omega

-- Adapted to positive eigenvalues from the trace argument of the parent.
-- Compare the positive-spectrum inequality for the entire configuration
-- in Bu et al., arXiv:2610.40367, Proposition 4.1. Here we use it blockwise.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/arxiv-2511.03668.R3.H2.R1.lean (via LTS Wiki)
set_option maxHeartbeats 700000 in
theorem positive_trace (S : Matrix V V ℝ) (h : S.IsHermitian) (hp : 0 ≤ S.trace)
    (hn : ¬ S.PosSemidef) :
    S.trace ^ 2 ≤ ((S.rank - 1 : ℕ) : ℝ) * (S*S).trace := by
  classical
  have hs : (S*S).trace = ∑ i, h.eigenvalues i ^ 2 := by
    conv_lhs => rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    simp [Matrix.trace_diagonal, sq]
  have hneg : ∃ i, h.eigenvalues i < 0 := by
    by_contra! he
    exact hn (h.posSemidef_iff_eigenvalues_nonneg.mpr he)
  obtain ⟨j,hj⟩ := hneg
  have hlt : (Finset.univ.filter (fun i => 0 < h.eigenvalues i)).card < S.rank := by
    rw [h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
    apply Finset.card_lt_card
    constructor
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt (Finset.mem_filter.mp hi).2⟩
    · intro hsub
      have hh := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj.ne⟩)
      exact hj.not_ge (Finset.mem_filter.mp hh).2.le
  let p (i : V) := if 0 < h.eigenvalues i then (1 : ℝ) else 0
  have hle : S.trace ≤ ∑ i, p i * h.eigenvalues i := by
    rw [h.trace_eq_sum_eigenvalues]
    apply Finset.sum_le_sum
    intro i _
    unfold p
    split_ifs with he
    · rw [one_mul]; exact le_rfl
    · rw [zero_mul]
      exact not_lt.mp he
  have hsq : ∑ i, p i ^ 2 ≤ ((S.rank - 1 : ℕ) : ℝ) := by
    have hcard : (Finset.univ.filter (fun i => 0 < h.eigenvalues i)).card ≤ S.rank - 1 := by omega
    simp only [p, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_boole]
    exact Nat.cast_le.mpr hcard
  rw [hs]
  exact ((pow_le_pow_left₀ hp hle 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p h.eigenvalues)).trans
    (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun i _ => sq_nonneg _))

set_option maxHeartbeats 700000 in
/-- For an order s sign matrix with positive diagonal h > 1 and
s ≤ h² + 2, at least half its eigenvalues are strictly positive. -/
theorem sign_inertia (S : Matrix V V ℝ) (h : S.IsHermitian) (t : ℝ)
    (hd : ∀ i, S i i = t) (ho : ∀ i j, i ≠ j → S i j^2 = 1)
    (hn : 2 ≤ Fintype.card V) (ht : 1 < t)
    (hbig : (Fintype.card V : ℝ) ≤ t^2 + 2) :
    Fintype.card V ≤ 2*S.rank ∧
    (¬ S.PosSemidef → Fintype.card V + 2 ≤ 2*S.rank) := by
  classical
  let n := Fintype.card V
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have h1 : S.trace = (n : ℝ) * t := by simp [Matrix.trace,hd,n]
  have h2 : (S*S).trace = (n : ℝ) * (t^2+(n : ℝ)-1) := by
    have he (i j : V) : S i j * S j i = (if i = j then t^2-1 else 0) + 1 := by
      have hij : S j i = S i j := by simpa using congrArg (fun N => N i j) h.eq
      rw [hij, ← sq]
      split
      · subst j; rw [hd]; ring
      · rw [ho i j (by assumption),zero_add]
    have he' (i : V) : (S*S) i i = t^2 + (n : ℝ) - 1 := by
      simp [Matrix.mul_apply,he,n,Finset.sum_add_distrib]
      ring
    simp [Matrix.trace,he',n]
    ring
  have hbound (r : ℕ) (hs : S.trace^2 ≤ (r : ℝ) * (S*S).trace) : n ≤ 2*r := by
    rw [h1,h2] at hs
    have h' : (n : ℝ)*t^2 ≤ r * (t^2+(n : ℝ)-1) := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [hs]
    by_contra! hc
    have hr : 2*(r : ℝ)+1 ≤ n := by exact_mod_cast (show 2*r+1 ≤ n by omega)
    have hh := mul_le_mul_of_nonneg_right hr (show 0 ≤ t^2+(n : ℝ)-1 by nlinarith)
    have he : ((n : ℝ)+1)*t^2 ≤ ((n : ℝ)-1)^2 := by linarith only [h',hh]
    by_cases h3 : 4 ≤ n
    · have h4 : (4 : ℝ) ≤ n := by exact_mod_cast h3
      have hm := mul_le_mul_of_nonneg_left hbig (show 0 ≤ (n : ℝ)+1 by linarith)
      change ((n : ℝ)+1)*n ≤ _ at hm
      linarith only [he,hm,h4]
    · have h4 : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
      have hsq : 1 < t^2 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left hsq (show 0 < (n : ℝ)+1 by linarith)]
  have hbase := hbound _ (trace_bound S h)
  refine ⟨hbase, ?_⟩
  intro hneg
  have hpos : 0 ≤ S.trace := by rw [h1]; exact mul_nonneg hp.le (by linarith)
  have hs := hbound _ (positive_trace S h hpos hneg)
  change n + 2 ≤ _
  omega


omit [DecidableEq V] in
lemma mass_of_posSemidef (S : Matrix V V ℝ) (hs : S.PosSemidef)
    (M : Matrix V V ℝ) (hS : ∀ i j, S i j = 2*M i j - 1) (v : V → ℝ)
    (c : ℝ) (hc : ∀ i, (M *ᵥ v) i = c) :
    (∑ i, v i) * (2*c - ∑ i, v i) ≥ 0 ∧
    ((∑ i, v i) * (2*c - ∑ i, v i) = 0 → S *ᵥ v = 0) := by
  have hv (i : V) : (S *ᵥ v) i = 2*c - ∑ i, v i := by
    have he : ∑ j, M i j * v j = c := hc i
    simp only [Matrix.mulVec,dotProduct,hS,sub_mul,one_mul,mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum, he]
  have he : star v ⬝ᵥ (S *ᵥ v) = (∑ i, v i) * (2*c - ∑ i, v i) := by
    simp only [dotProduct, hv,star_trivial, Finset.sum_mul]
  exact ⟨he ▸ hs.dotProduct_mulVec_nonneg v,
    fun h => (hs.dotProduct_mulVec_zero_iff v).mp (he.trans h)⟩

set_option maxHeartbeats 700000 in
theorem sign_half [Nonempty V] (M : Matrix V V ℝ) (k : ℝ) (hk : 1 < k)
    (hn : 2 ≤ Fintype.card V)
    (hbig : (Fintype.card V : ℝ) ≤ (2*k-1)^2 + 2) (hsym : Mᵀ = M)
    (hdiag : ∀ i, M i i = k) (hoff : ∀ i j, i ≠ j → M i j = 0 ∨ M i j = 1) :
    2 * Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤ Fintype.card V ∧
    (∀ u : V → ℝ, M *ᵥ u = (fun _ => 1) → (∑ i, u i) ≤ 0 →
      2 * Module.finrank ℝ (LinearMap.ker M.mulVecLin) + 2 ≤ Fintype.card V) := by
  let S : Matrix V V ℝ := Matrix.of fun i j => 2*M i j - 1
  have hS (i j : V) : S i j = 2*M i j - 1 := rfl
  have hs : S.IsHermitian := by
    show Sᴴ = S
    ext i j
    have hji : M j i = M i j := congrArg (fun A => A i j) hsym
    simp [hS,hji]
  have hd (i) : S i i = 2*k-1 := by rw [hS,hdiag]
  have ho (i j) (hne : i ≠ j) : S i j ^ 2 = 1 := by
    rw [hS]
    rcases hoff i j hne with hz | hz <;> rw [hz] <;> norm_num
  have htr := sign_inertia S hs _ hd ho hn (by linarith) hbig
  have hdim := null_rank S
  have he (v : V → ℝ) (i : V) : (S *ᵥ v) i = 2*(M *ᵥ v) i - ∑ j, v j := by
    simp only [Matrix.mulVec,dotProduct,hS,sub_mul,one_mul,mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hker (v : V → ℝ) (hv : M *ᵥ v = 0) (hz : ∑ i, v i = 0) : S *ᵥ v = 0 := by
    ext i
    rw [he,hv,hz]
    simp
  by_cases hp : S.PosSemidef
  · have hle : LinearMap.ker M.mulVecLin ≤ LinearMap.ker S.mulVecLin := by
      intro v hv
      have hq := mass_of_posSemidef S hp M hS v 0 (fun i => congrFun (ker_mul.mp hv) i)
      exact ker_mul.mpr (hq.2 (by linarith only [hq.1, sq_nonneg (∑ i, v i)]))
    constructor
    · have h := Submodule.finrank_mono hle
      omega
    · intro u hu hm
      have hq := mass_of_posSemidef S hp M hS u 1 (fun i => congrFun hu i)
      have hz : ∑ i, u i = 0 := by nlinarith [hq.1]
      have hnul := hq.2 (by rw [hz,zero_mul])
      obtain ⟨i⟩ := ‹Nonempty V›
      have hh := he u i
      rw [hnul,hu,hz,Pi.zero_apply] at hh
      norm_num at hh
  · have hr := htr.2 hp
    constructor
    · have := mass_loss M S hker
      omega
    · intro u hu _
      have hle : LinearMap.ker M.mulVecLin ≤ LinearMap.ker S.mulVecLin := by
        intro v hv
        exact ker_mul.mpr (hker v (ker_mul.mp hv) (ker_sum_zero hsym hu v (ker_mul.mp hv)))
      have := Submodule.finrank_mono hle
      omega


set_option maxHeartbeats 900000 in
/-- On every nonempty block the nullity is at most half the order.
If a preimage of one has nonpositive total mass, improve the integer
bound by one. The second part is what pays for the affine correction. -/
theorem block_bound [Nonempty V] (M : Matrix V V ℝ) (k : ℝ) (hk : 1 < k)
    (hsym : Mᵀ = M) (hdiag : ∀ i, M i i = k)
    (hoff : ∀ i j, i ≠ j → M i j = 0 ∨ M i j = 1)
    (hcase : (¬ ∃ z : ℤ, (z : ℝ) = -k) ∨ (Fintype.card V : ℝ) ≤ (2*k-1)^2 + 2) :
    2 * Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤ Fintype.card V ∧
    (∀ u : V → ℝ, M *ᵥ u = (fun _ => 1) → (∑ i, u i) ≤ 0 →
      2 * Module.finrank ℝ (LinearMap.ker M.mulVecLin) + 2 ≤ Fintype.card V) := by
  classical
  have hk' : 0 < k := by linarith
  by_cases h : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h
    have hval (v : V → ℝ) (i : V) : (M *ᵥ v) i = k * v i := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single i (fun j hj =>
        (hj (Subsingleton.elim j i)).elim), hdiag]
    have hz : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [ker_mul] at hv
      change v = 0
      ext i
      exact (mul_eq_zero.mp ((hval v i).symm.trans (congrFun hv i))).resolve_left hk'.ne'
    constructor
    · have hdim := Submodule.finrank_eq_zero.mpr hz
      omega
    · intro u hu hm
      have hp (i : V) : 0 < u i := by
        have hi : k * u i = 1 := (hval u i).symm.trans (congrFun hu i)
        exact pos_of_mul_pos_right (hi.symm ▸ one_pos : 0 < k * u i) hk'.le
      exact (hm.not_gt (Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty)).elim
  rcases hcase with hni | hbig
  · let A : Matrix V V ℤ := Matrix.of fun i j =>
      if i = j then 0 else if M i j = 1 then 1 else 0
    have hpos (i j) : 0 ≤ A i j := by simp only [A,Matrix.of_apply]; split_ifs <;> decide
    have hM : M = A.map (algebraMap ℤ ℝ) - (-k) • (1 : Matrix V V ℝ) := by
      ext i j
      by_cases he : i = j
      · subst j
        simp [A,hdiag]
      · rcases hoff i j he with hv | hv <;> simp [A,hv,he]
    refine ⟨?_,strict_nonintegral A k hk' hni M hM hsym hpos⟩
    by_contra! h'
    have e := null_rank M
    let C := A.map (algebraMap ℤ ℚ)
    have he : C.map (algebraMap ℚ ℝ) = A.map (algebraMap ℤ ℝ) := by
      ext i j
      simp only [C, Matrix.map_apply,
        show ∀ q : ℚ, algebraMap ℚ ℝ q = (q : ℝ) from fun _ => rfl,
        show ∀ z : ℤ, algebraMap ℤ ℚ z = (z : ℚ) from fun _ => rfl,
        show ∀ z : ℤ, algebraMap ℤ ℝ z = (z : ℝ) from fun _ => rfl, Rat.cast_intCast]
    apply hni
    apply integer_of_rank A C (-k)
    · rw [← hM]; omega
    · rw [he,← hM]; omega
  · exact sign_half M k hk (by omega) hbig hsym hdiag hoff

end Spectrum


section Cubic

/-!
A second obstruction comes from the weighted number of short triangles.
For the cubic trace method in the zero-triangle case, compare A. Polyanskii,
On almost-equidistant sets II, arXiv:1708.02039. We need a count for
each block, including a strict loss for a negative eigenvalue.
-/

variable {V : Type} [Fintype V] [DecidableEq V]

lemma eigen_orth {M : Matrix V V ℝ} (h : M.IsHermitian) (i j : V) :
    ((h.eigenvectorBasis i : V → ℝ) ⬝ᵥ (h.eigenvectorBasis j : V → ℝ)) =
      if i = j then 1 else 0 := by
  have hh := orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal j i
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, eq_comm (a := j)] using hh

lemma real_parseval {M : Matrix V V ℝ} (h : M.IsHermitian) (x y : V → ℝ) :
    ∑ i, ((h.eigenvectorBasis i : V → ℝ) ⬝ᵥ x) * (y ⬝ᵥ (h.eigenvectorBasis i : V → ℝ)) =
    y ⬝ᵥ x := by
  have hh := h.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp] using hh

lemma rayleigh_bound {M : Matrix V V ℝ} (h : M.IsHermitian) (w : V → ℝ) (b : ℝ)
    (hm : ∀ i, h.eigenvalues i ≤ b) (hw : w ⬝ᵥ w = 1) : w ⬝ᵥ (M *ᵥ w) ≤ b := by
  have hs : Mᵀ = M := by simpa [IsHermitian] using h
  calc
    _ = ∑ i, ((h.eigenvectorBasis i : V → ℝ) ⬝ᵥ (M *ᵥ w)) *
        (w ⬝ᵥ (h.eigenvectorBasis i : V → ℝ)) := (real_parseval h _ _).symm
    _ ≤ ∑ i, b * (((h.eigenvectorBasis i : V → ℝ) ⬝ᵥ w) *
        (w ⬝ᵥ (h.eigenvectorBasis i : V → ℝ))) := by
      apply Finset.sum_le_sum
      intro i _
      let v : V → ℝ := h.eigenvectorBasis i
      have hi : v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) := symm_sum M hs v w
      rw [hi,h.mulVec_eigenvectorBasis, dotProduct_smul,smul_eq_mul,
        dotProduct_comm (h.eigenvectorBasis i : V → ℝ) w, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm i) (mul_self_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, real_parseval, hw,mul_one]

set_option maxHeartbeats 600000 in
/-- Taking absolute values of an eigenvector gives the compensating
large eigenvalue without any irreducibility assumption. -/
theorem opposite {M : Matrix V V ℝ} (h : M.IsHermitian) (k : ℝ)
    (hd : ∀ i, M i i = k) (hnn : ∀ i j, 0 ≤ M i j) (i : V) :
    ∃ j, 2*k - h.eigenvalues i ≤ h.eigenvalues j := by
  let v : V → ℝ := h.eigenvectorBasis i
  let w : V → ℝ := fun j => |v j|
  have hv : v ⬝ᵥ v = 1 := by simpa only [if_true] using eigen_orth h i i
  have hw : w ⬝ᵥ w = 1 := by
    simpa only [dotProduct,w,← sq,sq_abs] using hv
  have hp (r s : V) :
      (if s = r then 2*k*v r*v r else 0) ≤ w r*(M r s*w s) + v r*(M r s*v s) := by
    by_cases he : s = r
    · subst s
      rw [if_pos rfl,hd]
      have he : w r * w r = v r * v r := by
        rw [← sq,← sq]; exact sq_abs _
      linarith only [congrArg (fun x : ℝ => k*x) he]
    rw [if_neg he]
    have hterm : 0 ≤ w r * w s + v r * v s := by
      dsimp only [w]
      rw [← abs_mul]
      linarith only [neg_le_abs (v r * v s)]
    linarith only [mul_nonneg (hnn r s) hterm]
  have hsum : 2*k * (v ⬝ᵥ v) ≤ w ⬝ᵥ (M *ᵥ w) + v ⬝ᵥ (M *ᵥ v) := by
    unfold dotProduct
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    have hr := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hp r s)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_add_distrib,
      ← Finset.mul_sum,Matrix.mulVec,dotProduct,mul_assoc] using hr
  have he : v ⬝ᵥ (M *ᵥ v) = h.eigenvalues i := by
    have hi : M *ᵥ v = h.eigenvalues i • v := h.mulVec_eigenvectorBasis i
    rw [hi,dotProduct_smul,hv,smul_eq_mul,mul_one]
  have : Nonempty V := ⟨i⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ h.eigenvalues Finset.univ_nonempty
  have hu := rayleigh_bound h w _ (fun s => hj s (Finset.mem_univ _)) hw
  exact ⟨j, by rw [hv, he] at hsum; linarith only [hsum,hu]⟩

set_option maxHeartbeats 600000 in
theorem unique_negative {M : Matrix V V ℝ} (h : M.IsHermitian)
    (hcond : ∀ v : V → ℝ, ∑ i, v i = 0 → 0 ≤ v ⬝ᵥ (M *ᵥ v))
    (i j : V) (hi : h.eigenvalues i < 0) (hj : h.eigenvalues j < 0) : i = j := by
  by_contra hne
  let x : V → ℝ := h.eigenvectorBasis i
  let y : V → ℝ := h.eigenvectorBasis j
  have hxx : x ⬝ᵥ x = 1 := by simpa using eigen_orth h i i
  have hyy : y ⬝ᵥ y = 1 := by simpa using eigen_orth h j j
  have hxy : x ⬝ᵥ y = 0 := by simpa [hne] using eigen_orth h i j
  have hyx : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans hxy
  have hxi : M *ᵥ x = h.eigenvalues i • x := h.mulVec_eigenvectorBasis i
  have hyj : M *ᵥ y = h.eigenvalues j • y := h.mulVec_eigenvectorBasis j
  let a := ∑ k, y k
  let b := ∑ k, x k
  have hb : b ≠ 0 := by
    intro hb
    have hx := hcond x hb
    rw [hxi, dotProduct_smul, hxx, smul_eq_mul, mul_one] at hx
    exact hi.not_ge hx
  have hz : ∑ k, (a • x - b • y) k = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,Finset.sum_sub_distrib, ← Finset.mul_sum]
    change a*b-b*a = 0
    ring
  have hu := hcond _ hz
  simp only [mulVec_sub, mulVec_smul, hxi,hyj, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, hxx,hyy,hxy,hyx, smul_eq_mul,mul_zero,mul_one] at hu
  linarith only [hu, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hi.le,
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) hj]


set_option maxHeartbeats 600000 in
lemma cubic_total (M : Matrix V V ℝ) (h : M.IsHermitian) (k : ℝ)
    (hd : ∀ i, M i i = k) (htri : ((M - k • (1 : Matrix V V ℝ))^3).trace < 2*k^3) :
    2*((Fintype.card V : ℝ)-1)*k^3 <
      ∑ i, h.eigenvalues i ^ 2 * (3*k-h.eigenvalues i) := by
  have ht : M.trace = (Fintype.card V : ℝ) * k := by simp [Matrix.trace,hd]
  have ht₂ : (M^2).trace = ∑ i, h.eigenvalues i ^ 2 := by
    conv_lhs => rw [h.spectral_theorem, ← map_pow, Matrix.diagonal_pow]
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle]
    simp [Matrix.trace_diagonal]
  have ht₃ : (M^3).trace = ∑ i, h.eigenvalues i ^ 3 := by
    conv_lhs => rw [h.spectral_theorem, ← map_pow, Matrix.diagonal_pow]
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle]
    simp [Matrix.trace_diagonal]
  have hshift : ((M-k • (1 : Matrix V V ℝ))^3).trace =
      (M^3).trace - 3*k*(M^2).trace + 2*(Fintype.card V : ℝ)*k^3 := by
    simp only [pow_three,pow_two,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
      smul_eq_mul,Matrix.trace_one,ht]
    ring
  have he : ∑ i, h.eigenvalues i ^ 2 * (3*k-h.eigenvalues i) =
      (3*k)*(M^2).trace - (M^3).trace := by
    rw [ht₂,ht₃,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  linarith only [htri,hshift]

lemma cubic_one {x k : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    x^2*(3*k-x) ≤ if x ≠ 0 then 4*k^3 else 0 := by
  by_cases h : x = 0
  · simp [h]
  rw [if_pos h]
  linarith only [mul_nonneg (sq_nonneg (x-2*k)) (add_nonneg hx hk.le)]

lemma cubic_pair {x y k : ℝ} (hk : 0 < k) (hx : x < 0) (hy : 2*k-x ≤ y) :
    x^2*(3*k-x) + y^2*(3*k-y) ≤ 4*k^3 := by
  let u := y - (2*k-x)
  have hu : 0 ≤ u := sub_nonneg.mpr hy
  have hv : 0 < 2*k-x := by linarith
  have hw : 0 < k-x := by linarith
  have hn : 0 < -x := by linarith
  have he : 4*k^3 - (x^2*(3*k-x) + y^2*(3*k-y)) =
      3*(-x)*(2*k-x)*u + 3*(k-x)*u^2 + u^3 := by dsimp [u]; ring
  rw [← sub_nonneg,he]
  positivity

set_option maxHeartbeats 1100000 in
/-- With fewer than two units of cubic trace (in units of k³), the
positive inertia of the contact matrix is at least half its order. -/
theorem cubic_inertia (M : Matrix V V ℝ) (h : M.IsHermitian) (k : ℝ) (hk : 0 < k)
    (hd : ∀ i, M i i = k) (hnn : ∀ i j, 0 ≤ M i j)
    (hcond : ∀ v : V → ℝ, ∑ i, v i = 0 → 0 ≤ v ⬝ᵥ (M *ᵥ v))
    (htri : ((M - k • (1 : Matrix V V ℝ))^3).trace < 2*k^3) :
    Fintype.card V ≤ 2*M.rank ∧
    (¬ M.PosSemidef → Fintype.card V + 2 ≤ 2*M.rank) := by
  classical
  let L := h.eigenvalues
  let F := fun i => (L i)^2*(3*k-L i)
  let C := fun i => if L i ≠ 0 then 4*k^3 else 0
  have htotal : 2*((Fintype.card V : ℝ)-1)*k^3 < ∑ i, F i := cubic_total M h k hd htri
  have hsum : ∑ i, C i = (M.rank : ℝ)*(4*k^3) := by
    rw [h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
    simp only [C,L,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hr (a : ℕ) (hcost : ∑ i, F i ≤ (M.rank : ℝ)*(4*k^3) - a*(4*k^3)) :
      Fintype.card V + 2*a ≤ 2*M.rank := by
    have hlt : (Fintype.card V : ℝ) + 2*a < 2*M.rank + 1 := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ k^3 by positivity)
      linarith only [htotal,hcost]
    have : Fintype.card V + 2*a < 2*M.rank + 1 := by exact_mod_cast hlt
    omega
  by_cases hp : M.PosSemidef
  · have hle : ∑ i, F i ≤ ∑ i, C i :=
      Finset.sum_le_sum (fun i _ => cubic_one hk (hp.eigenvalues_nonneg i))
    rw [hsum] at hle
    have hh := hr 0 (by simpa using hle)
    exact ⟨by omega,fun hn => (hn hp).elim⟩
  have hneg : ∃ i, L i < 0 := by
    by_contra! he
    exact hp (h.posSemidef_iff_eigenvalues_nonneg.mpr he)
  obtain ⟨i,hi⟩ := hneg
  obtain ⟨j,hj⟩ := opposite h k hd hnn i
  change 2*k-L i ≤ L j at hj
  have hj' : 0 < L j := by linarith
  have hij : i ≠ j := by intro e; rw [e] at hi; linarith
  have hcost (a : V) : F a ≤ C a - (if a=i then 4*k^3 else 0) +
      (if a=i then F i else 0) - (if a=j then F i else 0) := by
    by_cases hi' : a=i
    · subst a
      simp [C,hi.ne,hij]
    by_cases he : a=j
    · subst a
      simp only [C,if_pos hj'.ne',if_neg hi',sub_zero,add_zero]
      exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact cubic_pair hk hi hj)
    simp only [if_neg hi',if_neg he,sub_zero,add_zero]
    have hx : 0 ≤ L a := le_of_not_gt (fun hn => hi' (unique_negative h hcond a i hn hi))
    exact cubic_one hk hx
  have hb := Finset.sum_le_sum (s := Finset.univ) fun a _ => hcost a
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,add_sub_cancel_right] at hb
  have hfinal := hr 1 (by simpa using hb)
  exact ⟨by omega,fun _ => by omega⟩

end Cubic


section Weights

open scoped RealInnerProductSpace
variable {V W : Type} [Fintype V] [Fintype W]

set_option maxHeartbeats 600000 in
theorem distance_nonnegative {d : ℕ} (p : V → EuclideanSpace ℝ (Fin d)) (k t : ℝ)
    (ht : 0 ≤ t) (M : Matrix V V ℝ)
    (hm : ∀ i j, M i j = k - t * dist (p i) (p j)^2)
    (v : V → ℝ) (hz : ∑ i, v i = 0) : 0 ≤ v ⬝ᵥ M *ᵥ v := by
  let c := ∑ i, v i • p i
  let b := ∑ i, v i * (-t * ‖p i‖^2)
  have hv (i : V) : (M *ᵥ v) i = b + 2*t*⟪p i, c⟫ := by
    change (∑ j, M i j * v j) = _
    calc
      _ = ∑ j, ((k-t*‖p i‖^2)*v j + v j * (-t*‖p j‖^2) +
          2*t * (v j * ⟪p i,p j⟫)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hm,dist_eq_norm,norm_sub_sq_real]
        ring
      _ = _ := by
        unfold b c
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.mul_sum,hz,
          mul_zero,zero_add, ← Finset.mul_sum,inner_sum]
        simp only [real_inner_smul_right]
  have he : v ⬝ᵥ M *ᵥ v = b * (∑ i, v i) + 2*t*⟪c,c⟫ := by
    have hcc : ⟪c,c⟫ = ∑ i, v i * ⟪p i,c⟫ := by
      change ⟪∑ i, v i • p i,c⟫ = _
      rw [sum_inner]
      simp only [real_inner_smul_left]
    rw [hcc]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv]
    ring
  rw [he,hz,mul_zero,zero_add,real_inner_self_eq_norm_sq]
  positivity

lemma injective_sum_le (e : W → V) (he : Function.Injective e) (f : V → ℝ)
    (hn : ∀ i, 0 ≤ f i) : ∑ i, f (e i) ≤ ∑ i, f i := by
  classical
  rw [← Finset.sum_image (f := f) (s := Finset.univ) he.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn i)

lemma triple_sum_le (e : W → V) (he : Function.Injective e) (A : V → V → ℝ)
    (hn : ∀ i j, 0 ≤ A i j) :
    (∑ i, ∑ j, ∑ l, A (e i) (e j) * A (e j) (e l) * A (e l) (e i)) ≤
      ∑ i, ∑ j, ∑ l, A i j * A j l * A l i := by
  let f (z : V × V × V) := A z.1 z.2.1 * A z.2.1 z.2.2 * A z.2.2 z.1
  let g (z : W × W × W) := (e z.1,e z.2.1,e z.2.2)
  have hi : Function.Injective g := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
    simp only [g,Prod.mk.injEq] at h
    rw [he h.1, he h.2.1, he h.2.2]
  have h := injective_sum_le g hi f (fun z =>
    mul_nonneg (mul_nonneg (hn _ _) (hn _ _)) (hn _ _))
  simpa only [Fintype.sum_prod_type,g,f] using h

lemma cube_sum [DecidableEq V] (M : Matrix V V ℝ) :
    (M^3).trace = ∑ i, ∑ j, ∑ l, M i j * M j l * M l i := by
  rw [pow_three,Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  change (M*(M*M)) i i = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_assoc]

end Weights


set_option maxHeartbeats 700000 in
theorem cubic_block {V W : Type} [Fintype V] [Fintype W] [Nonempty W]
    {d : ℕ} (p : V → EuclideanSpace ℝ (Fin d)) (k t : ℝ) (hk : 0 < k) (ht : 0 ≤ t)
    (M : Matrix V V ℝ) (hm : ∀ i j, M i j = k - t * dist (p i) (p j)^2)
    (hnn : ∀ i j, 0 ≤ M i j)
    (A : V → V → ℝ) (hd : ∀ i, A i i = 0) (ha : ∀ i j, i ≠ j → A i j = M i j)
    (htri : (∑ i, ∑ j, ∑ l, A i j * A j l * A l i) < 2*k^3)
    (e : W → V) (hi : Function.Injective e) :
    let B := M.submatrix e e
    2 * Module.finrank ℝ (LinearMap.ker B.mulVecLin) ≤ Fintype.card W ∧
    (∀ u : W → ℝ, B *ᵥ u = (fun _ => 1) → (∑ i, u i) ≤ 0 →
      2 * Module.finrank ℝ (LinearMap.ker B.mulVecLin) + 2 ≤ Fintype.card W) := by
  classical
  intro B
  have hx (i j) : B i j = k - t * dist (p (e i)) (p (e j))^2 := hm _ _
  have hb (i) : B i i = k := by rw [hx, _root_.dist_self]; ring
  have hs : B.IsHermitian := by
    show Bᴴ = B
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,hx,_root_.dist_comm (p (e j)) (p (e i))]
  have ha' (i j) : 0 ≤ A i j := by
    by_cases h : i=j
    · subst j; rw [hd]
    · rw [ha _ _ h]; exact hnn _ _
  have hbound : ((B - k • (1 : Matrix W W ℝ))^3).trace < 2*k^3 := by
    have he : B - k • (1 : Matrix W W ℝ) = Matrix.of (fun i j => A (e i) (e j)) := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp [hd,hb]
      · simp [hij,ha _ _ (hi.ne hij),B]
    rw [he,cube_sum]
    exact (triple_sum_le e hi A ha').trans_lt htri
  have hh := cubic_inertia B hs k hk hb (fun i j => hnn (e i) (e j))
    (distance_nonnegative (p ∘ e) k t ht B hx) hbound
  have hr := null_rank B
  constructor
  · omega
  intro u hu hsum
  have hneg : ¬ B.PosSemidef := by
    intro hpos
    have he : star u ⬝ᵥ B *ᵥ u = ∑ i, u i := by rw [hu,star_trivial]; simp [dotProduct]
    have hv := hpos.dotProduct_mulVec_nonneg u
    have hz := (hpos.dotProduct_mulVec_zero_iff u).mp (le_antisymm (he.le.trans hsum) hv)
    obtain ⟨i⟩ := ‹Nonempty W›
    exact one_ne_zero (show (1 : ℝ) = 0 from congrFun (hu.symm.trans hz) i)
  have := hh.2 hneg
  omega

section Blocks

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]

omit [Fintype I] in
lemma on_fiber (M : Matrix V V ℝ) (f : V → I)
    (hc : ∀ i j, f i ≠ f j → M i j = 0) (a : I)
    (z : V → ℝ) (i : {v : V // f v = a}) :
    (M.submatrix (fun v : {v // f v = a} => v.val) (fun v : {v // f v = a} => v.val) *ᵥ
      (fun v => z v.val)) i = (M *ᵥ z) i.val := by
  classical
  change (∑ v : {v // f v = a}, M i.val v.val * z v.val) = ∑ v, M i.val v * z v
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro j hj
  have h : f i.val ≠ f j := fun he => hj ⟨⟨j,he.symm.trans i.property⟩, rfl⟩
  rw [hc _ _ h, zero_mul]

lemma fiber_count (f : V → I) :
    (∑ a, Fintype.card {i // f i = a}) = Fintype.card V := by
  simpa using Fintype.sum_fiberwise f (fun _ => (1 : ℕ))

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 3000 in
/-- Each component consumes at least half its size rounded up from the
affine dimension budget. The scalar common to all block rows must not
cost an extra dimension. -/
theorem block_sum {d : ℕ} (f : V → I) (honto : Function.Surjective f)
    (M : Matrix V V ℝ)
    (local_bound : ∀ (W : Type) [Fintype W] [Nonempty W] (e : W → V),
      Function.Injective e →
      let B := M.submatrix e e
      2 * Module.finrank ℝ (LinearMap.ker B.mulVecLin) ≤ Fintype.card W ∧
      (∀ u : W → ℝ, B *ᵥ u = (fun _ => 1) → (∑ i, u i) ≤ 0 →
        2 * Module.finrank ℝ (LinearMap.ker B.mulVecLin) + 2 ≤ Fintype.card W))
    (hc : ∀ i j, f i ≠ f j → M i j = 0)
    (p : V → Fin d → ℝ) (r : V → ℝ)
    (hform : ∀ z : V → ℝ, ∑ i, z i = 0 → (∑ i, z i • p i) = 0 →
      M *ᵥ z = (fun _ => ∑ i, z i * r i)) :
    Fintype.card V + (∑ a, Fintype.card {i // f i = a} % 2) ≤ 2 * (d+1) := by
  classical
  let n (a : I) := Fintype.card {i // f i = a}
  let B (a : I) : Matrix {i // f i = a} {i // f i = a} ℝ :=
    M.submatrix Subtype.val Subtype.val
  let Z (a : I) := LinearMap.ker (B a).mulVecLin
  let t (a : I) := Module.finrank ℝ (Z a)
  have hb (a : I) :
      2*t a ≤ n a ∧ (∀ y : {i // f i = a} → ℝ, B a *ᵥ y = (fun _ => 1) →
        (∑ i, y i) ≤ 0 → 2*t a+2 ≤ n a) := by
    obtain ⟨v,hv⟩ := honto a
    have : Nonempty {i // f i = a} := ⟨⟨v,hv⟩⟩
    exact local_bound {i // f i = a} Subtype.val Subtype.val_injective
  let F : (V → ℝ) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) :=
    { toFun := fun z => (∑ i, z i, ∑ i, z i • p i)
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum,Finset.smul_sum,smul_smul] }
  let K := LinearMap.ker F
  have hmass (z : K) : ∑ i, z.val i = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp z.property)
  have hvec (z : K) : (∑ i, z.val i • p i) = 0 :=
    congrArg Prod.snd (LinearMap.mem_ker.mp z.property)
  let g : K →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∑ i, z.val i * r i
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }
  have hg (z : K) (a : I) :
      B a *ᵥ (fun i => z.val i.val) = fun _ => g z := by
    ext i
    exact (on_fiber M f hc a z.val i).trans
      (congrFun (hform z.val (hmass z) (hvec z)) i.val)
  let φ : LinearMap.ker g →ₗ[ℝ] ((a : I) → Z a) :=
    { toFun := fun z a => ⟨fun i => z.val.val i.val, ker_mul.mpr (by
        rw [hg z.val a, LinearMap.mem_ker.mp z.property]; rfl)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hφ : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg (fun z : (a : I) → Z a => (z (f i)).val ⟨i,rfl⟩) hxy
  have hz : Module.finrank ℝ (LinearMap.ker g) ≤ ∑ a, t a := by
    have h := LinearMap.finrank_le_finrank_of_injective hφ
    rw [Module.finrank_pi_fintype] at h
    exact h
  have hf : Fintype.card V ≤ d+1+Module.finrank ℝ K := by
    have h := F.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at h
    have he := Submodule.finrank_le (LinearMap.range F)
    rw [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at he
    unfold K
    omega
  have hcard : (∑ a, n a) = Fintype.card V := fiber_count f
  have hpar : (2 * ∑ a, n a / 2) + ∑ a, n a % 2 = Fintype.card V := by
    rw [← hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => by omega)
  have hle (a : I) : t a ≤ n a / 2 := by have := (hb a).1; omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hle a)
  change Fintype.card V + (∑ a, n a % 2) ≤ _
  by_contra! hbad
  have hr : Module.finrank ℝ (LinearMap.range g) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range g)
  have hrk := g.finrank_range_add_finrank_ker
  have hneed : (∑ a, n a / 2) ≤ (∑ a, t a) := by omega
  have hg' : ∃ z : K, g z ≠ 0 := by
    by_contra! h
    have hzero : g = 0 := LinearMap.ext h
    have hh : Module.finrank ℝ (LinearMap.range g) = 0 := by simp [hzero]
    omega
  obtain ⟨z,hz'⟩ := hg'
  let y : V → ℝ := fun i => (g z)⁻¹ * z.val i
  have hy : ∑ i, y i = 0 := by simp only [y, ← Finset.mul_sum,hmass,mul_zero]
  have hpos (a : I) : 0 < ∑ i : {i // f i = a}, y i.val := by
    by_contra! h
    have hu : B a *ᵥ (fun i => y i.val) = fun _ => 1 := by
      change B a *ᵥ ((g z)⁻¹ • (fun i => z.val i.val)) = _
      rw [Matrix.mulVec_smul, hg]
      funext i
      exact inv_mul_cancel₀ hz'
    have hh := (hb a).2 _ hu h
    have ht : t a < n a / 2 := by omega
    exact hneed.not_gt (Finset.sum_lt_sum (fun i _ => hle i) ⟨a, Finset.mem_univ _,ht⟩)
  have hv : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hv
  have hn : (Finset.univ : Finset I).Nonempty := ⟨f v, Finset.mem_univ _⟩
  have htotal := Finset.sum_pos (fun a _ => hpos a) hn
  rw [Fintype.sum_fiberwise f y, hy] at htotal
  exact lt_irrefl _ htotal

end Blocks


open SimpleGraph

section Geometry

variable {V : Type} [Fintype V] {d : ℕ}

lemma distances_affine (p : V → EuclideanSpace ℝ (Fin d)) (k t : ℝ)
    (M : Matrix V V ℝ) (h : ∀ i j, M i j = k - t * dist (p i) (p j)^2) :
    ∃ (w : V → Fin d → ℝ) (r : V → ℝ), ∀ z : V → ℝ,
      ∑ i, z i = 0 → (∑ i, z i • w i) = 0 → M *ᵥ z = (fun _ => ∑ i, z i * r i) := by
  obtain ⟨q,r,u,w,he⟩ := distance_form p k t
  refine ⟨w,r,?_⟩
  intro z hz hw
  have hh (l : Fin d) : ∑ j, z j * w j l = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hw l
  funext i
  change (∑ j, M i j * z j) = _
  calc
    _ = ∑ j, (q i * z j + z j * r j + ∑ l, u i l * (z j * w j l)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [h,he,add_mul,add_mul,Finset.sum_mul]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro l _
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero,
        zero_add, Finset.sum_comm (f := fun j l => u i l * (z j * w j l))]
      simp only [← Finset.mul_sum, hh, mul_zero, Finset.sum_const_zero, add_zero]

lemma count_odd (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    [DecidableEq G.ConnectedComponent] :
    G.oddComponents.ncard =
      ∑ c, Fintype.card {i // G.connectedComponentMk i = c} % 2 := by
  classical
  let f := G.connectedComponentMk
  have hc : G.oddComponents.ncard =
      ∑ c, Fintype.card {i // f i = c} % 2 := by
    let s := Finset.univ.filter (fun c : G.ConnectedComponent => Odd c.supp.ncard)
    have hh : G.oddComponents = (s : Set _) := by ext c; simp [s,SimpleGraph.oddComponents]
    rw [hh,Set.ncard_coe_finset]
    change (Finset.univ.filter (fun c : G.ConnectedComponent => Odd c.supp.ncard)).card = _
    have hb := Finset.sum_boole (R := ℕ)
      (fun c : G.ConnectedComponent => Odd c.supp.ncard) Finset.univ
    rw [Nat.cast_id] at hb
    rw [← hb]
    apply Finset.sum_congr rfl
    intro c _
    have hsz : c.supp.ncard = Fintype.card {i // f i = c} := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_eq_fintype_card (α := {i // f i = c})
    by_cases h : Odd c.supp.ncard
    · rw [if_pos h, ← hsz, Nat.odd_iff.mp h]
    · rw [if_neg h, ← hsz, Nat.not_odd_iff.mp h]
  exact hc

end Geometry

section Pairing

variable {V : Type}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/Erdos628.erdos_628.R2.H1.lean#L23-L40 (via LTS Wiki)
-- This count and the dummy-vertex argument below follow the Tutte-Berge
-- proof adapted from Juan Pablo Traverso Gianini, jtraverso/berge-matching.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos757.erdos_757.variants.lowerBound.R1.H1.R1.H3.R1.H1.lean (author @AlexZander-666)
open Finset in
private lemma ncard_verts_eq_two_mul [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have h := M.spanningCoe.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, M.spanningCoe.degree v = if v ∈ M.verts then 1 else 0 := by
    intro v
    rw [Subgraph.degree_spanningCoe]
    split_ifs with hv
    · exact (Subgraph.isMatching_iff_forall_degree.1 hM) v hv
    · exact Subgraph.degree_of_notMem_verts hv
  simp only [hdeg, Finset.sum_boole, Nat.cast_id] at h
  have e1 : M.verts.ncard = #{x | x ∈ M.verts} := by
    rw [← Set.ncard_coe_finset]; congr; ext; simp
  have e2 : M.edgeSet.ncard = #M.spanningCoe.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Subgraph.edgeSet_spanningCoe]
  rw [e1, e2, h]

lemma pair_color [Fintype V] (G : SimpleGraph V) {m : ℕ} (hn : Fintype.card V = 2*m)
    (M : G.Subgraph) (hM : M.IsPerfectMatching) :
    ∃ c : V → Fin m, (∀ v w, v ≠ w → c v = c w → G.Adj v w) ∧
      ∀ v x y, v ≠ x → v ≠ y → c v = c x → c v = c y → x = y := by
  classical
  have h := ncard_verts_eq_two_mul hM.1
  rw [hM.2.verts_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card] at h
  have hsize : Fintype.card M.edgeSet = m := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    omega
  let e := Fintype.equivFinOfCardEq hsize
  choose f hf using fun v => (Subgraph.isPerfectMatching_iff.mp hM v).exists
  let q : V → M.edgeSet := fun v => ⟨s(v,f v),Subgraph.mem_edgeSet.mpr (hf v)⟩
  have hmate (v w : V) (hvw : v ≠ w) (he : e (q v) = e (q w)) : f v = w := by
    have hq : s(v,f v) = s(w,f w) := congrArg Subtype.val (e.injective he)
    rcases Sym2.eq_iff.mp hq with h₁ | h₂
    · exact (hvw h₁.1).elim
    · exact h₂.2
  refine ⟨fun v => e (q v), ?_, ?_⟩
  · intro v w hvw he
    exact hmate v w hvw he ▸ (hf v).adj_sub
  · intro v x y hx hy ex ey
    exact (hmate v x hx ex).symm.trans (hmate v y hy ey)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/Erdos628.erdos_628.R2.H1.lean#L133-L188 (via LTS Wiki)
lemma card_deleteVerts_add [Finite V] (G : SimpleGraph V) (U : Set V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Nat.card V := by
  have : ((⊤ : G.Subgraph).deleteVerts U).verts = Uᶜ := by ext; simp
  rw [this, Nat.card_coe_set_eq, add_comm, Set.ncard_add_ncard_compl]

set_option maxHeartbeats 950000 in
/-- Complete to 2m vertices by universal vertices, then apply Tutte.
A remaining dummy makes the deleted graph connected. Otherwise use the
odd component estimate on the surviving original vertices. -/
theorem pair_with_dummies [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (hn : Fintype.card V ≤ 2*m)
    (hc : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (e : W → V),
      Function.Injective e → (∀ i j, G.Adj (e i) (e j) → H.Adj i j) →
        Fintype.card W + H.oddComponents.ncard ≤ 2*m) :
    ∃ c : V → Fin m, (∀ v w, v ≠ w → c v = c w → G.Adj v w) ∧
      ∀ v x y, v ≠ x → v ≠ y → c v = c x → c v = c y → x = y := by
  classical
  let l := 2*m - Fintype.card V
  let A : SimpleGraph (V ⊕ Fin l) :=
    { Adj := fun x y => x ≠ y ∧ ∀ a b, x = .inl a → y = .inl b → G.Adj a b
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun a b hx hy => (h.2 b a hy hx).symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hsize : Fintype.card (V ⊕ Fin l) = 2*m := by
    rw [Fintype.card_sum,Fintype.card_fin]
    unfold l
    omega
  have hpm : ∃ M : A.Subgraph, M.IsPerfectMatching := by
    apply SimpleGraph.tutte.mpr
    intro U
    let W := ((⊤ : A.Subgraph).deleteVerts U).verts
    let H := ((⊤ : A.Subgraph).deleteVerts U).coe
    have hsum : Fintype.card W + U.ncard = 2*m := by
      rw [← Nat.card_eq_fintype_card,card_deleteVerts_add,Nat.card_eq_fintype_card,hsize]
    by_cases hall : ∀ i, (Sum.inr i : V ⊕ Fin l) ∈ U
    · have real (x : W) : ∃ v : V, x.val = Sum.inl v := by
        obtain ⟨x,hx⟩ := x
        have hnx : x ∉ U := by simpa [W] using hx
        cases x with
        | inl v => exact ⟨v,rfl⟩
        | inr i => exact (hnx (hall i)).elim
      choose e he using real
      have hi : Function.Injective e := by
        intro x y hxy
        exact Subtype.ext ((he x).trans ((congrArg Sum.inl hxy).trans (he y).symm))
      have ha (x y : W) (hxy : G.Adj (e x) (e y)) : H.Adj x y := by
        have hx : x.val ∉ U := by simpa [W] using x.property
        have hy : y.val ∉ U := by simpa [W] using y.property
        have hadj : A.Adj x.val y.val := by
          rw [he x, he y]
          refine ⟨fun h => hxy.ne (Sum.inl_injective h), ?_⟩
          rintro a b h1 h2
          cases h1; cases h2; exact hxy
        simpa only [H, Subgraph.coe_adj,Subgraph.deleteVerts_adj,Subgraph.top_adj,
          Subgraph.verts_top,Set.mem_univ,true_and] using And.intro hx (And.intro hy hadj)
      have := hc W H e hi ha
      change ¬ U.ncard < H.oddComponents.ncard
      omega
    · push Not at hall
      obtain ⟨i,hi⟩ := hall
      have hj : (Sum.inr i : V ⊕ Fin l) ∈ W := by simpa [W] using hi
      have hconn : ∀ x : W, H.connectedComponentMk x = H.connectedComponentMk ⟨_,hj⟩ := by
        rintro ⟨x,hx⟩
        by_cases hxi : x = Sum.inr i
        · subst x; rfl
        apply ConnectedComponent.connectedComponentMk_eq_of_adj
        have hx' : x ∉ U := by simpa [W] using hx
        simp only [H, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.verts_top,
          Set.mem_univ,true_and,Subgraph.top_adj]
        exact ⟨hx',hi,hxi,fun _ _ _ h => by cases h⟩
      have hle : H.oddComponents.ncard ≤ 1 := by
        refine (Set.ncard_le_one (Set.toFinite _)).2 fun c _ c' _ => ?_
        induction c using ConnectedComponent.ind
        induction c' using ConnectedComponent.ind
        exact (hconn _).trans (hconn _).symm
      intro hbad
      change U.ncard < H.oddComponents.ncard at hbad
      have hodd : Odd H.oddComponents.ncard := by
        rw [show H.oddComponents.ncard = 1 by omega]
        exact odd_one
      rw [odd_ncard_oddComponents] at hodd
      change Odd (Nat.card W) at hodd
      rw [Nat.card_eq_fintype_card,Nat.odd_iff] at hodd
      omega
  obtain ⟨M,hm⟩ := hpm
  obtain ⟨c,hcol,hpair⟩ := pair_color A hsize M hm
  refine ⟨fun v => c (Sum.inl v), ?_, ?_⟩
  · intro v w hne heq
    exact (hcol (Sum.inl v) (Sum.inl w) (fun h => hne (Sum.inl_injective h)) heq).2 v w rfl rfl
  · intro v x y hx hy ex ey
    exact Sum.inl_injective (hpair (Sum.inl v) (Sum.inl x) (Sum.inl y)
      (fun h => hx (Sum.inl_injective h)) (fun h => hy (Sum.inl_injective h)) ex ey)

end Pairing

section Application

set_option maxHeartbeats 1100000 in
/-- Common matching argument after establishing the nullity estimates
on all principal blocks. Pair only across nonzero entries. -/
theorem matrix_pairing {V : Type} [Fintype V] {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) (k t : ℝ)
    (M : Matrix V V ℝ) (hM : ∀ i j, M i j = k - t * dist (p i) (p j)^2)
    (local_bound : ∀ (W : Type) [Fintype W] [Nonempty W] (e : W → V),
      Function.Injective e →
      let B := M.submatrix e e
      2 * Module.finrank ℝ (LinearMap.ker B.mulVecLin) ≤ Fintype.card W ∧
      (∀ u : W → ℝ, B *ᵥ u = (fun _ => 1) → (∑ i, u i) ≤ 0 →
        2 * Module.finrank ℝ (LinearMap.ker B.mulVecLin) + 2 ≤ Fintype.card W)) :
    Fintype.card V ≤ 2*(d+1) ∧
    ∃ c : V → Fin (d+1), (∀ i j, i ≠ j → c i = c j → M i j ≠ 0) ∧
      ∀ v x y, v ≠ x → v ≠ y → c v = c x → c v = c y → x = y := by
  classical
  have hsymm (i j) : M j i = M i j := by rw [hM,hM,_root_.dist_comm]
  let G : SimpleGraph V :=
    { Adj := fun i j => i ≠ j ∧ M i j ≠ 0
      symm := ⟨fun i j h => ⟨h.1.symm, fun he => h.2 ((hsymm i j).symm.trans he)⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hc (W : Type) [Fintype W] (H : SimpleGraph W) (e : W → V)
      (hi : Function.Injective e) (hg : ∀ i j, G.Adj (e i) (e j) → H.Adj i j) :
      Fintype.card W + H.oddComponents.ncard ≤ 2*(d+1) := by
    let f := H.connectedComponentMk
    have hf : Function.Surjective f := fun c => c.exists_rep
    have hz (i j) (hij : f i ≠ f j) : M.submatrix e e i j = 0 := by
      by_contra hne
      apply hij
      exact ConnectedComponent.connectedComponentMk_eq_of_adj
        (hg i j ⟨hi.ne (fun he => hij (congrArg f he)),hne⟩)
    obtain ⟨w,r,hwr⟩ := distances_affine (p ∘ e) k t (M.submatrix e e)
      (fun i j => hM _ _)
    rw [count_odd]
    exact block_sum f hf (M.submatrix e e)
      (fun U _ _ g hgi => local_bound U (e ∘ g) (hi.comp hgi)) hz w r hwr
  have hn := hc V G id Function.injective_id (fun _ _ h => h)
  have hv : Fintype.card V ≤ 2*(d+1) := (Nat.le_add_right _ _).trans hn
  obtain ⟨c,hc',hpair⟩ := pair_with_dummies G (d+1) hv hc
  exact ⟨hv,c,fun i j hij he => (hc' i j hij he).2,hpair⟩

set_option maxHeartbeats 850000 in
/-- A size or nonintegrality criterion in every dimension. Each color
class consists of at most two points, and a two-point class is short. -/
theorem pairing_theorem {V : Type} [Fintype V] {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) (a b k : ℝ)
    (ha : 0 < a) (hab : a < b) (hk : k = b^2/(b^2-a^2))
    (he : ∀ i j, i ≠ j → dist (p i) (p j) = a ∨ dist (p i) (p j) = b)
    (hcase : (¬ ∃ z : ℤ, (z : ℝ) = k) ∨ (Fintype.card V : ℝ) ≤ 4*k*(k-1)+3) :
    Fintype.card V ≤ 2*(d+1) ∧
    ∃ c : V → Fin (d+1), (∀ i j, i ≠ j → c i = c j → dist (p i) (p j) = a) ∧
      ∀ v x y, v ≠ x → v ≠ y → c v = c x → c v = c y → x = y := by
  classical
  have hpos : 0 < b^2-a^2 := by nlinarith
  have hgt : 1 < k := by rw [hk, lt_div_iff₀ hpos]; nlinarith
  let t := (b^2-a^2)⁻¹
  have hb : k - t * b^2 = 0 := by rw [hk]; unfold t; rw [div_eq_inv_mul,sub_self]
  have ha' : k - t * a^2 = 1 := by
    have hx : t * (b^2-a^2) = 1 := inv_mul_cancel₀ hpos.ne'
    linarith only [hb,hx]
  let M : Matrix V V ℝ := Matrix.of fun i j => k - t * dist (p i) (p j)^2
  have hm (i j) : M i j = k - t * dist (p i) (p j)^2 := rfl
  have hoff (i j) (hij : i ≠ j) : M i j = 0 ∨ M i j = 1 := by
    rcases he i j hij with h | h
    · exact Or.inr (by rw [hm,h,ha'])
    · exact Or.inl (by rw [hm,h,hb])
  have H := matrix_pairing p k t M hm (by
    intro W _ _ e hi
    apply block_bound _ k hgt
    · ext i j
      change M (e j) (e i) = M (e i) (e j)
      rw [hm,hm,_root_.dist_comm]
    · intro i
      change M (e i) (e i) = k
      rw [hm,_root_.dist_self]
      ring
    · exact fun i j h => hoff _ _ (hi.ne h)
    · rcases hcase with h | h
      · left
        rintro ⟨z,hz⟩
        exact h ⟨-z,by rw [Int.cast_neg,hz,neg_neg]⟩
      · right
        have hn : (Fintype.card W : ℝ) ≤ Fintype.card V :=
          Nat.cast_le.mpr (Fintype.card_le_of_injective _ hi)
        linarith only [h,hn])
  obtain ⟨hcard,c,hc,hpair⟩ := H
  refine ⟨hcard,c,?_,hpair⟩
  intro i j hij hcol
  exact (he i j hij).resolve_right (fun hb' => hc i j hij hcol (by rw [hm,hb',hb]))

set_option maxHeartbeats 650000 in
/-- A weighted triangle condition, without any restriction on the number
of distances. With weights one minus the squared normalized distance
off the diagonal, a total ordered triangle weight below two suffices. -/
theorem weighted_pairing {V : Type} [Fintype V] {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) (D : ℝ)
    (hD : 0 < D) (hd : ∀ i j, dist (p i) (p j) ≤ D)
    (A : V → V → ℝ) (hdiag : ∀ i, A i i = 0)
    (ha : ∀ i j, i ≠ j → A i j = 1 - (D^2)⁻¹ * dist (p i) (p j)^2)
    (htri : (∑ i, ∑ j, ∑ l, A i j * A j l * A l i) < 2) :
    Fintype.card V ≤ 2*(d+1) ∧
    ∃ c : V → Fin (d+1), (∀ i j, i ≠ j → c i = c j → dist (p i) (p j) < D) ∧
      ∀ v x y, v ≠ x → v ≠ y → c v = c x → c v = c y → x = y := by
  classical
  let t := (D^2)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : t * D^2 = 1 := inv_mul_cancel₀ (by positivity)
  let M : Matrix V V ℝ := Matrix.of fun i j => 1 - t * dist (p i) (p j)^2
  have hm (i j) : M i j = 1 - t * dist (p i) (p j)^2 := rfl
  have hn (i j) : 0 ≤ M i j := by
    rw [hm]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
      (hd i j) 2) ht.le).trans_eq he)
  have H := matrix_pairing p 1 t M hm (by
    intro W _ _ e hi
    exact cubic_block p 1 t one_pos ht.le M hm hn A hdiag ha (by simpa using htri) e hi)
  obtain ⟨hcard,c,hc,hpair⟩ := H
  refine ⟨hcard,c,?_,hpair⟩
  intro i j hij hcol
  exact (hd i j).lt_of_ne (fun eq => hc i j hij hcol (by rw [hm,eq,he,sub_self]))


/-- Among every three points some two attain the diameter. The short
graph is triangle free, so one can use only singletons and short pairs. -/
theorem almost_equidistant_pairing {V : Type} [Fintype V] {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) (D : ℝ)
    (hD : 0 < D) (hd : ∀ i j, dist (p i) (p j) ≤ D)
    (hfree : ∀ i j l, i ≠ j → j ≠ l → l ≠ i →
      dist (p i) (p j) = D ∨ dist (p j) (p l) = D ∨ dist (p l) (p i) = D) :
    Fintype.card V ≤ 2*(d+1) ∧
    ∃ c : V → Fin (d+1), (∀ i j, i ≠ j → c i = c j → dist (p i) (p j) < D) ∧
      ∀ v x y, v ≠ x → v ≠ y → c v = c x → c v = c y → x = y := by
  classical
  let A (i j : V) := if i = j then (0 : ℝ) else 1 - (D^2)⁻¹ * dist (p i) (p j)^2
  have hz (i j) (he : dist (p i) (p j) = D) : A i j = 0 := by
    simp [A,he,inv_mul_cancel₀ (show D^2 ≠ 0 by positivity)]
  have hzero (i j l : V) : A i j * A j l * A l i = 0 := by
    by_cases h1 : i=j
    · simp [A,h1]
    by_cases h2 : j=l
    · simp [A,h2]
    by_cases h3 : l=i
    · simp [A,h3]
    rcases hfree i j l h1 h2 h3 with h | h | h <;> simp [hz _ _ h]
  exact weighted_pairing p D hD hd A (by intro i; simp [A])
    (by intro i j hij; simp [A,hij]) (by simp [hzero])

set_option maxHeartbeats 700000 in
/-- The short adjacency matrix of a two-distance counterexample must
have cubic trace at least 2k³. Each unordered triangle contributes six. -/
theorem obstruction_triangles {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b)
    (bad : ¬ ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y)
    (k : ℝ) (hk : 0 < k) (hke : k*a^2 + b^2 = k*b^2) :
    let A : X → X → ℝ := fun i j => if dist i.val j.val = a then 1 else 0
    2*k^3 ≤ ∑ i, ∑ j, ∑ l, A i j * A j l * A l i := by
  classical
  intro A
  by_contra! ht
  let p : X → EuclideanSpace ℝ (Fin d) := fun i => i.val
  let t := (b^2-a^2)⁻¹
  have hpos : 0 < b^2-a^2 := by nlinarith
  have hzero : k - t*b^2 = 0 := by
    have hk' : k = b^2 / (b^2-a^2) := (eq_div_iff hpos.ne').2 (by linarith only [hke])
    unfold t; rw [hk',div_eq_inv_mul,sub_self]
  have hunit : k - t*a^2 = 1 := by
    have hx : t * (b^2-a^2) = 1 := inv_mul_cancel₀ hpos.ne'
    linarith only [hzero,hx]
  let M : Matrix X X ℝ := Matrix.of fun i j => k - t * dist (p i) (p j)^2
  have hm (i j) : M i j = k - t * dist (p i) (p j)^2 := rfl
  have had (i : X) : A i i = 0 := by simp [A,_root_.dist_self,ha.ne]
  have hoff (i j : X) (hij : i ≠ j) : A i j = M i j := by
    rcases he _ i.property _ j.property (fun e => hij (Subtype.ext e)) with h|h
    · simp [A,hm,p,h,hunit]
    · simp [A,hm,p,h,hab.ne',hzero]
  have hn (i j : X) : 0 ≤ M i j := by
    by_cases hij : i=j
    · subst j; simpa [hm,_root_.dist_self] using hk.le
    rw [← hoff _ _ hij]
    dsimp [A]
    split <;> norm_num
  obtain ⟨_,c,hc,_⟩ := matrix_pairing p k t M hm (by
    intro W _ _ e hi
    exact cubic_block p k t hk (inv_nonneg.mpr hpos.le) M hm hn A had hoff ht e hi)
  apply bad
  refine ⟨c,?_⟩
  intro i j hdist heq
  have hn' : i ≠ j := by
    rintro rfl
    rw [_root_.dist_self] at hdist
    exact (ha.trans hab).ne hdist
  apply hc i j hn' heq
  rw [hm]
  change k - t*dist i.val j.val^2 = 0
  rw [hdist,hzero]

/-- Consequently any counterexample has an integral ratio and a
quadratic lower bound on its size, independently of the dimension. -/
theorem obstruction_ratio {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b)
    (bad : ¬ ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y) :
    ∃ k : ℕ, 2 ≤ k ∧ 4*k*(k-1)+4 ≤ X.card ∧ (k : ℝ)*a^2+b^2 = k*b^2 := by
  classical
  let t := b^2/(b^2-a^2)
  have hg : 0 < b^2 - a^2 := by nlinarith
  have ht : 1 < t := by unfold t; rw [lt_div_iff₀ hg]; nlinarith
  have hx : ¬ ((¬ ∃ z : ℤ, (z : ℝ) = t) ∨ (X.card : ℝ) ≤ 4*t*(t-1)+3) := by
    intro h
    obtain ⟨_,c,hc,_⟩ := pairing_theorem (V := X) (fun x => x.val) a b t ha hab rfl
      (fun i j hij => he _ i.property _ j.property (fun heq => hij (Subtype.ext heq)))
      (by simpa only [Fintype.card_coe] using h)
    apply bad
    refine ⟨c,?_⟩
    intro i j hdist heq
    have hn : i ≠ j := by
      rintro rfl
      rw [_root_.dist_self] at hdist
      exact (ha.trans hab).ne hdist
    exact hab.ne ((hc i j hn heq).symm.trans hdist)
  push Not at hx
  obtain ⟨⟨z,hz⟩,hsize⟩ := hx
  have hz' : 1 < z := by exact_mod_cast (show 1 < (z : ℝ) by rw [hz]; exact ht)
  let k := z.toNat
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkr : (k : ℝ) = t := by
    rw [← hz]
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
  refine ⟨k,hk,?_,?_⟩
  · have h : ((4*k*(k-1)+3 : ℕ) : ℝ) < X.card := by
      push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
      rw [hkr]
      exact hsize
    have : 4*k*(k-1)+3 < X.card := by exact_mod_cast h
    omega
  · have h := (eq_div_iff hg.ne').mp (show (k : ℝ) = b^2/(b^2-a^2) from hkr)
    linarith only [h]

end Application


/-- Squared distance ratio one half. -/
def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    d + 2 ≤ X.card → X.card ≤ 2*d + 2 →
    12 ≤ X.card →
    ∀ a b : ℝ, 0 < a → a < b → 2*a^2 = b^2 →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      let A : X → X → ℝ := fun i j => if dist i.val j.val = a then 1 else 0
      16 ≤ (∑ i, ∑ j, ∑ l, A i j * A j l * A l i) →
      ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y

/-- The four remaining integral parameters have size thresholds
28, 52, 84, 124 respectively. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    d + 2 ≤ X.card → X.card ≤ 2*d + 2 →
    ∀ k : ℕ, 3 ≤ k → k ≤ 6 → 4*k*(k-1)+4 ≤ X.card →
    ∀ a b : ℝ, 0 < a → a < b → (k : ℝ)*a^2+b^2 = k*b^2 →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      let A : X → X → ℝ := fun i j => if dist i.val j.val = a then 1 else 0
      2*(k : ℝ)^3 ≤ (∑ i, ∑ j, ∑ l, A i j * A j l * A l i) →
      ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y

theorem main : H1 → H2 → OMA.R_arxiv_2511_03668_R3_H2_R1.H1 := by
  intro first rest d hd hd' X hx hy _ a b ha hb he
  by_contra bad
  obtain ⟨k,hk,hsize,h⟩ := obstruction_ratio X a b ha hb he bad
  have hk' : k ≤ 6 := by
    by_contra! hlarge
    have hlow := Nat.mul_le_mul (show 28 ≤ 4*k by omega) (show 6 ≤ k-1 by omega)
    omega
  have ht := obstruction_triangles X a b ha hb he bad k (by exact_mod_cast (show 0 < k by omega)) h
  apply bad
  by_cases h2 : k = 2
  · subst k
    norm_num at h
    apply first d hd hd' X hx hy hsize a b ha hb (by linarith) he
    dsimp only at ht ⊢
    rw [show 2*((2 : ℕ) : ℝ)^3 = 16 by norm_num] at ht
    exact ht
  · exact rest d hd hd' X hx hy k (by omega) hk' hsize a b ha hb h he ht

end OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R2
