import OMAStatements.S_oeis_a300872
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Credit: @kristianstoyl
-- Credit: @HBreitkreutz (A300871)
-- Credit: @gabriellignelli (shorter proof #288777)
-- Credit: @StarrySky123123 (finite diagonal moments and Euler identity)
-- Source: https://oeis.org/A300872 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/39329 (Euler transfer)
namespace OMA.Hanna872

open PowerSeries OMA.S_oeis_a300872

abbrev Series := PowerSeries ℚ

noncomputable def D (f : Series) := X * derivative ℚ f

lemma coeff_D (f : Series) (n : ℕ) : coeff n (D f) = (n : ℚ) * coeff n f := by
  cases n <;> simp [D, coeff_succ_X_mul, coeff_derivative, mul_comm]

lemma D_mul (f g : Series) : D (f * g) = D f * g + f * D g := by
  simp only [D, Derivation.leibniz, smul_eq_mul]
  ring

/-- The triangular tests f ↦ [X^j] (f Eⱼ) span every coefficient through degree N. -/
lemma isolate (E : ℕ → Series) (hE : ∀ j, coeff 0 (E j) = 1)
    (N n : ℕ) (hn : n ≤ N) :
    ∃ L : (Fin (N+1) → ℚ) →ₗ[ℚ] ℚ, ∀ f : Series,
      L (fun j => coeff j.val (f * E j.val)) = coeff n f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    choose Q hQ using fun j : Fin n => ih j j.isLt (by omega)
    refine ⟨LinearMap.proj ⟨n, by omega⟩ -
      ∑ j : Fin n, coeff (n-j.val) (E n) • Q j, ?_⟩
    intro f
    simp only [LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, hQ, smul_eq_mul]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i f * coeff j (E n)), Finset.sum_range_succ,
      Nat.sub_self, hE, mul_one,
      Fin.sum_univ_eq_sum_range (fun j => coeff (n-j) (E n) * coeff j f) n]
    simp_rw [mul_comm _ (coeff _ f)]
    exact add_sub_cancel_left _ _

variable {g : Series}

lemma exp_zero (hg : constantCoeff g = 0) (j : ℕ) :
    coeff 0 (expMultiple g j) = 1 := by
  have ht : constantCoeff (C ((j : ℚ) * (j+1)) * g) = 0 := by simp [hg]
  unfold expMultiple
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero ht), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, hg, hd]

lemma D_exp (hg : constantCoeff g = 0) (j : ℕ) :
    D (expMultiple g j) = C ((j : ℚ) * (j+1)) * (D g * expMultiple g j) := by
  have ht : constantCoeff (C ((j : ℚ) * (j+1)) * g) = 0 := by simp [hg]
  have hs := HasSubst.of_constantCoeff_zero ht
  unfold D expMultiple
  rw [derivative_subst hs, derivative_exp, Derivation.leibniz, derivative_C]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

noncomputable def test (g f : Series) (j : ℕ) := coeff j (f * expMultiple g j)

/-- Integration by parts for the j-th test. -/
lemma parts (hg : constantCoeff g = 0) (f : Series) (j : ℕ) :
    (j : ℚ) * test g f j = test g (D f) j +
      (j : ℚ) * (j+1) * test g (f * D g) j := by
  unfold test
  rw [← coeff_D, D_mul, map_add, D_exp hg,
    mul_left_comm f (C _), ← mul_assoc f, coeff_C_mul]

/-- The source removes the exponential from the left hand side. -/
lemma source (h : isDefiningSeries g) (j : ℕ) :
    test g g j = test g X j + ((j : ℚ)+1) * test g (g * D g) j := by
  rcases j with _|k
  · simp [test, coeff_zero_eq_constantCoeff, h.1, D]
  have hj : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hq : test g (D g) (k+1) = ((k+1 : ℕ) : ℚ) * test g X (k+1) := by
    unfold test
    rw [coeff_succ_X_mul]
    have he := coeff_D (expMultiple g (k+1)) (k+1)
    rw [D_exp h.1, coeff_C_mul, h.2 _ (by omega), Nat.add_sub_cancel] at he
    apply mul_left_cancel₀ (show ((k+1 : ℕ) : ℚ) * (((k+1 : ℕ) : ℚ)+1) ≠ 0 by positivity)
    linear_combination he
  apply mul_left_cancel₀ hj
  linear_combination parts h.1 g (k+1) + hq

abbrev Z : Subring ℚ := (Int.castRingHom ℚ).range

def whole (N : ℕ) (f : Series) := ∀ i ≤ N, coeff i f ∈ Z
def vanishes (k : ℕ) (f : Series) := ∀ i < k, coeff i f = 0

lemma product {N k : ℕ} {f : Series} (hk : 0 < k)
    (hf : whole N f) (vf : vanishes k f)
    (hg : ∀ j < N, coeff j g ∈ Z) (vg : coeff 0 g = 0) :
    whole N (f * g) ∧ vanishes (k+1) (f * g) := by
  constructor
  · intro i hi
    rw [coeff_mul]
    apply Z.sum_mem
    rintro ⟨a,b⟩ hab
    have : a+b=i := by simpa using hab
    change coeff a f * coeff b g ∈ Z
    by_cases h : a = 0
    · simp [h, vf 0 hk]
    exact Z.mul_mem (hf a (by omega)) (hg b (by omega))
  · intro i hi
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    have : a+b=i := by simpa using hab
    change coeff a f * coeff b g = 0
    by_cases h : b = 0
    · simp [h, vg]
    rw [vf a (by omega), zero_mul]

variable {N : ℕ} (L : (Fin (N+1) → ℚ) →ₗ[ℚ] ℚ)

noncomputable def moment (g : Series) (t : ℕ) (f : Series) :=
  L fun i => (i.val : ℚ)^t * test g f i.val

/-- Each power of the row index transfers to the same power of N modulo N(N+1).
The product with Dg raises the order, making the moment recursion finite. -/
lemma congruence (hg : constantCoeff g = 0) (hgZ : ∀ j < N, coeff j g ∈ Z)
    (hL : ∀ f, L (fun i => test g f i.val) = coeff N f)
    (d t k : ℕ) (hd : N < k+d) (hk : 0 < k) (f : Series)
    (hf : whole N f) (vf : vanishes k f) :
    ∃ z : ℤ, moment L g t f =
      (N : ℚ)^t * coeff N f + (N : ℚ)*(N+1)*(z : ℚ) := by
  induction d generalizing t k f with
  | zero =>
    have hz (i : Fin (N+1)) : test g f i.val = 0 := by
      unfold test
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a,b⟩ hab
      have : a+b=i.val := by simpa using hab
      simp [vf a (by omega)]
    exact ⟨0, by simp [moment, hz, vf N (by omega)]; exact map_zero L⟩
  | succ d outer =>
    induction t generalizing f with
    | zero => exact ⟨0, by simp [moment, hL]⟩
    | succ t inner =>
      have dg (i : ℕ) (hi : i < N) : coeff i (D g) ∈ Z := by
        rw [coeff_D]
        exact Z.mul_mem (natCast_mem _ i) (hgZ i hi)
      obtain ⟨hb, vb⟩ := product hk hf vf dg (by simp [coeff_D])
      obtain ⟨u, hu⟩ := outer (t+2) (k+1) (by omega) (by omega) _ hb vb
      obtain ⟨v, hv⟩ := outer (t+1) (k+1) (by omega) (by omega) _ hb vb
      obtain ⟨w, hw⟩ := inner (D f)
        (fun i hi => by rw [coeff_D]; exact Z.mul_mem (natCast_mem _ i) (hf i hi))
        (fun i hi => by rw [coeff_D, vf i hi, mul_zero])
      obtain ⟨a, ha⟩ := hb N le_rfl
      change (a : ℚ) = coeff N (f * D g) at ha
      have step : moment L g (t+1) f = moment L g t (D f) +
          moment L g (t+2) (f * D g) + moment L g (t+1) (f * D g) := by
        unfold moment
        rw [← map_add, ← map_add]
        apply congrArg L
        ext i
        simp only [Pi.add_apply]
        linear_combination (i.val : ℚ)^t * parts hg f i.val
      refine ⟨w+u+v+(N : ℤ)^t*a, ?_⟩
      rw [step, hu, hv, hw, coeff_D, ← ha]
      push_cast
      ring

/-- Applying the source identity to the isolated row gives
2(g-X)ₙ = M₁(D(g²)) + M₀(D(g²)). -/
lemma divisible (h : isDefiningSeries g) (n : ℕ) :
    ∃ z : ℤ, coeff n g = (↑(n * (n + 1) / 2) : ℚ) * z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hg : coeff 0 g = 0 := by simpa only [coeff_zero_eq_constantCoeff] using h.1
    have hi (j : ℕ) (hj : j < n) : coeff j g ∈ Z := by
      obtain ⟨z,hz⟩ := ih j hj
      rw [hz]
      exact Z.mul_mem (natCast_mem _ _) (intCast_mem _ _)
    have hf : whole n (g*g) := by
      intro i hi'
      rw [coeff_mul]
      apply Z.sum_mem
      rintro ⟨a,b⟩ hab
      have : a+b=i := by simpa using hab
      change coeff a g * coeff b g ∈ Z
      by_cases ha : a = 0
      · simp [ha, hg]
      by_cases hb : b = 0
      · simp [hb, hg]
      exact Z.mul_mem (hi a (by omega)) (hi b (by omega))
    obtain ⟨L, hL⟩ := isolate _ (exp_zero h.1) n n le_rfl
    change ∀ f, L (fun i => test g f i.val) = coeff n f at hL
    have rel : 2 * (coeff n g - coeff n X) =
        moment L g 1 (D (g*g)) + coeff n (D (g*g)) := by
      rw [two_mul, ← hL, ← hL, ← hL, ← map_sub, ← map_add, moment, ← map_add]
      apply congrArg L
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, pow_one]
      rw [source h, D_mul]
      unfold test
      rw [mul_comm (D g), add_mul (g * D g), map_add]
      ring
    obtain ⟨z,hz⟩ := congruence L h.1 hi hL n 1 1 (by omega) (by omega) (D (g*g))
      (fun i hi' => by rw [coeff_D]; exact Z.mul_mem (natCast_mem _ _) (hf i hi'))
      (fun i hi' => by rw [show i=0 by omega, coeff_D]; simp)
    obtain ⟨a,ha⟩ := hf n le_rfl
    change (a : ℚ) = coeff n (g*g) at ha
    obtain ⟨b, hb⟩ : ∃ b : ℤ, 2 * coeff n (X : Series) = (n : ℚ)*(n+1)*b := by
      by_cases hn : n = 1
      · exact ⟨1, by norm_num [hn]⟩
      · exact ⟨0, by simp [coeff_X, hn]⟩
    have ht : (2 : ℚ) * (↑(n * (n+1) / 2) : ℚ) = (n : ℚ) * (n + 1) := by
      exact_mod_cast Nat.mul_div_cancel' n.two_dvd_mul_add_one
    refine ⟨a+z+b, ?_⟩
    rw [hz, coeff_D, ← ha] at rel
    push_cast
    linear_combination (rel + hb - ((a : ℚ) + z + b) * ht) / 2

end OMA.Hanna872

theorem OMA.solution : type_of% @OMA.S_oeis_a300872.main := by
  intro g h n hn
  obtain ⟨z,hz⟩ := OMA.Hanna872.divisible h n
  have hp : 0 < n * (n+1) / 2 := by
    apply Nat.div_pos
    · nlinarith
    · decide
  refine ⟨z, ?_⟩
  have hq : ((n * (n+1) / 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [hz, div_eq_iff hq, mul_comm]
