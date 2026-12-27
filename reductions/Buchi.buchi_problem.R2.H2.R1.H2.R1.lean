import OMAReductions.R_Buchi_buchi_problem_R2_H2_R1

/-!
Adapted under Apache License 2.0 from:
- Evan Sinclair Smith, buchi-palomar, https://github.com/evnsnclr/buchi-palomar,
  commit 32287af3914d1b86cea20df814524c116d8d915a (Apache-2.0)
- OpenAI, openai/math (Apache-2.0)
- The Formal Conjectures Authors, google-deepmind/formal-conjectures (Apache-2.0)
Statement R2 of Buchi.buchi_problem credited to @bigdegenenergy.
This closed atomic reduction tree partitions the 637-module proof of Büchi's problem
into self-contained reductions and leaf proofs (each <= 524,288 B), replacing `diag_bound`
with explicit `BoundCore` proof terms, `scl` with elementary proofs, `opaque` with
`Classical.choose`, and `local notation`/disallowed attributes with plain Lean 4.
-/

-- === MOD 78: OAI.NumberTheory.ABC.Witt.JetBasic ===
section
namespace OAI.NumberTheory.ABC.Witt.Jet
open MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R]
variable {z : σ → W p s R} {d e : ℝ} {f g u v : WP σ s R}
theorem high (h : Jet z d f g) : High (wt p) d (shift z (f - g)) := h
theorem mono (h : Jet z d f g) (he : e ≤ d) : Jet z e f g :=
  h.high.mono he
@[simp] theorem refl (f : WP σ s R) : Jet z d f f := by
  simp [Jet]
theorem coeff (h : Jet z d f g) {m : σ × Fin s →₀ ℕ}
    (hm : Finsupp.weight (wt p) m ≤ d) :
    (shift z f).coeff m = (shift z g).coeff m := by
  simpa only [map_sub, coeff_sub, sub_eq_zero] using h.high.coeff_eq_zero hm
theorem iff_coeff :
    Jet z d f g ↔ ∀ m : σ × Fin s →₀ ℕ, Finsupp.weight (wt p) m ≤ d →
      (shift z f).coeff m = (shift z g).coeff m := by
  refine ⟨fun h _ => h.coeff, fun h m hm => lt_of_not_ge fun hw => ?_⟩
  exact mem_support_iff.mp hm (by rw [map_sub, coeff_sub, h m hw, sub_self])
theorem waeval (h : Jet z d f g) (hd : 0 ≤ d) :
    waeval z f = waeval z g := by
  rw [← constantCoeff_shift, ← constantCoeff_shift]
  exact h.coeff (m := 0) (by simpa)
theorem symm (h : Jet z d f g) : Jet z d g f :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).symm
theorem trans (h : Jet z d f g) (h' : Jet z d g u) : Jet z d f u :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).trans (h'.coeff hm)
theorem of_eq (h : f = g) : Jet z d f g := h ▸ refl _
theorem add (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f + u) (g + v) := by
  rw [Jet, add_sub_add_comm, map_add]
  exact h.high.add h'.high
theorem neg (h : Jet z d f g) : Jet z d (-f) (-g) := by
  simpa only [Jet, neg_sub_neg] using h.symm
theorem sub (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f - u) (g - v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem sub_zero_iff : Jet z d (f - g) 0 ↔ Jet z d f g := by
  rw [Jet, Jet, sub_zero]
theorem mul_left (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (u * f) (u * g) := by
  rw [Jet, ← mul_sub, map_mul]
  exact h.high.mul_left fun i => pow_nonneg (Nat.cast_nonneg _) _
theorem mul_right (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (f * u) (g * u) := by
  rw [mul_comm f, mul_comm g]
  exact h.mul_left u
theorem mul (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f * u) (g * v) :=
  (h.mul_right u).trans (h'.mul_left g)
theorem smul (h : Jet z d f g) (r : R) :
    Jet z d (r • f) (r • g) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact h.mul_left _
theorem pow (h : Jet z d f g) (n : ℕ) : Jet z d (f ^ n) (g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h
theorem sum {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∑ i ∈ t, a i) (∑ i ∈ t, b i) := by
  rw [Jet, ← Finset.sum_sub_distrib, map_sum]
  exact High.sum fun i hi => (h i hi).high
theorem prod {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∏ i ∈ t, a i) (∏ i ∈ t, b i) := by
  rw [← Finset.prod_attach, ← Finset.prod_attach _ b]
  exact Finset.prod_hom_rel (refl _) fun i _ _ => (h i i.property).mul
theorem map (h : Jet z d f g) {S : Type*} [CommRing S] (φ : R →+* S) :
    Jet (fun i => W.map φ (z i)) d (map φ f) (map φ g) := by
  rw [Jet, ← map_sub, ← map_shift]
  exact h.high.map φ
end OAI.NumberTheory.ABC.Witt.Jet
end

-- === MOD 79: OAI.NumberTheory.ABC.Split.Rect ===
section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K ι : Type*} {p s : ℕ} [CommRing K]
variable {f g u v : Mixed σ s K} {d e : ℝ} {a b : WP σ s K}
theorem WittDeg.mono (hf : WittDeg p d f) (h : d ≤ e) : WittDeg p e f :=
  fun m => (hf m).mono h
theorem WittDeg.zero : WittDeg p d (0 : Mixed σ s K) := by
  intro m; rw [coeff_zero_apply]; exact Deg.zero
theorem WittDeg.add (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f + g) := by
  intro m; rw [coeff_add_apply]; exact (hf m).add (hg m)
theorem WittDeg.sub (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f - g) := by
  intro m; rw [coeff_sub_apply]; exact (hf m).sub (hg m)
theorem WittDeg.mul (hf : WittDeg p d f) (hg : WittDeg p e g) :
    WittDeg p (d + e) (f * g) := by
  classical
  intro m
  rw [coeff_mul_apply]
  exact Deg.sum fun _ _ => (hf _).mul (hg _)
theorem WittDeg.C (ha : Deg (wt p) d a) : WittDeg p d (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · exact ha
  · exact Deg.zero
theorem WittDeg.one : WittDeg p 0 (1 : Mixed σ s K) :=
  WittDeg.C (Deg.one le_rfl)
theorem WittDeg.X (i : σ) : WittDeg p 0 (X i : Mixed σ s K) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · exact Deg.one le_rfl
  · exact Deg.zero
theorem WittDeg.ordinary (q : MvPolynomial σ K) :
    WittDeg p 0 (ordinary q : Mixed σ s K) := by
  intro m; rw [coeff_ordinary]; exact Deg.C le_rfl
variable [Fact p.Prime] {z : σ → W p s K} {J : ℕ}
theorem Rect.refl (f : Mixed σ s K) : Rect z d J f f :=
  fun _ _ => .refl _
theorem Rect.symm (h : Rect z d J f g) : Rect z d J g f :=
  fun m hm => (h m hm).symm
theorem Rect.trans (h : Rect z d J f g) (h' : Rect z d J g u) :
    Rect z d J f u :=
  fun m hm => (h m hm).trans (h' m hm)
theorem Rect.C (h : Jet z d a b) : Rect z d J (C a) (C b) := by
  classical
  intro m _
  rw [coeff_C_apply, coeff_C_apply]
  split
  · exact h
  · exact .refl _
theorem Rect.add (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f + u) (g + v) := by
  intro m hm
  rw [coeff_add_apply, coeff_add_apply]
  exact (h m hm).add (h' m hm)
theorem Rect.mul (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f * u) (g * v) := by
  classical
  intro m hm
  rw [coeff_mul_apply, coeff_mul_apply]
  apply Jet.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_add] at hm
  exact (h k (by omega)).mul (h' l (by omega))
theorem Rect.mul_left (h : Rect z d J f g) (u : Mixed σ s K) :
    Rect z d J (u * f) (u * g) :=
  (Rect.refl u).mul h
theorem Rect.mul_right (h : Rect z d J f g) (u : Mixed σ s K) :
    Rect z d J (f * u) (g * u) :=
  h.mul (.refl u)
end OAI.NumberTheory.ABC.Split
end

-- === MOD 80: OAI.NumberTheory.ABC.Split.Taylor ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K : Type*} {s : ℕ} [CommRing K]
public def disp (U : σ → WP σ s K) (k : σ →₀ ℕ) : Mixed σ s K :=
  k.prod fun i n => (C (U i) - X i) ^ n
theorem taylor (U : σ → WP σ s K) (Q : MvPolynomial σ K) :
    (C (aeval U Q) : Mixed σ s K) =
      ∑ k ∈ (hasseSeries Q).support, ordinary (hasse k Q) * disp U k := by
  let b : σ → Mixed σ s K := fun i => C (U i) - X i
  let f : K →+* Mixed σ s K := C.comp C
  have h : C.comp (aeval U).toRingHom = eval₂Hom f (X + b) := by
    ext : 2 <;> simp [f, b]
  have h' : eval₂Hom f X = ordinary := by
    ext : 2 <;> simp [f, ordinary]
  change (C.comp (aeval U).toRingHom) Q = _
  rw [h, eval₂Hom_add_vars, h']
  rfl
theorem totalDegree_disp [Nontrivial K] (U : σ → WP σ s K) (k : σ →₀ ℕ) :
    (disp U k).totalDegree ≤ k.degree := by
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h : totalDegree (C (U i) - X i) ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ h).trans (Nat.mul_one _).le)
theorem totalDegree_hasse_quot [IsDomain K]
    {h r q : MvPolynomial σ K} {k : σ →₀ ℕ}
    (hk : k ∈ (hasseSeries (h*r)).support)
    (hq : hasse k (h*r) = h*q) :
    q.totalDegree + k.degree ≤ r.totalDegree := by
  have hn : hasse k (h*r) ≠ 0 := (mem_support_hasseSeries ..).mp hk
  have ha := degree_le_of_hasse_ne_zero hn
  have hb := totalDegree_hasse_le k (h*r)
  have hc := totalDegree_mul h r
  rw [hq] at hn hb
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hb
  omega
theorem disp_induction (U : σ → WP σ s K)
    (r : ℝ) (P : ℝ → Mixed σ s K → Prop)
    (one : P 0 1) (atom : ∀ i, P r (C (U i) - X i))
    (mul : ∀ {x y f g}, P x f → P y g → P (x + y) (f * g))
    (k : σ →₀ ℕ) :
    P (r * k.degree) (disp U k) := by
  unfold disp
  induction k using Finsupp.induction_linear with
  | zero => simpa using one
  | add k l hk hl =>
    rw [map_add, Nat.cast_add, mul_add,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
    exact mul hk hl
  | single i n =>
    rw [Finsupp.degree_single, Finsupp.prod_single_index (by simp)]
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
      exact mul ih (atom i)
end OAI.NumberTheory.ABC.Split
end
end

-- === MOD 81: OAI.NumberTheory.ABC.Split.Displacement ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} {K σ : Type*} [CommRing K]
public def P (p s : ℕ) : ℝ := (p : ℝ) ^ (s-1)
theorem P_nonneg : 0 ≤ P p s := pow_nonneg (Nat.cast_nonneg _) _
theorem P_pos [Fact p.Prime] : 0 < P p s :=
  pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
public def basePow (p s : ℕ) [NeZero s] (i : σ) : WP σ s K :=
  X (i, 0) ^ (p ^ (s-1))
public def displacement (p s : ℕ) [NeZero s] (k : σ →₀ ℕ) : Mixed σ s K :=
  disp (basePow p s) k
theorem homog_basePow [NeZero s] (i : σ) :
    Homog (wt p) (P p s) (basePow p s i : WP σ s K) := by
  simpa only [Nat.cast_pow, mul_one, P, basePow] using
    (Homog.X (w := wt p) (R := K) (i := (i, (0 : Fin s))) (d := 1) (by simp [wt])).pow
      (p ^ (s-1))
theorem degree_displacement [NeZero s] (k : σ →₀ ℕ) :
    WittDeg p (P p s * k.degree) (displacement p s k : Mixed σ s K) :=
  disp_induction _ _ (WittDeg p) WittDeg.one
    (fun i => (WittDeg.C (homog_basePow i).deg).sub ((WittDeg.X i).mono P_nonneg))
    WittDeg.mul k
variable [Fact p.Prime]
public def JointLow (z : σ → W p s K) (r : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, Low (wt p) (r - P p s * m.degree) (shift z (f.coeff m))
variable {z : σ → W p s K} {r r' : ℝ} {f g : Mixed σ s K}
theorem JointLow.sub (hf : JointLow z r f) (hg : JointLow z r g) :
    JointLow z r (f - g) := by
  intro m; rw [coeff_sub_apply, map_sub]; exact (hf m).sub (hg m)
theorem JointLow.mul (hf : JointLow z r f) (hg : JointLow z r' g) :
    JointLow z (r + r') (f * g) := by
  classical
  intro m
  rw [coeff_mul_apply, map_sum]
  apply Low.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_mul, map_add, Nat.cast_add, mul_add, add_sub_add_comm]
  exact (hf k).mul (hg l)
theorem JointLow.C {a : WP σ s K} (ha : Low (wt p) r (shift z a)) :
    JointLow z r (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · subst m; simpa using ha
  · rw [map_zero]; exact Low.zero
theorem JointLow.one : JointLow z 0 1 := by
  refine JointLow.C (a := 1) ?_
  rw [map_one]; exact Low.one le_rfl
theorem JointLow.X (i : σ) : JointLow z (P p s) (X i) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · subst m
    rw [map_one]
    exact Low.one (by simp)
  · rw [map_zero]; exact Low.zero
theorem JointLow.rect (hf : JointLow z r f) {d : ℝ} {J : ℕ}
    (h : d + P p s * J < r) : Rect z d J f 0 := by
  intro m hm
  rw [coeff_zero_apply, Jet, sub_zero]
  exact (hf m).high (lt_sub_iff_add_lt.mpr <| lt_of_le_of_lt
    (by gcongr; exact P_nonneg) h)
variable [NeZero s]
public def center (z : σ → W p s K) (i : σ) : K :=
  W.base (z i) ^ (p ^ (s-1))
variable [CharP K p]
theorem shift_basePow (z : σ → W p s K) (i : σ) :
    shift z (basePow p s i) = C (center z i) + basePow p s i := by
  unfold center basePow
  rw [map_pow, shift_X, ← W.base_apply, map_add, W.base_map, base_wx,
    add_pow_char_pow, map_pow]
theorem jointLow_atom (z : σ → W p s K) (i : σ) :
    JointLow z (P p s) (ordShift (center z) (C (basePow p s i) - X i)) := by
  rw [map_sub, ordShift_C, ordShift_X, ← sub_sub, ← map_sub]
  refine (JointLow.C ?_).sub (.X i)
  rw [map_sub, shift_basePow, shift_C, add_sub_cancel_left]
  exact (homog_basePow i).low
theorem jointLow_displacement (z : σ → W p s K) (k : σ →₀ ℕ) :
    JointLow z (P p s * k.degree) (ordShift (center z) (displacement p s k)) := by
  refine disp_induction _ _ (fun r f => JointLow z r (ordShift (center z) f))
    ?_ (jointLow_atom z) ?_ k
  · rw [map_one]
    exact JointLow.one
  · intro _ _ _ _ hf hg
    rw [map_mul]; exact hf.mul hg
theorem rect_displacement (z : σ → W p s K)
    {d : ℝ} {J : ℕ} (hd : d < P p s * (J + 1))
    {k : σ →₀ ℕ} (hk : 2 * J < k.degree) :
    Rect z d J (ordShift (center z) (displacement p s k)) 0 := by
  apply (jointLow_displacement z k).rect
  have kn : J + 1 + J ≤ k.degree := by omega
  calc
    _ < P p s * (J + 1) + P p s * J := by gcongr
    _ ≤ P p s * k.degree := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast kn) P_nonneg
end OAI.NumberTheory.ABC.Split
end
end
end

-- === MOD 82: OAI.NumberTheory.ABC.Residual.HassePower ===
section
namespace OAI.NumberTheory.ABC.Residual
open MvPolynomial
variable {R σ ι : Type*} [CommSemiring R]
theorem dvd_coeff_pow (g : MvPolynomial σ R) (b : ℕ) (k : σ →₀ ℕ) :
    constantCoeff g ^ (b - k.degree) ∣ (g ^ b).coeff k := by
  classical
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change _ ∣ AddMonoidAlgebra.coeff _ i * AddMonoidAlgebra.coeff _ j
    rw [map_add]
    by_cases hj : j = 0
    · subst j
      change _ ∣ (g ^ b).coeff i * constantCoeff g
      have hm := mul_dvd_mul (ih i) (dvd_refl (constantCoeff g))
      rw [← pow_succ] at hm
      exact dvd_trans (pow_dvd_pow _ (by omega)) hm
    · have hj' : j.degree ≠ 0 := mt j.degree_eq_zero_iff.mp hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (ih i) _)
theorem dvd_coeff_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, constantCoeff (g i) ^ (b i - n)) ∣ ((∏ i ∈ s, g i ^ b i) * r).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_assoc, coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_add] at hk
    exact mul_dvd_mul
      (dvd_trans (pow_dvd_pow _ (by omega)) (dvd_coeff_pow _ _ i))
      (ih j (by omega))
theorem dvd_hasse_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, g i ^ (b i - n)) ∣ hasse k ((∏ i ∈ s, g i ^ b i) * r) := by
  simp only [← coeff_hasseSeries, map_mul, map_prod, map_pow]
  simpa only [constantCoeff_eq, coeff_hasseSeries, hasse_zero, LinearMap.id_coe, id_eq]
    using dvd_coeff_prod_pow_mul s (fun i => hasseSeries (g i)) b (hasseSeries r) k hk
end OAI.NumberTheory.ABC.Residual
end

-- === MOD 83: OAI.NumberTheory.ABC.Split.Factor ===
section
section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Split
theorem factor_base {σ τ R : Type*} [Fintype σ] [Fintype τ] [Zero τ]
    [CommSemiring R] {P : ℕ} (hP : 0 < P)
    (w e : σ × τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbase : ∀ i, w (i, 0) = 1)
    (he : ∀ i, e (i, 0) = 0) (hed : ∀ i j, j ≠ 0 → w (i, j) ≤ e (i, j))
    (m : σ × τ →₀ ℕ) (a : R) :
    ∃ (d : σ →₀ ℕ) (r : σ × τ →₀ ℕ),
      Finsupp.weight w r ≤ Finsupp.weight e m + Fintype.card σ * (P : ℝ) ∧
      (P : ℝ) * d.degree ≤ Finsupp.weight w m ∧
      monomial m a = monomial r a *
        aeval (fun i => X (i, 0) ^ P) (monomial d (1 : R)) := by
  classical
  let d := Finsupp.equivFunOnFinite.symm fun i => m (i, 0) / P
  let r := Finsupp.equivFunOnFinite.symm fun x => if x.2 = 0 then m x % P else m x
  have tail (i : σ) (j : τ) (hj : j ∈ Finset.univ.erase 0) : r (i, j) = m (i, j) :=
    if_neg (Finset.mem_erase.mp hj).1
  refine ⟨d, r, ?_, ?_, ?_⟩
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)), he, smul_zero, add_zero, hbase]
    refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
    · rw [tail _ _ hj]
      exact nsmul_le_nsmul_right (hed _ _ (Finset.mem_erase.mp hj).1) _
    · simpa [r] using (Nat.mod_lt (m (i, 0)) hP).le
  · rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_trans ?_
      (Finset.single_le_sum (fun j _ => smul_nonneg (Nat.zero_le _) (hw (i, j)))
        (Finset.mem_univ 0))
    rw [hbase, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.mul_div_le (m (i, 0)) P
  · rw [aeval_monomial, map_one, one_mul, monomial_eq, monomial_eq, mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Fintype.prod_prod_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)), mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [tail i j hj]
    · rw [← pow_mul, ← pow_add]
      simp [r, d, Nat.mod_add_div]
end OAI.NumberTheory.ABC.Split
end
end

-- === MOD 84: OAI.NumberTheory.ABC.Split.DisplacementEncoding ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]
public def DisplacementAgreement (p L : ℕ) (Φ Φ' : Mixed σ s K) : Prop :=
  ∀ c : RingCon (Mixed σ s K), (∀ k : σ →₀ ℕ, L < k.degree → c (displacement p s k) 0) →
    c Φ Φ'
public def DisplacementEncoded (p L : ℕ) (h : MvPolynomial σ K) (wd : ℝ) (td : ℕ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    DisplacementAgreement p L (ordinary h * B) Φ
variable {p : ℕ} {h : MvPolynomial σ K} {wd : ℝ} {L td : ℕ}
  {Φ Φ' : Mixed σ s K}
theorem DisplacementEncoded.of_matches_zero (hΦ : DisplacementAgreement p L Φ 0) :
    DisplacementEncoded p L h wd td Φ :=
  ⟨0, .zero, by simp, fun c hc => by rw [mul_zero]; exact c.symm (hΦ c hc)⟩
theorem DisplacementEncoded.zero : DisplacementEncoded p L h wd td (0 : Mixed σ s K) :=
  DisplacementEncoded.of_matches_zero fun c _ => c.refl _
theorem DisplacementEncoded.add (hΦ : DisplacementEncoded p L h wd td Φ)
    (hΦ' : DisplacementEncoded p L h wd td Φ') :
    DisplacementEncoded p L h wd td (Φ + Φ') := by
  obtain ⟨B, hw, ht, hz⟩ := hΦ
  obtain ⟨B', hw', ht', hz'⟩ := hΦ'
  refine ⟨B + B', hw.add hw', (totalDegree_add ..).trans (max_le ht ht'), fun c hc => ?_⟩
  rw [mul_add]
  exact c.add (hz c hc) (hz' c hc)
theorem DisplacementEncoded.sum {ι : Type*} {t : Finset ι} {a : ι → Mixed σ s K}
    (ha : ∀ i ∈ t, DisplacementEncoded p L h wd td (a i)) :
    DisplacementEncoded p L h wd td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => DisplacementEncoded.add) DisplacementEncoded.zero ha
theorem displacementEncoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hm : Deg (wt p) w m)
    (hw : w + P p s * L ≤ wd)
    (hr : r.totalDegree ≤ td)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ L → h ∣ hasse k (h * r)) :
    DisplacementEncoded p L h wd td (C (m * aeval (basePow p s) (h * r))) := by
  rw [map_mul, taylor, Finset.mul_sum]
  refine DisplacementEncoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree L with hk' | hk'
  · obtain ⟨q, hq⟩ := hdiv k hk'
    rw [hq, map_mul, mul_left_comm, mul_assoc]
    refine ⟨_, ?_, ?_, fun c _ => c.refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · refine (totalDegree_mul ..).trans ?_
      refine le_trans (add_le_add ?_ (totalDegree_disp _ k))
        ((totalDegree_hasse_quot hk hq).trans hr)
      exact (totalDegree_mul ..).trans (by simpa using totalDegree_ordinary (s := s) q)
  · refine DisplacementEncoded.of_matches_zero fun c hc => ?_
    refine c.trans (c.mul (c.refl _) (hc k hk')) ?_
    rw [mul_zero]; exact c.refl _
theorem displacementEncoded_residual [Fact p.Prime] [Fintype σ]
    {M E : ℝ} {a : MvPolynomial σ K} {R : WP σ s K}
    (hM : Deg (wt p) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (ht : a.totalDegree + M ≤ (td : ℝ))
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ L →
      h ∣ hasse k (h * a * q)) :
    DisplacementEncoded p L h wd td (C (aeval (basePow p s) (h * a) * R)) := by
  rw [R.as_sum, Finset.mul_sum, map_sum]
  refine DisplacementEncoded.sum fun m hm => ?_
  have wn (i : σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i : σ) (j : Fin s) (hj : j ≠ 0) :
      wt p (i, j) ≤ energy p (i, j) := by
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k, r, hr, hk, heq⟩ := factor_base (P := p ^ (s-1))
    (pow_pos (Fact.out : p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we m (coeff m R)
  rw [heq]
  change DisplacementEncoded _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul, mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine displacementEncoded_term (Deg.monomial ?_) hw ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk' : (k.degree : ℝ) ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    have ht' : (a.totalDegree : ℝ) + k.degree ≤ td := (add_le_add le_rfl hk').trans ht
    exact (totalDegree_mul ..).trans
      ((add_le_add le_rfl (totalDegree_monomial_le ..)).trans (by exact_mod_cast ht'))
  · simpa only [← mul_assoc] using hdiv (monomial k 1)
theorem displacementEncoded_prod [Fact p.Prime] [Fintype σ] {τ : Type*} [Fintype τ]
    {g : τ → MvPolynomial σ K} {b n : τ → ℕ} {R : WP σ s K}
    {M E : ℝ}
    (hg : ∀ e, (g e).totalDegree ≤ n e)
    (hM : Deg (wt p) ((M - ∑ e, (b e : ℝ) * n e) * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd) :
    let b' (e : τ) := b e - L
    let H : ℕ := ∑ e, b' e * n e
    DisplacementEncoded p L (∏ e, g e ^ b' e) wd ⌈M - H⌉₊
      (C ((∏ e, aeval (basePow p s) (g e) ^ b e) * R)) := by
  intro b' H
  let h := ∏ e, g e ^ b' e
  let a := ∏ e, g e ^ (b e - b' e)
  have hb (e : τ) : b' e ≤ b e := Nat.sub_le ..
  have ha : h * a = ∏ e, g e ^ b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.add_sub_cancel' (hb _)]
  have ht : H + a.totalDegree ≤ ∑ e, b e * n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul, Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine displacementEncoded_residual hM hE ?_ hw ?_
  · have ht' : (H : ℝ) + a.totalDegree ≤ ∑ e, (b e : ℝ) * n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk
public def rectCon [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ) :
    RingCon (Mixed σ s K) where
  r := Rect z d J
  iseqv := ⟨Rect.refl, Rect.symm, Rect.trans⟩
  add' := Rect.add
  mul' := Rect.mul
theorem DisplacementAgreement.rect [Fact p.Prime] [CharP K p] {d : ℝ} {J : ℕ}
    (h : DisplacementAgreement p (2 * J) Φ Φ') (hd : d < P p s * (J + 1)) (z : σ → W p s K) :
    Rect z d J (ordShift (center z) Φ) (ordShift (center z) Φ') := by
  refine h ((rectCon z d J).comap (ordShift (center z))) fun k hk => ?_
  rw [RingCon.comap_rel, map_zero]
  exact rect_displacement z hd hk
end OAI.NumberTheory.ABC.Split
end
end

-- === MOD 85: OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate.ProductJet ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s] {σ α τ : Type}
private theorem aeval_basePow (g : MvPolynomial σ (W p s (ZMod p))) :
    aeval (basePow p s) (map W.base g) =
      W.base (expandW g) ^ (p ^ (s - 1)) := by
  rw [base_expandW]
  generalize map W.base g = h
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_eq, rename_C, ← map_pow, ZMod.pow_card_pow]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_pow_char_pow]
  | mul_X a i ha => rw [map_mul, map_mul, ha, rename_X, mul_pow, aeval_X]; rfl
variable [Fintype σ] [Fintype τ]
theorem mix {m : τ → α → ℕ} {f : WP α s (ZMod p)} {g : τ → MvPolynomial σ (W p s (ZMod p))}
    {A : α → MvPolynomial σ (W p s (ZMod p))} {quota t : τ → ℕ} {pen ρ : ℝ} {T k : ℕ}
    (hT : Fintype.card σ ≤ T) (hρ : ρ ≤ 1) (hp : 0 ≤ pen)
    (hcost : ∀ j, ∑ e, m e j * t e ≤ k)
    (hA : ∀ j, Deg 1 k (A j)) (hg : ∀ e, Deg 1 (t e) (g e)) :
    let D := T * (p : ℝ) ^ (s - 1)
    let J := ⌊ρ * T⌋₊
    let quota' e := quota e - 2 * J
    Deg (wt p) D f →
    (∀ e, 0 < quota e →
      Detects p f (m e) pen (quota e * (p : ℝ) ^ (s - 1) + pen * (ρ * D))) →
    ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((s + 2) * D) B ∧
      B.totalDegree ≤ k * T - ∑ e, quota' e * t e ∧
      ∀ z : σ → (W p s (ZMod p)), (∀ j, eval z (A j) = ∏ e, eval z (g e) ^ m e j) →
        Rect z (ρ * D) J (ordShift (W.base ∘ z)
          (ordinary (∏ e, map W.base (g e) ^ quota' e) * B))
          (C (waeval (fun j => expandW (A j)) f)) := by
  intro D J quota' hf h
  have pp : 0 < P p s := P_pos
  have hd : ρ * D < P p s * (J + 1) := by
    unfold D
    rw [← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) pp
  have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  let b e := p ^ (s - 1) * quota e
  have hb : ∀ e, 0 < b e → Detects p f (m e) pen (b e + pen * (ρ * D)) := by
    intro e he
    rw [show b e = quota e * p ^ (s - 1) from mul_comm .., Nat.cast_mul, Nat.cast_pow]
    exact h e (Nat.pos_of_mul_pos_left he)
  obtain ⟨ψ, hw, he, hjet⟩ := residual hf hp hb (Nat.cast_nonneg k)
    (fun j => by exact_mod_cast hcost j) hA hg
  have hw' : Deg (wt p) (((k : ℝ) * T - ∑ e, (quota e : ℝ) * t e) * P p s) ψ := by
    rw [sub_mul, mul_assoc, mul_comm (∑ e, _) (P p s), Finset.mul_sum]
    simpa only [b, D, P, Nat.cast_mul, Nat.cast_pow, mul_assoc] using hw
  have hwd : ((s : ℝ) - 1) * D + Fintype.card σ * P p s + P p s * ((2 * J : ℕ) : ℝ) ≤
      (s + 2) * D := by
    push_cast
    calc
      _ ≤ ((s : ℝ) - 1) * D + T * P p s + P p s * (2 * T) := by gcongr
      _ = _ := by unfold D P; ring
  obtain ⟨B, hB, ht, heq⟩ := displacementEncoded_prod
    (fun e => (deg_one_nat_iff _).mp ((hg e).map W.base)) hw' he hwd
  refine ⟨B, hB, ht.trans ?_, fun z hz => ?_⟩
  · rw [Nat.ceil_le, sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
  · have hz0 : W.base ∘ z = center z := by
      funext j; exact (ZMod.pow_card_pow _).symm
    rw [hz0]
    refine (heq.rect hd z).trans ?_
    simp only [ordShift_C, aeval_basePow, ← pow_mul]
    exact Rect.C (hjet z hz).symm
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
end
end

-- === MOD 86: OAI.NumberTheory.ABC.Split.Pairing ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction
section
variable {σ τ A : Type*} [Finite σ] [Fintype τ] [CommSemiring A]
theorem pairing_coeff {L : τ → ℕ} (z : σ → A) (R B : τ → MvPolynomial σ A)
    (hB : ∀ t, (B t).totalDegree ≤ L t)
    (J : σ →₀ ℕ)
    (S : (Σ t, Mon σ (L t)) → A)
    (hS : ∀ t I, S ⟨t, I⟩ = (R t * MvPolynomial.translate z (monomial I.val 1)).coeff J) :
    ∑ r : Σ t, Mon σ (L t), (B r.1).coeff r.2.val * S r =
      (∑ t, R t * MvPolynomial.translate z (B t)).coeff J := by
  rw [Fintype.sum_sigma, coeff_sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← fromCoeffs_coeffVec (hB t), fromCoeffs_apply, map_sum,
    Finset.mul_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hS, ← coeff_C_mul_apply, mul_left_comm, ← translate_C z, ← map_mul,
    C_mul_monomial, mul_one]
  rfl
end
variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {J : ℕ} {d : ℝ}
public def Normalizes (z : σ → W p s K) (d : ℝ) (J : ℕ) (x : σ → K) (Ω : Mixed σ s K) : Prop :=
  ∀ m : Mon σ J, ∃ V : Mixed σ s K,
    WittDeg p d V ∧ V.totalDegree ≤ J ∧
    Rect z d J (Ω * ordShift x V) (monomial m.val 1)
theorem normalizes_witt {z : σ → W p s K} {Φ A : WP σ s K}
    (hdeg : Deg (wt p) d A) (hinv : Jet z d (Φ * A) 1) (x : σ → K) :
    Normalizes z d J x (C Φ) := by
  intro m
  refine ⟨C A * ordinary (translate (-x) (monomial m.val 1)), ?_, ?_, ?_⟩
  · exact ((WittDeg.C hdeg).mul (.ordinary _)).mono (add_zero d).le
  · refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_ordinary _).trans ((totalDegree_translate_le ..).trans
      ((totalDegree_monomial_le ..).trans m.le))
  · rw [map_mul, ordShift_C, ← mul_assoc, ← map_mul, ← ordinary_translate,
      MvPolynomial.translate_translate, add_neg_cancel, MvPolynomial.translate_zero, AlgHom.id_apply,
      ordinary_monomial, map_one]
    refine ((Rect.C hinv).mul_right _).trans ?_
    rw [map_one, one_mul]; exact fun _ _ => by rw [Jet, sub_self, map_zero]; intro _ h; exfalso; exact absurd h (by simp)
variable {ι Alt τ : Type*} [Finite σ] [DecidableEq σ] [Fintype τ]
theorem hasCert_pairing
    {L : τ → ℕ} {z : ι → σ → W p s K} {D bound : ℝ}
    {probe : ι → Alt → Matrix (Σ t, Mon σ (L t)) (Mon σ J) K}
    {first : Alt} {target : ι}
    (x : ι → σ → K)
    (R : ι → Alt → τ → Mixed σ s K)
    (B : τ → Mixed σ s K)
    (Ω : ι → Mixed σ s K)
    (hprobe : ∀ i ℓ t I m, C (probe i ℓ ⟨t, I⟩ m) =
      (R i ℓ t * ordShift (x i) (monomial I.val 1)).coeff m.val)
    (hW : ∀ t, WittDeg p D (B t))
    (hL : ∀ t, (B t).totalDegree + J ≤ L t)
    (hΩ : ∀ i ℓ, Rect (z i) d J (∑ t, R i ℓ t * ordShift (x i) (B t)) (Ω i))
    (hn : Normalizes (z target) d J (x target) (Ω target))
    (hbound : D + d ≤ bound) :
    HasCert z probe first target bound d := by
  choose V hw hl hv using hn
  let G : Matrix (Mon σ J) (Σ t, Mon σ (L t)) (WP σ s K) :=
    .of fun m r => (B r.1 * V m).coeff r.2.val
  have product (i : ι) (ℓ : Alt) (m k : Mon σ J) :
      Jet (z i) d
        ((G * (probe i ℓ).map (C (σ := σ × Fin s))) m k)
        ((Ω i * ordShift (x i) (V m)).coeff k.val) := by
    have hb (t : τ) : (B t * V m).totalDegree ≤ L t :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left (hl m) _).trans (hL t))
    have he := pairing_coeff (C ∘ x i) (R i ℓ) (fun t => B t * V m) hb k.val
      (fun r => C (probe i ℓ r k)) (fun t I => hprobe i ℓ t I k)
    simp only [map_mul, ← mul_assoc, ← Finset.sum_mul] at he
    exact (Jet.of_eq he).trans ((hΩ i ℓ).mul_right _ k.val k.le)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact fun m r => (((hW r.1).mul (hw m)) r.2.val).mono hbound
  · exact fun i ℓ m k => (product i first m k).trans (product i ℓ m k).symm
  · intro m k
    refine (product target first m k).trans ?_
    simpa only [Matrix.one_apply, coeff_monomial_apply, Mon.val_injective.eq_iff]
      using hv m k.val k.le
end OAI.NumberTheory.ABC.Split
end
end

-- === MOD 87: OAI.NumberTheory.ABC.Witt.JetInverse ===
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
theorem exists_jet_rep (z : σ → W p s R) (d : ℝ) (f : WP σ s R) :
    ∃ g, Deg (wt p) d g ∧ Jet z d g f := by
  let P := fun m : σ × Fin s →₀ ℕ => Finsupp.weight (wt p) m ≤ d
  refine ⟨shift (-z) (keep P (shift z f)), Deg.shift (onSupp_keep P _) _, ?_⟩
  classical
  refine Jet.iff_coeff.mpr fun m hm => ?_
  rw [shift_shift_neg, coeff_keep, if_pos (show P m from hm)]
variable {z : σ → W p s R} {d : ℝ} {f : WP σ s R}
theorem jet_pow_zero (hf : waeval z f = 0) {n : ℕ} (hn : d < n) :
    Jet z d (f ^ n) 0 := by
  rw [Jet, sub_zero, map_pow]
  have hl : Low (wt p) 1 (shift z f) := by
    intro m hm
    have hm' : m.degree ≠ 0 := fun h => mem_support_iff.mp hm
      (by rw [m.degree_eq_zero_iff.mp h, ← constantCoeff_eq, constantCoeff_shift, hf])
    refine le_trans ?_ (weight_mono (w := 1) (one_le_wt p) m)
    rw [weight_one, Nat.one_le_cast]
    exact Nat.pos_of_ne_zero hm'
  exact (hl.pow n).high (by simpa using hn)
theorem exists_jet_inverse (hf : IsUnit (waeval z f)) (d : ℝ) :
    ∃ g, Deg (wt p) d g ∧ Jet z d (f * g) 1 := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hf
  obtain ⟨n, hn⟩ := exists_nat_gt d
  let r := 1 - f * C a
  have hr : waeval z r = 0 := by simp [r, ha]
  obtain ⟨g, hdeg, hg⟩ := exists_jet_rep z d
    (C a * ∑ i ∈ Finset.range n, r ^ i)
  refine ⟨g, hdeg, (hg.mul_left f).trans ?_⟩
  rw [← mul_assoc, show f * C a = 1 - r by rw [sub_sub_cancel], mul_neg_geom_sum]
  simpa only [sub_zero] using (Jet.refl 1).sub (jet_pow_zero hr hn)
end OAI.NumberTheory.ABC.Witt
end

-- === MOD 88: OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.PolynomialCertificate ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial JetCount
open scoped Matrix
variable {α β γ τ σ ι : Type} [Fintype α]
variable {p s : ℕ} [Fact p.Prime]
private def act (L : Matrix α α (W p s (ZMod p))) (Y : α → MvPolynomial σ (W p s (ZMod p))) :
    α → MvPolynomial σ (W p s (ZMod p)) :=
  L.map C *ᵥ Y
private theorem eval_act (L : Matrix α α (W p s (ZMod p))) (Y : α → MvPolynomial σ (W p s (ZMod p))) (z : σ → (W p s (ZMod p))) :
    eval z ∘ act L Y = L *ᵥ (eval z ∘ Y) := by
  ext1
  simp [act, Matrix.mulVec, dotProduct]
private theorem deg_act (L : Matrix α α (W p s (ZMod p))) {k : ℝ} {Y : α → MvPolynomial σ (W p s (ZMod p))}
    (h : ∀ j, Deg 1 k (Y j)) (j : α) :
    Deg 1 k (act L Y j) :=
  Deg.sum fun i _ => (h i).C_mul _
private theorem common [DecidableEq α] (L : (Matrix α α (W p s (ZMod p)))ˣ)
    (Y : α → MvPolynomial σ (W p s (ZMod p))) (f : WP α s (ZMod p)) :
    waeval (expandW ∘ act (↑L⁻¹) Y) (pull L.val f) = waeval (expandW ∘ Y) f := by
  let g := W.map (p := p) (s := s) (algebraMap (ZMod p) (WP σ s (ZMod p)))
  have h : expandW ∘ act (↑L⁻¹) Y = (L⁻¹).val.map g *ᵥ (expandW ∘ Y) := by
    ext1
    simp [act, Matrix.mulVec, dotProduct, g]
  rw [waeval_pull, h, Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one,
    Matrix.one_mulVec]
  · exact map_zero _
  · exact map_one _
variable {idx : β → α → γ} [Fintype τ] {E k T : ℕ} (F : ProbePlan idx τ σ E k)
variable [DecidableEq α] [NeZero s]
variable {ρ : ℝ} {M : β → (Matrix α α (W p s (ZMod p)))ˣ} {f : WP α s (ZMod p)}
omit [DecidableEq α] [Fintype α] in
private theorem degree_a (j : γ) : Deg 1 k (F.a j) :=
  (Deg.prod fun e _ => ((deg_one_nat_iff _).mpr (F.deg e)).pow _).mono
    (by exact_mod_cast F.budget j)
private theorem detection
    (hf : IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f)
    (b : β) (e : τ) (hq : 0 < F.quota T b e) :
    PolynomialCertificate.Detects p (pull (M b).val f) (F.mult e ∘ idx b) (E + s)
      (F.quota T b e * (p : ℝ) ^ (s - 1) + (E + s) * (ρ * (T * (p : ℝ) ^ (s - 1)))) := by
  intro v w hw G Y Δ hG hΔ
  refine (hf.order b _ (fun _ => F.mult_le ..) hw G Y Δ hG hΔ).mono ?_
  conv_rhs => rw [add_mul, mul_assoc ((E : ℝ) + s)]
  refine add_le_add ?_ le_rfl
  rw [← mul_assoc, mul_comm _ (T : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Nat.floor_le (Nat.pos_of_floor_pos hq).le
variable [Fintype σ] [Nonempty α]
private theorem representatives
    (hf : IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f)
    (hT : Fintype.card σ ≤ T) (hρ : ρ ≤ 1)
    {Y : α → MvPolynomial σ (W p s (ZMod p))} (hY : ∀ j, Deg 1 k (Y j)) (b : β) :
    let D := T * (p : ℝ) ^ (s - 1)
    let J := ⌊ρ * T⌋₊
    ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((s + 2) * D) B ∧
      B.totalDegree + J ≤ F.L T J b ∧
      ∀ z : σ → (W p s (ZMod p)), (M b).val *ᵥ (F.val z ∘ idx b) = eval z ∘ Y →
        Rect z (ρ * D) J (ordShift (W.base ∘ z)
          (ordinary (map (Int.castRingHom _) (F.h T J b)) * B))
          (C (waeval (expandW ∘ Y) f)) := by
  intro D J
  let A := act ((M b)⁻¹).val Y
  have hA : ∀ j, Deg 1 k (A j) := deg_act _ hY
  let g e := map (Int.castRingHom (W p s (ZMod p))) (F.g e)
  have hg : ∀ e, Deg 1 (F.len e) (g e) :=
    fun e => ((deg_one_nat_iff _).mpr (F.deg e)).map _
  obtain ⟨B, hw, ht, hz⟩ := PolynomialCertificate.mix (m := fun e j => F.mult e (idx b j))
    hT hρ (by positivity : 0 ≤ (E : ℝ) + s)
    (fun j => F.budget _) hA hg (deg_pull _ hf.deg) (F.detection hf b)
  refine ⟨B, hw, ?_, fun z hzY => ?_⟩
  · have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
    change B.totalDegree ≤ k * T - F.degH T J b at ht
    unfold L
    rw [add_mul, one_mul, add_comm (k * T), Nat.add_sub_assoc (F.degH_le ..), add_comm T]
    exact add_le_add ht hJ
  · have ha : eval z ∘ A = F.val z ∘ idx b := by
      rw [eval_act, ← hzY, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    have harg (j : α) : eval z (A j) = ∏ e, eval z (g e) ^ F.mult e (idx b j) := by
      rw [show eval z (A j) = _ from congrFun ha j, Function.comp_apply, val, a]
      simp [g, eval_map]
      rfl
    have hgg (e : τ) : map W.base (g e) = map (Int.castRingHom _) (F.g e) := by
      unfold g
      rw [map_map, show W.base.comp (Int.castRingHom (W p s (ZMod p))) = Int.castRingHom (ZMod p)
        from Subsingleton.elim ..]
    rw [← common (M b)]
    rw [h, map_prod]
    simp only [map_pow, ← hgg]
    exact hz z harg
variable [DecidableEq σ] [Fintype β] [DecidableEq β]
theorem certificate {R : Type} [CommRing R] {red : R →+* (W p s (ZMod p))}
    {z : ι → σ → R} {x : ι → α → (W p s (ZMod p))} {first : β} {target : ι}
    {P : MvPolynomial α (ZMod p)} {T₀ : ℕ} {degree radius : ℝ}
    (hT : Fintype.card σ ≤ T) (hρ : ρ ≤ 1) (hdvd : T₀ ∣ T)
    (hP : Avoids E T₀ M ρ P)
    (hrel : ∀ i b, (M b).val *ᵥ (fun j => red (F.val (z i) (idx b j))) = x i)
    (hx : eval (W.base ∘ x target) P ≠ 0)
    (hd : (s + 3) * (T * (p : ℝ) ^ (s - 1)) ≤ degree)
    (hr : radius ≤ ρ * (T * (p : ℝ) ^ (s - 1))) :
    OAI.NumberTheory.ABC.HasCert (fun i j => red (z i j))
      (fun i b => (F.S T ⌊ρ * T⌋₊ (z i) b).map (W.base.comp red))
      first target degree radius := by
  let D := T * (p : ℝ) ^ (s - 1)
  let J := ⌊ρ * T⌋₊
  let z' i := red ∘ z i
  let c i := W.base ∘ z' i
  obtain ⟨f, hf, ht⟩ := hP _ hx T hdvd
  have hrel' i b : (M b).val *ᵥ (F.val (z' i) ∘ idx b) = x i := by
    rw [show F.val (z' i) ∘ idx b =
      (fun j => red (F.val (z i) (idx b j))) from funext fun _ => F.val_map red _ _]
    exact hrel i b
  let Y := act (M first).val (fun j => map (Int.castRingHom _) (F.a (idx first j)))
  have hY : ∀ j, Deg 1 k (Y j) :=
    deg_act _ (fun j => (F.degree_a _).map _)
  have hY' i : eval (z' i) ∘ Y = x i := by
    rw [eval_act, ← hrel' i first]
    congr 1
    funext j
    simp only [Function.comp_apply, eval_map, val]
    rfl
  let Φ := waeval (expandW ∘ Y) f
  have hΦ : waeval (z' target) Φ ≠ 0 := by
    unfold Φ
    rw [algHom_waeval]
    simp_rw [Function.comp_apply, map_waeval_expandW_self]
    rw [← hY' target] at ht
    exact ht
  choose B hB hL he using F.representatives hf hT hρ hY
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) radius
  let H b : Mixed σ s (ZMod p) := ordinary (map (Int.castRingHom _) (F.h T J b))
  refine hasCert_pairing c (fun i b t => if t = b then ordShift (c i) (H b) else 0)
    B (fun _ => C Φ) ?_ hB hL ?_ (normalizes_witt ha hinv _) ?_
  · intro i b t m n
    rw [F.S_map, F.S_apply]
    split
    · rw [← coeff_ordinary, ordinary_translate, map_mul ordinary,
        ordinary_monomial, map_one, map_mul]
      rfl
    · rw [map_zero, zero_mul, coeff_zero_apply]
  · intro i b
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    have := he b (z' i) ((hrel' i b).trans (hY' i).symm)
    exact fun m hm => (this m hm).mono hr
  · apply le_trans _ hd
    calc
      _ ≤ (s + 2) * D + 1 * D := add_le_add le_rfl
        (hr.trans (mul_le_mul_of_nonneg_right hρ (by positivity)))
      _ = _ := by unfold D; ring
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

-- === MOD 89: OAI.NumberTheory.Transcendence.Torsion.ZHat ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
public instance zhatFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
public abbrev ZHat := ∀ p : Nat.Primes, ℤ_[p.val]
public abbrev QZ := AddCircle (1 : ℚ)
namespace ZHat
open Function Topology Filter
public def proj (p : Nat.Primes) : ZHat →+* ℤ_[p.val] :=
  Pi.evalRingHom _ _
@[simp]  lemma proj_apply (p : Nat.Primes) (x : ZHat) : proj p x = x p := rfl
lemma continuous_proj (p : Nat.Primes) : Continuous (proj p) :=
  continuous_apply p
lemma surjective_proj (p : Nat.Primes) : Surjective (proj p) := by
  classical
  exact fun x => ⟨Pi.single p x, by simp⟩
lemma dvd_iff {x y : ZHat} : x ∣ y ↔ ∀ p, x p ∣ y p := by
  refine ⟨fun h p => map_dvd (proj p) h, fun h => ?_⟩
  choose z hz using h
  exact ⟨z, funext hz⟩
lemma prime_pow_dvd (p : Nat.Primes) (k : ℕ) {x : ZHat} :
    (p.val : ZHat) ^ k ∣ x ↔ (p.val : ℤ_[p.val]) ^ k ∣ x p := by
  simp only [dvd_iff, Pi.pow_apply, Pi.natCast_apply]
  refine ⟨fun h => h p, fun h q => ?_⟩
  rcases eq_or_ne q p with (rfl | hp)
  · exact h
  · have hunit : IsUnit (p.val : ℤ_[q.val]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_primes q.2 p.2]
      exact fun e => hp (Subtype.ext e)
    exact (hunit.pow k).dvd
public instance : CharZero ZHat := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  constructor
  intro m n h
  simpa using congrArg (proj p) h
lemma exists_mod (m : ℕ) (h : m ≠ 0) :
    ∃ f : ZHat →+* ZMod m, ∀ x, f x = 0 → (m : ZHat) ∣ x := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    change ∃ f : ZHat →+* ZMod (q.val ^ k), _
    refine ⟨(PadicInt.toZModPow k).comp (proj q), fun x hx => ?_⟩
    rw [Nat.cast_pow, prime_pow_dvd q]
    rwa [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨f, hf⟩ := ia (by omega)
    obtain ⟨g, hg⟩ := ib (by omega)
    let e := (ZMod.chineseRemainder hc).symm
    refine ⟨e.toRingHom.comp (f.prod g), fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (e.map_eq_zero_iff.mp hx)
    have hab : IsCoprime (a : ZHat) (b : ZHat) := by
      simpa using hc.isCoprime.map (Int.castRingHom ZHat)
    rw [Nat.cast_mul]
    exact hab.mul_dvd (hf x h₁) (hg x h₂)
public def mod (m : ℕ) [NeZero m] : ZHat →+* ZMod m :=
  (exists_mod m (NeZero.ne _)).choose
section Mod
variable (m : ℕ) [NeZero m]
lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp
lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]
lemma dvd_sub_mod_val (x : ZHat) : (m : ZHat) ∣ x - (mod m x).val := by
  rw [← mod_eq]
  simp
lemma ker_mod : RingHom.ker (mod m) = Ideal.span {(m : ZHat)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, mod_eq_zero]
lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _
lemma eq_mod (f : ZHat →+* ZMod m) : f = mod m := by
  ext x
  simpa [sub_eq_zero] using map_dvd f (dvd_sub_mod_val m x)
lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod
lemma cast_mod {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : ZHat) :
    (mod n x).cast = mod m x := by
  exact DFunLike.congr_fun (eq_mod _ ((ZMod.castHom h (ZMod m)).comp (mod n))) _
lemma mod_eq_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) {x y : ZHat}
    (e : mod n x = mod n y) : mod m x = mod m y := by
  rw [← cast_mod h x, ← cast_mod h y, e]
lemma mod_prime_pow (p : Nat.Primes) (k : ℕ) (x : ZHat) :
    mod (p.val ^ k) x = PadicInt.toZModPow k (x p) :=
  DFunLike.congr_fun (eq_mod _ ((PadicInt.toZModPow k).comp (proj p))).symm _
lemma mod_prime (p : Nat.Primes) (x : ZHat) :
    mod p.val x = PadicInt.toZMod (x p) :=
  DFunLike.congr_fun (eq_mod _ (PadicInt.toZMod.comp (proj p))).symm _
lemma eq_of_mod {x y : ZHat} (h : ∀ m : ℕ, [NeZero m] → mod m x = mod m y) :
    x = y := by
  funext p
  refine PadicInt.ext_of_toZModPow.mp (fun k => ?_)
  rw [← mod_prime_pow, ← mod_prime_pow, h]
lemma exists_all_pnat {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : ℕ+ → Set X) (hc : ∀ m, IsClosed (s m)) (hne : ∀ m, (s m).Nonempty)
    (hd : ∀ (m n : ℕ+), m.val ∣ n.val → s n ⊆ s m) :
    ∃ x, ∀ m, x ∈ s m := by
  simp only [← Set.mem_iInter]
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s ?_ hne
    (fun m => (hc m).isCompact) hc
  intro m n
  exact ⟨m*n, hd _ _ (dvd_mul_right m.val n.val), hd _ _ (dvd_mul_left n.val m.val)⟩
lemma exists_of_compatible (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) :
    ∃ x, ∀ m : ℕ+, mod m x = f m := by
  apply exists_all_pnat (fun m => {x | mod m x = f m}) (fun m =>
    isClosed_eq (continuous_mod _) continuous_const) (fun m => surjective_mod _ _)
  intro m n d x hx
  change mod m x = f m
  rw [← cast_mod d, show mod n x = f n from hx, h _ _ d]
public def lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) : ZHat :=
  (exists_of_compatible f h).choose
@[simp]
lemma mod_lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m)
    (m : ℕ+) : mod m (lift f h) = f m :=
  (exists_of_compatible f h).choose_spec m
lemma hasBasis_mod (x : ZHat) :
    (𝓝 x).HasBasis (fun _ : ℕ+ => True) (fun m => {y | mod m y = mod m x}) := by
  constructor
  intro s
  simp only [true_and]
  constructor
  · intro hs
    obtain ⟨u, hus, hu, hx⟩ := mem_nhds_iff.mp hs
    by_contra! h
    let t (m : ℕ+) := {y | mod m y = mod m x} ∩ uᶜ
    have hc m : IsClosed (t m) :=
      (isClosed_eq (continuous_mod _) continuous_const).inter hu.isClosed_compl
    have hn m : (t m).Nonempty := by
      obtain ⟨y, h₁, h₂⟩ := Set.not_subset.mp (h m)
      exact ⟨y, h₁, fun hy => h₂ (hus hy)⟩
    obtain ⟨y, hy⟩ := exists_all_pnat t hc hn
      (fun _ _ d _ hz => ⟨mod_eq_of_dvd d hz.1, hz.2⟩)
    have he : y = x := eq_of_mod (fun m _ => (hy ⟨m, NeZero.pos _⟩).1)
    subst y
    exact (hy 1).2 hx
  · rintro ⟨m, hm⟩
    exact mem_of_superset ((continuous_mod (m:ℕ)).continuousAt
      (show {mod m x} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)) hm
lemma tendsto_iff {X : Type*} {l : Filter X} {f : X → ZHat} {x : ZHat} :
    Tendsto f l (𝓝 x) ↔ ∀ m : ℕ+, ∀ᶠ i in l, mod m (f i) = mod m x := by
  simp only [(hasBasis_mod x).tendsto_right_iff, true_implies, Set.mem_ofPred_eq]
lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ZHat} :
    Continuous f ↔ ∀ m : ℕ+, Continuous (mod m ∘ f) := by
  refine ⟨fun h m => (continuous_mod _).comp h, fun h => ?_⟩
  exact continuous_iff_continuousAt.mpr (fun x => tendsto_iff.mpr (fun m =>
    (h m).continuousAt (show {mod m (f x)} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)))
lemma denseRange_natCast : DenseRange (Nat.cast : ℕ → ZHat) := by
  intro x
  refine mem_closure_iff_nhds.mpr (fun t ht => ?_)
  obtain ⟨m, _, hm⟩ := (hasBasis_mod x).mem_iff.mp ht
  exact ⟨(mod m x).val, hm (by simp), (mod m x).val, rfl⟩
lemma denseRange_intCast : DenseRange (Int.cast : ℤ → ZHat) := by
  intro x
  refine closure_mono ?_ (denseRange_natCast x)
  rintro _ ⟨n, rfl⟩
  exact ⟨(n:ℤ), by simp⟩
end ZHat
end OAI.NumberTheory.Transcendence
end
end

-- === MOD 90: OAI.NumberTheory.Transcendence.Shared.PadicSpread ===
section
namespace OAI.NumberTheory.Transcendence
open Filter
universe u v
theorem primes_tendsto : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Subtype.val_injective.tendsto_cofinite
theorem primes_eventually_coprime {n : ℕ} (h : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, Nat.Coprime p.val n := by
  filter_upwards [primes_tendsto.eventually (eventually_gt_atTop n)] with p hp
  exact p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) hp)
theorem primes_eventually_isCoprime {z : ℤ} (h : z ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, IsCoprime z (p.val : ℤ) := by
  filter_upwards [primes_eventually_coprime (Int.natAbs_ne_zero.mpr h)] with p hp
  simpa [Int.isCoprime_iff_nat_coprime] using hp.symm
theorem norm_le_one_of_integral {F : Type*} [NormedField F] [IsUltrametricDist F]
    [a : Algebra ℤ F] {x : F} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by
  cases Subsingleton.elim a (Ring.toIntAlgebra F)
  exact (Valuation.integer.integers NormedField.valuation).isIntegral_iff_v_le_one.mp hx.tower_top
section
variable {K : Type v} [Field K] [Algebra ℚ K] {x : K}
theorem primes_eventually_norm_le_one (hx : IsAlgebraic ℚ x) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (F : Type u) [NormedField F] [NormedAlgebra ℚ_[p.val] F] [IsUltrametricDist F],
      ∀ σ : K →+* F, ‖σ x‖ ≤ 1 := by
  obtain ⟨z, hz, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr hx).exists_integral_multiple
  filter_upwards [primes_eventually_isCoprime hz] with p hp F _ _ _ σ
  have h : ‖σ (z • x)‖ ≤ 1 := norm_le_one_of_integral (hi.map σ.toIntAlgHom)
  rwa [map_zsmul, zsmul_eq_mul, norm_mul, ← map_intCast (algebraMap ℚ_[p.val] F),
    norm_algebraMap, Padic.norm_intCast_eq_one_iff.mpr hp, norm_one, mul_one, one_mul] at h
theorem primes_eventually_norm_eq_one (hx : IsAlgebraic ℚ x) (hne : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (F : Type u) [NormedField F] [NormedAlgebra ℚ_[p.val] F] [IsUltrametricDist F],
      ∀ σ : K →+* F, ‖σ x‖ = 1 := by
  filter_upwards [primes_eventually_norm_le_one.{u} hx,
    primes_eventually_norm_le_one.{u} hx.inv] with p hp hp' F _ _ _ σ
  specialize hp' F σ
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero σ).mpr hne))] at hp'
  exact le_antisymm (hp F σ) hp'
theorem primes_eventually_padic_le_one (hx : IsAlgebraic ℚ x) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ σ : K →+* ℚ_[p.val], ‖σ x‖ ≤ 1 :=
  (primes_eventually_norm_le_one hx).mono fun _ hp => hp _
end
section
variable (R : Type*) [CommRing R] [a : Algebra ℤ R] [Algebra.FiniteType ℤ R]
theorem exists_numberField_specialization [CharZero R] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Nonempty (R →+* K) := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  let A := TensorProduct ℤ ℚ R
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hi : Function.Injective (Algebra.TensorProduct.includeLeft : ℚ →ₐ[ℤ] A) :=
    Algebra.TensorProduct.includeLeft_injective Int.cast_injective
  have : Nontrivial A := hi.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have : Module.Finite ℚ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ m)
  have : NumberField (A ⧸ m) := NumberField.of_module_finite ℚ (A ⧸ m)
  let f : A ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨f.fieldRange, NumberField.of_ringEquiv _ _ f.equivFieldRange.toRingEquiv, ⟨?_⟩⟩
  exact f.equivFieldRange.toAlgHom.toRingHom.comp
    ((Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom)
variable {R} {K : Type*} [Field K] [NumberField K]
theorem primes_eventually_maps_integral (f : R →+* K) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ σ : K →+* ℚ_[p.val], ∀ x, ‖σ (f x)‖ ≤ 1 := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  have : ∀ᶠ p : Nat.Primes in cofinite, ∀ x ∈ s, ∀ σ : K →+* ℚ_[p.val], ‖σ (f x)‖ ≤ 1 :=
    (eventually_all_finset s).mpr fun x _ =>
      primes_eventually_padic_le_one (Algebra.IsAlgebraic.isAlgebraic (f x))
  filter_upwards [this] with p hp σ x
  let S : Subring R := (PadicInt.subring p.val).comap (σ.comp f)
  let S' : Subalgebra ℤ R := { S with algebraMap_mem' := intCast_mem S }
  have : Algebra.adjoin ℤ (s : Set R) ≤ S' := Algebra.adjoin_le (fun x hx => hp x hx σ)
  rw [hs] at this
  exact this (Algebra.mem_top (x := x))
variable (R) in
theorem exists_padic_specialization [CharZero R] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : Nat.Primes in cofinite, (K →+* ℚ_[p.val]) → Nonempty (R →+* ℤ_[p.val]) := by
  obtain ⟨K, hK, ⟨f⟩⟩ := exists_numberField_specialization R
  refine ⟨K, hK, ?_⟩
  filter_upwards [primes_eventually_maps_integral f] with p hp σ
  exact ⟨(σ.comp f).codRestrict (PadicInt.subring p.val) (hp σ)⟩
end
end OAI.NumberTheory.Transcendence
end

-- === MOD 91: OAI.NumberTheory.Transcendence.Exponential.Probe.Basic ===
section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
public structure Board where
  s : ℕ
  b : ℕ
  n : ℕ
  m : ℕ
  U : ℕ
  L : ℕ
  stride : ℕ
  ib : ℕ
  r : ℕ
  c : ℕ
  I : Option (Fin ib) → Type
  W : Type
  M : Type
  T : (i : Option (Fin ib)) → Fin L → Matrix W (I i) ℤ
  [nz_s : NeZero s]
  [nz_b : NeZero b]
  [nz_n : NeZero n]
  [nz_m : NeZero m]
  [nz_U : NeZero U]
  [nz_L : NeZero L]
  [nz_stride : NeZero stride]
  [nz_ib : NeZero ib]
  [nz_r : NeZero r]
  [nz_c : NeZero c]
  [finI : ∀ i, Fintype (I i)]
  [finW : Fintype W]
  [finM : Fintype M]
  [decI : ∀ i, DecidableEq (I i)]
  [decW : DecidableEq W]
  [decM : DecidableEq M]
  [neI : ∀ i, Nonempty (I i)]
namespace Board
public instance (B : Board) : NeZero B.s := B.nz_s
public instance (B : Board) : NeZero B.b := B.nz_b
public instance (B : Board) : NeZero B.n := B.nz_n
public instance (B : Board) : NeZero B.m := B.nz_m
public instance (B : Board) : NeZero B.U := B.nz_U
public instance (B : Board) : NeZero B.L := B.nz_L
public instance (B : Board) : NeZero B.stride := B.nz_stride
public instance (B : Board) : NeZero B.ib := B.nz_ib
public instance (B : Board) : NeZero B.r := B.nz_r
public instance (B : Board) : NeZero B.c := B.nz_c
public instance (B : Board) (i : Option (Fin B.ib)) : Fintype (B.I i) := B.finI i
public instance (B : Board) : Fintype B.W := B.finW
public instance (B : Board) : Fintype B.M := B.finM
public instance (B : Board) (i : Option (Fin B.ib)) : DecidableEq (B.I i) := B.decI i
public instance (B : Board) : DecidableEq B.W := B.decW
public instance (B : Board) : DecidableEq B.M := B.decM
public instance (B : Board) (i : Option (Fin B.ib)) : Nonempty (B.I i) := B.neI i
open scoped Matrix
variable (B : Board)
public abbrev Island := Option (Fin B.ib)
public abbrev Slot := Fin B.L
public abbrev Row := Fin B.r
public abbrev Col := Fin B.c
public abbrev Cell := B.Row × B.Col
public def pos (i : B.Island) (k : B.Slot) : ℕ :=
  k.val * B.stride + i.elim 0 (fun j => j.val + 1)
public abbrev Pad := (i : B.Island) → (B.M → ZMod B.n) → B.I i → ZMod B.n
public abbrev Label := (B.W → ZMod B.n) × (B.M → ZMod B.n)
public abbrev Sig := B.Cell → B.Label
public abbrev Arg (i : B.Island) := B.Cell → B.I i → Fin B.U
public abbrev Reads (i : B.Island) := B.Cell → B.I i → ZMod B.n
public abbrev Ia := B.Cell × B.I none
public abbrev Ib := (j : Fin B.ib) × B.Cell × B.I (some j)
public abbrev PayloadA := B.Ia → Fin B.m
public abbrev PayloadB := B.Ib → Fin B.m
public abbrev RailA := B.Ia → Fin B.U
public abbrev RailB := B.Ib → Fin B.U
public noncomputable def probe (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Label) :
    B.I i → ZMod B.n :=
  z.1 ᵥ* (B.T i k).map (fun a => (a : ZMod B.n)) + pad i z.2
public noncomputable def reads (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Sig) : B.Reads i :=
  fun x => B.probe pad i k (z x)
public def Reference (pad : B.Pad) : Prop :=
  ∃ t > 0, ∀ k : B.Slot, ∃ e : B.Sig ≃ ((i : B.Island) → B.Reads i) × Fin t,
    ∀ z i, (e z).1 i = B.reads pad i k z
theorem nonempty_ib : Nonempty B.Ib :=
  ⟨⟨0, Classical.choice inferInstance⟩⟩
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
end

-- === MOD 92: OAI.NumberTheory.Transcendence.Exponential.Probe.Packet ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe.Board
open scoped Matrix
variable (B : Board)
public def push {q : ℕ} (i : B.Island) (k : B.Slot) (v : B.W → ZMod q) : B.I i → ZMod q :=
  v ᵥ* (B.T i k).map (fun a => (a : ZMod q))
public def InF {q : ℕ} (F : Finset B.W) (k : B.Slot) (u : B.I none → ZMod q) : Prop :=
  ∃ v : B.W → ZMod q, (∀ w, w ∉ F → v w = 0) ∧ B.push none k v = u
public structure Packet (q : ℕ) (Γ : Type) [One Γ] where
  F : Finset B.W
  d : Γ → B.M → B.I none → ZMod q
  b : Γ → B.M → B.I none → ZMod q
  surj_A (k) (r : B.I none → ZMod q) : ∃ v, B.push none k v = r
  surj_B (k) (r : (i : Fin B.ib) → B.I (some i) → ZMod q) :
    ∃ v, ∀ i, B.push (some i) k v = r i
  zero_B (k) (v : B.W → ZMod q) : (∀ w, w ∉ F → v w = 0) → ∀ i, B.push (some i) k v = 0
  fill_A (k) (r : B.I none → ZMod q) :
    ∃ t : B.M → ZMod q, B.InF F k (r - ∑ x, t x • d 1 x)
  absorbed_A (k x) : B.InF F k (b 1 x)
public def Packet.Good {B : Board} {q : ℕ} {Γ : Type} [One Γ] (P : B.Packet q Γ)
    (σ : Γ) (x : B.M) : Prop :=
  ∃ a : ZMod q, ∀ k, B.InF P.F k (P.d σ x + a • P.b σ x)
public structure Model (C e d d' : ℕ) : Prop where
  e_pos : 0 < e
  e_le : e ≤ C
  d_le : d ≤ d'
  d_gap : (d' - d) * B.s ^ 100 ≤ d
  b_low : B.s ^ 100000000 ≤ B.b
  b_high : B.b ≤ B.s ^ C
  L_eq : B.L = B.s ^ 100000000
  stride_low : 10 ^ 1000 ≤ B.stride
  stride_high : B.stride ≤ B.b
  ib_eq : B.ib = 2 * e
  card_M : Nat.card B.M = d
  card_W : Nat.card B.W = (2 * e ^ 2 + e) * d'
  card_A : Nat.card (B.I none) = (e + 1) * d
  card_B (i) : Nat.card (B.I (some i)) = e * d
  width : Nat.card B.W ≤ B.b
  T_le (i k w j) : |(B.T i k w j : ℝ)| ≤ Real.exp B.b
end OAI.NumberTheory.Transcendence.Exponential.Probe.Board
end
end

-- === MOD 93: OAI.NumberTheory.Transcendence.Shared.LogCard ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
public def logCard (α : Type*) : ℝ := Real.log (Nat.card α)
variable (α β : Type*)
theorem logCard_nonneg : 0 ≤ logCard α := Real.log_natCast_nonneg _
theorem logCard_pos [Nontrivial α] [Finite α] : 0 < logCard α := by
  let := Fintype.ofFinite α
  apply Real.log_pos
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.one_lt_card
theorem exp_logCard [Nonempty α] [Finite α] : Real.exp (logCard α) = Nat.card α :=
  Real.exp_log (Nat.cast_pos.mpr Nat.card_pos)
theorem card_le_exp_logCard : (Nat.card α : ℝ) ≤ Real.exp (logCard α) := by
  rcases Nat.eq_zero_or_pos (Nat.card α) with h | h
  · rw [h, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · exact (Real.exp_log (Nat.cast_pos.mpr h)).symm.le
variable {α β}
theorem logCard_congr (e : α ≃ β) : logCard α = logCard β := by
  simp only [logCard, Nat.card_congr e]
theorem logCard_le_logCard (h : Nat.card α ≤ Nat.card β) : logCard α ≤ logCard β := by
  rcases Nat.eq_zero_or_pos (Nat.card α) with hz | hp
  · simp only [logCard, hz, Nat.cast_zero, Real.log_zero]
    exact logCard_nonneg β
  · exact Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h)
theorem logCard_le_of_injective [Finite β] {f : α → β} (hf : Function.Injective f) :
    logCard α ≤ logCard β :=
  logCard_le_logCard (Nat.card_le_card_of_injective _ hf)
theorem logCard_le_of_surjective [Finite α] {f : α → β} (hf : Function.Surjective f) :
    logCard β ≤ logCard α :=
  logCard_le_logCard (Nat.card_le_card_of_surjective _ hf)
theorem logCard_le_iff_le_exp [Nonempty α] [Finite α] {x : ℝ} :
    logCard α ≤ x ↔ (Nat.card α : ℝ) ≤ Real.exp x :=
  Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)
theorem le_logCard_iff_exp_le [Nonempty α] [Finite α] {x : ℝ} :
    x ≤ logCard α ↔ Real.exp x ≤ (Nat.card α : ℝ) :=
  Real.le_log_iff_exp_le (Nat.cast_pos.mpr Nat.card_pos)
theorem logCard_fin (n : ℕ) : logCard (Fin n) = Real.log n := by
  rw [logCard, Nat.card_fin]
theorem logCard_zmod (n : ℕ) : logCard (ZMod n) = Real.log n := by
  rw [logCard, Nat.card_zmod]
theorem logCard_punit : logCard PUnit = 0 := by simp [logCard]
theorem logCard_unit : logCard Unit = 0 := logCard_punit
variable (α β)
theorem logCard_prod [Nonempty α] [Finite α] [Nonempty β] [Finite β] :
    logCard (α × β) = logCard α + logCard β := by
  unfold logCard
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne'
theorem logCard_fun [Finite α] :
    logCard (α → β) = Nat.card α * logCard β := by
  rw [logCard, Nat.card_fun, Nat.cast_pow, Real.log_pow]
  rfl
theorem logCard_pi {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, Nonempty (A i)] [∀ i, Finite (A i)] :
    logCard ((i : ι) → A i) = ∑ i, logCard (A i) := by
  unfold logCard
  rw [Nat.card_pi, Nat.cast_prod]
  exact Real.log_prod fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'
theorem logCard_eq_log_fintype_card [Fintype α] :
    logCard α = Real.log (Fintype.card α) := by
  rw [logCard, Nat.card_eq_fintype_card]
end OAI.NumberTheory.Transcendence
end
end

-- === MOD 94: OAI.NumberTheory.Transcendence.Exponential.Braid.Mask ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
public abbrev Digs (n e : ℕ) := Fin e → ZMod n × ZMod n
theorem logCard_digs (n e : ℕ) [NeZero n] :
    logCard (Digs n e) = e * (2 * Real.log n) := by
  rw [logCard_fun, Nat.card_fin, logCard_prod, logCard_zmod, two_mul]
public structure Mask (n : ℕ) (I K : Type) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  e : ℕ
  f : ℕ
  c : I → C
  d : I → D
  E : I → Digs n e
  F : I → Digs n f
  μ : K → C → Digs n e
  ν : K → C → D → Digs n f
  inj : Function.Injective (fun i => (c i, d i, E i, F i))
public instance {n : ℕ} {I K : Type} (M : Mask n I K) : Fintype M.C := M.finC
public instance {n : ℕ} {I K : Type} (M : Mask n I K) : Fintype M.D := M.finD
public instance {n : ℕ} {I K : Type} (M : Mask n I K) : Nonempty M.C := M.neC
public instance {n : ℕ} {I K : Type} (M : Mask n I K) : Nonempty M.D := M.neD
namespace Mask
variable {n : ℕ} {I K : Type} (L : Mask n I K)
public def front (k : K) (i : I) : Digs n L.e × Digs n L.f :=
  (L.E i + L.μ k (L.c i), L.F i + L.ν k (L.c i) (L.d i))
public def back (i : I) : L.C × Digs n L.e :=
  (L.c i, L.E i)
public structure Valid (s : ℕ) (a N : ℝ) : Prop where
  padding : logCard L.C + logCard L.D + logCard (Digs n L.e) + logCard (Digs n L.f)
    ≤ logCard I + (s : ℝ) ^ (-30 : ℤ)
  budget : logCard (Digs n L.e) + logCard (Digs n L.f) ≤ a + N / (s : ℝ)^30
  saving : N / (s : ℝ)^2 ≤ logCard L.D
end Mask
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end

-- === MOD 95: OAI.NumberTheory.Transcendence.Exponential.Probe.Valid ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe.Board
variable (B : Board)
public def payloadA : ℝ := logCard B.PayloadA
public def payloadB : ℝ := logCard B.PayloadB
public def N : ℝ := B.payloadA + B.payloadB
public def Masked (pad : B.Pad) : Prop :=
  ∃ C : Braid.Mask B.n B.Sig B.Slot, C.Valid B.s B.payloadA B.N ∧
    (∀ k z z', C.front k z = C.front k z' →
      B.reads pad none k z = B.reads pad none k z') ∧
    (∀ i k z z', C.back z = C.back z' →
      B.reads pad (some i) k z = B.reads pad (some i) k z')
public structure Valid : Prop where
  s_low : 2 ≤ B.s
  b_low : B.s ^ 100000000 ≤ B.b
  L_eq : B.L = B.s ^ 100000000
  r_eq : B.r = 2 * B.b ^ 10000
  c_eq : B.c = B.b ^ 500
  stride_low : 10 ^ 1000 ≤ B.stride
  stride_high : B.stride ≤ B.b
  ib_le : B.ib ≤ B.s
  n_low : (B.b : ℝ) ^ 100 ≤ Real.log B.n
  n_high : Real.log B.n ≤ (B.b : ℝ) ^ 101
  m_dvd : B.m ∣ B.n
  m_low : 2 ≤ B.m
  m_lt_U : B.m < B.U
  U_lt_n : B.U < B.n
  m_gap : Real.log B.n - Real.log B.m ≤ (B.b : ℝ) ^ 60
  U_gap : (B.b : ℝ) ^ 50 ≤ Real.log B.n - Real.log B.U
  m_U_gap : (B.b : ℝ) ^ 50 ≤ Real.log B.U - Real.log B.m
  card_W : Nat.card B.W ≤ B.b
  card_M : Nat.card B.M ≤ B.b
  card_I (i : B.Island) : Nat.card (B.I i) ≤ B.b
  T_le (i k w j) : |(B.T i k w j : ℝ)| ≤ Real.exp B.b
  N_pos : 0 < B.N
  N_s : (B.s : ℝ) ^ 100000000 ≤ B.N
  N_low : (B.r : ℝ) * B.c * (B.b : ℝ) ^ 99 ≤ B.N
  N_high : B.N ≤ (B.b : ℝ) ^ 10610
  log_N : Real.log B.N ≤ Real.log B.n / (B.s : ℝ) ^ 30
  logCard_sig : logCard B.Sig ≤ B.N * (1 + (B.s : ℝ) ^ (-30 : ℤ))
  U_tiny : ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * B.U / B.n ≤
    (B.s : ℝ) ^ (-3000000 : ℤ)
  m_tiny : ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * B.m / B.U ≤
    (B.s : ℝ) ^ (-100 : ℤ)
  log_U : Real.log B.U ≤ 2 * Real.log B.m
end OAI.NumberTheory.Transcendence.Exponential.Probe.Board
end
end

-- === MOD 96: OAI.NumberTheory.Transcendence.Drive.AGL ===
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence
public structure AGL (ι R : Type*) [DecidableEq ι] [Fintype ι] [CommRing R] where
  lin : GL ι R
  offset : ι → R
namespace AGL
theorem ext {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] {g h : AGL ι R} (hl : g.lin = h.lin) (ho : g.offset = h.offset) : g = h := by cases g; cases h; simp_all
variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]
public def act (g : AGL ι R) (x : ι → R) : ι → R :=
  g.lin.val *ᵥ x + g.offset
public instance : Mul (AGL ι R) := ⟨fun g h => ⟨g.lin * h.lin, g.act h.offset⟩⟩
public instance : One (AGL ι R) := ⟨⟨1, 0⟩⟩
public instance : Inv (AGL ι R) := ⟨fun g => ⟨g.lin⁻¹, -(g.lin⁻¹.val *ᵥ g.offset)⟩⟩
section
variable (g h : AGL ι R)
@[simp]  lemma lin_mul : (g * h).lin = g.lin * h.lin := rfl
@[simp]  lemma lin_one : (1 : AGL ι R).lin = 1 := rfl
@[simp]  lemma lin_inv : g⁻¹.lin = g.lin⁻¹ := rfl
@[simp]  lemma offset_mul : (g * h).offset = g.act h.offset := rfl
@[simp]  lemma offset_one : (1 : AGL ι R).offset = 0 := rfl
lemma offset_inv : g⁻¹.offset = -(g.lin⁻¹.val *ᵥ g.offset) := rfl
@[simp]  lemma act_zero : g.act 0 = g.offset := by simp [act]
@[simp]  lemma act_one (x : ι → R) : (1 : AGL ι R).act x = x := by simp [act]
lemma act_mul (x : ι → R) : (g * h).act x = g.act (h.act x) := by
  simp [act, mulVec_add, add_assoc]
end
public instance : Group (AGL ι R) where
  one_mul g := AGL.ext (by simp) (by simp)
  mul_one g := AGL.ext (by simp) (by simp)
  mul_assoc g h i := AGL.ext (by simp [mul_assoc]) (by simp [act_mul])
  inv_mul_cancel g := AGL.ext (by simp) (by simp [act, offset_inv])
lemma ext_act {g h : AGL ι R} (H : ∀ x, g.act x = h.act x) : g = h := by
  have hb : g.offset = h.offset := by simpa using H 0
  exact AGL.ext (Units.ext <| mulVec_injective <| funext fun x => by
    simpa [act, hb] using H x) hb
public def linear : GL ι R →* AGL ι R where
  toFun A := ⟨A, 0⟩
  map_one' := rfl
  map_mul' A B := AGL.ext rfl (by simp)
@[simp]  lemma lin_linear (A : GL ι R) : (linear A).lin = A := rfl
@[simp]  lemma offset_linear (A : GL ι R) : (linear A).offset = 0 := rfl
@[simp]  lemma act_linear (A : GL ι R) (x) : (linear A).act x = A.val *ᵥ x := by simp [act]
public def shift (x : ι → R) : AGL ι R := ⟨1, x⟩
section
variable (x y : ι → R)
@[simp]  lemma lin_shift : (shift x).lin = 1 := rfl
@[simp]  lemma offset_shift : (shift x).offset = x := rfl
@[simp]  lemma act_shift : (shift x).act y = y + x := by simp [act]
@[simp]  lemma shift_zero : shift (0 : ι → R) = 1 := rfl
lemma shift_add : shift (x + y) = shift x * shift y :=
  AGL.ext (by simp) (by simp [add_comm])
lemma shift_neg : shift (-x) = (shift x)⁻¹ :=
  inv_eq_of_mul_eq_one_left (by simp [← shift_add]) |>.symm
lemma conj_shift (g : AGL ι R) (x : ι → R) :
    g * shift x * g⁻¹ = shift (g.lin.val *ᵥ x) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact AGL.ext (by simp) (by simp [act, add_comm])
lemma decompose (g : AGL ι R) :
    shift g.offset * linear g.lin = g :=
  AGL.ext (by simp) (by simp)
end
public def map (f : R →+* S) : AGL ι R →* AGL ι S where
  toFun g := ⟨GeneralLinearGroup.map f g.lin, f ∘ g.offset⟩
  map_one' := AGL.ext (by simp) (by ext; simp)
  map_mul' g h := AGL.ext (by simp) (by
    funext i
    simp [act, RingHom.map_mulVec])
section
variable (f : R →+* S) (g : AGL ι R)
@[simp]  lemma lin_map : (map f g).lin = GeneralLinearGroup.map f g.lin := rfl
@[simp]  lemma offset_map : (map f g).offset = f ∘ g.offset := rfl
@[simp]  lemma map_linear (A : GL ι R) :
    map f (linear A) = linear (GeneralLinearGroup.map f A) :=
  AGL.ext rfl (by ext; simp)
@[simp]  lemma map_shift (x : ι → R) : map f (shift x) = shift (f ∘ x) :=
  AGL.ext (by simp) rfl
lemma map_act (x : ι → R) : f ∘ g.act x = (map f g).act (f ∘ x) := by
  exact congrArg offset (_root_.map_mul (map f) g (shift x))
@[simp]  lemma map_id : map (RingHom.id R) g = g := rfl
lemma map_map (f : S →+* T) (h : R →+* S) (g : AGL ι R) :
    map f (map h g) = map (f.comp h) g := rfl
end
public inductive Coord (ι : Type*)
  | lin (i j : ι)
  | linInv (i j : ι)
  | offset (i : ι)
  | offsetInv (i : ι)
  deriving DecidableEq, Fintype
@[simp]
public def coord (g : AGL ι R) : Coord ι → R
  | .lin i j => g.lin.val i j
  | .linInv i j => g.lin⁻¹.val i j
  | .offset i => g.offset i
  | .offsetInv i => g⁻¹.offset i
lemma coord_injective : Function.Injective (coord (ι := ι) (R := R)) := by
  intro g h e
  exact AGL.ext (Units.ext <| Matrix.ext fun i j => congrFun e (.lin i j))
    (funext fun i => congrFun e (.offset i))
lemma coord_map (f : R →+* S) (g : AGL ι R) :
    (map f g).coord = f ∘ g.coord := by
  funext v
  cases v with
  | offsetInv => rw [coord, ← map_inv]; rfl
  | _ => rfl
public instance [Finite R] : Finite (AGL ι R) :=
  .of_injective coord coord_injective
public instance [Finite R] : Fintype (AGL ι R) := Fintype.ofFinite _
lemma card_le [Fintype R] :
    Fintype.card (AGL ι R) ≤ Fintype.card R ^ Fintype.card (Coord ι) := by
  simpa using Fintype.card_le_of_injective (coord (ι := ι) (R := R)) coord_injective
end AGL
end OAI.NumberTheory.Transcendence
end
end

-- === MOD 97: OAI.NumberTheory.Transcendence.Basic ===
section
namespace OAI.NumberTheory.Transcendence
public noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ
public instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
public instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ
end OAI.NumberTheory.Transcendence
end

-- === MOD 98: OAI.NumberTheory.Transcendence.Arith.Galois ===
section
noncomputable section
open IntermediateField Filter
open scoped Topology
namespace OAI.NumberTheory.Transcendence
section Krull
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
theorem eventually_krull_apply_eq {x : E} (hx : IsAlgebraic F x)
    (g : Gal(E/F)) : ∀ᶠ h : Gal(E/F) in 𝓝 g, h x = g x := by
  let L := adjoin F {x}
  have : FiniteDimensional F L := adjoin.finiteDimensional hx.isIntegral
  have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      (continuous_id'.const_mul g⁻¹).tendsto g
  filter_upwards [ht.eventually (L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem))]
    with h hh
  have hfix : g.symm (h x) = x :=
    (L.mem_fixingSubgroup_iff _).mp hh x (mem_adjoin_simple_self F x)
  exact g.symm.injective (by rw [hfix, g.symm_apply_apply])
theorem tendsto_krull_iff {X : Type*} {l : Filter X}
    {f : X → Gal(E/F)} {g : Gal(E/F)} :
    Tendsto f l (𝓝 g) ↔
    ∀ x : E, IsAlgebraic F x → ∀ᶠ i in l, f i x = g x := by
  refine ⟨fun h _ hx => h.eventually (eventually_krull_apply_eq hx g), fun h => ?_⟩
  suffices ht : Tendsto (fun i => g⁻¹ * f i) l (𝓝 1) by
    simpa using ht.const_mul g
  intro s hs
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff F E s).mp hs
  let b := Module.finBasis F L
  have hb : ∀ᶠ i in l, ∀ j, f i (b j) = g (b j) := by
    refine eventually_all.mpr fun j => h _ ?_
    exact (Algebra.IsAlgebraic.isAlgebraic (b j)).algHom L.val
  change ∀ᶠ i in l, g⁻¹ * f i ∈ s
  filter_upwards [hb] with i hi
  apply hs
  refine (L.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
  have hfg : ((f i).toAlgHom.comp L.val).toLinearMap = (g.toAlgHom.comp L.val).toLinearMap :=
    b.ext hi
  have hx' : f i x = g x := DFunLike.congr_fun hfg ⟨x, hx⟩
  change g.symm (f i x) = x
  rw [hx', g.symm_apply_apply]
theorem continuous_krull_iff {X : Type*} [TopologicalSpace X]
    {f : X → Gal(E/F)} :
    Continuous f ↔
    ∀ x : E, IsAlgebraic F x → ∀ i, ∀ᶠ j in 𝓝 i, f j x = f i x := by
  rw [continuous_iff_continuousAt]
  simp only [ContinuousAt, tendsto_krull_iff]
  exact ⟨fun h x hx i => h i x hx, fun h i x hx => h x hx i⟩
end Krull
public abbrev GQ := Gal(qbar/ℚ)
public def galRes : Gal(ℂ/ℚ) →* GQ :=
  AlgEquiv.restrictNormalHom qbar
@[simp]
theorem coe_galRes (g : Gal(ℂ/ℚ)) (x : qbar) : (galRes g x : ℂ) = g x :=
  AlgEquiv.restrictNormalHom_apply _ _ _
theorem continuous_galRes : Continuous galRes := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (show IsAlgebraic ℚ (x : ℂ) from hx.algHom qbar.val) g]
    with h hh
  apply Subtype.ext
  rwa [coe_galRes, coe_galRes]
variable (K : IntermediateField ℚ ℂ)
public def qPart : IntermediateField ℚ qbar := K.comap qbar.val
@[simp]
theorem mem_qPart {x : qbar} : x ∈ qPart K ↔ (x : ℂ) ∈ K := Iff.rfl
public def GK : Subgroup GQ := (qPart K).fixingSubgroup
theorem mem_GK {g : GQ} : g ∈ GK K ↔ ∀ x : qbar, (x : ℂ) ∈ K → g x = x :=
  (qPart K).mem_fixingSubgroup_iff _
theorem GK_antitone : Antitone GK := by
  intro S T h g hg
  exact (mem_GK S).mpr fun x hx => (mem_GK T).mp hg x (h hx)
theorem isClosed_GK : IsClosed (GK K : Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)
public instance compactSpace_GK : CompactSpace (GK K) :=
  isCompact_iff_compactSpace.mp (isClosed_GK K).isCompact
@[simp]
theorem fixedField_GK : fixedField (GK K) = qPart K :=
  InfiniteGalois.fixedField_fixingSubgroup _
theorem forall_GK_apply_eq_iff {x : qbar} :
    (∀ g ∈ GK K, g x = x) ↔ (x : ℂ) ∈ K := by
  rw [← mem_qPart, ← fixedField_GK]
  exact (mem_fixedField_iff ..).symm
@[simp]
theorem qPart_map (L : IntermediateField ℚ qbar) : qPart (L.map qbar.val) = L :=
  IntermediateField.comap_map ..
@[simp]
theorem GK_map (L : IntermediateField ℚ qbar) : GK (L.map qbar.val) = L.fixingSubgroup := by
  rw [GK, qPart_map]
@[simp]
theorem qPart_bot : qPart ⊥ = ⊥ := by
  have h := qPart_map ⊥
  have hb : (⊥ : IntermediateField ℚ qbar).map qbar.val = ⊥ := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; change y ∈ (⊥ : IntermediateField ℚ qbar) at hy; rw [IntermediateField.mem_bot] at hy ⊢; obtain ⟨q, rfl⟩ := hy; exact ⟨q, by simp⟩
    · intro hx; rw [IntermediateField.mem_bot] at hx; obtain ⟨q, rfl⟩ := hx; exact ⟨algebraMap ℚ qbar q, IntermediateField.algebraMap_mem _ q, by simp⟩
  rw [hb] at h; exact h
@[simp]
theorem GK_bot : GK ⊥ = ⊤ := by simp [GK]
@[simp]
theorem qPart_qbar : qPart qbar = ⊤ := by
  exact top_unique (fun x _ => x.prop)
@[simp]
theorem GK_qbar : GK qbar = ⊥ := by simp [GK]
section Instances
variable {L M : Type*} [Field L] [CharZero L] [Field M] [CharZero M]
  (S T : IntermediateField ℚ L) [NumberField S] [NumberField T]
public instance numberField_bot : NumberField (⊥ : IntermediateField ℚ L) :=
  NumberField.of_module_finite ℚ _
public instance numberField_sup : NumberField ↥(S ⊔ T) :=
  NumberField.of_module_finite ℚ _
public instance numberField_map (i : L →ₐ[ℚ] M) : NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv
end Instances
section Finite
variable [NumberField K]
theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K
public def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)
@[simp]
theorem coe_inclQbar (x : K) : (inclQbar K x : ℂ) = x := rfl
theorem inclQbar_injective : Function.Injective (inclQbar K) := (inclQbar K).injective
public def equivQPart : K ≃ₐ[ℚ] qPart K where
  __ := (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x := ⟨x.1.1, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem coe_equivQPart (x : K) : (equivQPart K x : qbar) = inclQbar K x := rfl
public instance numberField_qPart : NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv
theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _
theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm
public instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'
theorem normal_GK_iff : (GK K).Normal ↔ IsGalois ℚ K :=
  (InfiniteGalois.normal_iff_isGalois (qPart K)).trans (equivQPart K).transfer_galois.symm
public instance normal_GK [IsGalois ℚ K] : (GK K).Normal := (normal_GK_iff K).mpr inferInstance
theorem mem_GK_iff_incl {g : GQ} :
    g ∈ GK K ↔ ∀ x, g (inclQbar K x) = inclQbar K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩
@[simp]
theorem apply_inclQbar (g : GK K) (x : K) : (g : GQ) (inclQbar K x) = inclQbar K x :=
  (mem_GK_iff_incl K).mp g.prop x
theorem galRes_mem_GK {g : Gal(ℂ/ℚ)} :
    galRes g ∈ GK K ↔ ∀ x ∈ K, g x = x := by
  simp_rw [mem_GK_iff_incl, Subtype.ext_iff, coe_galRes, coe_inclQbar]
  exact Subtype.forall
theorem comap_galRes_GK : (GK K).comap galRes = K.fixingSubgroup := by
  ext g
  rw [Subgroup.mem_comap, galRes_mem_GK, K.mem_fixingSubgroup_iff]
variable (L : IntermediateField ℚ ℂ) [NumberField L]
omit [NumberField K] in
theorem GK_le_iff : GK K ≤ GK L ↔ L ≤ K := by
  refine ⟨fun h x hx => ?_, fun h => GK_antitone h⟩
  exact (forall_GK_apply_eq_iff K (x := inclQbar L ⟨x, hx⟩)).mp fun _ hg =>
    (mem_GK_iff_incl L).mp (h hg) _
@[simp]
theorem map_qPart : (qPart K).map qbar.val = K := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
    fun hx => ⟨inclQbar K ⟨x, hx⟩, hx, rfl⟩⟩
theorem qPart_sup : qPart (K ⊔ L) = qPart K ⊔ qPart L := by
  conv_lhs => rw [← map_qPart K, ← map_qPart L]
  have hsup : (qPart K).map qbar.val ⊔ (qPart L).map qbar.val = (qPart K ⊔ qPart L).map qbar.val := by
    apply le_antisymm
    · exact sup_le (IntermediateField.map_mono _ le_sup_left) (IntermediateField.map_mono _ le_sup_right)
    · change IntermediateField.map qbar.val (qPart K ⊔ qPart L) ≤ _
      rw [IntermediateField.map_le_iff_le_comap]
      exact sup_le
        (fun x hx => (le_sup_left : (qPart K).map qbar.val ≤ (qPart K).map qbar.val ⊔ (qPart L).map qbar.val) ⟨x, hx, rfl⟩)
        (fun x hx => (le_sup_right : (qPart L).map qbar.val ≤ (qPart K).map qbar.val ⊔ (qPart L).map qbar.val) ⟨x, hx, rfl⟩)
  rw [hsup, qPart_map]
theorem GK_sup : GK (K ⊔ L) = GK K ⊓ GK L := by
  unfold GK
  rw [qPart_sup, fixingSubgroup_sup]
end Finite
theorem exists_galois_GK_subset [NumberField K] {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L : Set GQ) ⊆ s := by
  obtain ⟨L, hL, hLn, hLs⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  haveI : Normal ℚ L := hLn
  haveI hnf : NumberField L := NumberField.of_module_finite ℚ _
  haveI : IsGalois ℚ L := ⟨⟩
  haveI hfinMap : Module.Finite ℚ (L.map qbar.val) := Module.Finite.equiv (L.equivMap qbar.val).toLinearEquiv
  have hex : (GK (L.map qbar.val) : Set GQ) ⊆ s ∩ (GK K : Set GQ) := by
    rw [GK_map]
    exact hLs
  haveI : Normal ℚ (L.map qbar.val) := Normal.of_algEquiv (L.equivMap qbar.val)
  exact ⟨L.map qbar.val, NumberField.of_module_finite ℚ _, ⟨⟩,
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right), hex.trans Set.inter_subset_left⟩
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  have : NumberField L := NumberField.of_module_finite ℚ _
  haveI : Module.Finite ℚ (L.map qbar.val) := Module.Finite.equiv (L.equivMap qbar.val).toLinearEquiv
  exact ⟨L.map qbar.val, NumberField.of_module_finite ℚ _, (GK_map L).trans he⟩
theorem exists_galois_GK_subset' [NumberField K] {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧
      ∃ h : K ≤ L, ∀ g : GK L, Subgroup.inclusion (GK_antitone h) g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨L, hL, hG, hK, hLt⟩ := exists_galois_GK_subset K ht
  exact ⟨L, hL, hG, hK, fun g => hts (hLt g.prop)⟩
section Restrict
variable [NumberField K] [Normal ℚ K]
public def restrictK : GQ →* Gal(K/ℚ) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom K
@[simp]
theorem inclQbar_restrictK (g : GQ) (x : K) :
    inclQbar K (restrictK K g x) = g (inclQbar K x) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormal_commutes g K x
@[simp]
theorem coe_restrictK (g : GQ) (x : K) :
    (restrictK K g x : ℂ) = g (inclQbar K x) :=
  congrArg Subtype.val (inclQbar_restrictK K g x)
theorem restrictK_surjective : Function.Surjective (restrictK K) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom_surjective _
@[simp]
theorem ker_restrictK : (restrictK K).ker = GK K := by
  ext g
  rw [MonoidHom.mem_ker, mem_GK_iff_incl, AlgEquiv.ext_iff]
  simp_rw [← inclQbar_restrictK, (inclQbar_injective K).eq_iff]
  rfl
theorem continuous_restrictK : Continuous (restrictK K) := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (hx.algHom (inclQbar K)) g] with h hh
  apply inclQbar_injective K
  rwa [inclQbar_restrictK, inclQbar_restrictK]
end Restrict
end OAI.NumberTheory.Transcendence
end
end

-- === MOD 99: OAI.NumberTheory.Transcendence.MatrixApprox.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
variable {m n K : Type*}
public def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h
public def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r
public def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)
public structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1
namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]
public def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv
public def comp (G : Coord m n K) (H : Coord n p K) : Coord m p K where
  mat := G.mat * H.mat
  inv := H.inv * G.inv
  mat_inv := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H.mat, mat_inv, Matrix.one_mul, mat_inv]
  inv_mat := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.inv, inv_mat, Matrix.one_mul, inv_mat]
public def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv
public def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv
end Coord
variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]
public def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)
theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

-- === MOD 100: OAI.NumberTheory.Transcendence.Drive.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox
public structure Vertex (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] where
  P : GL ι ℂ
  gal : GK K →* GL ι ZHat
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
public def Vertex.galMod (V : Vertex K ι) (n : ℕ) [NeZero n] :
    GK K →* GL ι (ZMod n) :=
  (GeneralLinearGroup.map (ZHat.mod n)).comp V.gal
public def Vertex.dR (V : Vertex K ι) : AGL ι ℤ →* AGL ι ℂ :=
  (MulAut.conj (AGL.linear V.P)).toMonoidHom.comp (AGL.map (Int.castRingHom ℂ))
lemma Vertex.dR_shift (V : Vertex K ι) (x : ι → ℤ) :
    V.dR (AGL.shift x) = AGL.shift (V.P.val *ᵥ fun i => (x i : ℂ)) := by
  simp [Vertex.dR, AGL.conj_shift, Function.comp_def]
public structure Deck (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  H : Type
  [decEq : DecidableEq H]
  [fin : Fintype H]
  [ne : Nonempty H]
  frame : H → AGL ι (ZMod n)
  gal : GK K →* Equiv.Perm H
  move : (ι → ℤ) → Equiv.Perm H
  threshold : ℕ
  tile : ℕ → H → AGL ι ℤ
public instance {n : ℕ} (D : Deck K ι n) : DecidableEq D.H := D.decEq
public instance {n : ℕ} (D : Deck K ι n) : Fintype D.H := D.fin
public instance {n : ℕ} (D : Deck K ι n) : Nonempty D.H := D.ne
variable {n : ℕ} {J : Type} [DecidableEq J] [Fintype J]
public structure SmallRep (d : ℕ) (ρ : AGL ι ℂ →* Matrix J J ℂ) : Prop where
  card : (Fintype.card J : ℝ) ≤ Real.exp d
  polynomial (i j : J) :
    ∃ p : MvPolynomial (AGL.Coord ι) ℤ, p.totalDegree ≤ d ∧
      (∑ e ∈ p.support, ‖p.coeff e‖) ≤ Real.exp d ∧
      ∀ g, MvPolynomial.aeval g.coord p = ρ g i j
public def Cube (ι : Type) (A : ℕ) :=
  {a : ι → ℤ // ∀ i, (a i).natAbs ≤ A}
public instance {A : ℕ} : Fintype (Cube ι A) := by
  let f : Cube ι A → ι → Set.Icc (-(A : ℤ)) (A : ℤ) :=
    fun a i => ⟨a.1 i, by have := a.2 i; constructor <;> omega⟩
  exact Fintype.ofInjective f fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
namespace Deck
variable (D : Deck K ι n)
public def center (B : ℕ) (h : D.H) : AGL ι (ZMod n) :=
  (AGL.map (Int.castRingHom _) (D.tile B h))⁻¹ * D.frame h
public structure Good [NeZero n] (V : Vertex K ι) (c A : ℕ) : Prop where
  card : Fintype.card D.H ≤ (n * A)^c
  small {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) (h : D.H) (i : AGL.Coord ι) :
    ((D.tile B h).coord i).natAbs ≤ B^c
  frame_gal (σ : GK K) (h : D.H) :
    D.frame (D.gal σ h) = AGL.linear (V.galMod n σ) * D.frame h
  frame_move (a : ι → ℤ) (h : D.H) :
    D.frame (D.move a h) = AGL.shift (fun i => (a i : ZMod n)) * D.frame h
  move_add (a b : ι → ℤ) : D.move (a + b) = D.move a * D.move b
public abbrev State (m : ℕ) (J : Type) := (D.H × Fin m) × J
variable {m : ℕ}
public def Invariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) h' b' j' h b j, (σ : GQ) (M ((h', b'), j') ((h, b), j)) =
    M ((D.gal σ h', b'), j') ((D.gal σ h, b), j)
variable (V : Vertex K ι) (ρ : AGL ι ℂ →* Matrix J J ℂ)
public def ideal (m : ℕ) (a : ι → ℤ) : Matrix (D.State m J) (D.State m J) ℂ :=
  of fun ((h', b'), j') ((h, b), j) =>
    if h' = D.move a h ∧ b' = b then ρ (V.dR (AGL.shift a)) j' j else 0
public def Localizes (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ h' b' h b, ∃ z : ℂ, (z ≠ 0 → D.center B h' = D.center B h) ∧
    ∀ j' j,
      M ((h', b'), j') ((h, b), j) = z * ρ (V.dR (D.tile B h' * (D.tile B h)⁻¹)) j' j
end Deck
public structure Gate (V : Vertex K ι) (D : Deck K ι n) (ρ : AGL ι ℂ →* Matrix J J ℂ)
    (k c A d m : ℕ) where
  mat : Cube ι A → Matrix (D.State m J) (D.State m J) qbar
  invariant (a) : D.Invariant (mat a)
  height :
    Arith.affineHeight (fun t : Cube ι A × D.State m J × D.State m J =>
      mat t.1 t.2.1 t.2.2) ≤ c * m * Real.log ((n : ℝ) * d * A)
  ref (a) :
    MatSmall (-((k : ℝ) * m)) ((mat a).map qbar.val - D.ideal V ρ m a.1)
  loc (a : Cube ι A) {B : ℕ} :
    2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
    ∃ M, D.Localizes V ρ B M ∧
      Near ((Fintype.card (D.State m J) : ℝ) / B) (-((B : ℝ) * m)) ((mat a).map qbar.val) M
public structure Deck.Works (D : Deck K ι n) [NeZero n] (V : Vertex K ι) (Q : Prop)
    (k c A : ℕ) : Prop extends D.Good V c A where
  quant : Q → D.threshold = 0
  gate {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
      {ρ : AGL ι ℂ →* Matrix J J ℂ} :
    2 ≤ d → (n * d * A)^c ≤ m → D.threshold ≤ m →
      SmallRep d ρ → Nonempty (Gate V D ρ k c A d m)
public def Vertex.HasDecks (V : Vertex K ι) (Q : Prop) (k c : ℕ) : Prop :=
  ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A →
    ∃ D : Deck K ι n, D.Works V Q k c A
public def Vertex.Ready (V : Vertex K ι) (Q : Prop) : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 2 ≤ c ∧ V.HasDecks Q k c
variable {Q Q' : Prop}
lemma Vertex.HasDecks.mono {V : Vertex K ι} {k c : ℕ} (hv : V.HasDecks Q k c)
    (h : Q' → Q) : V.HasDecks Q' k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  exact ⟨D, { hd with quant := hd.quant ∘ h }⟩
lemma Vertex.Ready.mono {V : Vertex K ι} (hv : V.Ready Q)
    (h : Q' → Q) : V.Ready Q' := by
  intro k
  obtain ⟨c, hc, hv'⟩ := hv k
  exact ⟨c, hc, hv'.mono h⟩
end OAI.NumberTheory.Transcendence.Drive
end
end

-- === MOD 101: OAI.NumberTheory.Transcendence.Arith.Scale.Defs ===
section
namespace OAI.NumberTheory.Transcendence.Arith
open Filter
section Predicates
variable (h : ℕ → ℕ) (ultra : Ultrafilter ℕ)
public def ScaleModerate (z : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in ultra, ‖z n‖ ≤ (2 : ℝ) ^ (C * h n)
public def ScaleNegligible (z : ℕ → ℂ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ n in ultra, ‖z n‖ < (2 : ℝ) ^ (-C * h n)
public def ScaleLight (z : ℕ → ℂ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ), NumberField F ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in ultra, z n ∈ F ∧ height (z n) ≤ C * h n
public def ScaleLight' (z : ℕ → ℂ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n in ultra,
    IsAlgebraic ℚ (z n) ∧ (minpoly ℚ (z n)).natDegree ≤ d ∧ height (z n) ≤ C * h n
end Predicates
public structure Scale where
  h : ℕ → ℕ
  pos : ∀ n, 0 < h n
  tends : Tendsto h atTop atTop
  ultra : Ultrafilter ℕ
  ultra_free : (ultra : Filter ℕ) ≤ atTop
  valSeq : (ℕ → ℂ) → ℂ
  valSeq_add {x y} : ScaleModerate h ultra x → ScaleModerate h ultra y →
    valSeq (x + y) = valSeq x + valSeq y
  valSeq_mul {x y} : ScaleModerate h ultra x → ScaleModerate h ultra y →
    valSeq (x * y) = valSeq x * valSeq y
  valSeq_surj (w : ℂ) : ∃ x, ScaleModerate h ultra x ∧ valSeq x = w
  valSeq_eq_zero {x} : ScaleModerate h ultra x →
    (valSeq x = 0 ↔ ScaleNegligible h ultra x)
  ι : ℂ →ₐ[qbar] ℂ
  valSeq_const (x : ℂ) : valSeq (fun _ ↦ x) = ι x
  conj : ℂ ≃+* ℂ
  conj_spec {x} : ScaleModerate h ultra x →
    conj (valSeq x) = valSeq (fun n ↦ star (x n))
  S : IntermediateField qbar ℂ
  S_spec (w : ℂ) :
    w ∈ S ↔ ∃ x, ScaleLight h ultra x ∧ ScaleModerate h ultra x ∧ valSeq x = w
  S' : IntermediateField qbar ℂ
  S'_spec (w : ℂ) :
    w ∈ S' ↔ ∃ x, ScaleLight' h ultra x ∧ ScaleModerate h ultra x ∧ valSeq x = w
namespace Scale
variable (σ : Scale)
public abbrev Moderate := ScaleModerate σ.h σ.ultra
public abbrev Negligible := ScaleNegligible σ.h σ.ultra
public abbrev Light := ScaleLight σ.h σ.ultra
public abbrev Light' := ScaleLight' σ.h σ.ultra
public def Rep (x : ℕ → ℂ) (w : ℂ) : Prop := σ.Moderate x ∧ σ.valSeq x = w
end Scale
public def ScaleExistence : Prop :=
  ∀ (h : ℕ → ℕ), (∀ n, 0 < h n) → Tendsto h atTop atTop →
  ∀ ultra : Ultrafilter ℕ, (ultra : Filter ℕ) ≤ atTop →
    ∃ σ : Scale, σ.h = h ∧ σ.ultra = ultra
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD 102: OAI.NumberTheory.Transcendence.Arith.Often ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory
namespace Often
scoped instance measurableSpaceGQ : MeasurableSpace GQ := borel GQ
scoped instance : BorelSpace GQ := ⟨rfl⟩
end Often
open scoped Often
public abbrev haarGQ : Measure GQ := Measure.haarMeasure ⊤
public instance : IsProbabilityMeasure haarGQ :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
public def Often (δ : ℝ) (P : GQ → Prop) : Prop :=
  ∃ s : Set GQ, IsClopen s ∧ δ ≤ haarGQ.real s ∧ ∀ g ∈ s, P g
namespace Often
variable {δ δ' : ℝ} {P P' : GQ → Prop}
lemma mono (h : Often δ P) (hδ : δ' ≤ δ) (hp : ∀ g, P g → P' g) : Often δ' P' :=
  let ⟨s, hs, hle, h⟩ := h
  ⟨s, hs, hδ.trans hle, fun g hg => hp g (h g hg)⟩
lemma of_forall (h : ∀ g, P g) : Often 1 P :=
  ⟨Set.univ, isClopen_univ, by simp, fun g _ => h g⟩
lemma exists_of_pos (h : Often δ P) (hδ : 0 < δ) : ∃ g, P g := by
  obtain ⟨s, -, hle, h⟩ := h
  rcases Set.eq_empty_or_nonempty s with h0|⟨g,hg⟩
  · simpa [h0] using hδ.trans_le hle
  · exact ⟨g, h g hg⟩
lemma comp_mul_left (h : Often δ P) (g : GQ) : Often δ (fun x => P (g*x)) := by
  obtain ⟨s, hs, hδ, h⟩ := h
  refine ⟨(g * ·) ⁻¹' s, hs.preimage (continuous_const.mul continuous_id'), ?_, fun _ hy => h _ hy⟩
  rwa [Measure.real_def, measure_preimage_mul]
lemma mass_subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    haarGQ.real H = (H.index : ℝ)⁻¹ := by
  have : H.FiniteIndex := by
    obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
    infer_instance
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure H hH.measurableSet haarGQ)
lemma subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    Often ((H.index : ℝ)⁻¹) (· ∈ H) :=
  ⟨H, ⟨H.isClosed_of_isOpen hH, hH⟩, (mass_subgroup H hH).ge, fun _ => id⟩
lemma fixing (K : IntermediateField ℚ ℂ) [NumberField K] :
    Often ((Module.finrank ℚ K : ℝ)⁻¹) (· ∈ GK K) := by
  rw [← index_GK]
  exact subgroup _ (isOpen_GK K)
end Often
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD 103: OAI.NumberTheory.Transcendence.Exponential.Lift.Spec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Probe Drive PolyAction Arith Filter
open scoped Matrix
public structure Seed (B : Board) where
  F : IntermediateField ℚ ℂ
  K : IntermediateField ℚ ℂ
  [nfF : NumberField F]
  [nfK : NumberField K]
  α : Scale
  β : qbar
  ι : Type
  [dec : DecidableEq ι]
  [fin : Fintype ι]
  V : Vertex F ι
  d : ℕ
  x : ι → ℤ
  M : (i : B.Island) → B.I i → Matrix (B.I i) (Mon ι d) ℤ
  ev : B.W → ℂ
  u : (i : B.Island) → B.Slot → B.I i → Mon ι d → ℂ
  β_mem : (β : ℂ) ∈ K
  decks : ∃ c ≤ B.b, V.HasDecks False 1 c
  card_ι : Nat.card ι ≤ B.b
  card_Mon : Nat.card (Mon ι d) ≤ B.b
  d_le : d ≤ B.b
  x_le (t) : (x t).natAbs ≤ B.b
  M_le (i j a m) : |(M i j a m : ℝ)| ≤ Real.exp B.b
  ev_indep : LinearIndependent ℚ ev
  u_light (i k j m) :
    ∃ v, α.Light v ∧ α.Rep v (u i k j m) ∧ ∀ᶠ r in α.ultra, v r ∈ K
  law (i k j) :
    (α.ι (Complex.exp β)) ^ B.pos i k •
        (u i k j ᵥ* affMat d (V.P.val.map α.ι) 0) =
      (ev ᵥ* (B.T i k).map (Int.castRingHom ℂ)) ᵥ* (M i j).map (Int.castRingHom ℂ)
namespace Seed
public instance {B : Board} (S : Seed B) : DecidableEq S.ι := S.dec
public instance {B : Board} (S : Seed B) : Fintype S.ι := S.fin
public instance {B : Board} (S : Seed B) : NumberField S.F := S.nfF
public instance {B : Board} (S : Seed B) : NumberField S.K := S.nfK
variable {B : Board} (S : Seed B)
public def Activates {n : ℕ} (κ : (ZMod n)ˣ) : Prop :=
  ∀ i j, (S.M i j).map (Int.castRingHom (ZMod n)) *ᵥ
      evalVec S.d (fun t => (S.x t : ZMod n)) =
    Pi.single j (κ : ZMod n)
public def Rel {n : ℕ} [NeZero n] (σ : GK S.F) (τ : (ZMod n)ˣ) (i : B.Island)
    (a a' : B.I i → ZMod n) : Prop :=
  ∀ j,
    (a ᵥ* (S.M i j).map (Int.castRingHom (ZMod n))) ᵥ*
        affMat S.d (S.V.galMod n σ)⁻¹.val 0 =
      (τ : ZMod n) • (a' ᵥ* (S.M i j).map (Int.castRingHom (ZMod n)))
public def Saves (pad : B.Pad) : Prop :=
  Often (B.s : ℝ)⁻¹ fun σ =>
    σ ∈ GK S.K ∧ ∃ h : σ ∈ GK S.F, ∃ (pad' : B.Pad) (τ : (ZMod B.n)ˣ),
      B.Masked pad' ∧ ∀ i t, S.Rel ⟨σ, h⟩ τ i (pad i t) (pad' i t)
end Seed
public def NoLift : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Board, B.s = s → B.Valid →
    ∀ (S : Seed B) (κ : (ZMod B.n)ˣ), S.Activates κ →
      ∀ pad, B.Reference pad → S.Saves pad → False
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end

-- === MOD 104: OAI.NumberTheory.Transcendence.Exponential.Probe.Spec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter Arith
public def Admits {B : Board} (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F)
    (q : ℕ) [NeZero q] (C f : ℕ) : Prop :=
  (∃ κ : (ZMod q)ˣ, S.Activates κ) ∧
  ∃ P : B.Packet q Γ, P.F.card = f ∧
    (∀ x, Often (C : ℝ)⁻¹ fun σ => ∃ h : σ ∈ Γ, P.Good ⟨σ, h⟩ x) ∧
    ∀ σ : Γ, ∃ τ : (ZMod q)ˣ, ∀ x,
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.d 1 x) (P.d σ x) ∧
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.b 1 x) (P.b σ x)
public def NoPacket : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (C : ℕ),
    ∃ᶠ s : ℕ in atTop,
      ∀ (B : Board), B.s = s → ∀ e d d', B.Model C e d d' →
      ∀ (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F), Γ ≤ GK S.K →
      (∀ p : Nat.Primes, Real.log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) →
        (E →+* ℚ_[p]) → Admits S Γ hF p C (e * d')) → False
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD 105: OAI.NumberTheory.Transcendence.Exponential.Probe.Local ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Function
public def Shiftable {X Y : Type*} [Add Y] (f : X → Y) : Prop :=
  ∀ y, ∃ e : Equiv.Perm X, ∀ x, f (e x) = f x + y
namespace Board
section
variable (B : Board)
public abbrev Tag (q : ℕ) := (B.W → ZMod q) × (B.M → ZMod q)
public def pL (q : ℕ) (k : B.Slot) (i : B.Island) :
    (B.W → ZMod q) →ₗ[ZMod q] (B.I i → ZMod q) :=
  Matrix.vecMulLinear ((B.T i k).map (fun a => (a : ZMod q)))
end
namespace Packet
variable {B : Board} {q : ℕ} {Γ : Type} [One Γ] (P : B.Packet q Γ)
public def tooth (σ : Γ) (x : B.M) (r : ZMod q) : B.I none → ZMod q :=
  r • P.d σ x + r ^ 2 • P.b σ x
public def foam (σ : Γ) (i : B.Island) (t : B.M → ZMod q) : B.I i → ZMod q :=
  Option.rec (motive := fun j => B.I j → ZMod q)
    (∑ x, P.tooth σ x (t x)) (fun _ => 0) i
public def tests (σ : Γ) (k : B.Slot) (z : B.Tag q) (i : B.Island) :
    B.I i → ZMod q :=
  B.push i k z.1 + P.foam σ i z.2
public def fRows : Submodule (ZMod q) (B.W → ZMod q) :=
  Submodule.pi {w | w ∉ P.F} (fun _ => ⊥)
public def imageF (k : B.Slot) := P.fRows.map (B.pL q k none)
theorem inF {k} {r : B.I none → ZMod q} (h : B.InF P.F k r) : r ∈ P.imageF k :=
  h
public def lin : (B.M → ZMod q) →ₗ[ZMod q] (B.I none → ZMod q) where
  toFun t := ∑ x, t x • P.d 1 x
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp only [RingHom.id_apply, Pi.smul_apply, smul_assoc, Finset.smul_sum]
theorem foam_mod (k) (t : B.M → ZMod q) :
    P.foam 1 none t - P.lin t ∈ P.imageF k := by
  change (∑ x, (t x • P.d 1 x + _)) - ∑ x, t x • P.d 1 x ∈ _
  rw [Finset.sum_add_distrib, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (P.inF (P.absorbed_A k x))
theorem tests_shiftable (k : B.Slot) : Shiftable (P.tests 1 k) := by
  intro y
  obtain ⟨w, hw⟩ := P.surj_B k (fun i => y (some i))
  let r := y none - B.pL q k none w
  obtain ⟨t, ht⟩ := P.fill_A k r
  have ht' : r - P.lin t ∈ P.imageF k := P.inF ht
  have corr (s) : r + P.foam 1 none s - P.foam 1 none (s+t) ∈ P.imageF k := by
    convert (P.imageF k).sub_mem ((P.imageF k).add_mem ht' (P.foam_mod k s))
      (P.foam_mod k (s+t)) using 1
    rw [map_add]
    abel
  choose v hv hc using corr
  refine ⟨{
    toFun z := (z.1 + (w + v z.2), z.2+t)
    invFun z := (z.1 - (w + v (z.2-t)), z.2-t)
    left_inv _ := by simp
    right_inv _ := by simp
  }, ?_⟩
  rintro ⟨a,s⟩
  funext i
  change B.pL q k i (a + (w + v s)) + P.foam 1 i (s+t) =
    B.pL q k i a + P.foam 1 i s + y i
  rw [map_add, map_add]
  cases i with
  | none =>
    rw [hc]
    unfold r
    abel
  | some i =>
    have hc₁ : B.pL q k (some i) w = _ := hw i
    have hc₂ : B.pL q k (some i) (v s) = 0 := P.zero_B k _ (hv s) i
    rw [hc₁, hc₂]
    simp only [foam, add_zero]
section linear
open Submodule
open Module (finrank)
variable {K V A I : Type*} [Field K] [Finite K] [Fintype I]
  [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup A] [Module K A] [Finite A]
theorem avoid (p : I → Submodule K V) (hp : ∀ i, p i ≠ ⊤) (hK : Nat.card I < Nat.card K) :
    ∃ v : V, ∀ i, v ∉ p i := by
  by_contra! h
  have low : Nat.card V ≤ Nat.card ((i : I) × p i) := by
    apply Nat.card_le_card_of_surjective (fun x => x.2.1)
    intro v
    obtain ⟨i, hi⟩ := h v
    exact ⟨⟨i, v, hi⟩, rfl⟩
  rw [Nat.card_sigma] at low
  exact lt_irrefl _ (calc
    Nat.card V * Nat.card K ≤ ∑ i, Nat.card (p i) * Nat.card K := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ low
    _ ≤ ∑ _ : I, Nat.card V := Finset.sum_le_sum fun i _ => by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := p i),
        Module.natCard_eq_pow_finrank (K := K) (V := V), ← pow_succ]
      exact Nat.pow_le_pow_right Nat.card_pos (finrank_lt (hp i))
    _ = Nat.card V * Nat.card I := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left hK Nat.card_pos)
theorem grow [Nonempty I]
    (g : I → V →ₗ[K] A) (hg : ∀ i, Surjective (g i)) (hK : Nat.card I < Nat.card K)
    (F : Submodule K V) (m : ℕ) (hV : finrank K F + m ≤ finrank K V)
    (hA : ∀ i, finrank K A ≤ finrank K (F.map (g i)) + m) :
    ∃ D ≥ F, finrank K D = finrank K F + m ∧ ∀ i, D.map (g i) = ⊤ := by
  classical
  induction m generalizing F with
  | zero =>
    exact ⟨F, le_rfl, rfl, fun i =>
      eq_top_of_finrank_eq ((finrank_le _).antisymm (hA i))⟩
  | succ m ih =>
    have hF : F ≠ ⊤ := by intro e; rw [e, finrank_top] at hV; omega
    let p i := if F.map (g i) = ⊤ then F else (F.map (g i)).comap (g i)
    have hp i : p i ≠ ⊤ := by
      unfold p; split
      · exact hF
      · rename_i e
        intro h
        apply e
        have t := map_comap_eq_of_surjective (hg i) (F.map (g i))
        rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr (hg i)] at t
        exact t.symm
    obtain ⟨v, hv⟩ := avoid p hp hK
    have hvF : v ∉ F := by
      obtain ⟨i⟩ := ‹Nonempty I›
      have hFi : F ≤ p i := by
        unfold p; split
        · exact le_rfl
        · exact map_le_iff_le_comap.mp le_rfl
      exact fun h => hv i (hFi h)
    have hdim : finrank K ↥(F ⊔ K ∙ v) + m = finrank K F + (m+1) := by
      rw [finrank_sup_span_singleton hvF]; omega
    have hu i : finrank K A ≤ finrank K ((F ⊔ K ∙ v).map (g i)) + m := by
      rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
      by_cases e : F.map (g i) = ⊤
      · rw [e, top_sup_eq, finrank_top]
        exact Nat.le_add_right _ _
      · have h := hv i
        rw [show p i = _ from if_neg e] at h
        have h' : g i v ∉ F.map (g i) := h
        rw [finrank_sup_span_singleton h']
        specialize hA i
        omega
    obtain ⟨D, hD, hd, h⟩ := ih _ (hdim.trans_le hV) hu
    exact ⟨D, le_trans le_sup_left hD, hd.trans hdim, h⟩
omit [Finite K] in
theorem splitFlag (F D : Submodule K V) (h : F ≤ D)
    (e f : ℕ) (hf : finrank K F = f) (hd : finrank K D = finrank K F + e) :
    ∃ (R : Submodule K V) (l : (R × (Fin e → K) × (Fin f → K)) ≃ₗ[K] V),
      (∀ v ∈ D, ∃ a b, l (0,a,b) = v) ∧
      (∀ v, v ∈ F ↔ ∃ b, l (0,0,b) = v) := by
  let F' := F.comap D.subtype
  have hf' : finrank K F' = f := (comapSubtypeEquivOfLe h).finrank_eq.trans hf
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl F'
  have he : finrank K E = e := by
    have := finrank_add_eq_of_isCompl hE
    omega
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl D
  let r : (Fin e → K) ≃ₗ[K] E := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, he])
  let s : (Fin f → K) ≃ₗ[K] F' := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, hf'])
  let t := (r.prodCongr s).trans (prodEquivOfIsCompl E F' hE.symm)
  let l := ((LinearEquiv.refl K R).prodCongr t).trans (prodEquivOfIsCompl R D hR.symm)
  have lt a b : l (0,a,b) = (t (a,b) : V) := zero_add _
  have ts b : t (0,b) = (s b : D) := by
    change (r 0 : D) + (s b : D) = _
    rw [map_zero, coe_zero, zero_add]
  refine ⟨R, l, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨a,b⟩, heq⟩ := t.surjective ⟨v,hv⟩
    exact ⟨a, b, by rw [lt, heq]⟩
  · intro v; constructor
    · intro hv
      obtain ⟨b, heq⟩ := s.surjective ⟨⟨v,h hv⟩, hv⟩
      exact ⟨b, by rw [lt, ts, heq]⟩
    · rintro ⟨b,rfl⟩
      rw [lt, ts]
      exact (s b).2
end linear
theorem rank_fRows [Fact q.Prime] : Module.finrank (ZMod q) P.fRows = P.F.card := by
  let e : P.fRows ≃ₗ[ZMod q] (P.F → ZMod q) := {
    toFun v x := v.1 x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun a := ⟨fun w => if h : w ∈ P.F then a ⟨w,h⟩ else 0, by
      intro w hw
      exact dif_neg hw⟩
    left_inv v := by
      ext w
      by_cases h : w ∈ P.F
      · exact dif_pos h
      · exact (dif_neg h).trans (Eq.symm (v.2 w h))
    right_inv a := funext fun w => dif_pos w.2
  }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]
public abbrev Rack (q n : ℕ) := Fin n → ZMod q
open Module (finrank) in
theorem grow_F [Fact q.Prime] {e f : ℕ} (hq : B.L < q)
    (he : Nat.card B.M = e) (hf : P.F.card = f)
    (hV : f + e ≤ Nat.card B.W) :
    ∃ (R : Submodule (ZMod q) (B.W → ZMod q))
      (l : (R × Rack q e × Rack q f) ≃ₗ[ZMod q] (B.W → ZMod q)),
      (∀ k y, ∃ a b, B.pL q k none (l (0,a,b)) = y) ∧
      (∀ v, v ∈ P.fRows ↔ ∃ b, l (0,0,b) = v) := by
  have hq' : Nat.card B.Slot < Nat.card (ZMod q) := by rwa [Nat.card_fin, Nat.card_zmod]
  have hf' := P.rank_fRows.trans hf
  have hV' : finrank (ZMod q) P.fRows + e ≤ finrank (ZMod q) (B.W → ZMod q) := by
    rwa [hf', Module.finrank_pi, ← Nat.card_eq_fintype_card]
  have hA k : finrank (ZMod q) (B.I none → ZMod q) ≤
      finrank (ZMod q) (P.imageF k) + e := by
    have h : P.imageF k ⊔ P.lin.range = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨t,ht⟩ := P.fill_A k y
      exact Submodule.mem_sup.mpr
        ⟨y - P.lin t, P.inF ht, P.lin t, ⟨_,rfl⟩, sub_add_cancel ..⟩
    have hsum := (P.imageF k).finrank_sup_add_finrank_inf_eq P.lin.range
    rw [h, finrank_top] at hsum
    have hle := P.lin.finrank_range_le
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, he] at hle
    omega
  obtain ⟨D,hD,hd,hg⟩ := grow (fun k => B.pL q k none) P.surj_A hq' P.fRows e hV' hA
  obtain ⟨R,l,hl,hl'⟩ := splitFlag _ _ hD e f hf' hd
  refine ⟨R,l,fun k y => ?_,hl'⟩
  have : y ∈ D.map (B.pL q k none) := by rw [hg]; exact trivial
  obtain ⟨v,hv,rfl⟩ := this
  obtain ⟨a,b,rfl⟩ := hl v hv
  exact ⟨a,b,rfl⟩
open scoped Classical in
public def win (σ : Γ) (x : B.M) : ℝ := if P.Good σ x then 1 else 0
public structure SplitBit (σ : Γ) (x : B.M) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  dec : C → D → ZMod q
  surj (y) : ∃ c d, dec c d = y
  diff (c d d' k) :
    P.tooth σ x (dec c d) - P.tooth σ x (dec c d') ∈ P.imageF k
  cost : logCard C + logCard D ≤ logCard (ZMod q) + 2 / q
  hidden : logCard D = P.win σ x * Real.log 2
theorem tooth_transfer (σ : Γ) (x : B.M) (a r r' : ZMod q) (k : B.Slot)
    (ha : B.InF P.F k (P.d σ x + a • P.b σ x)) (hr : r = r' ∨ r+r' = a) :
    P.tooth σ x r - P.tooth σ x r' ∈ P.imageF k := by
  rcases hr with rfl | rfl
  · rw [sub_self]; exact Submodule.zero_mem _
  convert (P.imageF k).smul_mem (r - r') (P.inF ha) using 1
  rw [tooth, tooth, smul_add, smul_smul, mul_comm (r-r'), ← sq_sub_sq,
    sub_smul, sub_smul]
  abel
public def branch (b : ZMod q) (i : Fin (q/2+1)) (d : Bool) : ZMod q :=
  if d then b + i.val else b - i.val
theorem branch_surj [NeZero q] (b y : ZMod q) : ∃ i d, branch b i d = y := by
  by_cases h : (y-b).val < q/2+1
  · exact ⟨⟨_,h⟩, true, by simp [branch]⟩
  have : NeZero (y-b) := ⟨by intro e; simp [e] at h⟩
  have h' : (-(y-b)).val < q/2+1 := by rw [ZMod.val_neg_of_ne_zero]; omega
  exact ⟨⟨_,h'⟩, false, by simp [branch]⟩
theorem branch_cost [NeZero q] :
    logCard (Fin (q/2+1)) + logCard Bool ≤ logCard (ZMod q) + 2 / q := by
  rw [← logCard_prod, logCard_zmod, logCard_eq_log_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  calc
    _ ≤ Real.log (q+2) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show (q/2+1)*2 ≤ q+2 by omega)
    _ ≤ _ := by
      rw [← sub_le_iff_le_add', ← Real.log_div (by positivity) hq.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_div, div_self hq.ne', add_sub_cancel_left]
theorem branch_flip (b : ZMod q) (i : Fin (q/2+1)) (d d' : Bool) :
    branch b i d = branch b i d' ∨ branch b i d + branch b i d' = b+b := by
  cases d <;> cases d'
  · exact Or.inl rfl
  · right; change b - _ + (b + _) = _; abel
  · right; change b + _ + (b - _) = _; abel
  · exact Or.inl rfl
theorem splitBit [Fact q.Prime] (hq : 2 < q) (σ : Γ) (x : B.M) :
    Nonempty (P.SplitBit σ x) := by
  by_cases h : P.Good σ x
  · obtain ⟨a, ha⟩ := id h
    have : NeZero (2 : ZMod q) := ⟨by
      have := ZMod.val_natCast_of_lt hq
      rw [Nat.cast_ofNat] at this
      intro e
      simp [e] at this⟩
    exact ⟨{
      C := Fin (q/2+1)
      D := Bool
      dec := branch (a/2)
      surj := branch_surj _
      diff c d d' k := P.tooth_transfer _ _ a _ _ k (ha k) (by
        exact (branch_flip (a/2) c d d').imp_right fun ht => ht.trans (add_halves a))
      cost := branch_cost
      hidden := by rw [win, if_pos h, logCard_eq_log_fintype_card]; simp
    }⟩
  · exact ⟨{
      C := ZMod q
      D := Unit
      dec c _ := c
      surj y := ⟨y, (), rfl⟩
      diff _ _ _ _ := by rw [sub_self]; exact Submodule.zero_mem _
      cost := by rw [logCard_unit]; gcongr; positivity
      hidden := by rw [win, if_neg h, zero_mul, logCard_unit]
    }⟩
public structure Codec (e f : ℕ) (σ : Γ) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  c : B.Tag q → C
  d : B.Tag q → D
  E : B.Tag q → Rack q e
  F : B.Tag q → Rack q f
  μ : B.Slot → C → Rack q e
  ν : B.Slot → C → D → Rack q f
  inj {z z'} : c z = c z' → d z = d z' → E z = E z' → F z = F z' → z = z'
  front (k z z') :
    E z + μ k (c z) = E z' + μ k (c z') →
    F z + ν k (c z) (d z) = F z' + ν k (c z') (d z') →
    P.tests σ k z none = P.tests σ k z' none
  back (i k z z') :
    c z = c z' → E z = E z' →
    P.tests σ k z (some i) = P.tests σ k z' (some i)
  cost :
    logCard C + logCard D + logCard (Rack q e) + logCard (Rack q f) ≤
      logCard (B.Tag q) + Nat.card B.M * (2 / q)
  hidden : logCard D = (∑ x, P.win σ x) * Real.log 2
public instance {e f : ℕ} {σ : Γ} (C : P.Codec e f σ) : Fintype C.C := C.finC
public instance {e f : ℕ} {σ : Γ} (C : P.Codec e f σ) : Nonempty C.C := C.neC
public instance {e f : ℕ} {σ : Γ} (C : P.Codec e f σ) : Fintype C.D := C.finD
public instance {e f : ℕ} {σ : Γ} (C : P.Codec e f σ) : Nonempty C.D := C.neD
theorem codec [Fact q.Prime] {e f : ℕ} (hq : max 2 B.L < q)
    (he : Nat.card B.M = e) (hf : P.F.card = f)
    (hV : f + e ≤ Nat.card B.W) (σ : Γ) :
    Nonempty (P.Codec e f σ) := by
  classical
  obtain ⟨R,l,hD,hF⟩ := P.grow_F (max_lt_iff.mp hq).2 he hf hV
  let L x := Classical.choice (P.splitBit (max_lt_iff.mp hq).1 σ x)
  let C' := (x : B.M) → (L x).C
  let C := R × C'
  let D := (x : B.M) → (L x).D
  choose code bit section_eq using fun x => (L x).surj
  let c (z : B.Tag q) : C := ((l.symm z.1).1, fun x => code x (z.2 x))
  let d (z : B.Tag q) : D := fun x => bit x (z.2 x)
  let E (z : B.Tag q) := (l.symm z.1).2.1
  let F (z : B.Tag q) := (l.symm z.1).2.2
  let dec (s : C) (t : D) := fun x => (L x).dec (s.2 x) (t x)
  have tag₁ z : l ((c z).1, E z, F z) = z.1 := l.apply_symm_apply _
  have tag₂ z : dec (c z) (d z) = z.2 := funext fun x => section_eq x _
  haveI : Nonempty D := ⟨fun x => Classical.choice (L x).neD⟩
  haveI (x : B.M) : Fintype (L x).C := (L x).finC
  haveI (x : B.M) : Fintype (L x).D := (L x).finD
  haveI (x : B.M) : Nonempty (L x).C := (L x).neC
  haveI (x : B.M) : Nonempty (L x).D := (L x).neD
  let base : D := Classical.ofNonempty
  have mask k (s : C) : ∃ a, ∀ t, ∃ b,
      B.pL q k none (l (-s.1,a,b)) = P.foam σ none (dec s t) := by
    obtain ⟨a,b₀,h₀⟩ := hD k (P.foam σ none (dec s base)
      - B.pL q k none (l (-s.1,0,0)))
    refine ⟨a, fun t => ?_⟩
    have hi : P.foam σ none (dec s t) - P.foam σ none (dec s base) ∈ P.imageF k := by
      simp only [foam, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun x _ => (L x).diff _ _ _ k
    obtain ⟨v,hv,h₁⟩ := hi
    obtain ⟨b₁,rfl⟩ := (hF v).mp hv
    refine ⟨b₀ + b₁, ?_⟩
    have ht : (-s.1,a,b₀+b₁) = (-s.1,0,0) + (0,a,b₀) + (0,0,b₁) := by simp
    rw [ht, map_add, map_add, map_add, map_add, h₀, h₁]
    abel
  choose μ hμ using mask
  choose ν hν using hμ
  have front k z : P.tests σ k z none =
      B.pL q k none (l (0,E z + μ k (c z), F z + ν k (c z) (d z))) := by
    change B.pL q k none z.1 + P.foam σ none z.2 = _
    rw [← tag₁ z, ← tag₂ z, ← hν, ← map_add, ← map_add]
    simp
  refine ⟨{
    C := C
    D := D
    c := c
    d := d
    E := E
    F := F
    μ := μ
    ν := ν
    inj := by
      intro z z' hc hd hE hF'
      apply Prod.ext
      · rw [← tag₁ z, hc, hE, hF', tag₁]
      · rw [← tag₂ z, hc, hd, tag₂]
    front := fun k z z' ha hb => by rw [front, front, ha, hb]
    back := fun i k z z' hc hE => by
      have hf' : z.1 - z'.1 ∈ P.fRows := by
        rw [← tag₁ z, ← tag₁ z', hc, hE, ← map_sub, hF]
        exact ⟨F z - F z', by simp⟩
      have h : B.pL q k (some i) (z.1 - z'.1) = 0 := P.zero_B k _ hf' i
      change B.pL q k (some i) z.1 + 0 = B.pL q k (some i) z'.1 + 0
      rw [map_sub, sub_eq_zero] at h
      rw [h]
    cost := ?_
    hidden := by
      rw [logCard_pi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => (L x).hidden
  }⟩
  have u : logCard C' + logCard D ≤ logCard (B.M → ZMod q) + Nat.card B.M * (2 / q) := by
    rw [logCard_pi, logCard_pi, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun x _ => (L x).cost).trans ?_
    simp [logCard_fun, Nat.card_eq_fintype_card]
  rw [logCard_prod, logCard_prod, ← logCard_congr l.toEquiv, logCard_prod, logCard_prod]
  linarith only [u]
end Packet
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD 106: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support ===
section
namespace MvPolynomial
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)
lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h
lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h
lemma mem_support_add {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p + q).support) : e ∈ p.support ∨ e ∈ q.support := by
  classical
  exact Finset.mem_union.mp (support_add h)
lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)
lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)
open scoped Pointwise in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩
lemma mem_support_pow {p : MvPolynomial σ R} {n : ℕ} {e}
    (h : e ∈ (p ^ n).support) :
    ∃ d : Fin n → σ →₀ ℕ, (∀ i, d i ∈ p.support) ∧ ∑ i, d i = e := by
  rw [show p ^ n = ∏ _ : Fin n, p by simp] at h
  simpa using mem_support_prod h
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h
lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize MvPolynomial.coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    change e ∈ (eval₂Hom φ x (C a)).support → _
    rw [eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h
section Weight
variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}
lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h
lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h
end Weight
lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff
lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h
lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))
lemma as_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : p = ∑ d ∈ s, monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [notMem_support_iff.mp hd]
lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf
lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))
lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree
end MvPolynomial
end

-- === MOD 107: OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}
section
variable [CommMonoid R] [CommMonoid S]
public def monoEval (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun i n => x i ^ n)
lemma evalVec_eq (x : σ → R) (m : Mon σ d) : evalVec d x m = monoEval m.val x :=
  rfl
lemma monoEval_prod [Fintype σ] (m : σ →₀ ℕ) (x : σ → R) :
    monoEval m x = ∏ i, (x i) ^ m i :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)
@[simp]  lemma monoEval_zero (x : σ → R) : monoEval 0 x = 1 := by
  simp [monoEval]
lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]  lemma monoEval_single (i : σ) (n : ℕ) (x : σ → R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n := by
  simp [monoEval]
lemma monoEval_mul (m : σ →₀ ℕ) (x y : σ → R) :
    monoEval m (x * y) = monoEval m x * monoEval m y := by
  simp [monoEval, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]
lemma monoEval_mapDomain (f : σ → τ) (m : σ →₀ ℕ) (x : τ → R) :
    monoEval (Finsupp.mapDomain f m) x = monoEval m (x ∘ f) := by
  unfold monoEval
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma map_monoEval {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (m : σ →₀ ℕ) (x : σ → R) :
    f (monoEval m x) = monoEval m (fun i => f (x i)) := by
  simp [monoEval, map_finsuppProd]
end
open MvPolynomial
open scoped Matrix
variable [CommSemiring R] [CommSemiring S]
lemma monoEval_X (m : σ →₀ ℕ) :
    monoEval m X = monomial m (1 : R) := by
  rw [monomial_eq, map_one, one_mul, monoEval]
lemma bind₁_monomial_eq (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) (c : R) :
    bind₁ f (monomial m c) = C c * monoEval m f :=
  bind₁_monomial f m c
lemma bind₁_monomial_one (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) :
    bind₁ f (monomial m 1) = monoEval m f := by
  rw [bind₁_monomial_eq, map_one, one_mul]
lemma sum_monomial_coeff_on [Fintype I] (idx : I → σ →₀ ℕ)
    (hi : Function.Injective idx) (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ∑ i, monomial (idx i) (coeff (idx i) p) = p := by
  classical
  ext m
  by_cases hm : m ∈ Set.range idx
  · obtain ⟨i, rfl⟩ := hm
    rw [MvPolynomial.coeff_sum]; simp [coeff_monomial, hi.eq_iff]
  · have hne (i : I) : idx i ≠ m := fun h => hm ⟨i, h⟩
    have hz : coeff m p = 0 := notMem_support_iff.mp fun h => hm (hp _ h)
    rw [MvPolynomial.coeff_sum, hz]; exact Finset.sum_eq_zero fun i _ => by rw [coeff_monomial, if_neg (hne i)]
section subMat
variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)
lemma subMat_apply (i : I) (j : J) :
    subMat out inp f i j = coeff (inp j) (monoEval (out i) f) :=
  rfl
lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]
lemma subMat_X [DecidableEq J] (hi : Function.Injective inp) :
    subMat inp inp X = (1 : Matrix J J R) := by
  classical
  ext i j
  simp [subMat_apply, monoEval_X, coeff_monomial, hi.eq_iff, Matrix.one_apply]
public def ClosedOn : Prop :=
  ∀ i, ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp
lemma closedOn_X : ClosedOn (R := R) inp inp X := by
  classical
  intro i m hm
  rw [monoEval_X, mem_support_iff, coeff_monomial] at hm
  exact ⟨i, of_not_not fun h => hm (if_neg h)⟩
variable {out inp f}
lemma ClosedOn.map (h : ClosedOn out inp f) (φ : R →+* S) :
    ClosedOn out inp (fun i => map φ (f i)) := by
  intro i m hm
  rw [← map_monoEval] at hm
  exact h i m (support_map_subset _ _ hm)
lemma ClosedOn.bind (h : ClosedOn out inp f) {p : MvPolynomial τ R}
    (hp : ∀ m ∈ p.support, m ∈ Set.range out) :
    ∀ m ∈ (bind₁ f p).support, m ∈ Set.range inp := by
  intro m hm
  rw [p.as_sum, map_sum, mem_support_iff, coeff_sum] at hm
  obtain ⟨n, hn, hnm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨i, rfl⟩ := hp n hn
  rw [bind₁_monomial_eq, coeff_C_mul] at hnm
  exact h i m (mem_support_iff.mpr (right_ne_zero_of_mul hnm))
lemma ClosedOn.comp (h : ClosedOn out inp f) {inp' : K → υ →₀ ℕ}
    {g : σ → MvPolynomial υ R} (hg : ClosedOn inp inp' g) :
    ClosedOn out inp' (fun i => bind₁ g (f i)) := by
  intro i
  rw [← map_monoEval]
  exact hg.bind (h i)
lemma coeff_bind₁_of_support [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (f : τ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (bind₁ f p) = ∑ i, coeff (out i) p * coeff m (monoEval (out i) f) := by
  conv_lhs => rw [← sum_monomial_coeff_on out hi p hp]
  simp_rw [map_sum, coeff_sum, bind₁_monomial_eq, coeff_C_mul]
lemma coeff_vecMul_subMat [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R) :
    (fun i => coeff (out i) p) ᵥ* subMat out inp f =
      fun j => coeff (inp j) (bind₁ f p) := by
  funext j
  exact (coeff_bind₁_of_support hi hp f (inp j)).symm
variable [Fintype J]
lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)
lemma subMat_mul_apply_of_support (hi : Function.Injective inp) {i : I}
    (h : ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp)
    (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) (j : K) :
    (subMat out inp f * subMat inp inp' g) i j =
      subMat out inp' (fun k => bind₁ g (f k)) i j := by
  rw [subMat_apply, ← map_monoEval]
  exact (coeff_bind₁_of_support hi h g (inp' j)).symm
lemma subMat_mul_of_closed (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) :
    subMat out inp f * subMat inp inp' g = subMat out inp' (fun k => bind₁ g (f k)) := by
  ext i j
  exact subMat_mul_apply_of_support hi (h i) inp' g j
lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl
lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x
end subMat
section affine
variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)
lemma affine_eq :
    affine M b = M.map C *ᵥ X + C ∘ b :=
  rfl
lemma eval₂Hom_affine (φ : R →+* S) (x : σ → S) (i : τ) :
    eval₂Hom φ x (affine M b i) = (M.map φ *ᵥ x + φ ∘ b) i := by
  simp [affine, Matrix.mulVec, dotProduct]
lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i
lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]
lemma bind₁_affine (g : σ → MvPolynomial υ R) (i : τ) :
    bind₁ g (affine M b i) = (M.map C *ᵥ g) i + C (b i) :=
  eval₂Hom_affine M b C g i
lemma bind₁_affine_affine [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (i : τ) :
    bind₁ (affine N c) (affine M b i) =
      affine (M * N) (M *ᵥ c + b) i := by
  rw [bind₁_affine]
  simp [affine_eq, Matrix.mulVec_add, Matrix.map_mul, RingHom.map_mulVec,
    add_assoc]
lemma bind₁_affine_comp [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (p : MvPolynomial τ R) :
    bind₁ (affine N c) (bind₁ (affine M b) p) =
      bind₁ (affine (M * N) (M *ᵥ c + b)) p := by
  simp_rw [bind₁_bind₁, bind₁_affine_affine]
@[simp]  lemma affine_one [DecidableEq σ] :
    affine (1 : Matrix σ σ R) 0 = X := by
  funext i
  simp [affine, Matrix.one_apply]
lemma affine_diagonal [DecidableEq σ] (a : σ → R) :
    affine (Matrix.diagonal a) 0 = (C ∘ a) * X := by
  funext i
  simp [affine, Matrix.diagonal_apply, apply_ite C]
lemma monoEval_affine_diagonal [DecidableEq σ] (a : σ → R) (m : σ →₀ ℕ) :
    monoEval m (affine (Matrix.diagonal a) 0) = monomial m (monoEval m a) := by
  rw [affine_diagonal, monoEval_mul, Function.comp_def, ← map_monoEval, monoEval_X,
    C_mul_monomial, mul_one]
@[simp]  lemma coeff_zero_affine (i : τ) :
    coeff 0 (affine M b i) = b i := by
  classical
  simp [affine, MvPolynomial.coeff_sum, MvPolynomial.coeff_C, MvPolynomial.coeff_X]
@[simp]  lemma coeff_single_affine (i : τ) (j : σ) :
    coeff (Finsupp.single j 1) (affine M b i) = M i j := by
  classical
  have ne : 0 ≠ Finsupp.single j (1 : ℕ) := Ne.symm (by simp)
  simp [affine, MvPolynomial.coeff_sum, MvPolynomial.coeff_C, MvPolynomial.coeff_X, ne,
    (Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]
lemma mem_support_affine (i : τ) (m : σ →₀ ℕ) :
    m ∈ (affine M b i).support ↔
      (∃ j, m = Finsupp.single j 1 ∧ M i j ≠ 0) ∨ (m = 0 ∧ b i ≠ 0) := by
  classical
  rw [mem_support_iff]
  change coeff m (affine M b i) ≠ 0 ↔ _
  constructor
  · intro h
    by_cases hz : 0 = m
    · subst m
      rw [coeff_zero_affine] at h
      exact .inr ⟨rfl, h⟩
    by_cases hs : ∃ j, Finsupp.single j 1 = m
    · obtain ⟨j, rfl⟩ := hs
      rw [coeff_single_affine] at h
      exact .inl ⟨j, rfl, h⟩
    push_neg at hs
    simp [affine, MvPolynomial.coeff_sum, MvPolynomial.coeff_C, MvPolynomial.coeff_X, hz, hs] at h
  · rintro (⟨j, rfl, hj⟩ | ⟨rfl, hb⟩)
    · rwa [coeff_single_affine]
    · rwa [coeff_zero_affine]
lemma totalDegree_affine_le (i : τ) :
    (affine M b i).totalDegree ≤ 1 := by
  refine totalDegree_le_iff.mpr fun m hm => ?_
  rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩ <;> simp
lemma totalDegree_bind₁_affine_le (p : MvPolynomial τ R) :
    (bind₁ (affine M b) p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_bind₁_le (totalDegree_affine_le M b) p
end affine
lemma totalDegree_monoEval_le {f : τ → MvPolynomial σ R}
    (hf : ∀ i, (f i).totalDegree ≤ d) (m : τ →₀ ℕ) :
    (monoEval m f).totalDegree ≤ m.degree * d := by
  rw [← bind₁_monomial_one]
  exact (totalDegree_bind₁_le hf _).trans
    (Nat.mul_le_mul_right d (totalDegree_monomial_le _ _))
lemma totalDegree_le_iff_Mon {p : MvPolynomial σ R} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m ∈ Set.range (@Mon.val σ d) := by
  rw [totalDegree_le_iff]
  constructor
  · exact fun h m hm => ⟨⟨m, h m hm⟩, rfl⟩
  · intro h m hm
    obtain ⟨j, rfl⟩ := h m hm
    exact j.le
section affMat
variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)
lemma totalDegree_monoEval_affine_le (m : τ →₀ ℕ) :
    (monoEval m (affine M b)).totalDegree ≤ m.degree := by
  simpa using totalDegree_monoEval_le (totalDegree_affine_le M b) m
lemma closedOn_affine :
    ClosedOn (@Mon.val τ d) (@Mon.val σ d) (affine M b) :=
  fun m => totalDegree_le_iff_Mon.mp ((totalDegree_monoEval_affine_le M b m.val).trans m.le)
lemma affMat_apply (m : Mon τ d) (n : Mon σ d) :
    affMat d M b m n = coeff n.val (monoEval m.val (affine M b)) :=
  rfl
@[simp]  lemma affMat_one [DecidableEq σ] :
    affMat d (1 : Matrix σ σ R) 0 = 1 := by
  rw [affMat, affine_one, subMat_X _ Mon.val_injective]
lemma affMat_mul [Fintype υ] (N : Matrix σ υ R) (c : σ → R) :
    affMat d M b * affMat d N c = affMat d (M * N) (M *ᵥ c + b) := by
  unfold affMat
  rw [subMat_mul_of_closed Mon.val_injective (closedOn_affine d M b)]
  simp_rw [bind₁_affine_affine]
lemma affMat_mul_linear [Fintype υ] (N : Matrix σ υ R) :
    affMat d (M * N) 0 = affMat d M 0 * affMat d N 0 := by
  simp [affMat_mul]
lemma map_affMat (φ : R →+* S) :
    (affMat d M b).map φ = affMat d (M.map φ) (φ ∘ b) := by
  simp_rw [affMat, map_subMat, map_affine]
lemma map_affMat_linear (φ : R →+* S) :
    (affMat d M 0).map φ = affMat d (M.map φ) 0 := by
  rw [map_affMat]
  congr
  ext; simp
lemma map_affMat_apply {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (m : Mon τ d) (n : Mon σ d) :
    φ (affMat d M b m n) = affMat d (M.map φ) (φ ∘ b) m n :=
  congrFun (congrFun (map_affMat d M b (φ : R →+* S)) m) n
lemma affMat_diagonal [DecidableEq σ] (a : σ → R) :
    affMat d (Matrix.diagonal a) 0 = Matrix.diagonal (evalVec d a) := by
  ext m n
  simp [affMat_apply, monoEval_affine_diagonal, coeff_monomial, Matrix.diagonal_apply,
    evalVec_eq, Mon.val_injective.eq_iff]
lemma affMat_mulVec_evalVec (x : σ → R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b) := by
  have h := subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h
lemma affMat_mulVec_evalVec_linear (x : σ → R) :
    affMat d M 0 *ᵥ evalVec d x = evalVec d (M *ᵥ x) := by
  rw [affMat_mulVec_evalVec, add_zero]
lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m
variable {d} [Finite τ]
lemma coeffVec_bind₁_affine {p : MvPolynomial τ R} (hp : p.totalDegree ≤ d) :
    coeffVec d (bind₁ (affine M b) p) = coeffVec d p ᵥ* affMat d M b :=
  (coeff_vecMul_subMat Mon.val_injective (totalDegree_le_iff_Mon.mp hp) _ _).symm
lemma bind₁_affine_fromCoeffs (c : Mon τ d → R) :
    bind₁ (affine M b) (fromCoeffs c) = fromCoeffs (c ᵥ* affMat d M b) := by
  apply coeffVec_ext ((totalDegree_bind₁_affine_le M b _).trans (totalDegree_fromCoeffs c))
    (totalDegree_fromCoeffs _)
  rw [coeffVec_bind₁_affine M b (totalDegree_fromCoeffs c),
    coeffVec_fromCoeffs, coeffVec_fromCoeffs]
end affMat
section Weight
lemma mem_support_monoEval_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i, ∀ n ∈ (f i).support, r (Finsupp.single i 1) n)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m f).support) :
    r m n := by
  rw [← bind₁_monomial_one] at h
  obtain ⟨k, hk, hk'⟩ := mem_support_bind₁_rel r h0 hadd hf h
  rwa [← eq_of_mem_support_monomial hk]
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma mem_support_monoEval_affine_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    (hM : ∀ i j, M i j ≠ 0 → r (Finsupp.single i 1) (Finsupp.single j 1))
    (hb : ∀ i, b i ≠ 0 → r (Finsupp.single i 1) 0)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m (affine M b)).support) :
    r m n := by
  refine mem_support_monoEval_rel r h0 hadd (fun i k hk => ?_) h
  rcases (mem_support_affine ..).mp hk with ⟨j, rfl, hj⟩|⟨rfl, h⟩
  · exact hM i j hj
  · exact hb i h
variable {W : Type*} [AddCommMonoid W] (w : τ → W) (v : σ → W)
lemma weight_eq_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n = Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n = Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact congrArg₂ (· + ·) h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_eq_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val = Finsupp.weight w m.val :=
  weight_eq_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
variable [Preorder W] [IsOrderedAddMonoid W]
lemma weight_le_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≤ Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n ≤ Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact add_le_add h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_le_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≤ Finsupp.weight w m.val :=
  weight_le_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma weight_ge_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≥ Finsupp.weight w m :=
  weight_le_of_mem_support_monoEval_affine (W := Wᵒᵈ) w v hM hb h
lemma weight_ge_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≥ Finsupp.weight w m.val :=
  weight_ge_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma degree_le_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M b m n ≠ 0) : n.val.degree ≤ m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_le_of_affMat _ _ (by simp) (by simp) h
lemma degree_eq_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M 0 m n ≠ 0) : n.val.degree = m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_eq_of_affMat _ _ (by simp) (by simp) h
end Weight
end OAI.NumberTheory.Transcendence.PolyAction
namespace OAI.NumberTheory.Transcendence.AGL
open Matrix PolyAction
variable {ι R S : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
variable (d : ℕ)
public def sym : AGL ι R →* GL (Mon ι d) R :=
  MonoidHom.toHomUnits {
    toFun := fun g => affMat d g.lin.val g.offset
    map_one' := affMat_one d
    map_mul' := fun g h => (affMat_mul d g.lin.val g.offset h.lin.val h.offset).symm
  }
lemma val_sym (g : AGL ι R) :
    (sym d g).val = affMat d g.lin.val g.offset := rfl
lemma map_sym (φ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map φ (sym d g) = sym d (map φ g) :=
  Units.ext (map_affMat d g.lin.val g.offset φ)
lemma map_val_sym (φ : R →+* S) (g : AGL ι R) :
    (sym d g).val.map φ = (sym d (map φ g)).val :=
  map_affMat d g.lin.val g.offset φ
lemma sym_mulVec_evalVec (g : AGL ι R) (x : ι → R) :
    (sym d g).val *ᵥ evalVec d x = evalVec d (g.act x) :=
  affMat_mulVec_evalVec d g.lin.val g.offset x
open MvPolynomial (aeval X)
variable (ι) in
public def symPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.lin i j)) (fun i => X (.offset i))
lemma aeval_symPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symPoly ι d m n) = (sym d g).val m n := by
  simp only [symPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symPoly (g : AGL ι R) :
    (symPoly ι d).map (aeval g.coord) = (sym d g).val :=
  Matrix.ext (aeval_symPoly d g)
variable (ι) in
public def symInvPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.linInv i j)) (fun i => X (.offsetInv i))
lemma aeval_symInvPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symInvPoly ι d m n) = (sym d g⁻¹).val m n := by
  simp only [symInvPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symInvPoly (g : AGL ι R) :
    (symInvPoly ι d).map (aeval g.coord) = (sym d g⁻¹).val :=
  Matrix.ext (aeval_symInvPoly d g)
end OAI.NumberTheory.Transcendence.AGL
end
end

-- === MOD 108: OAI.NumberTheory.Transcendence.Exponential.Probe.Global ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
namespace Shiftable
variable {X Y : Type*} [AddGroup Y] {f : X → Y}
theorem uniform [Finite X] [Finite Y] (h : Shiftable f) :
    ∃ e : X ≃ Y × Fin (Nat.card X / Nat.card Y), ∀ x, (e x).1 = f x := by
  let Z := {x // f x = 0}
  choose g hg using fun y => h (-y)
  let s (y : Y) : {x // f x = y} ≃ Z :=
    (g y).subtypeEquiv fun x => by rw [hg, ← sub_eq_add_neg, sub_eq_zero]
  let t := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv s)
  have hc : Nat.card X = Nat.card Y * Nat.card Z := (Nat.card_congr t).trans (Nat.card_prod _ _)
  rw [Nat.div_eq_of_eq_mul_right Nat.card_pos hc]
  exact ⟨t.trans (.prodCongr (.refl _) (Finite.equivFin Z)), fun _ => rfl⟩
theorem reference {B : Board} {pad : B.Pad}
    (h : ∀ k, Shiftable fun z i => B.reads pad i k z) : B.Reference pad := by
  choose e he using fun k => uniform (h k)
  exact ⟨_, Nat.zero_lt_of_lt (e 0 0).2.isLt, fun k => ⟨e k, fun z i => congrFun (he k z) i⟩⟩
end Shiftable
namespace Board
variable {I : Type}
public structure CRT (B : Board) (p : I → Nat.Primes) where
  iso : ZMod B.n ≃+* ((i : I) → ZMod (p i))
namespace CRT
variable {B : Board} {p : I → Nat.Primes} (R : B.CRT p)
public def red (i : I) : ZMod B.n →+* ZMod (p i) :=
  (Pi.evalRingHom _ i).comp R.iso.toRingHom
theorem ext_red (x y) (h : ∀ i, R.red i x = R.red i y) : x = y :=
  R.iso.injective (funext h)
theorem red_symm (i : I) (x) : R.red i (R.iso.symm x) = x i :=
  congrFun (R.iso.apply_symm_apply x) i
theorem lift_unit (u : (i : I) → (ZMod (p i))ˣ) :
    ∃ v : (ZMod B.n)ˣ, ∀ i, R.red i v = u i := by
  let w : ((i : I) → ZMod (p i))ˣ :=
    ⟨fun i => u i, fun i => (u i).inv, funext fun i => (u i).mul_inv, funext fun i => (u i).inv_mul⟩
  exact ⟨Units.mapEquiv R.iso.symm.toMulEquiv w, fun i => R.red_symm i w⟩
theorem exists_crt [Fintype I] (hp : Function.Injective p)
    (hn : B.n = ∏ i, (p i : ℕ)) : Nonempty (B.CRT p) := by
  refine ⟨⟨(ZMod.ringEquivCongr hn).trans (ZMod.prodEquivPi _ ?_)⟩⟩
  intro i j hij
  exact (Nat.coprime_primes (p i).2 (p j).2).mpr fun h => hij (hp (Subtype.ext h))
public def split : B.Label ≃ ((i : I) → B.Tag (p i)) where
  toFun z i := (R.red i ∘ z.1, R.red i ∘ z.2)
  invFun t := (fun a => R.iso.symm (fun i => (t i).1 a), fun a => R.iso.symm (fun i => (t i).2 a))
  left_inv _ := Prod.ext (funext fun _ => R.iso.symm_apply_apply _)
    (funext fun _ => R.iso.symm_apply_apply _)
  right_inv _ := funext fun _ => Prod.ext (funext fun _ => R.red_symm ..)
    (funext fun _ => R.red_symm ..)
public def decomp : B.Sig ≃ (B.Cell → (i : I) → B.Tag (p i)) :=
  Equiv.piCongrRight fun _ => R.split
variable {Γ : Type} [One Γ] (P : (i : I) → B.Packet (p i) Γ)
public def pad (σ : Γ) : B.Pad :=
  fun j t a => R.iso.symm (fun i => (P i).foam σ j (R.red i ∘ t) a)
theorem red_pad (σ i j t) :
    R.red i ∘ R.pad P σ j t = (P i).foam σ j (R.red i ∘ t) :=
  funext fun _ => R.red_symm ..
theorem red_reads (σ i j k z c a) :
    R.red i (B.reads (R.pad P σ) j k z c a) =
      (P i).tests σ k (R.decomp z c i) j a := by
  rw [reads, probe, Pi.add_apply, map_add, RingHom.map_vecMul]
  simp only [Matrix.map_map, Function.comp_def, map_intCast]
  exact congrArg₂ _ rfl (R.red_symm ..)
theorem reference : B.Reference (R.pad P 1) := by
  apply Shiftable.reference
  intro k y
  choose e he using fun c i =>
    (P i).tests_shiftable k (fun j a => R.red i (y j c a))
  let f := Equiv.piCongrRight fun c => Equiv.piCongrRight (e c)
  let g := R.decomp.trans (f.trans R.decomp.symm)
  refine ⟨g, fun z => ?_⟩
  funext j c a
  apply R.ext_red
  intro i
  have hg : R.decomp (g z) = f (R.decomp z) := R.decomp.apply_symm_apply _
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, map_add, red_reads, red_reads, hg]
  exact congrFun (congrFun (he c i _) j) a
open Braid Packet
include R in
theorem pack_digs (hc : Even (Nat.card B.Cell)) (e : ℕ) :
    ∃ (j : ℕ) (_ : (B.Cell → (i : I) → Rack (p i) e) ≃+ Digs B.n j),
      logCard (Digs B.n j) = Nat.card B.Cell * (e * Real.log B.n) := by
  obtain ⟨m,hm⟩ := hc
  let j := m * e
  let vals := (i : I) → ZMod (p i)
  let swap : ((i : I) → Rack (p i) e) ≃+ (Fin e → vals) :=
    { Equiv.piComm _ with map_add' := fun _ _ => rfl }
  let uncurry : (B.Cell → Fin e → vals) ≃+ (B.Cell × Fin e → vals) :=
    { (Equiv.curry ..).symm with map_add' := fun _ _ => rfl }
  let reindex : (B.Cell × Fin e) ≃ (Fin j × Bool) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, hm, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
      dsimp [j]; ring)
  let pair : (Fin j × Bool → ZMod B.n) ≃+ Digs B.n j :=
    { (Equiv.curry ..).trans (.piCongrRight fun _ => Equiv.boolArrowEquivProd _) with
      map_add' := fun _ _ => rfl }
  refine ⟨j, (.trans (.piCongrRight fun _ => swap) (.trans uncurry
    (.trans (.arrowCongr reindex R.iso.symm.toAddEquiv) pair))), ?_⟩
  rw [logCard_digs, hm]
  dsimp [j]; push_cast; ring
end CRT
variable [Fintype I]
public structure Budget (B : Board) (p : I → Nat.Primes) (C f : ℕ) : Prop where
  valid : B.Valid
  even_cells : Even (Nat.card B.Cell)
  prime_low (i) : max 2 B.L < (p i : ℕ)
  width : f + Nat.card B.M ≤ Nat.card B.W
  padding :
    (Nat.card B.Cell : ℝ) * (∑ i, Nat.card B.M * ((2 : ℝ) / (p i : ℕ))) ≤
      (B.s : ℝ) ^ (-30 : ℤ)
  follower :
    (Nat.card B.Cell : ℝ) * ((Nat.card B.M + (f : ℝ)) * Real.log B.n) ≤
      B.payloadA + B.N / (B.s : ℝ)^30
  saving :
    B.N / (B.s : ℝ)^2 ≤ Nat.card B.Cell *
      ((Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) * Real.log 2)
  cover : (B.s : ℝ)⁻¹ ≤ (C : ℝ)⁻¹ / 2
namespace CRT
open Braid Packet
variable {B : Board} {p : I → Nat.Primes} (R : B.CRT p)
variable {Γ : Type} [One Γ] (P : (i : I) → B.Packet (p i) Γ)
theorem logCard_cell (B : Board) (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    logCard (B.Cell → (i : I) → X i) = Nat.card B.Cell * ∑ i, logCard (X i) := by
  rw [logCard_fun, logCard_pi]
theorem masked {C f : ℕ} (h : B.Budget p C f)
    (hf : ∀ i, (P i).F.card = f) (σ : Γ)
    (hw : (Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) ≤
      ∑ i, ∑ x, (P i).win σ x) :
    B.Masked (R.pad P σ) := by
  classical
  obtain ⟨j,u,hu⟩ := R.pack_digs h.even_cells (Nat.card B.M)
  obtain ⟨l,v,hv⟩ := R.pack_digs h.even_cells f
  let L i := Classical.choice ((P i).codec (h.prime_low i) rfl (hf i) h.width σ)
  let M : Mask B.n B.Sig B.Slot := {
    C := B.Cell → (i : I) → (L i).C
    D := B.Cell → (i : I) → (L i).D
    e := j
    f := l
    c z a i := (L i).c (R.decomp z a i)
    d z a i := (L i).d (R.decomp z a i)
    E z := u (fun a i => (L i).E (R.decomp z a i))
    F z := v (fun a i => (L i).F (R.decomp z a i))
    μ k s := u (fun a i => (L i).μ k (s a i))
    ν k s t := v (fun a i => (L i).ν k (s a i) (t a i))
    inj := by
      intro z z' hz
      simp only [Prod.mk.injEq] at hz
      obtain ⟨hc,hd,he,hf'⟩ := hz
      apply R.decomp.injective
      funext a i
      exact (L i).inj (congrFun (congrFun hc a) i) (congrFun (congrFun hd a) i)
        (congrFun (congrFun (u.injective he) a) i)
        (congrFun (congrFun (v.injective hf') a) i)
  }
  refine ⟨M, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  ·
    dsimp only [M]
    rw [← logCard_congr u.toEquiv, ← logCard_congr v.toEquiv, logCard_congr R.decomp]
    simp only [logCard_cell, ← mul_add, ← Finset.sum_add_distrib]
    refine le_trans ?_ (add_le_add le_rfl h.padding)
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (L i).cost) (Nat.cast_nonneg _)
  ·
    dsimp only [M]
    rw [hu, hv, ← mul_add, ← add_mul]
    exact h.follower
  ·
    dsimp only [M]
    rw [logCard_cell]
    simp only [Codec.hidden, ← Finset.sum_mul]
    refine h.saving.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by norm_num))
  ·
    intro k z z' hz
    funext a b
    apply R.ext_red
    intro i
    rw [red_reads, red_reads]
    simp only [Mask.front, M, Prod.mk.injEq, ← map_add] at hz
    exact congrFun ((L i).front k _ _
      (congrFun (congrFun (u.injective hz.1) a) i)
      (congrFun (congrFun (v.injective hz.2) a) i)) b
  ·
    intro m k z z' hz
    funext a b
    apply R.ext_red
    intro i
    rw [red_reads, red_reads]
    simp only [Mask.back, M, Prod.mk.injEq] at hz
    exact congrFun ((L i).back m k _ _
      (congrFun (congrFun hz.1 a) i)
      (congrFun (congrFun (u.injective hz.2) a) i)) b
end CRT
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter Arith
section
open MeasureTheory
open scoped Often
variable {I : Type} [Fintype I] [Nonempty I]
theorem simultaneous {δ : ℝ} (hδ : 0 < δ)
    (s : I → Set GQ) (hs : ∀ i, IsClopen (s i)) (hm : ∀ i, δ ≤ haarGQ.real (s i)) :
    Often (δ / 2) fun g =>
      (Nat.card I : ℝ) * (δ / 2) ≤ ∑ i, (s i).indicator (1 : GQ → ℝ) g := by
  let m : ℝ := Nat.card I
  have hp : 0 < m := Nat.cast_pos.mpr Nat.card_pos
  let F (g : GQ) : ℝ := ∑ i, (s i).indicator 1 g
  let a := m * (δ / 2)
  let U := {g | a ≤ F g}
  have hU : IsClopen U := by
    let N (g : GQ) : ℕ := ∑ i, (s i).indicator 1 g
    have hN : Continuous N :=
      continuous_finsetSum _ fun i _ => (hs i).continuous_indicator continuous_const
    have hNF g : (N g : ℝ) = F g := by simp [N, F, Set.indicator]
    have hEq : U = N ⁻¹' {n | a ≤ (n : ℝ)} := by ext; simp [U, hNF]
    rw [hEq]
    exact (isClopen_discrete _).preimage hN
  refine ⟨U, hU, ?_, fun _ => id⟩
  have hsum : m*δ ≤ a + m*haarGQ.real U := by
    have hi i : Integrable ((s i).indicator (1 : GQ → ℝ)) haarGQ :=
      (integrable_const _).indicator (hs i).isOpen.measurableSet
    have ht : Integrable (fun g => m * U.indicator 1 g) haarGQ :=
      ((integrable_const _).indicator hU.isOpen.measurableSet).const_mul _
    calc
      _ = ∑ _i : I, δ := by simp [m, Nat.card_eq_fintype_card]
      _ ≤ ∫ g, F g ∂haarGQ := by
        unfold F
        rw [integral_finsetSum _ fun i _ => hi i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_indicator_one (hs i).isOpen.measurableSet]
        exact hm i
      _ ≤ ∫ g, a + m * U.indicator 1 g ∂haarGQ := by
        refine integral_mono (integrable_finsetSum _ fun i _ => hi i)
          ((integrable_const a).add ht) ?_
        intro g
        change F g ≤ a + _
        by_cases h : g ∈ U
        · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
          apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ a by unfold a; positivity))
          have : m = ∑ _i : I, (1 : ℝ) := by simp [m, Nat.card_eq_fintype_card]
          rw [this]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : g ∈ s i <;> simp [h]
        · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
          exact le_of_not_ge h
      _ = _ := by
        rw [integral_add (integrable_const a) ht, integral_const, integral_const_mul,
          integral_indicator_one hU.isOpen.measurableSet]
        simp
  apply le_of_mul_le_mul_left _ hp
  unfold a at hsum
  linarith only [hsum]
end
namespace Board
open PolyAction
open scoped Matrix
variable {B : Board}
theorem foam_covariant {Γ : Type} [One Γ] {q : ℕ} [NeZero q] {P : B.Packet q Γ}
    {S : Lift.Seed B} {g : GK S.F} {τ : (ZMod q)ˣ} {σ : Γ}
    (h : ∀ x,
      S.Rel g τ none (P.d 1 x) (P.d σ x) ∧
      S.Rel g τ none (P.b 1 x) (P.b σ x)) (j t) :
    S.Rel g τ j (P.foam 1 j t) (P.foam σ j t) := by
  intro a
  cases j with
  | some j => simp [Packet.foam]
  | none =>
    simp only [Packet.foam, Matrix.sum_vecMul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Packet.tooth, Matrix.add_vecMul, Matrix.smul_vecMul,
      (h x).1 a, (h x).2 a, smul_add]
    rw [smul_comm (t x), smul_comm (t x ^ 2)]
namespace CRT
variable {I : Type} {p : I → Nat.Primes} (R : B.CRT p) (S : Lift.Seed B)
theorem red_int {A D : Type} (M : Matrix A D ℤ) (i : I) :
    (M.map (Int.castRingHom (ZMod B.n))).map (R.red i) =
      M.map (Int.castRingHom (ZMod (p i))) := by
  ext a d
  exact map_intCast (R.red i) _
include R in
theorem activates (h : ∀ i, ∃ κ : (ZMod (p i))ˣ, S.Activates κ) :
    ∃ κ : (ZMod B.n)ˣ, S.Activates κ := by
  choose u hu using h
  obtain ⟨κ,hκ⟩ := R.lift_unit u
  refine ⟨κ, ?_⟩
  intro j a
  funext b
  apply R.ext_red
  intro i
  rw [RingHom.map_mulVec, red_int]
  simp only [Function.comp_def, map_evalVec, map_intCast]
  rw [hu i j a]
  by_cases he : b = a
  · rw [he, Pi.single_eq_same, Pi.single_eq_same, hκ]
  · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, map_zero]
theorem red_gal (g : GK S.F) (i) :
    (S.V.galMod B.n g)⁻¹.val.map (R.red i) = (S.V.galMod (p i) g)⁻¹.val := by
  ext a b
  exact DFunLike.congr_fun (ZHat.eq_mod _ ((R.red i).comp (ZHat.mod B.n)))
    ((S.V.gal g)⁻¹.val a b)
theorem pad_covariant {Γ : Type} [One Γ]
    {P : (i : I) → B.Packet (p i) Γ} {σ : Γ} {g : GK S.F}
    (h : ∀ i, ∃ τ : (ZMod (p i))ˣ, ∀ x,
      S.Rel g τ none ((P i).d 1 x) ((P i).d σ x) ∧
      S.Rel g τ none ((P i).b 1 x) ((P i).b σ x)) :
    ∃ τ : (ZMod B.n)ˣ, ∀ j t, S.Rel g τ j (R.pad P 1 j t) (R.pad P σ j t) := by
  choose u hu using h
  obtain ⟨τ,hτ⟩ := R.lift_unit u
  refine ⟨τ, ?_⟩
  intro j t a
  funext m
  apply R.ext_red
  intro i
  have inner (y) :
      R.red i ∘ (R.pad P y j t ᵥ* (S.M j a).map (Int.castRingHom (ZMod B.n))) =
        (P i).foam y j (R.red i ∘ t) ᵥ*
          (S.M j a).map (Int.castRingHom (ZMod (p i))) := by
    funext a'
    rw [Function.comp_apply, RingHom.map_vecMul, red_pad, red_int]
  rw [RingHom.map_vecMul, inner, map_affMat_linear, red_gal, Pi.smul_apply, smul_eq_mul,
    map_mul, hτ, ← Function.comp_apply (f := R.red i), inner]
  exact congrFun (foam_covariant (hu i) j _ a) m
variable [Fintype I] {C f : ℕ} {Γ : Subgroup GQ}
theorem wins (h : B.Budget p C f) (P : (i : I) → B.Packet (p i) Γ)
    (hp : ∀ i x, Often (C : ℝ)⁻¹ fun g => ∃ hg : g ∈ Γ, (P i).Good ⟨g,hg⟩ x) :
    Often (B.s : ℝ)⁻¹ fun g => ∃ hg : g ∈ Γ,
      (Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) ≤
        ∑ i, ∑ x, (P i).win ⟨g,hg⟩ x := by
  have hspos : 0 < (B.s : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hδ : 0 < (C : ℝ)⁻¹ :=
    by linarith only [h.cover, inv_pos.mpr hspos]
  have : Nonempty (I × B.M) := by
    rw [← Finite.card_pos_iff]
    by_contra! e
    have ez : (Nat.card I : ℝ) * Nat.card B.M = 0 := by
      rw [← Nat.cast_mul, ← Nat.card_prod, Nat.eq_zero_of_le_zero e, Nat.cast_zero]
    have hs := h.saving
    rw [ez, zero_mul, zero_mul, mul_zero] at hs
    exact (div_pos h.valid.N_pos (by positivity)).not_ge hs
  choose s hs hm hgood using fun w : I × B.M => hp w.1 w.2
  refine (simultaneous hδ s hs hm).mono h.cover fun g hg => ?_
  have hΓ : g ∈ Γ := by
    by_contra hbad
    have hzero w : g ∉ s w := by
      intro hx
      obtain ⟨hΓ,-⟩ := hgood w g hx
      exact hbad hΓ
    rw [Finset.sum_eq_zero fun w _ => Set.indicator_of_notMem (hzero w) _] at hg
    exact (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (half_pos hδ)).not_ge hg
  refine ⟨hΓ, ?_⟩
  rw [Nat.card_prod, Nat.cast_mul, Fintype.sum_prod_type] at hg
  refine hg.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_)
  by_cases e : g ∈ s (i,x)
  · obtain ⟨hΓ',hok⟩ := hgood _ _ e
    rw [Set.indicator_of_mem e, Pi.one_apply, Packet.win, if_pos hok]
  · rw [Set.indicator_of_notMem e, Packet.win]
    split <;> norm_num
include R in
theorem lift (h : B.Budget p C f) (hF : Γ ≤ GK S.F) (hK : Γ ≤ GK S.K)
    (ha : ∀ i, Admits S Γ hF (p i) C f) :
    (∃ κ : (ZMod B.n)ˣ, S.Activates κ) ∧ ∃ pad, B.Reference pad ∧ S.Saves pad := by
  choose P hf hp hrel using fun i => (ha i).2
  refine ⟨R.activates S (fun i => (ha i).1), R.pad P 1, R.reference P, ?_⟩
  refine (wins h P hp).mono le_rfl ?_
  rintro g ⟨hg,hw⟩
  obtain ⟨τ,hτ⟩ := R.pad_covariant S (fun i => hrel i ⟨g,hg⟩)
  exact ⟨hK hg, hF hg, _, τ, R.masked P h hf ⟨g,hg⟩ hw, hτ⟩
end CRT
end Board
public structure Kit where
  n : ℕ
  m : ℕ
  U : ℕ
  r : ℕ
  c : ℕ
  [nz_n : NeZero n]
  [nz_m : NeZero m]
  [nz_U : NeZero U]
  [nz_r : NeZero r]
  [nz_c : NeZero c]
public instance (K : Kit) : NeZero K.n := K.nz_n
public instance (K : Kit) : NeZero K.m := K.nz_m
public instance (K : Kit) : NeZero K.U := K.nz_U
public instance (K : Kit) : NeZero K.r := K.nz_r
public instance (K : Kit) : NeZero K.c := K.nz_c
public def Board.expand (B : Board) (K : Kit) : Board :=
  { B with
    n := K.n
    m := K.m
    U := K.U
    r := K.r
    c := K.c
    nz_n := inferInstance
    nz_m := inferInstance
    nz_U := inferInstance
    nz_r := inferInstance
    nz_c := inferInstance }
public def Supply : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (C : ℕ),
    ∃ᶠ s : ℕ in atTop,
      ∀ (B : Board), B.s = s → ∀ e d d', B.Model C e d d' →
        ∃ (I : Type) (_ : Fintype I) (p : I → Nat.Primes) (K : Kit),
          Function.Injective p ∧
          (∀ i, Real.log (p i : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) ∧
            Nonempty (E →+* ℚ_[p i])) ∧
          K.n = ∏ i, (p i : ℕ) ∧
          (B.expand K).Budget p C (e*d')
theorem NoPacket.assemblyStep (setup : Supply) (lift : Lift.NoLift) : NoPacket := by
  intro E _ C
  refine ((setup E C).and_eventually lift).mono ?_
  rintro s ⟨hs,hl⟩ B hs' e d d' hm S Γ hF hK ha
  obtain ⟨I,_,p,K,hp,hpr,hn,h⟩ := hs B hs' e d d' hm
  obtain ⟨R⟩ := Board.CRT.exists_crt (B := B.expand K) hp hn
  let S' : Lift.Seed (B.expand K) := { S with }
  have ha' (i : I) : Admits S' Γ hF (p i) C (e*d') := by
    obtain ⟨act,P,hP⟩ := ha _ (hpr i).1 (hpr i).2.some
    exact ⟨act, { P with }, hP⟩
  obtain ⟨⟨κ,hκ⟩,pad,hpad,hsave⟩ := R.lift S' h hF hK ha'
  exact hl (B.expand K) hs' h.valid S' κ hκ pad hpad hsave
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD 109: OAI.NumberTheory.Transcendence.Exponential.Probe.Numeric ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter
open Real (exp log)
public def Windows : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (D : ℕ),
    ∃ᶠ s : ℕ in atTop, ∃ S : Finset Nat.Primes, s^D ≤ S.card ∧
      ∀ p ∈ S, log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) ∧ Nonempty (E →+* ℚ_[p])
namespace Board
public def width (e : ℕ) : ℕ := 2 * e^2 + e + 1
theorem width_mono : Monotone width := fun _ _ h => by unfold width; gcongr
public structure Large (C s : ℕ) : Prop where
  abs : (10610 : ℝ) ≤ s
  coeff : 2*C ≤ s
  margin : (width C : ℝ) * 4 * C ≤ s * log 2
  room : ((s : ℝ)^C)^10610 ≤ exp s
theorem large (C : ℕ) : ∀ᶠ s in atTop, Large C s := by
  have t : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop 10610), eventually_ge_atTop (2*C),
    t.eventually (eventually_ge_atTop ((width C : ℝ) * 4 * C / log 2)),
    ((Real.tendsto_exp_div_pow_atTop (C*10610)).comp t).eventually (eventually_ge_atTop 1)]
    with s h1 h2 h3 h4
  change 10610 ≤ (s : ℝ) at h1
  have hs : 0 < (s : ℝ) := by linarith only [h1]
  refine ⟨h1,h2,(div_le_iff₀ (Real.log_pos (by norm_num))).mp h3,?_⟩
  rw [← pow_mul]
  exact (one_le_div (pow_pos hs _)).mp h4
public structure Plan (B : Board) (C e d d' : ℕ) : Prop extends Model B C e d d', Large C B.s where
  row : B.r = 2 * B.b^10000
  col : B.c = B.b^500
  dvd : B.m ∣ B.n
  pay : log B.m ∈ Set.Icc ((B.b : ℝ)^100 * B.s) ((B.b : ℝ)^100 * (2 * B.s))
  rail : log B.U - log B.m ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))
  last : log B.n - log B.U ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))
public abbrev Index (t : ℕ) :=
  (Fin (t^100) ⊕ Fin (t^50)) ⊕ Fin (t^50)
theorem card_index (t : ℕ) :
    (Nat.card (Index t) : ℝ) = (t : ℝ)^100 + (t : ℝ)^50 + (t : ℝ)^50 := by
  simp [Index, Nat.card_eq_fintype_card]
theorem card_index_le {t : ℕ} (ht : 3 ≤ (t : ℝ)) :
    (Nat.card (Index t) : ℝ) ≤ (t : ℝ)^101 := by
  have ht1 : 1 ≤ (t : ℝ) := by linarith
  rw [card_index, pow_succ (t : ℝ) 100]
  linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg t) 100),
    pow_le_pow_right₀ ht1 (show 50 ≤ 100 by decide)]
namespace Plan
variable {B : Board} {C e d d' : ℕ} (P : B.Plan C e d d')
include P
theorem s1 : 1 ≤ (B.s : ℝ) := by linarith only [P.abs]
theorem s0 : 0 < (B.s : ℝ) := zero_lt_one.trans_le P.s1
theorem sbPow {k : ℕ} (hk : k ≤ 100000000) : (B.s : ℝ)^k ≤ (B.b : ℝ) :=
  (pow_le_pow_right₀ P.s1 hk).trans (by exact_mod_cast P.b_low)
theorem sb : (B.s : ℝ) ≤ (B.b : ℝ) := (pow_one (B.s : ℝ)).symm.trans_le (P.sbPow (by decide))
theorem sb6 : 6 * (B.s : ℝ) ≤ (B.b : ℝ) := calc
  _ ≤ (B.s : ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [P.abs]) P.s0.le
  _ ≤ (B.b : ℝ) := P.sbPow (by decide)
theorem b1 : 1 ≤ (B.b : ℝ) := P.s1.trans P.sb
theorem b2 : 2 ≤ (B.b : ℝ) := by linarith only [P.abs, P.sb]
theorem b0 : 0 < (B.b : ℝ) := zero_lt_one.trans_le P.b1
theorem bmono {i j : ℕ} (h : i ≤ j) : (B.b : ℝ)^i ≤ (B.b : ℝ)^j := pow_le_pow_right₀ P.b1 h
theorem bExp : (B.b : ℝ)^10610 ≤ exp (B.s : ℝ) :=
  (pow_le_pow_left₀ P.b0.le (show (B.b : ℝ) ≤ (B.s : ℝ)^C by exact_mod_cast P.b_high) 10610).trans P.room
theorem pay_low : (B.b : ℝ)^100 ≤ log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.pay.1
theorem pay_pos : 0 < log B.m := (pow_pos P.b0 _).trans_le P.pay_low
theorem rail_low : (B.b : ℝ)^50 ≤ log B.U - log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.rail.1
theorem last_low : (B.b : ℝ)^50 ≤ log B.n - log B.U :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.last.1
theorem mu : log B.m < log B.U := sub_pos.mp ((pow_pos P.b0 _).trans_le P.rail_low)
theorem un : log B.U < log B.n := sub_pos.mp ((pow_pos P.b0 _).trans_le P.last_low)
theorem n_low : (B.b : ℝ)^100 ≤ log B.n := P.pay_low.trans (P.mu.trans P.un).le
theorem n_pos : 0 < log B.n := P.pay_pos.trans (P.mu.trans P.un)
theorem nHigh : log B.n ≤ (B.b : ℝ)^101 := calc
  _ ≤ (B.b : ℝ)^100 * (6 * (B.s : ℝ)) := by
    have h : (B.b : ℝ)^50 * (2 * (B.s : ℝ)) ≤ (B.b : ℝ)^100 * (2 * (B.s : ℝ)) :=
      mul_le_mul_of_nonneg_right (P.bmono (by decide)) (by positivity)
    linarith only [P.pay.2, P.rail.2, P.last.2, h]
  _ ≤ _ := by rw [pow_succ (B.b : ℝ) 100]; gcongr; exact P.sb6
theorem gap : log B.n - log B.m ≤ (B.b : ℝ)^60 := calc
  _ ≤ (B.b : ℝ)^50 * (4 * (B.s : ℝ)) := by linarith only [P.rail.2, P.last.2]
  _ ≤ (B.b : ℝ)^51 := by rw [pow_succ (B.b : ℝ) 50]; gcongr; linarith only [P.s1, P.sb6]
  _ ≤ _ := P.bmono (by decide)
theorem double : log B.n ≤ 2 * log B.m := by
  linarith only [P.gap, P.bmono (show 60 ≤ 100 by decide), P.pay_low]
theorem scalar :
    d' * log B.n ≤ d * log B.m * (1 + ((B.s : ℝ)^30)⁻¹) := by
  have hd : (d : ℝ) ≤ d' := by exact_mod_cast P.d_le
  have hd1 : ((d' : ℝ)-d) * (B.s : ℝ)^100 ≤ d := by
    rw [← Nat.cast_sub P.d_le]; exact_mod_cast P.d_gap
  have hs : (B.s : ℝ)^30 * 4 ≤ (B.s : ℝ)^100 := calc
    _ ≤ (B.s : ℝ)^31 := by rw [pow_succ (B.s : ℝ) 30]; gcongr; linarith only [P.abs]
    _ ≤ _ := pow_le_pow_right₀ P.s1 (by decide)
  have a : ((d' : ℝ)-d) * ((B.s : ℝ)^30*4) * log B.n ≤ d * (2 * log B.m) :=
    mul_le_mul ((mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hd)).trans hd1)
      P.double P.n_pos.le (by positivity)
  have g : (log B.n - log B.m) * (B.s : ℝ)^30 * 2 ≤ log B.m := calc
    _ ≤ (B.b : ℝ)^60 * (B.b : ℝ) * (B.b : ℝ) := by
      exact mul_le_mul (mul_le_mul P.gap (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (pow_nonneg P.b0.le _)) P.b2 (by norm_num)
        (mul_nonneg (pow_nonneg P.b0.le _) P.b0.le)
    _ = (B.b : ℝ)^62 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.pay_low
  rw [mul_add, mul_one, ← div_eq_mul_inv, ← sub_le_iff_le_add']
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  linarith only [a, mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d)]
theorem width_room : (e+1) * d' ≤ Nat.card B.W := by
  rw [P.card_W]
  have he : 1 ≤ e^2 := one_le_pow₀ P.e_pos
  exact Nat.mul_le_mul_right _ (by omega)
theorem d_room : d ≤ B.b := calc
  _ ≤ (e+1) * d' := P.d_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))
  _ ≤ _ := P.width_room.trans P.width
theorem I_room (i : B.Island) : Nat.card (B.I i) ≤ B.b := by
  apply le_trans _ (P.width_room.trans P.width)
  cases i with
  | none => rw [P.card_A]; exact Nat.mul_le_mul_left _ P.d_le
  | some i => rw [P.card_B]; exact Nat.mul_le_mul (Nat.le_succ _) P.d_le
omit P in
theorem cells_eq : (Nat.card B.Cell : ℝ) = B.r * (B.c : ℝ) := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_mul]
omit P in
theorem cells_ge : 1 ≤ (Nat.card B.Cell : ℝ) :=
  Nat.one_le_cast.mpr Nat.card_pos
theorem cells_le : (Nat.card B.Cell : ℝ) ≤ (B.b : ℝ)^10501 := by
  rw [cells_eq, P.row, P.col]
  push_cast
  rw [mul_assoc, ← pow_add, pow_succ' (B.b : ℝ) 10500]
  exact mul_le_mul_of_nonneg_right P.b2 (pow_nonneg P.b0.le _)
theorem card_args :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib =
      (Nat.card B.Cell : ℝ) * (width e * (d : ℝ)) := by
  rw [Nat.card_prod, Nat.card_sigma]
  simp_rw [Nat.card_prod, P.card_A, P.card_B]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, P.ib_eq, width]
  push_cast
  ring
omit P in
theorem args_ge :
    (Nat.card B.Cell : ℝ) ≤ (Nat.card B.Ia : ℝ) + Nat.card B.Ib := by
  apply le_trans _ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  conv_rhs => rw [Nat.card_prod, Nat.cast_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr Nat.card_pos)
theorem args_le :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib ≤ (B.b : ℝ)^10503 := by
  have hw : width e * d ≤ B.b + B.b := by
    unfold width
    rw [add_mul, one_mul]
    refine Nat.add_le_add ?_ P.d_room
    apply le_trans _ P.width
    rw [P.card_W]
    exact Nat.mul_le_mul_left _ P.d_le
  have hw' : width e * (d : ℝ) ≤ (B.b : ℝ) + (B.b : ℝ) := by exact_mod_cast hw
  have hh : (B.b : ℝ) + (B.b : ℝ) ≤ (B.b : ℝ)^2 := by rw [← two_mul, sq]; exact mul_le_mul_of_nonneg_right P.b2 P.b0.le
  rw [P.card_args, show 10503 = 10501 + 2 from rfl, pow_add]
  exact mul_le_mul P.cells_le (hw'.trans hh) (by positivity) (pow_nonneg P.b0.le _)
omit P in
theorem pay_eq :
    B.N = ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * log B.m := by
  rw [N, payloadA, payloadB, logCard_fun, logCard_fun, logCard_fin, add_mul]
theorem total_ge : (Nat.card B.Cell : ℝ) * (B.b : ℝ)^100 ≤ B.N := by
  rw [pay_eq]
  exact mul_le_mul args_ge P.pay_low (pow_nonneg P.b0.le _) (by positivity)
theorem total_pos : 0 < B.N :=
  (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (pow_pos P.b0 _)).trans_le P.total_ge
theorem total_s : (B.s : ℝ)^100000000 ≤ B.N :=
  (P.sbPow le_rfl).trans (calc
    _ ≤ (B.b : ℝ)^100 := le_self_pow₀ P.b1 (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (pow_nonneg P.b0.le _) cells_ge).trans P.total_ge)
theorem total_le : B.N ≤ (B.b : ℝ)^10610 := calc
  _ ≤ (B.b : ℝ)^10503 * (B.b : ℝ)^101 := by
    rw [pay_eq]
    exact mul_le_mul P.args_le ((P.mu.trans P.un).le.trans P.nHigh) P.pay_pos.le
      (pow_nonneg P.b0.le _)
  _ ≤ _ := by rw [← pow_add]; exact P.bmono (by decide)
theorem log_total : log B.N ≤ log B.n / (B.s : ℝ)^30 := by
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ 10610 * log (B.b : ℝ) * (B.s : ℝ)^30 := by
      have h := Real.log_le_log P.total_pos P.total_le
      rw [Real.log_pow, Nat.cast_ofNat] at h
      exact mul_le_mul_of_nonneg_right h (pow_nonneg P.s0.le _)
    _ ≤ (B.b : ℝ)*(B.b : ℝ)*(B.b : ℝ) :=
      mul_le_mul (mul_le_mul (P.abs.trans P.sb) (Real.log_le_self P.b0.le)
        (Real.log_nonneg P.b1) P.b0.le) (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (mul_nonneg P.b0.le P.b0.le)
    _ = (B.b : ℝ)^3 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.n_low
theorem tiny {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : (B.b : ℝ)^50 ≤ log y - log x) {k : ℕ} (hk : k ≤ 100000000) :
    ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * x / y ≤ ((B.s : ℝ)^k)⁻¹ := by
  rw [← one_div, div_le_div_iff₀ hy (pow_pos P.s0 _), one_mul, mul_right_comm]
  apply (le_div_iff₀ hx).mp
  calc
    _ ≤ (B.b : ℝ)^10503 * (B.b : ℝ) :=
      mul_le_mul P.args_le (P.sbPow hk) (pow_nonneg P.s0.le _) (pow_nonneg P.b0.le _)
    _ ≤ exp (B.s : ℝ) := by rw [← pow_succ]; exact (P.bmono (by decide)).trans P.bExp
    _ ≤ _ := by
      rw [← Real.le_log_iff_exp_le (div_pos hy hx), Real.log_div hy.ne' hx.ne']
      exact P.sb.trans ((le_self_pow₀ P.b1 (by decide)).trans h)
theorem sig_le : logCard B.Sig ≤ B.N * (1 + ((B.s : ℝ)^30)⁻¹) := by
  rw [logCard_fun, logCard_prod, logCard_fun, logCard_fun, logCard_zmod,
    ← add_mul, pay_eq, P.card_args]
  have h : Nat.card B.W + Nat.card B.M ≤ width e * d' := by
    rw [P.card_W, P.card_M, width, add_mul _ 1, one_mul]
    exact Nat.add_le_add_left P.d_le _
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (width e * (d' : ℝ) * log B.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) P.n_pos.le)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [mul_assoc] using P.scalar
theorem follows :
    (Nat.card B.Cell : ℝ) * ((Nat.card B.M + ((e*d' : ℕ) : ℝ)) * log B.n) ≤
      B.payloadA + B.N / (B.s : ℝ)^30 := by
  have room : B.payloadA ≤ B.N :=
    le_add_of_nonneg_right (logCard_nonneg B.PayloadB)
  rw [P.card_M, Nat.cast_mul]
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (((e:ℝ)+1) * d' * log B.n) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ P.n_pos.le
      rw [add_mul, one_mul, add_comm]
      gcongr
      exact P.d_le
    _ ≤ B.payloadA * (1 + ((B.s : ℝ)^30)⁻¹) := by
      have ha : B.payloadA = (Nat.card B.Cell : ℝ) * (((e:ℝ)+1) * d) * log B.m := by
        rw [payloadA, logCard_fun, Nat.card_prod, P.card_A, logCard_fin]
        push_cast
        rfl
      rw [ha]
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [mul_assoc] using P.scalar
    _ ≤ _ := by
      rw [mul_add, mul_one, ← div_eq_mul_inv]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right room (pow_nonneg P.s0.le _))
theorem valid : B.Valid := by
  have hn : 0 < (B.n : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : 0 < (B.m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : 0 < (B.U : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm2 : 1 < (B.m : ℝ) :=
    (Real.log_lt_log_iff zero_lt_one hm).mp (Real.log_one.trans_lt P.pay_pos)
  exact {
    s_low := by exact_mod_cast (show 2 ≤ (B.s : ℝ) by linarith only [P.abs])
    b_low := P.b_low
    L_eq := P.L_eq
    r_eq := P.row
    c_eq := P.col
    stride_low := P.stride_low
    stride_high := P.stride_high
    ib_le := P.ib_eq.trans_le ((Nat.mul_le_mul_left _ P.e_le).trans P.coeff)
    n_low := P.n_low
    n_high := P.nHigh
    m_dvd := P.dvd
    m_low := by change 1 < B.m; exact_mod_cast hm2
    m_lt_U := Nat.cast_lt.mp ((Real.log_lt_log_iff hm hu).mp P.mu)
    U_lt_n := Nat.cast_lt.mp ((Real.log_lt_log_iff hu hn).mp P.un)
    m_gap := P.gap
    U_gap := P.last_low
    m_U_gap := P.rail_low
    card_W := P.width
    card_M := P.card_M.trans_le P.d_room
    card_I := P.I_room
    T_le := P.T_le
    N_pos := P.total_pos
    N_s := P.total_s
    N_low := by
      rw [← cells_eq]
      exact le_trans (mul_le_mul_of_nonneg_left (P.bmono (by decide)) (Nat.cast_nonneg _))
        P.total_ge
    N_high := P.total_le
    log_N := P.log_total
    logCard_sig := by rw [zpow_neg, zpow_ofNat]; exact P.sig_le
    U_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hu hn P.last_low (by decide)
    m_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hm hu P.rail_low (by decide)
    log_U := P.un.le.trans P.double
  }
theorem Cpos : 0 < (C : ℝ) := Nat.cast_pos.mpr (P.e_pos.trans_le P.e_le)
theorem saving_rate :
    (width e : ℝ) * (2*(B.s : ℝ)) ≤ ((C : ℝ)⁻¹ / 2 * log 2) * (B.s : ℝ)^2 := by
  have ht : width e * 4 * (C : ℝ) ≤ (B.s : ℝ) * log 2 := by
    apply le_trans _ P.margin
    gcongr
    exact width_mono P.e_le
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (C : ℝ) from mul_pos (by norm_num) P.Cpos)
  calc
    _ = (width e : ℝ) * 4 * C * (B.s : ℝ) := by ring
    _ ≤ (B.s : ℝ) * log 2 * (B.s : ℝ) := mul_le_mul_of_nonneg_right ht P.s0.le
    _ = 1 * log 2 * (B.s : ℝ)^2 := by ring
    _ = _ := by rw [← inv_mul_cancel₀ P.Cpos.ne']; ring
theorem saving :
    B.N / (B.s : ℝ)^2 ≤ (Nat.card B.Cell : ℝ) *
      ((Nat.card (Index B.b) * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) * log 2) := by
  have hc : (B.b : ℝ)^100 ≤ Nat.card (Index B.b) := by
    rw [card_index]
    exact (le_add_of_nonneg_right (pow_nonneg P.b0.le _)).trans
      (le_add_of_nonneg_right (pow_nonneg P.b0.le _))
  let r := (Nat.card (Index B.b) : ℝ)
  have hl : log B.m ≤ r * (2*(B.s : ℝ)) :=
    P.pay.2.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [pay_eq, P.card_args, P.card_M]
  apply (div_le_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (width e * (d : ℝ)) * (r * (2*(B.s : ℝ))) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (Nat.card B.Cell : ℝ) * (r*d) * (width e * (2*(B.s : ℝ))) := by ring
    _ ≤ (Nat.card B.Cell : ℝ) * (r*d) * (((C : ℝ)⁻¹ / 2 * log 2) * (B.s : ℝ)^2) :=
      mul_le_mul_of_nonneg_left P.saving_rate (by unfold r; positivity)
    _ = _ := by unfold r; ring
omit P in
theorem charge {a a' c c' u u' v v' z z' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (ha' : a ≤ a') (hc' : c ≤ c') (hu' : u ≤ u') (hv' : v ≤ v') (hz' : z ≤ z') :
    a * (c * (u*v)) * z ≤ a' * (c' * (u'*v')) * z' := by
  have := ha.trans ha'
  have := hc.trans hc'
  have := hu.trans hu'
  have := hv.trans hv'
  gcongr
theorem pad_capacity :
    (Nat.card B.Cell : ℝ) * ((Nat.card (Index B.b) : ℝ) * (Nat.card B.M * 2)) * (B.s : ℝ)^30 ≤ exp (B.s : ℝ) := by
  have hc := card_index_le ((show 3 ≤ (B.s : ℝ) by linarith only [P.abs]).trans P.sb)
  calc
    _ ≤ (B.b : ℝ)^10501 * ((B.b : ℝ)^101 * ((B.b : ℝ)*(B.b : ℝ))) * (B.b : ℝ) := by
      have ht : (Nat.card B.M : ℝ) ≤ (B.b : ℝ) := by exact_mod_cast (P.card_M.trans_le P.d_room)
      exact charge (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by norm_num) (pow_nonneg P.s0.le _) P.cells_le hc ht P.b2 (P.sbPow (by decide))
    _ = (B.b : ℝ)^10605 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.bExp
theorem budget {p : Index B.b → Nat.Primes} (hp : ∀ i, (B.s : ℝ) ≤ log (p i : ℕ)) :
    B.Budget p C (e*d') := by
  have hlow i := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (p i).2.pos)).mp (hp i)
  refine {
    valid := P.valid
    even_cells := by
      rw [Nat.card_prod, Nat.card_fin, P.row, mul_assoc]
      exact even_two_mul _
    prime_low := fun i => by
      have hL : (B.L : ℝ) ≤ (B.b : ℝ) := by exact_mod_cast (P.L_eq.trans_le P.b_low)
      have hb : 1 < (B.b : ℝ) := (by norm_num : (1:ℝ)<2).trans_le P.b2
      have h : (B.b : ℝ) < (B.b : ℝ)^10610 := by
        simpa only [pow_one] using pow_lt_pow_right₀ hb (show 1 < 10610 by decide)
      exact_mod_cast (max_le P.b2 hL).trans_lt (h.trans_le (P.bExp.trans (hlow i)))
    width := by
      rw [P.card_M]
      apply le_trans _ P.width_room
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left P.d_le _
    padding := ?_
    follower := P.follows
    saving := P.saving
    cover := by
      rw [div_eq_mul_inv, ← mul_inv_rev]
      exact (inv_le_inv₀ P.s0 (mul_pos (by norm_num) P.Cpos)).mpr (by exact_mod_cast P.coeff)
  }
  calc
    _ ≤ (Nat.card B.Cell : ℝ) * (∑ _ : Index B.b, Nat.card B.M * (2 / exp (B.s : ℝ))) := by
      gcongr with i
      exact hlow i
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      simp only [← mul_div_assoc]
      rw [zpow_neg, zpow_ofNat, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos P.s0 _), one_mul]
      exact P.pad_capacity
end Plan
theorem batch {s : ℝ} {k : ℕ} (p : Fin k → Nat.Primes)
    (h : ∀ i, log (p i : ℕ) ∈ Set.Icc s (2*s)) :
    0 < ∏ i, (p i : ℕ) ∧ log (∏ i, (p i : ℕ) : ℕ) ∈ Set.Icc (k*s) (k*(2*s)) := by
  refine ⟨Finset.prod_pos (fun i _ => (p i).2.pos), ?_⟩
  rw [Nat.cast_prod, Real.log_prod (fun i _ => (Nat.cast_pos.mpr (p i).2.pos).ne')]
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
theorem allocate {B : Board} {C e d d' : ℕ}
    (hL : Large C B.s) (h : B.Model C e d d') (p : Index B.b → Nat.Primes)
    (hp : ∀ i, log (p i : ℕ) ∈ Set.Icc (B.s : ℝ) (2*B.s)) :
    ∃ K : Kit, K.n = ∏ i, (p i : ℕ) ∧ (B.expand K).Budget p C (e*d') := by
  let m := ∏ i, (p (.inl (.inl i)) : ℕ)
  let x := ∏ i, (p (.inl (.inr i)) : ℕ)
  let y := ∏ i, (p (.inr i) : ℕ)
  obtain ⟨hm,hpm⟩ := batch (fun i => p (.inl (.inl i))) (fun _ => hp _)
  obtain ⟨hx,hpx⟩ := batch (fun i => p (.inl (.inr i))) (fun _ => hp _)
  obtain ⟨hy,hpy⟩ := batch (fun i => p (.inr i)) (fun _ => hp _)
  have hu : 0 < m*x := Nat.mul_pos hm hx
  rw [Nat.cast_pow] at hpm hpx hpy
  have hb := NeZero.pos B.b
  let K : Kit := {
    n := m*x*y
    m := m
    U := m*x
    r := 2 * B.b^10000
    c := B.b^500
    nz_n := ⟨(Nat.mul_pos hu hy).ne'⟩
    nz_m := ⟨hm.ne'⟩
    nz_U := ⟨hu.ne'⟩
    nz_r := ⟨(Nat.mul_pos (by decide) (pow_pos hb _)).ne'⟩
    nz_c := ⟨(pow_pos hb _).ne'⟩
  }
  have plan : (B.expand K).Plan C e d d' := {
    toModel := { h with }
    toLarge := hL
    row := rfl
    col := rfl
    dvd := dvd_mul_of_dvd_left (dvd_mul_right m x) y
    pay := hpm
    rail := by
      change log (m*x : ℕ) - log m ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hx).ne',
        add_sub_cancel_left]
      exact hpx
    last := by
      change log (m*x*y : ℕ) - log (m*x : ℕ) ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hu).ne' (Nat.cast_pos.mpr hy).ne',
        add_sub_cancel_left]
      exact hpy
  }
  refine ⟨K, ?_, plan.budget (p := p) (fun i => (hp i).1)⟩
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
end Board
theorem Supply.assemblyStep (primes : Windows) : Supply := by
  intro E _ C
  refine ((primes E (C*101)).and_eventually (Board.large C)).mono ?_
  rintro s ⟨⟨S,hS,hp⟩,hL⟩ B hs e d d' hm
  subst s
  let I := Board.Index B.b
  have hb : 3 ≤ (B.b : ℝ) := by
    have hs3 : 3 ≤ B.s := by exact_mod_cast ((by norm_num : (3:ℝ) ≤ 10610).trans hL.abs)
    exact_mod_cast hs3.trans ((Nat.le_self_pow (by decide) _).trans hm.b_low)
  have hcard : Nat.card I ≤ B.b ^ 101 := by exact_mod_cast Board.card_index_le hb
  have hr : Fintype.card I ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [pow_mul] at hS
    exact hcard.trans ((Nat.pow_le_pow_left hm.b_high _).trans hS)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hr
  let p i := (f i).1
  obtain ⟨K,hK⟩ := Board.allocate hL hm p (fun i => (hp _ (f i).2).1)
  exact ⟨I,inferInstance,p,K, Subtype.val_injective.comp f.injective, fun i => hp _ (f i).2, hK⟩
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD 110: OAI.NumberTheory.Transcendence.Exponential.Probe.Primes ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument
open Polynomial Filter
open Real (exp log)
section PolynomialValues
theorem values (F : ℤ[X]) (hm : F.Monic) (hd : 0 < F.natDegree) :
    ∃ (d k : ℕ) (m : ℕ → ℕ), 0 < d ∧ Function.Injective m ∧ ∀ n,
      0 < m n ∧ m n ≤ (n+k)^d ∧ (m n : ℤ) = F.eval ↑(n+k) := by
  let P := F.map (Int.castRingHom ℝ)
  have hl : P.leadingCoeff = 1 := hm.map _
  have hpd : 0 < P.natDegree := by unfold P; rwa [hm.natDegree_map]
  have hder : 0 < (derivative P).leadingCoeff := by
    rw [leadingCoeff_derivative, hl, one_mul]
    exact Nat.cast_pos.mpr hpd
  have hp : ∀ᶠ x in atTop, 0 < P.eval x :=
    P.isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos (hl.symm ▸ zero_lt_one) (pow_pos hx _))
  have hdp : ∀ᶠ x in atTop, 0 < (derivative P).eval x :=
    (derivative P).isEquivalent_atTop_lead.eventually_pos ((eventually_gt_atTop 0).mono fun x hx =>
      mul_pos hder (pow_pos hx _))
  let d := P.natDegree + 1
  have hbound : ∀ᶠ x in atTop, P.eval x ≤ x^d := by
    have ht := P.div_tendsto_atTop_zero_of_degree_lt (X^d) (by
      rw [degree_X_pow]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
    filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds zero_lt_one)] with x hx hu
    simpa [div_le_iff₀ (pow_pos hx d)] using hu
  obtain ⟨z,hz⟩ := eventually_atTop.mp (hp.and (hdp.and hbound))
  have hmono : StrictMonoOn (fun x => P.eval x) (Set.Ici z) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous.continuousOn
    intro x hx
    rw [P.deriv]
    exact (hz x (interior_subset hx)).2.1
  obtain ⟨k,hk⟩ := exists_nat_gt z
  have hn (n : ℕ) : z ≤ ((n+k : ℕ) : ℝ) :=
    hk.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have ht (n : ℕ) :
      ((F.eval ↑(n+k : ℕ) : ℤ) : ℝ) = P.eval ↑(n+k : ℕ) :=
    (eval_natCast_map (Int.castRingHom ℝ) F _).symm
  let m n := (F.eval ↑(n+k : ℕ)).toNat
  have hme n : (m n : ℤ) = F.eval ↑(n+k : ℕ) :=
    Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ) |>.mp (by rw [ht]; exact (hz _ (hn n)).1.le))
  have hmP n : (m n : ℝ) = P.eval ↑(n+k : ℕ) := by rw [← ht, ← hme, Int.cast_natCast]
  refine ⟨d,k,m,Nat.succ_pos _,?_,?_⟩
  · intro i j e
    have h : ((i+k : ℕ) : ℝ) = ((j+k : ℕ) : ℝ) :=
      hmono.injOn (hn i) (hn j) (by rw [← hmP, ← hmP, e])
    exact Nat.add_right_cancel (Nat.cast_injective h)
  · intro n
    rw [← Nat.cast_pos (α := ℝ), ← Nat.cast_le (α := ℝ), hmP, Nat.cast_pow]
    exact ⟨(hz _ (hn n)).1, (hz _ (hn n)).2.2, hme n⟩
end PolynomialValues
section Support
open IntermediateField
variable (E : Type*) [Field E] [NumberField E]
theorem generator : ∃ x : E, IsIntegral ℤ x ∧ ℚ⟮x⟯ = ⊤ := by
  obtain ⟨y,hy⟩ := Field.exists_primitive_element ℚ E
  have hai : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨a,ha,hx⟩ := hai.exists_integral_multiple
  refine ⟨a • y, hx, top_unique ?_⟩
  rw [← hy, adjoin_simple_le_iff]
  let K := ℚ⟮a • y⟯
  have h := K.div_mem (mem_adjoin_simple_self _ _) (K.intCast_mem a)
  rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr ha)] at h
  exact h
theorem support :
    ∃ (F : ℤ[X]) (B : ℕ), F.Monic ∧ 0 < F.natDegree ∧
      ∀ (p : ℕ) [Fact p.Prime], B < p → ∀ t, (p : ℤ) ∣ F.eval t → Nonempty (E →+* ℚ_[p]) := by
  obtain ⟨x,hx,hE⟩ := generator E
  let F := minpoly ℤ x
  let G := derivative F
  have hd : 0 < F.natDegree := minpoly.natDegree_pos hx
  have hmap : minpoly ℚ x = F.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) (G.map (algebraMap ℤ ℚ)) := by
    rw [← derivative_map, ← hmap]
    exact Algebra.IsSeparable.isSeparable ℚ x
  have hnz : F.resultant G ≠ 0 := by
    intro h
    apply resultant_ne_zero _ _ hcop
    have hi : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    rw [resultant_map_map, natDegree_map_eq_of_injective hi,
      natDegree_map_eq_of_injective hi, h, map_zero]
  refine ⟨F,(F.resultant G).natAbs, minpoly.monic hx, hd, ?_⟩
  intro p _ hp t ht
  have ht' : ¬ (p : ℤ) ∣ G.eval t := by
    obtain ⟨a,b,-,-,h⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (Or.inl hd.ne')
    intro hg
    have hh := congrArg (eval t) h
    rw [eval_add, eval_mul, eval_mul, eval_C] at hh
    have hr : (p : ℤ) ∣ F.resultant G := by
      rw [← hh]
      exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_left hg _)
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz)
      (Int.natAbs_dvd_natAbs.mpr hr))
  let u := algebraMap ℤ ℤ_[p] t
  have hh : ‖aeval u F‖ < ‖aeval u (derivative F)‖ ^ 2 := by
    have hu (H : ℤ[X]) : aeval u H = ↑(H.eval t) := eval₂_at_apply (algebraMap ℤ ℤ_[p]) t
    rw [hu, hu]
    exact ((PadicInt.norm_int_lt_one_iff_dvd _).mpr ht).trans_le (one_le_pow₀
      (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd _).mp ht')))
  obtain ⟨z,hz,-⟩ := hensels_lemma hh
  have hz' : aeval (algebraMap ℤ_[p] ℚ_[p] z) (minpoly ℚ x) = 0 := by
    rw [hmap, aeval_map_algebraMap, aeval_algebraMap_apply, hz, map_zero]
  let ψ : AdjoinRoot (minpoly ℚ x) →+* ℚ_[p] :=
    AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) _ hz'
  have hadj : Nonempty (ℚ⟮x⟯ →+* ℚ_[p]) :=
    ⟨ψ.comp (adjoinRootEquivAdjoin ℚ (Algebra.IsIntegral.isIntegral x)).symm.toRingEquiv.toRingHom⟩
  rw [hE] at hadj
  exact ⟨hadj.some.comp topEquiv.symm.toRingEquiv.toRingHom⟩
end Support
section Euler
public def weight (d : ℕ) : ℕ →* ℝ where
  toFun n := (n : ℝ)^(-(d : ℝ)⁻¹)
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
theorem weight_nn (d n : ℕ) : 0 ≤ weight d n := Real.rpow_nonneg (Nat.cast_nonneg _) _
variable {d : ℕ}
theorem weight_anti (d : ℕ) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    weight d y ≤ weight d x :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxy)
    (neg_nonpos.mpr (by positivity))
theorem weight_lt (hd : 0 < d) {p : ℕ} (hp : 1 < p) : weight d p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (neg_lt_zero.mpr (by positivity))
theorem factor_le (hd : 0 < d) {p : ℕ} (hp : p.Prime) :
    (1 - weight d p)⁻¹ ≤ exp (weight d p / (1 - weight d 2)) := by
  have hpos := sub_pos.mpr (weight_lt hd hp.one_lt)
  calc
    _ = weight d p / (1 - weight d p) + 1 := by
      rw [← one_div, div_add_one hpos.ne', add_sub_cancel]
    _ ≤ weight d p / (1 - weight d 2) + 1 := by
      gcongr
      · exact weight_nn ..
      · exact sub_pos.mpr (weight_lt hd (by decide))
      · exact weight_anti _ (by decide) hp.two_le
    _ ≤ _ := Real.add_one_le_exp _
theorem mass (hd : 0 < d) (k : ℕ) (m : ℕ → ℕ) (hm : Function.Injective m)
    (hm' : ∀ n, 0 < m n ∧ m n ≤ (n+k)^d) (C : ℝ) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n) ∧ C < ∑ p ∈ T, weight d p := by
  by_contra! H
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff k).mp
  apply summable_of_sum_le (c := exp (C / (1 - weight d 2))) (fun _ => by positivity)
  intro U
  let T := U.biUnion (fun n => (m n).primeFactors)
  have ht : ∀ p ∈ T, p.Prime ∧ ∃ n, p ∣ m n := by
    intro p hp
    obtain ⟨n,-,hn⟩ := Finset.mem_biUnion.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hn).1, n, (Nat.mem_primeFactors.mp hn).2.1⟩
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := weight d) (fun {p} hp => by
      rw [Real.norm_of_nonneg (weight_nn ..)]
      exact weight_lt hd hp.one_lt) T).2
  rw [Finset.filter_true_of_mem (fun p hp => (ht p hp).1)] at hs
  have hf (n : U) : m n ∈ Nat.factoredNumbers T := by
    refine Nat.mem_factoredNumbers.mpr ⟨(hm' n).1.ne', fun p hp => ?_⟩
    exact Finset.mem_biUnion.mpr ⟨n, n.2, List.mem_toFinset.mpr hp⟩
  let e : U ↪ Nat.factoredNumbers T :=
    ⟨fun n => ⟨m n, hf n⟩, fun _ _ h => Subtype.ext (hm (congrArg Subtype.val h))⟩
  calc
    _ ≤ ∑ n ∈ U, weight d (m n) := by
      refine Finset.sum_le_sum fun n _ => le_trans ?_ (weight_anti d (hm' n).1 (hm' n).2)
      change _ ≤ ((((n+k)^d : ℕ) : ℝ)) ^ (-(d : ℝ)⁻¹)
      rw [Real.rpow_neg (by positivity), Nat.cast_pow,
        Real.pow_rpow_inv_natCast (by positivity) hd.ne']
    _ ≤ ∏ p ∈ T, (1 - weight d p)⁻¹ := by
      have h := sum_le_hasSum (U.attach.map e) (fun _ _ => weight_nn ..) hs
      rw [Finset.sum_map] at h
      rwa [← Finset.sum_attach]
    _ ≤ ∏ p ∈ T, exp (weight d p / (1 - weight d 2)) :=
      Finset.prod_le_prod
        (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (weight_lt hd (ht p hp).1.one_lt).le))
        (fun p hp => factor_le hd (ht p hp).1)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.sum_div, Real.exp_le_exp]
      exact div_le_div_of_nonneg_right (H T ht)
        (sub_nonneg.mpr (weight_lt hd (by decide)).le)
end Euler
theorem windows : Windows := by
  intro E _ D
  obtain ⟨F,B,hm,hdF,hgood⟩ := support E
  obtain ⟨d,k,m,hd,hi,hvals⟩ := values F hm hdF
  apply frequently_atTop.mpr
  intro N
  let a (s : ℕ) := (s : ℝ)^D * exp (-(d : ℝ)⁻¹ * (s : ℝ))
  have ha : Summable a := Real.summable_pow_mul_exp_neg_nat_mul D (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (max (B : ℝ) (exp ((N+1 : ℕ) : ℝ)))
  obtain ⟨T,hT,hlarge⟩ := mass hd k m hi (fun n => ⟨(hvals n).1, (hvals n).2.1⟩)
    ((∑' s, a s) + ∑ p ∈ Finset.range L, weight d p)
  let U := T.filter (L ≤ ·)
  have hu : ∑' s, a s < ∑ p ∈ U, weight d p := by
    by_contra! h
    apply hlarge.not_ge
    rw [← Finset.sum_filter_add_sum_filter_not T (L ≤ ·)]
    refine add_le_add h (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => weight_nn ..))
    intro p hp
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2)
  let bin (p : ℕ) := ⌊log p⌋₊
  have hwin : ∑ s ∈ U.image bin, a s <
      ∑ s ∈ U.image bin, ∑ p ∈ U with bin p = s, weight d p := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem bin hp)]
    exact (ha.sum_le_tsum _ (by intro s _; unfold a; positivity)).trans_lt hu
  obtain ⟨s,hs,hf⟩ := Finset.exists_lt_of_sum_lt hwin
  have hslo : N+1 ≤ s := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp,hpL⟩ := Finset.mem_filter.mp hp
    apply Nat.le_floor
    rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (hT p hp).1.pos)]
    exact (le_max_right ..).trans (hL.le.trans (Nat.cast_le.mpr hpL))
  have hs1 : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  let V := U.filter (fun p => bin p = s)
  have hVT {p} (hp : p ∈ V) : p ∈ T :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hlog {p} (hp : p ∈ V) : log p ∈ Set.Icc (s : ℝ) (2*s) := by
    have e : ⌊log p⌋₊ = s := (Finset.mem_filter.mp hp).2
    constructor
    · rw [← e]
      exact Nat.floor_le (Real.log_nonneg (by exact_mod_cast (hT p (hVT hp)).1.one_lt.le))
    · have h := Nat.lt_floor_add_one (log p)
      rw [e] at h
      linarith only [h,hs1]
  have hv : s^D ≤ V.card := by
    have hw : a s ≤ ∑ _p ∈ V, exp (-(d : ℝ)⁻¹ * s) := by
      apply hf.le.trans
      refine Finset.sum_le_sum fun p hp => ?_
      change (p : ℝ)^(-(d : ℝ)⁻¹) ≤ _
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (hT p (hVT hp)).1.pos), Real.exp_le_exp,
        mul_comm]
      exact mul_le_mul_of_nonpos_left (hlog hp).1 (neg_nonpos.mpr (by positivity))
    unfold a at hw
    rw [Finset.sum_const, nsmul_eq_mul, mul_le_mul_iff_left₀ (Real.exp_pos _)] at hw
    exact_mod_cast hw
  let e : V ↪ Nat.Primes := ⟨fun p => ⟨p,(hT p (hVT p.2)).1⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
  refine ⟨s, by omega, V.attach.map e, by simpa using hv, ?_⟩
  rintro p hp
  obtain ⟨p,-,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨-,n,hn⟩ := hT p (hVT p.2)
  have hBp : B < p :=
    (Nat.cast_lt.mp ((le_max_left ..).trans_lt hL)).trans_le
      (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2
  refine ⟨hlog p.2, hgood (e p) hBp ((n+k : ℕ) : ℤ) ?_⟩
  rw [← (hvals n).2.2]
  exact Int.natCast_dvd_natCast.mpr hn
end OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
theorem Windows.assemblyStep : Windows := PrimeArgument.windows
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD 111: OAI.NumberTheory.ABC.Witt.Specialization ===
section
namespace OAI.NumberTheory.ABC.Witt
open Filter
lemma frequently_embeds (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ᶠ p : Nat.Primes in cofinite, Nonempty (K →+* ℚ_[p]) := by
  have hw := OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep K 0
  apply frequently_cofinite_iff_infinite.mpr
  intro hfin
  obtain ⟨b, hb⟩ := (hfin.image fun p : Nat.Primes ↦ Real.log p.val).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨s, ⟨S, hS, good⟩, hs⟩ := (hw.and_eventually (eventually_ge_atTop n)).exists
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by simpa using hS)
  exact hn.not_ge ((Nat.cast_le.mpr hs).trans
    ((good p hp).1.1.trans (hb ⟨p, (good p hp).2, rfl⟩)))
lemma frequently_witt (R : Type*) [CommRing R] [Algebra ℤ R]
    [Algebra.FiniteType ℤ R] [CharZero R] (s : ℕ) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, Nonempty (R →+* W p s (ZMod p)) := by
  obtain ⟨K, _, h⟩ := OAI.NumberTheory.Transcendence.exists_padic_specialization R
  apply OAI.NumberTheory.Transcendence.primes_tendsto.frequently
  refine ((frequently_embeds K).and_eventually h).mono ?_
  rintro p ⟨⟨ψ⟩, hp⟩
  obtain ⟨φ⟩ := hp ψ
  exact ⟨inferInstance, ⟨W.ofFull.comp ((WittVector.fromPadicInt _).comp φ)⟩⟩
end OAI.NumberTheory.ABC.Witt
end

-- === MOD 112: OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic ===
section
noncomputable section
open Filter
namespace OAI.NumberTheory.Vojta.Geometry
variable {ι : Type*} (u : Ultrafilter ι) (F : ι → Type*) [∀ i, CommRing (F i)]
private def ultraCon : RingCon (∀ i, F i) where
  r x y := ∀ᶠ i in u, x i = y i
  iseqv := {
    refl := fun _ => .of_forall fun _ => rfl
    symm := fun h => h.mono fun _ => Eq.symm
    trans := fun h k => (h.and k).mono fun _ e => e.1.trans e.2
  }
  mul' h k := (h.and k).mono fun _ e => congrArg₂ (· * ·) e.1 e.2
  add' h k := (h.and k).mono fun _ e => congrArg₂ (· + ·) e.1 e.2
private lemma ultraCon_isField (F : ι → Type*) [∀ i, Field (F i)] :
    IsField (ultraCon u F).Quotient := by
  refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, ?_⟩
  · have h : ∀ᶠ i in u, (0 : F i) = 1 :=
      ((ultraCon u F).eq (a := 0) (b := 1)).mp h
    obtain ⟨_, hi⟩ := h.exists
    exact zero_ne_one hi
  · intro a
    obtain ⟨x, rfl⟩ := (ultraCon u F).mk'_surjective a
    intro h
    have hx : ∀ᶠ i in u, x i ≠ 0 :=
      Ultrafilter.frequently_iff_eventually.mp <| not_eventually.mp
        (fun e => h (((ultraCon u F).eq (a := x) (b := 0)).mpr e))
    refine ⟨(ultraCon u F).mk' x⁻¹, ?_⟩
    rw [← map_mul]
    exact ((ultraCon u F).eq (a := _) (b := 1)).mpr
      (hx.mono fun _ e => mul_inv_cancel₀ e)
section
public def Ultrafield : Type _ := (ultraCon u F).Quotient
namespace Ultrafield
public instance instCommRing : CommRing (Ultrafield u F) :=
  inferInstanceAs (CommRing (ultraCon u F).Quotient)
variable {u F}
public def mk : (∀ i, F i) →+* Ultrafield u F := (ultraCon u F).mk'
lemma mk_surjective : Function.Surjective (mk (u := u) (F := F)) :=
  (ultraCon u F).mk'_surjective
lemma mk_eq_mk {x y : ∀ i, F i} :
    mk (u := u) x = mk y ↔ ∀ᶠ i in u, x i = y i := (ultraCon u F).eq
public def rep (x : Ultrafield u F) : ∀ i, F i :=
  (mk_surjective x).choose
@[simp]  lemma mk_rep (x : Ultrafield u F) : mk (rep x) = x :=
  (mk_surjective x).choose_spec
lemma mk_ne_mk {x y : ∀ i, F i} :
    mk (u := u) x ≠ mk y ↔ ∀ᶠ i in u, x i ≠ y i := by
  rw [Ne, mk_eq_mk, not_eventually, Ultrafilter.frequently_iff_eventually]
lemma mk_eq_zero {x : ∀ i, F i} :
    mk (u := u) x = 0 ↔ ∀ᶠ i in u, x i = 0 := by
  rw [← map_zero mk, mk_eq_mk]
  rfl
lemma mk_ne_zero {x : ∀ i, F i} :
    mk (u := u) x ≠ 0 ↔ ∀ᶠ i in u, x i ≠ 0 := by
  rw [← map_zero mk, mk_ne_mk]
  rfl
lemma mk_eq_iff {x : ∀ i, F i} {y : Ultrafield u F} :
    mk x = y ↔ ∀ᶠ i in u, x i = rep y i := by
  rw [← mk_eq_mk, mk_rep]
lemma eventually_rep_mk (u : Ultrafilter ι) (x : ∀ i, F i) :
    ∀ᶠ i in u, rep (mk (u := u) x) i = x i :=
  mk_eq_mk.mp (mk_rep _)
public instance [∀ i, CharZero (F i)] : CharZero (Ultrafield u F) where
  cast_injective m n h := by
    have H : mk (u := u) (m : ∀ i, F i) = mk n := by rw [map_natCast, map_natCast, h]
    simp only [mk_eq_mk, Pi.natCast_apply, Nat.cast_inj] at H
    exact H.exists.choose_spec
public def lift {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y) :
    Ultrafield u F →+* R :=
  (ultraCon u F).lift f (fun _ _ => h _ _)
@[simp]  lemma lift_mk {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y)
    (x : ∀ i, F i) :
    lift f h (mk x) = f x := by rfl
variable {G : ι → Type*} [∀ i, CommRing (G i)]
public def map (f : ∀ i, F i →+* G i) : Ultrafield u F →+* Ultrafield u G :=
  lift (mk.comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom F i)))
    (fun _ _ h => mk_eq_mk.mpr (h.mono fun i e => congrArg (f i) e))
@[simp]  lemma map_mk (f : ∀ i, F i →+* G i) (x : ∀ i, F i) :
    map f (mk (u := u) x) = mk (fun i => f i (x i)) := by rfl
variable {κ : Type*} {v : Ultrafilter κ}
public def reindex (σ : κ → ι) (h : Tendsto σ v u) :
    Ultrafield u F →+* Ultrafield v (fun j => F (σ j)) :=
  lift (mk.comp (RingHom.pi fun j => Pi.evalRingHom F (σ j)))
    (fun _ _ e => mk_eq_mk.mpr (h.eventually e))
@[simp]  lemma reindex_mk (σ : κ → ι) (h : Tendsto σ v u) (x : ∀ i, F i) :
    reindex σ h (mk x) = mk (fun j => x (σ j)) := by rfl
section Germ
variable (u) (K : Type*) [CommRing K]
public def germEquiv : Ultrafield u (fun _ => K) ≃+* Germ (u : Filter ι) K := by
  refine RingEquiv.ofBijective
    (lift (Germ.coeRingHom _) (fun _ _ h => Germ.coe_eq.mpr h)) ⟨?_, ?_⟩
  · intro x y e
    obtain ⟨_, rfl⟩ := mk_surjective x
    obtain ⟨_, rfl⟩ := mk_surjective y
    exact mk_eq_mk.mpr (Germ.coe_eq.mp e)
  · intro x
    refine Germ.inductionOn x fun f => ⟨mk f, ?_⟩
    rfl
@[simp]  lemma germEquiv_mk (x : ι → K) :
    germEquiv u K (mk x) = (x : Germ (u : Filter ι) K) := by rfl
@[simp]  lemma germEquiv_symm_coe (x : ι → K) :
    (germEquiv u K).symm x = mk x :=
  (germEquiv u K).symm_apply_eq.mpr (germEquiv_mk u K x).symm
end Germ
section Field
variable {F : ι → Type*} [∀ i, Field (F i)]
lemma isField (u : Ultrafilter ι) (F : ι → Type*) [∀ i, Field (F i)] :
    IsField (Ultrafield u F) := ultraCon_isField u F
public instance instField : Field (Ultrafield u F) := (isField u F).toField
@[simp]  lemma mk_inv (x : ∀ i, F i) :
    mk (u := u) x⁻¹ = (mk x)⁻¹ := by
  by_cases h : mk (u := u) x = 0
  · rw [h, inv_zero]
    simpa only [mk_eq_zero, Pi.inv_apply, inv_eq_zero] using h
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← map_one mk]
    exact mk_eq_mk.mpr ((mk_ne_zero.mp h).mono fun _ => inv_mul_cancel₀)
@[simp]  lemma mk_div (x y : ∀ i, F i) :
    mk (u := u) (x / y) = mk x / mk y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, mk_inv]
end Field
end Ultrafield
end
end OAI.NumberTheory.Vojta.Geometry
end
end

-- === MOD 113: OAI.NumberTheory.Vojta.Unbounded.LinearForms.ExceptionalPolynomial ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Filter MvPolynomial NumberField OAI.NumberTheory.ABC.Witt
namespace Descent
variable {ι α : Type}
section
open OAI.NumberTheory.Vojta.Geometry Ultrafield
private lemma projection {u : Ultrafilter ι} {p : ι → ℕ} [∀ i, Fact (p i).Prime] {ν : Type}
    {S : Finset ν} {c : (i : ι) → ν → ZMod (p i)}
    (hp : Tendsto p u atTop)
    (hc : ∀ i, ∃ m ∈ S, c i m ≠ 0) :
    ∃ a : ν → ℚ, (∃ m ∈ S, a m ≠ 0) ∧
      ∀ t : ν → ℤ, ∑ m ∈ S, t m • a m ≠ 0 →
        ∀ᶠ i in u, ∑ m ∈ S, t m • c i m ≠ 0 := by
  let R := Ultrafield u (fun i => ZMod (p i))
  let : CharZero R := charZero_of_inj_zero fun n hn => by
    have he : ∀ᶠ i in u, (n : ZMod (p i)) = 0 :=
      (mk_eq_zero (x := (n : ∀ i, ZMod (p i)))).mp (by rwa [map_natCast])
    obtain ⟨i, hi, hlt⟩ := (he.and (hp.eventually (eventually_gt_atTop n))).exists
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff ..).mp hi) hlt
  obtain ⟨m, hm, he⟩ := (Ultrafilter.eventually_exists_mem_iff S.finite_toSet
    (P := fun m i => c i m ≠ 0) (f := u)).mp (Eventually.of_forall hc)
  let C (m : ν) : ∀ i, ZMod (p i) := fun i => c i m
  have hC : (mk (C m) : R) ≠ 0 := mk_ne_zero.mpr he
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hC
  refine ⟨fun m => f (mk (C m)), ⟨m, hm, hf⟩, fun t ht => ?_⟩
  have hsum : f (mk (∑ m ∈ S, t m • C m)) ≠ 0 := by
    simpa only [map_sum, map_zsmul] using ht
  filter_upwards [(mk_ne_zero (x := ∑ m ∈ S, t m • C m) (u := u)).mp
    (fun e => hsum (e ▸ map_zero f))] with i hi
  simpa only [Finset.sum_apply, Pi.smul_apply] using hi
end
section
variable {ν K : Type} [Field K] [NumberField K]
private lemma trace_detect {x : K} (hx : x ≠ 0) :
    ∃ b : 𝓞 K, Algebra.trace ℚ K (x * b.val) ≠ 0 := by
  have ha : IsAlgebraic ℤ x⁻¹ :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨n, hn, hi⟩ := ha.exists_integral_multiple
  refine ⟨⟨_, hi⟩, ?_⟩
  change Algebra.trace ℚ K (x * (n • x⁻¹)) ≠ 0
  rw [mul_smul_comm, mul_inv_cancel₀ hx, zsmul_eq_mul, mul_one,
    ← map_intCast (algebraMap ℚ K), Algebra.trace_algebraMap, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (by exact_mod_cast hn)
private lemma trace_dot {S : Finset ν} {a : ν → ℚ} {y : ν → 𝓞 K}
    (hy : ∑ m ∈ S, a m • (y m).val ≠ 0) :
    ∃ b : 𝓞 K, ∑ m ∈ S, (Algebra.trace ℤ _ (y m * b)) • a m ≠ 0 := by
  obtain ⟨b, hb⟩ := trace_detect hy
  rw [Finset.sum_mul, map_sum] at hb
  refine ⟨b, ?_⟩
  simp_rw [zsmul_eq_mul, Algebra.coe_trace_int]
  convert hb using 1
  apply Finset.sum_congr rfl
  intro m _
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
  rfl
variable [IsGalois ℚ K]
private lemma trace_sum (x : 𝓞 K) :
    (Algebra.trace ℤ _ x : 𝓞 K) = ∑ σ : Gal(K/ℚ), RingOfIntegers.mapRingHom σ.toRingHom x := by
  have h := trace_eq_sum_automorphisms (K := ℚ) (x := x.val)
  rw [← Algebra.coe_trace_int, map_intCast] at h
  apply RingOfIntegers.ext
  simp only [map_intCast, map_sum]
  exact h
private lemma reduce_dot {R : Type} [CommRing R] (red : 𝓞 K →+* R)
    {S : Finset ν} {y : ν → 𝓞 K} {b : 𝓞 K} {c : ν → R}
    (h : ∑ m ∈ S, (Algebra.trace ℤ _ (y m * b)) • c m ≠ 0) :
    ∃ σ : Gal(K/ℚ), ∑ m ∈ S, c m * red (RingOfIntegers.mapRingHom σ.toRingHom (y m)) ≠ 0 := by
  contrapose! h
  simp_rw [zsmul_eq_mul, ← map_intCast red, trace_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  simp_rw [map_mul]
  rw [show (0 : R) = (∑ m ∈ S, c m * red (RingOfIntegers.mapRingHom σ.toRingHom (y m))) *
      red (RingOfIntegers.mapRingHom σ.toRingHom b) by rw [h, zero_mul], Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm, mul_assoc]
end
section
variable [Finite α]
private lemma equation {u : Ultrafilter ι} {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (hp : Tendsto p u atTop)
    {P : (i : ι) → MvPolynomial α (ZMod (p i))} {d : ℕ}
    (hne : ∀ i, P i ≠ 0) (hd : ∀ i, (P i).IsHomogeneous d) :
    ∃ Q : MvPolynomial α ℚ, Q ≠ 0 ∧ Q.IsHomogeneous d ∧
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (x : α → 𝓞 K),
      aeval (fun j => (x j).val) Q ≠ 0 →
        ∀ᶠ i in u, ∀ red : 𝓞 K →+* ZMod (p i),
          ∃ σ : Gal(K/ℚ), eval (red ∘ RingOfIntegers.mapRingHom σ.toRingHom ∘ x) (P i) ≠ 0 := by
  classical
  let S : Finset (α →₀ ℕ) := (Finsupp.finite_of_degree_eq d).toFinset
  have hS (m) : m ∈ S ↔ m.degree = d := Set.Finite.mem_toFinset _
  have hs (i) : (P i).support ⊆ S := by
    intro m hm
    rw [hS, Finsupp.degree_eq_weight_one]
    exact hd i (mem_support_iff.mp hm)
  have hc (i) : ∃ m ∈ S, (P i).coeff m ≠ 0 := by
    obtain ⟨m, hm⟩ := support_nonempty.mpr (hne i)
    exact ⟨m, hs i hm, mem_support_iff.mp hm⟩
  obtain ⟨a, ⟨m, hm, ha⟩, proj⟩ := projection (c := fun i m => (P i).coeff m) hp hc
  refine ⟨∑ m ∈ S, monomial m (a m), ?_, ?_, ?_⟩
  · intro h
    exact ha (by
      simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hm] using congrArg (fun x : MvPolynomial α ℚ => x.coeff m) h)
  · exact IsHomogeneous.sum _ _ _ fun e he => isHomogeneous_monomial _ ((hS e).mp he)
  intro K _ _ _ x hx
  let y (e : α →₀ ℕ) := ∏ j ∈ e.support, x j ^ e j
  have hy : ∑ e ∈ S, a e • (y e).val ≠ 0 := by
    simpa only [map_sum, aeval_monomial, Finsupp.prod, y, RingOfIntegers.coe_eq_algebraMap,
      map_prod, map_pow, Algebra.smul_def] using hx
  obtain ⟨b, hb⟩ := trace_dot hy
  filter_upwards [proj _ hb] with i hi red
  obtain ⟨σ, hσ⟩ := reduce_dot red hi
  refine ⟨σ, ?_⟩
  rw [eval_eq, Finset.sum_subset (hs i)]
  · simpa only [Function.comp_apply, y, map_prod, map_pow] using hσ
  · intro e _ he
    rw [notMem_support_iff.mp he, zero_mul]
end
section
open OAI.NumberTheory.Transcendence (qbar)
private abbrev Stage := FiniteGaloisIntermediateField ℚ qbar
local instance (K : Stage) : NumberField K := NumberField.of_module_finite ℚ K
private lemma eventually_embed (L : Type) [Field L] [NumberField L] :
    ∀ᶠ K : Stage in atTop, Nonempty (L →ₐ[ℚ] K) := by
  let K₀ : Stage :=
    { toIntermediateField := IntermediateField.normalClosure ℚ L qbar
      finiteDimensional := normalClosure.is_finiteDimensional _ _ _
      isGalois := IsGalois.normalClosure _ _ _ }
  let f : L →ₐ[ℚ] K₀ :=
    (normalClosure.algHomEquiv ℚ L qbar).symm IsAlgClosed.lift
  exact (eventually_ge_atTop K₀).mono fun K h =>
    ⟨(IntermediateField.inclusion
      (show K₀.toIntermediateField ≤ K.toIntermediateField from h)).comp f⟩
private lemma common [Finite ι] (L : ι → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      ∀ i, Nonempty (L i →ₐ[ℚ] K) := by
  obtain ⟨K, h⟩ := (eventually_all.mpr (fun i => eventually_embed (L i))).exists
  exact ⟨K, inferInstance, inferInstance, K.isGalois, h⟩
private lemma supply (s p₀ : ℕ) :
    ∃ (ι : Type) (u : Ultrafilter ι) (p : ι → ℕ) (_ : ∀ i, Fact (p i).Prime),
      Tendsto p u atTop ∧ (∀ i, p₀ ≤ p i) ∧
      ∀ (K : Type) [Field K] [NumberField K],
        ∀ᶠ i in u, Nonempty (𝓞 K →+* W (p i) s (ZMod (p i))) := by
  let u := Ultrafilter.of (atTop : Filter (Stage × ℕ))
  have hu : (u : Filter (Stage × ℕ)) ≤ atTop := Ultrafilter.of_le _
  have h (i : Stage × ℕ) : ∃ p : ℕ, ∃ _ : Fact p.Prime,
      max p₀ i.2 ≤ p ∧ Nonempty (𝓞 i.1 →+* W p s (ZMod p)) := by
    obtain ⟨p, ⟨hp, h⟩, hle⟩ :=
      ((OAI.NumberTheory.ABC.Witt.frequently_witt (𝓞 i.1) s).and_eventually
        (eventually_ge_atTop (max p₀ i.2))).exists
    exact ⟨p, hp, hle, h⟩
  choose p hp hle hred using h
  refine ⟨_, u, p, hp, tendsto_atTop.mpr fun b => ?_,
    fun i => (le_max_left ..).trans (hle i), ?_⟩
  · exact ((eventually_ge_atTop ((⊥ : Stage), b)).filter_mono hu).mono
      fun i hi => hi.2.trans ((le_max_right ..).trans (hle i))
  intro K _ _
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (eventually_embed K)
  filter_upwards [(eventually_ge_atTop (K₀, 0)).filter_mono hu] with i hi
  obtain ⟨f⟩ := hK₀ i.1 hi.1
  obtain ⟨red⟩ := hred i
  exact ⟨red.comp (RingOfIntegers.mapRingHom f.toRingHom)⟩
end
variable (good : (p : ℕ) → [Fact p.Prime] → MvPolynomial α (ZMod p) → Prop)
public def Works (s : ℕ) [NeZero s] (Q : MvPolynomial α ℚ) : Prop :=
  ∀ (J : Type) [Finite J] (L : J → Type) [∀ j, Field (L j)] [∀ j, NumberField (L j)]
    (x : (j : J) → α → 𝓞 (L j)),
    (∀ j, aeval (fun a => (x j a).val) Q ≠ 0) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : (j : J) → L j →+* K),
      ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
        ∃ P, good p P ∧
          ∀ j, eval (W.base ∘ red ∘ RingOfIntegers.mapRingHom (f j) ∘ x j) P ≠ 0
theorem descend [Finite α] (d s : ℕ) [NeZero s]
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
       ∃ P : MvPolynomial α (ZMod p), P ≠ 0 ∧ P.IsHomogeneous d ∧ good p P) :
    ∃ Q : MvPolynomial α ℚ, Q ≠ 0 ∧ Q.IsHomogeneous d ∧ Works good s Q := by
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp h
  obtain ⟨I, u, p, hp, ht, hle, hred⟩ := supply s p₀
  choose P hne hd hg using fun i => @hp₀ _ (hle i) (hp i)
  obtain ⟨Q, hQ, hQd, hspec⟩ := equation ht hne hd
  refine ⟨Q, hQ, hQd, ?_⟩
  intro J _ L _ _ x hx
  obtain ⟨K, _, _, _, hem⟩ := common L
  let f (j : J) := (hem j).some
  let y (j : J) := RingOfIntegers.mapRingHom (f j).toRingHom ∘ x j
  have hy (j : J) : aeval (fun a => (y j a).val) Q ≠ 0 := by
    change aeval (fun a => f j (x j a).val) Q ≠ 0
    rw [← comp_aeval_apply]
    exact (map_ne_zero (f j)).mpr (hx j)
  have main : ∃ᶠ n : ℕ in atTop, ∃ σ : J → Gal(K/ℚ),
      ∃ (_ : Fact n.Prime) (red : 𝓞 K →+* W n s (ZMod n)), ∃ P,
        good n P ∧ ∀ j, eval
          (W.base ∘ red ∘ RingOfIntegers.mapRingHom (σ j).toRingHom ∘ y j) P ≠ 0 := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [hred K, eventually_all.mpr fun j => hspec K (y j) (hy j)] with i hr hi
    obtain ⟨red⟩ := hr
    choose σ hσ using fun j => hi j (W.base.comp red)
    exact ⟨σ, hp i, red, P i, hg i, hσ⟩
  obtain ⟨σ, hσ⟩ := frequently_exists.mp main
  exact ⟨K, inferInstance, inferInstance,
    fun j => (σ j).toRingHom.comp (f j).toRingHom, hσ⟩
end Descent
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end

-- === MOD 114: OAI.NumberTheory.Transcendence.Arith.Place.Relative ===
section
section
noncomputable section
open NumberField Function Filter
namespace OAI.NumberTheory.Transcendence.Arith
variable {F K L M : Type*} [Field F] [NumberField F]
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
public instance [Algebra K L] : MulAction Gal(L/K) (Place L) where
  smul g := comap (g.symm : L →+* L)
  one_smul := comap_id
  mul_smul g k w := comap_comp w (k.symm : L →+* L) (g.symm : L →+* L)
omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : Place L) :
    g • w = w.comap (g.symm : L →+* L) := rfl
end Place
namespace FinPlace
public instance [Algebra K L] : MulAction Gal(L/K) (FinPlace L) where
  smul g := comap (g.symm : L →+* L)
  one_smul v := Place.fin.inj (one_smul Gal(L/K) (Place.fin v))
  mul_smul g k v := Place.fin.inj (mul_smul g k (Place.fin v))
omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : FinPlace L) :
    g • w = w.comap (g.symm : L →+* L) := rfl
public def relE (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.ramificationIdx (𝓞 K)
public def relF (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.inertiaDeg (𝓞 K)
end FinPlace
namespace Place
public def relDeg (i : K →+* L) (w : Place L) : ℕ := w.deg / (w.comap i).deg
public def algebraUnits (v : Place K) : Kˣ →* v.Completionˣ :=
  Units.map (algebraMap _ _).toMonoidHom
@[simp]  lemma coe_algebraUnits (v : Place K) (x : Kˣ) :
    (v.algebraUnits x : v.Completion) = algebraMap K v.Completion x := rfl
variable {i : K →+* L} {v : Place K} {w : Place L}
public def mapUnits (h : w.comap i = v) : v.Completionˣ →* w.Completionˣ :=
  Units.map (map i h).toMonoidHom
public def normMap (h : w.comap i = v) : w.Completionˣ →* v.Completionˣ :=
  letI := mapAlgebra i h
  Units.map (Algebra.norm v.Completion)
end Place
namespace FinPlace
open Place
variable (v : FinPlace K)
public def ord (x : (fin v).Completionˣ) : ℤ := - (v.norm_eq_step x.ne_zero).choose
lemma norm_eq (x : (fin v).Completionˣ) : ‖(x : (fin v).Completion)‖ = v.step ^ (-v.ord x) :=
  neg_neg (v.norm_eq_step x.ne_zero).choose ▸ (v.norm_eq_step x.ne_zero).choose_spec
lemma ord_eq_iff (x : (fin v).Completionˣ) (n : ℤ) :
    v.ord x = n ↔ ‖(x : (fin v).Completion)‖ = v.step ^ (-n) := by
  rw [norm_eq, (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff, neg_inj]
@[simp]  lemma ord_one : v.ord 1 = 0 := by simp [ord_eq_iff]
@[simp]  lemma ord_mul (x y : (fin v).Completionˣ) : v.ord (x * y) = v.ord x + v.ord y := by
  rw [ord_eq_iff, Units.val_mul, norm_mul, norm_eq, norm_eq,
    ← zpow_add₀ v.step_pos.ne', neg_add]
public def ordHom : (fin v).Completionˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (v.ord x)
  map_one' := v.ord_one
  map_mul' := v.ord_mul
lemma ord_surjective : Surjective v.ord := by
  intro n
  obtain ⟨a, ha⟩ := v.exists_norm_eq_step_zpow (-n)
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zpow_pos v.step_pos _)
  exact ⟨Units.mk0 a ha0, (v.ord_eq_iff ..).mpr ha⟩
public def uniformizer : (fin v).Completionˣ := (v.ord_surjective 1).choose
@[simp]  lemma ord_uniformizer : v.ord v.uniformizer = 1 := (v.ord_surjective 1).choose_spec
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD 115: OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas ===
section
section
noncomputable section
open NumberField Function Filter Topology
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}
public abbrev Above (i : K →+* L) (v : Place K) := {w // comap i w = v}
public instance (i : K →+* L) (v : Place K) : Fintype (Above i v) :=
  (finite_comap i v).fintype
public instance (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩
lemma finrank_eq (h : w.comap i = v) :
    letI := mapAlgebra i h
    Module.finrank v.Completion w.Completion = w.relDeg i := by
  rw [relDeg, deg_eq_mul_finrank i h, h, Nat.mul_div_cancel_left _ v.deg_pos]
lemma deg_eq (h : w.comap i = v) : w.deg = v.deg * w.relDeg i := by
  rw [deg_eq_mul_finrank i h, finrank_eq h]
lemma relDeg_pos (i : K →+* L) (w : Place L) : 0 < w.relDeg i :=
  Nat.pos_of_mul_pos_left ((deg_eq (i := i) rfl (w := w)) ▸ w.deg_pos)
@[simp]  lemma relDeg_id (v : Place K) : v.relDeg (RingHom.id K) = 1 := by
  rw [relDeg, comap_id, Nat.div_self v.deg_pos]
lemma relDeg_comp (i : K →+* L) (j : L →+* M) (u : Place M) :
    u.relDeg (j.comp i) = (u.comap j).relDeg i * u.relDeg j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).deg_pos
  rw [← deg_eq (i := j.comp i) rfl, u.comap_comp, ← mul_assoc, ← deg_eq (i := i) rfl,
    ← deg_eq (i := j) rfl]
lemma relDeg_equiv (e : K ≃+* L) (w : Place L) : w.relDeg e.toRingHom = 1 := by
  have := relDeg_comp e.symm.toRingHom e.toRingHom w
  rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
    RingHom.ext e.apply_symm_apply, relDeg_id] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm
lemma sum_weight_above (i : K →+* L) (v : Place K) :
    ∑ w : Above i v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp only [finsum_eq_if]
  exact sum_weight_comap i v
lemma mul_relDeg_weight [Algebra K L] (h : w.comap (algebraMap K L) = v) :
    w.relDeg (algebraMap K L) * v.weight = Module.finrank K L * w.weight := by
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h2 : (Module.finrank K L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [weight, weight, deg_eq h, ← Module.finrank_mul_finrank ℚ K L]
  push_cast
  field_simp
lemma sum_relDeg (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : Place K) :
    ∑ w : Above (algebraMap K L) v, w.val.relDeg (algebraMap K L) = Module.finrank K L := by
  apply_fun (Nat.cast : ℕ → ℝ)
  · apply mul_right_cancel₀ v.weight_pos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun w _ => mul_relDeg_weight w.property).trans ?_
    rw [← Finset.mul_sum, sum_weight_above]
  · exact Nat.cast_injective
lemma denseRange_algebraUnits (v : Place K) : DenseRange v.algebraUnits := by
  intro x
  rw [mem_closure_iff]
  intro s hs hx
  obtain ⟨y, z, hz, he⟩ := v.denseRange_algebraMap.exists_mem_open
    (Units.isOpenMap_val _ hs) (Set.Nonempty.image _ ⟨x, hx⟩)
  have hy : y ≠ 0 := by
    rintro rfl
    exact z.ne_zero (he.trans (map_zero _))
  exact ⟨z, hz, Units.mk0 y hy, Units.ext he.symm⟩
lemma continuous_mapUnits (h : w.comap i = v) : Continuous (mapUnits h) :=
  Units.continuous_map (continuous_map i h)
@[simp]  lemma coe_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    (mapUnits h x : w.Completion) = map i h x := rfl
lemma norm_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    ‖(mapUnits h x : w.Completion)‖ = ‖(x : v.Completion)‖ := norm_map i h x
lemma mapUnits_injective (h : w.comap i = v) : Injective (mapUnits h) :=
  fun _ _ he => Units.ext ((map i h).injective (congrArg Units.val he))
@[simp]  lemma mapUnits_algebraUnits (h : w.comap i = v) (x : Kˣ) :
    mapUnits h (v.algebraUnits x) = w.algebraUnits (Units.map i.toMonoidHom x) :=
  Units.ext (map_algebraMap i h x)
lemma mapUnits_comp (h : w.comap i = v) (h' : u.comap j = w) (x : v.Completionˣ) :
    mapUnits (comap_comp_eq h h') x = mapUnits h' (mapUnits h x) :=
  Units.ext (map_comp_apply i j h h' x)
lemma mapUnits_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    mapUnits h = mapUnits h' := by subst k; rfl
@[simp]  lemma mapUnits_id (v : Place K) (x : v.Completionˣ) :
    mapUnits v.comap_id x = x := Units.ext (DFunLike.congr_fun (map_id v) x.val)
lemma mapUnits_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x : v.Completionˣ) :
    mapUnits (comap_symm_eq e h) (mapUnits h x) = x :=
  Units.ext (map_symm_apply_apply e h x)
lemma coe_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    letI := mapAlgebra i h
    (normMap h x : v.Completion) = Algebra.norm v.Completion (x : w.Completion) := rfl
lemma normMap_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    normMap h (mapUnits h x) = x ^ w.relDeg i := by
  let := mapAlgebra i h
  apply Units.ext
  rw [← finrank_eq h]
  exact Algebra.norm_algebraMap x.val
lemma mapAlgebra_comp_tower (h : w.comap i = v) (h' : u.comap j = w) :
    letI := mapAlgebra i h
    letI := mapAlgebra j h'
    letI := mapAlgebra (j.comp i) (comap_comp_eq h h')
    IsScalarTower v.Completion w.Completion u.Completion := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  exact IsScalarTower.of_algebraMap_eq (map_comp_apply i j h h')
lemma normMap_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    normMap h = normMap h' := by subst k; rfl
lemma normMap_comp (h : w.comap i = v) (h' : u.comap j = w) (x : u.Completionˣ) :
    normMap (comap_comp_eq h h') x = normMap h (normMap h' x) := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  have := mapAlgebra_comp_tower h h'
  exact Units.ext Algebra.norm_norm.symm
@[simp]  lemma normMap_id (v : Place K) (x : v.Completionˣ) :
    normMap v.comap_id x = x := by simpa using normMap_mapUnits v.comap_id x
lemma normMap_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    normMap h = mapUnits (comap_symm_eq e h) := by
  refine MonoidHom.ext fun x => ?_
  rw [← mapUnits_symm e.symm (comap_symm_eq e h) x]
  change normMap h (mapUnits h _) = mapUnits _ (mapUnits h _)
  rw [normMap_mapUnits, mapUnits_symm e, relDeg_equiv, pow_one]
lemma mapUnits_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    mapUnits h = normMap (comap_symm_eq e h) := (normMap_equiv e.symm _).symm
lemma normMap_mapEquiv {F : Type*} [Field F] [NumberField F]
    {k : M →+* F} {z : Place F} (e : K ≃+* M) (e' : L ≃+* F)
    (hi : w.comap i = v) (hk : z.comap k = u)
    (he : u.comap e.toRingHom = v) (he' : z.comap e'.toRingHom = w)
    (h : ∀ x, k (e x) = e' (i x)) (x : w.Completionˣ) :
    normMap hk (mapUnits he' x) = mapUnits he (normMap hi x) := by
  rw [mapUnits_equiv e', mapUnits_equiv e, ← normMap_comp, ← normMap_comp]
  refine DFunLike.congr_fun (normMap_congr (RingHom.ext fun y => ?_) _ _) x
  change e'.symm (k y) = i (e.symm y)
  apply e'.injective
  rw [← h, e'.apply_symm_apply, e.apply_symm_apply]
end Place
section norm
variable (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    {E : Type*} [NormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
omit [FiniteDimensional F E] in
lemma continuous_algebraNorm : Continuous (Algebra.norm F : E →* F) :=
  ContinuousLinearMap.continuous_det.comp (ContinuousLinearMap.mul F E).continuous
lemma norm_algebraNorm (x : E) : ‖Algebra.norm F x‖ = ‖x‖ ^ Module.finrank F E := by
  have lower (y : E) (h : Algebra.norm F y = 1) : 1 ≤ ‖y‖ := by
    by_contra! hy
    have t := ((continuous_algebraNorm F).tendsto _).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy)
    simp only [Function.comp_def, map_pow, h, one_pow, Algebra.norm_zero] at t
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)
  obtain rfl | hx := eq_or_ne x 0
  · rw [Algebra.norm_zero, norm_zero, norm_zero, zero_pow Module.finrank_pos.ne']
  let y := x ^ Module.finrank F E / algebraMap F E (Algebra.norm F x)
  have h0 : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hy : Algebra.norm F y = 1 := by
    dsimp only [y]
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv,
      Algebra.norm_algebraMap, map_pow, mul_inv_cancel₀ (pow_ne_zero _ h0)]
  have hy' := lower y⁻¹ (by rw [Algebra.norm_inv, hy, inv_one])
  rw [norm_inv, one_le_inv₀ (zero_lt_one.trans_le (lower y hy))] at hy'
  have hh := le_antisymm (lower y hy) hy'
  dsimp only [y] at hh
  rw [norm_div, norm_pow, norm_algebraMap', eq_div_iff (norm_ne_zero_iff.mpr h0), one_mul] at hh
  exact hh
end norm
namespace Place
variable {i : K →+* L} {v : Place K} {w : Place L}
lemma continuous_normMap (h : w.comap i = v) : Continuous (normMap h) := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  exact Units.continuous_map (continuous_algebraNorm _)
lemma norm_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    ‖(normMap h x : v.Completion)‖ = ‖(x : w.Completion)‖ ^ w.relDeg i := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  rw [← finrank_eq h]
  exact norm_algebraNorm _ x.val
end Place
namespace FinPlace
open Place
variable (v : FinPlace K)
lemma ord_inv (x : (fin v).Completionˣ) : v.ord x⁻¹ = -v.ord x :=
  map_inv v.ordHom x
lemma ord_pow (x : (fin v).Completionˣ) (n : ℕ) : v.ord (x ^ n) = n * v.ord x :=
  map_pow v.ordHom x n
lemma ord_zpow (x : (fin v).Completionˣ) (n : ℤ) : v.ord (x ^ n) = n * v.ord x :=
  map_zpow v.ordHom x n
lemma ord_div (x y : (fin v).Completionˣ) : v.ord (x / y) = v.ord x - v.ord y :=
  map_div v.ordHom x y
lemma ord_eq_zero_iff (x : (fin v).Completionˣ) :
    v.ord x = 0 ↔ ‖(x : (fin v).Completion)‖ = 1 := by simp [ord_eq_iff]
lemma ord_nonneg_iff (x : (fin v).Completionˣ) :
    0 ≤ v.ord x ↔ ‖(x : (fin v).Completion)‖ ≤ 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).le_iff_le,
    neg_nonpos]
lemma ord_pos_iff (x : (fin v).Completionˣ) :
    0 < v.ord x ↔ ‖(x : (fin v).Completion)‖ < 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).lt_iff_lt,
    neg_neg_iff_pos]
lemma continuous_ord : Continuous v.ord := by
  rw [continuous_def]
  intro s _
  rw [show v.ord ⁻¹' s = ⋃ n ∈ s, v.ord ⁻¹' {n} by ext; simp]
  apply isOpen_biUnion
  intro n _
  rw [show v.ord ⁻¹' {n} = Units.val ⁻¹' Metric.sphere 0 (v.step ^ (-n)) by
    ext x; simp [ord_eq_iff]]
  exact (IsUltrametricDist.isOpen_sphere _ (zpow_ne_zero _ v.step_pos.ne')).preimage
    Units.continuous_val
lemma continuous_ordHom : Continuous v.ordHom := v.continuous_ord
open scoped nonZeroDivisors in
lemma ord_algebraUnits (x : Kˣ) :
    v.ord ((fin v).algebraUnits x) =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val) := by
  rw [ord_eq_iff, coe_algebraUnits, Place.norm_algebraMap, abv_fin, ← radius_span]
  exact radius_eq _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
lemma norm_pow_deg (x : (fin v).Completionˣ) :
    ‖(x : (fin v).Completion)‖ ^ v.deg = (v.asIdeal.absNorm : ℝ) ^ (-v.ord x) := by
  rw [norm_eq, ← step_pow_deg]
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]
@[simp]  lemma comap_id : v.comap (RingHom.id K) = v :=
  Place.fin.inj (Place.comap_id (fin v))
variable {v} {w : FinPlace L} {i : K →+* L}
lemma comap_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  Place.fin.inj ((fin u).comap_comp j i)
omit [NumberField K] [NumberField L] in
lemma over_rel (h : w.comap i = v) : (fin w).comap i = fin v := congrArg fin h
omit [NumberField K] [NumberField L] in
lemma liesOver_iff [Algebra K L] :
    w.asIdeal.LiesOver v.asIdeal ↔ w.comap (algebraMap K L) = v :=
  ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.1.symm,
   fun h => ⟨congrArg _ h.symm⟩⟩
omit [NumberField L] in
lemma e_eq (h : w.comap i = v) : w.e = v.e * w.relE i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.ramificationIdx_tower v.asIdeal w.asIdeal
lemma relE_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relE i :=
  Nat.pos_of_mul_pos_left ((e_eq (i := i) (w := w) rfl) ▸ w.e_pos)
omit [NumberField K] [NumberField L] in
lemma f_eq (h : w.comap i = v) : w.f = v.f * w.relF i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.inertiaDeg_tower v.asIdeal w.asIdeal
omit [NumberField K] in
lemma relF_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relF i :=
  Nat.pos_of_mul_pos_left ((f_eq (i := i) (w := w) rfl) ▸ w.f_pos)
lemma relDeg_fin (i : K →+* L) (w : FinPlace L) :
    (fin w).relDeg i = w.relE i * w.relF i := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap i).deg_pos
  rw [show (w.comap i).deg = (fin (w.comap i)).deg from rfl,
    ← Place.deg_eq (over_rel (i := i) rfl), deg_fin, deg_fin, deg, deg,
    e_eq (i := i) rfl, f_eq (i := i) rfl]
  exact mul_mul_mul_comm ..
lemma step_pow_relE (h : w.comap i = v) : w.step ^ w.relE i = v.step := by
  apply pow_left_inj₀ (pow_nonneg w.step_pos.le _) v.step_pos.le v.e_pos.ne' |>.mp
  rw [← pow_mul', ← e_eq h, step_pow_e, step_pow_e, ← h, resPrime_comap]
lemma absNorm_relF (h : w.comap i = v) :
    w.asIdeal.absNorm = v.asIdeal.absNorm ^ w.relF i := by
  rw [absNorm_eq, absNorm_eq, ← pow_mul, ← f_eq h, ← h, resPrime_comap]
lemma ord_mapUnits (h : (fin w).comap i = fin v) (x : (fin v).Completionˣ) :
    w.ord (mapUnits h x) = w.relE i * v.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_mapUnits, norm_eq, ← mul_neg, zpow_mul, zpow_natCast,
    step_pow_relE he]
lemma ord_normMap (h : (fin w).comap i = fin v) (x : (fin w).Completionˣ) :
    v.ord (normMap h x) = w.relF i * w.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_normMap, norm_eq, relDeg_fin, ← zpow_natCast, ← zpow_mul',
    Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, step_pow_relE he, mul_neg]
lemma relE_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relE (j.comp i) = (u.comap j).relE i * u.relE j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).e_pos
  rw [← e_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← e_eq (i := i) rfl, ← e_eq (i := j) rfl]
lemma relE_equiv (e : K ≃+* L) (w : FinPlace L) : w.relE e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_right this
@[simp]  lemma relE_id (v : FinPlace K) : v.relE (RingHom.id K) = 1 :=
  relE_equiv (.refl _) v
lemma relF_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relF (j.comp i) = (u.comap j).relF i * u.relF j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).f_pos
  rw [← f_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← f_eq (i := i) rfl, ← f_eq (i := j) rfl]
lemma relF_equiv (e : K ≃+* L) (w : FinPlace L) : w.relF e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_left this
@[simp]  lemma relF_id (v : FinPlace K) : v.relF (RingHom.id K) = 1 :=
  relF_equiv (.refl _) v
lemma eventually_relE (i : K →+* L) : ∀ᶠ w : FinPlace L in cofinite, w.relE i = 1 := by
  let := i.toAlgebra
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ from differentIdeal_ne_bot)
  have hx' : (x : L) ≠ 0 := by exact_mod_cast hx0
  filter_upwards [eventually_iff_fin.mp (eventually_one hx')] with w hw
  have hunr : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    not_dvd_differentIdeal_iff.mp fun hd =>
      (w.abv_eq_one_iff x).mp hw ((Ideal.dvd_iff_le.mp hd) hx)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
end FinPlace
namespace Place
lemma tendsto_comap (i : K →+* L) : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)
omit [NumberField K] [NumberField L] in
lemma eventually_above (i : K →+* L) {P : Place L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Above i v, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro v hv
  change ¬ ∀ w : Above i v, P w.val at hv
  obtain ⟨w, hw⟩ := not_forall.mp hv
  exact ⟨w.val, hw, w.property⟩
public def aboveComp (i : K →+* L) (j : L →+* M) (v : Place K) :
    Above (j.comp i) v ≃ Σ w : Above i v, Above j w.val where
  toFun u := ⟨⟨u.val.comap j, (comap_comp ..).symm.trans u.property⟩, u.val, rfl⟩
  invFun z := ⟨z.2.val, comap_comp_eq z.1.property z.2.property⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨w, _⟩, u, (h : u.comap j = w)⟩; subst w; rfl
public instance (e : K ≃+* L) (v : Place K) : Subsingleton (Above e.toRingHom v) where
  allEq w z := Subtype.ext
    ((comap_symm_eq e w.property).symm.trans (comap_symm_eq e z.property))
public instance (v : Place K) : Subsingleton (Above (RingHom.id K) v) :=
  inferInstanceAs (Subsingleton (Above (RingEquiv.refl K).toRingHom v))
variable [Algebra K L] (g : Gal(L/K)) (w : Place L)
omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  show (g⁻¹ • g • w) = w from inv_smul_smul ..
omit [NumberField K] in
lemma smul_eq_iff (z : Place L) :
    g • w = z ↔ z.comap (g : L →+* L) = w :=
  (eq_comm.trans (inv_smul_eq_iff ..).symm)
omit [NumberField K] in
@[simp]  lemma base_smul : (g • w).base = w.base := base_comap ..
omit [NumberField K] in
@[simp]  lemma deg_smul : (g • w).deg = w.deg := by
  rw [deg_eq (comap_smul_self g w)]
  exact (congrArg (w.deg * ·) (relDeg_equiv g.toRingEquiv _)).trans (mul_one _)
omit [NumberField K] in
@[simp]  lemma weight_smul : (g • w).weight = w.weight := by simp [weight]
omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := abv_comap ..
omit [NumberField K] in
@[simp]  lemma abv_smul_apply (x : L) : (g • w).abv (g x) = w.abv x := by
  simp [abv_smul]
@[simp]  lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  ext fun x => by simp [abv_smul]
@[simp]  lemma relDeg_smul :
    (g • w).relDeg (algebraMap K L) = w.relDeg (algebraMap K L) := by simp [relDeg]
public instance (v : Place K) : MulAction Gal(L/K) (Above (algebraMap K L) v) where
  smul s z := ⟨s • z.val, (comap_smul _ _).trans z.property⟩
  one_smul _ := Subtype.ext (one_smul Gal(L/K) _)
  mul_smul s t _ := Subtype.ext (mul_smul s t _)
@[simp]  lemma Above.val_smul {v : Place K} (z : Above (algebraMap K L) v) :
    (g • z).val = g • z.val := rfl
omit [NumberField K] in
lemma smul_fin (z : FinPlace L) : g • fin z = fin (g • z) := rfl
omit [NumberField K] in
lemma smul_inf (z : InfinitePlace L) : g • inf z = inf (g • z) := rfl
lemma normMap_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : y.Completionˣ) :
    normMap hz (mapUnits h x) = normMap hy x :=
  (normMap_mapEquiv (.refl K) g.toRingEquiv hy hz (comap_id v) h
    (fun a => (g.commutes a).symm) x).trans (mapUnits_id ..)
lemma mapUnits_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : v.Completionˣ) :
    mapUnits h (mapUnits hy x) = mapUnits hz x := by
  rw [← mapUnits_comp, mapUnits_congr (RingHom.ext g.commutes) _ hz]
end Place
namespace FinPlace
public abbrev Above (i : K →+* L) (v : FinPlace K) := {w // comap i w = v}
open Place
variable (i : K →+* L) (v : FinPlace K)
public def aboveEquiv : Above i v ≃ Place.Above i (fin v) :=
  Equiv.ofBijective (fun w => ⟨fin w.val, over_rel w.property⟩)
    ⟨fun _ _ h => Subtype.ext (Place.fin.inj (congrArg Subtype.val h)), by
      rintro ⟨_ | z, h⟩
      · cases h
      · exact ⟨⟨z, Place.fin.inj h⟩, rfl⟩⟩
public instance : Fintype (Above i v) := Fintype.ofEquiv _ (aboveEquiv i v).symm
public instance : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩
lemma finite_comap : {w | comap i w = v}.Finite :=
  Set.finite_coe_iff.mp (inferInstanceAs (Finite (Above i v)))
lemma comap_surjective : Surjective (comap i) := fun _ =>
  ⟨_, (Classical.arbitrary (Above i _)).property⟩
lemma tendsto_comap : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)
omit [NumberField K] [NumberField L] in
lemma eventually_above {P : FinPlace L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ a : FinPlace K in cofinite, ∀ w : Above i a, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro a ha
  obtain ⟨w, hw⟩ := not_forall.mp ha
  exact ⟨w.val, hw, w.property⟩
variable [Algebra K L] (g : Gal(L/K)) (w : FinPlace L)
omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  Place.fin.inj (Place.comap_smul_self g (fin w))
@[simp]  lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  Place.fin.inj (Place.comap_smul g (fin w))
omit [NumberField K] in
@[simp]  lemma resPrime_smul : (g • w).resPrime = w.resPrime := resPrime_comap ..
omit [NumberField K] in
@[simp]  lemma e_smul : (g • w).e = w.e := by
  rw [e_eq (comap_smul_self g w)]
  exact (congrArg _ (relE_equiv g.toRingEquiv _)).trans (mul_one _)
@[simp]  lemma relE_smul :
    (g • w).relE (algebraMap K L) = w.relE (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).e_pos
  rw [← e_eq (comap_smul g w), ← e_eq (i := algebraMap K L) rfl, e_smul]
omit [NumberField K] in
@[simp]  lemma f_smul : (g • w).f = w.f := by
  rw [f_eq (comap_smul_self g w)]
  exact (congrArg _ (relF_equiv g.toRingEquiv _)).trans (mul_one _)
@[simp]  lemma relF_smul :
    (g • w).relF (algebraMap K L) = w.relF (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).f_pos
  rw [← f_eq (comap_smul g w), ← f_eq (i := algebraMap K L) rfl, f_smul]
omit [NumberField K] in
@[simp]  lemma absNorm_smul : (g • w).asIdeal.absNorm = w.asIdeal.absNorm := by
  simp [absNorm_eq]
omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := Place.abv_smul g (fin w) x
open scoped Pointwise in
omit [NumberField K] in
lemma asIdeal_smul : (g • w).asIdeal = g • w.asIdeal :=
  Ideal.ext fun _ => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD 116: OAI.NumberTheory.ABC.PlaceExtension ===
section
section
namespace OAI.NumberTheory.ABC
open Real
open OAI.NumberTheory.Transcendence.Arith Gauge
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
lemma step_le_abv (v : FinPlace K) {x : K} (h : 1 < v.abv x) : v.step ≤ v.abv x :=
  le_of_not_gt fun h' => h.not_ge ((v.abv_lt_step_iff x).mp h')
lemma step_le_step_comap (g : K →+* L) (w : FinPlace L) :
    w.step ≤ (w.comap g).step := by
  obtain ⟨x, hx⟩ := (w.comap g).exists_abv_eq_step_zpow 1
  rw [zpow_one, FinPlace.abv_comap] at hx
  exact (step_le_abv w (hx.symm ▸ FinPlace.one_lt_step (w.comap g))).trans_eq hx
lemma hasMean_comap (g : K →+* L) {f : Place K → ℝ} {m} (hf : HasMean f m) :
    HasMean (fun w => f (Place.comap g w)) m :=
  ⟨Place.hasFiniteSupport_comap g hf.light,
    (Place.weighted_comap g hf.light).trans hf.eq⟩
end OAI.NumberTheory.ABC
end
end

-- === MOD 117: OAI.NumberTheory.Vojta.Unbounded.RamificationMean ===
section
section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith NumberField OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
namespace OAI.NumberTheory.Vojta.Unbounded
section
variable (F : Type) [Field F] [NumberField F]
lemma logRD_nonneg : 0 ≤ normalizedLogDiscriminant F :=
  div_nonneg (Real.log_nonneg
    (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))) (by positivity)
lemma one_le_cost {u : ℝ} (hu : 0 ≤ u) : 1 ≤ cost u F :=
  one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).succ_le) hu)
    (le_add_of_nonneg_right (logRD_nonneg F))
lemma cost_pos (u : ℝ) : 0 < cost u F := by
  have h : 0 < Module.finrank ℚ F := Module.finrank_pos
  have := logRD_nonneg F
  unfold cost
  positivity
variable {E : Type} [Field E] [NumberField E]
lemma step_comap_fin (i : F →+* E) (w : FinPlace E) :
    step (w.place.comap i) = (w.relE i : ℝ) * step w.place := by
  rw [Place.comap_fin, step_eq_log, step_eq_log, ← Real.log_pow, FinPlace.step_pow_relE rfl]
lemma step_comap_ge (i : F →+* E) (w : Place E) : step w ≤ step (w.comap i) := by
  cases w with
  | inf _ => exact le_rfl
  | fin w =>
    rw [Place.comap_fin, step_eq_log, step_eq_log]
    exact Real.log_le_log w.step_pos (OAI.NumberTheory.ABC.step_le_step_comap i w)
variable [Algebra F E]
omit [NumberField F] [NumberField E] in
lemma relE_eq_ramificationIdx (w : FinPlace E) :
    w.relE (algebraMap F E) = w.asIdeal.ramificationIdx (𝓞 F) := rfl
public def localCharge (w : Place E) : ℝ := step (w.comap (algebraMap F E)) - step w
lemma localCharge_fin (w : FinPlace E) :
    localCharge F w.place = ((w.relE (algebraMap F E) : ℝ) - 1) * step w.place := by
  rw [localCharge, step_comap_fin, sub_mul, one_mul]
lemma localCharge_nonneg (w : Place E) : 0 ≤ localCharge F w :=
  sub_nonneg.mpr (step_comap_ge F _ w)
lemma localCharge_inf (v : InfinitePlace E) :
    localCharge F (Place.inf v) = 0 := sub_self 0
variable (E)
lemma finiteSupport_localCharge : Function.HasFiniteSupport (localCharge F (E := E)) := by
  apply Filter.eventually_cofinite.mp
  rw [Place.eventually_iff_fin]
  filter_upwards [FinPlace.eventually_relE (algebraMap F E)] with w hw
  rw [localCharge_fin, hw, Nat.cast_one, sub_self, zero_mul]
lemma finiteSupport_charge :
    Function.HasFiniteSupport fun w : FinPlace E =>
      ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm := by
  apply Filter.eventually_cofinite.mp
  filter_upwards [FinPlace.eventually_relE (algebraMap F E)] with w hw
  rw [← relE_eq_ramificationIdx, hw, Nat.cast_one, sub_self, zero_mul]
lemma charge_eq_mean : charge F E = Gauge.mean (localCharge F (E := E)) := by
  have h : Function.HasFiniteSupport fun v : Place E => v.weight * localCharge F v :=
    (finiteSupport_localCharge F E).mul_right _
  rw [Gauge.mean_place, Place.finsum_split h, Finset.sum_eq_zero (by simp [localCharge_inf]),
    zero_add, charge, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun w => ?_
  rw [localCharge_fin, mul_left_comm (Place.weight _), weight_mul_step,
    relE_eq_ramificationIdx, div_eq_mul_inv, ← mul_assoc]
lemma hasMean_localCharge : Gauge.HasMean (localCharge F (E := E)) (charge F E) :=
  ⟨finiteSupport_localCharge F E, (charge_eq_mean F E).symm⟩
lemma charge_nonneg : 0 ≤ charge F E := by
  rw [charge_eq_mean]
  exact Gauge.mean_nonneg (finiteSupport_localCharge F E) (localCharge_nonneg F)
lemma charge_self : charge F F = 0 := by
  have h : localCharge F = fun _ : Place F => 0 := by
    funext v
    rw [localCharge, Algebra.algebraMap_self, Place.comap_id, sub_self]
  rw [charge_eq_mean, h, Gauge.mean_zero]
end
section
variable (F : Type) [Field F] [NumberField F]
variable (M : Type) [Field M] [NumberField M]
variable (E : Type) [Field E] [NumberField E]
variable [Algebra F M] [Algebra F E] [Algebra M E]
variable [IsScalarTower F M E]
lemma localCharge_tower (w : Place E) :
    localCharge F w = localCharge F (w.comap (algebraMap M E)) + localCharge M w := by
  rw [localCharge, localCharge, localCharge, IsScalarTower.algebraMap_eq F M E,
    Place.comap_comp, sub_add_sub_cancel]
lemma charge_tower :
    charge F E = charge F M + charge M E := by
  rw [charge_eq_mean,
    ← ((OAI.NumberTheory.ABC.hasMean_comap (algebraMap M E) (hasMean_localCharge F M)).add
      (hasMean_localCharge M E)).eq]
  exact congrArg Gauge.mean (funext (localCharge_tower F M E))
lemma add_charge_le {f : Place M → ℝ} {g : Place E → ℝ} {x y : ℝ}
    (hf : Gauge.HasMean f x) (hg : Gauge.HasMean g y)
    (h : ∀ w, f (w.comap (algebraMap M E)) ≤ g w + localCharge M w) :
    x + charge F M ≤ y + charge F E := by
  rw [charge_tower F M E, add_comm (charge F M), ← add_assoc]
  exact add_le_add_left
    ((OAI.NumberTheory.ABC.hasMean_comap (algebraMap M E) hf).le (hg.add (hasMean_localCharge M E)) h) _
end
end OAI.NumberTheory.Vojta.Unbounded
end
end
end

-- === MOD 118: OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities ===
section
noncomputable section
open OAI.NumberTheory.Vojta.Geometry Filter Module OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Unbounded
public def NegligibleFieldCost {ι : Type} (u : Ultrafilter ι) (H : ι → ℝ) (F : ι → Type)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] : Prop :=
  ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
    ∀ C : ℝ → ℝ, ∀ᶠ i in u, C (r i) * cost (r i) (F i) ≤ H i
public def RelativeJacobianBound : Prop :=
  ∀ {ι K : Type} {F E : ι → Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra (F i) (E i)]
    {u : Ultrafilter ι} {eval : K → ∀ i, E i} (_heval : ArithmeticJacobian.IsEval u eval)
    (_hdeg : ∃ r, ∀ i, finrank (F i) (E i) ≤ r)
    {H : ι → ℝ} (_hlim : Tendsto H u atTop) (_cheap : NegligibleFieldCost u H F)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height (eval x i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (E i) → A,
    (∑ᶠ v : Place (E i), v.weight *
      (Real.log (v.abv (eval (J (sel v)) i)) -
        ArithmeticJacobian.penalty v (fun j => eval (f (sel v) j) i))) ≤
      charge (F i) (E i) + ε * H i
public def RationalJacobianBound : Prop :=
  ∀ {ι K : Type} {F : ι → Type} [Field K] [CharZero K] [Countable K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {H : ι → ℝ} (_hlim : Tendsto H u atTop) (_cheap : NegligibleFieldCost u H F)
    (φ : K →+* Ultrafield u F)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I] (x : I → K)
    (_ : AlgebraicIndependent ℚ x) (_ : IntermediateField.adjoin ℚ (Set.range x) = ⊤)
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (F i) → A,
    (∑ᶠ v : Place (F i), v.weight *
      (Real.log (v.abv ((φ (J (sel v))).rep i)) -
        ArithmeticJacobian.penalty v (fun j => (φ (f (sel v) j)).rep i))) ≤
      ε * H i
end OAI.NumberTheory.Vojta.Unbounded
end
end

-- === MOD 119: OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module (Basis finrank)
open scoped Classical
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {S : Set V} {h : V → ℝ}
lemma mem_lowSpan {x : V} {t : ℝ} (hm : x ∈ S) (hx : h x ≤ t) :
    x ∈ lowSpan K S h t :=
  Submodule.subset_span ⟨hm, hx⟩
lemma lowSpan_le {t : ℝ} {U : Submodule K V}
    (hU : ∀ x ∈ S, h x ≤ t → x ∈ U) :
    lowSpan K S h t ≤ U :=
  Submodule.span_le.mpr fun _ hx => hU _ hx.1 hx.2
lemma lowSpan_mono : Monotone (lowSpan K S h) :=
  fun _ _ h => lowSpan_le fun _ hx hy => mem_lowSpan hx (hy.trans h)
namespace DiscreteCost
variable (d : DiscreteCost K S h)
include d
lemma exists_min {T : Set V} (hs : T ⊆ S) (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, h x ≤ h y := by
  obtain ⟨z, hz⟩ := hT
  have hf : (h '' {x ∈ T | h x ≤ h z}).Finite :=
    (d.finite (h z)).subset (Set.image_mono fun x hx => ⟨hs hx.1, hx.2⟩)
  obtain ⟨t, ⟨x, ⟨hx, hxz⟩, rfl⟩, hmin⟩ :=
    Set.exists_min_image _ id hf ⟨_, z, ⟨hz, le_rfl⟩, rfl⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases le_total (h y) (h z) with hyz | hyz
  · exact hmin (h y) ⟨y, ⟨hy, hyz⟩, rfl⟩
  · exact hxz.trans hyz
variable [FiniteDimensional K V]
private lemma greedy {n : ℕ} (hn : n ≤ finrank K V) :
    ∃ b : Fin n → V, LinearIndependent K b ∧
      ∀ i, b i ∈ S ∧
        IsLeast {t | i.val < finrank K (lowSpan K S h t)} (h (b i)) ∧
        ∀ x ∈ S, x ∉ Submodule.span K (Set.range b) → h (b i) ≤ h x := by
  induction n with
  | zero => exact ⟨0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb, gb⟩ := ih (Nat.le_of_succ_le hn)
    let U := Submodule.span K (Set.range b)
    have hd : finrank K U = n := (finrank_span_eq_card hb).trans (Fintype.card_fin _)
    have : (S \ U).Nonempty := by
      apply Set.sdiff_nonempty.mpr
      intro hs
      have le := Submodule.span_le.mpr hs
      have q := Submodule.finrank_mono le
      rw [d.span, finrank_top, hd] at q
      exact (not_lt_of_ge q) hn
    obtain ⟨x, ⟨xs, xu⟩, hx⟩ := d.exists_min Set.sdiff_subset this
    have hli := linearIndependent_finSnoc.mpr ⟨hb, xu⟩
    let V' := Submodule.span K (Set.range (Fin.snoc b x))
    have sub : U ≤ V' := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, Fin.snoc_castSucc ..⟩)
    refine ⟨_, hli, ?_⟩
    refine Fin.lastCases ?_ ?_
    · rw [Fin.snoc_last]
      refine ⟨xs, ⟨?_, ?_⟩, fun y ys yu => hx y ⟨ys, fun h => yu (sub h)⟩⟩
      · have le : V' ≤ lowSpan K S h (h x) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact mem_lowSpan xs le_rfl
          | cast i =>
            rw [Fin.snoc_castSucc]
            exact mem_lowSpan (gb i).1 ((gb i).2.2 x xs xu)
        exact (show n.succ = _ from ((finrank_span_eq_card hli).trans
          (Fintype.card_fin _)).symm).le.trans (Submodule.finrank_mono le)
      · intro t ht
        by_contra! htx
        have le : lowSpan K S h t ≤ U := lowSpan_le fun y ys hy =>
          by_contra fun yu => (not_le_of_gt htx) ((hx y ⟨ys, yu⟩).trans hy)
        exact (not_lt_of_ge ((Submodule.finrank_mono le).trans hd.le)) ht
    · intro i
      rw [Fin.snoc_castSucc]
      exact ⟨(gb i).1, (gb i).2.1, fun y ys yu => (gb i).2.2 y ys (fun h => yu (sub h))⟩
theorem exists_basis {n : ℕ} (hn : finrank K V = n) :
    ∃ b : Basis (Fin n) K V,
      (∀ i, b i ∈ S) ∧ ∀ i, h (b i) = minimum K S h i := by
  subst n
  obtain ⟨b, hb, gb⟩ := d.greedy le_rfl
  refine ⟨Basis.mk hb
    (hb.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨fun i => (gb i).1, fun i => (gb i).2.1.csInf_eq.symm⟩
lemma minimum_le_iff {i : ℕ} (hi : i < finrank K V) {t : ℝ} :
    minimum K S h i ≤ t ↔ i < finrank K (lowSpan K S h t) := by
  obtain ⟨b, _, gb⟩ := d.greedy le_rfl
  have hl := (gb ⟨i, hi⟩).2.1
  rw [show minimum K S h i = _ from hl.csInf_eq]
  exact ⟨fun ht => lt_of_lt_of_le hl.1 (Submodule.finrank_mono (lowSpan_mono ht)),
    fun ht => hl.2 ht⟩
lemma lt_finrank (i : ℕ) (hi : i < finrank K V) :
    i < finrank K (lowSpan K S h (minimum K S h i)) :=
  (d.minimum_le_iff hi).mp le_rfl
lemma minimum_le {i : ℕ} {t : ℝ} (ht : i < finrank K (lowSpan K S h t)) :
    minimum K S h i ≤ t :=
  (d.minimum_le_iff (ht.trans_le (Submodule.finrank_le _))).mpr ht
theorem minimum_mono {i j : ℕ} (hij : i ≤ j) (hj : j < finrank K V) :
    minimum K S h i ≤ minimum K S h j :=
  d.minimum_le (lt_of_le_of_lt hij (d.lt_finrank j hj))
lemma minimum_le_of_li {i : ℕ} {t : ℝ}
    {ι : Type*} [Fintype ι] {b : ι → V}
    (hi : i < Fintype.card ι) (hli : LinearIndependent K b)
    (hb : ∀ j, b j ∈ S) (ht : ∀ j, h (b j) ≤ t) :
    minimum K S h i ≤ t := by
  have le : Submodule.span K (Set.range b) ≤ lowSpan K S h t :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => mem_lowSpan (hb j) (ht j))
  rw [← finrank_span_eq_card hli] at hi
  exact d.minimum_le (hi.trans_le (Submodule.finrank_mono le))
lemma range_filter (t : ℝ) :
    (Finset.range (finrank K V)).filter (fun i => minimum K S h i ≤ t) =
      Finset.range (finrank K (lowSpan K S h t)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, ht⟩ => (d.minimum_le_iff hi).mp ht,
    fun ht => ⟨ht.trans_le (Submodule.finrank_le _), d.minimum_le ht⟩⟩
theorem lowSpan_eq {n : ℕ} (b : Basis (Fin n) K V) (hb : ∀ i, b i ∈ S)
    (hc : ∀ i, h (b i) = minimum K S h i) (t : ℝ) :
    lowSpan K S h t = Submodule.span K
      (b '' {i : Fin n | minimum K S h i ≤ t}) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact mem_lowSpan (hb i) ((hc i).trans_le hi)
  have hn := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have hle := (lowSpan K S h t).finrank_le.trans_eq hn
  have : {i : Fin n | minimum K S h i ≤ t} = Set.range (Fin.castLE hle) := by
    rw [Fin.range_castLE]
    exact Set.ext fun i => d.minimum_le_iff (hn.symm ▸ i.isLt)
  rw [this, ← Set.range_comp, finrank_span_eq_card
    (b.linearIndependent.comp _ (Fin.castLE_injective hle)), Fintype.card_fin]
lemma minimum_le_of_repr {n : ℕ} (b : Basis (Fin n) K V) (hb : ∀ i, b i ∈ S)
    (hc : ∀ i, h (b i) = minimum K S h i)
    {x : V} (hx : x ∈ S) {i : Fin n} (hne : b.repr x i ≠ 0) :
    minimum K S h i ≤ h x := by
  have hmem : x ∈ lowSpan K S h (h x) := mem_lowSpan hx le_rfl
  rw [d.lowSpan_eq b hb hc, b.mem_span_image] at hmem
  exact hmem (Finsupp.mem_support_iff.mpr hne)
theorem minimum_compare
    {T : Set V} {k : V → ℝ} (d' : DiscreteCost K T k)
    {i : ℕ} (hi : i < finrank K V) {t : ℝ}
    (hsub : lowSpan K T k (minimum K T k i) ≤ lowSpan K S h t) :
    minimum K S h i ≤ t :=
  d.minimum_le ((d'.lt_finrank i hi).trans_le (Submodule.finrank_mono hsub))
lemma minimum_le_add
    {k : V → ℝ} (d' : DiscreteCost K S k) {C : ℝ}
    (hC : ∀ x ∈ S, x ≠ 0 → h x ≤ k x + C)
    {i : ℕ} (hi : i < finrank K V) :
    minimum K S h i ≤ minimum K S k i + C := by
  refine d.minimum_compare d' hi (lowSpan_le fun x hx ht => ?_)
  by_cases hz : x = 0
  · exact hz.symm ▸ Submodule.zero_mem _
  exact mem_lowSpan hx ((hC x hx hz).trans (by gcongr))
lemma minimum_abs_sub_le
    {k : V → ℝ} (d' : DiscreteCost K S k) {C : ℝ}
    (hC : ∀ x ∈ S, x ≠ 0 → |h x - k x| ≤ C)
    {i : ℕ} (hi : i < finrank K V) :
    |minimum K S h i - minimum K S k i| ≤ C := by
  simp only [abs_sub_le_iff, sub_le_iff_le_add'] at *
  exact ⟨d.minimum_le_add d' (fun x hx hn => (hC x hx hn).1) hi,
    d'.minimum_le_add d (fun x hx hn => (hC x hx hn).2) hi⟩
lemma exists_eq {i : ℕ} (hi : i < finrank K V) :
    ∃ x ∈ S, x ≠ 0 ∧ h x = minimum K S h i := by
  obtain ⟨b, hb, hc⟩ := d.exists_basis rfl
  exact ⟨b ⟨i, hi⟩, hb _, b.ne_zero _, hc _⟩
lemma minimum_zero_le {x : V} (hx : x ∈ S) (hne : x ≠ 0) :
    minimum K S h 0 ≤ h x := by
  apply d.minimum_le
  refine Submodule.one_le_finrank_iff.mpr (fun he => hne ?_)
  have hx' : x ∈ lowSpan K S h (h x) := mem_lowSpan hx le_rfl
  simpa [he] using hx'
end DiscreteCost
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD 120: OAI.NumberTheory.Transcendence.Arith.Geometry.Lattice ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module (Basis finrank)
open scoped Classical
open MeasureTheory
public abbrev latticeMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) : ℕ → ℝ :=
  minimum ℝ (L : Set E) (‖·‖)
lemma finite_inter_discrete {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    {s : Set E} (hs : Bornology.IsBounded s) : (s ∩ L).Finite := by
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  change (s ∩ L.toAddSubgroup).Finite
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hs
    AddSubgroup.isClosed_of_discrete
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
lemma discreteCost_lattice : DiscreteCost ℝ (L : Set E) (‖·‖) where
  span := IsZLattice.span_top
  finite t := ((finite_inter_discrete L
    (Metric.isBounded_closedBall (x := (0 : E)) (r := t))).subset
      (fun x h => ⟨by simpa using h.2, h.1⟩)).image _
lemma latticeMin_pos {i : ℕ} (hi : i < finrank ℝ E) : 0 < latticeMin L i := by
  obtain ⟨x, _, hx, he⟩ := (discreteCost_lattice L).exists_eq hi
  exact (norm_pos_iff.mpr hx).trans_le he.le
end
public def gonError (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ ((n + 2)^3)
theorem gonError_ge (n) : 1 ≤ gonError n := one_le_pow₀ (by linarith)
open Fintype
universe u
public class GonLaws : Prop where
  count {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (r : ℝ) (hr : 0 ≤ r) :
    let N := (Metric.closedBall (0 : ι → ℝ) r ∩ L).ncard
    let P := ∏ i ∈ Finset.range (card ι), max 1 (r / latticeMin L i)
    P ≤ gonError (card ι) * N ∧ (N : ℝ) ≤ gonError (card ι) * P
  covolume {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    let P := ∏ i ∈ Finset.range (card ι), latticeMin L i
    let V := ZLattice.covolume L volume
    P ≤ gonError (card ι) * V ∧ V ≤ gonError (card ι) * P
  basis {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : ι ≃ Fin (card ι)) :
    ∃ b : Basis ι ℤ L, ∀ i,
      ‖b i‖ ≤ gonError (card ι) * latticeMin L (e i) ∧
      ∀ x, latticeMin L (e i) * |(b.ofZLatticeBasis ℝ L).repr x i| ≤
        gonError (card ι) * ‖x‖
  volume_le_count {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {s t : Set (ι → ℝ)} (ht : Bornology.IsBounded t)
    (h : ∀ x ∈ s, Metric.closedBall x
      (gonError (card ι) * latticeMin L (card ι - 1)) ⊆ t) :
    volume.real s ≤ (t ∩ L).ncard * ZLattice.covolume L volume
  count_le_volume {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {s t : Set (ι → ℝ)} (ht : Bornology.IsBounded t)
    (h : ∀ x ∈ s, Metric.closedBall x
      (gonError (card ι) * latticeMin L (card ι - 1)) ⊆ t) :
    (s ∩ L).ncard * ZLattice.covolume L volume ≤ volume.real t
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD 121: OAI.NumberTheory.Transcendence.Arith.Geometry.Mahler ===
section
namespace OAI.NumberTheory.Transcendence.Arith
open Matrix
universe u
public class MahlerCompact : Prop where
  compact (n : Type u) [DecidableEq n] [Fintype n] (d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set (GL n ℝ), IsCompact S ∧ ∀ L : GL n ℝ, |L.val.det| ≤ d →
      (∀ x : n → ℤ, x ≠ 0 → δ ≤ ‖L.val *ᵥ (Int.cast ∘ x)‖) →
      ∃ M : GL n ℤ, L * GeneralLinearGroup.map (Int.castRingHom ℝ) M ∈ S
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD 122: OAI.NumberTheory.Transcendence.Arith.Geometry.Count ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
open Module (Basis finrank)
open scoped Classical
open Function
universe u
namespace Parity
variable {V : Type u} [AddCommGroup V]
public def Bound (B : Set V) (r : ℝ) : Prop :=
  ∀ (X : Type u) [Fintype X] (f : X → V), Injective f →
    (∀ x y, f x - f y ∈ B) → Fintype.card X ≤ r
theorem Bound.ncard_le {B : Set V} {r} (h : Bound B r) {s : Set V} (hs : s.Finite)
    (hB : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ B) : s.ncard ≤ r := by
  let := hs.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h _ _ Subtype.val_injective fun x y => hB x x.prop y y.prop
theorem Bound.mono {B : Set V} {r s : ℝ} (h : Bound B r) (hrs : r ≤ s) : Bound B s :=
  fun _ _ f hf hB => (h _ f hf hB).trans hrs
variable [Module.IsTorsionFree ℤ V]
theorem Bound.split {B B' : Set V} (hB : B.Finite)
    (hstep : ∀ x ∈ Submodule.span ℤ B, x + x ∈ B → x ∈ B')
    {r : ℝ} (h : Bound B' r) :
    Bound B (2 ^ finrank ℤ (Submodule.span ℤ B) * r) := by
  let M := Submodule.span ℤ B
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ hB
  have : Module.Free ℤ M := by infer_instance
  let := Fintype.ofFinite (ModN M 2)
  intro X _ f hf hd
  have : ∃ v, ∀ x, f x - v ∈ B := by
    cases isEmpty_or_nonempty X
    · exact ⟨0, isEmptyElim⟩
    · exact ⟨f Classical.ofNonempty, fun x => hd x _⟩
  obtain ⟨v, hv⟩ := this
  let g (x) : M := ⟨_, Submodule.subset_span (hv x)⟩
  let color (x) := ModN.mkQ 2 (g x)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv color), Fintype.card_sigma, Nat.cast_sum]
  have he : ∑ _c : ModN M 2, r = 2 ^ finrank ℤ M * r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ModN.natCard_eq]; norm_cast
  refine le_trans (Finset.sum_le_sum (fun c _ => ?_)) he.le
  obtain ⟨d, rfl⟩ := (show Function.Surjective (ModN.mkQ (G := ↥M) 2) from
    Submodule.mkQ_surjective _) c
  let Y := {x // color x = ModN.mkQ 2 d}
  have lift (x : Y) : ∃ z : M, (z : V) + z = f x - v - d := by
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp x.prop
    have hz' : z + z = g x - d := by simpa [two_smul] using hz
    exact ⟨z, congrArg Subtype.val hz'⟩
  choose z hz using lift
  have e (x y : Y) : (z x : V) - z y + ((z x : V) - z y) = f x - f y := by
    rw [sub_add_sub_comm, hz, hz]; abel
  refine h _ (fun x => z x) ?_ (fun x y =>
    hstep _ (M.sub_mem (z x).prop (z y).prop) (by rw [e]; exact hd _ _))
  intro x y hxy
  beta_reduce at hxy
  exact Subtype.ext (hf (sub_eq_zero.mp (by rw [← e, hxy, sub_self, add_zero])))
theorem bound_zero {B : Set V} (hB : B.Finite) (h : finrank ℤ (Submodule.span ℤ B) = 0) :
    Bound B 1 := by
  have := Module.Finite.span_of_finite ℤ hB
  rw [Submodule.finrank_eq_zero] at h
  intro X _ f hf hd
  have : Subsingleton X := ⟨fun x y => by
    have he : f x - f y ∈ Submodule.span ℤ B := Submodule.subset_span (hd x y)
    rw [h] at he
    exact hf (sub_eq_zero.mp he)⟩
  exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr this
variable {ι : Type*}
private theorem prod_max (s : Finset ι) (q : ι → ℝ) :
    2 ^ (s.filter (fun i => 1 ≤ q i)).card * ∏ i ∈ s, max 1 (q i) ≤
      ∏ i ∈ s, max 1 (2 * q i) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => by split <;> positivity) (fun i _ => ?_)
  split
  next h => rw [max_eq_right h]; exact le_max_right ..
  next h => rw [max_eq_left (le_of_not_ge h), one_mul]; exact le_max_left ..
theorem count {T : Type*} (s : Finset ι) (d : ℕ)
    (B : T → Set V) (q : T → ι → ℝ) (half : T → T)
    (hq : ∀ t i, 2 * q (half t) i = q t i)
    (hB : ∀ t, (B t).Finite)
    (hstep : ∀ t, ∀ x ∈ Submodule.span ℤ (B t), x + x ∈ B t → x ∈ B (half t))
    (hd : ∀ t, finrank ℤ (Submodule.span ℤ (B t)) ≤
      (s.filter (fun i => 1 ≤ q t i)).card * d)
    (t : T) :
    Bound (B t) ((∏ i ∈ s, max 1 (2 * q t i)) ^ d) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ s, q t i < 2 ^ n := by
    obtain ⟨b, hb⟩ := (s.finite_toSet.image (q t)).bddAbove
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
    exact ⟨n, fun i hi => (hb ⟨i, hi, rfl⟩).trans_lt hn⟩
  induction n generalizing t with
  | zero =>
    simp only [pow_zero] at hn
    have h := hd t
    rw [Finset.filter_false_of_mem (fun i hi => (hn i hi).not_ge), Finset.card_empty, zero_mul] at h
    exact (bound_zero (hB t) (Nat.eq_zero_of_le_zero h)).mono
      (one_le_pow₀ (Finset.one_le_prod (fun _ _ => le_max_left ..)))
  | succ n ih =>
    specialize ih (half t) (fun i hi => by
      have h := hn i hi
      rw [← hq, pow_succ] at h
      linarith)
    simp_rw [hq] at ih
    refine (ih.split (hB t) (hstep t)).mono ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd t))
      (pow_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) _)).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun _ _ => by positivity))) (prod_max ..) _
end Parity
theorem prod_le_card_of_basis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    {S : Set V} (hS : S.Finite) (b : Basis ι K V) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (u : ι → Finset K) (hu : ∀ i, q i ≤ (u i).card)
    (h : ∀ a : ι → K, (∀ i, a i ∈ u i) → (∑ i, a i • b i) ∈ S) :
    ∏ i, q i ≤ S.ncard := by
  refine (Finset.prod_le_prod (fun i _ => hq i) (fun i _ => hu i)).trans ?_
  rw [← Nat.cast_prod, Nat.cast_le, ← Fintype.card_piFinset, Set.ncard_eq_toFinset_card S hS]
  exact Finset.card_le_card_of_injOn b.equivFun.symm
    (fun a ha => hS.mem_toFinset.mpr (by
      rw [Basis.equivFun_symm_apply]; exact h a (Fintype.mem_piFinset.mp ha)))
    b.equivFun.symm.injective.injOn
namespace GoN
open Metric
variable {E : Type*} [NormedAddCommGroup E]
public def points (L : Submodule ℤ E) (r : ℝ) := closedBall (0 : E) r ∩ (L : Set E)
theorem mem_points {L : Submodule ℤ E} {r : ℝ} {x : E} :
    x ∈ points L r ↔ x ∈ L ∧ ‖x‖ ≤ r := by
  simp [points, and_comm]
theorem points_finite [ProperSpace E] (L : Submodule ℤ E) [DiscreteTopology L] (r : ℝ) :
    (points L r).Finite := finite_inter_discrete L isBounded_closedBall
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
theorem card_le (r : ℝ) :
    (points L r).ncard ≤
      ∏ i ∈ Finset.range (finrank ℝ E), max 1 (2 * ((2 * r) / latticeMin L i)) := by
  have span t : Submodule.span ℤ (points L t) ≤ L :=
    Submodule.span_le.mpr fun _ h => h.2
  have : Module.IsTorsionFree ℤ E := Module.IsTorsionFree.trans ℝ
  rw [← pow_one (∏ _ ∈ _, _)]
  refine (Parity.count _ 1 (points L) (fun t i => t / latticeMin L i) (· / 2)
    (fun t i => by ring) (points_finite L) ?_ ?_ (2*r)).ncard_le (points_finite L r) ?_
  · intro t x hx h
    rw [mem_points] at h ⊢
    rw [← two_smul ℝ, norm_smul, Real.norm_ofNat] at h
    exact ⟨span _ hx, by linarith [h.2]⟩
  · intro t
    have hd : DiscreteTopology (Submodule.span ℤ (points L t)) :=
      (Topology.IsEmbedding.inclusion (t := (L : Set E)) (span t)).discreteTopology
    change (points L t).finrank ℤ ≤ _
    have hf := Finset.filter_congr (fun i hi =>
      show 1 ≤ t / latticeMin L i ↔ minimum ℝ (L : Set E) (‖·‖) i ≤ t from
      one_le_div (latticeMin_pos L (Finset.mem_range.mp hi)))
    rw [← Real.finrank_eq_int_finrank_of_discrete hd, hf,
      (discreteCost_lattice L).range_filter, Finset.card_range, mul_one]
    exact Submodule.finrank_mono (Submodule.span_le.mpr fun x hx =>
      mem_lowSpan (mem_points.mp hx).1 (mem_points.mp hx).2)
  · intro x hx y hy
    rw [mem_points] at *
    exact ⟨L.sub_mem hx.1 hy.1, (norm_sub_le ..).trans (by linarith [hx.2, hy.2])⟩
theorem le_card (r : ℝ) (hr : 0 ≤ r) :
    ∏ i ∈ Finset.range (finrank ℝ E), max 1 ((r / (finrank ℝ E + 1)) / latticeMin L i) ≤
      (points L r).ncard := by
  let C := r / (finrank ℝ E + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨b, hb, he⟩ := (discreteCost_lattice L).exists_basis rfl
  let u (i : Fin (finrank ℝ E)) : Finset ℝ :=
    (Finset.range (⌊C / latticeMin L i⌋₊ + 1)).image Nat.cast
  have hb_i (i) (a) (ha : a ∈ u i) : a • b i ∈ L ∧ ‖a • b i‖ ≤ C := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    constructor
    · rw [Nat.cast_smul_eq_nsmul]; exact L.toAddSubgroup.nsmul_mem (hb i) j
    have hpos := latticeMin_pos L i.isLt
    rw [norm_smul, Real.norm_natCast, he]
    exact (le_div_iff₀ hpos).mp
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans
        (Nat.floor_le (div_nonneg hC hpos.le)))
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_le_card_of_basis (points_finite L r) b (fun _ => by positivity) u ?_ ?_
  · intro i
    unfold u
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range,
      Nat.cast_add, Nat.cast_one]
    exact max_le (by simp) (Nat.lt_floor_add_one _).le
  intro a ha
  refine mem_points.mpr ⟨L.sum_mem (fun i _ => (hb_i i _ (ha i)).1), ?_⟩
  refine (norm_sum_le ..).trans
    ((Finset.sum_le_sum (fun i _ => (hb_i i _ (ha i)).2)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC).trans
    (mul_div_cancel₀ _ (by positivity)).le
public def k (n m : ℕ) : ℝ := ((n : ℝ) + 2) ^ m
lemma k_one (n) : k n 1 = n + (2:ℝ) := pow_one _
lemma k_le (n) : Monotone (k n) := fun _ _ h => pow_le_pow_right₀ (by linarith) h
lemma one_le_k (n m) : 1 ≤ k n m := one_le_pow₀ (by linarith)
lemma k_pos (n m) : 0 < k n m := one_pos.trans_le (one_le_k ..)
lemma k_mul (n a b) : k n a * k n b = k n (a+b) := (pow_add ..).symm
lemma k_pow (n a b) : k n a ^ b = k n (a*b) := (pow_mul ..).symm
lemma two_le_k (n) : 2 ≤ k n 1 := by rw [k_one]; simp
lemma nat_le_k (n) : n ≤ k n 1 := by rw [k_one]; simp
lemma k_le_error (n m) (h : m ≤ (n+2)^3) : k n m ≤ gonError n := k_le n h
public def profile (r : ℝ) : ℝ :=
  ∏ i ∈ Finset.range (finrank ℝ E), max 1 (r / latticeMin L i)
omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_nonneg (r) : 0 ≤ profile L r := Finset.prod_nonneg (fun _ _ => by positivity)
omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_scale {c a : ℝ} (hc : 1 ≤ c) (ha : c ≤ a) (r : ℝ) :
    profile L (c*r) ≤ a^(finrank ℝ E) * profile L r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) ha _) (profile_nonneg L r))
  unfold profile
  nth_rw 2 [← Finset.card_range (finrank ℝ E)]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
  rw [mul_div_assoc]
  exact max_le (one_le_mul_of_one_le_of_one_le hc (le_max_left ..))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (by linarith))
theorem card_le_profile (r : ℝ) :
    (points L r).ncard ≤ k (finrank ℝ E) (2 * finrank ℝ E) * profile L r := by
  rw [← k_pow]
  refine (card_le L r).trans (le_trans ?_ (profile_scale L (c := 4) (by norm_num) ?_ r))
  · simp_rw [← mul_div_assoc, ← mul_assoc, show (2:ℝ) * 2 = 4 by norm_num]; exact le_rfl
  · rw [show 4 = (2:ℝ)^2 by norm_num]; unfold k; gcongr; simp
theorem profile_le_card (r : ℝ) (hr : 0 ≤ r) :
    profile L r ≤ k (finrank ℝ E) (finrank ℝ E) * (points L r).ncard := by
  have h := profile_scale L (c := finrank ℝ E + 1) (a := finrank ℝ E + 2)
    (by linarith) (by linarith) (r / (finrank ℝ E + 1))
  rw [mul_div_cancel₀ _ (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_card L r hr) (by positivity))
theorem count (r : ℝ) (hr : 0 ≤ r) {n} (hn : finrank ℝ E = n) :
    let N := (points L r).ncard
    let P := ∏ i ∈ Finset.range n, max 1 (r / latticeMin L i)
    P ≤ gonError n * N ∧ (N : ℝ) ≤ gonError n * P := by
  subst n
  exact ⟨(profile_le_card L r hr).trans (mul_le_mul_of_nonneg_right
      (k_le_error _ _ (by ring_nf; omega)) (Nat.cast_nonneg _)),
    (card_le_profile L r).trans (mul_le_mul_of_nonneg_right
      (k_le_error _ _ (by ring_nf; omega)) (profile_nonneg ..))⟩
omit [IsZLattice ℝ L] in
private theorem exists_reduced {n : ℕ} (R : Fin n → ℝ)
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ points L (R i)) :
    ∃ a : Basis (Fin n) ℝ E, (∀ i, a i ∈ points L (R i)) ∧
      ∀ i, ∀ x ∈ points L (R i), |a.repr x i| < 1 → a.repr x i = 0 := by
  have hs : {a : Basis (Fin n) ℝ E | ∀ i, a i ∈ points L (R i)}.Finite :=
    (Set.Finite.pi' (fun i => points_finite L (R i))).preimage
      (DFunLike.coe_injective.injOn)
  obtain ⟨a, ha, hm⟩ := Set.exists_min_image _ (fun a : Basis (Fin n) ℝ E => |b.det a|) hs ⟨b, hb⟩
  refine ⟨a, ha, fun i x hx he => ?_⟩
  by_contra hn
  obtain ⟨c, hc⟩ := Gauge.exists_basis_det a
    (show a.det (update (⇑a) i x) ≠ 0 by rwa [Gauge.det_update])
  have h := hm c (fun j => by
    rw [hc]
    rcases eq_or_ne j i with rfl | hji
    · rwa [update_self]
    · rw [update_of_ne hji]; exact ha j)
  rw [← b.det_mul_det a c, abs_mul, hc, Gauge.det_update] at h
  exact h.not_gt (mul_lt_of_lt_one_right (abs_pos.mpr (b.isUnit_det a).ne_zero) he)
theorem lattice_basis_of_small_box {n : ℕ} (hn : finrank ℝ E = n)
    (a : Basis (Fin n) ℝ E) (ha : ∀ i, a i ∈ L)
    (h : ∀ x ∈ L, (∀ i, |a.repr x i| ≤ 1/2) → x = 0) :
    ∃ b : Basis (Fin n) ℤ L, ∀ i, (b i : E) = a i := by
  let z (i) : L := ⟨a i, ha i⟩
  have hs : ⊤ ≤ Submodule.span ℤ (Set.range z) := by
    intro x _
    let m (i) := round (a.repr x i)
    let y := ∑ i, m i • z i
    have ey : (y : E) = ∑ i, (m i : ℝ) • a i := by simp [y, z, Int.cast_smul_eq_zsmul]
    have he : (x : E) - y = 0 := by
      apply h _ (L.sub_mem x.prop y.prop)
      intro i
      rw [map_sub, Finsupp.sub_apply, ey, a.repr_sum_self]
      exact abs_sub_round _
    rw [show x = y from Subtype.ext (sub_eq_zero.mp he)]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  have hi := linearIndependent_of_top_le_span_of_card_le_finrank hs
    (by rw [Fintype.card_fin, ZLattice.rank ℝ, hn])
  exact ⟨Basis.mk hi hs, fun i => by rw [Basis.coe_mk]⟩
theorem short_basis {n} (hn : finrank ℝ E = n) :
    ∃ b : Basis (Fin n) ℤ L, ∀ i, ‖b i‖ ≤ k n n * latticeMin L i := by
  have hi (i : Fin n) : i.val < finrank ℝ E := hn.symm ▸ i.isLt
  let R (i : Fin n) := k n i.val * latticeMin L i
  have hR i : 0 < R i := mul_pos (k_pos ..) (latticeMin_pos L (hi i))
  have hmono (j i : Fin n) (hji : j < i) : k n 1 * R j ≤ R i := by
    unfold R
    rw [← mul_assoc, mul_comm (k n 1), k_mul]
    exact mul_le_mul (k_le n hji)
      ((discreteCost_lattice L).minimum_mono (Fin.le_def.mp hji.le) (hi i))
      (latticeMin_pos L (hi j)).le (k_pos ..).le
  obtain ⟨d, hd, he⟩ := (discreteCost_lattice L).exists_basis hn
  obtain ⟨a, ha, ha'⟩ := exists_reduced L R d (fun i =>
    mem_points.mpr ⟨hd i, (he i).trans_le (le_mul_of_one_le_left
      (latticeMin_pos L (hi i)).le (one_le_k ..))⟩)
  simp_rw [mem_points] at ha
  suffices h : ∀ x ∈ L, (∀ i, |a.repr x i| ≤ 1/2) → x = 0 by
    obtain ⟨b, hb⟩ := lattice_basis_of_small_box L hn a (fun i => (ha i).1) h
    refine ⟨b, fun i => ?_⟩
    rw [← Submodule.norm_coe, hb]
    exact (ha i).2.trans (mul_le_mul_of_nonneg_right (k_le n i.isLt.le)
      (latticeMin_pos L (hi i)).le)
  intro x hx h
  by_contra hne
  obtain ⟨i, himem, himax⟩ := Finset.exists_max_image (a.repr x).support id
    (Finsupp.support_nonempty_iff.mpr (by simpa))
  refine (Finsupp.mem_support_iff.mp himem)
    (ha' i x (mem_points.mpr ⟨hx, ?_⟩) ((h i).trans_lt (by norm_num)))
  rw [← a.sum_repr x]
  refine (norm_sum_le ..).trans ?_
  have hj j : ‖a.repr x j • a j‖ ≤ R j / 2 := by
    rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul, ← one_div]
    exact mul_le_mul (h j) (ha j).2 (norm_nonneg _) (by norm_num)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← add_halves (R i)]
  refine add_le_add (hj i) ((mul_le_mul_iff_right₀ (k_pos n 1)).mp ?_)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (R i / 2) (fun j hj' => ?_)).trans ?_
  · by_cases hz : a.repr x j = 0
    · rw [hz, zero_smul, norm_zero, mul_zero]
      exact (half_pos (hR i)).le
    have hle : j ≤ i := himax j (Finsupp.mem_support_iff.mpr hz)
    refine (mul_le_mul_of_nonneg_left (hj j) (k_pos ..).le).trans ?_
    rw [← mul_div_assoc]
    gcongr
    exact hmono j i (hle.lt_of_ne (Finset.mem_erase.mp hj').1)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (nat_le_k n)) (half_pos (hR i)).le
    exact_mod_cast (Finset.card_erase_le ..).trans_eq (by simp)
open MeasureTheory Bornology
open scoped Pointwise ENNReal
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
omit [MeasurableSpace E] [BorelSpace E] in
theorem min_nonneg (i) : 0 ≤ latticeMin L i := by
  by_cases h : i < finrank ℝ E
  · exact (latticeMin_pos L h).le
  unfold latticeMin minimum
  rw [Set.eq_empty_of_forall_notMem (s := {t | i < finrank ℝ
    (lowSpan ℝ (L : Set E) (‖·‖) t)}) (fun _ ht => h (lt_of_lt_of_le ht (Submodule.finrank_le _))),
    Real.sInf_empty]
public def radius (n : ℕ) : ℝ := gonError n * latticeMin L (n-1)
omit [MeasurableSpace E] [BorelSpace E] in
lemma radius_nonneg (n) : 0 ≤ radius L n :=
  mul_nonneg (by linarith [gonError_ge n]) (min_nonneg ..)
omit [μ.IsAddHaarMeasure] in
theorem domain {n} (hn : finrank ℝ E = n) :
    ∃ F, IsAddFundamentalDomain L F μ ∧ F ⊆ closedBall (0 : E) (radius L n) := by
  obtain ⟨b, hb⟩ := short_basis L hn
  let a := b.ofZLatticeBasis ℝ L
  refine ⟨_, ZLattice.isAddFundamentalDomain b μ, fun x hx => ?_⟩
  have hw (i : Fin n) : ‖a.repr x i • a i‖ ≤ k n n * latticeMin L (n-1) := by
    obtain ⟨hl, hu⟩ := (ZSpan.mem_fundamentalDomain a).mp hx i
    rw [norm_smul, Real.norm_of_nonneg hl]
    unfold a; rw [Basis.ofZLatticeBasis_apply, Submodule.norm_coe]
    refine (mul_le_of_le_one_left (norm_nonneg _) hu.le).trans ((hb i).trans ?_)
    exact mul_le_mul_of_nonneg_left ((discreteCost_lattice L).minimum_mono
      (by omega) (by have := i.isLt; omega)) (k_pos ..).le
  rw [mem_closedBall, dist_zero_right, ← a.sum_repr x]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => hw i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, radius]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (nat_le_k n)
    (k_pos n n).le).trans ?_) (min_nonneg ..)
  rw [k_mul]
  exact k_le_error _ _ (by ring_nf; omega)
omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ L] in
lemma tsum_points {s : Set E} (hs : IsBounded s) (v : ℝ≥0∞) :
    (∑' x : L, if (x : E) ∈ s then v else 0) = (s ∩ L).ncard * v := by
  let t := {x : L | (x : E) ∈ s}
  have e : Subtype.val '' t = s ∩ L := by ext; simp [t, and_comm]
  have ht : t.Finite := Set.Finite.of_finite_image
    (e.symm ▸ finite_inter_discrete L hs) Subtype.val_injective.injOn
  rw [← e, Set.ncard_image_of_injective _ Subtype.val_injective,
    tsum_eq_sum (s := ht.toFinset)
      (fun x hx => if_neg (fun h : (x:E) ∈ s => hx (ht.mem_toFinset.mpr h)))]
  rw [Set.ncard_eq_toFinset_card t ht, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun x hx => if_pos (ht.mem_toFinset.mp hx))
theorem measure_compare {n} (hn : finrank ℝ E = n)
    {s t : Set E} (ht : IsBounded t)
    (h : ∀ x ∈ s, closedBall x (radius L n) ⊆ t) :
    μ.real s ≤ (t ∩ L).ncard * ZLattice.covolume L μ ∧
    (s ∩ L).ncard * ZLattice.covolume L μ ≤ μ.real t := by
  have : VAddInvariantMeasure L E μ := ⟨fun x u _ => measure_preimage_vadd μ (x:E) u⟩
  obtain ⟨F, hF, hf⟩ := domain L μ hn
  have hdist (x : L) {y : E} (hy : y ∈ x +ᵥ F) : dist y x ≤ radius L n := by
    obtain ⟨z, hz, rfl⟩ := hy
    change dist ((x:E) + z) x ≤ _
    simpa using hf hz
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hF]
  constructor
  · have : μ s ≤ (t ∩ L).ncard * μ F := by
      rw [hF.measure_eq_tsum', ← tsum_points L ht]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      · exact (measure_mono Set.inter_subset_right).trans_eq (measure_vadd μ x F)
      next hx =>
        have he : s ∩ (x +ᵥ F) = ∅ := Set.eq_empty_of_forall_notMem (fun y hy =>
          hx (h y hy.1 (mem_closedBall'.mpr (hdist x hy.2))))
        rw [he, measure_empty]
    have hfb := isBounded_closedBall.subset hf
    simpa [measureReal_def] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) hfb.measure_lt_top.ne) this
  · have hs : IsBounded s := ht.subset
      (fun x hx => h x hx (mem_closedBall_self (radius_nonneg ..)))
    have : (s ∩ L).ncard * μ F ≤ μ t := by
      rw [hF.measure_eq_tsum' t, ← tsum_points L hs]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      next hx =>
        exact (measure_vadd μ x F).symm.trans_le
          (measure_mono (fun y hy => ⟨h x hx (hdist x hy), hy⟩))
      exact zero_le
    simpa [measureReal_def] using ENNReal.toReal_mono ht.measure_lt_top.ne this
public def prodMin (n : ℕ) := ∏ i ∈ Finset.range n, latticeMin L i
omit [MeasurableSpace E] [BorelSpace E] in
lemma prodMin_pos {n} (hn : finrank ℝ E = n) : 0 < prodMin L n :=
  Finset.prod_pos fun _ hi => latticeMin_pos L (by rw [hn]; exact Finset.mem_range.mp hi)
omit [MeasurableSpace E] [BorelSpace E] in
theorem profile_mul {n} (hn : finrank ℝ E = n) {r : ℝ} (hr : radius L n ≤ r) :
    profile L r * prodMin L n = r^n := by
  subst n
  unfold profile prodMin
  rw [← Finset.prod_mul_distrib]
  conv_rhs => rw [← Finset.card_range (finrank ℝ E), ← Finset.prod_const]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have hpos := latticeMin_pos L hi
  have hle : latticeMin L i ≤ r :=
    ((discreteCost_lattice L).minimum_mono (j := finrank ℝ E - 1)
      (by omega) (by omega)).trans
        ((le_mul_of_one_le_left (min_nonneg ..) (gonError_ge _)).trans hr)
  rw [max_eq_right ((one_le_div hpos).mpr hle), div_mul_cancel₀ _ hpos.ne']
theorem covol_estimate {n} (hn : finrank ℝ E = n)
    (hμ : ∀ r : ℝ, 0 ≤ r → μ.real (closedBall (0 : E) r) = (2*r)^n) :
    prodMin L n ≤ k n (2*n) * ZLattice.covolume L μ ∧
    ZLattice.covolume L μ ≤ k n (3*n) * prodMin L n := by
  let r := radius L n + 1
  have hr : radius L n < r := lt_add_one _
  have hr0 := (radius_nonneg L n).trans_lt hr
  have h2r : r ≤ 2*r := by linarith
  obtain ⟨h₁, h₂⟩ := measure_compare L μ hn
    (s := closedBall (0:E) r) (t := closedBall (0:E) (2*r)) isBounded_closedBall
    (fun x hx y hy => (dist_triangle y x 0).trans (by
      rw [mem_closedBall] at hx hy; linarith))
  rw [hμ r hr0.le] at h₁
  rw [hμ _ (hr0.le.trans h2r), ← mul_assoc, mul_pow] at h₂
  have hv := ZLattice.covolume_pos L μ
  have hp t : 0 < profile L t := Finset.prod_pos (fun _ _ => by positivity)
  constructor
  · apply (mul_le_mul_iff_right₀ (hp (2*r))).mp
    rw [profile_mul L hn (hr.le.trans h2r), ← mul_assoc, mul_comm _ (k _ _)]
    exact h₁.trans (mul_le_mul_of_nonneg_right (hn ▸ card_le_profile L (2*r)) hv.le)
  · apply (mul_le_mul_iff_right₀ (hp r)).mp
    rw [mul_left_comm (profile _ r) (k n _), profile_mul L hn hr.le]
    have h := profile_le_card L r hr0.le
    rw [hn] at h
    refine (mul_le_mul_of_nonneg_right h hv.le).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h₂ (k_pos ..).le).trans ?_
    rw [show 3*n = n + 2*n by omega, ← k_mul, ← k_pow, ← mul_assoc]
    have : 2 * 2 ≤ k n 2 := by
      rw [← k_mul n 1 1]
      exact mul_self_le_mul_self zero_le_two (two_le_k n)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) this _) (k_pos ..).le) (by positivity)
end GoN
open MeasureTheory Fintype
namespace GoN
variable {ι : Type*} [Fintype ι]
variable (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
theorem covol_pi :
    prodMin L (card ι) ≤ k (card ι) (2 * card ι) * ZLattice.covolume L volume ∧
    ZLattice.covolume L volume ≤ k (card ι) (3 * card ι) * prodMin L (card ι) :=
  covol_estimate L volume (Module.finrank_fintype_fun_eq_card ℝ) (fun r hr => by
    rw [measureReal_def, Real.volume_pi_closedBall _ hr,
      ENNReal.toReal_ofReal (by positivity)])
theorem det_le [DecidableEq ι] (x : ι → ι → ℝ) :
    |(Pi.basisFun ℝ ι).det x| ≤ k (card ι) (card ι) * ∏ i, ‖x i‖ := by
  rw [Basis.det_apply, Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (∏ i, ‖x i‖) (fun σ _ => ?_)).trans ?_
  · rw [abs_mul, ← Int.cast_abs, show |(Equiv.Perm.sign σ : ℤ)| = 1 by simp, Int.cast_one,
      one_mul, Finset.abs_prod]
    simp_rw [Basis.toMatrix_apply, Pi.basisFun_repr]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => norm_le_pi_norm (x i) (σ i))
  · rw [nsmul_eq_mul, Finset.card_univ, card_perm]
    gcongr
    refine le_trans (b := (card ι : ℝ) ^ card ι) (by exact_mod_cast Nat.factorial_le_pow _) ?_
    unfold k; gcongr; simp
theorem det_short [DecidableEq ι] (e : ι ≃ Fin (card ι)) (x : ι → ι → ℝ)
    (h : ∀ i, ‖x i‖ ≤ k (card ι) (card ι) * latticeMin L (e i)) :
    |(Pi.basisFun ℝ ι).det x| ≤ gonError (card ι) * ZLattice.covolume L volume := by
  have hm : ∏ i, latticeMin L (e i) = prodMin L (card ι) :=
    (e.prod_comp (fun i => latticeMin L i.val)).trans (Fin.prod_univ_eq_prod_range ..)
  refine (det_le x).trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun _ _ => norm_nonneg _) (fun i _ => h i)) (k_pos ..).le).trans ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hm,
    k_pow, ← mul_assoc, k_mul]
  refine (mul_le_mul_of_nonneg_left (covol_pi L).1 (k_pos ..).le).trans ?_
  rw [← mul_assoc, k_mul]
  exact mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
    (ZLattice.covolume_pos L volume).le
theorem covol_mul_det [DecidableEq ι] (b : Basis ι ℤ L) (x : ι → ι → ℝ) :
    ZLattice.covolume L volume * |(b.ofZLatticeBasis ℝ L).det x| =
      |(Pi.basisFun ℝ ι).det x| := by
  rw [ZLattice.covolume_eq_det L b, ← Pi.basisFun_det_apply]
  have e : ((↑) : L → _) ∘ b = ⇑(b.ofZLatticeBasis ℝ L) :=
    funext (fun _ => (Basis.ofZLatticeBasis_apply ..).symm)
  rw [e, ← abs_mul, Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul,
    Basis.toMatrix_mul_toMatrix]
theorem basis (e : ι ≃ Fin (card ι)) :
    ∃ b : Basis ι ℤ L, ∀ i,
      ‖b i‖ ≤ gonError (card ι) * latticeMin L (e i) ∧
      ∀ x, latticeMin L (e i) * |(b.ofZLatticeBasis ℝ L).repr x i| ≤
        gonError (card ι) * ‖x‖ := by
  have hn : finrank ℝ (ι → ℝ) = card ι := Module.finrank_fintype_fun_eq_card ℝ
  obtain ⟨d, hd⟩ := short_basis L hn
  let b := d.reindex e.symm
  have hb i : ‖b i‖ ≤ k (card ι) (card ι) * latticeMin L (e i) := by
    rw [show b i = d (e i) from Basis.reindex_apply ..]
    exact hd _
  let a := b.ofZLatticeBasis ℝ L
  refine ⟨b, fun i => ⟨(hb i).trans ?_, fun x => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega)) (min_nonneg ..)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' := norm_pos_iff.mpr hx
  let c := latticeMin L (e i) / ‖x‖
  have hc : 0 ≤ c := div_nonneg (min_nonneg ..) hx'.le
  have hj (j) : ‖update (⇑a) i (c • x) j‖ ≤ k (card ι) (card ι) * latticeMin L (e j) := by
    rcases eq_or_ne j i with rfl | h
    · rw [update_self, norm_smul, Real.norm_of_nonneg hc]
      unfold c
      rw [div_mul_cancel₀ _ hx'.ne']
      exact le_mul_of_one_le_left (min_nonneg ..) (one_le_k ..)
    · unfold a
      rw [update_of_ne h, Basis.ofZLatticeBasis_apply]
      exact hb j
  have h := det_short L e _ hj
  unfold a at h
  rw [← covol_mul_det L b, Gauge.det_update, mul_comm (gonError _),
    mul_le_mul_iff_right₀ (ZLattice.covolume_pos L volume), map_smul, Finsupp.smul_apply,
    smul_eq_mul, abs_mul, abs_of_nonneg hc] at h
  exact (div_le_iff₀ hx').mp (by rwa [mul_div_right_comm])
end GoN
open GoN
theorem GonLaws.assemblyStep : GonLaws where
  count L _ _ r hr := GoN.count L r hr (Module.finrank_fintype_fun_eq_card ℝ)
  basis L _ _ := GoN.basis L
  volume_le_count L _ _ _ _ ht h :=
    (measure_compare L volume (Module.finrank_fintype_fun_eq_card ℝ) ht h).1
  count_le_volume L _ _ _ _ ht h :=
    (measure_compare L volume (Module.finrank_fintype_fun_eq_card ℝ) ht h).2
  covolume L _ _ :=
    ⟨(covol_pi L).1.trans (mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
      (ZLattice.covolume_pos L volume).le),
     (covol_pi L).2.trans (mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
      (prodMin_pos L (Module.finrank_fintype_fun_eq_card ℝ)).le)⟩
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open scoped Matrix.Norms.Operator in
theorem GoN.isCompact_box (B D : ℝ) (hD : 0 < D) :
    IsCompact {g : GL ι ℝ | (∀ i j, |g.val i j| ≤ B) ∧ D ≤ |g.val.det|} := by
  have hc : IsCompact {M : Matrix ι ι ℝ | ∀ i j, |M i j| ≤ B} := by
    have hp : IsCompact {x : ι → ι → ℝ | ∀ i j, |x i j| ≤ B} :=
      isCompact_pi_infinite (fun _ : ι => isCompact_pi_infinite (fun _ : ι =>
        show IsCompact {a : ℝ | |a| ≤ B} by simp only [abs_le]; exact isCompact_Icc))
    exact hp
  have he : Topology.IsEmbedding (Units.val : GL ι ℝ → Matrix ι ι ℝ) :=
    (Units.isOpenEmbedding_val (R := Matrix ι ι ℝ)).isEmbedding
  refine he.isCompact_preimage' (hc.inter_right
    (isClosed_le continuous_const continuous_id.matrix_det.abs)) ?_
  rintro M ⟨-, hm⟩
  exact (M.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (abs_pos.mp (hD.trans_le hm))))
namespace GoN
private theorem exists_lattice (g : GL ι ℝ) :
    ∃ (L : Submodule ℤ (ι → ℝ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
        (b : Basis ι ℤ L), ∀ i j, (b j : ι → ℝ) i = g.val i j := by
  let c := fun j i => g.val i j
  obtain ⟨a, ha⟩ := Gauge.exists_basis_det (Pi.basisFun ℝ ι)
    (show (Pi.basisFun ℝ ι).det c ≠ 0 by
      rw [Pi.basisFun_det_apply, show of c = g.val.transpose from rfl, det_transpose]
      exact (g.val.isUnit_iff_isUnit_det.mp g.isUnit).ne_zero)
  exact ⟨_, inferInstance, inferInstance, a.restrictScalars ℤ,
    fun i j => by rw [Basis.restrictScalars_apply, ha]⟩
variable {L : Submodule ℤ (ι → ℝ)} (b : Basis ι ℤ L) (g : GL ι ℝ)
variable (hb : ∀ i j, (b j : ι → ℝ) i = g.val i j)
include hb
private theorem mul_repr (x : L) (i : ι) :
    (∑ j, g.val i j * (b.repr x j : ℝ)) = (x : ι → ℝ) i := by
  have h := congrArg (fun y : L => (y : ι → ℝ) i) (b.sum_repr x)
  simpa [-Basis.sum_repr, hb, mul_comm] using h
private theorem exists_change (c : Basis ι ℤ L) :
    ∃ m : GL ι ℤ, ∀ i j, (c j : ι → ℝ) i =
      (g * GeneralLinearGroup.map (Int.castRingHom ℝ) m).val i j := by
  have hu := b.isUnit_det c
  rw [Basis.det_apply, ← isUnit_iff_isUnit_det] at hu
  refine ⟨hu.unit, fun i j => ?_⟩
  rw [Units.val_mul, mul_apply]
  simp only [GeneralLinearGroup.map_apply, IsUnit.unit_spec, Basis.toMatrix_apply]
  exact (mul_repr b g hb (c j) i).symm
variable [DiscreteTopology L] [IsZLattice ℝ L]
private theorem covol_gl : ZLattice.covolume L volume = |g.val.det| := by
  rw [ZLattice.covolume_eq_det L b,
    show of (((↑) : L → _) ∘ b) = g.val.transpose from Matrix.ext (fun i j => hb j i),
    det_transpose]
private theorem leMin {δ : ℝ}
    (hx : ∀ x : ι → ℤ, x ≠ 0 → δ ≤ ‖g.val *ᵥ (Int.cast ∘ x)‖)
    (i : ℕ) (hi : i ∈ Finset.range (card ι)) : δ ≤ latticeMin L i := by
  obtain ⟨x, hL, hne, he⟩ := (discreteCost_lattice L).exists_eq (i := i)
    (by rw [Module.finrank_fintype_fun_eq_card]; exact Finset.mem_range.mp hi)
  let z := fun j => b.repr (⟨x, hL⟩ : L) j
  have e : g.val *ᵥ (Int.cast ∘ z) = x :=
    funext (mul_repr b g hb (⟨x, hL⟩ : L))
  have hz : z ≠ 0 := by
    intro h
    have ez : Int.cast (R := ℝ) ∘ z = 0 := by rw [h]; ext; simp
    exact hne (by rw [← e, ez, mulVec_zero])
  exact (show δ ≤ ‖x‖ by rw [← e]; exact hx z hz).trans_eq he
end GoN
theorem MahlerCompact.assemblyStep : MahlerCompact where
  compact ι _ _ d δ hδ := by
    let n := card ι
    let C := k n (2*n)
    have hc := k_pos n (2*n)
    refine ⟨_, isCompact_box (gonError n * (C*d / δ^(n-1))) (δ^n / C)
      (div_pos (pow_pos hδ _) hc), fun g hd hx => ?_⟩
    obtain ⟨L, _, _, b, hb⟩ := exists_lattice g
    have hd' : ZLattice.covolume L volume ≤ d := by rwa [covol_gl b g hb]
    have hprod : prodMin L n ≤ C * d :=
      (covol_pi L).1.trans (mul_le_mul_of_nonneg_left hd' hc.le)
    have hl := leMin b g hb hx
    have hdlo : δ^n ≤ prodMin L n := by
      exact (show δ ^ n = ∏ _ ∈ Finset.range n, δ from by simp).trans_le
        (Finset.prod_le_prod (fun _ _ => hδ.le) hl)
    have hu (i) (hi : i ∈ Finset.range n) : latticeMin L i ≤ C*d / δ^(n-1) := by
      refine (le_div_iff₀ (pow_pos hδ _)).mpr (le_trans ?_ hprod)
      rw [prodMin, ← Finset.mul_prod_erase _ _ hi]
      refine mul_le_mul_of_nonneg_left ?_ (min_nonneg ..)
      rw [show n-1 = ((Finset.range n).erase i).card by rw [Finset.card_erase_of_mem hi,
        Finset.card_range], ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hδ.le)
        (fun j hj => hl j (Finset.mem_erase.mp hj).2)
    let e := Fintype.equivFin ι
    obtain ⟨b', hb'⟩ := GoN.basis L e
    obtain ⟨m, hm⟩ := exists_change b g hb b'
    refine ⟨m, fun i j => ?_, ?_⟩
    · rw [← hm]
      exact (norm_le_pi_norm (b' j : ι → ℝ) i).trans ((hb' j).1.trans
        (mul_le_mul_of_nonneg_left (hu (e j) (Finset.mem_range.mpr (e j).isLt))
          (zero_le_one.trans (gonError_ge n))))
    · rw [← covol_gl b' _ hm]
      exact (div_le_iff₀' hc).mpr (hdlo.trans (covol_pi L).1)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD 123: OAI.NumberTheory.Transcendence.Arith.Local.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IsLocalRing
public def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring
public abbrev res (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  ResidueField (integers K)
variable (p : ℕ) [Fact p.Prime]
public abbrev Qpbar := PadicAlgCl p
section IntermediateField
variable {K L M : Type*} [Field K] [NormedField L]
  [Algebra K L] [NormedField M] [NormedAlgebra L M]
  (F : IntermediateField K L)
scoped instance : NormedAlgebra F M where
  norm_smul_le x y := norm_smul_le (x : L) y
end IntermediateField
scoped instance {k K L : Type*} [NormedField k] [Field K] [NormedField L] [Algebra K L]
    [SMul k K] [NormedAlgebra k L] [IsScalarTower k K L]
    (F : IntermediateField K L) : NormedAlgebra k F where
  norm_smul_le x y := norm_smul_le x (y : L)
section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)
scoped instance : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap K F x, by rwa [norm_algebraMap']⟩
scoped instance [ProperSpace K] [FiniteDimensional K F] : ProperSpace F :=
  FiniteDimensional.proper K F
end IntermediateField
section Padic
variable (K L M : Type*) [NormedField K] [NormedField L] [NormedField M]
  [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra ℚ_[p] M]
scoped instance (priority := 100) [ProperSpace K] : FiniteDimensional ℚ_[p] K :=
  FiniteDimensional.of_locallyCompactSpace ℚ_[p]
include p in
theorem charZero : CharZero K :=
  (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
theorem norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one
scoped instance (priority := 100) [NormedAlgebra K L] : IsScalarTower ℚ_[p] K L :=
  IsScalarTower.of_algebraMap_eq <| by
    let := charZero p K
    let := charZero p L
    exact fun x => congrFun ((Padic.denseRange_ratCast p).equalizer
      (continuous_algebraMap ℚ_[p] L)
      ((continuous_algebraMap K L).comp (continuous_algebraMap ℚ_[p] K))
      (funext fun y => by simp)) x
section Zp
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
theorem norm_algebraMap_zp (x : ℤ_[p]) : ‖algebraMap ℤ_[p] K x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K, norm_algebraMap']
  rfl
scoped instance (priority := 100) : IsBoundedSMul ℤ_[p] K :=
  IsBoundedSMul.of_norm_smul_le fun x y => by rw [Algebra.smul_def, norm_mul, norm_algebraMap_zp]
scoped instance (priority := 100) [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [NormedAlgebra K L] : IsScalarTower ℤ_[p] K L :=
  IsScalarTower.to₁₃₄ ℤ_[p] ℚ_[p] K L
end Zp
scoped instance : UniformContinuousConstSMul ℤ_[p] (Qpbar p) :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _
scoped instance : IsScalarTower ℤ_[p] ℚ_[p] ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap (Qpbar p) ℂ_[p])
      (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qpbar p) x)
end Padic
section Inclusion
variable {k L : Type*} [Field k] [NormedField L] [Algebra k L]
  {E F : IntermediateField k L}
public abbrev inclusionAlgebra (h : E ≤ F) : NormedAlgebra E F :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { norm_smul_le := fun x y => (norm_mul (x : L) (y : L)).le }
theorem coe_inclusionAlgebra (h : E ≤ F) (x : E) :
    letI := inclusionAlgebra h
    (algebraMap E F x : L) = x := rfl
theorem inclusionAlgebra_tower (h : E ≤ F) :
    letI := inclusionAlgebra h
    IsScalarTower E F L :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq fun _ => rfl
end Inclusion
variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]
@[simp]  theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem norm_le_one (x : integers K) : ‖x‖ ≤ 1 := x.prop
theorem norm_coe_le_one (x : integers K) : ‖(x : K)‖ ≤ 1 := x.prop
theorem valuation_integers : Valuation.Integers (R := K) NormedField.valuation (integers K) :=
  Valuation.integer.integers _
theorem dvd_iff_norm_le {x y : integers K} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  valuation_integers.dvd_iff_le
theorem mem_span_iff_norm_le {x y : integers K} : x ∈ Ideal.span {y} ↔ ‖x‖ ≤ ‖y‖ := by
  rw [Ideal.mem_span_singleton, dvd_iff_norm_le]
theorem isUnit_iff_norm {x : integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm
theorem norm_coe_unit (x : (integers K)ˣ) : ‖((x : integers K) : K)‖ = 1 :=
  isUnit_iff_norm.mp x.isUnit
theorem mem_maximalIdeal_iff_norm {x : integers K} :
    x ∈ maximalIdeal (integers K) ↔ ‖x‖ < 1 :=
  (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne (norm_le_one x), ne_of_lt⟩
theorem residue_eq_zero_iff_norm {x : integers K} :
    residue (integers K) x = 0 ↔ ‖x‖ < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans mem_maximalIdeal_iff_norm
theorem residue_eq_iff_norm {x y : integers K} :
    residue (integers K) x = residue (integers K) y ↔ ‖x - y‖ < 1 := by
  rw [← residue_eq_zero_iff_norm, map_sub, sub_eq_zero]
variable (K) in
theorem coe_integers : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext; simp
variable (K) in
theorem isOpen_integers : IsOpen (integers K : Set K) := by
  rw [coe_integers]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
variable (K) in
theorem isClosed_integers : IsClosed (integers K : Set K) := by
  rw [coe_integers]
  exact Metric.isClosed_closedBall
public instance [CompleteSpace K] : CompleteSpace (integers K) :=
  letI := isClosed_integers K
  IsClosed.completeSpace_coe
public instance [ProperSpace K] : CompactSpace (integers K) :=
  isCompact_iff_compactSpace.mp (show IsCompact (integers K : Set K) from by
    rw [coe_integers]
    exact isCompact_closedBall ..)
section Proper
open scoped NormedField
variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
private theorem proper_arithmetic :
    IsDiscreteValuationRing (integers F) ∧ Finite (res F) := by
  let : Valuation.RankOne (Valued.v (R := F)) :=
    inferInstanceAs (Valuation.RankOne (NormedField.valuation (K := F)))
  exact ((Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := F)).mp (inferInstanceAs (CompactSpace (integers F)))).2
public instance : IsDiscreteValuationRing (integers F) := (proper_arithmetic F).1
public instance : Finite (res F) := (proper_arithmetic F).2
end Proper
section Algebras
variable [NormedAlgebra K L]
theorem algebraMap_mem_integers {x : K} :
    algebraMap K L x ∈ integers L ↔ x ∈ integers K := by
  rw [mem_integers, mem_integers, norm_algebraMap']
public instance algebraIntegers : Algebra (integers K) (integers L) where
  smul x y := ⟨x.val • y.val, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_integers.mpr x.prop) y.prop⟩
  algebraMap :=
    { toFun := fun x => ⟨algebraMap K L x, algebraMap_mem_integers.mpr x.prop⟩
      map_zero' := Subtype.ext <| map_zero (algebraMap K L)
      map_one' := Subtype.ext <| map_one (algebraMap K L)
      map_add' x y := Subtype.ext <| map_add (algebraMap K L) x.val y.val
      map_mul' x y := Subtype.ext <| map_mul (algebraMap K L) x.val y.val }
  commutes' _ _ := mul_comm ..
  smul_def' x y := Subtype.ext <| Algebra.smul_def (x : K) (y : L)
@[simp]
theorem coe_algebraMap_integers (x : integers K) :
    (algebraMap (integers K) (integers L) x : L) = algebraMap K L x := rfl
@[simp]
theorem coe_smul_integers (x : integers K) (y : integers L) :
    (↑(x • y) : L) = (x : K) • (y : L) := rfl
theorem norm_algebraMap_integers (x : integers K) :
    ‖algebraMap (integers K) (integers L) x‖ = ‖x‖ := norm_algebraMap' L (x : K)
public instance : IsLocalHom (algebraMap (integers K) (integers L)) :=
  ⟨fun _ h => isUnit_iff_norm.mpr
    ((norm_algebraMap_integers _).symm.trans (isUnit_iff_norm.mp h))⟩
public instance : IsBoundedSMul (integers K) (integers L) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) (y : L)
public instance : IsBoundedSMul (integers K) L :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) y
public instance : Module.IsTorsionFree (integers K) (integers L) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
theorem algebraMap_integers_apply {A : Type*} [Semiring A] [Algebra K A]
    (x : integers K) : algebraMap (integers K) A x = algebraMap K A x := rfl
theorem smul_integers_apply {A : Type*} [SMul K A] (x : integers K) (y : A) :
    x • y = (x : K) • y := rfl
variable [NormedAlgebra K M] [NormedAlgebra L M] [IsScalarTower K L M]
public instance : IsScalarTower (integers K) (integers L) M :=
  IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply K L M (x : K)
public instance : IsScalarTower (integers K) (integers L) (integers M) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K L M (x : K))
end Algebras
section Padic
variable [NormedAlgebra ℚ_[p] K]
public def equivZp : ℤ_[p] ≃+* integers ℚ_[p] :=
  RingEquiv.refl ℤ_[p]
@[simp]  theorem coe_equivZp (x : ℤ_[p]) :
    (equivZp p x : ℚ_[p]) = x := rfl
@[simp]  theorem coe_equivZp_symm (x : integers ℚ_[p]) :
    ((equivZp p).symm x : ℚ_[p]) = x := rfl
public instance : Algebra ℤ_[p] (integers K) :=
  Algebra.compHom (integers K) (equivZp p).toRingHom
theorem algebraMap_zp_integers (x : ℤ_[p]) :
    algebraMap ℤ_[p] (integers K) x =
      algebraMap (integers ℚ_[p]) (integers K) (equivZp p x) := rfl
@[simp]  theorem coe_algebraMap_zp_integers (x : ℤ_[p]) :
    (algebraMap ℤ_[p] (integers K) x : K) = algebraMap ℚ_[p] K x := rfl
@[simp]  theorem coe_smul_zp_integers (x : ℤ_[p]) (y : integers K) :
    (↑(x • y) : K) = (x : ℚ_[p]) • (y : K) := rfl
theorem norm_algebraMap_zp_integers (x : ℤ_[p]) :
    ‖algebraMap ℤ_[p] (integers K) x‖ = ‖x‖ := norm_algebraMap' K (x : ℚ_[p])
public instance : IsLocalHom (algebraMap ℤ_[p] (integers K)) :=
  ⟨fun _ h => PadicInt.isUnit_iff.mpr
    ((norm_algebraMap_zp_integers _ _).symm.trans (isUnit_iff_norm.mp h))⟩
public instance : IsBoundedSMul ℤ_[p] (integers K) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : ℚ_[p]) (y : K)
public instance : Module.IsTorsionFree ℤ_[p] (integers K) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap ℚ_[p] K).injective (congrArg Subtype.val h))
variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
public instance : IsScalarTower ℤ_[p] (integers K) (integers L) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))
public instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L] :
    IsScalarTower ℤ_[p] (integers K) L :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L x).trans
      (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))
public def resQpEquiv : res ℚ_[p] ≃+* ZMod p :=
  (ResidueField.mapEquiv (equivZp p).symm).trans PadicInt.residueField
@[simp]
theorem card_res_qp : Nat.card (res ℚ_[p]) = p := by
  rw [Nat.card_congr (resQpEquiv p).toEquiv, Nat.card_eq_fintype_card, ZMod.card]
scoped instance : CharP (ResidueField ℤ_[p]) p :=
  CharP.of_ringHom_of_ne_zero PadicInt.residueField.symm.toRingHom p
    (Fact.out : p.Prime).ne_zero
variable (K) in
theorem norm_p_integers : ‖(p : integers K)‖ = (p : ℝ)⁻¹ := norm_p p K
variable (K) in
theorem norm_p_integers_lt_one : ‖(p : integers K)‖ < 1 := norm_p_lt_one p K
variable (K) in
theorem p_mem_maximalIdeal : (p : integers K) ∈ maximalIdeal (integers K) :=
  mem_maximalIdeal_iff_norm.mpr (norm_p_integers_lt_one p K)
variable (K) in
theorem charP_res : CharP (res K) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue (integers K)), residue_eq_zero_iff]
  exact p_mem_maximalIdeal p K
public instance : CharP (res ℚ_[p]) p := charP_res p _
public instance : CharP (res (Qpbar p)) p := charP_res p _
public instance : CharP (res ℂ_[p]) p := charP_res p _
public instance (F : IntermediateField ℚ_[p] K) : CharP (res F) p := charP_res p _
end Padic
theorem cp_norm_eq_valuation (x : ℂ_[p]) : ‖x‖ = ((Valued.v x : NNReal) : ℝ) := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def]
  exact congrArg (fun z : NNReal => (z : ℝ)) (Valuation.embedding_restrict (PadicComplex.valued p).v x)
theorem integers_cp : integers ℂ_[p] = 𝓞_ℂ_[p] := by
  ext x
  rw [mem_integers, cp_norm_eq_valuation]
  rfl
public def mapInt (f : K →+* L) (hf : Isometry f) : integers K →+* integers L :=
  (f.comp (algebraMap (integers K) K)).codRestrict _ fun x =>
    (hf.norm_map_of_map_zero (map_zero f) (x : K)).le.trans (norm_coe_le_one x)
@[simp]
theorem coe_mapInt (f : K →+* L) (hf : Isometry f) (x : integers K) :
    (mapInt f hf x : L) = f x := rfl
public instance (f : K →+* L) (hf : Isometry f) : IsLocalHom (mapInt f hf) := by
  refine ⟨fun x hx => isUnit_iff_norm.mpr ?_⟩
  exact (hf.norm_map_of_map_zero (map_zero f) (x : K)).symm.trans (isUnit_iff_norm.mp hx)
theorem mapInt_isometry (f : K →+* L) (hf : Isometry f) :
    Isometry (mapInt f hf) :=
  fun _ _ => hf _ _
public def mapRes (f : K →+* L) (hf : Isometry f) : res K →+* res L :=
  ResidueField.map (mapInt f hf)
@[simp]
theorem mapRes_residue (f : K →+* L) (hf : Isometry f) (x : integers K) :
    mapRes f hf (residue _ x) = residue _ (mapInt f hf x) := rfl
@[simp]
theorem mapRes_id :
    mapRes (RingHom.id K) isometry_id = RingHom.id (res K) :=
  ResidueField.map_id
theorem mapRes_comp (f : K →+* L) (hf : Isometry f) (g : L →+* M) (hg : Isometry g) :
    mapRes (g.comp f) (hg.comp hf) = (mapRes g hg).comp (mapRes f hf) :=
  ResidueField.map_comp (mapInt f hf) (mapInt g hg)
section
variable (K L) [NormedAlgebra K L]
theorem mapInt_algebraMap :
    mapInt (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (integers K) (integers L) := rfl
theorem mapRes_algebraMap :
    mapRes (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (res K) (res L) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [mapRes_residue, ResidueField.algebraMap_residue, mapInt_algebraMap]
end
scoped instance (priority := 2000) : SMul ℚ ℂ_[p] :=
  DivisionRing.toRatAlgebra.toSMul
open scoped NNRat in
scoped instance (priority := 2000) : SMul ℚ≥0 ℂ_[p] :=
  DivisionSemiring.toNNRatAlgebra.toSMul
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD 124: OAI.NumberTheory.Transcendence.Arith.Local.Action ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Filter IsLocalRing
open scoped Topology
variable (p : ℕ) [Fact p.Prime]
public abbrev GQp := Gal(Qpbar p/ℚ_[p])
section Spectral
variable {K L M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [NormedField M] [NormedAlgebra K M]
theorem norm_eq_spectralNorm {x : L} (hx : IsAlgebraic K x) :
    ‖x‖ = spectralNorm K L x := by
  let E := IntermediateField.adjoin K {x}
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  exact (NormedAlgebra.norm_eq_spectralNorm K y).trans (spectralNorm.eq_of_tower y)
theorem norm_algHom_of_isAlgebraic (f : L →ₐ[K] M) {x : L} (hx : IsAlgebraic K x) :
    ‖f x‖ = ‖x‖ := by
  rw [norm_eq_spectralNorm hx, norm_eq_spectralNorm (hx.algHom f)]
  rw [spectralNorm, spectralNorm, minpoly.algHom_eq f f.injective]
theorem isometry_algHom [Algebra.IsAlgebraic K L] (f : L →ₐ[K] M) : Isometry f :=
  AddMonoidHomClass.isometry_of_norm f fun x =>
    norm_algHom_of_isAlgebraic f (Algebra.IsAlgebraic.isAlgebraic x)
scoped instance [Algebra.IsAlgebraic K L] : IsIsometricSMul Gal(L/K) L :=
  ⟨fun g => isometry_algHom g.toAlgHom⟩
end Spectral
section Completion
open UniformSpace Completion
theorem continuousSMul_of_denseRange {G X I : Type*} [TopologicalSpace G]
    [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    {f : I → X} (hd : DenseRange f)
    (hc : ∀ i, Continuous (fun g : G => g • f i)) :
    ContinuousSMul G X := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x.2 (show 0 < ε / 3 by positivity)
  filter_upwards [
    Metric.tendsto_nhds.mp (((hc i).comp continuous_fst).tendsto x) (ε / 3) (by positivity),
    (continuous_snd.tendsto x).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi))]
    with y hy hy'
  apply (dist_triangle4 _ (y.1 • f i) (x.1 • f i) _).trans_lt
  rw [(isometry_smul X y.1).dist_eq, (isometry_smul X x.1).dist_eq, dist_comm (f i)]
  exact (add_lt_add (add_lt_add hy' hy) hi).trans_le (by linarith)
variable (G X : Type*)
scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X] :
    IsIsometricSMul G (Completion X) :=
  ⟨fun g => (isometry_smul X g).completion_map⟩
scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    [TopologicalSpace G] [ContinuousSMul G X] : ContinuousSMul G (Completion X) := by
  refine continuousSMul_of_denseRange denseRange_coe fun x => ?_
  let : UniformContinuousConstSMul G X :=
    ⟨fun g => (isometry_smul X g).uniformContinuous⟩
  simp_rw [← coe_smul]
  exact (continuous_coe X).comp (continuous_id'.smul continuous_const)
scoped instance [Monoid G] [NormedRing X] [MulSemiringAction G X]
    [UniformContinuousConstSMul G X] :
    MulSemiringAction G (Completion X) where
  smul_one g := by rw [← coe_one, ← coe_smul, smul_one]
  smul_mul g x y := by
    refine induction_on₂ x y ?_ (fun x y => ?_)
    · exact isClosed_eq ((continuous_fst.mul continuous_snd).const_smul g)
        ((continuous_fst.const_smul g).mul (continuous_snd.const_smul g))
    rw [← coe_mul, ← coe_smul, smul_mul', coe_mul, coe_smul, coe_smul]
end Completion
section
variable (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]
scoped instance : UniformContinuousConstSMul Gal(L/K) L :=
  ⟨fun g => (isometry_smul L g).uniformContinuous⟩
scoped instance : ContinuousSMul Gal(L/K) L :=
  continuousSMul_of_denseRange (f := id) (denseRange_id) fun x =>
    continuous_iff_continuousAt.mpr fun g =>
      tendsto_const_nhds.congr'
        (EventuallyEq.symm (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g))
theorem norm_gal_apply (g : Gal(L/K)) (x : L) : ‖g x‖ = ‖x‖ :=
  (isometry_smul L g).norm_map_of_map_zero (smul_zero g) x
end
variable {p}
@[simp]
theorem norm_gqp_apply (g : GQp p) (x : Qpbar p) : ‖g x‖ = ‖x‖ :=
  norm_gal_apply _ _ g x
theorem norm_smul_cp (g : GQp p) (x : ℂ_[p]) : ‖g • x‖ = ‖x‖ :=
  (isometry_smul ℂ_[p] g).norm_map_of_map_zero (smul_zero g) x
@[simp]
theorem coe_gqp_apply (g : GQp p) (x : Qpbar p) :
    (g x : ℂ_[p]) = g • (x : ℂ_[p]) :=
  UniformSpace.Completion.coe_smul g x
@[simp]
theorem algebraMap_gqp_apply (g : GQp p) (x : Qpbar p) :
    algebraMap (Qpbar p) ℂ_[p] (g x) = g • algebraMap (Qpbar p) ℂ_[p] x :=
  coe_gqp_apply ..
scoped instance {G X : Type*} [Group G] [PseudoEMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    (H : Subgroup G) : IsIsometricSMul H X :=
  ⟨fun g => isometry_smul X (g : G)⟩
section Integers
variable {G K : Type*} [Group G] [NormedField K] [IsUltrametricDist K]
  [MulSemiringAction G K] [IsIsometricSMul G K]
scoped instance : MulSemiringAction G (integers K) where
  smul g x := ⟨g • x.1,
    ((isometry_smul K g).norm_map_of_map_zero (smul_zero g) x.val).le.trans (norm_coe_le_one x)⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.val y.val)
theorem coe_action (g : G) (x : integers K) :
    (↑(g • x) : K) = g • (x : K) := rfl
scoped instance : IsIsometricSMul G (integers K) :=
  ⟨fun g x y => isometry_smul K g x.val y.val⟩
scoped instance [TopologicalSpace G] [ContinuousSMul G K] : ContinuousSMul G (integers K) :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := integers K) continuous_id (fun {_ _} => rfl)
scoped instance {R : Type*} [NormedField R] [IsUltrametricDist R] [NormedAlgebra R K]
    [SMulCommClass G R K] : SMulCommClass G (integers R) (integers K) :=
  ⟨fun g r x => Subtype.ext (smul_comm g r.val x.val)⟩
scoped instance [NormedAlgebra ℚ_[p] K] [SMulCommClass G ℚ_[p] K] :
    SMulCommClass G ℤ_[p] (integers K) :=
  ⟨fun g r x => Subtype.ext (smul_comm g (r : ℚ_[p]) x.val)⟩
theorem eventually_smul_res [TopologicalSpace G] [ContinuousSMul G K] (g : G) (x : res K) :
    ∀ᶠ h in 𝓝 g, h • x = g • x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  filter_upwards [
    Metric.tendsto_nhds.mp ((continuous_id.smul (continuous_const (y := x))).tendsto g) 1
      zero_lt_one]
    with h hh
  rw [← ResidueField.residue_smul, ← ResidueField.residue_smul, residue_eq_iff_norm,
    ← dist_eq_norm]
  exact hh
end Integers
variable (p) in
public def inertia : Subgroup (GQp p) :=
  (MulAction.toPermHom (GQp p) (res (Qpbar p))).ker
theorem mem_inertia {g : GQp p} :
    g ∈ inertia p ↔ ∀ x : res (Qpbar p), g • x = x := by
  rw [inertia, MonoidHom.mem_ker, Equiv.ext_iff]
  rfl
public instance : (inertia p).Normal := by unfold inertia; infer_instance
public def IsGeoFrob (g : GQp p) (q : ℕ) : Prop :=
  ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x ^ q - x‖ < 1
variable {g h : GQp p} {q r : ℕ}
theorem isGeoFrob_iff_res :
    IsGeoFrob g q ↔ ∀ x : res (Qpbar p), (g • x) ^ q = x := by
  rw [residue_surjective.forall]
  simp_rw [← ResidueField.residue_smul, ← map_pow, residue_eq_iff_norm]
  exact ⟨fun h x => h x x.prop, fun h x hx => h ⟨x, hx⟩⟩
@[simp]
theorem isGeoFrob_one : IsGeoFrob g 1 ↔ g ∈ inertia p := by
  simp [isGeoFrob_iff_res, mem_inertia]
theorem mem_inertia_iff_norm :
    g ∈ inertia p ↔ ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
  rw [← isGeoFrob_one, IsGeoFrob]
  simp
theorem isClosed_setOf_isGeoFrob (p : ℕ) [Fact p.Prime] (q : ℕ) :
    IsClosed {g : GQp p | IsGeoFrob g q} := by
  refine isClosed_iff_frequently.mpr fun g hg => isGeoFrob_iff_res.mpr fun x => ?_
  obtain ⟨h, hh, he⟩ := (hg.and_eventually (eventually_smul_res g x)).exists
  rw [← he]
  exact isGeoFrob_iff_res.mp hh x
variable (p) in
theorem isClosed_inertia : IsClosed (inertia p : Set (GQp p)) := by
  simpa using isClosed_setOf_isGeoFrob p 1
namespace IsGeoFrob
theorem res_eq (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    (g • x) ^ q = x := isGeoFrob_iff_res.mp hg x
theorem inv_res (hg : IsGeoFrob g q) (x : res (Qpbar p)) :
    g⁻¹ • x = x ^ q := by simpa using (hg.res_eq (g⁻¹ • x)).symm
theorem mul (hg : IsGeoFrob g q) (hh : IsGeoFrob h r) :
    IsGeoFrob (g * h) (q * r) :=
  isGeoFrob_iff_res.mpr fun x => by rw [mul_smul, pow_mul, hg.res_eq, hh.res_eq]
theorem pow (hg : IsGeoFrob g q) (n : ℕ) :
    IsGeoFrob (g ^ n) (q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hg
theorem conj (hg : IsGeoFrob g q) (h : GQp p) :
    IsGeoFrob (h * g * h⁻¹) q :=
  isGeoFrob_iff_res.mpr fun x => by
    rw [mul_smul, mul_smul, ← smul_pow', hg.res_eq, smul_inv_smul]
theorem inv_mul_mem_inertia (hg : IsGeoFrob g q) (hh : IsGeoFrob h q) :
    g⁻¹ * h ∈ inertia p :=
  mem_inertia.mpr fun x => by rw [mul_smul, hg.inv_res, hh.res_eq]
theorem mul_inertia (hg : IsGeoFrob g q) (hh : h ∈ inertia p) :
    IsGeoFrob (g * h) q := by simpa using hg.mul (isGeoFrob_one.mpr hh)
end IsGeoFrob
section Completed
variable (F : IntermediateField ℚ_[p] (Qpbar p))
public def completed : IntermediateField ℚ_[p] ℂ_[p] :=
  let S := (IsScalarTower.toAlgHom ℚ_[p] F ℂ_[p]).fieldRange
  let T := S.toSubfield.topologicalClosure
  { T with
    algebraMap_mem' := fun x => S.toSubfield.le_topologicalClosure (S.algebraMap_mem x)
    inv_mem' := fun _ hx => T.inv_mem hx }
theorem coe_completed :
    (completed F : Set ℂ_[p]) = closure (Set.range (algebraMap F ℂ_[p])) := rfl
theorem algebraMap_mem_completed (x : F) : algebraMap F ℂ_[p] x ∈ completed F :=
  subset_closure (Set.mem_range_self x)
theorem isClosed_completed : IsClosed (completed F : Set ℂ_[p]) := by
  rw [coe_completed]
  exact isClosed_closure
public instance : CompleteSpace (completed F) :=
  letI := isClosed_completed F
  IsClosed.completeSpace_coe
scoped instance : NormedAlgebra F (completed F) where
  algebraMap := (algebraMap F ℂ_[p]).codRestrict (completed F) (algebraMap_mem_completed F)
  smul x y := ⟨x • y.1, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_completed F x) y.prop⟩
  smul_def' x y := Subtype.ext (Algebra.smul_def x y.1)
  commutes' _ _ := mul_comm ..
  norm_smul_le x y := norm_smul_le x y.1
scoped instance : IsScalarTower F (completed F) ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
@[simp]
theorem coe_algebraMap_completed (x : F) :
    (algebraMap F (completed F) x : ℂ_[p]) = algebraMap F ℂ_[p] x := rfl
theorem denseRange_completed : DenseRange (algebraMap F (completed F)) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  exact x.prop
end Completed
section Action
variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
  [MulSemiringAction (GQp p) L] (F : IntermediateField ℚ_[p] L)
  [IsInvariantSubfield (GQp p) F.toSubfield]
scoped instance : MulSemiringAction (GQp p) F :=
  IsInvariantSubfield.toMulSemiringAction (GQp p) F.toSubfield
theorem coe_smul_gqp (g : GQp p) (x : F) : (↑(g • x) : L) = g • (x : L) := rfl
scoped instance [IsIsometricSMul (GQp p) L] : IsIsometricSMul (GQp p) F :=
  ⟨fun g x y => isometry_smul L g x.1 y.1⟩
scoped instance [ContinuousSMul (GQp p) L] : ContinuousSMul (GQp p) F :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := F) continuous_id (fun {_ _} => rfl)
scoped instance [SMulCommClass (GQp p) ℚ_[p] L] : SMulCommClass (GQp p) ℚ_[p] F :=
  ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩
scoped instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [SMulCommClass (GQp p) ℤ_[p] L] : SMulCommClass (GQp p) ℤ_[p] F :=
  ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩
end Action
section
variable (F : IntermediateField ℚ_[p] (Qpbar p))
scoped instance [Normal ℚ_[p] F] : IsInvariantSubfield (GQp p) F.toSubfield where
  smul_mem g x hx := by
    change g (algebraMap F (Qpbar p) ⟨x, hx⟩) ∈ F
    rw [← AlgEquiv.restrictNormal_commutes]
    exact Subtype.property _
variable [IsInvariantSubfield (GQp p) F.toSubfield]
theorem algebraMap_cp_smul (x : F) (g : GQp p) :
    algebraMap F ℂ_[p] (g • x) = g • algebraMap F ℂ_[p] x :=
  algebraMap_gqp_apply g x
scoped instance : IsInvariantSubfield (GQp p) (completed F).toSubfield where
  smul_mem g := by
    have h : Set.MapsTo (g • ·) (Set.range (algebraMap F ℂ_[p])) (Set.range (algebraMap F ℂ_[p])) :=
      by rintro _ ⟨x, rfl⟩; exact ⟨g • x, algebraMap_cp_smul F x g⟩
    exact h.closure (continuous_const_smul g)
theorem algebraMap_completed_smul (x : F) (g : GQp p) :
    algebraMap F (completed F) (g • x) = g • algebraMap F (completed F) x :=
  Subtype.ext (algebraMap_cp_smul F x g)
end
open IntermediateField
variable (p)
public def unram : IntermediateField ℚ_[p] (Qpbar p) :=
  fixedField (inertia p)
theorem mem_unram {x : Qpbar p} :
    x ∈ unram p ↔ ∀ g ∈ inertia p, g x = x :=
  mem_fixedField_iff ..
@[simp]
theorem fixingSubgroup_unram : (unram p).fixingSubgroup = inertia p :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_inertia p⟩
public instance : IsGalois ℚ_[p] (unram p) :=
  (InfiniteGalois.normal_iff_isGalois _).mp (by rw [fixingSubgroup_unram]; infer_instance)
public abbrev completedUnram := completed (unram p)
theorem cyclotomicCharacter_eq {K L : Type*} [Field K] [Field L]
    [∀ i, HasEnoughRootsOfUnity K (p ^ i)]
    [∀ i, HasEnoughRootsOfUnity L (p ^ i)]
    (ι : K →+* L) (g : K ≃+* K) (h : L ≃+* L) (H : ∀ x, ι (g x) = h (ι x)) :
    cyclotomicCharacter K p g = cyclotomicCharacter L p h := by
  refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ZMod.val_injective _ ?_)
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (p ^ n)
  have hy := hx.map_of_injective ι.injective
  apply hy.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← cyclotomicCharacter.spec _ _ _ hy.pow_eq_one, ← map_pow,
    ← cyclotomicCharacter.spec _ _ _ hx.pow_eq_one, H]
public def cyc : GQp p →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (Qpbar p) p).comp (MulSemiringAction.toRingAut _ _)
theorem continuous_cyc : Continuous (cyc p) :=
  cyclotomicCharacter.continuous ..
variable {p} in
theorem cyc_spec (g : GQp p) {n : ℕ} {x : Qpbar p} (hx : x ^ p ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cyc p g).val).val :=
  cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ hx
variable {p} in
theorem cyc_cp (g : GQp p) :
    cyc p g = cyclotomicCharacter ℂ_[p] p (MulSemiringAction.toRingAut _ _ g) :=
  cyclotomicCharacter_eq p (algebraMap (Qpbar p) ℂ_[p]) (MulSemiringAction.toRingAut _ _ g)
    _ (algebraMap_gqp_apply g)
variable {p} in
theorem cyc_spec_cp (g : GQp p) {n : ℕ} {x : ℂ_[p]} (hx : x ^ p ^ n = 1) :
    g • x = x ^ (PadicInt.toZModPow n (cyc p g).val).val := by
  rw [cyc_cp]
  exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ hx
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD 125: OAI.NumberTheory.Transcendence.Arith.Local.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime]
section
variable (ι : qbar →+* Qpbar p)
public def resQ : GQp p →* GQ :=
  letI := ι.toAlgebra
  (AlgEquiv.restrictNormalHom qbar).comp (AlgEquiv.restrictScalarsHom ℚ)
@[simp]
theorem resQ_apply (g : GQp p) (x : qbar) : ι (resQ ι g x) = g (ι x) :=
  letI := ι.toAlgebra
  AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) qbar x
theorem comp_resQ (g : GQp p) :
    ι.comp (resQ ι g).toRingHom = g.toRingHom.comp ι :=
  RingHom.ext (resQ_apply ι g)
theorem continuous_resQ : Continuous (resQ ι) := by
  refine continuous_krull_iff.mpr fun x _ g => ?_
  filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (ι x)) g] with h hh
  apply ι.injective
  rwa [resQ_apply, resQ_apply]
theorem resQ_pre (σ : GQ) (g : GQp p) :
    resQ (ι.comp σ.toRingHom) g = σ⁻¹ * resQ ι g * σ := by
  apply AlgEquiv.ext
  intro x
  apply (ι.comp σ.toRingHom).injective
  rw [resQ_apply]
  change g (ι (σ x)) = ι (σ (σ.symm (resQ ι g (σ x))))
  rw [σ.apply_symm_apply, resQ_apply]
theorem resQ_post (g h : GQp p) :
    resQ (g.toRingHom.comp ι) h = resQ ι (g⁻¹ * h * g) := by
  rw [← comp_resQ, resQ_pre, map_mul, map_mul, map_inv]
theorem exists_gq_comp (ι' : qbar →+* Qpbar p) :
    ∃ σ : GQ, ι.comp σ.toRingHom = ι' :=
  letI := ι.toAlgebra
  ⟨ι'.toRatAlgHom.restrictNormal' qbar,
    RingHom.ext (ι'.toRatAlgHom.restrictNormal_commutes qbar)⟩
scoped instance : Nonempty (qbar →+* Qpbar p) :=
  ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩
variable (p)
public def cycQ : GQ →* ℤ_[p]ˣ :=
  (cyclotomicCharacter qbar p).comp (MulSemiringAction.toRingAut _ _)
theorem continuous_cycQ : Continuous (cycQ p) :=
  cyclotomicCharacter.continuous ..
theorem cycQ_spec (g : GQ) {n : ℕ} {x : qbar} (hx : x ^ p ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cycQ p g).val).val :=
  cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ hx
variable {p}
@[simp]
theorem cycQ_resQ (g : GQp p) : cycQ p (resQ ι g) = cyc p g :=
  cyclotomicCharacter_eq p ι (MulSemiringAction.toRingAut _ _ (resQ ι g))
    (MulSemiringAction.toRingAut _ _ g) (resQ_apply ι g)
end
variable (K L : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)
public def localField : IntermediateField ℚ_[p] (Qpbar p) :=
  adjoin ℚ_[p] (ι '' qPart K)
public def localGal : Subgroup (GQp p) :=
  (GK K).comap (resQ ι)
public def localInertia : Subgroup (GQp p) :=
  inertia p ⊓ localGal K ι
theorem mem_localGal {g : GQp p} :
    g ∈ localGal K ι ↔ resQ ι g ∈ GK K := Iff.rfl
@[simp]
theorem mem_localInertia {g : GQp p} :
    g ∈ localInertia K ι ↔ g ∈ inertia p ∧ g ∈ localGal K ι := Iff.rfl
public def resK : localGal K ι →* GK K :=
  ((resQ ι).comp (localGal K ι).subtype).codRestrict (GK K) fun g => g.prop
@[simp]
theorem coe_resK (g : localGal K ι) : (resK K ι g : GQ) = resQ ι g := rfl
theorem continuous_resK : Continuous (resK K ι) :=
  ((continuous_resQ ι).comp continuous_subtype_val).subtype_mk _
theorem isClosed_localGal : IsClosed (localGal K ι : Set (GQp p)) :=
  (isClosed_GK K).preimage (continuous_resQ ι)
public instance : CompactSpace (localGal K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_localGal K ι).isCompact
theorem isClosed_localInertia : IsClosed (localInertia K ι : Set (GQp p)) :=
  (isClosed_inertia p).inter (isClosed_localGal K ι)
public instance : CompactSpace (localInertia K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_localInertia K ι).isCompact
theorem localGal_antitone : Antitone (localGal · ι) :=
  fun _ _ h _ hg => GK_antitone h hg
theorem localInertia_antitone : Antitone (localInertia · ι) :=
  fun _ _ h => inf_le_inf le_rfl (localGal_antitone ι h)
theorem emb_mem_localField (x : qbar) (hx : (x : ℂ) ∈ K) :
    ι x ∈ localField K ι :=
  subset_adjoin _ _ ⟨x, hx, rfl⟩
theorem localField_le {F : IntermediateField ℚ_[p] (Qpbar p)} :
    localField K ι ≤ F ↔ ∀ x : qbar, (x : ℂ) ∈ K → ι x ∈ F := by
  rw [localField, adjoin_le_iff, Set.image_subset_iff]
  rfl
theorem localField_monotone : Monotone (localField · ι) :=
  fun _ _ h => (localField_le _ _).mpr fun x hx => emb_mem_localField _ _ x (h hx)
@[simp]
theorem fixingSubgroup_localField : (localField K ι).fixingSubgroup = localGal K ι := by
  apply le_antisymm
  · intro g hg
    refine (mem_localGal K ι).mpr ((mem_GK K).mpr fun x hx => ι.injective ?_)
    rw [resQ_apply]
    exact ((localField K ι).mem_fixingSubgroup_iff _).mp hg _ (emb_mem_localField K ι x hx)
  · rw [← IntermediateField.le_iff_le, localField_le]
    refine fun x hx => (mem_fixedField_iff ..).mpr fun g hg => ?_
    rw [← resQ_apply, (mem_GK K).mp ((mem_localGal K ι).mp hg) x hx]
@[simp]
theorem fixedField_localGal : fixedField (localGal K ι) = localField K ι := by
  rw [← fixingSubgroup_localField, InfiniteGalois.fixedField_fixingSubgroup]
theorem mem_localField {x : Qpbar p} :
    x ∈ localField K ι ↔ ∀ g ∈ localGal K ι, g x = x := by
  rw [← fixedField_localGal, mem_fixedField_iff]
theorem localField_eq_bot :
    localField K ι = ⊥ ↔ localGal K ι = ⊤ := by
  constructor
  · intro h; rw [← fixingSubgroup_localField, h, fixingSubgroup_bot]
  · intro h
    rw [← fixedField_localGal, h, ← fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup]
@[simp]
theorem localGal_bot : localGal ⊥ ι = ⊤ := by simp [localGal]
@[simp]
theorem localField_bot : localField ⊥ ι = ⊥ := by simp [localField_eq_bot]
section Normal
variable [(GK K).Normal]
public instance : (localGal K ι).Normal := by unfold localGal; infer_instance
public instance : (localInertia K ι).Normal := by unfold localInertia; infer_instance
public instance : IsGalois ℚ_[p] (localField K ι) :=
  (InfiniteGalois.normal_iff_isGalois _).mp (by rw [fixingSubgroup_localField]; infer_instance)
end Normal
section Finite
variable [NumberField K]
theorem isOpen_localGal : IsOpen (localGal K ι : Set (GQp p)) :=
  (isOpen_GK K).preimage (continuous_resQ ι)
public instance : FiniteDimensional ℚ_[p] (localField K ι) :=
  (InfiniteGalois.isOpen_iff_finite _).mp (by
    rw [fixingSubgroup_localField]; exact isOpen_localGal K ι)
omit [NumberField K] in
theorem index_localGal :
    (localGal K ι).index = Module.finrank ℚ_[p] (localField K ι) := by
  rw [← fixingSubgroup_localField, finrank_eq_fixingSubgroup_index]
theorem finrank_localField_le :
    Module.finrank ℚ_[p] (localField K ι) ≤ Module.finrank ℚ K := by
  rw [← index_localGal, ← index_GK, localGal, Subgroup.index_comap,
    ← Subgroup.relIndex_top_right]
  exact Subgroup.relIndex_le_of_le_right le_top
    (by rw [Subgroup.relIndex_top_right]; exact Subgroup.FiniteIndex.index_ne_zero)
public instance : (localGal K ι).FiniteIndex :=
  ⟨by rw [index_localGal]; exact Module.finrank_pos.ne'⟩
public def emb (ι : qbar →+* Qpbar p) : K →+* Qpbar p :=
  ι.comp (inclQbar K).toRingHom
@[simp]
theorem emb_apply (x : K) : emb K ι x = ι (inclQbar K x) := rfl
public def toLocal (ι : qbar →+* Qpbar p) : K →+* localField K ι :=
  (emb K ι).codRestrict _ fun x => emb_mem_localField K ι _ x.prop
@[simp]
theorem coe_toLocal (x : K) :
    (toLocal K ι x : Qpbar p) = ι (inclQbar K x) := rfl
theorem localField_le_emb {F : IntermediateField ℚ_[p] (Qpbar p)} :
    localField K ι ≤ F ↔ ∀ x, emb K ι x ∈ F := by
  rw [localField_le]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩
theorem localField_adjoin : localField K ι = adjoin ℚ_[p] (Set.range (emb K ι)) :=
  eq_of_forall_ge_iff fun _ => by
    rw [localField_le_emb, adjoin_le_iff, Set.range_subset_iff]
    rfl
end Finite
theorem isClosed_localField : IsClosed (localField K ι : Set (Qpbar p)) := by
  have : (localField K ι : Set (Qpbar p)) = ⋂ g ∈ localGal K ι, {x | g x = x} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred, SetLike.mem_coe, mem_localField]
  rw [this]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const_smul g) continuous_id
theorem localField_eq_closure :
    (localField K ι : Set (Qpbar p)) = closure (ι '' qPart K) := by
  refine Set.Subset.antisymm ?_ (closure_minimal (subset_adjoin _ _) (isClosed_localField K ι))
  let S := (qPart K).toSubfield.map ι
  have ha (x : ℚ_[p]) : algebraMap ℚ_[p] (Qpbar p) x ∈ S.topologicalClosure := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (S.isClosed_topologicalClosure.preimage (continuous_algebraMap ..)) fun r => ?_
    exact S.le_topologicalClosure ⟨algebraMap ℚ qbar r, (qPart K).algebraMap_mem r, by simp⟩
  let T : IntermediateField ℚ_[p] (Qpbar p) :=
    { S.topologicalClosure with
      algebraMap_mem' := ha
      inv_mem' := fun _ hx => S.topologicalClosure.inv_mem hx }
  change localField K ι ≤ T
  exact adjoin_le_iff.mpr S.le_topologicalClosure
section
variable [NumberField K]
theorem localField_eq_closure_emb :
    (localField K ι : Set (Qpbar p)) = closure (Set.range (emb K ι)) := by
  rw [localField_eq_closure]
  congr 1
  exact Set.ext fun _ =>
    ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩,
      by rintro ⟨x, rfl⟩; exact ⟨_, x.prop, rfl⟩⟩
theorem denseRange_toLocal : DenseRange (toLocal K ι) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  change (x : Qpbar p) ∈ closure (Set.range (emb K ι))
  rw [← localField_eq_closure_emb]
  exact x.prop
variable (p) in
theorem emb_surjective : Function.Surjective (emb K (p := p)) := by
  intro f
  let := (inclQbar K).toRingHom.toAlgebra
  let := f.toAlgebra
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let j : qbar →ₐ[K] Qpbar p := IsAlgClosed.lift
  refine ⟨j.toRingHom, ?_⟩
  apply RingHom.ext
  exact j.commutes
variable [NumberField L]
theorem localGal_sup : localGal (K ⊔ L) ι = localGal K ι ⊓ localGal L ι := by
  simp only [localGal, GK_sup, Subgroup.comap_inf]
theorem localField_sup : localField (K ⊔ L) ι = localField K ι ⊔ localField L ι := by
  rw [← fixedField_localGal, localGal_sup, ← fixingSubgroup_localField, ← fixingSubgroup_localField,
    ← fixingSubgroup_sup, InfiniteGalois.fixedField_fixingSubgroup]
end
public abbrev localResCard (F : IntermediateField ℚ_[p] (Qpbar p)) : ℕ :=
  Nat.card (res F)
public def resCard : ℕ :=
  localResCard (localField K ι)
public def resDeg : ℕ :=
  Nat.log p (resCard K ι)
section Finite
variable [NumberField K]
theorem resCard_eq_pow_finrank :
    resCard K ι = p ^ Module.finrank (res ℚ_[p]) (res (localField K ι)) := by
  rw [resCard, localResCard, Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]
theorem resDeg_eq_finrank :
    resDeg K ι = Module.finrank (res ℚ_[p]) (res (localField K ι)) := by
  rw [resDeg, resCard_eq_pow_finrank, Nat.log_pow (Fact.out : p.Prime).one_lt]
theorem resCard_eq_pow :
    resCard K ι = p ^ resDeg K ι := by rw [resDeg_eq_finrank, resCard_eq_pow_finrank]
theorem resDeg_pos : 0 < resDeg K ι := by
  rw [resDeg_eq_finrank]
  exact Module.finrank_pos
theorem one_lt_resCard : 1 < resCard K ι :=
  Finite.one_lt_card
theorem p_dvd_resCard : p ∣ resCard K ι := by
  rw [resCard_eq_pow]
  exact dvd_pow_self _ (resDeg_pos K ι).ne'
variable {K L} [NumberField L]
theorem resDeg_dvd (h : K ≤ L) : resDeg K ι ∣ resDeg L ι := by
  let := inclusionAlgebra (localField_monotone ι h)
  rw [resDeg_eq_finrank, resDeg_eq_finrank]
  exact ⟨_, (Module.finrank_mul_finrank _ (res (localField K ι)) _).symm⟩
theorem resCard_eq_pow_div (h : K ≤ L) :
    resCard L ι = resCard K ι ^ (resDeg L ι / resDeg K ι) := by
  rw [resCard_eq_pow, resCard_eq_pow, ← pow_mul,
    Nat.mul_div_cancel' (resDeg_dvd ι h)]
end Finite
theorem card_res_congr {F L : Type*} [NormedField F] [NormedField L]
    [IsUltrametricDist F] [IsUltrametricDist L]
    (e : F ≃+* L) (he : Isometry e) :
    Nat.card (res F) = Nat.card (res L) := by
  let f := mapRes e.toRingHom he
  refine Nat.card_congr (Equiv.ofBijective f ⟨f.injective, fun x => ?_⟩)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  have h : ‖e.symm x‖ ≤ 1 := by
    rw [← he.norm_map_of_map_zero (map_zero e), e.apply_symm_apply]
    exact x.prop
  exact ⟨IsLocalRing.residue _ ⟨e.symm x, h⟩,
    congrArg (IsLocalRing.residue _) (show mapInt e.toRingHom he _ = x from
      Subtype.ext (e.apply_symm_apply x))⟩
@[simp]
theorem resCard_bot : resCard ⊥ ι = p := by
  rw [resCard, localField_bot]
  let e := botEquiv ℚ_[p] (Qpbar p)
  exact (card_res_congr e.toRingEquiv (isometry_algHom e.toAlgHom)).trans (card_res_qp p)
@[simp]
theorem resDeg_bot : resDeg ⊥ ι = 1 := by
  rw [resDeg, resCard_bot]
  simpa only [pow_one] using Nat.log_pow (Fact.out : p.Prime).one_lt 1
public def IsGeoFrobAt (g : GQp p) : Prop :=
  g ∈ localGal K ι ∧ IsGeoFrob g (resCard K ι)
public def IsGeoFrobK (σ : GK K) : Prop :=
  ∃ g, IsGeoFrobAt K ι g ∧ resQ ι g = (σ : GQ)
theorem isGeoFrobK_iff {σ : GK K} :
    IsGeoFrobK K ι σ ↔
      ∃ g : localGal K ι, IsGeoFrob (g : GQp p) (resCard K ι) ∧ resK K ι g = σ := by
  constructor
  · rintro ⟨g, ⟨hm, hg⟩, he⟩
    exact ⟨⟨g, hm⟩, hg, Subtype.ext he⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, ⟨g.prop, hg⟩, rfl⟩
@[simp]
theorem isGeoFrobAt_bot {g : GQp p} :
    IsGeoFrobAt ⊥ ι g ↔ IsGeoFrob g p := by simp [IsGeoFrobAt]
theorem isClosed_isGeoFrobAt : IsClosed {g | IsGeoFrobAt K ι g} :=
  (isClosed_localGal K ι).inter (isClosed_setOf_isGeoFrob ..)
theorem isClosed_isGeoFrobK : IsClosed {σ | IsGeoFrobK K ι σ} :=
  ((isClosed_isGeoFrobAt K ι).isCompact.image (continuous_resQ ι)).isClosed.preimage
    continuous_subtype_val
public def SamePlace (ι' : qbar →+* Qpbar p) : Prop :=
  ∀ x : qbar, (x : ℂ) ∈ K → ‖ι x‖ = ‖ι' x‖
theorem SamePlace.refl : SamePlace K ι ι := fun _ _ => rfl
theorem samePlace_iff [NumberField K] (ι' : qbar →+* Qpbar p) :
    SamePlace K ι ι' ↔ ∀ x, ‖emb K ι x‖ = ‖emb K ι' x‖ :=
  ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩
variable {K L ι} {ι' ι'' : qbar →+* Qpbar p}
theorem SamePlace.symm (h : SamePlace K ι ι') :
    SamePlace K ι' ι := fun x hx => (h x hx).symm
theorem SamePlace.trans (h : SamePlace K ι ι') (h' : SamePlace K ι' ι'') :
    SamePlace K ι ι'' := fun x hx => (h x hx).trans (h' x hx)
public instance : Trans (SamePlace K (p := p)) (SamePlace K) (SamePlace K) :=
  ⟨SamePlace.trans⟩
theorem SamePlace.of_le (h : SamePlace K ι ι') (hle : L ≤ K) :
    SamePlace L ι ι' := fun x hx => h x (hle hx)
scoped instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
public class FrobeniusDensity : Prop where
  dense (K : IntermediateField ℚ ℂ) [NumberField K]
    (P : Nat.Primes → Prop) (h : ∀ᶠ p in cofinite, P p) :
    Dense {σ : GK K | ∃ p, P p ∧ ∃ (ι : qbar →+* Qpbar p),
      localField K ι = ⊥ ∧ IsGeoFrobK K ι σ}
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD 126: OAI.NumberTheory.Transcendence.Arith.Geometry.Hermite ===
section
namespace OAI.NumberTheory.Transcendence.Arith
open Local Polynomial
public def hermiteBound (b d : ℕ) : ℕ :=
  ((b + d + 4).factorial) ^ ((d + 4)^4)
public class Hermite : Prop where
  bounded (b d : ℕ) (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) (hidx : H.index ≤ d)
      (hun : ∀ (p : Nat.Primes), b < p.val → ∀ (ι : qbar →+* Qpbar p),
        ∀ g ∈ inertia p, resQ ι g ∈ H) :
      ∃ (f : Polynomial ℤ) (x : qbar), f.Monic ∧ f.natDegree ≤ d ∧
        (∀ i, (f.coeff i).natAbs ≤ hermiteBound b d) ∧ aeval x f = 0 ∧
        ∀ σ : GQ, σ x = x ↔ σ ∈ H
  finite (K : IntermediateField ℚ ℂ) [NumberField K] (b d : ℕ) :
      {H : Subgroup (GK K) | IsOpen (H : Set (GK K)) ∧ H.index ≤ d ∧
        ∀ (p : Nat.Primes), b < p.val → ∀ (ι : qbar →+* Qpbar p),
          ∀ (g : localGal K ι), g.val ∈ inertia p → resK K ι g ∈ H}.Finite
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD 127: OAI.NumberTheory.Transcendence.Arith.Local.Adic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Filter IsLocalRing
open scoped Topology
section Adic
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {I : Ideal (integers K)} {x : integers K}
theorem coe_span_eq_closedBall (x : integers K) :
    (Ideal.span {x} : Set (integers K)) = Metric.closedBall 0 ‖x‖ := by
  ext y
  rw [SetLike.mem_coe, mem_span_iff_norm_le, Metric.mem_closedBall, dist_zero_right]
theorem isOpen_ideal (hI : I ≠ ⊥) : IsOpen (I : Set (integers K)) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine I.toAddSubgroup.isOpen_of_mem_nhds
    (mem_of_superset (Metric.closedBall_mem_nhds 0 (norm_pos_iff.mpr hx0)) ?_)
  rw [← coe_span_eq_closedBall]
  exact (Ideal.span_singleton_le_iff_mem ..).mpr hx
theorem isClosed_ideal (I : Ideal (integers K)) : IsClosed (I : Set (integers K)) := by
  obtain rfl | h := eq_or_ne I ⊥
  · exact isClosed_singleton
  · exact I.toAddSubgroup.isClosed_of_isOpen (isOpen_ideal h)
theorem isAdic_of_le_span (hI : I ≠ ⊥) (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdic I := by
  refine isAdic_iff.mpr ⟨fun n => isOpen_ideal (pow_ne_zero n hI), fun s hs => ?_⟩
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hx
  refine ⟨n, Set.Subset.trans (Ideal.pow_right_mono h n) ?_⟩
  rw [Ideal.span_singleton_pow, coe_span_eq_closedBall, norm_pow]
  exact (Metric.closedBall_subset_closedBall hn.le).trans hs
theorem isAdic_span (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    IsAdic (Ideal.span {x}) :=
  isAdic_of_le_span (by simpa using hx0) hx le_rfl
theorem isAdic_maximalIdeal [IsDiscreteValuationRing (integers K)] :
    IsAdic (maximalIdeal (integers K)) := by
  obtain ⟨x, hx⟩ := (inferInstance : (maximalIdeal (integers K)).IsPrincipal).principal
  exact isAdic_of_le_span (IsDiscreteValuationRing.not_a_field _)
    (mem_maximalIdeal_iff_norm.mp ((Ideal.span_singleton_le_iff_mem ..).mp hx.ge)) hx.le
variable [CompleteSpace K]
theorem isAdicComplete_of_le_span (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdicComplete I (integers K) := by
  obtain rfl | hI := eq_or_ne I ⊥
  · infer_instance
  · exact (isAdic_of_le_span hI hx h).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
theorem isAdicComplete_span (hx : ‖x‖ < 1) :
    IsAdicComplete (Ideal.span {x}) (integers K) :=
  isAdicComplete_of_le_span hx le_rfl
public instance [IsDiscreteValuationRing (integers K)] :
    IsAdicComplete (maximalIdeal (integers K)) (integers K) :=
  isAdic_maximalIdeal.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
theorem henselianRing (hI : I ≠ ⊤) : HenselianRing (integers K) I := by
  have him := le_maximalIdeal hI
  have hj : I ≤ Ideal.jacobson ⊥ := him.trans (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  refine ⟨hj, fun f hf a ha hu => ?_⟩
  have : IsAdicComplete (Ideal.span {f.eval a}) (integers K) :=
    isAdicComplete_span (mem_maximalIdeal_iff_norm.mp (him ha))
  have hl := isLocalHom_of_le_jacobson_bot I hj
  obtain ⟨x, hx, hx'⟩ := HenselianRing.is_henselian f hf a
    (Ideal.mem_span_singleton_self _) ((IsUnit.of_map (Ideal.Quotient.mk I) _ hu).map _)
  exact ⟨x, hx, ((Ideal.span_singleton_le_iff_mem ..).mpr ha) hx'⟩
public instance : HenselianLocalRing (integers K) where
  is_henselian f hf a ha hu :=
    have := henselianRing (I := maximalIdeal (integers K)) (maximalIdeal.isMaximal _).ne_top
    HenselianRing.is_henselian f hf a ha (hu.map _)
end Adic
variable (p : ℕ) [Fact p.Prime]
section Padic
variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
theorem isAdic_p :
    IsAdic (Ideal.span {(p : integers K)}) :=
  have hp := (Fact.out : p.Prime).pos
  isAdic_span (norm_ne_zero_iff.mp (by rw [norm_p_integers]; positivity))
    (norm_p_integers_lt_one p K)
public instance : IsHausdorff (Ideal.span {(p : integers K)}) (integers K) :=
  (isAdic_p p K).isHausdorff_iff.mpr inferInstance
public instance : IsHausdorff (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsHausdorff.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance
variable [CompleteSpace K]
public instance : IsAdicComplete (Ideal.span {(p : integers K)}) (integers K) :=
  isAdicComplete_span (norm_p_integers_lt_one p K)
public instance : IsAdicComplete (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsAdicComplete.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance
public instance : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) (integers K) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance
end Padic
section Integral
variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
open Polynomial
theorem isIntegral_iff_norm_le {x : L} (hx : IsAlgebraic K x) :
    IsIntegral (integers K) x ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => valuation_integers.mem_of_integral (h.tower_top), fun h => ?_⟩
  have hm := minpoly.monic hx.isIntegral
  rw [norm_eq_spectralNorm hx, spectralNorm, spectralValue_le_one_iff hm] at h
  have hl : minpoly K x ∈ lifts (algebraMap (integers K) K) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_, h i⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  exact ⟨f, hfm, by rw [← aeval_def, ← aeval_map_algebraMap K, hf, minpoly.aeval]⟩
public instance [Algebra.IsAlgebraic K L] :
    IsIntegralClosure (integers L) (integers K) L where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_iff_norm_le (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩
scoped instance [Algebra.IsAlgebraic K L] :
    Algebra.IsIntegral (integers K) (integers L) :=
  IsIntegralClosure.isIntegral_algebra _ L
scoped instance [IsNoetherianRing (integers K)] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] :
    Module.Finite (integers K) (integers L) :=
  IsIntegralClosure.finite _ K L _
end Integral
section Padic
variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
scoped instance [Algebra.IsAlgebraic ℚ_[p] K] :
    Algebra.IsIntegral ℤ_[p] (integers K) :=
  (inferInstance : Algebra.IsIntegral (integers ℚ_[p]) (integers K))
scoped instance [FiniteDimensional ℚ_[p] K] :
    Module.Finite ℤ_[p] (integers K) :=
  (inferInstance : Module.Finite (integers ℚ_[p]) (integers K))
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
theorem isIntegral_zp_iff {x : K} (hx : IsAlgebraic ℚ_[p] x) :
    IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  rw [← isIntegral_iff_norm_le hx]
  unfold IsIntegral
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] K]
  rfl
public instance [Algebra.IsAlgebraic ℚ_[p] K] :
    IsIntegralClosure (integers K) ℤ_[p] K where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_zp_iff _ _ (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩
end Padic
section Orthogonal
variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  {ι : Type*} {x : ι → integers L}
  (hx : LinearIndependent (res K) (fun i => residue _ (x i)))
include hx
theorem le_norm_sum_of_res (s : Finset ι) (a : ι → K) (i : ι) (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j • (x j : L)‖ := by
  classical
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => ‖a j‖) ⟨i, hi⟩
  apply (hmax i hi).trans
  by_contra! h
  have hpos := (norm_nonneg _).trans_lt h
  let b (j : ι) : integers K :=
    if h : j ∈ s then ⟨(a k)⁻¹ * a j, by
      rw [mem_integers, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax _ h⟩ else 0
  have hb j (hj : j ∈ s) : (b j : K) = (a k)⁻¹ * a j := by simp [b, hj]
  have hz : residue _ (∑ j ∈ s, b j • x j) = 0 := by
    have eq : algebraMap (integers L) L (∑ j ∈ s, b j • x j) =
        (a k)⁻¹ • (∑ j ∈ s, a j • (x j : L)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_smul, ← hb j hj]; rfl
    apply residue_eq_zero_iff_norm.mpr
    change ‖algebraMap (integers L) L _‖ < 1
    rwa [eq, norm_smul, norm_inv, inv_mul_lt_iff₀ hpos, mul_one]
  have hz' : (∑ j ∈ s, residue _ (b j) • residue _ (x j)) = 0 := by
    simp only [Algebra.smul_def, ResidueField.algebraMap_residue, ← map_mul, ← map_sum]
    simpa only [Algebra.smul_def] using hz
  have hb1 : b k = 1 := Subtype.ext <| (hb k hk).trans <| inv_mul_cancel₀ (norm_pos_iff.mp hpos)
  have := linearIndependent_iff'.mp hx s (fun j => residue _ (b j)) hz' k hk
  rw [hb1, map_one] at this
  exact one_ne_zero this
theorem linearIndependent_of_res :
    LinearIndependent K (fun i => (x i : L)) := by
  refine linearIndependent_iff'.mpr fun s a h i hi => ?_
  have := le_norm_sum_of_res hx s a i hi
  simpa [h] using this
variable [FiniteDimensional K L]
theorem exists_sum_int_of_res [Fintype ι] (he : Fintype.card ι = Module.finrank K L)
    (y : integers L) :
    ∃ c : ι → integers K, ∑ i, c i • x i = y ∧ ∀ i, ‖c i‖ ≤ ‖y‖ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (he.symm ▸ Module.finrank_pos)
  obtain ⟨a, ha⟩ : ∃ a : ι → K, ∑ i, a i • (x i : L) = (y : L) := by
    rw [← Submodule.mem_span_range_iff_exists_fun,
      (linearIndependent_of_res hx).span_eq_top_of_card_eq_finrank he]
    trivial
  have hn i : ‖a i‖ ≤ ‖y‖ :=
    (le_norm_sum_of_res hx _ a i (Finset.mem_univ i)).trans (by rw [ha]; exact le_rfl)
  refine ⟨fun i => ⟨a i, (hn i).trans (norm_le_one y)⟩, ?_, hn⟩
  apply Subtype.ext
  change algebraMap (integers L) L _ = _
  rw [map_sum]
  exact ha
omit hx
variable (K L)
omit [FiniteDimensional K L] in
private theorem exists_lifted_basis :
    ∃ x : Module.Free.ChooseBasisIndex (res K) (res L) → integers L,
      LinearIndependent (res K) (fun i => residue _ (x i)) := by
  choose x hx using fun i => residue_surjective (Module.Free.chooseBasis (res K) (res L) i)
  exact ⟨x, by simpa only [hx] using (Module.Free.chooseBasis (res K) (res L)).linearIndependent⟩
scoped instance : FiniteDimensional (res K) (res L) := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  have := (linearIndependent_of_res hx).finite
  exact Module.Finite.of_basis (Module.Free.chooseBasis (res K) (res L))
theorem finrank_res_le : Module.finrank (res K) (res L) ≤ Module.finrank K L := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))]
  exact (linearIndependent_of_res hx).fintype_card_le_finrank
theorem map_maximalIdeal_of_finrank_res_eq
    (he : Module.finrank (res K) (res L) = Module.finrank K L) :
    (maximalIdeal (integers K)).map (algebraMap (integers K) (integers L)) =
      maximalIdeal (integers L) := by
  apply le_antisymm
  · exact map_maximalIdeal_le _
  · obtain ⟨x, hx⟩ := exists_lifted_basis K L
    rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))] at he
    intro y hy
    obtain ⟨c, hc, hn⟩ := exists_sum_int_of_res hx he y
    rw [← hc]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_maximalIdeal_iff_norm.mpr
      ((hn i).trans_lt (mem_maximalIdeal_iff_norm.mp hy))))
end Orthogonal
section Residue
variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]
open IntermediateField
scoped instance (priority := 100) [NormedAlgebra K L] [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic (res K) (res L) := by
  constructor
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  let E := adjoin K {(x : L)}
  have : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (x : L)).isIntegral
  let y : integers E := ⟨⟨x, mem_adjoin_simple_self K (x : L)⟩, x.prop⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := res K) (residue _ y)).algHom
    (IsScalarTower.toAlgHom _ _ (res L))
open Polynomial
theorem splits_of_monic [IsAlgClosed K] {f : Polynomial (integers K)} (hf : f.Monic) :
    f.Splits := by
  let σ := algebraMap (integers K) K
  refine Splits.of_splits_map_of_injective (i := σ) Subtype.val_injective
    (IsAlgClosed.splits _) (fun x hx => ?_)
  have hx' : IsIntegral (integers K) x :=
    ⟨f, hf, (eval_map _ _).symm.trans ((mem_roots (hf.map σ).ne_zero).mp hx)⟩
  exact ⟨⟨x, valuation_integers.mem_of_integral hx'⟩, rfl⟩
public instance [IsAlgClosed K] : IsAlgClosed (res K) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hi => ?_
  have hs : f.Splits := by
    obtain ⟨g, rfl, -, hg⟩ := lifts_and_natDegree_eq_and_monic
      (map_surjective _ residue_surjective f) hf
    exact (splits_of_monic hg).map _
  exact hs.exists_eval_eq_zero hi.degree_pos.ne'
theorem exists_lift_of_monic [IsAlgClosed K] {f : Polynomial (integers K)}
    (hf : f.Monic) (x : integers K) (hx : f.eval x ∈ maximalIdeal _) :
    ∃ y, f.eval y = 0 ∧ y - x ∈ maximalIdeal _ := by
  have hr : residue _ x ∈ (f.map (residue _)).roots := by
    rwa [mem_roots (hf.map _).ne_zero, Polynomial.IsRoot, eval_map_apply,
      IsLocalRing.residue_eq_zero_iff]
  rw [(splits_of_monic hf).roots_map_of_ne_zero (hf.map _).ne_zero,
    Multiset.mem_map] at hr
  obtain ⟨y, hy, e⟩ := hr
  exact ⟨y, (mem_roots hf.ne_zero).mp hy,
    (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, e, sub_self])⟩
public instance (priority := 100) [IsAlgClosed K] : HenselianLocalRing (integers K) where
  is_henselian _ hf x hx _ := exists_lift_of_monic hf x hx
lemma approximation {f : K →+* L} (hf : Isometry f) (hd : DenseRange f)
    (x : integers L) {ε : ℝ} (hε : 0 < ε) : ∃ y, ‖x - mapInt f hf y‖ < ε := by
  obtain ⟨y, hy⟩ := hd.exists_dist_lt (x : L) (lt_min hε zero_lt_one)
  have hy' : y ∈ integers K := by
    rw [mem_integers, ← hf.norm_map_of_map_zero (map_zero f)]
    rw [← dist_zero_left]
    apply (IsUltrametricDist.dist_triangle_max _ (x : L) _).trans
    rw [dist_zero_left]
    exact max_le x.prop (lt_min_iff.mp hy).2.le
  exact ⟨⟨y, hy'⟩, (by rw [← dist_eq_norm]; exact (lt_min_iff.mp hy).1)⟩
lemma denseRange_mapInt {f : K →+* L} (hf : Isometry f) (hd : DenseRange f) :
    DenseRange (mapInt f hf) := by
  simpa only [Metric.denseRange_iff, dist_eq_norm] using approximation hf hd
lemma surjective_mapRes {f : K →+* L} (hf : Isometry f) (hd : DenseRange f) :
    Function.Surjective (mapRes f hf) := by
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  obtain ⟨y, hy⟩ := approximation hf hd x zero_lt_one
  exact ⟨residue _ y, (residue_eq_iff_norm.mpr hy).symm⟩
variable [NormedAlgebra K L]
lemma surjective_algebraMap_res (hd : DenseRange (algebraMap K L)) :
    Function.Surjective (algebraMap (res K) (res L)) := by
  rw [← mapRes_algebraMap]
  exact surjective_mapRes _ hd
lemma denseRange_algebraMap_int (hd : DenseRange (algebraMap K L)) :
    DenseRange (algebraMap (integers K) (integers L)) :=
  denseRange_mapInt (algebraMap_isometry K L) hd
omit [IsUltrametricDist K] in
lemma exists_norm_eq (hd : DenseRange (algebraMap K L)) (x : L) :
    ∃ y : K, ‖y‖ = ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (norm_pos_iff.mpr hx)
  exact ⟨y, by
    rw [← dist_zero_left x] at hy ⊢
    rw [← norm_algebraMap' L, ← dist_zero_left,
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hy.ne', max_eq_left hy.le]⟩
end Residue
section Discrete
open IsDiscreteValuationRing
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
theorem dvr_of_maximalIdeal {π : integers K}
    (hπ : π ≠ 0) (hm : maximalIdeal (integers K) = Ideal.span {π}) :
    IsDiscreteValuationRing (integers K) := by
  refine ofHasUnitMulPowIrreducibleFactorization
    ⟨π, irreducible_of_span_eq_maximalIdeal _ hπ hm, fun {x} hx => ?_⟩
  have hlt : ‖π‖ < 1 := mem_maximalIdeal_iff_norm.mp (hm.symm ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) hlt
  have hf : FiniteMultiplicity π x := by
    refine ⟨n, fun h => ?_⟩
    have hd := dvd_trans (pow_dvd_pow π (Nat.le_succ n)) h
    rw [dvd_iff_norm_le, norm_pow] at hd
    exact hn.not_ge hd
  obtain ⟨c, hc, hnd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit c := by
    rwa [← notMem_maximalIdeal, hm, Ideal.mem_span_singleton]
  exact ⟨_, hu.unit, hc.symm⟩
theorem exists_norm_zpow [IsDiscreteValuationRing (integers K)] {π : integers K}
    (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hπ hx
  refine ⟨n, ?_⟩
  change ‖(↑(u : integers K) : K) * (π : K) ^ n‖ = _
  rw [norm_mul, norm_coe_unit, one_mul, norm_zpow]
  rfl
end Discrete
public def UnramNorm (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n
section UnramNorm
variable {p} {K L : Type*} [NormedField K] [NormedField L]
omit [Fact p.Prime] in
theorem UnramNorm.of_extension [NormedAlgebra K L] (h : UnramNorm p L) :
    UnramNorm p K := by
  intro x hx
  rw [← norm_algebraMap' L]
  exact h _ ((map_ne_zero _).mpr hx)
omit [Fact p.Prime] in
theorem UnramNorm.of_dense [NormedAlgebra K L] [IsUltrametricDist L]
    (h : UnramNorm p K) (hd : DenseRange (algebraMap K L)) :
    UnramNorm p L := by
  intro x hx
  obtain ⟨y, hy⟩ := exists_norm_eq hd x
  rw [← hy]
  exact h y (norm_ne_zero_iff.mp (hy.trans_ne (norm_ne_zero_iff.mpr hx)))
variable [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (p K) in
theorem p_int_ne_zero : (p : integers K) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_p_integers]
  have := (Fact.out : p.Prime).pos
  positivity
theorem unramNorm_iff_maximalIdeal :
    UnramNorm p K ↔ maximalIdeal (integers K) = Ideal.span {(p : integers K)} := by
  constructor
  · intro h
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem ..).mpr (p_mem_maximalIdeal p K))
    intro x hx
    rw [mem_span_iff_norm_le, norm_p_integers]
    by_cases hx' : (x : K) = 0
    · change ‖(x : K)‖ ≤ _
      rw [hx', norm_zero]
      positivity
    obtain ⟨n, hn : ‖x‖ = _⟩ := h x hx'
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [mem_maximalIdeal_iff_norm, hn, ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp] at hx
    rw [hn, ← zpow_neg_one, zpow_le_zpow_iff_right₀ hp]
    omega
  · intro hm x hx
    have := dvr_of_maximalIdeal (p_int_ne_zero p K) hm
    obtain ⟨n, hn⟩ := exists_norm_zpow
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ..).mpr hm) hx
    exact ⟨-n, by rw [hn, norm_p_integers, zpow_neg, inv_zpow]⟩
theorem UnramNorm.maximalIdeal_eq (h : UnramNorm p K) :
    maximalIdeal (integers K) = Ideal.span {(p : integers K)} :=
  unramNorm_iff_maximalIdeal.mp h
theorem UnramNorm.dvr (h : UnramNorm p K) :
    IsDiscreteValuationRing (integers K) :=
  dvr_of_maximalIdeal (p_int_ne_zero p K) h.maximalIdeal_eq
variable (p) in
theorem unramNorm_qp : UnramNorm p ℚ_[p] :=
  unramNorm_iff_maximalIdeal.mpr (PadicInt.maximalIdeal_eq_span_p ..)
theorem unramNorm_of_finrank_res [FiniteDimensional ℚ_[p] K]
    (he : Module.finrank (res ℚ_[p]) (res K) = Module.finrank ℚ_[p] K) :
    UnramNorm p K := by
  rw [unramNorm_iff_maximalIdeal, ← map_maximalIdeal_of_finrank_res_eq _ _ he,
    (unramNorm_qp p).maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast]
end UnramNorm
section Hensel
variable {R : Type*} [CommRing R] [IsLocalRing R]
open Polynomial
lemma eq_of_simple {f : R[X]} {x y : R} (hx : f.eval x = 0) (hy : f.eval y = 0)
    (he : residue _ x = residue _ y) (hu : IsUnit (f.derivative.eval x)) : x = y :=
  eq_of_eval_eq_zero_of_not_isUnit_sub hx hy
    ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, he, sub_self])) hu
lemma root_of_unity_ext {n : ℕ} (hn : IsUnit (n : R)) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (he : residue _ x = residue _ y) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  exact eq_of_simple (f := X ^ n - 1) (by simp [hx]) (by simp [hy]) he (by
    simpa [derivative_X_pow] using hn.mul (hu.pow (n - 1)))
end Hensel
section Lift
variable {R : Type*} [CommRing R] [HenselianLocalRing R]
open Polynomial
lemma exists_simple_lift {f : R[X]} (hf : f.Monic) (x : ResidueField R)
    (hx : aeval x f = 0) (hu : aeval x f.derivative ≠ 0) :
    ∃ y : R, f.eval y = 0 ∧ residue _ y = x :=
  ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp
    (inferInstance : HenselianLocalRing R) f hf x hx hu
lemma exists_root_of_unity_lift {n : ℕ} (hn : IsUnit (n : R)) (x : ResidueField R)
    (hx : x ^ n = 1) :
    ∃ y : R, y ^ n = 1 ∧ residue _ y = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  have h := exists_simple_lift (R := R) (monic_X_pow_sub_C 1 hn0) x (by simp [hx])
    (by simpa [derivative_X_pow] using
      ((hn.map (residue R)).mul (hu.pow (n - 1))).ne_zero)
  simpa [sub_eq_zero] using h
end Lift
section Padic
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (K) in
lemma isUnit_natCast (n : ℕ) : IsUnit (n : integers K) ↔ ¬ p ∣ n := by
  have := charP_res p K
  rw [← notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero_iff _ p]
variable {p}
omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] in
lemma norm_one_of_pow_one {x : K} {n : ℕ} (hx : x ^ n = 1) (hn : n ≠ 0) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).mp (by rw [← norm_pow, hx, norm_one])
lemma eq_of_pow_eq_one {n : ℕ} (hn : ¬ p ∣ n) {x y : K}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (h : ‖x - y‖ < 1) : x = y := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  let a : integers K := ⟨x, (norm_one_of_pow_one hx n0).le⟩
  let b : integers K := ⟨y, (norm_one_of_pow_one hy n0).le⟩
  have : a = b := root_of_unity_ext ((isUnit_natCast p K n).mpr hn)
    (Subtype.ext hx) (Subtype.ext hy) (residue_eq_iff_norm.mpr h)
  exact congrArg Subtype.val this
variable (p)
lemma exists_pow_eq_one_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] {x : res K}
    (hx : x ≠ 0) :
    ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1 := by
  let E := IntermediateField.adjoin (res ℚ_[p]) {x}
  have : FiniteDimensional (res ℚ_[p]) E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite E := Module.finite_of_finite (res ℚ_[p])
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hp : p ∣ Nat.card E := by
    rw [Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  refine ⟨Nat.card E - 1, fun hd => ?_, ?_⟩
  · have := Nat.dvd_sub hp hd
    rw [Nat.sub_sub_self Nat.card_pos] at this
    exact (Fact.out : p.Prime).not_dvd_one this
  · let := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one y hy)
lemma exists_teich_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] [HenselianLocalRing (integers K)]
    {x : res K} (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : integers K), ¬ p ∣ n ∧ y ^ n = 1 ∧ residue _ y = x := by
  obtain ⟨n, hn, he⟩ := exists_pow_eq_one_res p hx
  obtain ⟨y, hy⟩ := exists_root_of_unity_lift ((isUnit_natCast p K n).mpr hn) x he
  exact ⟨n, y, hn, hy⟩
public instance : Algebra.IsAlgebraic (res ℚ_[p]) (res ℂ_[p]) := by
  constructor
  intro x
  obtain ⟨y, rfl⟩ := surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
    UniformSpace.Completion.denseRange_coe x
  exact (Algebra.IsAlgebraic.isAlgebraic y).algHom
    (IsScalarTower.toAlgHom (res ℚ_[p]) (res (Qpbar p)) (res ℂ_[p]))
end Padic
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD 128: OAI.NumberTheory.Transcendence.Arith.Place.Residue ===
section
section
noncomputable section
open NumberField IsLocalRing
namespace OAI.NumberTheory.Transcendence.Arith
open Local
variable {K : Type*} [Field K] [NumberField K]
namespace FinPlace
variable (v : FinPlace K)
public def intHom : 𝓞 K →+* integers v.place.Completion :=
  ((algebraMap K v.place.Completion).comp (algebraMap (𝓞 K) K)).codRestrict _
    (fun x => mem_integers.mpr (by
      rw [RingHom.comp_apply, Place.norm_algebraMap]; exact abv_le_one v x))
@[simp]  lemma coe_intHom (x : 𝓞 K) :
    (v.intHom x : v.place.Completion) = algebraMap K _ (x:K) := rfl
lemma norm_intHom (x : 𝓞 K) : ‖v.intHom x‖ = v.abv (x:K) :=
  v.place.norm_algebraMap x
lemma denseRange_intHom : DenseRange v.intHom :=
  fun y => Metric.mem_closure_iff.mpr fun _ h => by
    obtain ⟨x,hx⟩ := v.approx_integer y y.prop h
    exact ⟨_, ⟨x,rfl⟩, by rw [dist_comm, dist_eq_norm_sub]; exact hx⟩
public def red : 𝓞 K →+* res v.place.Completion :=
  (residue _).comp v.intHom
lemma red_surjective : Function.Surjective v.red := by
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  obtain ⟨z,hz⟩ := v.approx_integer x x.prop zero_lt_one
  exact ⟨z,residue_eq_iff_norm.mpr hz⟩
@[simp]  lemma red_eq_zero (x : 𝓞 K) : v.red x = 0 ↔ x ∈ v.asIdeal := by
  rw [red, RingHom.comp_apply, residue_eq_zero_iff_norm, norm_intHom, abv_lt_one_iff]
lemma ker_red : RingHom.ker v.red = v.asIdeal :=
  Ideal.ext fun _ => red_eq_zero ..
public def residueEquiv : 𝓞 K ⧸ v.asIdeal ≃+* res v.place.Completion :=
  (Ideal.quotEquivOfEq v.ker_red.symm).trans
    (RingHom.quotientKerEquivOfSurjective v.red_surjective)
@[simp]  lemma residueEquiv_mk (x : 𝓞 K) :
    v.residueEquiv (Ideal.Quotient.mk _ x) = v.red x := by
  rw [residueEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
lemma card_res : Nat.card (res v.place.Completion) = v.asIdeal.absNorm :=
  Nat.card_congr v.residueEquiv.toEquiv.symm
end FinPlace
lemma PPlace.card_res {p : ℕ} (v : PPlace K p) :
    Nat.card (res v.place.Completion) = v.val.asIdeal.absNorm :=
  v.val.card_res
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD 129: OAI.NumberTheory.Transcendence.Arith.Local.Place ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField
variable (K L : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime]
section
variable [NumberField K] (ι ι' : qbar →+* Qpbar p)
public def pPlace : PPlace K p := PPlace.ofEmb (emb K ι)
public def finPlace : FinPlace K := (pPlace K ι).val
@[simp]
theorem val_pPlace : (pPlace K ι).val = finPlace K ι := rfl
@[simp]
theorem resPrime_finPlace : ((finPlace K ι).resPrime : ℕ) = p :=
  (pPlace K ι).prop
@[simp]
theorem abv_finPlace (x : K) : (finPlace K ι).abv x = ‖emb K ι x‖ :=
  PPlace.abv_ofHom p (emb K ι) x
variable (p) in
theorem pPlace_surjective : Function.Surjective (pPlace K (p := p)) := by
  intro v
  obtain ⟨ι, h⟩ := emb_surjective _ _ v.embedding
  exact ⟨ι, by rw [pPlace, h, v.ofEmb_embedding]⟩
theorem exists_finPlace (v : FinPlace K) :
    ∃ ι : qbar →+* Qpbar v.resPrime, finPlace K ι = v := by
  obtain ⟨ι, h⟩ := pPlace_surjective K v.resPrime ⟨v, rfl⟩
  exact ⟨ι, congrArg Subtype.val h⟩
theorem pPlace_eq_iff : pPlace K ι = pPlace K ι' ↔ SamePlace K ι ι' := by
  simp only [pPlace, PPlace.ofEmb, PPlace.ofHom_eq_iff, PPlace.abv_ofHom, samePlace_iff]
theorem finPlace_eq_iff : finPlace K ι = finPlace K ι' ↔ SamePlace K ι ι' := by
  rw [← pPlace_eq_iff, Subtype.ext_iff]
  rfl
variable {K L} in
theorem comap_pPlace [NumberField L] (h : K ≤ L) :
    (pPlace L ι).comap (inclusion h).toRingHom = pPlace K ι :=
  PPlace.comap_ofHom _ _
variable {K L} in
theorem comap_finPlace [NumberField L] (h : K ≤ L) :
    (finPlace L ι).comap (inclusion h).toRingHom = finPlace K ι :=
  congrArg Subtype.val (comap_pPlace ι h)
theorem ofHom_toLocal : PPlace.ofHom p (toLocal K ι) = pPlace K ι :=
  (PPlace.ofHom_eq_iff ..).mpr fun x => (abv_finPlace K ι x).symm
public def completionEquiv : (pPlace K ι).place.Completion ≃ₐ[ℚ_[p]] localField K ι :=
  let f := (pPlace K ι).extension _ (ofHom_toLocal K ι)
  AlgEquiv.ofBijective f ⟨f.injective, fun x =>
    (denseRange_toLocal K ι).induction_on x
      (isometry_algHom f).isClosedEmbedding.isClosed_range
      fun _ => ⟨_, PPlace.extension_apply ..⟩⟩
@[simp]
theorem completionEquiv_apply (x : K) :
    completionEquiv K ι (algebraMap K _ x) = toLocal K ι x :=
  PPlace.extension_apply ..
theorem isometry_completionEquiv : Isometry (completionEquiv K ι) :=
  isometry_algHom (completionEquiv K ι).toAlgHom
@[simp]
theorem norm_completionEquiv (x) : ‖completionEquiv K ι x‖ = ‖x‖ :=
  (isometry_completionEquiv K ι).norm_map_of_map_zero (map_zero _) x
theorem finrank_localField : Module.finrank ℚ_[p] (localField K ι) = (finPlace K ι).deg := by
  rw [← (completionEquiv K ι).toLinearEquiv.finrank_eq, PPlace.finrank, val_pPlace]
theorem resCard_eq_absNorm : resCard K ι = (finPlace K ι).asIdeal.absNorm :=
  (card_res_congr (completionEquiv K ι).toRingEquiv (isometry_completionEquiv K ι)).symm.trans
    (pPlace K ι).card_res
theorem resDeg_eq_f : resDeg K ι = (finPlace K ι).f := by
  rw [resDeg, resCard_eq_absNorm, FinPlace.absNorm_eq,
    resPrime_finPlace, Nat.log_pow (Fact.out : p.Prime).one_lt]
theorem finrank_localField_eq : Module.finrank ℚ_[p] (localField K ι) =
    (finPlace K ι).e * resDeg K ι := by
  rw [finrank_localField, resDeg_eq_f]
  rfl
theorem resDeg_le_finrank_localField :
    resDeg K ι ≤ Module.finrank ℚ_[p] (localField K ι) := by
  rw [finrank_localField_eq]
  exact Nat.le_mul_of_pos_left _ (finPlace K ι).e_pos
theorem resDeg_le_finrank : resDeg K ι ≤ Module.finrank ℚ K :=
  (resDeg_le_finrank_localField ..).trans (finrank_localField_le ..)
theorem localField_eq_bot_iff : localField K ι = ⊥ ↔ (finPlace K ι).deg = 1 := by
  rw [← finrank_localField, IntermediateField.finrank_eq_one_iff]
theorem samePlace_iff_orbit_emb :
    SamePlace K ι ι' ↔ ∃ g : GQp p, ∀ x, g (emb K ι x) = emb K ι' x :=
  (pPlace_eq_iff ..).symm.trans (PPlace.ofHom_eq_iff_exists_aut ..)
end
variable {K} {ι ι' : qbar →+* Qpbar p}
theorem SamePlace.exists_post_eq (h : SamePlace K ι ι') :
    ∃ g : GQp p, ∀ x : qbar, (x : ℂ) ∈ K → g (ι x) = ι' x := by
  suffices (Set.univ ∩ ⋂ x : qPart K, {g : GQp p | g (ι x) = ι' x}).Nonempty by
    obtain ⟨g, _, hg⟩ := this
    exact ⟨g, fun x hx => Set.mem_iInter.mp hg ⟨x, hx⟩⟩
  apply isCompact_univ.inter_iInter_nonempty
  · intro x; exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  · intro s
    let S := (fun x : qPart K => ((x : qbar) : ℂ)) '' (s : Set (qPart K))
    have hS : S.Finite := s.finite_toSet.image _
    let L := adjoin ℚ S
    have le : L ≤ K := adjoin_le_iff.mpr <| by rintro _ ⟨x, -, rfl⟩; exact x.prop
    have : Finite S := hS
    have : FiniteDimensional ℚ L := finiteDimensional_adjoin <| by
      rintro _ ⟨x, -, rfl⟩
      exact (mem_algebraicClosure_iff.mp (x : qbar).prop).isIntegral
    have : NumberField L := NumberField.of_module_finite ℚ _
    obtain ⟨g, hg⟩ := (samePlace_iff_orbit_emb L ..).mp (h.of_le le)
    exact ⟨g, trivial, Set.mem_iInter₂.mpr fun x hx =>
      hg ⟨_, subset_adjoin ℚ S ⟨x, hx, rfl⟩⟩⟩
theorem samePlace_pre (ι : qbar →+* Qpbar p) (σ : GK K) :
    SamePlace K ι (ι.comp (σ : GQ).toRingHom) := by
  intro x hx
  change ‖ι x‖ = ‖ι ((σ : GQ) x)‖
  rw [(mem_GK K).mp σ.prop x hx]
theorem samePlace_post (K) (ι : qbar →+* Qpbar p) (g : GQp p) :
    SamePlace K ι (g.toRingHom.comp ι) :=
  fun x _ => (norm_gqp_apply g (ι x)).symm
theorem samePlace_iff_orbit :
    SamePlace K ι ι' ↔ ∃ g : GQp p, ∃ σ : GK K,
      g.toRingHom.comp (ι.comp (σ : GQ).toRingHom) = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    obtain ⟨σ, hσ⟩ := exists_gq_comp (g.toRingHom.comp ι) ι'
    refine ⟨g, ⟨σ, (mem_GK K).mpr fun x hx => ι.injective (g.injective ?_)⟩, hσ⟩
    exact (DFunLike.congr_fun hσ x).trans (hg x hx).symm
  · rintro ⟨g, σ, rfl⟩
    exact (samePlace_pre ι σ).trans (samePlace_post K _ g)
variable (K) (ι : qbar →+* Qpbar p)
theorem mem_range_resQ (σ : GQ) :
    σ ∈ (resQ ι).range ↔ ∀ x : qbar, ‖ι (σ x)‖ = ‖ι x‖ := by
  constructor
  · rintro ⟨g, rfl⟩ x
    rw [resQ_apply, norm_gqp_apply]
  · intro h
    have : SamePlace ⊤ ι (ι.comp σ.toRingHom) := fun x _ => (h x).symm
    obtain ⟨g, hg⟩ := this.exists_post_eq
    exact ⟨g, AlgEquiv.ext fun x => ι.injective ((resQ_apply ..).trans (hg x mem_top))⟩
theorem mem_range_resK (σ : GK K) :
    σ ∈ (resK K ι).range ↔ ∀ x : qbar, ‖ι ((σ : GQ) x)‖ = ‖ι x‖ := by
  rw [← mem_range_resQ]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, (mem_localGal K ι).mpr (hg.symm ▸ σ.prop)⟩, Subtype.ext hg⟩
theorem localField_pre (σ : GK K) :
    localField K (ι.comp (σ : GQ).toRingHom) = localField K ι := by
  apply eq_of_forall_ge_iff
  intro F
  simp only [localField_le]
  apply forall₂_congr
  intro x hx
  change ι ((σ : GQ) x) ∈ F ↔ _
  rw [(mem_GK K).mp σ.prop x hx]
theorem localField_post (g : GQp p) :
    localField K (g.toRingHom.comp ι) = (localField K ι).map g.toAlgHom := by
  refine eq_of_forall_ge_iff fun F => ?_
  rw [map_le_iff_le_comap, localField_le, localField_le]
  rfl
theorem localGal_pre (σ : GK K) :
    localGal K (ι.comp (σ : GQ).toRingHom) = localGal K ι := by
  rw [← fixingSubgroup_localField, localField_pre, fixingSubgroup_localField]
theorem localInertia_pre (σ : GK K) :
    localInertia K (ι.comp (σ : GQ).toRingHom) = localInertia K ι := by
  simp only [localInertia, localGal_pre]
theorem mem_localGal_post (g h : GQp p) :
    h ∈ localGal K (g.toRingHom.comp ι) ↔ g⁻¹ * h * g ∈ localGal K ι := by
  simp only [mem_localGal, resQ_post]
theorem mem_localInertia_post (g h : GQp p) :
    h ∈ localInertia K (g.toRingHom.comp ι) ↔ g⁻¹ * h * g ∈ localInertia K ι := by
  rw [mem_localInertia, mem_localInertia, mem_localGal_post]
  exact and_congr (Subgroup.mem_normalizer_iff''.mp (by rw [Subgroup.normalizer_eq_top]; trivial) h) Iff.rfl
theorem resCard_pre (σ : GK K) :
    resCard K (ι.comp (σ : GQ).toRingHom) = resCard K ι := by
  simp only [resCard, localField_pre]
theorem resCard_post (g : GQp p) : resCard K (g.toRingHom.comp ι) = resCard K ι := by
  simp only [resCard, localField_post]
  let e := (localField K ι).equivMap g.toAlgHom
  exact (card_res_congr e.toRingEquiv (isometry_algHom e.toAlgHom)).symm
theorem isGeoFrobAt_pre (σ : GK K) (g : GQp p) :
    IsGeoFrobAt K (ι.comp (σ : GQ).toRingHom) g ↔ IsGeoFrobAt K ι g := by
  simp only [IsGeoFrobAt, localGal_pre, resCard_pre]
theorem isGeoFrobAt_post (g h : GQp p) :
    IsGeoFrobAt K (g.toRingHom.comp ι) h ↔ IsGeoFrobAt K ι (g⁻¹ * h * g) := by
  simp only [IsGeoFrobAt, mem_localGal_post, resCard_post]
  refine and_congr Iff.rfl ⟨fun hh => ?_, fun hh => ?_⟩
  · simpa only [inv_inv] using hh.conj g⁻¹
  · simpa [← mul_assoc] using hh.conj g
theorem isGeoFrobK_pre (σ τ : GK K) :
    IsGeoFrobK K (ι.comp (σ : GQ).toRingHom) τ ↔
    IsGeoFrobK K ι (σ * τ * σ⁻¹) := by
  simp only [IsGeoFrobK, isGeoFrobAt_pre, resQ_pre]
  refine exists_congr fun g => and_congr Iff.rfl ?_
  rw [← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← mul_assoc]
  rfl
theorem isGeoFrobK_post (g : GQp p) (σ : GK K) :
    IsGeoFrobK K (g.toRingHom.comp ι) σ ↔ IsGeoFrobK K ι σ := by
  simp only [IsGeoFrobK, isGeoFrobAt_post, resQ_post]
  constructor
  · rintro ⟨h, hh⟩; exact ⟨_, hh⟩
  · rintro ⟨h, hh⟩; exact ⟨g * h * g⁻¹, by simpa [← mul_assoc]⟩
variable {K ι}
theorem SamePlace.resCard_eq (h : SamePlace K ι ι') : resCard K ι = resCard K ι' := by
  obtain ⟨_, _, rfl⟩ := samePlace_iff_orbit.mp h
  rw [resCard_post, resCard_pre]
theorem SamePlace.isGeoFrobK (h : SamePlace K ι ι') :
    ∃ σ : GK K, ∀ τ, IsGeoFrobK K ι' τ ↔ IsGeoFrobK K ι (σ * τ * σ⁻¹) := by
  obtain ⟨_, σ, rfl⟩ := samePlace_iff_orbit.mp h
  exact ⟨σ, fun τ => (isGeoFrobK_post ..).trans (isGeoFrobK_pre ..)⟩
theorem denseRange_qbar_cp (f : qbar →+* ℂ_[p]) : DenseRange f := by
  let S := f.fieldRange
  have ha (x : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] x ∈ S.topologicalClosure := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (S.isClosed_topologicalClosure.preimage (continuous_algebraMap ..)) fun r => ?_
    rw [map_ratCast]
    exact S.le_topologicalClosure ⟨r, map_ratCast f r⟩
  let F : IntermediateField ℚ_[p] ℂ_[p] :=
    { S.topologicalClosure with
      algebraMap_mem' := ha
      inv_mem' := fun _ hx => S.topologicalClosure.inv_mem hx }
  have hc : IsClosed (F : Set ℂ_[p]) := S.isClosed_topologicalClosure
  let := (f.codRestrict F (fun x => S.le_topologicalClosure ⟨x, rfl⟩)).toAlgebra
  have : CompleteSpace F := hc.completeSpace_coe
  have : IsAlgClosed F := IsAlgClosed.of_denseRange (K := qbar) (L := F) <| by
    intro x
    rw [closure_subtype, ← Set.range_comp]
    exact x.prop
  intro x
  change x ∈ F
  refine UniformSpace.Completion.denseRange_coe.induction_on x hc fun y => ?_
  let g := IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p]
  change g y ∈ F
  have h : g y ∈ algebraicClosure F ℂ_[p] :=
    mem_algebraicClosure_iff.mpr
      (((Algebra.IsAlgebraic.isAlgebraic y).algHom g).tower_top _)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F ℂ_[p]), mem_bot] at h
  obtain ⟨z, hz⟩ := h
  exact hz ▸ z.prop
variable (K ι)
theorem denseRange_qbar : DenseRange ι := by
  intro x
  rw [UniformSpace.Completion.isDenseInducing_coe.isInducing.closure_eq_preimage_closure_image,
    ← Set.range_comp]
  exact denseRange_qbar_cp ((algebraMap (Qpbar p) ℂ_[p]).comp ι) _
theorem resQ_injective : Function.Injective (resQ ι) := by
  intro g h e
  refine AlgEquiv.ext fun x => (denseRange_qbar ι).induction_on x
    (isClosed_eq (continuous_const_smul g) (continuous_const_smul h)) ?_
  show ∀ x : qbar, g (ι x) = h (ι x)
  intro x; rw [← resQ_apply, ← resQ_apply, e]
theorem resK_injective : Function.Injective (resK K ι) :=
  fun _ _ h => Subtype.ext (resQ_injective ι (congrArg Subtype.val h))
theorem isClosedEmbedding_resQ : Topology.IsClosedEmbedding (resQ ι) :=
  (continuous_resQ ι).isClosedEmbedding (resQ_injective ι)
theorem isClosedEmbedding_resK : Topology.IsClosedEmbedding (resK K ι) :=
  (continuous_resK K ι).isClosedEmbedding (resK_injective K ι)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD 130: OAI.NumberTheory.Transcendence.Arith.Local.Frob ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable (p : ℕ) [Fact p.Prime]
theorem smul_res_algebraMap {F : Type*} [NormedField F]
    [IsUltrametricDist F] [NormedAlgebra F (Qpbar p)] (g : GQp p)
    (h : ∀ x : F, g (algebraMap F (Qpbar p) x) = algebraMap F (Qpbar p) x)
    (x : res F) :
    g • algebraMap (res F) (res (Qpbar p)) x =
      algebraMap (res F) (res (Qpbar p)) x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [ResidueField.algebraMap_residue, ← ResidueField.residue_smul]
  exact congrArg (residue _) (Subtype.ext (h x))
public abbrev ResidueGal := Gal((res (Qpbar p))/(res ℚ_[p]))
public def residueAction : GQp p →* ResidueGal p where
  toFun g :=
    { MulSemiringAction.toRingEquiv _ _ g with
      commutes' := smul_res_algebraMap p g (g.commutes) }
  map_one' := AlgEquiv.ext (fun x => one_smul (GQp p) x)
  map_mul' g h := AlgEquiv.ext (mul_smul g h)
theorem continuous_residueAction : Continuous (residueAction p) :=
  continuous_krull_iff.mpr fun x _ g => eventually_smul_res g x
theorem ker_residueAction : (residueAction p).ker = inertia p := by
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, mem_inertia]
  rfl
scoped instance : T2Space (ResidueGal p) := krullTopology_t2
scoped instance : IsAlgClosure (res ℚ_[p]) (res (Qpbar p)) :=
  ⟨inferInstance, inferInstance⟩
scoped instance : IsGalois (res ℚ_[p]) (res (Qpbar p)) := ⟨⟩
variable {p}
theorem residueAction_apply (g : GQp p) (x : res (Qpbar p)) :
    residueAction p g x = g • x := rfl
variable (F : IntermediateField ℚ_[p] (Qpbar p))
public def residueImage : IntermediateField (res ℚ_[p]) (res (Qpbar p)) :=
  (IsScalarTower.toAlgHom (res ℚ_[p]) (res F) (res (Qpbar p))).fieldRange
theorem mem_residueImage {x : res (Qpbar p)} :
    x ∈ residueImage F ↔ ∃ y, algebraMap (res F) (res (Qpbar p)) y = x :=
  Iff.rfl
public def residueImageEquiv : res F ≃ₐ[res ℚ_[p]] residueImage F :=
  AlgHom.equivFieldRange _
theorem residueImage_eq_fixedField :
    residueImage F = fixedField (F.fixingSubgroup.map (residueAction p)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    refine (mem_fixedField_iff ..).mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact smul_res_algebraMap p g
      (fun z : F => (F.mem_fixingSubgroup_iff g).mp hg z z.prop) y
  · intro x hx
    obtain rfl | h0 := eq_or_ne x 0
    · exact zero_mem _
    obtain ⟨n, y, hn, hy, rfl⟩ := exists_teich_res p h0
    have hF : (y : Qpbar p) ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
      intro g hg
      suffices g • y = y from congrArg Subtype.val this
      apply root_of_unity_ext ((isUnit_natCast p _ n).mpr hn) _ hy
      · rw [ResidueField.residue_smul]
        exact (mem_fixedField_iff ..).mp hx _ ⟨g, hg, rfl⟩
      · rw [← smul_pow', hy, smul_one]
    let z : integers F := ⟨⟨y, hF⟩, y.prop⟩
    exact (mem_residueImage _).mpr ⟨residue _ z, ResidueField.algebraMap_residue ..⟩
theorem map_fixingSubgroup_residueAction :
    F.fixingSubgroup.map (residueAction p) = (residueImage F).fixingSubgroup := by
  rw [residueImage_eq_fixedField]
  exact (InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, ((InfiniteGalois.fixingSubgroup_isClosed F).isCompact.image (continuous_residueAction p)).isClosed⟩).symm
theorem finrank_residueImage :
    Module.finrank (res ℚ_[p]) (residueImage F) =
      Module.finrank (res ℚ_[p]) (res F) :=
  (residueImageEquiv F).symm.toLinearEquiv.finrank_eq
variable (p) in
@[simp]
theorem residueImage_bot :
    residueImage (⊥ : IntermediateField ℚ_[p] (Qpbar p)) = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_residueImage]
  exact le_antisymm
    ((finrank_res_le ..).trans (IntermediateField.finrank_eq_one_iff.mpr rfl).le)
    Module.finrank_pos
variable (p) in
theorem residueAction_surjective : Function.Surjective (residueAction p) := by
  intro σ
  obtain ⟨g, -, hg⟩ : σ ∈ (⊤ : Subgroup (GQp p)).map (residueAction p) := by
    rw [← fixingSubgroup_bot, map_fixingSubgroup_residueAction, residueImage_bot, fixingSubgroup_bot]
    trivial
  exact ⟨g, hg⟩
theorem index_fixingSubgroup_sup_inertia :
    (F.fixingSubgroup ⊔ inertia p).index = Module.finrank (res ℚ_[p]) (res F) := by
  rw [← ker_residueAction, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (residueAction_surjective p),
    map_fixingSubgroup_residueAction, ← finrank_eq_fixingSubgroup_index, finrank_residueImage]
theorem exists_geoFrob_mem_fixingSubgroup [Finite (res F)] :
    ∃ g ∈ F.fixingSubgroup, IsGeoFrob g (localResCard F) := by
  let := Fintype.ofFinite (res F)
  have : Algebra.IsAlgebraic (res F) (res (Qpbar p)) :=
    Algebra.IsAlgebraic.tower_top (K := res ℚ_[p]) _
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (res F) (res (Qpbar p))
  obtain ⟨g, hg, hφ⟩ : φ.symm.restrictScalars (res ℚ_[p]) ∈
      F.fixingSubgroup.map (residueAction p) := by
    rw [map_fixingSubgroup_residueAction, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    exact φ.symm.commutes y
  refine ⟨g, hg, isGeoFrob_iff_res.mpr fun x => ?_⟩
  rw [← residueAction_apply, hφ, localResCard, Nat.card_eq_fintype_card]
  exact φ.apply_symm_apply x
variable (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)
theorem exists_geoFrobAt [NumberField K] : ∃ g, IsGeoFrobAt K ι g := by
  simpa only [IsGeoFrobAt, resCard, fixingSubgroup_localField] using exists_geoFrob_mem_fixingSubgroup (localField K ι)
theorem exists_geoFrobK [NumberField K] : ∃ σ, IsGeoFrobK K ι σ :=
  let ⟨g, hg⟩ := exists_geoFrobAt K ι
  ⟨resK K ι ⟨g, hg.1⟩, g, hg, rfl⟩
variable (p) in
theorem exists_geoFrob : ∃ g : GQp p, IsGeoFrob g p := by
  simpa only [isGeoFrobAt_bot] using exists_geoFrobAt ⊥ (p := p) (Classical.arbitrary _)
open Polynomial in
theorem pow_card_eq_iff {k L : Type*} [Field k] [Field L] [Finite k]
    (f : k →+* L) (x : L) : x ^ Nat.card k = x ↔ ∃ y, f y = x := by
  constructor
  · intro h
    exact splits_X_pow_nat_card_sub_X.mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero _ Finite.one_lt_card)
      (i := f) (by simp [IsRoot, h])
  · rintro ⟨y, rfl⟩
    let := Fintype.ofFinite k
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
theorem pow_card_eq_iff_mem_residueImage [Finite (res F)] (x : res (Qpbar p)) :
    x ^ localResCard F = x ↔ x ∈ residueImage F :=
  pow_card_eq_iff (algebraMap (res F) (res (Qpbar p))) x
variable {K ι}
theorem fixingSubgroup_le_of_geoFrob [Finite (res F)]
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : inertia p ⊓ F.fixingSubgroup ≤ H) {g : GQp p}
    (hg : IsGeoFrob g (localResCard F)) (hF : g ∈ F.fixingSubgroup) (h : g ∈ H) :
    F.fixingSubgroup ≤ H := by
  let J := (H ⊓ F.fixingSubgroup).map (residueAction p)
  have hJ : IsClosed (J : Set (ResidueGal p)) :=
    ((hH.inter (InfiniteGalois.fixingSubgroup_isClosed F)).isCompact.image
      (continuous_residueAction p)).isClosed
  have le : fixedField J ≤ residueImage F := by
    intro x hx
    have hx' : g • x = x :=
      (mem_fixedField_iff ..).mp hx _ ⟨g, ⟨h, hF⟩, rfl⟩
    apply (pow_card_eq_iff_mem_residueImage F _).mp
    simpa only [hx'] using hg.res_eq x
  have le' : F.fixingSubgroup.map (residueAction p) ≤ J := by
    rw [map_fixingSubgroup_residueAction]
    exact (fixingSubgroup_antitone le).trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨_, hJ⟩).le
  intro x hx
  obtain ⟨y, ⟨hy, hyF⟩, he⟩ := le' (Subgroup.mem_map_of_mem _ hx)
  rw [← mul_inv_cancel_left y x]
  refine H.mul_mem hy (hi ⟨?_, F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem hyF) hx⟩)
  change y⁻¹ * x ∈ inertia p
  rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
theorem IsGeoFrobAt.localGal_le [NumberField K] {g : GQp p}
    (hg : IsGeoFrobAt K ι g)
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : localInertia K ι ≤ H) (h : g ∈ H) :
    localGal K ι ≤ H := by
  rw [← fixingSubgroup_localField]
  exact fixingSubgroup_le_of_geoFrob _ H hH (by rwa [fixingSubgroup_localField]) hg.2
    (by rw [fixingSubgroup_localField]; exact hg.1) h
theorem IsGeoFrobAt.factor [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    ∃ y ∈ closure (Set.range fun n : ℕ => g ^ n),
      ∃ i ∈ localInertia K ι, y * i = x := by
  let Z := (Subgroup.zpowers g).topologicalClosure
  let ρ := residueAction p
  have hZ : IsClosed (Z : Set (GQp p)) := Subgroup.isClosed_topologicalClosure _
  have le : localGal K ι ≤ (Z.map ρ).comap ρ := by
    refine hg.localGal_le _ ?_ ?_ ?_
    · exact (hZ.isCompact.image (continuous_residueAction p)).isClosed.preimage
        (continuous_residueAction p)
    · rw [Subgroup.comap_map_eq]
      simp only [ρ, ker_residueAction]
      exact inf_le_left.trans le_sup_right
    · rw [Subgroup.comap_map_eq]
      exact (show Z ≤ Z ⊔ ρ.ker from le_sup_left)
        ((Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers g))
  obtain ⟨y, hy, he⟩ := le hx
  have leZ : Z ≤ localGal K ι := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr hg.1) (isClosed_localGal K ι)
  refine ⟨y, ?_, y⁻¹ * x, (mem_localInertia K ι).mpr ⟨?_, mul_mem (inv_mem (leZ hy)) hx⟩, by simp⟩
  · rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe]
    exact hy
  · rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
theorem IsGeoFrobAt.mem_closure [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    x ∈ closure {h | ∃ n : ℕ, ∃ i ∈ localInertia K ι, g ^ n * i = h} := by
  obtain ⟨_, hy, i, hi, rfl⟩ := hg.factor hx
  refine Set.MapsTo.closure (f := (· * i)) ?_ (by fun_prop) hy
  rintro _ ⟨n, rfl⟩; exact ⟨n, i, hi, rfl⟩
theorem unram_factor_dense {g : GQp p} (hg : IsGeoFrob g p) :
    Dense {h | ∃ n : ℕ, ∃ i ∈ inertia p, g ^ n * i = h} := by
  intro x
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [localInertia, localGal_bot, inf_top_eq] using
    this.mem_closure (x := x) (by simp)
theorem dense_localGal {g : localGal K ι} [NumberField K]
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    Dense {h : localGal K ι | ∃ n : ℕ, ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ g ^ n * i = h} := by
  intro x
  rw [closure_subtype]
  have hg' : IsGeoFrobAt K ι g := ⟨g.prop, hg⟩
  refine closure_mono ?_ (hg'.mem_closure x.prop)
  rintro _ ⟨n, i, hi, rfl⟩
  exact ⟨_, ⟨n, ⟨i, hi.2⟩, hi.1, rfl⟩, rfl⟩
theorem IsGeoFrobK.range_le [NumberField K] {σ : GK K}
    (hσ : IsGeoFrobK K ι σ)
    (H : Subgroup (GK K)) (hH : IsClosed (H : Set (GK K)))
    (hi : ∀ i : localGal K ι, (i : GQp p) ∈ inertia p → resK K ι i ∈ H) (h : σ ∈ H) :
    (resK K ι).range ≤ H := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rintro _ ⟨x, rfl⟩
  refine closure_minimal ?_ (hH.preimage (continuous_resK K ι)) (dense_localGal hg x)
  rintro _ ⟨n, i, hi', rfl⟩
  change resK K ι (_ * _) ∈ H
  rw [map_mul, map_pow]
  exact H.mul_mem (H.pow_mem h _) (hi i hi')
theorem IsGeoFrobAt.iff {g h : GQp p} (hg : IsGeoFrobAt K ι g) :
    IsGeoFrobAt K ι h ↔ g⁻¹ * h ∈ localInertia K ι := by
  rw [mem_localInertia]
  constructor
  · intro hh
    exact ⟨hg.2.inv_mul_mem_inertia hh.2, mul_mem (inv_mem hg.1) hh.1⟩
  · rintro ⟨hi, hh⟩
    rw [← mul_inv_cancel_left g h]
    exact ⟨mul_mem hg.1 hh, hg.2.mul_inertia hi⟩
theorem IsGeoFrobK.iff {σ τ : GK K} (hσ : IsGeoFrobK K ι σ) :
    IsGeoFrobK K ι τ ↔
      ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ σ * resK K ι i = τ := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rw [isGeoFrobK_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g⁻¹ * h, hg.inv_mul_mem_inertia hh, by rw [← map_mul, mul_inv_cancel_left]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨g * i, hg.mul_inertia hi, map_mul ..⟩
variable {ι' : qbar →+* Qpbar p}
theorem samePlace_qbar_iff_post :
    SamePlace qbar ι ι' ↔ ∃ g : GQp p, g.toRingHom.comp ι = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    exact ⟨g, RingHom.ext fun x => hg x x.prop⟩
  · rintro ⟨g, rfl⟩; exact samePlace_post qbar ι g
theorem isGeoFrobK_iff_of_samePlace (h : SamePlace qbar ι ι') (σ : GK K) :
    IsGeoFrobK K ι σ ↔ IsGeoFrobK K ι' σ := by
  obtain ⟨_, rfl⟩ := samePlace_qbar_iff_post.mp h
  exact (isGeoFrobK_post ..).symm
theorem IsGeoFrob.dvd [Finite (res F)] {n : ℕ} {g : GQp p}
    (hg : IsGeoFrob g (p ^ n)) (h : g ∈ F.fixingSubgroup) :
    Module.finrank (res ℚ_[p]) (res F) ∣ n := by
  let := Fintype.ofFinite (res ℚ_[p])
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    orderOf_dvd_iff_pow_eq_one]
  refine AlgEquiv.ext fun x => ?_
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ← Nat.card_eq_fintype_card, card_res_qp]
  apply (algebraMap (res F) (res (Qpbar p))).injective
  rw [map_pow]
  have hx := smul_res_algebraMap p g
    (fun z : F => (F.mem_fixingSubgroup_iff g).mp h z z.prop) x
  simpa only [AlgEquiv.one_apply, hx] using hg.res_eq (algebraMap (res F) (res (Qpbar p)) x)
section BaseChange
variable {L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {g : GQp p} {σ : GK K}
theorem IsGeoFrob.resDeg_dvd {n : ℕ} (hg : IsGeoFrob g (p ^ n))
    (h : g ∈ localGal K ι) :
    resDeg K ι ∣ n := by
  rw [resDeg_eq_finrank]; exact hg.dvd _ (by simpa)
theorem IsGeoFrobAt.resDeg_eq (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    resDeg L ι = resDeg K ι :=
  Nat.dvd_antisymm
    (IsGeoFrob.resDeg_dvd (by rw [← resCard_eq_pow]; exact hg.2) hL)
    (resDeg_dvd ι h)
theorem IsGeoFrobAt.baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    IsGeoFrobAt L ι g :=
  ⟨hL, by rw [resCard_eq_pow, hg.resDeg_eq h hL, ← resCard_eq_pow]; exact hg.2⟩
theorem IsGeoFrobK.resDeg_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resDeg L ι = resDeg K ι := by
  obtain ⟨g, hg, he⟩ := hσ
  exact hg.resDeg_eq h (by rw [mem_localGal, he]; exact hL)
theorem IsGeoFrobK.resCard_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resCard L ι = resCard K ι := by
  rw [resCard_eq_pow, hσ.resDeg_eq h hL, ← resCard_eq_pow]
theorem IsGeoFrobK.baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    IsGeoFrobK L ι ⟨σ, hL⟩ := by
  obtain ⟨g, hg, he⟩ := hσ
  exact ⟨g, hg.baseChange h (by rw [mem_localGal, he]; exact hL), he⟩
theorem IsGeoFrobAt.pow_baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    IsGeoFrobAt L ι (g ^ (resDeg L ι / resDeg K ι)) := by
  have he : IsGeoFrob (g ^ (resDeg L ι / resDeg K ι)) (resCard L ι) := by
    rw [resCard_eq_pow_div ι h]
    exact hg.2.pow _
  obtain ⟨f, hf⟩ := exists_geoFrobAt L ι
  refine hf.iff.mpr ?_
  rw [mem_localInertia]
  have hi := hf.2.inv_mul_mem_inertia he
  exact ⟨hi, hu ((mem_localInertia ..).mpr ⟨hi, mul_mem
    (inv_mem (localGal_antitone ι h hf.1)) (pow_mem hg.1 _)⟩)⟩
theorem IsGeoFrobK.pow_baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    ∃ τ, IsGeoFrobK L ι τ ∧
      (τ : GQ) = (σ : GQ) ^ (resDeg L ι / resDeg K ι) := by
  obtain ⟨g, hg, he⟩ := hσ
  have hg' := hg.pow_baseChange h hu
  exact ⟨⟨_, (mem_localGal ..).mp hg'.1⟩, ⟨_, hg', rfl⟩,
    by change resQ ι _ = _; rw [map_pow, he]⟩
theorem IsGeoFrob.pow_resDeg (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) :
    IsGeoFrobAt K ι (g ^ resDeg K ι) := by
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [resDeg_bot, Nat.div_one] using this.pow_baseChange bot_le (inf_le_left.trans hu)
theorem IsGeoFrob.pow_mem_iff (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) (n : ℕ) :
    g ^ n ∈ localGal K ι ↔ resDeg K ι ∣ n := by
  refine ⟨(hg.pow n).resDeg_dvd, ?_⟩
  rintro ⟨_, rfl⟩
  rw [pow_mul]
  exact pow_mem (hg.pow_resDeg hu).1 _
end BaseChange
theorem relIndex_sup {G : Type*} [Group G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N = H.relIndex (H ⊔ N) := by
  rw [sup_comm]
  let f := Subgroup.quotientSubgroupOfEmbeddingOfLE H (show N ≤ N ⊔ H from le_sup_left)
  refine Nat.card_eq_of_bijective f ⟨f.injective, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨QuotientGroup.mk (⟨y, hy⟩ : N), ?_⟩
  apply QuotientGroup.eq.mpr
  change y⁻¹ * (y * z) ∈ H
  simpa using hz
theorem relIndex_inertia_mul_finrank :
    F.fixingSubgroup.relIndex (inertia p) * Module.finrank (res ℚ_[p]) (res F) =
      Module.finrank ℚ_[p] F := by
  rw [relIndex_sup, ← index_fixingSubgroup_sup_inertia,
    Subgroup.relIndex_mul_index le_sup_left, finrank_eq_fixingSubgroup_index]
section
variable (K) [NumberField K] (ι)
theorem relIndex_localGal_inertia :
    (localGal K ι).relIndex (inertia p) = (finPlace K ι).e := by
  refine Nat.eq_of_mul_eq_mul_right (resDeg_pos K ι) ?_
  rw [← finrank_localField_eq, ← fixingSubgroup_localField,
    resDeg_eq_finrank, relIndex_inertia_mul_finrank]
theorem relIndex_localInertia :
    (localInertia K ι).relIndex (inertia p) = (finPlace K ι).e := by
  rw [localInertia, Subgroup.inf_relIndex_left, relIndex_localGal_inertia]
theorem inertia_le_localGal_iff :
    inertia p ≤ localGal K ι ↔ (finPlace K ι).e = 1 := by
  rw [← relIndex_localGal_inertia, Subgroup.relIndex_eq_one]
theorem index_localGal_sup_inertia :
    (localGal K ι ⊔ inertia p).index = resDeg K ι := by
  rw [← fixingSubgroup_localField, index_fixingSubgroup_sup_inertia, resDeg_eq_finrank]
variable {K} {L : IntermediateField ℚ ℂ} [NumberField L]
theorem relIndex_localInertia_of_le (h : K ≤ L) :
    (localInertia L ι).relIndex (localInertia K ι) * (finPlace K ι).e = (finPlace L ι).e := by
  rw [← relIndex_localInertia, Subgroup.relIndex_mul_relIndex _ _ _ (localInertia_antitone ι h)
    inf_le_left, relIndex_localInertia]
theorem localInertia_le_localGal_iff (h : K ≤ L) :
    localInertia K ι ≤ localGal L ι ↔ (finPlace L ι).e = (finPlace K ι).e := by
  rw [← relIndex_localInertia_of_le ι h, mul_eq_right₀ (finPlace K ι).e_pos.ne',
    Subgroup.relIndex_eq_one]
  exact ⟨fun h => le_inf inf_le_left h, fun h => h.trans inf_le_right⟩
end
open NumberField
variable (p K) [NumberField K]
theorem not_dvd_discr_iff :
    ¬(p : ℤ) ∣ discr K ↔ ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  have hp := (Fact.out : p.Prime)
  rw [not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  simp only [inertia_le_localGal_iff]
  constructor
  · intro h ι
    apply h
    exact ⟨by rw [FinPlace.under_int, resPrime_finPlace]⟩
  · intro h P hP hlo
    have pne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      simp [hp.ne_zero]
    let v : FinPlace K := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot pne P⟩
    have hv : v.resPrime.val = p := by
      change Ideal.absNorm (P.under ℤ) = p
      rw [← hlo.over, Ideal.absNorm_span_natCast]
      simp
    obtain ⟨ι, hi⟩ := pPlace_surjective K p ⟨v, hv⟩
    have he : finPlace K ι = v := congrArg Subtype.val hi
    change v.e = 1
    rw [← he, h]
theorem eventually_inertia_le :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  rw [eventually_cofinite]
  have h := (Set.finite_Iic (discr K).natAbs).preimage
    (f := fun p : Nat.Primes => p.val) (Subtype.val_injective.injOn)
  refine h.subset fun p hp => Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero _)) ?_
  rw [← Int.natCast_dvd]
  exact not_not.mp (mt (not_dvd_discr_iff p K).mp hp)
theorem eventually_localInertia_eq :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localInertia K ι = inertia p :=
  (eventually_inertia_le K).mono fun _ h ι => inf_eq_left.mpr (h ι)
theorem eventually_resQ_mem {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p), ∀ g ∈ inertia p, resQ ι g ∈ s := by
  obtain ⟨L, hL, _, _, h⟩ := exists_galois_GK_subset ⊥ hs
  exact (eventually_inertia_le L).mono fun _ hu ι _ hg => h (hu ι hg)
omit [NumberField K] in
public def _milestoneProp_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p) [NumberField K] {s : Set (GK K)} (hs : s ∈ 𝓝 1), ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : localGal K ι),
      (g : GQp p) ∈ inertia p → resK K ι g ∈ s
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD 131: OAI.NumberTheory.Transcendence.Arith.Local.Unramified ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime]
namespace IsGeoFrob
variable {g : GQp p} {q : ℕ}
theorem inv_apply (hg : IsGeoFrob g q) (x : Qpbar p) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg (g⁻¹ x) (by simpa)
theorem root (hg : IsGeoFrob g q) {x : Qpbar p} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← map_pow, hx, map_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.inv_apply x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)
theorem cp (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖(g • x) ^ q - x‖ < 1 := by
  let ι := algebraMap (Qpbar p) ℂ_[p]
  have hd : DenseRange (algebraMap (integers (Qpbar p)) (integers ℂ_[p])) :=
    denseRange_algebraMap_int UniformSpace.Completion.denseRange_coe
  refine hd.induction_on (p := fun y => ‖(g • (y : ℂ_[p])) ^ q - y‖ < 1)
    ⟨x, hx⟩ ?_ ?_
  · simp only [← dist_zero_right]
    change IsClosed ((fun y : integers ℂ_[p] => (g • (y : ℂ_[p])) ^ q - y) ⁻¹' Metric.ball 0 1)
    exact (IsUltrametricDist.isClosed_ball ..).preimage (((continuous_subtype_val.const_smul g).pow q).sub continuous_subtype_val)
  · intro y
    change ‖(g • ι y) ^ q - ι y‖ < _
    rw [← algebraMap_gqp_apply, ← map_pow, ← map_sub, norm_algebraMap']
    exact hg _ y.prop
theorem cp_inv (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ • x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg.cp (g⁻¹ • x) (by rw [norm_smul_cp]; exact hx)
theorem root_cp (hg : IsGeoFrob g q) {x : ℂ_[p]} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ • x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← smul_pow', hx, smul_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.cp_inv x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)
end IsGeoFrob
theorem root_mem_unram {x : Qpbar p} {n : ℕ} (hn : ¬ p ∣ n) (hx : x ^ n = 1) :
    x ∈ unram p :=
  (mem_unram p).mpr fun g hg => by
    simpa using (isGeoFrob_one.mpr ((inertia p).inv_mem hg)).root hn hx
section Norm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
theorem UnramNorm.dvd_of_lt_one (h : UnramNorm p K) {x : integers K} (hx : ‖x‖ < 1) :
    (p : integers K) ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← h.maximalIdeal_eq, mem_maximalIdeal_iff_norm]
variable [FiniteDimensional ℚ_[p] K]
theorem UnramNorm.exists_generator (h : UnramNorm p K) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ Algebra.adjoin ℤ_[p] {z} = ⊤ := by
  have := FiniteDimensional.proper ℚ_[p] K
  have : Finite (res K) := Module.finite_of_finite (res ℚ_[p])
  obtain ⟨a, ha⟩ := IsCyclic.exists_monoid_generator (α := (res K)ˣ)
  obtain ⟨n, z, hn, hz, he⟩ := exists_teich_res p a.ne_zero
  let S := Algebra.adjoin ℤ_[p] {z}
  refine ⟨n, z, hn, hz, top_unique ?_⟩
  change ⊤ ≤ S.toSubmodule
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) ?_
  intro x _
  obtain ⟨y, hy, he⟩ : ∃ y ∈ S, residue _ y = residue _ x := by
    by_cases hx : residue _ x = 0
    · exact ⟨0, S.zero_mem, by rw [hx, map_zero]⟩
    obtain ⟨k, hk⟩ := ha (Units.mk0 _ hx)
    refine ⟨z ^ k, S.pow_mem (Algebra.self_mem_adjoin_singleton ℤ_[p] _) _, ?_⟩
    rw [map_pow, he]
    exact congrArg Units.val hk
  refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, add_sub_cancel ..⟩
  obtain ⟨b, hb⟩ := h.dvd_of_lt_one (residue_eq_iff_norm.mp he.symm)
  rw [hb, ← map_natCast (algebraMap ℤ_[p] (integers K)), ← Algebra.smul_def]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _
end Norm
section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [Algebra.IsAlgebraic ℚ_[p] K]
variable (p) in
theorem exists_finite_int_cover
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ F : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] F ∧
      S ⊆ Set.range (algebraMap (integers F) (integers K)) := by
  let T := Subtype.val '' S
  let F := adjoin ℚ_[p] T
  have : Finite T := hS.image _
  refine ⟨F, finiteDimensional_adjoin (fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral), ?_⟩
  intro x hx
  exact ⟨⟨⟨x, subset_adjoin ℚ_[p] T ⟨x, hx, rfl⟩⟩, x.prop⟩, rfl⟩
theorem UnramNorm.exists_adjoin_cover (h : UnramNorm p K)
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ S ⊆ Algebra.adjoin ℤ_[p] {z} := by
  obtain ⟨F, hF, hs⟩ := exists_finite_int_cover p S hS
  obtain ⟨n, z, hn, hz, he⟩ := (h.of_extension (K := F)).exists_generator
  let f := IsScalarTower.toAlgHom ℤ_[p] (integers F) (integers K)
  refine ⟨n, f z, hn, by rw [← map_pow, hz, map_one], ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hs hx
  have hl : ⊤ ≤ (Algebra.adjoin ℤ_[p] {f z}).comap f := by
    rw [← he]
    exact Algebra.adjoin_le <| Set.singleton_subset_iff.mpr
      (Algebra.self_mem_adjoin_singleton ℤ_[p] (f z))
  exact hl (show y ∈ (⊤ : Subalgebra ℤ_[p] (integers F)) by trivial)
end
variable {F : IntermediateField ℚ_[p] (Qpbar p)}
theorem UnramNorm.le_unram (h : UnramNorm p F) : F ≤ unram p := by
  let i := IsScalarTower.toAlgHom ℤ_[p] (integers F) (Qpbar p)
  let U := ((unram p).toSubalgebra.restrictScalars ℤ_[p]).comap i
  have hu (x : integers F) : i x ∈ unram p := by
    obtain ⟨n, z, hn, hz, hs⟩ := h.exists_adjoin_cover {x} (Set.finite_singleton x)
    have le : Algebra.adjoin ℤ_[p] {z} ≤ U := by
      refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
      change i z ∈ unram p
      exact root_mem_unram hn (by rw [← map_pow, hz, map_one])
    exact le (hs rfl)
  intro x hx
  obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective (integers F) (⟨x, hx⟩ : F)
  have he' : i a / i b = x := congrArg Subtype.val he
  rw [← he']
  exact (unram p).div_mem (hu a) (hu b)
theorem le_unram_iff :
    F ≤ unram p ↔ inertia p ≤ F.fixingSubgroup :=
  IntermediateField.le_iff_le ..
theorem le_unram_iff_finrank_res [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F := by
  rw [le_unram_iff, ← Subgroup.relIndex_eq_one, ← relIndex_inertia_mul_finrank,
    eq_comm (b := _ * _), mul_eq_right₀ Module.finrank_pos.ne']
variable (p) in
theorem unramNorm_unram : UnramNorm p (unram p) := by
  intro x hx
  let F := ℚ_[p]⟮(x : Qpbar p)⟯
  have le : F ≤ unram p := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.prop)
  have : FiniteDimensional ℚ_[p] F :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have h := unramNorm_of_finrank_res (le_unram_iff_finrank_res.mp le)
  let y : F := ⟨x, mem_adjoin_simple_self ℚ_[p] (x : Qpbar p)⟩
  change ∃ n : ℤ, ‖y‖ = _
  exact h y (fun he => hx (Subtype.ext (congrArg (fun z : F => z.val) he)))
theorem unramNorm_iff : UnramNorm p F ↔ F ≤ unram p := by
  refine ⟨UnramNorm.le_unram, fun h => ?_⟩
  let := inclusionAlgebra h
  exact (unramNorm_unram p).of_extension
theorem localField_le_unram (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p) :
    localField K ι ≤ unram p ↔ inertia p ≤ localGal K ι := by
  rw [le_unram_iff, fixingSubgroup_localField]
theorem eventually_localField_le_unram (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localField K ι ≤ unram p :=
  (eventually_inertia_le K).mono fun _ h ι => (localField_le_unram ..).mpr (h ι)
theorem eventually_mem_unram (x : qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, ι x ∈ unram p := by
  let K := ℚ⟮(x : ℂ)⟯
  have : FiniteDimensional ℚ K :=
    adjoin.finiteDimensional (mem_algebraicClosure_iff.mp x.prop).isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ _
  exact (eventually_localField_le_unram K).mono fun _ h ι =>
    h ι (emb_mem_localField K ι x (mem_adjoin_simple_self ℚ (x : ℂ)))
omit [Fact p.Prime] in
theorem UnramNorm.le_zpow {K : Type*} [NormedField K] (h : UnramNorm p K)
    (hp : 1 < p) {x : K} (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n := by
  obtain rfl | h0 := eq_or_ne x 0
  · rw [norm_zero]
    positivity
  obtain ⟨m, hm⟩ := h x h0
  have hp : 1 < (p : ℝ) := by exact_mod_cast hp
  rw [hm, zpow_lt_zpow_iff_right₀ hp] at hx
  rw [hm, zpow_le_zpow_iff_right₀ hp]
  omega
theorem norm_le_zpow_of_mem_unram {x : Qpbar p} (h : x ∈ unram p)
    (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n :=
  (unramNorm_unram p).le_zpow (Fact.out : p.Prime).one_lt (x := ⟨x, h⟩) n hx
theorem residueAction_comm (g h : GQp p) :
    residueAction p g * residueAction p h = residueAction p h * residueAction p g := by
  obtain ⟨f, hf⟩ := exists_geoFrob p
  let ρ := residueAction p
  have hcomm : Commute (ρ f) (ρ h) := by
    have hh := hf.inv_mul_mem_inertia (hf.conj h)
    rw [← ker_residueAction, MonoidHom.mem_ker] at hh
    change ρ _ = 1 at hh
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv,
      inv_mul_eq_one, eq_mul_inv_iff_mul_eq] at hh
  refine closure_minimal ?_ (isClosed_eq
    ((continuous_residueAction p).mul continuous_const)
    (continuous_const.mul (continuous_residueAction p))) (unram_factor_dense hf g)
  rintro _ ⟨n, i, hi, rfl⟩
  rw [← ker_residueAction, MonoidHom.mem_ker] at hi
  change residueAction p (_ * _) * _ = _ * residueAction p (_ * _)
  rw [map_mul, map_pow, hi, mul_one]
  exact hcomm.pow_left n
theorem isGalois_of_le_unram (h : F ≤ unram p) : IsGalois ℚ_[p] F := by
  refine (InfiniteGalois.normal_iff_isGalois _).mp ⟨fun g hg σ => ?_⟩
  have hm : g⁻¹ * (σ * g * σ⁻¹) ∈ inertia p := by
    rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv,
      map_inv, residueAction_comm σ g, mul_inv_cancel_right, inv_mul_cancel]
  rw [← mul_inv_cancel_left g (σ * _ * _)]
  exact mul_mem hg (le_unram_iff.mp h hm)
variable (p)
theorem surjective_res_unram :
    Function.Surjective (algebraMap (res (unram p)) (res (Qpbar p))) := by
  intro x
  apply (mem_residueImage _).mp
  rw [residueImage_eq_fixedField, fixingSubgroup_unram, mem_fixedField_iff]
  rintro _ ⟨g, hg, rfl⟩
  exact mem_inertia.mp hg x
public instance : IsAlgClosed (res (unram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective _ ⟨(algebraMap _ _).injective, surjective_res_unram p⟩).symm
public instance : IsAlgClosed (res (completedUnram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective (algebraMap (res (unram p)) (res (completedUnram p)))
      ⟨(algebraMap (res (unram p)) (res (completedUnram p))).injective,
      surjective_algebraMap_res (denseRange_completed (unram p))⟩)
theorem surjective_res_unram_cp :
    Function.Surjective (algebraMap (res (unram p)) (res ℂ_[p])) := by
  rw [IsScalarTower.algebraMap_eq _ (res (Qpbar p)), RingHom.coe_comp]
  exact Function.Surjective.comp
    (surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
      UniformSpace.Completion.denseRange_coe)
    (surjective_res_unram p)
theorem surjective_res_completedUnram :
    Function.Surjective (algebraMap (res (completedUnram p)) (res ℂ_[p])) := by
  intro x
  obtain ⟨y, rfl⟩ := surjective_res_unram_cp p x
  exact ⟨_, (IsScalarTower.algebraMap_apply _ (res (completedUnram p)) _ y).symm⟩
public instance : IsDiscreteValuationRing (integers (unram p)) :=
  (unramNorm_unram p).dvr
theorem unramNorm_completedUnram : UnramNorm p (completedUnram p) :=
  (unramNorm_unram p).of_dense (denseRange_completed _)
public instance : IsDiscreteValuationRing (integers (completedUnram p)) :=
  (unramNorm_completedUnram p).dvr
variable {p} {q : ℕ} {g : GQp p}
theorem IsGeoFrob.dvd_unram (hg : IsGeoFrob g q) (x : integers (unram p)) :
    (p : integers (unram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_unram p).dvd_of_lt_one (hg.inv_apply x x.prop)
theorem IsGeoFrob.dvd_completedUnram (hg : IsGeoFrob g q) (x : integers (completedUnram p)) :
    (p : integers (completedUnram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_completedUnram p).dvd_of_lt_one (hg.cp_inv x x.prop)
theorem smul_unram_of_mem_inertia (hg : g ∈ inertia p) (x : unram p) :
    g • x = x := Subtype.ext ((mem_unram p).mp x.prop g hg)
theorem smul_completedUnram_of_mem_inertia (hg : g ∈ inertia p)
    (x : completedUnram p) : g • x = x := by
  refine (denseRange_completed (unram p)).induction_on x
    (isClosed_eq (continuous_const_smul g) continuous_id) fun y => ?_
  rw [← algebraMap_completed_smul, smul_unram_of_mem_inertia hg]
theorem smul_unram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (unram p)) : g • x = x :=
  Subtype.ext (smul_unram_of_mem_inertia hg x)
theorem smul_completedUnram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (completedUnram p)) : g • x = x :=
  Subtype.ext (smul_completedUnram_of_mem_inertia hg x)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD 132: OAI.NumberTheory.Transcendence.Arith.Geometry.HermiteProof ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
open Module (Basis finrank)
open scoped Classical
namespace Hermite
open NumberField Local Polynomial Filter
open scoped IntermediateField
variable {K : Type} [Field K] [NumberField K]
private abbrev dual (K : Type) [Field K] [NumberField K] : FracIdeal K :=
  FractionalIdeal.dual ℤ ℚ 1
private lemma dual_trace_le {x : K} (hx : x ∈ dual K) (p : ℕ) [Fact p.Prime] :
    ‖∑ σ : K →ₐ[ℚ] Qpbar p, σ x‖ ≤ 1 := by
  have h := (FractionalIdeal.mem_dual (by exact one_ne_zero)).mp hx 1 (by simp)
  rw [Algebra.traceForm_apply, mul_one] at h
  obtain ⟨z, hz⟩ := h
  rw [← trace_eq_sum_embeddings, ← hz, ← IsScalarTower.algebraMap_apply,
    eq_intCast]
  exact IsUltrametricDist.norm_intCast_le_one _ _
lemma dual_small {w : K} (hw : w ∈ FractionalIdeal.dual ℤ ℚ (1 : FracIdeal K))
    (p k : ℕ) [Fact p.Prime] (τ : K →ₐ[ℚ] Qpbar p)
    (h : finrank ℚ K < p^k) :
    ‖τ w‖ < (p : ℝ)^k := by
  by_contra! hlarge
  let v (σ : K →ₐ[ℚ] Qpbar p) := (PPlace.ofHom p σ.toRingHom).val
  let z (u : FinPlace K) : K := if u = v τ then ((p : K)^k)⁻¹ else 0
  have hz (u : FinPlace K) :
      ‖algebraMap K u.place.Completion (z u)‖ ≤ u.radius (dual K) := by
    unfold z
    split
    · subst u
      rw [Place.norm_algebraMap]
      refine le_trans ?_ ((v τ).abv_le_radius hw)
      simp [v, norm_p, inv_pow]
      exact hlarge
    · simpa using u.radius_nonneg (dual K)
  obtain ⟨x, hx, hx'⟩ := FinPlace.approx_fracIdeal
    (by exact FractionalIdeal.dual_ne_zero _ _ one_ne_zero) _ hz
    (Set.finite_range v) (fun _ _ ↦ zero_lt_one)
  have H : ‖∑ σ : K →ₐ[ℚ] Qpbar p, σ (z (v σ))‖ ≤ 1 := by
    rw [← sub_add_cancel (∑ σ : K →ₐ[ℚ] Qpbar p, σ (z (v σ))) (∑ σ : K →ₐ[ℚ] Qpbar p, σ x)]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (dual_trace_le hx p))
    rw [norm_sub_rev, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun σ _ ↦ ?_)
    rw [← map_sub]
    have ht := (hx' (v σ) (Set.mem_range_self σ)).le
    rw [← map_sub, Place.norm_algebraMap] at ht
    simpa [v] using ht
  let m := Finset.card {σ | v σ = v τ}
  simp only [z, apply_ite, map_inv₀, map_pow, map_natCast, map_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at H
  have hm : 0 < m := Finset.card_pos.mpr ⟨τ, by simp⟩
  have hm' : m ≤ finrank ℚ K := (Finset.card_le_univ _).trans (AlgHom.card ..).le
  have hp := Fact.out (p := p.Prime)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  apply (hm'.trans_lt h).not_ge
  apply Nat.le_of_dvd hm
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow,
    ← Padic.norm_int_le_pow_iff_dvd, ← norm_algebraMap' (Qpbar p),
    Int.cast_natCast, map_natCast, zpow_neg, zpow_natCast]
  rw [← div_eq_mul_inv, norm_div, norm_pow, norm_p p, inv_pow,
    div_le_one (by positivity)] at H
  exact H
variable {b d : ℕ}
private def Clean (b : ℕ) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (p : Nat.Primes), b < p.val → ∀ (τ : K →ₐ[ℚ] Qpbar p) (x), τ x ∈ unram p
private lemma integral_multiple (h : Clean b K) (hK : finrank ℚ K ≤ d)
    {w} (hw : w ∈ dual K) :
    IsIntegral ℤ (↑((b + d + 4).factorial ^ d) * w : K) := by
  rw [FinPlace.isIntegral_iff]
  intro v
  let p := v.resPrime
  let a : PPlace K p.val := ⟨v, rfl⟩
  let τ : K →ₐ[ℚ] Qpbar p := a.embedding.toRatAlgHom
  rw [show v = a.val from rfl, ← a.norm_embedding, map_mul, map_natCast, norm_mul]
  by_cases he : p.val ≤ b + d + 4
  · have hp := p.property
    have hp' : 0 < (p.val : ℝ) := by exact_mod_cast hp.pos
    have hd : finrank ℚ K < p.val^d :=
      hK.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _))
    obtain ⟨z, hz⟩ := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos he) d
    rw [hz, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_p p.val, inv_pow]
    calc
      _ ≤ ((p.val : ℝ)^d)⁻¹ * 1 * (p.val : ℝ)^d := by
        gcongr
        · exact IsUltrametricDist.norm_natCast_le_one _ _
        · exact (dual_small hw _ _ τ hd).le
      _ = 1 := by field_simp
  · refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans ?_
    have hs := dual_small hw _ 1 τ (by rw [pow_one]; omega)
    have hl := norm_le_zpow_of_mem_unram (h p (by omega) τ w) 0 (by simpa using hs)
    exact hl.trans (zpow_zero _).le
private lemma discr_le (h : Clean b K) (hK : finrank ℚ K ≤ d) :
    (discr K).natAbs ≤ (b + d + 4).factorial ^ (d * d) := by
  let N := (b + d + 4).factorial ^ d
  have hmem : (N : K) ∈ (differentIdeal ℤ (𝓞 K) : FracIdeal K) := by
    rw [coeIdeal_differentIdeal ℤ ℚ,
      FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero ℤ ℚ
        (show (1 : FracIdeal K) ≠ 0 from one_ne_zero))]
    intro w hw
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨⟨_, integral_multiple h hK hw⟩, rfl⟩
  obtain ⟨z, hz, he⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem
  replace he : z = (N : 𝓞 K) := Subtype.ext (he.trans (map_natCast (algebraMap (𝓞 K) K) N).symm)
  subst z
  have hd := Ideal.absNorm_dvd_norm_of_mem hz
  rw [absNorm_differentIdeal K, Algebra.norm_natCast, NumberField.RingOfIntegers.rank,
    ← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
  rw [pow_mul]
  have hN : 0 < N := pow_pos (Nat.factorial_pos _) _
  exact (Nat.le_of_dvd (pow_pos hN _) hd).trans (Nat.pow_le_pow_right hN hK)
open mixedEmbedding InfinitePlace
open scoped NNReal ENNReal
private lemma minkowski_upper {N : ℕ} (hK : finrank ℚ K ≤ d)
    (hdisc : (discr K).natAbs ≤ N) :
    minkowskiBound K 1 ≤ N * (2 : ℝ≥0∞)^d := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis]
  refine mul_le_mul' ((mul_le_of_le_one_left' ?_).trans ?_) (by gcongr; norm_num)
  · exact pow_le_one₀ (by positivity) (by simp)
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, NNReal.sqrt_le_iff_le_sq]
  have he : ‖discr K‖₊ = ((discr K).natAbs : ℝ≥0) := by
    ext; simp [Int.norm_eq_abs]
  rw [he, ← Nat.cast_pow, Nat.cast_le]
  exact hdisc.trans (Nat.le_self_pow (by decide) _)
private lemma primitive_of_minkowski_lt {B : ℝ≥0}
    (h : minkowskiBound K 1 < (B : ℝ≥0∞)) :
    ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧ ∀ w : InfinitePlace K, w a ≤ (B : ℝ) + 1 := by
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  by_cases hv : v.IsReal
  · obtain ⟨a, ha, ha'⟩ := exists_primitive_element_lt_of_isReal K hv
      (h.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor K)))
    exact ⟨a, ha, fun w ↦ (ha' w).le.trans (by simp)⟩
  · obtain ⟨a, ha, ha'⟩ := exists_primitive_element_lt_of_isComplex K
      (not_isReal_iff_isComplex.mp hv)
      (h.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLT'Factor K)))
    exact ⟨a, ha, fun w ↦ (ha' w).le.trans (Real.sqrt_le_iff.mpr
      ⟨by positivity, by linarith [B.coe_nonneg]⟩)⟩
private lemma primitive (h : Clean b K) (hK : finrank ℚ K ≤ d) :
    ∃ x : K, ℚ⟮x⟯ = ⊤ ∧ ∃ f : Polynomial ℤ,
      f.Monic ∧ f.natDegree ≤ d ∧ (∀ i, (f.coeff i).natAbs ≤ hermiteBound b d) ∧
      aeval x f = 0 := by
  let r := (b + d + 4).factorial
  have hr : 2 ≤ r := (Nat.self_le_factorial _).trans' (by omega)
  have hr1 : 1 ≤ r := by omega
  have hm : minkowskiBound K 1 ≤ ((r^(d*d+d) : ℕ) : ℝ≥0∞) := by
    apply (minkowski_upper hK (discr_le h hK)).trans
    rw [pow_add, Nat.cast_mul, Nat.cast_pow r d]
    gcongr
    exact_mod_cast hr
  obtain ⟨a, ha, ha'⟩ := primitive_of_minkowski_lt
    (B := ((r^(d*d+d+1) : ℕ) : ℝ≥0))
    (hm.trans_lt (by rw [ENNReal.coe_natCast, Nat.cast_lt]
                     exact Nat.pow_lt_pow_right (by omega) (by omega)))
  have hi := a.isIntegral_coe
  let B := r^(d*d+d+2)
  have hb : ∀ w : InfinitePlace K, w a ≤ (B : ℝ) := fun w ↦
    (ha' w).trans (by
      rw [NNReal.coe_natCast, ← Nat.cast_add_one, Nat.cast_le]
      exact Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hpoly := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  refine ⟨a, ha, minpoly ℤ (a : K), minpoly.monic hi, ?_, ?_, minpoly.aeval ..⟩
  · rw [Field.primitive_element_iff_minpoly_natDegree_eq,
      hpoly, (minpoly.monic hi).natDegree_map] at ha
    exact ha.trans_le hK
  · intro i
    have hc := Embeddings.coeff_bdd_of_norm_le ((le_iff_le _ _).mp hb) i
    have hB : 1 ≤ B := one_le_pow₀ hr1
    rw [hpoly, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs,
      ← Int.cast_abs, ← Nat.cast_natAbs, max_eq_left (show (1 : ℝ) ≤ B by exact_mod_cast hB),
      ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at hc
    apply hc.trans
    calc
      _ ≤ B^d * r^d := by
        gcongr
        exact (Nat.choose_le_two_pow ..).trans (by gcongr)
      _ ≤ r ^ ((d+4)^4) := by
        unfold B
        rw [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right hr1
        ring_nf
        omega
open IntermediateField
private def GoodSubgroup (b d : ℕ) (H : Subgroup GQ) : Prop :=
  IsOpen (H : Set GQ) ∧ H.index ≤ d ∧
    ∀ (p : Nat.Primes), b < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g ∈ inertia p, resQ ι g ∈ H
set_option synthInstance.maxHeartbeats 80000 in
private lemma bounded' (H : Subgroup GQ) (h : GoodSubgroup b d H) :
    ∃ (f : Polynomial ℤ) (x : qbar), f.Monic ∧ f.natDegree ≤ d ∧
      (∀ i, (f.coeff i).natAbs ≤ hermiteBound b d) ∧ aeval x f = 0 ∧
      ∀ σ : GQ, σ x = x ↔ σ ∈ H := by
  let L := fixedField H
  have he : L.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen h.1⟩
  have : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h.1)
  have : NumberField L := .mk
  have hd : finrank ℚ L ≤ d :=
    (finrank_eq_fixingSubgroup_index (E' := qbar) L).trans_le (by rw [he]; exact h.2.1)
  have hc : Clean b L := by
    intro p hp τ x
    let := τ.toRingHom.toAlgebra
    let i : qbar →ₐ[L] Qpbar p := IsAlgClosed.lift
    have hx : i.toRingHom x.val = τ x := i.commutes x
    rw [mem_unram, ← hx]
    intro g hg
    rw [← resQ_apply, (mem_fixedField_iff ..).mp x.prop _ (h.2.2 p hp _ g hg)]
  obtain ⟨x, hgen, f, hm, hd', hb, hx⟩ := primitive hc hd
  refine ⟨f, x.val, hm, hd', hb, (aeval_algebraMap_eq_zero_iff qbar x f).mpr hx, fun σ ↦ ?_⟩
  refine ⟨fun hσ ↦ ?_, (mem_fixedField_iff ..).mp x.prop σ⟩
  rw [← he, L.mem_fixingSubgroup_iff]
  intro y hy
  have hy' : (⟨y, hy⟩ : L) ∈ ℚ⟮x⟯ := by rw [hgen]; trivial
  let i := L.val.comp ℚ⟮x⟯.val
  have hi : σ.toAlgHom.comp i = i := adjoin_algHom_ext ℚ (by rintro _ rfl; exact hσ)
  exact DFunLike.congr_fun hi ⟨_, hy'⟩
private lemma finite_good (b d : ℕ) : {H | GoodSubgroup b d H}.Finite := by
  let B := (hermiteBound b d : ℤ)
  refine ((bUnion_roots_finite (algebraMap ℤ qbar) d (Set.finite_Icc (-B) B)).image
    (MulAction.stabilizer GQ)).subset ?_
  intro H h
  obtain ⟨f, x, hm, hd, hb, hx, he⟩ := bounded' H h
  refine ⟨x, Set.mem_iUnion₂.mpr ⟨f, ⟨hd, fun i ↦ ?_⟩, ?_⟩,
    Subgroup.ext (fun σ ↦ he σ)⟩
  · rw [Set.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hb i)
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hm.map _).ne_zero,
      IsRoot, eval_map, ← aeval_def]
    exact hx
theorem assemblyStep : Hermite where
  bounded _ _ H hH hi hun := bounded' H ⟨hH, hi, hun⟩
  finite K _ b d := by
    obtain ⟨B, hB⟩ := (((eventually_cofinite.mp (eventually_inertia_le K)).image
      (fun p : Nat.Primes ↦ p.val)).bddAbove)
    let U := GK K
    refine ((finite_good (max B b) (d * U.index)).image
      (fun H ↦ H.subgroupOf U)).subset ?_
    rintro H ⟨hH, hi, hun⟩
    refine ⟨H.map U.subtype, ⟨?_, ?_, ?_⟩,
      Subgroup.comap_map_eq_self_of_injective U.subtype_injective H⟩
    · exact (isOpen_GK K).isOpenMap_subtype_val _ hH
    · rw [Subgroup.index_map_subtype]
      exact Nat.mul_le_mul_right _ hi
    · intro p hp ι g hg
      have he : ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
        by_contra hc
        have : p.val ≤ B := hB ⟨p, hc, rfl⟩
        omega
      exact ⟨_, hun p (by omega) ι ⟨g, he ι hg⟩ hg, rfl⟩
end Hermite
end OAI.NumberTheory.Transcendence.Arith
end
end

namespace OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1

def H1 : Prop := OAI.NumberTheory.Transcendence.Arith.Local._milestoneProp_2

def H2 : Prop := OAI.NumberTheory.Transcendence.Arith.Local._milestoneProp_2 → ∃ M : ℕ, 1 ≤ M ∧ ∀ x a : ℤ, (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → a = 0

theorem main : H1 → H2 → OMA.R_Buchi_buchi_problem_R2_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 h1

end OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1
