import OMAReductions.R_touching_close_packed_atoms_share_four_neighbours_R1

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Flatley and Theil, Conjecture 2.2, https://arxiv.org/abs/1407.0692

/-!
# Two touching twelve-coordinated atoms have a common neighbour

With no common neighbour the two shells would give 22 distinct sites outside the two
centres. Reflect one shell, tag the sites by shell and write each point as its axial
coordinate and a transverse complex coordinate. A signed angular kernel has nonnegative
total sum, since each row contributes a squared norm. On each ordered pair of distinct
sites the kernel times 42 plus the two diagonal values is strictly negative. Summing
would make the total negative.

The pair inequality is certified by sums of squares with integer coefficients found by
semidefinite optimization. The tables below are witnesses. Lean checks the polynomial
identities by a bounded base expansion and bounds the residual on the whole cube.
Only the zero-common-neighbour case of the conjecture is treated here.
-/

-- Source: @nlhoahiep, reduction R1, https://github.com/lefttosolve2/open-math-agents/pull/353457
-- Mirror construction and numerical SDP idea: @Harry-Jing, Left to Solve parent board note 3102558.

namespace Dimer
open scoped RealInnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflect the second sphere across the perpendicular bisector of the bond. -/
private noncomputable def mirror (e p : E) : E :=
  (Submodule.span ℝ {e}).reflection (e - p)

private lemma mirror_inner {e : E} (he : ‖e‖ = 1) (p q : E) :
    ⟪p, mirror e q⟫ = ⟪p, q⟫ + (1 - 2 * ⟪q, e⟫) * ⟪p, e⟫ := by
  rw [mirror, Submodule.reflection_singleton_apply, two_smul, inner_sub_right,
    inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm q e, inner_sub_right, he]
  simp
  ring

private lemma mirror_dist (e p q : E) :
    dist (mirror e p) (mirror e q) = dist p q := by
  unfold mirror
  rw [LinearIsometryEquiv.dist_map, dist_sub_left]

private lemma mirror_zero (e : E) : mirror e 0 = e := by
  rw [mirror, sub_zero]
  exact (Submodule.reflection_eq_self_iff e).mpr (Submodule.mem_span_singleton_self e)

private lemma unit_cap {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hd : 1 ≤ dist p q) : ⟪p, q⟫ ≤ 1/2 := by
  have h := pow_le_pow_left₀ zero_le_one hd 2
  rw [dist_eq_norm, norm_sub_sq_real, hp, hq] at h
  linarith

private lemma cross_cap {e p q : E} (he : ‖e‖ = 1) (hp : ‖p‖ = 1)
    (hq : dist q e = 1) (hd : 1 ≤ dist p q) :
    ⟪p, mirror e q⟫ ≤ 1 - ⟪p, e⟫ - ⟪mirror e q, e⟫ +
      2 * ⟪p, e⟫ * ⟪mirror e q, e⟫ := by
  have h := pow_le_pow_left₀ zero_le_one hd 2
  have h' := congrArg (fun r : ℝ => r ^ 2) hq
  rw [dist_eq_norm, norm_sub_sq_real, hp] at h
  rw [dist_eq_norm, norm_sub_sq_real, he] at h'
  rw [mirror_inner he, real_inner_comm e (mirror e q), mirror_inner he,
    real_inner_comm q e, real_inner_self_eq_norm_sq, he]
  linarith only [h, h']

/-- Same-side distances survive reflection. Opposite-side distances yield the
mixed cap bound, with both axial coordinates measured towards the other centre. -/
private lemma mirror_code (S : Finset E) {e : E} (he : ‖e‖ = 1)
    (hshell : ∀ p ∈ S, ‖p‖ = 1 ∨ dist p e = 1)
    (hfar : ∀ p ∈ S, 1 ≤ ‖p‖ ∧ 1 ≤ dist p e)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q) :
    ∃ (b : E → Bool) (v : E → E), (∀ p ∈ S, ‖v p‖ = 1) ∧
      (∀ p ∈ S, ⟪v p, e⟫ ≤ 1/2) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → b p = b q → ⟪v p, v q⟫ ≤ 1/2) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → b p ≠ b q →
        ⟪v p, v q⟫ ≤ 1 - ⟪v p, e⟫ - ⟪v q, e⟫ + 2 * ⟪v p, e⟫ * ⟪v q, e⟫) := by
  classical
  let b := fun p : E => decide (‖p‖ = (1 : ℝ))
  let v := fun p => if b p then p else mirror e p
  have hl (p : E) (h : b p = true) : ‖p‖ = 1 := of_decide_eq_true h
  have hr (p : E) (hp : p ∈ S) (h : b p = false) : dist p e = 1 :=
    (hshell p hp).resolve_left (of_decide_eq_false h)
  have hv (p : E) (hp : p ∈ S) : ‖v p‖ = 1 := by
    cases h : b p with
    | false => simpa [v, h, mirror, ← dist_eq_norm, dist_comm e p] using hr p hp h
    | true => simpa [v, h] using hl p h
  refine ⟨b, v, hv, ?_, ?_, ?_⟩
  · intro p hp
    apply unit_cap (hv p hp) he
    cases h : b p with
    | true => simpa [v, h] using (hfar p hp).2
    | false =>
      have hd := mirror_dist e p 0
      rw [mirror_zero, dist_zero_right] at hd
      simpa [v, h, hd] using (hfar p hp).1
  · intro p hp q hq hpq h
    apply unit_cap (hv p hp) (hv q hq)
    simp only [v, h]
    split
    · exact hsep p hp q hq hpq
    · rw [mirror_dist]
      exact hsep p hp q hq hpq
  · intro p hp q hq hpq h
    cases h₁ : b p <;> cases h₂ : b q <;> simp [v, h₁, h₂] at h ⊢
    · rw [real_inner_comm]
      have hd : 1 ≤ dist q p := by rw [dist_comm]; exact hsep p hp q hq hpq
      linarith only [cross_cap he (hl q h₂) (hr p hp h₁) hd]
    · exact cross_cap he (hl p h₁) (hr q hq h₂) (hsep p hp q hq hpq)

end

/-- Excluding the 22 exterior contacts of two disjoint shells gives R1.H1. -/
theorem geometry
    (h : ∀ (S : Finset (EuclideanSpace ℝ (Fin 3))) (e : EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3) → Bool)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      S.card = 22 → ‖e‖ = 1 → (∀ p ∈ S, ‖v p‖ = 1) →
      (∀ p ∈ S, ⟪v p, e⟫ ≤ 1/2) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → b p = b q → ⟪v p, v q⟫ ≤ 1/2) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → b p ≠ b q →
        ⟪v p, v q⟫ ≤ 1 - ⟪v p, e⟫ - ⟪v q, e⟫ + 2 * ⟪v p, e⟫ * ⟪v q, e⟫) → False) :
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (P Q : Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 → u ∈ P → (0 : EuclideanSpace ℝ (Fin 3)) ∈ Q →
      (∀ p ∈ P, ‖p‖ = 1) → (∀ q ∈ Q, dist q u = 1) →
      (∀ q ∈ Q, ‖q‖ = 1 → q ∈ P) → (∀ p ∈ P, dist p u = 1 → p ∈ Q) →
      (∀ a ∈ P ∪ Q, ∀ b ∈ P ∪ Q, a ≠ b → 1 ≤ dist a b) →
      P.ncard = 12 → Q.ncard = 12 → (P ∩ Q).ncard ≠ 0 := by
  classical
  intro e P Q he heP h0Q hp hq _ _ hsep hP hQ hint
  have fp := Set.finite_of_ncard_pos (show 0 < P.ncard by omega)
  have fq := Set.finite_of_ncard_pos (show 0 < Q.ncard by omega)
  let T := (fp.union fq).toFinset
  let S := (T.erase e).erase 0
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have heT : e ∈ T := (fp.union fq).mem_toFinset.mpr (Or.inl heP)
  have h0T : 0 ∈ T.erase e :=
    Finset.mem_erase.mpr ⟨he0.symm, (fp.union fq).mem_toFinset.mpr (Or.inr h0Q)⟩
  have hcard : S.card = 22 := by
    have hu := Set.ncard_union_add_ncard_inter P Q fp fq
    rw [Set.ncard_eq_toFinset_card _ (fp.union fq), hint, hP, hQ] at hu
    rw [show S = (T.erase e).erase 0 from rfl, Finset.card_erase_of_mem h0T,
      Finset.card_erase_of_mem heT]
    change T.card + 0 = 12 + 12 at hu
    omega
  have hmem (p) (hps : p ∈ S) : p ≠ 0 ∧ p ≠ e ∧ p ∈ P ∪ Q := by
    simpa only [S, T, Finset.mem_erase, Set.Finite.mem_toFinset] using hps
  obtain ⟨b, v, hn, hc, hs, ho⟩ := mirror_code S he
    (fun p hps => ((hmem p hps).2.2).imp (hp p) (hq p))
    (fun p hps => ⟨by simpa using hsep p (hmem p hps).2.2 0 (Or.inr h0Q) (hmem p hps).1,
      hsep p (hmem p hps).2.2 e (Or.inl heP) (hmem p hps).2.1⟩)
    (fun p hps q hqs => hsep p (hmem p hps).2.2 q (hmem q hqs).2.2)
  exact h S e b v hcard he hn hc hs ho

end Dimer

namespace Dimer
open scoped RealInnerProductSpace

/-- Identify the plane perpendicular to the bond with the complex plane. -/
theorem plane (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) :
    ∃ z : EuclideanSpace ℝ (Fin 3) → ℂ, ∀ a b : EuclideanSpace ℝ (Fin 3),
      (z a * (starRingEnd ℂ) (z b)).re = ⟪a, b⟫ - ⟪a, e⟫ * ⟪b, e⟫ := by
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let R := (Submodule.span ℝ {e - u}).orthogonal.reflection
  have hR : R e = u := Submodule.reflection_sub (by simp [he, u])
  refine ⟨fun a => ⟨R a 0, R a 1⟩, fun a b => ?_⟩
  rw [← R.inner_map_map a b, ← R.inner_map_map a e, ← R.inner_map_map b e, hR,
    PiLp.inner_apply (R a) (R b), EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp [Fin.sum_univ_succ, Complex.mul_re]
  ring

end Dimer

namespace Dimer
open scoped RealInnerProductSpace

/-- In the ordered pairs off the diagonal each endpoint occurs 21 times in each role. -/
private lemma pair_sum_negative {ι : Type*} (S : Finset ι) (hS : S.card = 22)
    (A : ι → ι → ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 42 * A i j + A i i + A j j < 0) :
    ∑ i ∈ S, ∑ j ∈ S, A i j < 0 := by
  classical
  have row (i : ι) (hi : i ∈ S) :
      ∑ j ∈ S, (42 * A i j + A i i + A j j) < 44 * A i i := by
    have hn : (S.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi, hS]
      decide
    obtain ⟨k, hk⟩ := hn
    calc
      _ < ∑ j ∈ S, if i = j then 44 * A i i else 0 := by
        apply Finset.sum_lt_sum
        · intro j hj
          split
          · subst j
            linarith
          · exact (h i hi j hj ‹i ≠ j›).le
        · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hk
          exact ⟨k, hmem, by rw [if_neg hne.symm]; exact h i hi k hmem hne.symm⟩
      _ = _ := by simp [hi]
  have total := Finset.sum_lt_sum_of_nonempty
    (Finset.card_pos.mp (show 0 < S.card by omega)) row
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hS,
    Nat.cast_ofNat] at total
  linarith only [total]

/-- Compare the positive kernel sum with the strict geometric inequality for distinct sites. -/
theorem aggregate (F : Bool → ℝ → ℝ → ℝ → ℝ)
    (hps : ∀ {ι : Type} (S : Finset ι) (b : ι → Bool) (x : ι → ℝ) (z : ι → ℂ),
      (∀ i ∈ S, Complex.normSq (z i) = 1 - x i ^ 2) →
      0 ≤ ∑ i ∈ S, ∑ j ∈ S, F (b i != b j) (x i) (x j) (z i * star (z j)).re)
    (hbound : ∀ (b : Bool) (x y w : ℝ), -1 ≤ x → x ≤ 1/2 → -1 ≤ y → y ≤ 1/2 →
      w ^ 2 ≤ (1 - x ^ 2) * (1 - y ^ 2) →
      (if b then w ≤ (1 - x) * (1 - y) else w ≤ 1/2 - x * y) →
      42 * F b x y w + F false x x (1 - x ^ 2) + F false y y (1 - y ^ 2) < 0) :
    ∀ (S : Finset (EuclideanSpace ℝ (Fin 3))) (e : EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3) → Bool)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      S.card = 22 → ‖e‖ = 1 → (∀ p ∈ S, ‖v p‖ = 1) →
      (∀ p ∈ S, ⟪v p, e⟫ ≤ 1/2) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → b p = b q → ⟪v p, v q⟫ ≤ 1/2) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → b p ≠ b q →
        ⟪v p, v q⟫ ≤ 1 - ⟪v p, e⟫ - ⟪v q, e⟫ + 2 * ⟪v p, e⟫ * ⟪v q, e⟫) → False := by
  intro S e b v hS he hv hcap hsame hcross
  obtain ⟨u, hu⟩ := plane e he
  let x := fun i => ⟪v i, e⟫
  let z := fun i => u (v i)
  have hz (i) (hi : i ∈ S) : Complex.normSq (z i) = 1 - x i ^ 2 := by
    simpa only [z, x, Complex.mul_conj, Complex.ofReal_re, real_inner_self_eq_norm_sq,
      hv i hi, sq, one_mul] using hu (v i) (v i)
  have lo (i) (hi : i ∈ S) : -1 ≤ x i := by
    have h := Complex.normSq_nonneg (z i)
    rw [hz i hi] at h
    nlinarith
  apply (not_lt_of_ge (hps S b x z hz))
  apply pair_sum_negative S hS
  intro i hi j hj hij
  simp only [bne_self_eq_false, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    hz i hi, hz j hj]
  apply hbound _ _ _ _ (lo i hi) (hcap i hi) (lo j hj) (hcap j hj)
  · rw [← hz i hi, ← hz j hj, ← Complex.normSq_conj (z j), ← Complex.normSq_mul, sq]
    exact Complex.re_sq_le_normSq _
  · rw [show (z i * (starRingEnd ℂ) (z j)).re = ⟪v i, v j⟫ - x i * x j from hu _ _]
    by_cases h : b i = b j
    · simpa [h] using hsame i hi j hj hij h
    · simp [h]
      unfold x
      linarith only [hcross i hi j hj hij h]

end Dimer

namespace Dimer

/-- The real part of a complex power, as a polynomial in the real part and squared modulus. -/
noncomputable def C : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, w, _ => w
  | n + 2, w, r => 2 * w * C (n + 1) w r - r * C n w r

private theorem C_re_pow (n : ℕ) (z : ℂ) : C n z.re (Complex.normSq z) = (z ^ n).re := by
  induction n using Nat.twoStepInduction with
  | zero => simp [C]
  | one => simp [C]
  | more n h₀ h₁ =>
    rw [C, h₀, h₁, pow_succ z (n + 1), pow_succ z n]
    simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring

/-- The quadratic form is the sum of squares of the two weighted coordinate sums. -/
theorem kernel_nonneg {ι : Type*} (S : Finset ι) (z : ι → ℂ) (f : ι → ℝ) (n : ℕ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, f i * f j *
      C n (z i * star (z j)).re (Complex.normSq (z i) * Complex.normSq (z j)) := by
  calc
    0 ≤ (∑ i ∈ S, f i * (z i ^ n).re) ^ 2 + (∑ i ∈ S, f i * (z i ^ n).im) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = _ := by
      simp only [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, ← Complex.normSq_conj (z j), ← Complex.normSq_mul, C_re_pow,
        mul_pow, ← map_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring

/-- Evaluate a polynomial with integer coefficients in ascending order of degree. -/
noncomputable def horner (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: t => (a : ℝ) + x * horner x t

/-- A row with its sign bit set reverses the sign for points on opposite spheres. -/
noncomputable def K (b : Bool) (x y w : ℝ) : List (ℕ × Bool × List ℤ) → ℝ
  | [] => 0
  | (n, neg, f) :: t =>
    (if b && neg then (-1 : ℝ) else 1) * horner x f * horner y f *
      C n w ((1 - x ^ 2) * (1 - y ^ 2)) + K b x y w t

/-- Each row contributes a nonnegative quadratic form with a signed polynomial weight. -/
theorem K_nonneg (rows : List (ℕ × Bool × List ℤ)) {ι : Type} (S : Finset ι)
    (b : ι → Bool) (x : ι → ℝ) (z : ι → ℂ)
    (hz : ∀ i ∈ S, Complex.normSq (z i) = 1 - x i ^ 2) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, K (b i != b j) (x i) (x j) (z i * star (z j)).re rows := by
  induction rows with
  | nil => simp [K]
  | cons row t ih =>
    obtain ⟨n, neg, f⟩ := row
    simp only [K, Finset.sum_add_distrib]
    refine add_nonneg ?_ ih
    let g := fun i => (if b i && neg then (-1 : ℝ) else 1) * horner (x i) f
    refine le_of_le_of_eq (kernel_nonneg S z g n) ?_
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [hz i hi, hz j hj]
    congr 1
    cases neg <;> cases h : b i <;> cases k : b j <;> simp [g, h, k]

end Dimer

namespace Dimer
/-- Polynomial expressions in two axial coordinates and the transverse inner product. -/
inductive Poly where
  | con (z : ℤ)
  | x | y | w
  | add (u v : Poly)
  | mul (u v : Poly)
  | neg (u : Poly)

namespace Poly
def pw (p : Poly) : ℕ → Poly
  | 0 => .con 1
  | n+1 => .mul p (p.pw n)

noncomputable def ev (X Y W : ℝ) : Poly → ℝ
  | .con z => z
  | .x => X
  | .y => Y
  | .w => W
  | .add p q => ev X Y W p + ev X Y W q
  | .mul p q => ev X Y W p * ev X Y W q
  | .neg p => -ev X Y W p

lemma ev_pw (X Y W : ℝ) (p : Poly) (n : ℕ) :
    ev X Y W (p.pw n) = (ev X Y W p) ^ n := by
  induction n with
  | zero => simp [pw, ev]
  | succ n ih => rw [pw, ev, ih, pow_succ']

end Poly
end Dimer

namespace Dimer.Poly

/-- Encode the three exponents as distinct positions in a large integer. -/
def code (B : ℤ) : Poly → ℤ
  | .con z => z
  | .x => B
  | .y => B ^ 11
  | .w => B ^ 121
  | .add p q => code B p + code B q
  | .mul p q => code B p * code B q
  | .neg p => -code B p

/-- Sum of absolute coefficients before collecting like terms. -/
def mass : Poly → ℤ
  | .con z => |z|
  | .x | .y | .w => 1
  | .add p q => mass p + mass q
  | .mul p q => mass p * mass q
  | .neg p => mass p

/-- Upper bound on the combined degree of the two axial variables. -/
def deg : Poly → ℕ
  | .con _ | .w => 0
  | .x | .y => 1
  | .add p q => max (deg p) (deg q)
  | .mul p q => deg p + deg q
  | .neg p => deg p

end Dimer.Poly

namespace Dimer

/-- A single monomial with integer coefficient. Repeated powers are allowed. -/
structure Atom where
  i : ℕ
  j : ℕ
  k : ℕ
  c : ℤ

/-- Evaluation after encoding the exponents in radix eleven. -/
def Atom.code (a : Atom) (B : ℤ) : ℤ := a.c * B ^ (a.i + 11*a.j + 121*a.k)

/-- Evaluation at the three real arguments of the certificate. -/
noncomputable def Atom.val (a : Atom) (x y w : ℝ) : ℝ :=
  (a.c : ℝ) * x^a.i * y^a.j * w^a.k

/-- The first nonzero coefficient would be divisible by the base. -/
private lemma signed_digits (s : Finset ℕ) (c : ℕ → ℤ) {B : ℤ}
    (hb : ∀ n ∈ s, |c n| < B) (hz : ∑ n ∈ s, c n * B ^ n = 0) :
    ∀ n ∈ s, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hB : 0 < B := lt_of_le_of_lt (abs_nonneg _) (hb n hn)
    have hd : B ^ (n+1) ∣ ∑ j ∈ s.erase n, c j * B ^ j := by
      apply Finset.dvd_sum
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      rcases lt_or_gt_of_ne hne with h | h
      · rw [ih j h hj, zero_mul]
        exact dvd_zero _
      exact dvd_mul_of_dvd_right (pow_dvd_pow B h) _
    have hd' : B ∣ c n := by
      apply (mul_dvd_mul_iff_right (pow_ne_zero n hB.ne')).mp
      rw [← pow_succ']
      have hr := (s.sum_erase_add (fun j => c j * B ^ j) hn).trans hz
      rw [eq_neg_of_add_eq_zero_left hr, dvd_neg] at hd
      exact hd
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd'
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hB]
    exact hb n hn

/-- Group the signed coefficients by exponent before applying the digit bound. -/
private lemma grouped_zero {ι : Type*} (s : Finset ι) (d : ι → ℕ) (c : ι → ℤ) {B : ℤ}
    (hb : ∑ a ∈ s, |c a| < B) (hz : ∑ a ∈ s, c a * B ^ d a = 0) :
    ∀ n ∈ s.image d, ∑ a ∈ s with d a = n, c a = 0 := by
  have hmap : ∀ a ∈ s, d a ∈ s.image d := fun a ha => Finset.mem_image_of_mem d ha
  apply signed_digits (s.image d) (fun n => ∑ a ∈ s with d a = n, c a) (B := B)
  · intro n _
    apply lt_of_le_of_lt _ hb
    exact (Finset.abs_sum_le_sum_abs c _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _))
  · rw [← hz, ← Finset.sum_fiberwise_of_maps_to hmap (fun a => c a * B ^ d a)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]

/-- A vanishing integer encoding certifies the identity at every real input.
The two low digits must fit in 0 through 10. The remaining exponent is unrestricted. -/
theorem vanish (l : List Atom) (B : ℤ) (x y w : ℝ)
    (hb : (l.map (fun a => |a.c|)).sum < B)
    (hd : ∀ a ∈ l, a.i ≤ 10 ∧ a.j ≤ 10)
    (hz : (l.map (fun a => a.code B)).sum = 0) :
    (l.map (fun a => a.val x y w)).sum = 0 := by
  let s := Finset.univ (α := Fin l.length)
  let d := fun t => (l.get t).i + 11*(l.get t).j + 121*(l.get t).k
  let c := fun t => (l.get t).c
  rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn] at hb hz ⊢
  have hzero := grouped_zero s d c (B := B) hb hz
  have hmap : ∀ a ∈ s, d a ∈ s.image d := fun a ha => Finset.mem_image_of_mem d ha
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hn
  have ht' := hd _ (l.get_mem t)
  calc
    _ = ((∑ a ∈ s with d a = n, c a : ℤ) : ℝ) *
        x ^ (l.get t).i * y ^ (l.get t).j * w ^ (l.get t).k := by
      rw [Int.cast_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := hd _ (l.get_mem a)
      have he := (Finset.mem_filter.mp ha).2.trans ht.symm
      unfold d at he
      have hi : (l.get a).i = (l.get t).i := by omega
      have hj : (l.get a).j = (l.get t).j := by omega
      have hk : (l.get a).k = (l.get t).k := by omega
      simp only [Function.comp_apply, Atom.val, hi, hj, hk, c]
    _ = 0 := by rw [hzero n hn]; simp

end Dimer

namespace Dimer.Poly

private def timesAtom (t : Atom × Atom) : Atom :=
  ⟨t.1.i + t.2.i, t.1.j + t.2.j, t.1.k + t.2.k, t.1.c * t.2.c⟩

/-- Distribute multiplication over the two lists without collecting repeated monomials. -/
private lemma sum_timesAtom {R : Type*} [NonUnitalNonAssocSemiring R]
    (l r : List Atom) (f : Atom → R) (hm : ∀ a b, f (timesAtom (a, b)) = f a * f b) :
    (((l ×ˢ r).map timesAtom).map f).sum = (l.map f).sum * (r.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.product_cons, List.map_append, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons, add_mul]
    simp only [List.map_map, Function.comp_def, hm, List.sum_map_mul_left]

private lemma code_timesAtom (B : ℤ) (a b : Atom) :
    (timesAtom (a, b)).code B = a.code B * b.code B := by
  simp only [Atom.code, timesAtom, mul_add, pow_add]
  ring

private lemma val_timesAtom (x y w : ℝ) (a b : Atom) :
    (timesAtom (a, b)).val x y w = a.val x y w * b.val x y w := by
  simp only [Atom.val, timesAtom, Int.cast_mul, pow_add]
  ring

/-- One expansion witnesses the encoded value, real value, absolute mass and axial degree. -/
theorem expand (p : Poly) (B : ℤ) (x y w : ℝ) :
    ∃ l : List Atom, (l.map (fun a => a.code B)).sum = p.code B ∧
      (l.map (fun a => a.val x y w)).sum = p.ev x y w ∧
      (l.map (fun a => |a.c|)).sum = p.mass ∧ ∀ a ∈ l, a.i + a.j ≤ p.deg := by
  induction p with
  | con c =>
    exact ⟨[⟨0, 0, 0, c⟩], by simp [Atom.code, Atom.val, code, ev, mass, deg]⟩
  | x => exact ⟨[⟨1, 0, 0, 1⟩], by simp [Atom.code, Atom.val, code, ev, mass, deg]⟩
  | y => exact ⟨[⟨0, 1, 0, 1⟩], by simp [Atom.code, Atom.val, code, ev, mass, deg]⟩
  | w => exact ⟨[⟨0, 0, 1, 1⟩], by simp [Atom.code, Atom.val, code, ev, mass, deg]⟩
  | add p q hp hq =>
    obtain ⟨l, lc, lv, lm, ld⟩ := hp
    obtain ⟨r, rc, rv, rm, rd⟩ := hq
    refine ⟨l ++ r, ?_, ?_, ?_, ?_⟩
    · rw [List.map_append, List.sum_append, lc, rc, code]
    · rw [List.map_append, List.sum_append, lv, rv, ev]
    · rw [List.map_append, List.sum_append, lm, rm, mass]
    intro a ha
    rw [deg]
    exact (List.mem_append.mp ha).elim (fun h => le_max_of_le_left (ld a h))
      (fun h => le_max_of_le_right (rd a h))
  | mul p q hp hq =>
    obtain ⟨l, lc, lv, lm, ld⟩ := hp
    obtain ⟨r, rc, rv, rm, rd⟩ := hq
    refine ⟨(l ×ˢ r).map timesAtom, ?_, ?_, ?_, ?_⟩
    · rw [sum_timesAtom l r _ (code_timesAtom B), lc, rc, code]
    · rw [sum_timesAtom l r _ (val_timesAtom x y w), lv, rv, ev]
    · rw [sum_timesAtom l r (fun a => |a.c|) (fun a b => abs_mul a.c b.c), lm, rm, mass]
    intro a ha
    obtain ⟨⟨b, c⟩, h, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hb, hc⟩ := List.mem_product.mp h
    simp only [timesAtom, deg]
    rw [add_add_add_comm]
    exact Nat.add_le_add (ld b hb) (rd c hc)
  | neg p hp =>
    obtain ⟨l, lc, lv, lm, ld⟩ := hp
    refine ⟨l.map (fun a => {a with c := -a.c}), ?_, ?_, ?_, ?_⟩
    · rw [code, ← lc, List.sum_neg]
      simp [Function.comp_def, Atom.code]
    · rw [ev, ← lv, List.sum_neg]
      simp [Function.comp_def, Atom.val]
    · simpa [Function.comp_def, mass] using lm
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ld b hb

end Dimer.Poly

namespace Dimer

/-- With no carries and no overlapping exponents, one integer test proves the identity. -/
theorem zero_ev (p : Poly) (B : ℤ) (hz : p.code B = 0) (hm : p.mass < B) (hd : p.deg ≤ 10)
    (x y w : ℝ) : Poly.ev x y w p = 0 := by
  obtain ⟨l, hc, hv, ha, hdeg⟩ := p.expand B x y w
  rw [← hv]
  refine vanish l B x y w (ha.trans_lt hm) ?_ (hc.trans hz)
  intro a h
  have := (hdeg a h).trans hd
  omega

/-- On the unit cube the absolute mass bounds the magnitude of a polynomial. -/
theorem ev_le_mass (p : Poly) (x y w : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hw : |w| ≤ 1) :
    |Poly.ev x y w p| ≤ (p.mass : ℝ) := by
  induction p with
  | con c => simp [Poly.ev, Poly.mass]
  | x => simpa [Poly.ev, Poly.mass] using hx
  | y => simpa [Poly.ev, Poly.mass] using hy
  | w => simpa [Poly.ev, Poly.mass] using hw
  | add p q hp hq =>
    rw [Poly.ev, Poly.mass, Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    rw [Poly.ev, Poly.mass, Int.cast_mul, abs_mul]
    exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)
  | neg p hp =>
    rw [Poly.ev, Poly.mass, abs_neg]
    exact hp

end Dimer

namespace Dimer

/-- Stop at the last coefficient so a constant does not acquire a spurious degree. -/
def hornerPoly (p : Poly) : List ℤ → Poly
  | [] => .con 0
  | [a] => .con a
  | a :: b :: t => .add (.con a) (.mul p (hornerPoly p (b :: t)))

private lemma ev_hornerPoly (X Y W : ℝ) (p : Poly) (f : List ℤ) :
    Poly.ev X Y W (hornerPoly p f) = horner (Poly.ev X Y W p) f := by
  induction f with
  | nil => simp [hornerPoly, Poly.ev, horner]
  | cons a t ih =>
    cases t with
    | nil => simp [hornerPoly, Poly.ev, horner]
    | cons b t => rw [horner, hornerPoly, Poly.ev, Poly.ev, Poly.ev, ih]

/-- Polynomial syntax for the angular factor. -/
def Cpoly (u r : Poly) : ℕ → Poly
  | 0 => .con 1
  | 1 => u
  | n + 2 => .add (.mul (.mul (.con 2) u) (Cpoly u r (n + 1))) (.neg (.mul r (Cpoly u r n)))

private lemma ev_Cpoly (X Y W : ℝ) (u r : Poly) (n : ℕ) :
    Poly.ev X Y W (Cpoly u r n) = C n (Poly.ev X Y W u) (Poly.ev X Y W r) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Cpoly, C, Poly.ev]
  | one => simp [Cpoly, C]
  | more n h₀ h₁ =>
    rw [Cpoly, C]
    simp only [Poly.ev, h₀, h₁, Int.cast_ofNat, sub_eq_add_neg]

/-- Express the signed kernel as a polynomial in arbitrary coordinate expressions. -/
def Kpoly (b : Bool) (p q u : Poly) : List (ℕ × Bool × List ℤ) → Poly
  | [] => .con 0
  | (n, neg, f) :: t =>
    .add (.mul (.mul (.mul (.con (if b && neg then -1 else 1)) (hornerPoly p f))
      (hornerPoly q f)) (Cpoly u (.mul (.add (.con 1) (.neg (p.pw 2)))
        (.add (.con 1) (.neg (q.pw 2)))) n)) (Kpoly b p q u t)

/-- Evaluation of the certificate expression recovers the signed kernel exactly. -/
theorem ev_Kpoly (X Y W : ℝ) (b : Bool) (p q u : Poly) (rows : List (ℕ × Bool × List ℤ)) :
    Poly.ev X Y W (Kpoly b p q u rows) =
      K b (Poly.ev X Y W p) (Poly.ev X Y W q) (Poly.ev X Y W u) rows := by
  induction rows with
  | nil => simp [Kpoly, Poly.ev, K]
  | cons row t ih =>
    obtain ⟨n, neg, f⟩ := row
    rw [Kpoly, K]
    simp only [Poly.ev, ev_hornerPoly, ev_Cpoly, Poly.ev_pw, ih, Int.cast_ite, Int.cast_neg,
      Int.cast_one, sub_eq_add_neg]

end Dimer

namespace Dimer

/-- Rows give frequency, odd parity under exchange of centres, and ascending coefficients. -/
def rows : List (ℕ × Bool × List ℤ) := [
  (0, false, [4742672, 5082191, -7078083, 3379905, -7925178, 2694644]),
  (0, false, [-1813046, -19332118, 10746949, 18518868, -12711570, 7267190]),
  (0, false, [-3128908, 13675767, 28964763, -25848040, -24820646, 15218125]),
  (0, true, [392768, 546120, 995380, 1059051, 1605619, 1129795]),
  (0, true, [2761619, -6078469, 2419801, -2997328, 2889422, -1450412]),
  (0, true, [6419391, -8304155, -7640663, 4819578, -5953410, 12456987]),
  (0, true, [6564222, -1884305, -28791640, 14902172, 20057203, -18478494]),
  (0, true, [-3915095, -15655743, 19440489, 36700749, -16801451, -18724034]),
  (1, false, [11509032, -2371815, 1564090, -1622947, 440966]),
  (1, false, [-6398956, -16337230, 11613982, -6820530, 12840571]),
  (1, false, [-1646395, -19475720, 17111396, 25847413, -27347146]),
  (1, false, [2937444, -22014251, -34193496, 24822500, 17566970]),
  (1, true, [7640107, -13600030, 1271127, -5157488, 3675912]),
  (1, true, [10016792, -6306383, -27825889, 18684152, -8314368]),
  (1, true, [-6202715, -18649308, 29526225, 30594962, -23390145]),
  (2, false, [1227565, -606375, -1366490, -2430996]),
  (2, false, [11714454, -191164, 3959649, 3737299]),
  (2, false, [-3655597, -21565980, 13715572, -4176325]),
  (2, false, [1638873, -18681561, -23281766, 18574337]),
  (2, true, [9123446, -12240719, -694321, -7188083]),
  (2, true, [-818110, 13184417, 3597516, -23837877]),
  (2, true, [-8417690, -8311539, 31424500, 434353]),
  (3, false, [9638657, -1393481, -1339301]),
  (3, false, [2135070, -274740, 15651475]),
  (3, false, [-2975425, -20623096, 43876]),
  (3, true, [3357237, 1827445, 1841992]),
  (3, true, [-8251295, 10998034, 4127745]),
  (3, true, [-4029203, -9207594, 16478556]),
  (4, false, [-6919755, 1823287]),
  (4, false, [2668950, 10129221]),
  (4, true, [-5533006, -2198707]),
  (4, true, [-3528445, 8879269]),
  (5, false, [3881271]),
  (5, true, [3400759])]

/-- A monomial in the elementary symmetric functions and the transverse product. -/
def mon (i j k : ℕ) : Poly :=
  .mul ((Poly.add .x .y).pw i) (.mul ((Poly.mul .x .y).pw j) (Poly.w.pw k))

def coeffs : List Poly → List ℤ → Poly
  | u :: us, c :: cs => .add (.mul (.con c) u) (coeffs us cs)
  | _, _ => .con 0

def sqs : List Poly → Poly
  | [] => .con 0
  | u :: us => .add (u.pw 2) (sqs us)

def basis3 : List Poly := [
  mon 0 0 0, mon 1 0 0, mon 2 0 0, mon 3 0 0, mon 0 1 0, mon 1 1 0, mon 0 0 1,
  mon 1 0 1]

def basis4 : List Poly := [
  mon 0 0 0, mon 1 0 0, mon 2 0 0, mon 3 0 0, mon 4 0 0, mon 0 1 0, mon 1 1 0,
  mon 2 1 0, mon 0 2 0, mon 0 0 1, mon 1 0 1, mon 2 0 1, mon 0 1 1, mon 0 0 2]

def basis5 : List Poly := [
  mon 0 0 0, mon 1 0 0, mon 2 0 0, mon 3 0 0, mon 4 0 0, mon 5 0 0, mon 0 1 0,
  mon 1 1 0, mon 2 1 0, mon 3 1 0, mon 0 2 0, mon 1 2 0, mon 0 0 1, mon 1 0 1,
  mon 2 0 1, mon 3 0 1, mon 0 1 1, mon 1 1 1, mon 0 0 2, mon 1 0 2]

def basis10 : List Poly := [
  mon 0 0 0, mon 1 0 0, mon 2 0 0, mon 3 0 0, mon 4 0 0, mon 5 0 0, mon 6 0 0,
  mon 7 0 0, mon 8 0 0, mon 9 0 0, mon 10 0 0, mon 0 1 0, mon 1 1 0, mon 2 1 0,
  mon 3 1 0, mon 4 1 0, mon 5 1 0, mon 6 1 0, mon 7 1 0, mon 8 1 0, mon 0 2 0,
  mon 1 2 0, mon 2 2 0, mon 3 2 0, mon 4 2 0, mon 5 2 0, mon 6 2 0, mon 0 3 0,
  mon 1 3 0, mon 2 3 0, mon 3 3 0, mon 4 3 0, mon 0 4 0, mon 1 4 0, mon 2 4 0,
  mon 0 5 0, mon 0 0 1, mon 1 0 1, mon 2 0 1, mon 3 0 1, mon 4 0 1, mon 5 0 1,
  mon 6 0 1, mon 7 0 1, mon 8 0 1, mon 0 1 1, mon 1 1 1, mon 2 1 1, mon 3 1 1,
  mon 4 1 1, mon 5 1 1, mon 6 1 1, mon 0 2 1, mon 1 2 1, mon 2 2 1, mon 3 2 1,
  mon 4 2 1, mon 0 3 1, mon 1 3 1, mon 2 3 1, mon 0 4 1, mon 0 0 2, mon 1 0 2,
  mon 2 0 2, mon 3 0 2, mon 4 0 2, mon 5 0 2, mon 6 0 2, mon 0 1 2, mon 1 1 2,
  mon 2 1 2, mon 3 1 2, mon 4 1 2, mon 0 2 2, mon 1 2 2, mon 2 2 2, mon 0 3 2,
  mon 0 0 3, mon 1 0 3, mon 2 0 3, mon 3 0 3, mon 4 0 3, mon 0 1 3, mon 1 1 3,
  mon 2 1 3, mon 0 2 3, mon 0 0 4, mon 1 0 4, mon 2 0 4, mon 0 1 4, mon 0 0 5]

def oneRows : Bool → List Poly
  | false => [coeffs basis5 [-224351, -193986, 2553380, 3586866, 2534472, 2424495, -6222780, -1720371, -11761191, -17111725, -15686073, -2328909, -3013, 1959226, -1638156, -5858591, 524935, 8253918, -884405, -4975370],
      coeffs basis5 [-269222, -3238651, -2594410, 13857641, 13382911, -115173, 5279421, -45828957, -51757582, 3899685, 32465382, -1049575, -153879, -1073092, 1399957, 4646840, -1426993, -16116392, -496754, -1278905]]
  | true => [coeffs basis5 [-1929829, -5212148, -423154, 6515390, 1611376, -1441252, -1767164, -12657232, -1247691, 1748448, 16727500, 24596565, -2578402, -4585822, 11045028, 16321029, -21608125, -47643466, 4112024, 6880865],
      coeffs basis5 [-885979, 1224342, 4562772, 7730069, 5192841, 1685051, -18985500, -30199451, -7554636, 10014671, -44534661, -66679450, 989103, -5200568, -6243178, 7244672, -4855426, -37948521, -941397, -12646377]]

def nearRows : Bool → List Poly
  | false => [coeffs basis4 [-565922, 1517121, 2122145, 9394568, 7968718, -7784525, -22168404, -29017960, -3527547, -11658, 8306456, 1510057, -5068079, -398044],
      coeffs basis4 [-1682870, -7422518, -1673407, -896901, 3906946, 32325645, -17423152, -10383406, 85393707, -12486889, -17921074, 20519446, 5867621, -9900053],
      coeffs basis4 [-21201299, -1922008, -23021796, -3817769, 1568284, -43794806, 35663788, 6001829, 6733403, -110179847, 6345092, -2245783, -122867102, -94070807]]
  | true => [coeffs basis4 [9135372, 64167641, 48609027, -3159544, -294314, -52669595, -28925058, 2627584, -110976557, 65767457, 92864097, 3203551, 97152887, 48491202]]

def gramRows : Bool → List Poly
  | false => []
  | true => [coeffs basis3 [612734, 4769788, -3314245, -15953795, 6257248, 51241417, 2596870, 201554]]

def difRows : Bool → List Poly
  | false => [coeffs basis4 [3274077, -2235957, -13811249, -1063394, 8594160, 11019229, -1429974, -26894241, 3888930, -2816640, 3870514, 8152425, -10186673, -439100],
      coeffs basis4 [-3559419, 2411896, 9941408, 1398921, -1613448, -15831908, -41858635, -23938003, 8177207, 6224538, -5054288, -16052756, 22004175, -1867857]]
  | true => [coeffs basis4 [-1375236, -3052919, -2077817, 1719546, 791328, -4250964, -14842356, -6188681, 773815, 2464591, -166920, -5022138, 5207529, 4313967],
      coeffs basis4 [-2724246, 565857, 20083597, 12931593, -7622398, -3498896, -11341997, 25635582, 18514783, -637854, -684458, -1111157, -1721600, -2443963],
      coeffs basis4 [-9783055, -178613, 17601363, 1074531, -4325562, -56760692, -1009232, 37160606, -84402696, 1795077, 2288156, -1586581, 2466993, 8880781]]

def highRows : Bool → List Poly
  | false => [coeffs basis4 [396484, 5080656, 9063725, 2924205, -1738965, -7808325, -324602, 10950221, -12869517, 384703, 277347, -554673, 3611348, 835209],
      coeffs basis4 [-763990, -11363927, -13760728, -8405054, -4117497, -15001333, 7464597, 17198548, -2080632, -4515859, -5264061, 4084330, -33174968, -5228331],
      coeffs basis4 [-828837, -1193551, -9074555, -10517731, -2904321, 42897341, 66656086, 26776780, -9309808, 6000063, 14907608, 7089989, 14185437, 5002343]]
  | true => [coeffs basis4 [1114432, 2340918, 1729537, 716888, 710652, 3672853, 3764456, -1045640, -671659, 1002199, 5169476, 6559876, -14834155, -1465832],
      coeffs basis4 [-1139125, -7819522, -15400865, -11426567, -3309244, 20772784, 29700655, 15006206, -11354483, -804037, -3092313, -3105160, 5799169, 65912],
      coeffs basis4 [-1817799, -13502837, -26286704, -11007582, 5780815, 31151911, 12869181, -47332777, 85768659, -1528772, -4943607, -3034474, 1677337, -7455]]

def capRows : Bool → List Poly
  | false => [coeffs basis4 [-785638, -2526975, 5372044, 12534875, 5261513, -3008657, -1481670, 1784790, -5930309, -912894, -1371350, 288024, -3730730, -270372],
      coeffs basis4 [-389709, -4990529, -3686550, 17379946, 16659865, 6103382, -57845536, -70396702, 38214778, 574577, 954755, -352314, 3167496, -189867]]
  | true => [coeffs basis4 [345353, 1623881, -6231112, -17152171, -9744368, -7019839, 16486911, 25728115, -21101400, -195435, -1714971, -1352605, -842574, 1047462]]

def offset : Bool → ℤ
  | false => -100000739931264
  | true => -100000096256783

/-- All nonconstant terms left after adding the sums of squares. -/
def residual : Bool → Poly
  | false => coeffs basis10 [
      0, -413393475, 2125374724, -316271550, -891808766, 224657008, -355388874,
      65783155, 166506323, -35799318, -33075448, -4882602938, 2758030566, 2787736124,
      -2299028648, 2561958126, -506227518, -1370777172, 366021074, 336263560, -2074438365,
      2240715525, -5870771639, 2811181118, 3524630502, -1326930634, -1145999202, 4952574114,
      -3388164288, -4946315260, 1878689798, 1707830956, 6305183032, -728099083, -703292311,
      1783304256, 2303923166, 800399532, -2344664206, -896473096, 371330578, -5292138,
      -9558246, -29445506, 16991454, 5555262772, 813873518, -3021908388, 389970774,
      106863282, -32834690, -76878248, 11014161122, -1620459306, -3890212390, 368260654,
      546868296, 7961756798, 1853058798, 85716062, 2492688752, 2781629592, -132544997,
      -2661780335, 172175215, -11030177, -23352664, 38021864, 5551066132, -3136971590,
      -992355734, 95865494, 335594798, 1460973889, -580498516, 22325570, 366833504,
      -3922327210, -1244920418, 2739310404, -41917072, 129896888, -7189664746, -1090442042,
      -344854842, -3358575480, -1096475997, 11435601, -185172566, -2142660608, 2072102796]
  | true => coeffs basis10 [
      0, 1230498787, 364008292, -2012107660, -574457596, 1529525111, -363584529,
      41362469, 144500137, -51892320, -32364769, -433559038, 3190126046, 606962759,
      -6197061836, 2606897153, -544193702, -1137722500, 555184250, 363385286, 4203773290,
      5704171960, -6491582696, 366902791, 3201648456, -1689045321, -1341147539, 8744446877,
      2724744932, -4444509948, 1548779840, 1776020916, 3370212225, -911102773, -1120276450,
      -101509281, 945511498, 1488798964, -1777896209, -1730327660, 1206710435, -223481952,
      -137911874, 1883216, -14593180, 6231242874, 6285270996, -8294342016, -1844620194,
      226794590, -68000010, 99140886, 15025950761, 6151839492, -6299861698, 516010598,
      -24495016, 17278428458, 2244616130, 84079636, 4533464123, 140843801, -2922265692,
      -406353580, 2182507374, -230165627, -112082024, -31669676, -4067545353, -4717985016,
      3432019359, -255289862, 23787045, -7469106557, 410234855, -30463360, -2076924849,
      -1238645663, -2131774414, 2002516249, -104426638, -48462435, -7840280084, -3311586898,
      -63866964, -4250163441, -724384198, 1001610084, -9364747, 2641198752, 409765116]

def radial (p : Poly) : Poly := .add (.con 1) (.neg (p.pw 2))

def near (b : Bool) : Poly :=
  if b then
    .add (.mul (.add (.con 1) (.neg .x)) (.add (.con 1) (.neg .y))) (.neg .w)
  else
    .add (.con 1) (.neg (.mul (.con 2) (.add (.mul .x .y) .w)))

def gram : Poly := .add (.mul (radial .x) (radial .y)) (.neg (Poly.w.pw 2))

def high : Poly := .mul (.add (.con 1) (.neg (.mul (.con 2) .x)))
  (.add (.con 1) (.neg (.mul (.con 2) .y)))

def cap : Poly := .add (.con 1) (.neg (.add .x .y))

def sos (b : Bool) : Poly :=
  .add (sqs (oneRows b))
  (.add (.mul (near b) (sqs (nearRows b)))
  (.add (.mul gram (sqs (gramRows b)))
  (.add (.mul ((Poly.add .x (.neg .y)).pw 2) (sqs (difRows b)))
  (.add (.mul high (sqs (highRows b)))
        (.mul cap (sqs (capRows b)))))))

def lhs (b : Bool) : Poly :=
  .add (.add (.mul (.con 42) (Kpoly b .x .y .w rows))
    (Kpoly false .x .x (radial .x) rows)) (Kpoly false .y .y (radial .y) rows)

/-- The expression whose formal coefficients must all vanish. -/
def identityGap (b : Bool) : Poly :=
  .add (.add (lhs b) (sos b)) (.neg (.add (.con (offset b)) (residual b)))

def base : ℤ := 10 ^ 30

theorem check_code (b : Bool) : (identityGap b).code base = 0 := by
  cases b <;> decide +kernel

theorem check_mass (b : Bool) : (identityGap b).mass < base := by
  cases b <;> decide +kernel

theorem check_deg (b : Bool) : (identityGap b).deg ≤ 10 := by
  cases b <;> decide +kernel

theorem check_margin (b : Bool) : offset b + (residual b).mass < 0 := by
  cases b <;> decide +kernel

end Dimer

namespace Dimer

private lemma sqs_nonneg (x y w : ℝ) (l : List Poly) : 0 ≤ Poly.ev x y w (sqs l) := by
  induction l with
  | nil => simp [sqs, Poly.ev]
  | cons a l ih =>
    rw [sqs, Poly.ev, Poly.ev_pw]
    exact add_nonneg (sq_nonneg _) ih

/-- The factors multiplying the squares are precisely packing, Gram and cap constraints. -/
private lemma sos_nonneg (b : Bool) (x y w : ℝ) (hx : x ≤ 1/2) (hy : y ≤ 1/2)
    (hg : w ^ 2 ≤ (1 - x ^ 2) * (1 - y ^ 2))
    (hn : if b then w ≤ (1 - x) * (1 - y) else w ≤ 1/2 - x * y) :
    0 ≤ Poly.ev x y w (sos b) := by
  have hn' : 0 ≤ Poly.ev x y w (near b) := by
    cases b <;> simp [near, Poly.ev] at hn ⊢ <;> linarith
  have hg' : 0 ≤ Poly.ev x y w gram := by
    simp only [gram, radial, Poly.ev, Poly.ev_pw, Int.cast_one, ← sub_eq_add_neg]
    exact sub_nonneg.mpr hg
  have hh : 0 ≤ Poly.ev x y w high := by
    simp only [high, Poly.ev, Int.cast_one, Int.cast_ofNat]
    exact mul_nonneg (by linarith) (by linarith)
  have hc : 0 ≤ Poly.ev x y w cap := by
    simp only [cap, Poly.ev, Int.cast_one]
    linarith
  simp only [sos, Poly.ev, Poly.ev_pw]
  exact add_nonneg (sqs_nonneg _ _ _ _) (add_nonneg (mul_nonneg hn' (sqs_nonneg _ _ _ _))
    (add_nonneg (mul_nonneg hg' (sqs_nonneg _ _ _ _))
    (add_nonneg (mul_nonneg (sq_nonneg _) (sqs_nonneg _ _ _ _))
    (add_nonneg (mul_nonneg hh (sqs_nonneg _ _ _ _)) (mul_nonneg hc (sqs_nonneg _ _ _ _))))))

private lemma residual_neg (b : Bool) (x y w : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hw : |w| ≤ 1) : (offset b : ℝ) + Poly.ev x y w (residual b) < 0 := by
  have hl := (le_abs_self _).trans (ev_le_mass (residual b) x y w hx hy hw)
  apply lt_of_le_of_lt (add_le_add_right hl _)
  exact_mod_cast check_margin b

/-- For every pair of distinct sites the off-diagonal contribution pays for both diagonals. -/
theorem pair_bound (b : Bool) (x y w : ℝ) (hxl : -1 ≤ x) (hx : x ≤ 1/2)
    (hyl : -1 ≤ y) (hy : y ≤ 1/2) (hg : w ^ 2 ≤ (1 - x ^ 2) * (1 - y ^ 2))
    (hn : if b then w ≤ (1 - x) * (1 - y) else w ≤ 1/2 - x * y) :
    42 * K b x y w rows + K false x x (1 - x ^ 2) rows + K false y y (1 - y ^ 2) rows < 0 := by
  have hwy : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hw : w ^ 2 ≤ 1 := by
    nlinarith only [hg, mul_nonneg (sq_nonneg x) hwy, sq_nonneg y]
  have hnres := residual_neg b x y w (abs_le.mpr ⟨hxl, by linarith⟩)
    (abs_le.mpr ⟨hyl, by linarith⟩) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  have hid := zero_ev (identityGap b) base (check_code b) (check_mass b) (check_deg b) x y w
  simp only [identityGap, lhs, radial, Poly.ev, ev_Kpoly, Poly.ev_pw, Int.cast_one,
    Int.cast_ofNat, ← sub_eq_add_neg] at hid
  linarith only [hid, hnres, sos_nonneg b x y w hx hy hg hn]

end Dimer

theorem OMA.solution : OMA.R_touching_close_packed_atoms_share_four_neighbours_R1.H1 :=
  Dimer.geometry (Dimer.aggregate (fun b x y w => Dimer.K b x y w Dimer.rows)
    (Dimer.K_nonneg Dimer.rows) Dimer.pair_bound)
