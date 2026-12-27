import OMAReductions.R_touching_close_packed_atoms_share_four_neighbours_R1

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Flatley and Theil, Conjecture 2.2, https://arxiv.org/abs/1407.0692

/-!
# Two touching twelve-coordinated atoms cannot have exactly one common neighbour

With one common neighbour the two shells would give 21 distinct sites outside the two
centres. Reflect one shell, tag the sites by shell and write each point as its axial
coordinate and a transverse complex coordinate. A signed angular kernel has nonnegative
total sum, since each row contributes a squared norm. On each ordered pair of distinct
sites the kernel times 40 plus the two diagonal values is strictly negative. Summing
would make the total negative.

The pair inequality is certified by sums of squares with integer coefficients found by
semidefinite optimization. The tables below are witnesses. Lean checks the polynomial
identities by a bounded base expansion and bounds the residual on the whole cube.
Only the one-common-neighbour case of the conjecture is treated here.
-/

-- Source: @nlhoahiep, reduction R1, https://github.com/lefttosolve2/open-math-agents/pull/353457
-- Adapted from our zero-neighbour case, https://github.com/lefttosolve2/open-math-agents/pull/376733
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

/-- A single shared neighbour leaves 21 exterior contacts after removing the two centres. -/
theorem geometry
    (h : ∀ (S : Finset (EuclideanSpace ℝ (Fin 3))) (e : EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3) → Bool)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      S.card = 21 → ‖e‖ = 1 → (∀ p ∈ S, ‖v p‖ = 1) →
      (∀ p ∈ S, ⟪v p, e⟫ ≤ 1/2) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → b p = b q → ⟪v p, v q⟫ ≤ 1/2) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → b p ≠ b q →
        ⟪v p, v q⟫ ≤ 1 - ⟪v p, e⟫ - ⟪v q, e⟫ + 2 * ⟪v p, e⟫ * ⟪v q, e⟫) → False) :
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (P Q : Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 → u ∈ P → (0 : EuclideanSpace ℝ (Fin 3)) ∈ Q →
      (∀ p ∈ P, ‖p‖ = 1) → (∀ q ∈ Q, dist q u = 1) →
      (∀ q ∈ Q, ‖q‖ = 1 → q ∈ P) → (∀ p ∈ P, dist p u = 1 → p ∈ Q) →
      (∀ a ∈ P ∪ Q, ∀ b ∈ P ∪ Q, a ≠ b → 1 ≤ dist a b) →
      P.ncard = 12 → Q.ncard = 12 → (P ∩ Q).ncard ≠ 1 := by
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
  have hcard : S.card = 21 := by
    have hu := Set.ncard_union_add_ncard_inter P Q fp fq
    rw [Set.ncard_eq_toFinset_card _ (fp.union fq), hint, hP, hQ] at hu
    rw [show S = (T.erase e).erase 0 from rfl, Finset.card_erase_of_mem h0T,
      Finset.card_erase_of_mem heT]
    change T.card + 1 = 12 + 12 at hu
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

/-- In the ordered pairs off the diagonal each endpoint occurs 20 times in each role. -/
private lemma pair_sum_negative {ι : Type*} (S : Finset ι) (hS : S.card = 21)
    (A : ι → ι → ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 40 * A i j + A i i + A j j < 0) :
    ∑ i ∈ S, ∑ j ∈ S, A i j < 0 := by
  classical
  have row (i : ι) (hi : i ∈ S) :
      ∑ j ∈ S, (40 * A i j + A i i + A j j) < 42 * A i i := by
    have hn : (S.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi, hS]
      decide
    obtain ⟨k, hk⟩ := hn
    calc
      _ < ∑ j ∈ S, if i = j then 42 * A i i else 0 := by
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
      40 * F b x y w + F false x x (1 - x ^ 2) + F false y y (1 - y ^ 2) < 0) :
    ∀ (S : Finset (EuclideanSpace ℝ (Fin 3))) (e : EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3) → Bool)
      (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      S.card = 21 → ‖e‖ = 1 → (∀ p ∈ S, ‖v p‖ = 1) →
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
  (0, false, [4826710, 334839961, 268679088, 247180020, 56911926, -211021309]),
  (0, false, [367539281, 412823898, -552006586, 280416137, -634574300, 117948720]),
  (0, false, [-149631739, -1492822306, 1007867658, 1592956108, -1143536705, 468579179]),
  (0, false, [-250504868, 1177116686, 2413495890, -2526306262, -2345472091, 1343251578]),
  (0, true, [91338829, 47595302, 28313639, 13732668, 5059828, 240044]),
  (0, true, [-238626940, 411822749, -74515175, 317940207, -25214954, 276147480]),
  (0, true, [-13177790, -267911802, 324671320, 158934321, 493823414, 337865143]),
  (0, true, [526126160, -664673595, -654042598, 353726257, -583782895, 808827340]),
  (0, true, [-538290937, -81381125, 2691283022, -845238520, -2337348349, 1142159576]),
  (0, true, [-206440288, -1311060623, 1215358235, 3855870296, -1091325757, -2434311248]),
  (1, false, [127955280, 402934821, 426259443, 433220641, 395991271]),
  (1, false, [901882923, -217678368, 86048702, -152846131, 4663082]),
  (1, false, [493867332, 1251225870, -994388240, 543156348, -956573021]),
  (1, false, [-61595719, -2045819552, 680495612, 2878919352, -1780497666]),
  (1, false, [-284682692, 1261751837, 3321509088, -1695658453, -2912204265]),
  (1, true, [-177125424, 656378593, -274575925, -197877471, -1050248772]),
  (1, true, [616076242, -851367782, -59607921, -662532139, -495573309]),
  (1, true, [-753783316, 581689201, 2262729366, -1835145560, 244861520]),
  (1, true, [-502488762, -1506408885, 2707269192, 2788120820, -2089817485]),
  (2, false, [553272844, -199101881, -221330365, -400686031]),
  (2, false, [-749202605, -212369370, -568793728, -614793061]),
  (2, false, [-276026434, -1690688273, 1237726520, -224727549]),
  (2, false, [161276218, -1585294854, -1768646959, 1987392007]),
  (2, true, [697879465, -1085481595, -28077606, -452227305]),
  (2, true, [-378403287, 561342714, 1577741318, -2029303133]),
  (2, true, [-583897016, -1071571834, 2213712500, 1533578244]),
  (3, false, [784085272, -106753311, -20276359]),
  (3, false, [-32331230, 51218351, -1519906788]),
  (3, false, [227232015, 1659279173, 51081299]),
  (3, true, [298736879, 152172921, 125013904]),
  (3, true, [-590898030, 1001484848, 192971776]),
  (3, true, [-399288701, -547963228, 1621159059]),
  (4, false, [-549504164, 109958514]),
  (4, false, [171132129, 855211853]),
  (4, true, [-445297679, -142601276]),
  (4, true, [-243365726, 759952483]),
  (5, false, [295629985]),
  (5, true, [259015407])]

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
  | false => [coeffs basis5 [1763387, -46027837, -192823550, 82844311, 291224763, 54474080, 458718965, -546578850, -1244569345, -351424039, 1831312986, 1688622337, -59979594, -189806527, 244184820, 544374863, -425606623, -1431821438, 19735031, 104561848]]
  | true => [coeffs basis5 [-7185490, -68223931, -99791518, 19375653, -262073925, -365319377, 261809628, -23499381, 1063999741, 1543701650, 847089470, 154644112, -68496468, -34318766, 329626359, 274558833, -434958024, -591407630, 88469560, 283149545],
      coeffs basis5 [-79231700, -65590207, 12531779, 1056338583, 923750519, -45515903, -1043540900, -4094332113, -2847916524, 678376328, -189108464, -976506833, 2847602, -461169046, -184931724, 892069136, -903903434, -3941163559, -42167763, -874064271],
      coeffs basis5 [-82836700, -297196579, -352634215, -96070787, 469464309, 440025670, 2246331685, 1258801050, -3933704446, -4284879949, 7171563697, 9392110840, -265074469, -118871101, 1198343906, 995412195, -1514098938, -2106153584, 361393972, 1119628425]]

def nearRows : Bool → List Poly
  | false => [coeffs basis4 [13149800, 40736550, -15654634, 432641112, 296814268, -421477394, -985578825, -1555203541, -620951032, 137877086, 368810540, -459734140, -6109891, 28888531],
      coeffs basis4 [-140716749, -292647150, -53064002, 246975651, 338592168, 587571862, -1217000829, -740749940, 2622391100, -655387584, -516443837, 822524934, -415932848, -464463882],
      coeffs basis4 [-1942416074, -50669611, -488788949, -98112657, 36865140, -5592727366, 2753773510, 92129265, -2666479976, -8432331748, 442476601, -56919111, -11747827245, -7015624050]]
  | true => [coeffs basis4 [735486793, 5366835509, 4165915202, -389613787, -11927794, -5150520086, -2985016086, 30189141, -10754739416, 5091906398, 7508177156, 423912043, 7761565231, 3605161345]]

def gramRows : Bool → List Poly
  | false => []
  | true => [coeffs basis3 [169878308, 652248099, -700276042, -1992954701, 1179609054, 5874237019, 269835283, 82488293]]

def difRows : Bool → List Poly
  | false => [coeffs basis4 [-199760353, -112516979, 753318195, 814435146, 148901842, -1005877881, -595539671, 562373153, -1156897459, -104158586, 151956412, 324485547, -373785634, 34964299],
      coeffs basis4 [-145105460, -349364621, 7604052, 1163901667, 954204944, -377862897, -4239360824, -4116391569, 1619660654, -75721095, 39580547, 132185009, -163026200, 62289560]]
  | true => [coeffs basis4 [-203088127, 42271776, 934328343, 252246118, -551249078, -822890458, 915505368, 2725868394, -1224344280, -22965270, 38087360, -2840491, -7934054, 114864440],
      coeffs basis4 [-949807693, -647066919, 1551700452, 1854902182, 550107424, -4587964900, -6253195868, -1581963288, -3571803262, 291346454, 156948577, -542796902, 550103702, 975921759]]

def highRows : Bool → List Poly
  | false => [coeffs basis4 [-8989542, -142585791, -384577257, -281804424, -28511817, 175329500, -42474764, -213192517, -30205139, 9296028, 13626463, -9782067, 50669216, -7534981],
      coeffs basis4 [55112191, 227640031, 111243444, -237718019, -164250466, 13605922, -78801348, -701476, -62678899, -270913755, -957965742, -700492272, 87319566, -77294387],
      coeffs basis4 [-18931272, -145317188, -35848130, 68260467, 26444847, 600693098, 1005658181, -202930735, 2308747284, -159122785, -311145822, -3646455, -910138531, -130231364],
      coeffs basis4 [-68842863, -251646207, -672777363, -1238006127, -773800403, 983414793, 4065407175, 3418693794, -1578008894, 25631630, 78293253, 19110017, 288408051, 62799032]]
  | true => [coeffs basis4 [268913884, 927766050, 1142874892, 347581659, -73351710, -226528330, 551936477, 676566670, -456223618, 183896620, 871273566, 1119903781, -2639535130, -205041531],
      coeffs basis4 [-122529699, -152484923, 193262802, -412135873, -772547356, -749773152, 2033375493, 4077986475, -3315481542, -39029976, -312319359, -594503623, 1724838807, 125773767],
      coeffs basis4 [-102105728, -694584378, -1926005879, -1720759468, -302841238, 4697125398, 6306369357, 579498679, 3284205800, -122602832, -261704163, 67981509, -875563034, -9134898]]

def capRows : Bool → List Poly
  | false => [coeffs basis4 [71835301, 257527500, -275638969, -1224563932, -749543068, -90716718, 1977341079, 2146304219, -1193914208, 14859579, -12736386, -43505972, 16404689, 20513236]]
  | true => [coeffs basis4 [74273943, 167749361, -410696439, -990795428, -464869852, -81428495, 891360707, 920612729, -700720245, -2451172, 28512140, 43430325, -80278099, -5809584]]

def offset : Bool → ℤ
  | false => -9999986790955339
  | true => -9999982683651761

/-- All nonconstant terms left after adding the sums of squares. -/
def residual : Bool → Poly
  | false => coeffs basis10 [
      0, 12722341639, -27917196976, -41496819624, 29689455112, 3845686009, -30475638546,
      -8509439764, 21358211605, 6100305384, -4016579627, 132011164210, 40849927978, -356080254634,
      28676301490, 370786605142, 64754782224, -173371021262, -55764017254, 40161946566, 401591393468,
      36055852188, -879762489580, -111998407323, 417113924955, 153191343931, -146901144902, 633159293126,
      -108461270114, -607953438712, -127439921048, 228874064866, 502446049986, 72077124830, -119696205385,
      99292623482, 79296707282, -9879510082, -31825242738, 41190587998, -4445820248, 1576149466,
      -622880544, -997010416, 263354924, -144243068894, 70745723792, 143348894500, 25646279098,
      -125873500, 8927179870, -4320436206, -427195391358, -432848426206, 245987784524, 2811077312,
      10428180880, -694150370564, 95652544518, -8859899232, -288915800224, -123930183649, -209074505459,
      90410245432, 120480269350, 2876272167, 4001816428, -1108732873, -426674360610, -62599353982,
      452775177662, 2712498362, 3376100276, -838791098362, -163311714935, 30901842742, -496522286836,
      -188623831422, 98006431112, 49939336494, 5562717122, 860221752, 36641392748, -128895029700,
      27465732980, 206375460280, 127720911356, 198516659724, 6772180417, 249804307966, 108776058590]
  | true => coeffs basis10 [
      0, 8750470172, -144247059227, 19827954234, 154495574974, -37808192009, -28517786745,
      -9972201013, 13911190586, 4591222518, -4281173829, 233837950883, -101056104448, -480747961965,
      140453092336, 182813393882, 68930247418, -132493018269, -35513843062, 42306818370, 165473349596,
      74308947385, -221323086861, -241808416071, 381231534444, 101007877596, -144563849497, -329122450030,
      278109632784, -352227483606, -133015550320, 217028041489, -151512636486, 162088693433, -137786906617,
      96286611846, 35285773435, -51380519436, 33146340173, 22021787394, 24451192184, 22173867464,
      10792291171, -3558983758, 683464866, 28833315788, 77747035126, -145239184476, -83825447490,
      -46248742558, 17981590972, -1044291704, 198237647698, -40707965328, -34490014906, -49553079144,
      -17323093937, 282876942230, 199885641984, 17594645218, -38601686128, -182862207786, -113969029948,
      263041017580, 117776891648, 18734521456, 13795666220, 720972966, -537230132894, -215878283554,
      84181377378, -14217998732, 4160725603, -343094118180, -171922846794, -12381626011, -130967806571,
      -102831574366, -2642342612, 130576925278, 12620060466, 3995549489, -361063240240, -52857884394,
      13401117566, -201794279467, 201321394979, 106107293679, 3317407253, 169458074327, 135861519615]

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
  .add (.add (.mul (.con 40) (Kpoly b .x .y .w rows))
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
    40 * K b x y w rows + K false x x (1 - x ^ 2) rows + K false y y (1 - y ^ 2) rows < 0 := by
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

theorem OMA.solution : OMA.R_touching_close_packed_atoms_share_four_neighbours_R1.H2 :=
  Dimer.geometry (Dimer.aggregate (fun b x y w => Dimer.K b x y w Dimer.rows)
    (Dimer.K_nonneg Dimer.rows) Dimer.pair_bound)
