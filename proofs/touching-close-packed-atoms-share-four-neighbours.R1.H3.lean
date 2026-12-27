import OMAReductions.R_touching_close_packed_atoms_share_four_neighbours_R1

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Flatley and Theil, Conjecture 2.2, https://arxiv.org/abs/1407.0692
-- The polynomial verifier extends our zero-contact case, https://github.com/lefttosolve2/open-math-agents/pull/376733

/-!
# Two touching twelve-coordinated atoms cannot have exactly two common neighbours

Removing the centres would leave nine sites on each side and two on the common
circle. Reflect one side and double the transverse coordinate on the common circle.
The signed angular kernel has a nonnegative total, since each harmonic row contributes
a squared norm. Each site allocates its diagonal value among the other nineteen sites.
The counts let us use different allocations for ordinary and common sites.

The integer tables certify that every pair contributes a strictly negative amount
after these allocations. They cover ordinary pairs on the same side, ordinary pairs
on different sides, mixed pairs and pairs on the common circle. Lean checks the
sum of squares identities by bounded integer encoding and controls every residual
on the full domain. Numerical optimization only supplied the witness.
-/

namespace Dimer

/-- Common sites use twice the transverse coordinate and a dummy axial coordinate. -/
noncomputable def rad (c : Bool) (x : ℝ) : ℝ := if c then 3 else 1 - x^2

noncomputable def limit (c d b : Bool) (x y : ℝ) : ℝ :=
  if c then (if d then 1 else 1-y)
  else (if d then 1-x else if b then (1-x)*(1-y) else 1/2-x*y)

/-- The Bool functions record the shell and membership in the common circle respectively. -/
def Config {ι : Type} (S : Finset ι) (b c : ι → Bool) (x : ι → ℝ) (z : ι → ℂ) : Prop :=
  S.card = 20 ∧ (S.filter (fun i => c i = true)).card = 2 ∧
  (∀ t : Bool, (S.filter (fun i => c i = false ∧ b i = t)).card = 9) ∧
  (∀ i ∈ S, -1 ≤ x i ∧ x i ≤ 1/2 ∧ (c i = true → x i = 0)) ∧
  (∀ i ∈ S, Complex.normSq (z i) = rad (c i) (x i)) ∧
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (z i * star (z j)).re ≤ limit (c i) (c j) (b i != b j) (x i) (x j))

def Exclusion : Prop :=
  ∀ (S : Finset (EuclideanSpace ℝ (Fin 3))) (b c : EuclideanSpace ℝ (Fin 3) → Bool)
    (x : EuclideanSpace ℝ (Fin 3) → ℝ) (z : EuclideanSpace ℝ (Fin 3) → ℂ),
    Config S b c x z → False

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

-- Source: @nlhoahiep, reduction R1, https://github.com/lefttosolve2/open-math-agents/pull/353457
-- Adapted from our one-neighbour case, https://github.com/lefttosolve2/open-math-agents/pull/376872
-- Reflection and numerical SDP idea: @Harry-Jing, Left to Solve parent board note 3102558.

namespace Dimer
open scoped RealInnerProductSpace

/-- The shell tags count the common circle once, even though its two sites belong to both shells. -/
private lemma tag_counts {α : Type*} [DecidableEq α] (A B : Finset α)
    (ha : A.card = 11) (hb : B.card = 11) (hi : (A ∩ B).card = 2)
    (b c : α → Bool) (hb' : ∀ i, b i = true ↔ i ∈ B)
    (hc' : ∀ i, c i = true ↔ i ∈ A ∧ i ∈ B) :
    (A ∪ B).card = 20 ∧ ((A ∪ B).filter (fun i => c i = true)).card = 2 ∧
    (∀ t : Bool, ((A ∪ B).filter (fun i => c i = false ∧ b i = t)).card = 9) := by
  refine ⟨by have := Finset.card_union_add_card_inter A B; omega, ?_, ?_⟩
  · rw [show (A ∪ B).filter (fun i => c i = true) = A ∩ B by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, hc', Finset.mem_inter]
      tauto]
    exact hi
  intro t
  cases t
  · rw [show (A ∪ B).filter (fun i => c i = false ∧ b i = false) = A \ B by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
        ← Bool.not_eq_true, hc', hb']
      tauto, Finset.card_sdiff, Finset.inter_comm, ha, hi]
  · rw [show (A ∪ B).filter (fun i => c i = false ∧ b i = true) = B \ A by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
        ← Bool.not_eq_true, hc', hb']
      tauto, Finset.card_sdiff, hb, hi]

/-- The second shell uses distance along the bond measured from the second centre. -/
private noncomputable def axial (b c : Bool) (t : ℝ) : ℝ :=
  if c then 0 else if b then 1 - t else t

private noncomputable def transverse (c : Bool) (z : ℂ) : ℂ := if c then z + z else z

private lemma site_coords (b c : Bool) (t n : ℝ) (z : ℂ)
    (hn : n = if b then 2*t else 1) (hc : c = true → t = 1/2)
    (hz : Complex.normSq z = n - t*t) (hl : 1 ≤ n) (hr : 2*t ≤ n) :
    (-1 ≤ axial b c t ∧ axial b c t ≤ 1/2 ∧ (c = true → axial b c t = 0)) ∧
    Complex.normSq (transverse c z) = rad c (axial b c t) := by
  have hpos := Complex.normSq_nonneg z
  cases c
  · cases b <;> simp [axial, transverse, rad] at hn ⊢ <;> constructor
    all_goals first | constructor <;> nlinarith | nlinarith
  · have h := hc rfl
    have hn' : n = 1 := by cases b <;> simp at hn <;> linarith
    have hz' : Complex.normSq (z + z) = 3 := by
      rw [← two_mul, map_mul]
      norm_num
      nlinarith
    simp [axial, transverse, rad, hz']

/-- In raw coordinates the transverse dot product is u − tr. Doubling the common
coordinates clears all denominators in the mixed and circle bounds. -/
private lemma pair_coords (a b c d : Bool) (t r u n m : ℝ) (z w : ℂ)
    (hn : n = if a then 2*t else 1) (hm : m = if b then 2*r else 1)
    (hc : c = true → t = 1/2) (hd : d = true → r = 1/2)
    (hz : (z * star w).re = u - t*r) (hu : 2*u ≤ n + m - 1) :
    (transverse c z * star (transverse d w)).re ≤
      limit c d (a != b) (axial a c t) (axial b d r) := by
  cases c <;> cases d <;> simp at hc hd <;>
    simp only [transverse, Bool.false_eq_true, if_false, if_true, star_add, add_mul,
      mul_add, Complex.add_re, hz] <;>
    cases a <;> cases b <;> simp [limit, axial, *] at hn hm ⊢ <;> linarith

/-- Unit shell membership fixes the squared radius. The common circle is in the midplane. -/
private lemma shell_site {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e p : E) (b c : Bool) (he : ‖e‖ = 1)
    (hp : b = false → ‖p‖ = 1) (hq : b = true → dist p e = 1)
    (hc : c = true → ‖p‖ = 1 ∧ dist p e = 1) (hl : 1 ≤ ‖p‖) (hr : 1 ≤ dist p e) :
    (‖p‖^2 = if b then 2*⟪p, e⟫ else 1) ∧ (c = true → ⟪p, e⟫ = 1/2) ∧
    1 ≤ ‖p‖^2 ∧ 2*⟪p, e⟫ ≤ ‖p‖^2 := by
  have h : dist p e ^ 2 = ‖p‖^2 - 2*⟪p, e⟫ + 1 := by
    rw [dist_eq_norm, norm_sub_sq_real, he, one_pow]
  refine ⟨?_, ?_, by nlinarith, by nlinarith⟩
  · cases b
    · simp [hp rfl]
    · rw [hq rfl] at h
      simp only [if_true]
      linarith
  · intro h'
    rw [(hc h').1, (hc h').2] at h
    linarith

private lemma tagged_exclusion (h : Exclusion) (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1)
    (A B : Finset (EuclideanSpace ℝ (Fin 3))) (ha : A.card = 11) (hb : B.card = 11)
    (hi : (A ∩ B).card = 2) (hp : ∀ p ∈ A, ‖p‖ = 1) (hq : ∀ p ∈ B, dist p e = 1)
    (hf : ∀ p ∈ A ∪ B, 1 ≤ ‖p‖ ∧ 1 ≤ dist p e)
    (hs : ∀ p ∈ A ∪ B, ∀ q ∈ A ∪ B, p ≠ q → 1 ≤ dist p q) : False := by
  classical
  let b := fun p => decide (p ∈ B)
  let c := fun p => decide (p ∈ A ∧ p ∈ B)
  obtain ⟨hS, hC, hT⟩ := tag_counts A B ha hb hi b c
    (fun _ => decide_eq_true_iff) (fun _ => decide_eq_true_iff)
  have info (p) (hm : p ∈ A ∪ B) :=
    shell_site e p (b p) (c p) he
      (fun hn => hp p ((Finset.mem_union.mp hm).resolve_right (of_decide_eq_false hn)))
      (fun hy => hq p (of_decide_eq_true hy))
      (fun hy => ⟨hp p (of_decide_eq_true hy).1, hq p (of_decide_eq_true hy).2⟩)
      (hf p hm).1 (hf p hm).2
  obtain ⟨z, hz⟩ := plane e he
  have data (p) (hm : p ∈ A ∪ B) :=
    site_coords (b p) (c p) ⟪p, e⟫ (‖p‖^2) (z p) (info p hm).1 (info p hm).2.1
      (by simpa only [Complex.mul_conj, Complex.ofReal_re, real_inner_self_eq_norm_sq]
            using hz p p)
      (info p hm).2.2.1 (info p hm).2.2.2
  refine h (A ∪ B) b c (fun p => axial (b p) (c p) ⟪p, e⟫) (fun p => transverse (c p) (z p))
    ⟨hS, hC, hT, fun p hm => (data p hm).1, fun p hm => (data p hm).2, ?_⟩
  intro p hpm q hqm hpq
  refine pair_coords _ _ _ _ _ _ ⟪p, q⟫ _ _ _ _ (info p hpm).1 (info q hqm).1
    (info p hpm).2.1 (info q hqm).2.1 (hz p q) ?_
  have hd := pow_le_pow_left₀ zero_le_one (hs p hpm q hqm hpq) 2
  rw [dist_eq_norm, norm_sub_sq_real] at hd
  linarith only [hd]

/-- Removing the two centres leaves nine exclusive neighbours on each side and two common sites. -/
theorem geometry (h : Exclusion) : OMA.R_touching_close_packed_atoms_share_four_neighbours_R1.H3 := by
  classical
  intro e P Q he heP h0Q hp hq _ _ hsep hP hQ hi
  have fp := Set.finite_of_ncard_pos (show 0 < P.ncard by omega)
  have fq := Set.finite_of_ncard_pos (show 0 < Q.ncard by omega)
  let A := fp.toFinset.erase e
  let B := fq.toFinset.erase 0
  have hnP : (0 : EuclideanSpace ℝ (Fin 3)) ∉ P := fun hm => by simpa using hp 0 hm
  have hnQ : e ∉ Q := fun hm => by simpa using hq e hm
  have hm (p) (hm : p ∈ A ∪ B) : p ≠ 0 ∧ p ≠ e ∧ p ∈ P ∪ Q := by
    simp only [A, B, Finset.mem_union, Finset.mem_erase, Set.Finite.mem_toFinset] at hm
    rcases hm with ⟨hne, ha⟩ | ⟨hne, hb⟩
    · exact ⟨fun h0 => hnP (h0 ▸ ha), hne, Or.inl ha⟩
    · exact ⟨hne, fun h0 => hnQ (h0 ▸ hb), Or.inr hb⟩
  apply tagged_exclusion h e he A B
  · unfold A
    rw [Finset.card_erase_of_mem (fp.mem_toFinset.mpr heP),
      ← Set.ncard_eq_toFinset_card P fp, hP]
  · unfold B
    rw [Finset.card_erase_of_mem (fq.mem_toFinset.mpr h0Q),
      ← Set.ncard_eq_toFinset_card Q fq, hQ]
  · have hh : A ∩ B = (fp.inter_of_left Q).toFinset := by
      ext p
      simp only [A, B, Finset.mem_inter, Finset.mem_erase, Set.Finite.mem_toFinset,
        Set.mem_inter_iff]
      exact ⟨fun h' => ⟨h'.1.2, h'.2.2⟩,
        fun h' => ⟨⟨fun he' => hnQ (he' ▸ h'.2), h'.1⟩, fun h0 => hnP (h0 ▸ h'.1), h'.2⟩⟩
    rw [hh, ← Set.ncard_eq_toFinset_card _ (fp.inter_of_left Q), hi]
  · exact fun p ha => hp p (fp.mem_toFinset.mp (Finset.mem_erase.mp ha).2)
  · exact fun p hb => hq p (fq.mem_toFinset.mp (Finset.mem_erase.mp hb).2)
  · exact fun p ha => ⟨by simpa using hsep p (hm p ha).2.2 0 (Or.inr h0Q) (hm p ha).1,
      hsep p (hm p ha).2.2 e (Or.inl heP) (hm p ha).2.1⟩
  · exact fun p ha q hb => hsep p (hm p ha).2.2 q (hm q hb).2.2

end Dimer

namespace Dimer

/-- Split the diagonal value among all other sites, according to the two tags. -/
noncomputable def pay (F : Bool → Bool → Bool → ℝ → ℝ → ℝ → ℝ) (p q : ℝ → ℝ)
    (s : ℝ) (c d b : Bool) (x : ℝ) : ℝ :=
  if c then (if d then F true true false 0 0 3 - 18 * s else s)
  else if d then (F false false false x x (1-x^2) - 8*p x - 9*q x)/2
  else if b then q x else p x

end Dimer

namespace Dimer

/-- Include the diagonal payment on both sides to count over the full set. -/
private lemma sum_pay {ι : Type*} (S : Finset ι) (b c : ι → Bool)
    (hc : (S.filter (fun j => c j = true)).card = 2)
    (hb : ∀ a : Bool, (S.filter (fun j => c j = false ∧ b j = a)).card = 9)
    (F : Bool → Bool → Bool → ℝ → ℝ → ℝ → ℝ) (p q : ℝ → ℝ) (s : ℝ)
    (d t : Bool) (x : ℝ) (hx : d = true → x = 0) :
    ∑ j ∈ S, pay F p q s d (c j) (t != b j) x =
      F d d false x x (rad d x) + pay F p q s d d false x := by
  let f := fun a u => pay F p q s d a u x
  have split_row (j : ι) :
      pay F p q s d (c j) (t != b j) x =
        (if c j = true then f true false else 0) +
        (if c j = false ∧ b j = t then f false false else 0) +
        (if c j = false ∧ b j = (!t) then f false true else 0) := by
    cases t <;> cases h : b j <;> cases g : c j <;> simp [f, pay]
  simp only [split_row, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, hc, hb, Nat.cast_ofNat]
  cases d with
  | false => simp [f, pay, rad]; ring
  | true => rw [hx rfl]; simp [f, pay, rad]; ring

/-- On summing the off-diagonal inequalities both payment terms recover a diagonal sum. -/
private lemma pair_sum_negative {ι : Type*} (S : Finset ι) (hS : 1 < S.card)
    (A P : ι → ι → ℝ)
    (hP : ∀ i ∈ S, ∑ j ∈ S, P i j = A i i + P i i)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * A i j + P i j + P j i < 0) :
    ∑ i ∈ S, ∑ j ∈ S, A i j < 0 := by
  classical
  have row (i : ι) (hi : i ∈ S) :
      ∑ j ∈ S, (2 * A i j + P i j + P j i) < 2 * A i i + P i i + P i i := by
    have hn : (S.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
      omega
    rw [← Finset.sum_erase_add _ _ hi]
    apply add_lt_of_neg_left
    refine Finset.sum_neg ?_ hn
    intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    exact h i hi j hmem hne.symm
  have total := Finset.sum_lt_sum_of_nonempty
    (Finset.card_pos.mp (show 0 < S.card by omega)) row
  have htot := Finset.sum_congr rfl hP
  have rev : ∑ i ∈ S, ∑ j ∈ S, P j i = ∑ i ∈ S, ∑ j ∈ S, P i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total htot
  linarith only [total, htot, rev]

/-- The two ordinary classes of nine and the two common sites force a negative sum. -/
theorem aggregate (F : Bool → Bool → Bool → ℝ → ℝ → ℝ → ℝ) (p q : ℝ → ℝ) (s : ℝ)
    (hpos : ∀ {ι : Type} (S : Finset ι) (b c : ι → Bool) (x : ι → ℝ) (z : ι → ℂ),
      (∀ i ∈ S, Complex.normSq (z i) = rad (c i) (x i)) →
      0 ≤ ∑ i ∈ S, ∑ j ∈ S, F (c i) (c j) (b i != b j) (x i) (x j) (z i * star (z j)).re)
    (hbound : ∀ (c d b : Bool) (x y w : ℝ), -1 ≤ x → x ≤ 1/2 → -1 ≤ y → y ≤ 1/2 →
      (c = true → x = 0) → (d = true → y = 0) →
      w^2 ≤ rad c x * rad d y → w ≤ limit c d b x y →
      2 * F c d b x y w + pay F p q s c d b x + pay F p q s d c b y < 0) : Exclusion := by
  intro S b c x z h
  obtain ⟨hS, hc, hb, hx, hz, hlim⟩ := h
  apply not_lt_of_ge (hpos S b c x z hz)
  let P := fun i j => pay F p q s (c i) (c j) (b i != b j) (x i)
  apply pair_sum_negative S (by omega) _ P
  · intro i hi
    simp only [P, bne_self_eq_false, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, hz i hi]
    exact sum_pay S b c hc hb F p q s (c i) (b i) (x i) (hx i hi).2.2
  · intro i hi j hj hij
    obtain ⟨hxi, hxi', hi0⟩ := hx i hi
    obtain ⟨hyj, hyj', hj0⟩ := hx j hj
    simp only [P]
    rw [bne_comm (a := b j) (b := b i)]
    refine hbound _ _ _ _ _ _ hxi hxi' hyj hyj' hi0 hj0 ?_ (hlim i hi j hj hij)
    rw [← hz i hi, ← hz j hj, ← Complex.normSq_conj (z j), ← Complex.normSq_mul, sq]
    exact Complex.re_sq_le_normSq _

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

/-- A common site has no preferred shell, so its odd weight vanishes. -/
noncomputable def markWeight (c neg : Bool) (x : ℝ) (f : List ℤ) (g : ℤ) : ℝ :=
  if c then (if neg then 0 else (g : ℝ)) else horner x f

/-- A row with its sign bit set reverses the sign for points on opposite spheres. -/
noncomputable def K (c d b : Bool) (x y w : ℝ) : List (ℕ × Bool × List ℤ × ℤ) → ℝ
  | [] => 0
  | (n, neg, f, g) :: t =>
    (if b && neg then (-1 : ℝ) else 1) * markWeight c neg x f g * markWeight d neg y f g *
      C n w (rad c x * rad d y) + K c d b x y w t

theorem K_symm (c d b : Bool) (x y w : ℝ) (rows : List (ℕ × Bool × List ℤ × ℤ)) :
    K c d b x y w rows = K d c b y x w rows := by
  induction rows with
  | nil => rfl
  | cons row t ih =>
    obtain ⟨n, neg, f, g⟩ := row
    rw [K, K, ih, mul_comm (rad c x) (rad d y), mul_right_comm _ (markWeight c neg x f g)]

theorem K_common (c b : Bool) (x y w : ℝ) (rows : List (ℕ × Bool × List ℤ × ℤ)) :
    K c true b x y w rows = K c true false x y w rows := by
  induction rows with
  | nil => rfl
  | cons row t ih =>
    obtain ⟨n, neg, f, g⟩ := row
    cases neg <;> simp [K, markWeight, ih]

/-- Each row contributes a nonnegative quadratic form with a signed polynomial weight. -/
theorem K_nonneg (rows : List (ℕ × Bool × List ℤ × ℤ)) {ι : Type} (S : Finset ι)
    (b c : ι → Bool) (x : ι → ℝ) (z : ι → ℂ)
    (hz : ∀ i ∈ S, Complex.normSq (z i) = rad (c i) (x i)) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, K (c i) (c j) (b i != b j) (x i) (x j) (z i * star (z j)).re rows := by
  induction rows with
  | nil => simp [K]
  | cons row t ih =>
    obtain ⟨n, neg, f, g⟩ := row
    simp only [K, Finset.sum_add_distrib]
    refine add_nonneg ?_ ih
    let a := fun i => (if b i && neg then (-1 : ℝ) else 1) * markWeight (c i) neg (x i) f g
    refine le_of_le_of_eq (kernel_nonneg S z a n) ?_
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [hz i hi, hz j hj]
    congr 1
    cases neg <;> cases h : b i <;> cases k : b j <;> simp [a, h, k]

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
  | .y => B ^ 17
  | .w => B ^ 289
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

/-- Evaluation after encoding the exponents in radix seventeen. -/
def Atom.code (a : Atom) (B : ℤ) : ℤ := a.c * B ^ (a.i + 17*a.j + 289*a.k)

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
The two low digits must fit in 0 through 16. The remaining exponent is unrestricted. -/
theorem vanish (l : List Atom) (B : ℤ) (x y w : ℝ)
    (hb : (l.map (fun a => |a.c|)).sum < B)
    (hd : ∀ a ∈ l, a.i ≤ 16 ∧ a.j ≤ 16)
    (hz : (l.map (fun a => a.code B)).sum = 0) :
    (l.map (fun a => a.val x y w)).sum = 0 := by
  let s := Finset.univ (α := Fin l.length)
  let d := fun t => (l.get t).i + 17*(l.get t).j + 289*(l.get t).k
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
theorem zero_ev (p : Poly) (B : ℤ) (hz : p.code B = 0) (hm : p.mass < B) (hd : p.deg ≤ 16)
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

lemma ev_hornerPoly (X Y W : ℝ) (p : Poly) (f : List ℤ) :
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

def markPoly (c neg : Bool) (p : Poly) (f : List ℤ) (g : ℤ) : Poly :=
  if c then .con (if neg then 0 else g) else hornerPoly p f

def markedRadPoly (c : Bool) (p : Poly) : Poly :=
  if c then .con 3 else .add (.con 1) (.neg (p.pw 2))

private lemma ev_markPoly (X Y W : ℝ) (c neg : Bool) (p : Poly) (f : List ℤ) (g : ℤ) :
    Poly.ev X Y W (markPoly c neg p f g) = markWeight c neg (Poly.ev X Y W p) f g := by
  cases c <;> simp [markPoly, markWeight, Poly.ev, ev_hornerPoly]

private lemma ev_markedRadPoly (X Y W : ℝ) (c : Bool) (p : Poly) :
    Poly.ev X Y W (markedRadPoly c p) = rad c (Poly.ev X Y W p) := by
  cases c <;> simp [markedRadPoly, rad, Poly.ev, Poly.ev_pw, sub_eq_add_neg]

/-- Express the signed kernel as a polynomial in arbitrary coordinate expressions. -/
def Kpoly (c d b : Bool) (p q u : Poly) : List (ℕ × Bool × List ℤ × ℤ) → Poly
  | [] => .con 0
  | (n, neg, f, g) :: t =>
    .add (.mul (.mul (.mul (.con (if b && neg then -1 else 1)) (markPoly c neg p f g))
      (markPoly d neg q f g)) (Cpoly u (.mul (markedRadPoly c p) (markedRadPoly d q)) n))
      (Kpoly c d b p q u t)

/-- Evaluation recovers the signed kernel exactly. -/
theorem ev_Kpoly (X Y W : ℝ) (c d b : Bool) (p q u : Poly) (rows : List (ℕ × Bool × List ℤ × ℤ)) :
    Poly.ev X Y W (Kpoly c d b p q u rows) =
      K c d b (Poly.ev X Y W p) (Poly.ev X Y W q) (Poly.ev X Y W u) rows := by
  induction rows with
  | nil => simp [Kpoly, Poly.ev, K]
  | cons row t ih =>
    obtain ⟨n, neg, f, g⟩ := row
    rw [Kpoly, K]
    simp only [Poly.ev, ev_markPoly, ev_Cpoly, ev_markedRadPoly, ih, Int.cast_ite,
      Int.cast_neg, Int.cast_one]

end Dimer

namespace Dimer

/-- Frequencies, sign bits, ordinary polynomial weights and common-site weights. -/
def rows : List (ℕ × Bool × List ℤ × ℤ) := [
  (0, false, [711818994287, -7802205048831, -24731860693041, 74870750923492, 170311745302659, -133491440830383, -349355222287594, -71630783883367, 64909757171415], 7004059493),
  (0, false, [-294830774128, -1944046843115, 19761481294522, 26292993002192, -128624948435217, -95684120807627, 195757118915671, 76739849910761, -83280524529525], -2770516766),
  (0, false, [-6632482993060, 12322194951878, 63341605766170, -58509312434936, -84897029780535, 64683065045384, 33026791908009, -27131727374961, -21160113535933], 81651022749),
  (0, false, [2965349334554, 44150961391647, 7015937030060, -46836687625240, 4613720634676, -42367692705138, -43897074327840, 33390727917143, 34642165375309], 686131846721),
  (0, false, [-9347145774618, -9953922292068, 1553666045610, -11219094604163, 44771998383206, 9523560555331, -35664598403003, -17276292182231, 3790412449714], 192619423642),
  (0, true, [120637161745, 121030523927, 3526961476756, -7986619156842, -82843050236769, -39235552510102, 255354289742917, 346578726641402, 122954173288470], 0),
  (0, true, [-1020106670426, -3532001881507, 37885462452498, 41591701088782, -185708514479866, -134348642059254, 203667431454467, 16057347178378, -136811537528054], 0),
  (0, true, [1731775328719, 13873211242994, -27114824925222, -91176765226055, 58461497459958, 155595935949936, -46316852965795, -162963992447916, -73803147649071], 0),
  (0, true, [4652127112704, -15282703717272, -37739795646291, 25505199209301, 45964066885916, 17202004505559, -15055002722408, -51269937991514, -17144667383920], 0),
  (0, true, [5861020262054, 24445296997067, -53370480330449, -26712649686929, 44884142342674, -57593700656198, -23049758936759, 74865977037707, 50147921979530], 0),
  (0, true, [12841240553492, -5080424930340, -16961605645795, 13201103892976, -46881966481780, 655372995802, 63739862065473, 32927735557671, -3855670342906], 0),
  (1, false, [341028453134, -1169465313919, -15184690383817, 629943279964, 103286980404226, 70470511720511, -151407260339358, -136860730938758], -50222496901),
  (1, false, [955177783309, -18849250084849, -33843716351682, 154725281001691, 152655365068464, -303991589704590, -208564621438227, 93306232700340], 218967356753),
  (1, false, [5772528766573, 6182237230423, -60279599136125, -14653740403893, 76852733185135, 10955812997903, -33587607260518, -47078967789905], -152449997041),
  (1, false, [15469239435950, -32534390325005, -40066147281306, 67228943486127, -24014382340550, -3100781750199, 66277223658434, 42083033097588], -779285531550),
  (1, false, [-7411029398203, 24525153757207, -18438378472163, 16626786118201, -16863742841216, -38042220998115, -2906280779394, 21977275649664], 352300367909),
  (1, false, [15921299852955, 46179439290176, 21645567107325, -1433228300957, -4686317393357, -51709558459734, -36319725391811, 3889854433103], 21474494929182),
  (1, true, [1708564794234, 1683772473180, -48835543418996, -30653596907690, 178929605457741, 139106461915483, -58443176971727, -25711324067724], 0),
  (1, true, [1044047604115, 8717285186527, -25256403916251, -132159178743878, 60279031428713, 396830978439377, 77823263080285, -175197155616927], 0),
  (1, true, [-4664176566175, -36546558402189, 52607972364096, 82211943507574, -60968501049002, 11040614184010, 39082418258419, 13032730311494], 0),
  (1, true, [-21385092296369, 3224898596457, 64747822201927, -9031938301101, 41944103550525, 39927829166200, -48551789758701, -49484918249805], 0),
  (1, true, [-11374270440013, 20891775125514, -8329371070646, 26577676651112, 487193785960, -23452197072685, -13477131472507, 8822143171758], 0),
  (2, false, [826098189147, -4741992970149, -38143282087879, 33649277237909, 208142160426451, 13273044267003, -162769520932102], -62712935199),
  (2, false, [-39645541782, -18482385575286, -13333904184051, 111577140505013, 67484226624979, -134905473037688, -80193618952813], 157522396823),
  (2, false, [10100711774654, -13854855889873, -48666016021378, 46825554821026, -111449263424, 5405211220256, 8780249840345], -321716093984),
  (2, false, [-11203234483355, 33539177115100, -10243658357628, 307313753534, 4970475734273, -26850158575767, -30513627885511], 402171857819),
  (2, false, [16008837274899, 38350341100033, 21233610811336, 17584098852257, 7005935802961, -35905915302761, -23282381305180], 10665455932080),
  (2, true, [-2270244814898, -5040973750174, 62991192708636, 54515855623161, -220567460652040, -142918178874687, 100168909831231], 0),
  (2, true, [-500593364189, -22202787779452, 8046321869024, 59493298133015, 3301369133873, 13492991827613, -7568043846205], 0),
  (2, true, [-11738926134328, -16862099475795, 60391852153762, -1332814862899, 21121413626385, 43515917288847, 22469454259489], 0),
  (2, true, [-18605166525176, 19830152939286, 10768805459072, 20647624461113, 31117051208147, 4323097207551, -17787672940107], 0),
  (3, false, [208225708788, 977587992291, -9133091816645, -14392732165010, 51220216970190, 69840537956984], -28381355735),
  (3, false, [192058692908, -18245820037811, -13209035775661, 116076926680526, 60652004349616, -93781376569574], 23404403030),
  (3, false, [4348928376999, -2401811030412, -29062679828397, 12850938201248, 6037568675962, 18688772542491], -89732587695),
  (3, false, [9558711546849, -28155660299977, 4162767765683, -1201035850007, -3910003029403, 6159921319933], -245827082741),
  (3, false, [14698288858007, 26598868791857, 18464004481668, 24538969457915, 7767650755627, -10557761339280], 4594721281752),
  (3, true, [400574892183, -5872460321905, -8913342096658, 59094621736170, 25730328159865, -84503872471221], 0),
  (3, true, [-2073497916826, -1553292489904, 48054606869459, 42305962565295, -124340307047454, -123718183685439], 0),
  (3, true, [-5619533891050, -17745218126821, 40013472006129, 5099333355648, 14537670076544, 18319886344310], 0),
  (3, true, [-16573330462551, 13861933751077, 11475516701478, 16136804236030, 31283680197027, 17756968713534], 0),
  (4, false, [428936871166, -3625476278462, -17916564666822, 29541576583850, 79224157579507], -11303946090),
  (4, false, [-1573403349317, -15266439749513, 6160213618549, 56998640820498, 21687903495991], 64234369841),
  (4, false, [5592709219234, -16476068641432, 2493951641500, -6448741002082, -9707863368865], -109913012716),
  (4, false, [-11286838279251, -13509916232609, -12416496199299, -19140100647750, -7130922157863], -1650667601407),
  (4, true, [-1580793349021, 3272329779339, 37112445636314, -6653766496093, -85241393523044], 0),
  (4, true, [-2279608976474, -7657325555393, 26244749856695, 7424798429103, -11206298069228], 0),
  (4, true, [-11484056463852, 7931267204544, 7533099889415, 14180219567824, 14637730315533], 0),
  (5, false, [-950635003021, -4807376451194, 11192718787779, 37589841053793], -4543510236),
  (5, false, [-1842101944902, -10168279118715, 6323265849543, 25495799185711], 58009632914),
  (5, false, [-6655731923046, -2572215762132, -6801141039870, -6365973419865], -379616867834),
  (5, true, [-76603082236, 5102164363406, -248747217994, -27329338850425], 0),
  (5, true, [-1900808711686, 3823717854174, 23935925294986, 19367522801211], 0),
  (5, true, [-5547733891722, 3016110725636, 1169455079726, -1256779363601], 0),
  (6, false, [-888650615335, 1298096647501, 9853822707826], 664733211),
  (6, false, [2043077137698, 4316403901075, -3009206280079], -102430366972),
  (6, true, [-259655346567, 6684583850645, 16825797932712], 0),
  (7, false, [-137471101999, -3330051549853], -173236799),
  (7, false, [-929480066120, 1146995308506], 82705154559),
  (7, true, [-360859045504, -5177765608618], 0),
  (8, false, [1183254200829], 9918151764),
  (8, true, [-1340340252595], 0)]

def pList : List ℤ := [265411518494130469307678720, -405869298995454065216847872, -600012102579751949346799616, -288427533048574830415183872, 102519815445450495616876544, -293220977063274633228189696, 7032293252286096571780562944, 9929759337707601016781799424, -61492740817078396804963237888, -154556080664353558353548410880, 127317149682821872580971986944, 753347609124341328011778326528, 553612024445343315372305022976, -858924816909500717107138002944, -1750002609281206838896751542272, -1141903212058853091035026817024, -268577918305347213739685838848]
def qList : List ℤ := [61767661154265052313812992, -45825341322396653240451072, 446544665085606921381085184, 775187635476154040679661568, -194011900516538893060800512, 24776071826236987668430848, 27786930583950313664806912, 909572756699368369281826816, -2815286397665557311945441280, -15657858585070690757458788352, 690387243061574835653050368, 65873480676273713281983578112, 67304143587457817296909631488, -69204628741415636077832568832, -177658192303446357816356372480, -125696264873071351164645146624, -31211169667404170643657195520]
def share : ℤ := 139915212191159443416678400

inductive Kind where
  | shell (b : Bool)
  | mixed
  | common

def mon (i j k : ℕ) : Poly :=
  .mul ((Poly.add .x .y).pw i) (.mul ((Poly.mul .x .y).pw j) (Poly.w.pw k))

def mixedMon (i k : ℕ) : Poly :=
  .mul (Poly.x.pw i) ((Poly.mul (.con 2) .w).pw k)

def commonMon (k : ℕ) : Poly := (Poly.mul (.con 4) .w).pw k

def coeffs : List Poly → List ℤ → Poly
  | u :: us, c :: cs => .add (.mul (.con c) u) (coeffs us cs)
  | _, _ => .con 0

def sqs : List Poly → Poly
  | [] => .con 0
  | u :: us => .add (u.pw 2) (sqs us)

def basis6 : List Poly := [
    mon 0 0 0, mon 1 0 0, mon 2 0 0, mon 3 0 0, mon 4 0 0, mon 5 0 0,
    mon 6 0 0, mon 0 1 0, mon 1 1 0, mon 2 1 0, mon 3 1 0, mon 4 1 0,
    mon 0 2 0, mon 1 2 0, mon 2 2 0, mon 0 3 0, mon 0 0 1, mon 1 0 1,
    mon 2 0 1, mon 3 0 1, mon 4 0 1, mon 0 1 1, mon 1 1 1, mon 2 1 1,
    mon 0 2 1, mon 0 0 2, mon 1 0 2, mon 2 0 2, mon 0 1 2, mon 0 0 3]

def basis7 : List Poly := [
    mon 0 0 0, mon 1 0 0, mon 2 0 0, mon 3 0 0, mon 4 0 0, mon 5 0 0,
    mon 6 0 0, mon 7 0 0, mon 0 1 0, mon 1 1 0, mon 2 1 0, mon 3 1 0,
    mon 4 1 0, mon 5 1 0, mon 0 2 0, mon 1 2 0, mon 2 2 0, mon 3 2 0,
    mon 0 3 0, mon 1 3 0, mon 0 0 1, mon 1 0 1, mon 2 0 1, mon 3 0 1,
    mon 4 0 1, mon 5 0 1, mon 0 1 1, mon 1 1 1, mon 2 1 1, mon 3 1 1,
    mon 0 2 1, mon 1 2 1, mon 0 0 2, mon 1 0 2, mon 2 0 2, mon 3 0 2,
    mon 0 1 2, mon 1 1 2, mon 0 0 3, mon 1 0 3]

def basis8 : List Poly := [
    mon 0 0 0, mon 1 0 0, mon 2 0 0, mon 3 0 0, mon 4 0 0, mon 5 0 0,
    mon 6 0 0, mon 7 0 0, mon 8 0 0, mon 0 1 0, mon 1 1 0, mon 2 1 0,
    mon 3 1 0, mon 4 1 0, mon 5 1 0, mon 6 1 0, mon 0 2 0, mon 1 2 0,
    mon 2 2 0, mon 3 2 0, mon 4 2 0, mon 0 3 0, mon 1 3 0, mon 2 3 0,
    mon 0 4 0, mon 0 0 1, mon 1 0 1, mon 2 0 1, mon 3 0 1, mon 4 0 1,
    mon 5 0 1, mon 6 0 1, mon 0 1 1, mon 1 1 1, mon 2 1 1, mon 3 1 1,
    mon 4 1 1, mon 0 2 1, mon 1 2 1, mon 2 2 1, mon 0 3 1, mon 0 0 2,
    mon 1 0 2, mon 2 0 2, mon 3 0 2, mon 4 0 2, mon 0 1 2, mon 1 1 2,
    mon 2 1 2, mon 0 2 2, mon 0 0 3, mon 1 0 3, mon 2 0 3, mon 0 1 3,
    mon 0 0 4]

def basis16 : List Poly := [
    mon 0 0 0, mon 1 0 0, mon 2 0 0, mon 3 0 0, mon 4 0 0, mon 5 0 0,
    mon 6 0 0, mon 7 0 0, mon 8 0 0, mon 9 0 0, mon 10 0 0, mon 11 0 0,
    mon 12 0 0, mon 13 0 0, mon 14 0 0, mon 15 0 0, mon 16 0 0, mon 0 1 0,
    mon 1 1 0, mon 2 1 0, mon 3 1 0, mon 4 1 0, mon 5 1 0, mon 6 1 0,
    mon 7 1 0, mon 8 1 0, mon 9 1 0, mon 10 1 0, mon 11 1 0, mon 12 1 0,
    mon 13 1 0, mon 14 1 0, mon 0 2 0, mon 1 2 0, mon 2 2 0, mon 3 2 0,
    mon 4 2 0, mon 5 2 0, mon 6 2 0, mon 7 2 0, mon 8 2 0, mon 9 2 0,
    mon 10 2 0, mon 11 2 0, mon 12 2 0, mon 0 3 0, mon 1 3 0, mon 2 3 0,
    mon 3 3 0, mon 4 3 0, mon 5 3 0, mon 6 3 0, mon 7 3 0, mon 8 3 0,
    mon 9 3 0, mon 10 3 0, mon 0 4 0, mon 1 4 0, mon 2 4 0, mon 3 4 0,
    mon 4 4 0, mon 5 4 0, mon 6 4 0, mon 7 4 0, mon 8 4 0, mon 0 5 0,
    mon 1 5 0, mon 2 5 0, mon 3 5 0, mon 4 5 0, mon 5 5 0, mon 6 5 0,
    mon 0 6 0, mon 1 6 0, mon 2 6 0, mon 3 6 0, mon 4 6 0, mon 0 7 0,
    mon 1 7 0, mon 2 7 0, mon 0 8 0, mon 0 0 1, mon 1 0 1, mon 2 0 1,
    mon 3 0 1, mon 4 0 1, mon 5 0 1, mon 6 0 1, mon 7 0 1, mon 8 0 1,
    mon 9 0 1, mon 10 0 1, mon 11 0 1, mon 12 0 1, mon 13 0 1, mon 14 0 1,
    mon 0 1 1, mon 1 1 1, mon 2 1 1, mon 3 1 1, mon 4 1 1, mon 5 1 1,
    mon 6 1 1, mon 7 1 1, mon 8 1 1, mon 9 1 1, mon 10 1 1, mon 11 1 1,
    mon 12 1 1, mon 0 2 1, mon 1 2 1, mon 2 2 1, mon 3 2 1, mon 4 2 1,
    mon 5 2 1, mon 6 2 1, mon 7 2 1, mon 8 2 1, mon 9 2 1, mon 10 2 1,
    mon 0 3 1, mon 1 3 1, mon 2 3 1, mon 3 3 1, mon 4 3 1, mon 5 3 1,
    mon 6 3 1, mon 7 3 1, mon 8 3 1, mon 0 4 1, mon 1 4 1, mon 2 4 1,
    mon 3 4 1, mon 4 4 1, mon 5 4 1, mon 6 4 1, mon 0 5 1, mon 1 5 1,
    mon 2 5 1, mon 3 5 1, mon 4 5 1, mon 0 6 1, mon 1 6 1, mon 2 6 1,
    mon 0 7 1, mon 0 0 2, mon 1 0 2, mon 2 0 2, mon 3 0 2, mon 4 0 2,
    mon 5 0 2, mon 6 0 2, mon 7 0 2, mon 8 0 2, mon 9 0 2, mon 10 0 2,
    mon 11 0 2, mon 12 0 2, mon 0 1 2, mon 1 1 2, mon 2 1 2, mon 3 1 2,
    mon 4 1 2, mon 5 1 2, mon 6 1 2, mon 7 1 2, mon 8 1 2, mon 9 1 2,
    mon 10 1 2, mon 0 2 2, mon 1 2 2, mon 2 2 2, mon 3 2 2, mon 4 2 2,
    mon 5 2 2, mon 6 2 2, mon 7 2 2, mon 8 2 2, mon 0 3 2, mon 1 3 2,
    mon 2 3 2, mon 3 3 2, mon 4 3 2, mon 5 3 2, mon 6 3 2, mon 0 4 2,
    mon 1 4 2, mon 2 4 2, mon 3 4 2, mon 4 4 2, mon 0 5 2, mon 1 5 2,
    mon 2 5 2, mon 0 6 2, mon 0 0 3, mon 1 0 3, mon 2 0 3, mon 3 0 3,
    mon 4 0 3, mon 5 0 3, mon 6 0 3, mon 7 0 3, mon 8 0 3, mon 9 0 3,
    mon 10 0 3, mon 0 1 3, mon 1 1 3, mon 2 1 3, mon 3 1 3, mon 4 1 3,
    mon 5 1 3, mon 6 1 3, mon 7 1 3, mon 8 1 3, mon 0 2 3, mon 1 2 3,
    mon 2 2 3, mon 3 2 3, mon 4 2 3, mon 5 2 3, mon 6 2 3, mon 0 3 3,
    mon 1 3 3, mon 2 3 3, mon 3 3 3, mon 4 3 3, mon 0 4 3, mon 1 4 3,
    mon 2 4 3, mon 0 5 3, mon 0 0 4, mon 1 0 4, mon 2 0 4, mon 3 0 4,
    mon 4 0 4, mon 5 0 4, mon 6 0 4, mon 7 0 4, mon 8 0 4, mon 0 1 4,
    mon 1 1 4, mon 2 1 4, mon 3 1 4, mon 4 1 4, mon 5 1 4, mon 6 1 4,
    mon 0 2 4, mon 1 2 4, mon 2 2 4, mon 3 2 4, mon 4 2 4, mon 0 3 4,
    mon 1 3 4, mon 2 3 4, mon 0 4 4, mon 0 0 5, mon 1 0 5, mon 2 0 5,
    mon 3 0 5, mon 4 0 5, mon 5 0 5, mon 6 0 5, mon 0 1 5, mon 1 1 5,
    mon 2 1 5, mon 3 1 5, mon 4 1 5, mon 0 2 5, mon 1 2 5, mon 2 2 5,
    mon 0 3 5, mon 0 0 6, mon 1 0 6, mon 2 0 6, mon 3 0 6, mon 4 0 6,
    mon 0 1 6, mon 1 1 6, mon 2 1 6, mon 0 2 6, mon 0 0 7, mon 1 0 7,
    mon 2 0 7, mon 0 1 7, mon 0 0 8]

def mixedBasis7 : List Poly := [
    mixedMon 0 0, mixedMon 1 0, mixedMon 2 0, mixedMon 3 0, mixedMon 4 0, mixedMon 5 0,
    mixedMon 6 0, mixedMon 7 0, mixedMon 0 1, mixedMon 1 1, mixedMon 2 1, mixedMon 3 1,
    mixedMon 4 1, mixedMon 5 1, mixedMon 6 1, mixedMon 0 2, mixedMon 1 2, mixedMon 2 2,
    mixedMon 3 2, mixedMon 4 2, mixedMon 5 2, mixedMon 0 3, mixedMon 1 3, mixedMon 2 3,
    mixedMon 3 3, mixedMon 4 3, mixedMon 0 4, mixedMon 1 4, mixedMon 2 4, mixedMon 3 4,
    mixedMon 0 5, mixedMon 1 5, mixedMon 2 5, mixedMon 0 6, mixedMon 1 6, mixedMon 0 7]

def mixedBasis8 : List Poly := [
    mixedMon 0 0, mixedMon 1 0, mixedMon 2 0, mixedMon 3 0, mixedMon 4 0, mixedMon 5 0,
    mixedMon 6 0, mixedMon 7 0, mixedMon 8 0, mixedMon 0 1, mixedMon 1 1, mixedMon 2 1,
    mixedMon 3 1, mixedMon 4 1, mixedMon 5 1, mixedMon 6 1, mixedMon 7 1, mixedMon 0 2,
    mixedMon 1 2, mixedMon 2 2, mixedMon 3 2, mixedMon 4 2, mixedMon 5 2, mixedMon 6 2,
    mixedMon 0 3, mixedMon 1 3, mixedMon 2 3, mixedMon 3 3, mixedMon 4 3, mixedMon 5 3,
    mixedMon 0 4, mixedMon 1 4, mixedMon 2 4, mixedMon 3 4, mixedMon 4 4, mixedMon 0 5,
    mixedMon 1 5, mixedMon 2 5, mixedMon 3 5, mixedMon 0 6, mixedMon 1 6, mixedMon 2 6,
    mixedMon 0 7, mixedMon 1 7, mixedMon 0 8]

def mixedBasis16 : List Poly := [
    mixedMon 0 0, mixedMon 1 0, mixedMon 2 0, mixedMon 3 0, mixedMon 4 0, mixedMon 5 0,
    mixedMon 6 0, mixedMon 7 0, mixedMon 8 0, mixedMon 9 0, mixedMon 10 0, mixedMon 11 0,
    mixedMon 12 0, mixedMon 13 0, mixedMon 14 0, mixedMon 15 0, mixedMon 16 0, mixedMon 0 1,
    mixedMon 1 1, mixedMon 2 1, mixedMon 3 1, mixedMon 4 1, mixedMon 5 1, mixedMon 6 1,
    mixedMon 7 1, mixedMon 8 1, mixedMon 9 1, mixedMon 10 1, mixedMon 11 1, mixedMon 12 1,
    mixedMon 13 1, mixedMon 14 1, mixedMon 15 1, mixedMon 0 2, mixedMon 1 2, mixedMon 2 2,
    mixedMon 3 2, mixedMon 4 2, mixedMon 5 2, mixedMon 6 2, mixedMon 7 2, mixedMon 8 2,
    mixedMon 9 2, mixedMon 10 2, mixedMon 11 2, mixedMon 12 2, mixedMon 13 2, mixedMon 14 2,
    mixedMon 0 3, mixedMon 1 3, mixedMon 2 3, mixedMon 3 3, mixedMon 4 3, mixedMon 5 3,
    mixedMon 6 3, mixedMon 7 3, mixedMon 8 3, mixedMon 9 3, mixedMon 10 3, mixedMon 11 3,
    mixedMon 12 3, mixedMon 13 3, mixedMon 0 4, mixedMon 1 4, mixedMon 2 4, mixedMon 3 4,
    mixedMon 4 4, mixedMon 5 4, mixedMon 6 4, mixedMon 7 4, mixedMon 8 4, mixedMon 9 4,
    mixedMon 10 4, mixedMon 11 4, mixedMon 12 4, mixedMon 0 5, mixedMon 1 5, mixedMon 2 5,
    mixedMon 3 5, mixedMon 4 5, mixedMon 5 5, mixedMon 6 5, mixedMon 7 5, mixedMon 8 5,
    mixedMon 9 5, mixedMon 10 5, mixedMon 11 5, mixedMon 0 6, mixedMon 1 6, mixedMon 2 6,
    mixedMon 3 6, mixedMon 4 6, mixedMon 5 6, mixedMon 6 6, mixedMon 7 6, mixedMon 8 6,
    mixedMon 9 6, mixedMon 10 6, mixedMon 0 7, mixedMon 1 7, mixedMon 2 7, mixedMon 3 7,
    mixedMon 4 7, mixedMon 5 7, mixedMon 6 7, mixedMon 7 7, mixedMon 8 7, mixedMon 9 7,
    mixedMon 0 8, mixedMon 1 8, mixedMon 2 8, mixedMon 3 8, mixedMon 4 8, mixedMon 5 8,
    mixedMon 6 8, mixedMon 7 8, mixedMon 8 8, mixedMon 0 9, mixedMon 1 9, mixedMon 2 9,
    mixedMon 3 9, mixedMon 4 9, mixedMon 5 9, mixedMon 6 9, mixedMon 7 9, mixedMon 0 10,
    mixedMon 1 10, mixedMon 2 10, mixedMon 3 10, mixedMon 4 10, mixedMon 5 10, mixedMon 6 10,
    mixedMon 0 11, mixedMon 1 11, mixedMon 2 11, mixedMon 3 11, mixedMon 4 11, mixedMon 5 11,
    mixedMon 0 12, mixedMon 1 12, mixedMon 2 12, mixedMon 3 12, mixedMon 4 12, mixedMon 0 13,
    mixedMon 1 13, mixedMon 2 13, mixedMon 3 13, mixedMon 0 14, mixedMon 1 14, mixedMon 2 14,
    mixedMon 0 15, mixedMon 1 15, mixedMon 0 16]

def commonBasis3 : List Poly := [
    commonMon 0, commonMon 1, commonMon 2, commonMon 3]

def commonBasis4 : List Poly := [
    commonMon 0, commonMon 1, commonMon 2, commonMon 3, commonMon 4]

def commonBasis8 : List Poly := [
    commonMon 0, commonMon 1, commonMon 2, commonMon 3, commonMon 4, commonMon 5,
    commonMon 6, commonMon 7, commonMon 8]

def shellOneRows : Bool → List Poly
  | false => [coeffs basis8 [995871104121, -741553759160, 7374873460092, 3703331571234, -135393563746709, -179364295280934, 313158729758749, 686759713482122, 324859185828378, -10860695245737, -6267203434567, 550512253252235, 885815784264895, -1919247452587587, -4816727301075602, -2589059718614721, -291904926472351, -831940632459604, 3010302866873170, 9600410066040860, 6387364263509082, -828483541900976, -4755775926461458, -4910577509262369, 438289227422479, 3684841970432, 167783894339, 2231423537178, -1691135322356, -17841002384813, -7687418304907, 3421250466837, -7292356134374, 15556066089334, 98343817566929, 12029399901090, -53559768800876, -168092517353804, 15406840566534, 221743859804104, -247499369355901, -2760020418632, 3676629580416, 15327415818963, -3039018592887, -9646013062438, -83666016207988, 9028632891597, 97349482405316, -189608747819386, -15216505055485, 2509560292963, 12950310661631, -67715243684614, -10145917537936],
    coeffs basis8 [621655992869, 1785165609318, 1835858798291, 6133991006837, -2165578137050, -12822848400732, 635952587587, 11194347964754, 4158487460977, -3564940204408, -6602761387760, 5159495789396, 25930651254116, -44934005480685, -74905517741237, -12346505376421, -14636965239265, 30392173071895, 170832837454817, 78635746145086, -98181958242971, 45437953402378, 268250938037069, 352450279440406, -12928650029409, 1881012717615, 3098908319235, -739839017300, 16173948507447, 3359520251681, -49245521573482, -39433751709457, -11143715365857, -62638653627943, -57530613087, 236333554247125, 216849879452207, 25693011155879, -247405310542041, -304026816849284, 130960224384764, -2558575947496, -7901682353579, 585268734592, -16566202203594, -19125009517070, -3220896675723, -13452766587269, 50139934652037, 53184311299786, -6703850884019, -14394000076938, 4360112161917, 7509377721943, -2266212973772],
    coeffs basis8 [287995614477, -1966912737698, -1543090901078, 3625070895744, 22401726021231, 26880852373118, -63720766411840, -131274515667671, -60372089715556, -7210612158057, -6078072905928, -39161367887042, -96633533991060, 286694337085875, 807286169462597, 459003883282295, -59140773311983, 103068085890819, -136318106485396, -1398817865820769, -1163288302054308, -213945510766856, 523656888908997, 1088091926176366, -320158562500974, 516111122484, -1418812514026, 2508173236999, -7912839472274, -16937615423932, 17242525821814, 25658099703941, -9018029620321, 52517122063049, 34371861737790, -179182543768267, -194963601530187, 90600764310341, 267577450278484, 304321695550210, 153563685512479, -1183374726425, 8306114896364, 4473771710823, -10043558221705, 1324319195698, 13952086397883, 37643925152870, 16721757149144, 65192748715130, -2211513779178, 7798706468433, 1777133264083, 31048543559704, -1041646028573],
    coeffs basis8 [-4114045925519, 1279896582539, -3252619258096, -11012492150025, -30217429754478, -6150613638467, 99305586289871, 133548603666062, 51329642505906, -8855625522595, 4858279844452, 101990660403465, 56855961289037, -607169654258246, -969141990651031, -415513328850404, -79686204796822, -116719003912880, 1075999040751228, 2093397696802096, 1009368897808118, -417045927808917, -1118568940207092, -556090440330781, -174737757908117, -14534667869362, 1444908678434, -676571079393, -4874631645295, -4439102054668, 14457029625530, 14000542925308, 18547603331528, 7930798167413, 83100808350525, -42498568113714, -120943266409396, -6791214605940, 114433549017193, 446634606352466, -265918740616198, 10337212540469, -5651013637068, 13731995764075, 21290110162159, 3460627880519, 125095826087517, 1310748094801, 84695485692261, 75102744457167, 54116587149649, -3899980088544, 9206000669861, 105119638308331, 33206790659951]]
  | true => [coeffs basis8 [2112634516, 201089777211, 139858415084, -6808134248284, -2538922518120, 28066509294636, 10027811074522, -44210508827739, -30424733919158, -2118480347578, 11888927839680, -3003681149577, -138592262972811, 14995186760058, 388356670977534, 254288047670495, -17398546356123, 147684568936412, -107541930617746, -898458379270508, -618920936376861, -76200706170883, 382661970099607, 415301051470200, -148088299527468, 336510998241, -1384956826575, -3481040937813, -3122329333844, 2106426262475, 3019451204792, -511193697658, -2541073127927, 12306892096034, 2830221548584, -21387358034768, -2623421654964, 34955686505923, 106927953867155, 36997051757268, 4482869751831, -874127507054, 2243303487869, 3715258824426, -11759757446224, -14487822894310, -1665416093927, 39597840597181, 42920956692516, 34882143296257, -327371580833, 2198828472855, 489361020645, 12892448607966, 771544226058],
    coeffs basis8 [14650041774, -50660133545, -3868708720981, -9587958462030, 7771399706757, 29552329834765, -13857889445219, -57971444751574, -28295531445940, 5795201340566, 30610096963197, -26586703141505, -201568296664793, -35071618210021, 361010365331042, 249522927945939, 89474481757693, 434790267806062, 266780771347440, -855037695088888, -841902786457806, 231065793630026, 1117712098762258, 1141431437396904, -55111553499232, -1366052844168, -2946468939231, 6822544160960, 15285564955288, -11700291099348, -45637079021954, -27294393579386, -16609347779621, -21189974272912, 82247276586196, 214627481530776, 137634624115891, -55934748024248, -148444155354369, -126300484970698, -14577409478937, 20441714240, -23133153408, 3040918821673, 15006371609463, 17564437492779, 4771393271142, -20964622011445, -52878117105948, 841459482692, 1535328213793, 2929946823799, -1860350885119, 11773626672140, 146499735970],
    coeffs basis8 [221753176647, 190806471277, 2911871910613, 26090803111763, 22159089143428, -18443987611325, -49675967103073, -64180451756867, -32546570309798, -5738213238754, -102516360224606, -104997937595135, 109815546387907, 263119224528974, 356114492895647, 213988773018030, 36476956291954, -166366769823103, -326743386887242, -426570053143486, -354489082128140, 259949638183115, 118469411768783, 13144343639180, 261194681540442, 1840581376640, -1272981592847, 11575644200211, 60458341506, -18940168187529, 4155927342265, 9487051061620, -76436485550932, -3875344565124, 143670956084731, 2006886544636, -67982954817381, -226983606874373, -95392890492371, 140576564820006, -162509468461825, -5311082293356, 260714939308, 7128707697008, -39407216308930, -28631038775977, -26007810592109, 145530803121575, 141215233114892, -138986816889573, -1751663033126, 2829684627915, -22093538328720, 116292310104653, 5656138642615],
    coeffs basis8 [739899913254, 9924423920293, 13079254277286, -17809839191934, -36301312094353, 11795597036732, 64077501856878, 38875379547194, 1286315715777, -23278142481622, 23369311481696, 165210319391933, -22266320405593, -406825799445035, -249924874281143, 26673417353453, -149725236599692, 48912021563454, 707765760840337, 318077078237189, -260986477124260, -339862622506355, -5930848769052, 522819028077632, -261457563775323, 8342677307295, 24862033745341, -15507918081943, -59547023402011, -9086304509020, 32829206347385, 15116853807937, 34851998500954, 106803049343515, 23800825648529, -137078217818346, -85379961339837, 25079666236871, 212469053459154, 166183493566484, -70895540953612, 7556796845136, -27550723385949, -62050130630179, -6687337327941, 10490750041069, 47055227462826, -5278644846211, -26115431694027, 93351056312899, -8160647382871, -44226105534930, -29922974502665, -30016397911779, -8300370946032]]

def shellNearRows : Bool → List Poly
  | false => [coeffs basis7 [874018626106, 1242624390332, -5084772065485, -7451434271746, -882812878326, 3959130572570, 7308346570906, 4055121605429, 14524375150818, 28068621866447, -13423901775029, -39562827610585, -30242114599185, -14967810476442, 52009764303740, 97831974093956, 27767131640445, 235432957382, 33231626376419, 29442381504419, 4664283249547, 3766002274175, -23983027126232, -25977729515126, 12218506551326, 12175932047343, 53953204949687, 82291911302388, -55003830141758, -72214199210966, 73240517995877, 111360190147094, 6355924644577, 451919833707, -19369780276928, -21174488830048, 40021724317947, 58099170804500, 2452262331746, -2762412295736],
    coeffs basis7 [760056065254, 1715051128928, 2035946899550, -2058539788316, -18942926953954, 5009842529950, 42571845904609, 23415225847743, -900699748815, -4495658597561, 47803068571408, -17108078802045, -231527736527670, -161097323258243, -30570600604372, -48893327904061, 318389053777953, 332307491161905, -67423183086196, -208476383622217, 3366082628672, 1182882766939, -4626554739750, 9470533211739, -7479416981191, -16465092692411, -5670269135957, -95695156957481, 5695147110407, 76792104786554, -22218911245649, -193079127526486, 2159974526364, -7619842914205, -9139213967740, -7178279215790, -10027359690270, -82724052386309, -1042143298734, -11325595366323],
    coeffs basis7 [369378378050, 2818760319700, -7516459373629, -13790880366075, 2540871566762, 14451462083779, 18095517523037, 8910957798138, -4224781071350, 34182737428043, -13247021904545, -72792820599506, -64734659002905, -36677825374950, -45598523579268, 59788788253507, 68699695762494, 49359277614829, -77856171906308, -36565764459304, 2790909863673, 13129048686870, -33574228171010, -49237225876697, 20531933558887, 23374440059037, 2074037842519, 134930201797301, -58429752907444, -127334630035532, -15468259199472, 194290031343886, 4629172332386, 14745514896305, -25341321359847, -32609879628881, 6143153905863, 104225264426998, 2309744834749, 5099473152895],
    coeffs basis7 [1883591886394, -6374201598364, -13222420326250, -160315917176, 14710691248226, -1571656635420, -26795710686156, -15192858312493, 39055242368149, -11978267573441, -109309012012448, -24038499978776, 151947396166351, 114042224189175, 177655271308331, 93972294463058, -301064236104041, -289193907166524, 197468854184804, 199315903138291, 9498607539383, -27299895529010, -44115331537743, -15421232447255, 11512418523536, 13654413900055, 125872746570817, 4793053826893, -139428059017580, -82568885759108, 185288836080868, 74312375282342, 14014013539359, -37119280989653, -34985809574341, -12867389008879, 92754974509561, 22624322688913, 6379362997778, -15325830598756],
    coeffs basis7 [-4195217743760, 3368444293733, -3758858062589, -4706712403172, 15801279328709, 19913285533947, 5163447121726, -535188433591, 2180317306938, 18287137210644, -96332823532557, -118392955477338, -28130828762306, -1117830274762, 88110299410181, 150268582734818, 61417561554826, 27567296601430, 65140989102430, -13198211107243, -25253039113208, 15878756969243, 5492112143164, -4859026729284, 20270117616733, 15372914920501, -32921888148698, 10855019997586, -111060891136410, -100664312729442, 70694311402234, 59742012333025, -41545345100151, 19283721891278, 10030243524561, -10872979349447, -42583761738706, -4972903768398, -20814295084938, 4008033878073],
    coeffs basis7 [3428647047287, 4355814918970, 3057453818180, 7710581895323, -23523090854496, -31611895684875, -3050292179858, 4993913125905, 7983715154189, 4645716117109, 58115184789414, 128334869432289, -28417294549723, -67486785699791, -52088780722698, -131692687950819, 130181329924685, 238665426869377, -117494285621624, -280435394156728, 20034286341361, 22421429285911, -17670417649831, 915209968505, -21321691102520, -18567094121907, 56450284414681, 59883513352237, 9587405767180, 63031734014988, -6942629277246, -86309089375075, 31136231928860, 36294764887060, -24332089001133, -8461822815927, 50476384522297, 64448664909957, 14497401136575, 18474943990504]]
  | true => [coeffs basis7 [721531914945, 7326949866028, 13561180593571, 18049645902113, 22257282114342, -10435521245266, -38824652666864, -17521336855054, -9300773926608, -57061386534508, -94734850035559, 51044274612453, 220144455113583, 120736637785367, 3468478023533, -43909733501401, -282637605309481, -260335673966280, 79924124142073, 220668821392166, 7962328226633, 38939383149355, 55466990037206, 30098546375603, 5915050895498, 191997423345, -60555935387960, -95700399370954, -22665242312672, 486216984713, -64591571439086, -6717545248469, 21013726699094, 48143353683968, 43295190399844, 26576438860086, -52297334547912, -91347972464190, 14571387107603, 15450835422620]]

def shellGramRows : Bool → List Poly
  | false => [coeffs basis6 [-1866072100566, 1191359292780, 2775462562727, 2480648124917, 9863489084963, 1981556760810, -4128248471332, -6769405910361, -19102834269358, -58626602078273, 16179963943255, 59862997392873, 52093740346038, -114019373363619, -235480512266212, 205182986173918, -3104381439060, -837010256622, -9145155657558, 56896275884, 15958082628467, 41196598156020, -41637728165978, -169860664116804, 291495948178259, 9493708188642, -6067337164264, -23589558830850, 72213227842153, 11750211143324],
    coeffs basis6 [-5488037270922, 894236262795, -5121931905438, -2349289472097, 8144633796905, -5258957913710, -9459343318700, 1518263900340, -11034116884430, -56996233931358, 77862956196949, 108846649639905, 173154707797417, -71428794459981, -295234031297584, 349963331960779, -13223452430773, -2666041131368, 815986254756, 23203348858011, 24639919907759, 74952974326343, 218178838249, -67065071567834, 237256303952951, 28177134977401, -4263048717432, -7228178381724, 133097681970715, 43498438058218]]
  | true => [coeffs basis6 [-343543758745, 2522959853386, 9022050773171, 7099147703930, 1311870979077, -18297856386988, -19192886690042, -9799053352785, -42757559559267, -28445431026637, 113487972011244, 126123515225616, 6150694154568, -136865816524105, -195662293717899, 87531670328827, 907081942953, 1138824916289, -2680930095363, -3718482327768, 180868693057, -6846483316328, 13643145379607, 39342179413041, -67185076212673, 1344452468350, -10863867667798, -28693506773406, 22810561731518, -144581052723]]

def shellDifRows : Bool → List Poly
  | false => [coeffs basis7 [-232140411074, -10507351442729, 1127465752304, 156212484915670, 182446552869056, -382346696630069, -786431375629936, -367180900341783, 3199606371753, -309374920839997, -568833486062204, 1509447348982285, 3944551772326604, 2214448828444168, 216907999522345, -1077521518816433, -4717210877355518, -3700136918143560, 809855894339753, 1505104842293776, 1093505749703, 5285616628196, -3022232058995, -11443743279367, -5081859208383, 685329947126, 17340066106666, 25754499670773, 5872769450908, -9476818996207, 44490760351587, 48261335990069, 1156384116597, -1877104741995, -2167231216210, -2557117230731, 7957438283180, -1805941713804, 756013166416, -5665127175606],
    coeffs basis7 [-1442829641141, 9767152946635, 4046777750608, -49625336343169, -66578559445311, 110837676706770, 259136295776600, 127098232721229, 6900014651840, 113165691312659, 180818918334289, -446491984204947, -1279667819848747, -760606829128812, 7431890761413, 396619832893516, 1616818467120326, 1335073912199357, -180309187304224, -529880297628942, -1918915286048, 9714568117417, -9611806430770, -5112777102173, 13743410493297, 5845732832562, 29663419930029, -59079046827416, -53752901321289, 35825824681276, 74081524613190, -101133820281967, 8570617433209, -30612053104455, -20124334588772, 10567131321292, 29241421579556, -98369492968567, 8677432420228, -34890625294729],
    coeffs basis7 [-3718507903447, -7803671500403, -11912581257563, 29527199774925, 86878909594215, -27811926963826, -149131660682073, -75972619523337, 18635631929223, -52252615879612, -243436095725122, 91650940007998, 719498624554702, 451338697455777, 243956599631733, 62024708203841, -1008846527189635, -869710478958531, 430930991759808, 624596463172675, -7602783369705, -7532680122045, -3517492052956, -12265679909061, -7820579812334, -3840576144675, 65905040788872, 53599449169422, -56413240793232, 3189961880277, 158231495088423, 195053927958195, 21935719988846, 12992362408744, -18311414410075, 16072323479290, 92986324560715, 121290583161552, 28363863597148, 31255743041555]]
  | true => [coeffs basis7 [45557785212, -7651075682210, -9792133129349, 64247414605386, 103953667912255, -138388949825393, -341173744656082, -166075117393627, 1827234913940, -127472810590230, -285249832299148, 592428150188393, 1728678173435998, 997851859789293, 67837893623514, -499710537843930, -2092772277164868, -1635399252548785, 295889283496524, 570142381102235, -1296654621408, -961693312479, 2220830572594, 9362625429817, 10683543024105, 3050697715819, -9131862199750, -8499037346562, 58515645278, 1238768144965, -9713942592569, 7579289591464, -614630316358, 3678921187693, 12532827555298, 11287781244307, -7592287720936, -24649443851768, 1568553412177, -825456227481],
    coeffs basis7 [-68553447182, -810074491846, -2024679329243, -8586130915686, -18581718624598, -29446838547841, -39005821640178, -20960874919872, 134138895536, 36752131358588, 117983907432784, 116410277329663, 124861738306365, 97864876937142, -13915018818714, 135629024532775, 138140708524388, -83450523030735, -52857010132283, 49692889451810, -3979833990785, -3783953981896, 22243799770829, 9438058650846, -43611948584311, -31675687698759, -32236448202235, -26564149173096, 141376843735105, 140089520393254, -63557941574015, -135580602668160, -1379534693506, 8191485432861, 19134878273596, 4632009563039, -17268394558985, 12025799672345, 2797006990711, 10431341938970],
    coeffs basis7 [-74383811907, 10867109695806, 19737833225935, -6125831330343, -38399292261359, -23752379555942, 19873981680597, 20090579677539, -10284348250845, 44635374501708, 144217993029797, 45588776701074, -210819941754700, -174109905762935, -75696338384811, 20858258883772, 445990762451567, 404437636833340, -128877053597557, -215923212502832, 13109504218606, 14497458646139, -31084129261464, -50012346676455, -42352289384366, -25003902739917, 34383554216978, 85739410331579, 112819816133774, 78211149639983, 54823628389920, 68085847308724, 58983903115, -31917105838664, -47406932398622, -4350770592067, -26706931774737, -77118731864935, -14668751603216, -25750029317056]]

def shellHighRows : Bool → List Poly
  | false => [coeffs basis7 [-10638322549, 672962224439, 1017081539462, 170191493503, -645833088018, 2295040261517, 4377747757621, 1854909141146, -316631035978, 476204550711, -4778888075654, -19086409226548, -26267793967468, -11902060087993, -12078524164723, -23051303767516, 4750297688481, 17606695868748, -18492796133876, -30219473267268, 96434014078, 635596536087, -1531548505469, -382380642314, 3533509842288, 2731339075474, 250120023442, -10653547037493, -20694336595710, -13207273023329, 2668418283929, -5188873453175, -67411594054, -2829731652856, -1747956933789, 86641605787, -2830146982578, -14044281383058, -151183186712, -3134915094436]]
  | true => []

def shellCapRows : Bool → List Poly
  | false => [coeffs basis7 [31778920657, 690409324349, 1314674168593, 641564463012, -2548902626052, -2183352128919, 833712509466, 766608462335, -4733685073, 794680812026, -6048004186118, -21309334891926, -25464769982347, -9479171679551, -4257220480129, -4118284916745, 13930502266954, 12411002864114, -8725372722469, -17469269058344, 173047947961, 931086499110, -547153330423, -291544478424, 667984642056, 468947018127, -1113625614441, -10414213945326, -10669092399092, -3580860339792, -2597842253377, -15443452666715, -339435618924, -2921494232082, -1559137103195, -433959660240, -2074819518460, -12099269370478, -549020659817, -3576625983206]]
  | true => []

def mixOneRows : List Poly :=
  [coeffs mixedBasis8 [-622476148863, 387986607270, -5477886108839, -8278128264866, 43543560704406, 69590713554166, -26631683871555, -86605988381225, -35803719711744, 2036674780803, 10577742012613, -19470169515203, -22353676670840, 71752031956780, 7874695354669, -134375657280447, -76227783821579, 7514763929130, -3557535582619, -51874820585648, -4455722278433, 25917824412521, -74075873418983, -62762008203408, -3941067478198, -47756507193233, -22517579761266, 109341887032732, 64367133319396, -21946266339929, -14754591003886, -19836822941945, 82315577696354, 131016919505593, 42147955147644, -2188104878980, 36353277781179, 86311473405626, 39548870546921, 7585667684624, 30199681686702, 22494955077305, 3924072949132, 6187620195557, 476527262477],
    coeffs mixedBasis8 [850337646574, 899787270510, -19638904467475, -20272051945823, 69341244649129, 90702358132360, -40734688880888, -91763338282081, -30837955105919, -1249063210597, -7729882633210, -20041234549738, 73041671280511, 159366920044220, -56778256611134, -222621495541616, -93625137470876, -7147474887687, -1618131306660, 89455219975033, 117478394629280, -139578616598607, -313652613758818, -137638592444020, 1833812846939, 32661529990402, 64890160190714, -106230605743636, -288758910409353, -146235415763487, 11451174730270, 21119147642515, -74434750193897, -175358920123952, -95800994854843, 3416597427021, -21786458176943, -79341524525914, -53124194362229, -4817181912281, -24110408396581, -19212148114618, -3587409246136, -6025549106995, -734486164005],
    coeffs mixedBasis8 [1619385171262, -2769979331620, -30393555656914, -10854314044066, 107149897339761, 104964177302901, -65516209125645, -107612200163536, -28884361892210, 1046056524325, -12044523730276, -14507448158742, 117992279530242, 169660293505498, -128824288537081, -295569533812996, -116599088869995, -5509821771263, 5886613374761, 110268044086830, 96218674819705, -226469283505825, -365919361229267, -142785309267000, -762205638079, 19614616281883, 40846337652557, -132633160413973, -292556848423394, -136694281037010, 3390727724746, 320942266749, -69018213729853, -135291660803066, -68319655607754, -682906418858, -6193970483461, -33968499346902, -29680071642967, -442020189288, -49926936699, -857419191560, 995184246480, 688992740701, 371478624586],
    coeffs mixedBasis8 [2740172412858, 3663433053134, -25991749758311, -25047481813453, 85961262608521, 100750189965691, -46519291726540, -83447896160118, -21129663519829, 4353728308036, -8938978145423, -59981914355359, 54373242020279, 203497913023125, -57272015480307, -263490527098180, -103910186146162, -6933080654617, -33294159853598, 23523835665796, 146063046778852, -38947728282804, -309259471898691, -167932748063013, -9806455041713, -12459737813457, 83938144747655, 68700839507531, -143575107335893, -123029323231022, 2424132239295, 31299738374593, 53923535059222, 1026326534911, -35642525947000, 6483171983919, 26371206083790, 17019452085314, -3690407194549, 1678817505065, 2110389670342, 2196306526873, -636707833864, -1903683691612, -261844764217],
    coeffs mixedBasis8 [-1131254179422, 6507753971100, -930115584991, -30985815733085, 12681082230044, 49465616341934, -15594151140542, -28546327547033, 887574769651, -2999024841277, 15531269062041, -20130787433862, -52263888620581, 64516735818313, 55115450811026, -57605016921570, -35527634466407, 5351671782737, -10514597348922, -45096706209889, 351829591776, 70980130694067, 26879816751338, -11587679717734, 13423192834928, -58072048121839, -40175291702176, 128501977327196, 122701523410997, 30568175140672, -9922080501042, -30752369357601, 74885414276039, 165536979118730, 63904799441330, -19649527944150, 39704233177697, 110729237924777, 56755504319559, 2266075401209, 42338638266258, 35021840237645, 9830284725299, 10636699905645, 2853560751038],
    coeffs mixedBasis8 [1140528960985, 12734052799875, -3189116665100, -78179133449204, -61996184834441, 51843395080605, 53156538730853, 4023299478904, 1776627766607, 3678489629178, 21956858390010, -70518306807256, -185731051933492, 62408701112896, 303892531876561, 144893301525762, 471218417652, 2500346895262, -30417506046714, -112570649829938, 33408201066343, 392183378364351, 378684084077193, 98645705643822, -3599219383880, -64426860718389, 1930409578643, 319594747095449, 385703240581830, 131908076922168, -7642335131219, -7773519923894, 123397620234293, 236717158210938, 110904740523335, -2227007533297, 37565605358964, 94517401486340, 51800802046584, 3413428240201, 23169547253711, 21921176624984, 2369412462977, 4037975135294, 392209909916],
    coeffs mixedBasis8 [2370649270513, 3663107681422, -3802527442109, -17511903806226, -36524029059869, -27364596180375, 31417900555031, 58038598460439, 23711441039600, 4564593485586, -8232373594063, -35748678928760, -35962754914485, -6031123192104, 82949111719457, 131840766861321, 55537103505245, -10021723491663, -39546687261093, -19205129730113, 66958294877022, 146934266136353, 163625922506984, 70769993692315, -23897460878187, -7028640813827, 90088370094584, 133294303639625, 110213797188371, 51933162459116, -1156883583494, 55619832607983, 99070280078181, 49799085783619, 13178491927265, 20349281418309, 43646005526085, 24318734468529, -213426499560, 9988270241123, 6673230677061, -1634275114602, -1165250786203, -1351985999687, -1050590054754],
    coeffs mixedBasis8 [315727297888, 11105793077333, 27406895115596, 20456934929239, -73183953405529, -189929071595400, -9484610451644, 260002008369573, 156401857405649, -3493414893976, 18605661832432, 49645984091183, -24095162912791, -232699034840696, -98845620616370, 322503425823690, 236260199843531, -9860878399714, -16817869788123, -14654062253315, -148445749552341, -78774587804610, 271596621817086, 208570821924512, -1201237410047, -40579919109914, -64752433338223, -74400046679542, 104223840462436, 175803130859829, 5115177662332, 7037612129894, 21942353571469, 60183235932117, 44788399395919, 2112306460319, 42983984958216, 65029419069725, 34238882404602, 3045717806999, 23967187283160, 21977284670123, 3103822326908, 3891920821799, 824381874177],
    coeffs mixedBasis8 [1764992688534, 24599334869437, 4142554827214, -125621414696277, -82420080376584, 128911643644073, 58994667052069, -82278072126484, -34832427602319, 8608881563528, 69505440738451, -44566737940414, -307892913361878, 35831260925391, 451609983940330, 135767214744692, -75685338847635, 14470676505696, 14679783682485, -127719689867329, -129093401052403, 335497411210191, 507180863289290, 162669717397364, 1004797622613, -104553166661459, -160283858843370, 172013952369495, 391777535970173, 162703951962122, -23859657569251, -93180252237575, -35424038954005, 157570184308090, 131495287645157, -16338222912695, 6880828177580, 61276076531470, 35707399892220, 5597685080023, 33298724269331, 27728983426599, 7235407710942, 9551739318116, 1509959269881]]

def mixNearRows : List Poly :=
  [coeffs mixedBasis7 [304489764154, -2708607322701, -14402915172414, -6174547128261, 47683435303691, 78320511117387, 42945314538228, 7364553876529, 1178018509164, -6933059953281, -24658250807876, 29696679012073, 134665169924237, 117038895826652, 28856967711709, 928109477672, -2849518714266, 3346792867176, 57695974775257, 88561117639789, 36663527205579, -1390317420678, -1779391128651, 12096271190085, 27775085820910, 14310393017655, -2550572021698, -4421048185101, 121356968162, 3702451922417, -934862952127, -2302069032773, -1434852294367, 298862239864, -227458987387, 170043115774],
    coeffs mixedBasis7 [-1951053366227, -1543698653674, 9546092038226, 12323644244888, -2184358243525, -4024612696008, 3889314074881, 2647207205194, -3450098190918, 12696396326143, 33833524097041, -17797527310345, -67388237328333, -34481080550719, -2590976503837, 5088057822342, 31041342723695, -10356773166732, -124351437133100, -113131155054868, -25875625490924, 9932939948583, -761224913780, -90505647445386, -124376617724271, -44722164332787, 205328733437, -36466951053060, -73419802520607, -34746423676428, -6378934037435, -24776283869885, -17306700432235, -3566257706055, -4871183281007, -584823740422],
    coeffs mixedBasis7 [-1129548482299, 820428295148, 10554493230235, 9282529407593, -8837396887859, -14270829825719, -4731528184254, 179699451509, -1885920107816, 6091301005533, 14609496074261, -16158914449950, -39446762722142, -15984745774905, 561560893720, 3422672554805, 1415175528732, -30031915917307, -59909597881329, -35227207337905, -4263644611459, 6447671893137, -14266647580874, -56598106924375, -45821420841101, -9061161841391, 538845557244, -16079423730908, -28971685708578, -10579287740266, -3832631468363, -6182616819161, -4547408230248, -2351018643325, -747551225303, -427427901890],
    coeffs mixedBasis7 [-1464552409575, -4773651551354, 801863533565, 14564057096816, 6157654374425, -18115490425028, -19124491640045, -5525641172958, -1277062629253, 5438991986976, 26929694203382, 8419287782826, -65026585467365, -80270376587515, -26823035568245, 9643449250193, 37620370331425, 6937624596451, -96533341523024, -122280210617152, -45454047410992, 14691316351646, 12267692484228, -76168556827001, -121590858502033, -49646677828197, -1173566934650, -43957255534404, -78516789831595, -38439354909242, -13165617485841, -39376876009809, -21603806092305, -8212499038279, -9379580563981, -1576874961908],
    coeffs mixedBasis7 [1173163110115, 6568120259444, 545075787258, -20168464512421, -1606600009401, 38832765532387, 29362907864744, 4460882719352, 5300566655042, 25731056985252, -9739573492098, -87103792987050, -34328041630938, 47535337580759, 24967634602431, 8296723222673, 20244773902401, -70264006765418, -175278498749653, -91940828187735, -433104529562, 3604012095627, -37725546778856, -144218971655371, -147539653456553, -45436639656285, -6168823653604, -66341801642471, -104315944354445, -40306208964714, -9194644962296, -34369676669587, -24441445421095, -4525630235036, -5829962376346, -775018188582],
    coeffs mixedBasis7 [-744791836262, -197519668016, 16656742918215, 36117981044247, 1366899722938, -55652724307339, -50484846897301, -13654261294110, -51877694023, 11827201364859, 60499414729706, 59656631403546, -63057386111538, -118182242047977, -43747369075127, 5534979386257, 28273021102755, 44437208846254, -11609284123320, -81713284801458, -47203755869596, 4344181371692, 7963872427671, -19922228525538, -47471665688289, -25724171036867, -5640378457426, -23936057789321, -32234165779691, -16619549612349, -8719732214892, -20838076149750, -9147004325525, -3996407740414, -4897123522617, -628043849025],
    coeffs mixedBasis7 [-2736976030874, -6133202097707, 18238400654682, 44959039258609, -20171267817893, -103221017195742, -74259890867621, -14747200181333, -10490421615002, -20364138642816, 64254800542344, 126914975307235, -29979447706018, -133183400670568, -50452387295680, -9120127625341, 797053196934, 135919538554813, 212040998550320, 61184936565762, -23380046132186, 10946153031760, 82846767091336, 199456146476537, 171787552169994, 45487197800750, 26516536003334, 110191668448525, 133190003669145, 46569306745978, 19402270792805, 52947334218315, 30408111500126, 5963931203888, 8615910155251, 608078495359],
    coeffs mixedBasis7 [3433571848076, 5222968043632, -29660201045371, -74778397291966, -12692480001474, 105974722112414, 106412782928603, 31218068218469, 9852198182282, 10231678006979, -78482746432201, -121822637207423, 76440887792956, 204139479651380, 83535883138011, 3115640552652, 15136687611171, -7468652779512, 1549708089878, 97308747955243, 74795174290202, -7122963243883, 36417239788455, 93478488646575, 72484997057678, 27937489722459, 2192092264118, 53325219736095, 75668599873196, 27760806162225, 13344878378879, 34143689302123, 18060248971467, 8978042278830, 7724626662621, 1856624971955]]

def mixGramRows : List Poly :=
  [coeffs mixedBasis7 [315753435498, 1877463271460, 1354901547342, -12395077877506, -21409194244679, 10984649846373, 45289789139997, 26331598730294, -999017407395, -3725584869501, 844881295978, 13508690598988, 18449994476732, -19508030782838, -28173584953565, -2645670300661, -3920603498097, 19575534781025, 20186202632071, -13225162902406, -12805849387960, 3216484086853, 14165302168724, -2381217325580, -28001615118348, -23232628404010, 4062840554565, 4406933781074, -24747547174277, -21164555523699, -1242103325233, -11492975548669, -9275259181565, -2165632960068, -5394403093037, -571427375643],
    coeffs mixedBasis7 [-472310271144, 1060062765536, 4017273386894, -4670965491442, -12534241458107, 3435170284714, 17139364914773, 8879488347772, 1024402751690, 2920066076752, -3599928045561, -12740368222741, 2410819385202, 4386596752406, -5782665224483, 4427235670633, -10006212035420, -21877340884625, 10790465978117, 31059595360507, 11808280524837, -2428480105269, -15843619752464, 4626691202678, 37807231695227, 17830793937848, -7974444760592, 5550703073281, 30976794984359, 18153619844004, -179187179732, 15470962964820, 13630159998289, 4162731160192, 5407688837345, 1437745051885],
    coeffs mixedBasis7 [-843164768785, 3419700465560, 7429969220044, -9295783055850, -16640982711571, 172462346279, -945012226105, -5363832201300, -110114949143, 8350889282945, -14471326836658, -53870327543463, 3273858708775, 73797485400772, 41109806946139, 4274548925407, -13376085357870, -49210968698020, 16464559026228, 97970707442416, 49157970095594, 26162304533, -22837550800647, 11518072145423, 95606820388542, 58141340390386, -5753222964443, 5570299174331, 53520647363291, 43808726477903, -1052267555608, 16143188473978, 19527497484028, 2511404338736, 4919724819583, 955318209551],
    coeffs mixedBasis7 [254706423890, -2164566252925, -12494289259708, 15619620396698, 69134321182559, 7337106467093, -74209410839079, -35569307006329, 46346909212, -4456354804700, -2443353831035, 60992336671777, 19253540998682, -115881204279728, -67945350954542, -604767107973, -1475199336086, 28493712249834, -303615111603, -130859738181094, -108728585422981, -456564822366, -5664722577233, 5896826042796, -26167895113444, -45957261765271, -2265295240395, 4586762802156, 14746232146752, 5985428973056, 172882911046, 12580897273644, 13086316315583, 2176623391980, 4097849460731, 707873158428],
    coeffs mixedBasis7 [253229322167, 1469231131644, -11417567455065, -13870023522348, 22911373924606, 18125229994935, -4797115032100, 5516907485067, 1347822568245, 4038028364876, -28024424797726, 11655107908078, 77858188381956, -34470086761198, -64412188031083, 2949866746700, 2184146375379, 766885342866, 22021350489583, 19426007500118, -15508981694060, 1946061589280, -8149022306180, 8893307420618, 15205397955558, -7468528855886, -3288967413285, -10887433774516, -6268713619563, 6547989487417, -3481035015635, -3645245468642, -3914102517744, -112678190138, -87800978613, 394838344322],
    coeffs mixedBasis7 [1821109338928, 3877055485145, -6747601451656, -13245559271979, 4784393910960, -2213790199458, -33259776832286, -23406975465643, 4394309325033, -179095051188, -47345380666786, -58444437186097, 32968127767274, 129987303840451, 83119634974116, -2985755631245, -31549631308375, -51132340860429, 70770358855474, 161351776358329, 70735622799634, -11345631154504, -28300254915055, 66324251182620, 175531344942936, 99077211724428, -2017334497185, 24767471726239, 106166160567365, 72333350396923, 6514317465384, 33966639014441, 33440736606372, 3340065610933, 9085516341036, 305290102494],
    coeffs mixedBasis7 [-111994686148, 3372950237247, 9231047904875, -2436961255, -14295290157659, -5362866213625, 6152639383549, 2573806352533, -616335047386, 13515564120315, 22473069303385, -20283486809203, -39209553236424, -4327348855761, 3686894407476, 637131225116, 15123267570821, -7049843148792, -66183545355648, -46471762161306, -2026214883848, 4864844626517, -7005457236821, -57541223680498, -77328641310638, -21594095469147, 3701421891320, -24964336073914, -49306007851714, -29261947269408, -3064173153822, -16063375869679, -12120564139054, -4229466808401, -3107253040032, -1186613508292],
    coeffs mixedBasis7 [2198512497363, 7280827068908, -11180805829303, -29208549553982, 13832174910064, 30916272883226, 1731700357648, 1114857403538, 5360450031876, 6894077127092, -46840436484582, -14657569973449, 91899231257784, -5019304585165, -61522990696095, -4103862112374, -27285299843734, -18900219869667, 49049410416829, 63696972041383, 4371496707457, -17520459239315, -30947323430018, 56669316102871, 72910901161402, 10598432609800, -7999546933543, 25328036394664, 65402847732651, 28026599880291, 9705517218438, 43050078103244, 21421289286079, 9886714568204, 13994278611168, 2486575463942],
    coeffs mixedBasis7 [1632782651071, -7275063867049, -17175612929315, 71481185985250, 159782296045569, -57802736166119, -315371260441124, -183799800305079, 7341090399890, -418895910090, -3868879271176, 9026886333781, -85658643177434, 20894684871897, 121793159043085, 9255276931059, 17513541631004, -22492663661009, -84843349596393, -138618781290442, -72968751582364, -3711701820741, -14057292701622, -34303526930781, -16354215845129, 3029053533223, -13099913458700, -25689148685709, -6375268941402, 26688428588261, -4954391111362, -6714746351292, -2090769175494, 2359694087183, -435670057345, 1298268394111]]

def mixCapRows : List Poly :=
  [coeffs mixedBasis7 [-926377423124, -552922420744, 8410441503539, 19722595658817, 10410069059464, -21376733728120, -35548977599928, -15513501799448, -318939689125, 2252399516026, 11179584801789, 3670273921229, -35122393657736, -48084815236629, -17871732156461, 3867511448589, -4349787311719, -16308856918928, -30691879948221, -45173727327763, -22303848413503, -674485278083, -9811707844097, -4356157405573, -3023539155716, -7849418282556, -5486402752183, 4368046712082, 18098621365904, 8048288622296, -168195531460, 10430341191011, 7886818898912, 2784862596013, 3302699882112, 923131289493],
    coeffs mixedBasis7 [-2281797611499, -2722170105996, 5170114346870, 2597806972124, -8004058087661, 3904327842059, 16103921270946, 7421851525905, -2688626152655, 10000099110172, 24373248960587, -9232455597320, -24088238916078, 6373514120574, 9534441192121, 8255035814321, 23000215911455, -3358209046493, -43620946057720, -19994833703894, 4203351401729, 8280106593944, -5669736376431, -51154106698964, -43334433702057, -5954051641836, -4787176257340, -25720251575321, -36106037947530, -12303650441260, -6144500596303, -12165317808198, -6583076349042, -896542494607, -1343505002597, 268898031665],
    coeffs mixedBasis7 [-1014413980392, -884552986700, 13083420404468, 32551819468766, 13906661278674, -32120068927712, -40257765524220, -13986281399206, -3320372540015, 1375866821828, 32985231323454, 22117707036963, -69452640066855, -97467679356361, -34090647559286, -1796047503177, 8715359061981, 4917316459973, -76457627066326, -124392597042534, -52576556964583, 3433717912924, 8617599011690, -26987339496466, -74689527421747, -43047331128981, 4012736654377, -898071866236, -19779515949665, -16501791070725, 228031986795, -4543370536265, -4621715180514, -1170625332310, -1538338986800, -374564443939],
    coeffs mixedBasis7 [-1141449183057, -4490877719832, -5337152370501, 3588018775288, 12522739382780, 2693544603074, -10692892764360, -6464246578889, -2378477066388, -3505228737495, 7330705563066, 22297684449809, 11773087259328, -11714251174263, -9297589943324, 3001910497925, 15840855413600, 22267373149075, 3384995561230, -17673523671702, -11384101684813, 8293987844828, 11398585808985, -11528244313524, -25956848613705, -13383569636005, 1799104101474, -15380173376044, -29053776969463, -12344836342390, -5192912841153, -16806669211211, -9780111353109, -3664223522816, -4203625913163, -703552806250],
    coeffs mixedBasis7 [283978010530, -7408039206910, -32242447770883, -40054649929469, 3094197530284, 47456953434508, 41300978095601, 12486454646440, -1813503932739, -30188651465638, -58194116921213, 26892328826826, 145632879399124, 118730395957732, 29927807635544, -7573102915362, -22436840941510, 52911650924384, 209926476755406, 203336649245354, 61205118906647, -4643019577491, 27399783800622, 139724401402739, 175591506285036, 67592789265823, 4720141780187, 44763894219506, 80997957762472, 40163541416654, 6287274481522, 20942591916783, 14938651158943, 2426884614662, 3292179515789, 316878162040]]

def mixLowRows : List Poly :=
  [coeffs mixedBasis7 [-1118691307655, 4698248838870, 9276130931106, -16869514401251, -30606271734155, 4884329142500, 24487176465234, 9312075622916, 942926134730, 12658682609835, -21389768969327, -64660091536971, 16028829478362, 81314186545702, 33381927984146, 7298789376922, -20402401749462, -62203751165871, 29979406997320, 125726858852972, 61405594483443, -2762443830575, -35615893861292, 19264721829564, 116265778296867, 65361741428465, -10787287764771, 9346769422716, 68856999724516, 46835448915044, -234065992211, 25952415985364, 24357888947977, 5035516817270, 7913532846097, 1624877604718],
    coeffs mixedBasis7 [-500254215444, -3441618902177, 1551774333423, 17347936984782, 11983177648745, -11202305596166, -15618951187483, -5595044711403, 769642511445, -4071318960998, 14833373434735, 23412867594663, -31971673536436, -43057040319360, -8074636965419, 3602711475210, -688633855925, 6291148234097, -18595965213389, -55033757946462, -24670635230988, -2672823583099, -2507438531695, -2505949308596, -22842293740118, -17164713407680, -6314333702431, 4366977376114, 6082669295454, -3164167018169, 627533649256, 8890880560731, 4077683334934, 3439338197097, 3132837067857, 1049526741998],
    coeffs mixedBasis7 [962942528461, 1196382294925, 2409080193408, 1337070713210, -12813015733774, -8887300553076, 12183013776823, 7946776135412, 656687658209, -5696412460290, -2416333398508, -3972964107846, -16152067972842, 20283647362075, 27027943017076, -5543553497824, -14272695365007, -604810184595, 15027928121863, 14572605958581, 12550839443024, -5554252214748, 2399070018615, 26526034883916, 23969762753884, 10745481111011, 3330641582133, 19480932043868, 29037957678900, 8159712532730, 5047523768515, 12448605118692, 8218989502250, 1193692539368, 2337630135968, -94247616410],
    coeffs mixedBasis7 [2157781995851, 4320961477641, -10191109120825, -25366981731625, -3091530883580, 18632167639485, 8841349560736, 482350912584, 5337144570069, -2166353523758, -46196601445766, -22080292104441, 69641991462854, 58762584643257, 6220766749486, -989917455215, -25737922578656, -22501430795428, 77864109062185, 112108603240429, 35350605558780, -8613087947437, -15278867083664, 49478478439134, 100339348821026, 42325473714984, -3871895806132, 15107145117784, 49709793854686, 30223596111331, 2842548341882, 15737430379736, 12311058005899, 2592496223789, 3670186929680, 546316319983],
    coeffs mixedBasis7 [745222756861, 2933861824432, 2014906119667, -5393275493898, -6124266900034, 1897375948611, 3236487518275, 1022297850663, 2301141776335, 2807465340646, -8841360004334, -17469795365090, 2777039531158, 15010350273793, 4350291357988, -1275604761147, -13290108137092, -16026434621842, 5137176135909, 22782489194157, 10443135752892, -9093034389069, -11011229465622, 14665346121026, 28357177803781, 12545582091145, -5096566636887, 16142899996252, 28673664091375, 12429536515787, 5312964782412, 19691354905411, 9790741583946, 5699472333319, 5419456197450, 1397878966204],
    coeffs mixedBasis7 [750534527947, -1109577541028, -10944013410638, -15557496392081, -1702127389590, 15112698934245, 16648418187470, 6154029511570, 404023701052, -15178149377232, -34614664566140, 4568363688964, 59506229328933, 50355938194058, 14264742906356, -6002475493766, -27305384644273, 9103125423583, 104843193710108, 103200055196539, 29701791898325, -8735670967347, 5495697723701, 90419802287130, 116445223994098, 41552810146081, 668134092791, 40165904181542, 76192662162304, 34996524018484, 7508030124145, 27885494999153, 18687167302129, 4565258113952, 5865781422652, 848520293285]]

def mixHighRows : List Poly :=
  [coeffs mixedBasis7 [-832694818640, 1241270210106, 5868946467965, -17391860388536, -35362159003667, 57018003769624, 143478843468858, 72396871998575, 689507038467, 8207207744186, 4924669381130, -35174677807423, -23652136361794, 56648531107801, 46489953587140, 5540125874624, -4361870056183, -28085842338083, -8580841486058, 38015792733876, 29622553467273, -2674251163709, -22748258924051, -8315308189775, 34654730365889, 30308028548449, -8653381098224, 566556140898, 28969711041208, 18231982939132, 255705465264, 17289298086074, 14098008772916, 4335280673616, 6402030075104, 1362402755092],
    coeffs mixedBasis7 [-1440267243771, -1011152201858, -2048923892682, -26189430006579, -29787298884018, 51434585653804, 107115391441516, 49988225507232, -805752190281, 11390552260976, 6274084876308, -32449933879744, 15463919105877, 91075383762465, 48926807562418, 7647939938000, 21148082885473, -5620278929197, -6564040856796, 59411775870762, 45664998363215, 6317116302255, -9416939137738, -43596637350877, -8773667382279, 21353639417783, -4962707784571, -28439353795904, -34315812019765, -7223512777635, -5842173432181, -12773795718942, -6694402231380, -1051033042839, -1239456593473, 170795324035],
    coeffs mixedBasis7 [-2826997187451, -8196870335822, 16705321683140, 97551335021788, 87287446715683, -176074670354581, -357126931461036, -169567941701526, -5949085884768, -5718198828851, 57569992523448, 89624377545080, -96143062280565, -265957359202722, -136033324004791, 3198765643413, 22291567361497, 28519787623843, -119280633990580, -256408441601643, -129560630956360, 10418916659763, 24806868883984, -43541760504577, -149736505597662, -103642324230163, 2170926794104, -8695125833793, -51926939566867, -37135784178768, -4295787148270, -18533309954429, -15878701901727, -2429063052470, -5665985025438, -345522441628],
    coeffs mixedBasis7 [-1399430463219, -2133294174894, 4511585163108, 1019307382873, -11285724675969, 60180262871070, 150089145933366, 83824673249521, -3083815264212, 6938223862976, 32733266850198, 19882134974152, -45297497055534, -63743594832792, -20541289837941, 3896473088941, 31118243349352, 12652360963900, -74440901732578, -99784069434837, -40194497820387, 12280984566844, 6930173560185, -65909006855273, -101414444505328, -39877833701268, 4060566036990, -36126776102376, -67873547139920, -31869502529844, -7705185429385, -29633617184254, -18243787503693, -6539830055400, -6653433596930, -1455379915142],
    coeffs mixedBasis7 [869804179463, -6208359638410, -43045031318485, -83047658287589, -31594675366080, 106610763373013, 150101156816366, 58235878736561, -95453481988, -30988092941585, -90167052587480, -18672228303831, 210678141576982, 287813028887590, 116694639456165, -6974977992940, -31880673456719, 43604858721490, 293963321602298, 367318829160018, 145554141833095, -6349404841385, 18950733628518, 171627775437160, 275033599377039, 132983230484994, 3210706322301, 48122724690959, 111941367441602, 64488372678196, 6239402744207, 27468089709951, 23621876445453, 2748346345460, 5317768837619, 403211360042],
    coeffs mixedBasis7 [1353439590642, -5985378456379, 6920993173072, 199676828583238, 245917963102591, -887314762073781, -1998972967024389, -1064151433339565, 11610844639638, -15146507863504, -48243737177015, -10806768662259, 97566730563266, 67377498471108, -25455432443393, 20084411615546, -51649617409030, -40401604166234, 73685592864721, 85372448697985, 58233852353361, -5106657109868, -19000623898317, 42330549314485, 93471417674367, -4723007785338, -27491054028550, 16189993756283, 39761741799117, 28291475233826, -9543174408105, 4619353145346, 7526515932178, 5986713537801, -1719634365438, 2804148573739]]

def ringOneRows : List Poly :=
  [coeffs commonBasis4 [263801807821, -1312712500520, -743857353384, 1314453718346, 484654711350],
    coeffs commonBasis4 [4695178527265, 3618674434421, -4006768054573, -3627017234162, -692377318901]]

def ringNearRows : List Poly :=
  [coeffs commonBasis3 [887017837839, -1095082683501, -2774475927748, -790720901144],
    coeffs commonBasis3 [3125469316129, 5307420625874, 2569899448098, 383190069963]]

def ringLowRows : List Poly :=
  [coeffs commonBasis3 [2358361853371, 810840758574, -2362123141060, -813702771568]]

def ringGramRows : List Poly :=
  [coeffs commonBasis3 [-978307342628, 1147547959470, 2978479947631, 850457726082],
    coeffs commonBasis3 [1853482273517, 2663925612874, 872704853318, 59912629002]]

def offset : Kind → ℤ
  | .shell false => -999999999930958693821597
  | .shell true => -999999999957882648035905
  | .mixed => -1000000000339449181457621
  | .common => -1000000000042578623557333

def residual : Kind → Poly
  | .shell false => coeffs basis16 [
    0, -109048226543243, -123679406401147, 264147302386037, -173836622959926, -293007906029563,
    359738703493471, -41568137293706, -677684414235653, -164036832778480, 840498687669790, 904059820029841,
    105195794344063, -238265240702846, -937513650803428, -1148888720236059, -435127554158364, 79721541889906,
    -592278114172200, 864227247622380, 1178022273899728, -2138859655534954, 15240408385478, 3710064616077362,
    1352229312268896, -5258223781388908, -7405494132698174, -775216493874906, 2698198108986280, 7681360191872190,
    9125890931691682, 3836796414240978, -1181280444732856, -1440898834368543, 4323102261936931, 2222164299470092,
    -5532447654471303, -3926938956408406, 9631274510426621, 22109413940052774, 3119376849156276, -11688440686249695,
    -20111311284676081, -18997956232725235, -10508583978688894, -2620606004428800, -2674837563401224, 4840253887558686,
    5937820828370234, -7566234283811082, -30692461236951590, -5746720226603842, 23241766378352200, 15222603098646090,
    -10517691826455506, 6232870578226768, -4086589041498453, -2307005870733369, 9458039071622308, 21509427041322001,
    -478206229555095, -27648757235903008, 2120314411180549, 68149948681188196, 12464956580365627, -7725869720250796,
    -9455648139340062, 4365317738551916, 22575845412397742, 8219182174679038, -60017322160582144, -17049653318386936,
    -5190944856947057, -11527707792962893, -17710245649918158, 7962737078012130, 6190811900478787, -54556731754270,
    1580916505783880, -1389871530821580, -1885065910541700, -59155350666094, -33268026387764, 365160843860992,
    761606824786794, -338457605840456, -1294308754365980, -249673320986698, 1033751973169098, 498017186601926,
    179265014533202, 50229658587164, 1013289263181874, 2584950039555568, 2259592923175730, 690551548085550,
    -1277374140294768, -2437886839335812, 1480325915777572, 6742443598399150, 3594684867441466, -6517556277832128,
    -5548386993123222, -4278610061151266, -4160677869227612, -9652841608873120, -20636090954995694, -18574027217851280,
    -6060159591814274, -1793906568643292, -6852225344230740, -8705050262290004, 13692405434171618, 17374726481859168,
    16223719013816506, 25403941539618936, 29912125002269708, 53594409913052620, 52633914281909672, 18426192811544190,
    2807069221378934, -8650192248636964, -19156078712454728, -12342694637216356, -43340000333387680, -43214419426450854,
    -58374349355585904, -67079871866222130, -25515362969735574, 5271939855148982, -362302811526696, 13077132723285662,
    26616525923076684, 40883324607651086, 55953703275617182, 24912634907528232, 1214985323268578, -5884530731333768,
    -24252814141684208, -43023702510366592, -24516529812287282, 1659385968345840, 10202133774426032, 7937278381921702,
    -1022443900268218, -57038552005709, 160889239477061, -455883810049693, -815218760779546, 1570080682461207,
    924919310297929, -904539324963918, 491798816423688, 1373281556382157, 866211867679978, 262914459927194,
    -8047767435129, -193357688881106, 1091876898112598, 2273163667008096, -6344419935819314, -3021056242789604,
    5626113299260500, -5520354034106710, -8505877791924284, -4469559391857282, 8299433062458, 714218362847542,
    1412771299788626, 6735457504334997, 4037751112317521, -13809585071804875, 12259253674922772, 17311245879981145,
    -93424345358114, -6347996819295355, -2682389243681416, -3756979193713512, 8905516769550382, -4081755331528832,
    -15568824849021438, 12692379544545844, 13273503711867634, -4765860944765226, 385446981691186, 8663452584261624,
    -7985105815856073, -15404318393314617, 8783718681173219, 5037140809419443, 9042449847301156, 778633895829750,
    -2847978585875918, 4527707083998827, -20850153239892, 324365102686124, -136860980445858, -266495909858358,
    90764744526072, 317046329009258, 491886394908578, -1273550738095800, -1233518395856544, 660609002884428,
    780899913482002, 1387524779469032, 1874898026295608, -867704347286028, -2711730951279380, -4830986030289618,
    6265818174093360, 12507160056059978, -3949114275125370, -7684821117619294, 1420683105534862, 5312296073232968,
    10271671856858054, -10985505707198714, -35914931940264908, 1896627279870680, 22988357413552100, -3549391590794844,
    7138647861946428, 30964502287967226, 8757041350288644, -28085782730710948, -5030725285988822, -3351559450664168,
    10975135665663824, 1126037495275274, -105085294767767, 189370421230614, 768926189692068, 542083432703988,
    -632754410999699, -333969715421131, 55847055009880, -238220209495884, -86149787941824, -1427509640240226,
    -775398041106038, 1877962008336246, 167427314073806, -172965031863896, 659572542501186, 451106330067900,
    -4689205952618491, 848787061990320, 2906777426074548, -1163738035040762, -2163104498288769, -5428128528264244,
    1175039918813562, 1001897735130042, -4656446897497519, -115782659505958, -94232057701884, -42199139052290,
    -296630014805018, -22730861168512, -190949511074276, -113790862533800, -1802436334905544, 993409325679508,
    1286067129476850, 506998953086150, -4829448381270, -3631233511848316, -2299919098830060, -593732514185104,
    -1270509006484596, 112264021551669, 39649750686219, -374342550492733, -30477088555904, -58091324819760,
    208358021561070, -279897155787902, -227310585954344, 1181048107303794, 47364732036114, 30233887312970,
    -48464919891974, 1018109105866142, -71534478873594]
  | .shell true => coeffs basis16 [
    0, -176107792281349, -140279342503850, 352819350530588, 318629280578038, -52107184893543,
    -303897104666656, -147484144911937, 30667247741830, -12282643209716, 58438655577113, 99518336096936,
    -146986830494704, 72175326481698, 375979749588837, 44728275537138, -96959191960389, 256250386953455,
    -783104259867158, -1120248112769046, 440108309028138, 1970800512665595, 1071896157249506, -358840422228633,
    -494988609545304, -218726955786892, -1031790563935602, 641980814439614, 145349892056866, -2783853202167090,
    -146474704539018, 1153076943340442, 646140821280722, -1035316031518754, -3966966989388986, -1888403273349774,
    2352877996234444, 4597683985742537, 1868531199549627, 3667073466493495, -474199086755242, -4335750147224989,
    5721331135770928, -489870755503925, -4813622444459353, 666519043520896, -1078722445838380, -4069510121929188,
    -9350842802034254, -11083442523664521, -9866615185601102, 1238097044696589, 17587068875756722, 709601482183023,
    533246008340910, 7558910331203607, 1365214013362136, 3686735154744661, 14648103768182191, 14406825377336533,
    -7129673261060376, -26385747331472911, -10130895407889291, 4882871002165106, -1368874326270997, -1839578882576719,
    -4927223112584692, 5884331238462509, 15856292034002732, 7355527072066657, -7456147392795924, -5471393021369144,
    -3916097433689549, -2822693534254835, 2539278344179988, 4635009147002036, 2256034452447694, -3100433786835433,
    -2829229392547678, -918267855208114, 470948124432266, 207086709203273, -9763469299646, -430808988975818,
    257521826305392, 837146151461009, -74437587015122, -495326413581821, -316058560937652, 50006492030176,
    483242032517098, -141553360434176, -1062406255643774, -1077812753482362, -434115233096170, -2805361696586,
    772648739257858, -904347565917668, -3088971294763940, 555214190779584, 3218246743625740, 1707173954217158,
    -440818868903520, -2228179686175568, 2383489776973016, 8935625055874812, 9505019598337960, 4295961750033282,
    113557715016272, 2983497540622248, -763192304403164, -7790041878187224, -2484423203732814, 2375325919219689,
    619477253214286, -12169737515125839, -27264412074742548, -27036701822687889, -12577640021639648, -224651805402767,
    4130951428008472, 67705392204578, -4810030568634046, 5030083999315416, 23168222835562170, 33946841065561146,
    24066269066987766, 9053634212391706, -1317146713904722, 2444086512524799, -2349377681405880, -15002503196651063,
    -14734944694391874, 1810681695702509, 7786346057918196, 4078713230887680, 2515387410749006, 2545212196242222,
    -1357398185911718, 40630374204098, 1282534156321084, 1244185115548101, -135497180710342, -113032051414572,
    -315410323530440, -327759299620111, 249646522243285, 162434203192596, -331102569469065, 164403506220920,
    -89728703310162, -252200604400752, -116384486243209, -63520100412482, 143632440294468, 16402004696640,
    -4424695691921, -5158362967706, -92138693167699, 1210559487629310, -1888556114030881, -1291310528748792,
    2260730700331272, 1996536579812758, 885219343814035, -1806210496427112, -2643614329725004, -808742530578276,
    131009621280561, 1942761994341204, 3562337484472096, -5152153552032595, -7150345283567470, -3476060788359427,
    4550305079108254, 11233712453499933, 3369553964075477, -960619200117976, 872977284084234, 8032577523637468,
    5361065510348918, -4233083028538638, -12247883587253134, -3707156965656784, 3561424806871515, -3709604483891490,
    4982561699599604, 5617226945845331, 2054165071478731, -3217535662438528, -1834945880110180, -1145324308354814,
    -857363495543937, -169854547280639, 10806714907817, -277335116106846, -103496271333309, -344500741321732,
    -218560645526490, 53550835477512, -403415014186743, -51582071445784, -7448316204848, -368417078954246,
    -99809799071273, 599754865323690, 1629314853019636, 566937073166298, -976757763814550, 1553118186449358,
    1401352016460576, 633742680245426, 1400332496199646, 9931842104620, -1920453091670484, -1160340216967582,
    -736272215628450, -2646996166041290, -2923499759753074, -1410402962205102, 392210684592355, -3563740285686974,
    362487056085316, 5487716234311328, 2354034369216242, -209086907946812, -5705367044235938, -3203711508930110,
    -367289641148885, -767591000261274, 784365329198283, 148616589647946, 25080214082926, 253718666590590,
    -405098323109261, -174775942764676, 16083933206914, 71332263098098, -46294627132035, -130228370445372,
    -1576691646738878, 1821805741923508, 1268874584504530, 183850776939200, 275816681613722, 359549444702252,
    878335984760418, -1974520691385328, -2094684491000473, -790749107242874, -578999410241418, 4074430104153096,
    -375943187872846, 104843754977162, 554493124054318, -174780623883100, 775434207173704, 338460816352494,
    -264534358478528, -102896255353484, 13675620538108, 122183366345458, -623886411388328, -136081603754538,
    -353476629303522, 201196193734348, -177469326576224, 1951709729886232, 1094562933099686, 346158914002832,
    1607231022960812, -829938521807913, -280365493027519, 316891208559340, -124648611969274, -105464055103672,
    -811650251877589, 150648046733422, 265182120340508, -1418884150324701, 25265034368327, -455571809783178,
    10093927185444, -275766778371982, 391087736552080]
  | .mixed => coeffs mixedBasis16 [
    0, -659858686045447, 1200650045809726, 2731130593802574, -949786677372013, -3291605751908387,
    516074537890067, 1033452529465439, -6007507709732579, -4728813619960036, 9245963913865946, 11197949624709822,
    1233700314175401, -1725864177064203, 1191044380309435, 2665141782132260, 2005920159020716, 94480946934766,
    -963893882105184, -1317126098830898, -1258042223916136, 2389104368569436, 4191546967695150, -267645477930961,
    -3054023871010210, -1639816625235928, 374287896404578, -2375560079916564, 332659671565080, 9044155877180473,
    8005345411173246, 746070494331340, -899548622009642, -362675674755282, 2982585810390788, -865749372269593,
    -6508633766037478, 1343891311326488, 5399773090013502, 3945565038175012, -4083653306173052, -10063130545284892,
    -3883250730585054, -2028432122291433, -5727264316718220, -6643453225384432, -3477116728000277, -632863029628397,
    76652114383834, -635781408530778, 1500303184182419, 4157914316943890, -3345451562861885, -290496423160858,
    6297324663864002, -2118464865257266, -8464923748717097, -6480092399728210, -394762336182995, 1457350038971284,
    -3739433482945948, -3370601316650012, 2438625669347938, -1919614882404689, -1871221752040119, 1023988970677456,
    562028252489118, 4983593691245798, 1792248372619290, -7123205688776770, -16444674994490833, -13731580371535249,
    1758898338486976, 7109825082591449, 1915398410845383, -98317261966137, 830413746718282, -109917591699233,
    -1559476763609152, 331462775901455, -1736217245271916, -5142629007955087, -3440720968430066, -2378333228670446,
    -2424768059866336, -394837729914106, 175378180329928, -1562326001119067, 717173711413151, 358997309814195,
    -2212541411134007, -4512400317843663, -1905448525274691, 3388600944721702, 1040365818393885, -507014718834220,
    1674339574161852, 804647720818135, 198485352271632, -415132067861590, -1359107363494877, -2098620517605376,
    -1657869334442488, 2240687512245422, 2846811196085269, -173838589233554, 1072939625778731, 1406209240148722,
    100629014581116, -729047542720568, -473497068282816, 915039919810554, 3942409936373845, 3315301237996993,
    -2134680407410802, -3373318978158629, -882409713890930, -247628933888667, -142711490252294, 685401257579881,
    2718824490358380, 3283488687423021, -1323331866943812, -4018700820227037, -1547044487195256, 30040923338496,
    456556853580645, 1233702829092748, 1284854617032300, -1085330039289964, -3152724534130628, -1545302849290831,
    121084683722188, 416296750816276, 531106949234691, -625485211587382, -1829524994069890, -1023505300911980,
    67172871788388, 54641179964752, -265301526104955, -668550092036033, -437794723088301, 1852779604943,
    -85175228367196, -214607961641975, -140350493094604, -16454720562968, -37376267733579, -28666364880780,
    -6288252358525, -3906729272470, -523394349583]
  | .common => coeffs commonBasis8 [
    0, -172256790196106, -414007159121203, -15230643018489, 214436053022340, 32397980124528,
    -26068302037342, -3235476503121, 749683980661]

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

def mixNear : Poly := .add (.add (.con 1) (.neg .x)) (.neg (.mul (.con 2) .w))
def mixGram : Poly := .add (.mul (.con 3) (radial .x)) (.neg ((Poly.mul (.con 2) .w).pw 2))
def mixCap : Poly := .add (.con 1) (.neg (.mul (.con 2) .x))
def mixLow : Poly := .add (.con 1) .x
def ringNear : Poly := .add (.con 1) (.neg (.mul (.con 4) .w))
def ringLow : Poly := .add (.con 3) (.mul (.con 4) .w)

def sos : Kind → Poly
  | .shell b =>
    .add (sqs (shellOneRows b))
    (.add (.mul (near b) (sqs (shellNearRows b)))
    (.add (.mul gram (sqs (shellGramRows b)))
    (.add (.mul ((Poly.add .x (.neg .y)).pw 2) (sqs (shellDifRows b)))
    (.add (.mul high (sqs (shellHighRows b)))
          (.mul cap (sqs (shellCapRows b)))))))
  | .mixed =>
    .add (sqs mixOneRows)
    (.add (.mul mixNear (sqs mixNearRows))
    (.add (.mul mixGram (sqs mixGramRows))
    (.add (.mul mixCap (sqs mixCapRows))
    (.add (.mul mixLow (sqs mixLowRows))
          (.mul (.mul mixLow mixCap) (sqs mixHighRows))))))
  | .common =>
    .add (sqs ringOneRows)
    (.add (.mul ringNear (sqs ringNearRows))
    (.add (.mul ringLow (sqs ringLowRows))
          (.mul (.mul ringNear ringLow) (sqs ringGramRows))))

def lhs : Kind → Poly
  | .shell b =>
    .add (.add (.mul (.con 2) (Kpoly false false b .x .y .w rows))
      (hornerPoly .x (if b then qList else pList)))
      (hornerPoly .y (if b then qList else pList))
  | .mixed =>
    .add (.add (.add (.add
      (.mul (.con 4) (Kpoly false true false .x (.con 0) (.mul (.con 2) .w) rows))
      (Kpoly false false false .x .x (radial .x) rows))
      (.neg (.mul (.con 8) (hornerPoly .x pList))))
      (.neg (.mul (.con 9) (hornerPoly .x qList))))
      (.mul (.con 2) (.con share))
  | .common =>
    .add (.add (Kpoly true true false (.con 0) (.con 0) (.mul (.con 4) .w) rows)
      (Kpoly true true false (.con 0) (.con 0) (.con 3) rows))
      (.neg (.mul (.con 18) (.con share)))

def identityGap (k : Kind) : Poly :=
  .add (.add (lhs k) (sos k)) (.neg (.add (.con (offset k)) (residual k)))

def base : ℤ := 2 ^ 160

theorem check_code (k : Kind) : (identityGap k).code base = 0 := by
  cases k with
  | shell b => cases b <;> decide +kernel
  | mixed => decide +kernel
  | common => decide +kernel

theorem check_mass (k : Kind) : (identityGap k).mass < base := by
  cases k with
  | shell b => cases b <;> decide +kernel
  | mixed => decide +kernel
  | common => decide +kernel

theorem check_deg (k : Kind) : (identityGap k).deg ≤ 16 := by
  cases k with
  | shell b => cases b <;> decide +kernel
  | mixed => decide +kernel
  | common => decide +kernel

theorem check_margin (k : Kind) : offset k + (residual k).mass < 0 := by
  cases k with
  | shell b => cases b <;> decide +kernel
  | mixed => decide +kernel
  | common => decide +kernel

end Dimer

namespace Dimer

private lemma sqs_nonneg (x y w : ℝ) (l : List Poly) : 0 ≤ Poly.ev x y w (sqs l) := by
  induction l with
  | nil => simp [sqs, Poly.ev]
  | cons a l ih =>
    rw [sqs, Poly.ev, Poly.ev_pw]
    exact add_nonneg (sq_nonneg _) ih

private lemma shell_nonneg (b : Bool) (x y w : ℝ) (hx : x ≤ 1/2) (hy : y ≤ 1/2)
    (hg : w ^ 2 ≤ (1 - x ^ 2) * (1 - y ^ 2))
    (hn : if b then w ≤ (1 - x) * (1 - y) else w ≤ 1/2 - x * y) :
    0 ≤ Poly.ev x y w (sos (.shell b)) := by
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

private lemma mix_nonneg (x w : ℝ) (hxl : -1 ≤ x) (hx : x ≤ 1/2)
    (hg : (2*w)^2 ≤ 3*(1-x^2)) (hn : 2*w ≤ 1-x) :
    0 ≤ Poly.ev x 0 w (sos .mixed) := by
  have hn' : 0 ≤ Poly.ev x 0 w mixNear := by
    simp only [mixNear, Poly.ev, Int.cast_one, Int.cast_ofNat]
    linarith
  have hg' : 0 ≤ Poly.ev x 0 w mixGram := by
    simp only [mixGram, radial, Poly.ev, Poly.ev_pw, Int.cast_one, Int.cast_ofNat,
      ← sub_eq_add_neg]
    exact sub_nonneg.mpr hg
  have hc : 0 ≤ Poly.ev x 0 w mixCap := by
    simp only [mixCap, Poly.ev, Int.cast_one, Int.cast_ofNat]
    linarith
  have hl : 0 ≤ Poly.ev x 0 w mixLow := by
    simp only [mixLow, Poly.ev, Int.cast_one]
    linarith
  simp only [sos, Poly.ev]
  exact add_nonneg (sqs_nonneg _ _ _ _) (add_nonneg (mul_nonneg hn' (sqs_nonneg _ _ _ _))
    (add_nonneg (mul_nonneg hg' (sqs_nonneg _ _ _ _))
    (add_nonneg (mul_nonneg hc (sqs_nonneg _ _ _ _))
    (add_nonneg (mul_nonneg hl (sqs_nonneg _ _ _ _))
      (mul_nonneg (mul_nonneg hl hc) (sqs_nonneg _ _ _ _))))))

private lemma ring_nonneg (w : ℝ) (hl : -3 ≤ 4*w) (hu : 4*w ≤ 1) :
    0 ≤ Poly.ev 0 0 w (sos .common) := by
  have hn : 0 ≤ Poly.ev 0 0 w ringNear := by
    simp only [ringNear, Poly.ev, Int.cast_one, Int.cast_ofNat]
    linarith
  have hp : 0 ≤ Poly.ev 0 0 w ringLow := by
    simp only [ringLow, Poly.ev, Int.cast_ofNat]
    linarith
  simp only [sos, Poly.ev]
  exact add_nonneg (sqs_nonneg _ _ _ _) (add_nonneg (mul_nonneg hn (sqs_nonneg _ _ _ _))
    (add_nonneg (mul_nonneg hp (sqs_nonneg _ _ _ _))
      (mul_nonneg (mul_nonneg hn hp) (sqs_nonneg _ _ _ _))))

private lemma lhs_neg (k : Kind) (x y w : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hw : |w| ≤ 1)
    (hs : 0 ≤ Poly.ev x y w (sos k)) : Poly.ev x y w (lhs k) < 0 := by
  have hu := (le_abs_self _).trans (ev_le_mass (residual k) x y w hx hy hw)
  have hm : (offset k : ℝ) + ((residual k).mass : ℝ) < 0 := by exact_mod_cast check_margin k
  have hid := zero_ev (identityGap k) base (check_code k) (check_mass k) (check_deg k) x y w
  simp only [identityGap, Poly.ev] at hid
  linarith only [hu, hm, hid, hs]

private lemma shells (b : Bool) (x y w : ℝ) (hxl : -1 ≤ x) (hx : x ≤ 1/2)
    (hyl : -1 ≤ y) (hy : y ≤ 1/2)
    (hg : w ^ 2 ≤ (1 - x ^ 2) * (1 - y ^ 2))
    (hn : w ≤ (if b then (1 - x) * (1 - y) else 1/2 - x * y)) :
    2 * K false false b x y w rows + horner x (if b then qList else pList) +
      horner y (if b then qList else pList) < 0 := by
  have hwy : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hw : w ^ 2 ≤ 1 := by
    nlinarith only [hg, mul_nonneg (sq_nonneg x) hwy, sq_nonneg y]
  have h := lhs_neg (.shell b) x y w (abs_le.mpr ⟨hxl, by linarith⟩)
    (abs_le.mpr ⟨hyl, by linarith⟩) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    (shell_nonneg b x y w hx hy hg (by cases b <;> simpa using hn))
  simpa only [lhs, Poly.ev, ev_Kpoly, ev_hornerPoly, Int.cast_ofNat] using h

private lemma mixed (x w : ℝ) (hxl : -1 ≤ x) (hx : x ≤ 1/2)
    (hg : w^2 ≤ (1-x^2)*3) (hn : w ≤ 1-x) :
    4 * K false true false x 0 w rows + K false false false x x (1-x^2) rows -
      8 * horner x pList - 9 * horner x qList + 2 * (share : ℝ) < 0 := by
  have he : 2 * (w/2) = w := by ring
  have hw : |w/2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h := lhs_neg .mixed x 0 (w/2) (abs_le.mpr ⟨hxl, by linarith⟩) (by simp) hw
    (mix_nonneg x (w/2) hxl hx (by rw [he, mul_comm (3 : ℝ)]; exact hg) (by rw [he]; exact hn))
  simpa only [lhs, Poly.ev, ev_Kpoly, ev_hornerPoly, Int.cast_ofNat, Int.cast_zero,
    radial, Poly.ev_pw, Int.cast_one, ← sub_eq_add_neg, he] using h

private lemma common (w : ℝ) (hg : w^2 ≤ 3 * 3) (hn : w ≤ 1) :
    K true true false 0 0 w rows + K true true false 0 0 3 rows - 18 * (share : ℝ) < 0 := by
  have he : 4 * (w/4) = w := by ring
  have hw : |w/4| ≤ 1 := abs_le.mpr ⟨by nlinarith, by linarith⟩
  have h := lhs_neg .common 0 0 (w/4) (by simp) (by simp) hw
    (ring_nonneg (w/4) (by rw [he]; nlinarith) (by rw [he]; exact hn))
  simpa only [lhs, Poly.ev, ev_Kpoly, Int.cast_ofNat, Int.cast_zero, ← sub_eq_add_neg, he] using h

noncomputable def kernel (c d b : Bool) (x y w : ℝ) : ℝ := K c d b x y w rows
noncomputable def pVal (x : ℝ) : ℝ := horner x pList
noncomputable def qVal (x : ℝ) : ℝ := horner x qList

theorem pair_bound (c d b : Bool) (x y w : ℝ) (hxl : -1 ≤ x) (hx : x ≤ 1/2)
    (hyl : -1 ≤ y) (hy : y ≤ 1/2) (hc : c = true → x = 0) (hd : d = true → y = 0)
    (hg : w^2 ≤ rad c x * rad d y) (hn : w ≤ limit c d b x y) :
    2 * kernel c d b x y w + pay kernel pVal qVal share c d b x +
      pay kernel pVal qVal share d c b y < 0 := by
  cases c <;> cases d <;> simp only [rad, limit, pay, kernel, pVal, qVal,
    Bool.false_eq_true, if_false, if_true] at hg hn ⊢
  · have h := shells b x y w hxl hx hyl hy hg hn
    cases b <;> exact h
  · rw [hd rfl, K_common]
    linarith only [mixed x w hxl hx hg hn]
  · rw [hc rfl, K_symm true false, K_common]
    rw [mul_comm] at hg
    linarith only [mixed y w hyl hy hg hn]
  · rw [hc rfl, hd rfl, K_common]
    linarith only [common w hg hn]

theorem exclusion : Exclusion :=
  aggregate kernel pVal qVal share (K_nonneg rows) pair_bound

end Dimer

theorem OMA.solution : OMA.R_touching_close_packed_atoms_share_four_neighbours_R1.H3 :=
  Dimer.geometry Dimer.exclusion
