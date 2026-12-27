import OMAReductions.R_touching_close_packed_atoms_share_four_neighbours_R1

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Flatley and Theil, Conjecture 2.2, R1 by @nlhoahiep
-- The axial reflection was discussed by @Harry-Jing in note 3102558.

/-!
# Three common contacts are impossible

After deleting the centres, each shell has three common and eight private contacts.
On each shell the two largest private colatitudes have sum greater than 194.6 degrees.
We certify this by subdividing closed intervals in ten cyclic orders. A leaf either gives one cycle or subdivides selected polar ranges again. On the
arcs between those selected sites we maximize the required azimuthal separation
over optional intermediate sites, then minimize over consistent subintervals.
In both cases the total required azimuth separation exceeds one turn.
The two pairs and the three shared contacts then violate a seven-site bound.

The packed constants are witnesses. The kernel checks the angle table at all
pairs of grid endpoints. Every split covers both halves even for arbitrary
cut data. Every leaf checks its decoded angular bound.
-/

namespace Dimer
noncomputable def rad (x : ℝ) : ℝ := x * Real.pi / 180

def Sep (opp : Bool) (t u v : ℝ) : Prop :=
  Real.sin (rad t) * Real.sin (rad u) * Real.cos (rad v) ≤
    if opp then (1 + Real.cos (rad t)) * (1 + Real.cos (rad u))
    else 1/2 - Real.cos (rad t) * Real.cos (rad u)

def Shell {ι : Type} (A C : Finset ι) (t φ : ι → ℝ) : Prop := by
  classical
  exact A.card = 8 ∧ C.card = 3 ∧ Disjoint A C ∧
    (∀ i ∈ A, 0 ≤ t i ∧ t i ≤ 120) ∧ (∀ i ∈ C, t i = 120) ∧
    (∀ i ∈ A ∪ C, 0 ≤ φ i ∧ φ i ≤ 360) ∧
    (∀ i ∈ A ∪ C, ∀ j ∈ A ∪ C, i ≠ j → Sep false (t i) (t j) (φ j - φ i))

def AngularExclusion : Prop :=
  ∀ {ι : Type} (A B C : Finset ι) (t φ : ι → ℝ),
    Shell A C t φ → Shell B C t φ →
    (∀ i ∈ A, ∀ j ∈ B, Sep true (t i) (t j) (φ j - φ i)) → False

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
-- Adapted from our two-neighbour case, https://github.com/lefttosolve2/open-math-agents/pull/376995
-- Reflection and numerical SDP idea: @Harry-Jing, Left to Solve parent board note 3102558.

namespace Dimer
open scoped RealInnerProductSpace

/-- The polar angle starts at the pole opposite the other centre. -/
private noncomputable def colat (x : ℝ) := Real.arccos (-x) * 180 / Real.pi

private noncomputable def azimuth (z : ℂ) := 180 + z.arg * 180 / Real.pi

private lemma azimuth_bounds (z : ℂ) : 0 ≤ azimuth z ∧ azimuth z ≤ 360 := by
  have hl : -180 ≤ z.arg * 180 / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Complex.neg_pi_lt_arg z])
  have hu : z.arg * 180 / Real.pi ≤ 180 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [Complex.arg_le_pi z])
  unfold azimuth
  constructor <;> linarith

private lemma colat_half : colat (1/2) = 120 := by
  have ha : Real.arccos (1/2) = Real.pi/3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  rw [colat, Real.arccos_neg, ha]
  field_simp
  ring

private lemma colat_bounds (x : ℝ) (hx : x ≤ 1/2) : 0 ≤ colat x ∧ colat x ≤ 120 := by
  refine ⟨div_nonneg (mul_nonneg (Real.arccos_nonneg _) (by norm_num)) Real.pi_pos.le, ?_⟩
  rw [← colat_half]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.antitone_arccos (neg_le_neg hx)) (by norm_num))
    Real.pi_pos.le

private lemma colat_trig (x : ℝ) (z : ℂ) (hz : Complex.normSq z = 1 - x ^ 2) :
    Real.cos (rad (colat x)) = -x ∧ Real.sin (rad (colat x)) = ‖z‖ := by
  have h : rad (colat x) = Real.arccos (-x) := by
    unfold rad colat
    field_simp
  have hn : 0 ≤ 1 - x ^ 2 := hz ▸ Complex.normSq_nonneg z
  rw [h, Real.sin_arccos, neg_sq, ← hz, Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  exact ⟨Real.cos_arccos (by nlinarith) (by nlinarith), rfl⟩

/-- The formula remains valid when either transverse vector vanishes. -/
private lemma polar_dot (z w : ℂ) :
    ‖z‖ * ‖w‖ * Real.cos (rad (azimuth w - azimuth z)) =
      (z * (starRingEnd ℂ) w).re := by
  have h : rad (azimuth w - azimuth z) = w.arg - z.arg := by
    unfold rad azimuth
    field_simp
    ring
  rw [h, Real.cos_sub, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  calc
    _ = (‖z‖ * Real.cos z.arg) * (‖w‖ * Real.cos w.arg) +
        (‖z‖ * Real.sin z.arg) * (‖w‖ * Real.sin w.arg) := by ring
    _ = _ := by
      simp only [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      ring

private lemma angular_sep (opp : Bool) (x y : ℝ) (z w : ℂ)
    (hz : Complex.normSq z = 1 - x ^ 2) (hw : Complex.normSq w = 1 - y ^ 2)
    (h : (z * (starRingEnd ℂ) w).re ≤ if opp then (1 - x) * (1 - y) else 1/2 - x*y) :
    Sep opp (colat x) (colat y) (azimuth w - azimuth z) := by
  obtain ⟨hc, hs⟩ := colat_trig x z hz
  obtain ⟨hc', hs'⟩ := colat_trig y w hw
  rw [Sep, hs, hs', polar_dot, hc, hc', neg_mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
  exact h

private lemma make_shell {ι : Type} [inst : DecidableEq ι] (A B : Finset ι)
    (x : ι → ℝ) (z : ι → ℂ) (ha : A.card = 11) (hi : (A ∩ B).card = 3)
    (hx : ∀ i ∈ A \ B, x i ≤ 1/2) (hc : ∀ i ∈ A ∩ B, x i = 1/2)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      Sep false (colat (x i)) (colat (x j)) (azimuth (z j) - azimuth (z i))) :
    Shell (A \ B) (A ∩ B) (fun i => colat (x i)) (fun i => azimuth (z i)) := by
  -- Match the classical union instance inside Shell.
  have he : inst = fun a b : ι => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst inst
  classical
  unfold Shell
  rw [Finset.sdiff_union_inter]
  refine ⟨?_, hi, Finset.disjoint_sdiff_inter A B, ?_, ?_,
    fun i _ => azimuth_bounds (z i), hs⟩
  · rw [Finset.card_sdiff, Finset.inter_comm, hi, ha]
  · exact fun i h => colat_bounds _ (hx i h)
  · intro i h
    exact (congrArg colat (hc i h)).trans colat_half

/-- After reflection the signed displacement along the bond is the smaller of the two
axial coordinates. Both definitions agree exactly on the common circle. -/
private lemma from_axial (h : AngularExclusion) {ι : Type} [DecidableEq ι]
    (A B : Finset ι) (ha : A.card = 11) (hb : B.card = 11) (hi : (A ∩ B).card = 3)
    (v n : ι → ℝ) (z : ι → ℂ)
    (hl : ∀ i ∈ A, n i = 1 ∧ v i ≤ 1/2)
    (hr : ∀ i ∈ B, n i = 2 * v i ∧ 1/2 ≤ v i)
    (hz : ∀ i ∈ A ∪ B, Complex.normSq (z i) = n i - v i * v i)
    (hs : ∀ i ∈ A ∪ B, ∀ j ∈ A ∪ B, i ≠ j →
      (z i * (starRingEnd ℂ) (z j)).re ≤ (n i + n j - 1) / 2 - v i * v j) : False := by
  let x := fun i => min (v i) (1 - v i)
  have left (i) (hm : i ∈ A) : x i = v i := min_eq_left (by linarith [(hl i hm).2])
  have right (i) (hm : i ∈ B) : x i = 1 - v i := min_eq_right (by linarith [(hr i hm).2])
  have cap (i) : x i ≤ 1/2 := by
    unfold x
    linarith [min_le_left (v i) (1 - v i), min_le_right (v i) (1 - v i)]
  have circle (i) (hm : i ∈ A ∩ B) : x i = 1/2 := by
    obtain ⟨hl', hr'⟩ := Finset.mem_inter.mp hm
    linarith [left i hl', right i hr']
  have data (i) (hm : i ∈ A ∪ B) : Complex.normSq (z i) = 1 - x i ^ 2 := by
    rw [hz i hm]
    rcases Finset.mem_union.mp hm with ha'|hb'
    · rw [(hl i ha').1, left i ha']; ring
    · rw [(hr i hb').1, right i hb']; ring
  refine h (A \ B) (B \ A) (A ∩ B) (fun i => colat (x i)) (fun i => azimuth (z i))
    (make_shell A B x z ha hi (fun i _ => cap i) circle ?_) ?_ ?_
  · intro i hi' j hj hij
    have ai := Finset.mem_union_left B hi'
    have aj := Finset.mem_union_left B hj
    apply angular_sep false _ _ _ _ (data i ai) (data j aj)
    simp only [Bool.false_eq_true, if_false, left i hi', left j hj]
    linarith only [hs i ai j aj hij, (hl i hi').1, (hl j hj).1]
  · rw [Finset.inter_comm]
    apply make_shell B A x z hb (by rwa [Finset.inter_comm]) (fun i _ => cap i)
      (by rwa [Finset.inter_comm])
    intro i hi' j hj hij
    have bi := Finset.mem_union_right A hi'
    have bj := Finset.mem_union_right A hj
    apply angular_sep false _ _ _ _ (data i bi) (data j bj)
    simp only [Bool.false_eq_true, if_false, right i hi', right j hj]
    linarith only [hs i bi j bj hij, (hr i hi').1, (hr j hj).1]
  · intro i hi' j hj
    obtain ⟨ai, ni⟩ := Finset.mem_sdiff.mp hi'
    have bj := (Finset.mem_sdiff.mp hj).1
    have ai' := Finset.mem_union_left B ai
    have bj' := Finset.mem_union_right A bj
    apply angular_sep true _ _ _ _ (data i ai') (data j bj')
    simp only [if_true, left i ai, right j bj]
    linarith only [hs i ai' j bj' (fun he => ni (he ▸ bj)), (hl i ai).1, (hr j bj).1]

private lemma tagged_exclusion (h : AngularExclusion) (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1)
    (A B : Finset (EuclideanSpace ℝ (Fin 3))) (ha : A.card = 11) (hb : B.card = 11)
    (hi : (A ∩ B).card = 3) (hp : ∀ p ∈ A, ‖p‖ = 1) (hq : ∀ p ∈ B, dist p e = 1)
    (hf : ∀ p ∈ A, 1 ≤ dist p e) (hg : ∀ p ∈ B, 1 ≤ ‖p‖)
    (hs : ∀ p ∈ A ∪ B, ∀ q ∈ A ∪ B, p ≠ q → 1 ≤ dist p q) : False := by
  classical
  obtain ⟨z, hz⟩ := plane e he
  have hdist (p) : dist p e ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, e⟫ + 1 := by
    rw [dist_eq_norm, norm_sub_sq_real, he, one_pow]
  apply from_axial h A B ha hb hi (fun p => ⟪p, e⟫) (fun p => ‖p‖ ^ 2) z
  · intro p hm
    have hd := hdist p
    rw [hp p hm] at hd ⊢
    exact ⟨one_pow _, by nlinarith [hf p hm]⟩
  · intro p hm
    have hd := hdist p
    rw [hq p hm] at hd
    constructor <;> nlinarith [hg p hm]
  · intro p _
    simpa only [Complex.mul_conj, Complex.ofReal_re, real_inner_self_eq_norm_sq] using hz p p
  · intro p hm q hn hpq
    rw [hz p q]
    have hd := pow_le_pow_left₀ zero_le_one (hs p hm q hn hpq) 2
    rw [dist_eq_norm, norm_sub_sq_real] at hd
    linarith only [hd]

/-- Removing the two centres leaves eight exclusive neighbours on each side and three common sites. -/
theorem geometry (h : AngularExclusion) : OMA.R_touching_close_packed_atoms_share_four_neighbours_R1.H4 := by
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
  · intro p ha
    have hp' := hm p (Finset.mem_union_left B ha)
    exact hsep p hp'.2.2 e (Or.inl heP) hp'.2.1
  · intro p hb
    have hp' := hm p (Finset.mem_union_right A hb)
    simpa using hsep p hp'.2.2 0 (Or.inr h0Q) hp'.1
  · exact fun p ha q hb => hsep p (hm p ha).2.2 q (hm q hb).2.2

end Dimer

namespace Dimer

def mark (a b i : ℕ) : Prop := i = 0 ∨ i = a+1 ∨ i = a+b+2

def OrderedShell (a b : ℕ) (t φ : Fin 11 → ℝ) : Prop :=
  a ≤ b ∧ a + b + b ≤ 8 ∧ Monotone φ ∧
  (∀ i, 0 ≤ φ i ∧ φ i ≤ 360) ∧ (∀ i, 0 ≤ t i ∧ t i ≤ 120) ∧
  (∀ i, mark a b i.val → t i = 120) ∧
  (∀ i j, i < j → Sep false (t i) (t j) (φ j - φ i))

def Eleven : Prop :=
  ∀ (a b : ℕ) (t φ : Fin 11 → ℝ), OrderedShell a b t φ →
    (∀ i j, i ≠ j → ¬mark a b i.val → ¬mark a b j.val → t i + t j ≤ (973 / 5)) → False
end Dimer

namespace Dimer

/-- Sorting the labels by real height allows ties. -/
theorem sortedSites {ι : Type} (S : Finset ι) {n : ℕ} (hn : S.card = n) (φ : ι → ℝ) :
    ∃ f : Fin n ≃ ↥S, Monotone (fun i => φ (f i)) := by
  let e := (Finset.equivFinOfCardEq hn).symm
  let p := fun i => φ (e i)
  exact ⟨(Tuple.sort p).trans e, Tuple.monotone_sort p⟩

section
variable {n : ℕ}

private def turnIndex (k : Fin n) (rev : Bool) (i : Fin n) : Fin n :=
  ⟨if rev then
    if i ≤ k then k.val - i.val else k.val + n - i.val
   else
    if k ≤ i then i.val - k.val else i.val + n - k.val,
   by split_ifs <;> omega⟩

/-- Change the cut of a cyclically ordered set of positions, optionally reversing the order. -/
noncomputable def turn (k : Fin n) (rev : Bool) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (turnIndex k rev) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro i j he
    have hv := congrArg Fin.val he
    simp only [turnIndex] at hv
    split_ifs at hv <;> omega, rfl⟩)

theorem turn_self (k : Fin n) (rev : Bool) : (turn k rev k).val = 0 := by
  change (turnIndex k rev k).val = 0
  simp [turnIndex]

private noncomputable def newPhase (k : Fin n) (rev : Bool) (φ : Fin n → ℝ) (i : Fin n) : ℝ :=
  if rev then (φ k - φ i) + (if i ≤ k then 0 else 360)
  else (φ i - φ k) + (if k ≤ i then 0 else 360)

private lemma phase_bounds (k : Fin n) (rev : Bool) (φ : Fin n → ℝ) (hm : Monotone φ)
    (hb : ∀ i, 0 ≤ φ i ∧ φ i ≤ 360) (i : Fin n) :
    0 ≤ newPhase k rev φ i ∧ newPhase k rev φ i ≤ 360 := by
  unfold newPhase
  split_ifs <;> constructor <;>
    first | linarith [(hb i).1, (hb i).2, (hb k).1, (hb k).2]
          | linarith [hm (show i ≤ k by omega)]
          | linarith [hm (show k ≤ i by omega)]

private lemma phase_le (k : Fin n) (rev : Bool) (φ : Fin n → ℝ) (hm : Monotone φ)
    (hb : ∀ i, 0 ≤ φ i ∧ φ i ≤ 360) (i j : Fin n) (h : turn k rev i ≤ turn k rev j) :
    newPhase k rev φ i ≤ newPhase k rev φ j := by
  change (turnIndex k rev i).val ≤ (turnIndex k rev j).val at h
  simp only [turnIndex] at h
  unfold newPhase
  split_ifs at h ⊢ <;>
    first | exfalso; omega
          | linarith [(hb i).1, (hb i).2, (hb j).1, (hb j).2]
          | linarith [hm (show i ≤ j by omega)]
          | linarith [hm (show j ≤ i by omega)]

private lemma phase_cos (k : Fin n) (rev : Bool) (φ : Fin n → ℝ) (i j : Fin n) :
    Real.cos (rad (newPhase k rev φ j - newPhase k rev φ i)) =
      Real.cos (rad (φ j - φ i)) := by
  have h (x y : ℝ) (a b : Prop) [Decidable a] [Decidable b] :
      Real.cos (rad (x + (if a then 0 else 360) - (y + (if b then 0 else 360)))) =
      Real.cos (rad (x-y)) := by
    split_ifs
    · simp
    · rw [show rad (x + 0 - (y + 360)) = rad (x-y) - 2 * Real.pi by unfold rad; ring,
          Real.cos_sub_two_pi]
    · rw [show rad (x + 360 - (y + 0)) = rad (x-y) + 2 * Real.pi by unfold rad; ring,
          Real.cos_add_two_pi]
    · congr 2
      ring
  cases rev
  · simp only [newPhase, Bool.false_eq_true, if_false, h, sub_sub_sub_cancel_right]
  · simp only [newPhase, if_true, h]
    rw [show rad (φ k - φ j - (φ k - φ i)) = -rad (φ j - φ i) by unfold rad; ring,
      Real.cos_neg]

theorem rotate_phase (k : Fin n) (rev : Bool) (φ : Fin n → ℝ)
    (hm : Monotone φ) (hb : ∀ i, 0 ≤ φ i ∧ φ i ≤ 360) :
    ∃ ψ : Fin n → ℝ, Monotone ψ ∧ (∀ i, 0 ≤ ψ i ∧ ψ i ≤ 360) ∧
      (∀ i j, Real.cos (rad (ψ j - ψ i)) =
        Real.cos (rad (φ ((turn k rev).symm j) - φ ((turn k rev).symm i)))) ∧
      ψ (turn k rev k) = 0 := by
  refine ⟨newPhase k rev φ ∘ (turn k rev).symm, ?_,
    fun i => phase_bounds k rev φ hm hb _, fun i j => phase_cos k rev φ _ _, ?_⟩
  · intro i j hij
    apply phase_le k rev φ hm hb
    simpa using hij
  · simp [newPhase]

end

/-- Sorting the three gap sizes fixes a cut and direction up to ties. -/
private lemma choose_cut (x y z : Fin 11) (hxy : x < y) (hyz : y < z) :
    ∃ (a b : ℕ) (k : Fin 11) (rev : Bool), a ≤ b ∧ a + b + b ≤ 8 ∧
      ∀ i, mark a b (turn k rev i).val ↔ i = x ∨ i = y ∨ i = z := by
  let p := y.val - x.val - 1
  let q := z.val - y.val - 1
  let r := 10 - z.val + x.val
  have ht : p + q + r = 8 := by omega
  have hord : (p ≤ q ∧ q ≤ r) ∨ (q ≤ r ∧ r ≤ p) ∨ (r ≤ p ∧ p ≤ q) ∨
      (p ≤ r ∧ r ≤ q) ∨ (q ≤ p ∧ p ≤ r) ∨ (r ≤ q ∧ q ≤ p) := by omega
  rcases hord with h | h | h | h | h | h
  all_goals
    first
    | refine ⟨p, q, x, false, h.1, by omega, ?_⟩
    | refine ⟨q, r, y, false, h.1, by omega, ?_⟩
    | refine ⟨r, p, z, false, h.1, by omega, ?_⟩
    | refine ⟨p, r, y, true, h.1, by omega, ?_⟩
    | refine ⟨q, p, z, true, h.1, by omega, ?_⟩
    | refine ⟨r, q, x, true, h.1, by omega, ?_⟩
  all_goals
    intro i
    simp [turn, turnIndex, mark]
    split_ifs <;> omega

private lemma common_positions {ι : Type} [DecidableEq ι] (A C : Finset ι)
    (hc : C.card = 3) (f : Fin 11 ≃ ↥(A ∪ C)) :
    ∃ (a b : ℕ) (k : Fin 11) (rev : Bool), a ≤ b ∧ a + b + b ≤ 8 ∧
      ∀ i, mark a b (turn k rev i).val ↔ (f i).val ∈ C := by
  let R := Finset.univ.filter (fun i => (f i).val ∈ C)
  have hr : R.card = 3 := by
    rw [← hc]
    apply Finset.card_bij (fun i _ => (f i).val)
    · exact fun i hi => (Finset.mem_filter.mp hi).2
    · exact fun i _ j _ h => f.injective (Subtype.ext h)
    · intro p hp
      let u : ↥(A ∪ C) := ⟨p, Finset.mem_union_right _ hp⟩
      refine ⟨f.symm u, ?_, ?_⟩
      · simpa [R, u] using hp
      · simp [u]
  let e := R.orderEmbOfFin hr
  obtain ⟨a, b, k, rev, ha, hb, hmark⟩ := choose_cut (e 0) (e 1) (e 2)
    (e.strictMono (by decide)) (e.strictMono (by decide))
  refine ⟨a, b, k, rev, ha, hb, fun i => ?_⟩
  have hi : (f i).val ∈ C ↔ i ∈ Set.range e := by
    rw [show Set.range e = (R : Set (Fin 11)) from R.range_orderEmbOfFin hr]
    simp [R]
  rw [hi, hmark, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp


private lemma shell_violation (h : Eleven) {ι : Type} (A C : Finset ι)
    (t φ : ι → ℝ) (hs : Shell A C t φ) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ (973 / 5) < t i + t j := by
  classical
  by_contra! hall
  obtain ⟨ha, hc, hd, ht, htC, hp, hsep⟩ := hs
  have hn : (A ∪ C).card = 11 := by rw [Finset.card_union_of_disjoint hd, ha, hc]
  obtain ⟨f, hsort⟩ := sortedSites (A ∪ C) hn φ
  obtain ⟨a, b, k, rev, hab, hsize, hmark⟩ := common_positions A C hc f
  obtain ⟨ψ, hm, hb, hcos, _⟩ := rotate_phase k rev _ hsort (fun i => hp _ (f i).property)
  let g := (turn k rev).symm.trans f
  let v := fun i => t (g i)
  have hmC (i) : mark a b i.val ↔ (g i).val ∈ C := by
    simpa [g] using hmark ((turn k rev).symm i)
  have hmA (i) (hi : ¬mark a b i.val) : (g i).val ∈ A :=
    (Finset.mem_union.mp (g i).property).resolve_right ((hmC i).not.mp hi)
  have hg {i j} (hij : i ≠ j) : (g i).val ≠ (g j).val :=
    fun he => hij (g.injective (Subtype.ext he))
  have hordered : OrderedShell a b v ψ := by
    refine ⟨hab, hsize, hm, hb, ?_, ?_, ?_⟩
    · intro i
      rcases Finset.mem_union.mp (g i).property with hA | hC
      · exact ht _ hA
      · unfold v
        rw [htC _ hC]
        norm_num
    · exact fun i hi => htC _ ((hmC i).mp hi)
    · intro i j hij
      unfold Sep
      rw [hcos]
      exact hsep _ (g i).property _ (g j).property (hg hij.ne)
  exact h a b v ψ hordered (fun i j hij hi hj =>
    hall _ (hmA i hi) _ (hmA j hj) (hg hij))

/-- The sum bound and the cap together put both chosen sites at colatitude at least 74.6°. -/
theorem shell_extremes (h : Eleven) {ι : Type} (A C : Finset ι) (t φ : ι → ℝ)
    (hs : Shell A C t φ) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ (373 / 5) ≤ t j ∧ t j ≤ t i ∧ (973 / 5) ≤ t i + t j := by
  obtain ⟨p, hp, q, hq, hpq, hv⟩ := shell_violation h A C t φ hs
  rcases le_total (t q) (t p) with hqp | hpq'
  · exact ⟨p, hp, q, hq, hpq, by linarith [(hs.2.2.2.1 p hp).2], hqp, hv.le⟩
  · exact ⟨q, hq, p, hp, hpq.symm, by linarith [(hs.2.2.2.1 q hq).2], hpq', by linarith⟩

end Dimer

namespace Dimer

def across (i j : ℕ) : Bool :=
  decide ((3 ≤ i ∧ i < 5 ∧ 5 ≤ j) ∨ (3 ≤ j ∧ j < 5 ∧ 5 ≤ i))

/-- Labels 0,1,2 are shared. The next two pairs are the selected sites in each shell,
ordered within each pair by increasing colatitude. The permutation sorts the azimuths. -/
def Seven : Prop :=
  ∀ (t φ : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)), σ 0 = 0 → Monotone (φ ∘ σ) →
    (∀ i, 0 ≤ φ i ∧ φ i ≤ 360) → (∀ i, 0 ≤ t i ∧ t i ≤ 120) →
    (∀ i, i.val < 3 → t i = 120) →
    ((373 / 5) ≤ t 3 ∧ t 3 ≤ t 4 ∧ (973 / 5) ≤ t 3 + t 4) →
    ((373 / 5) ≤ t 5 ∧ t 5 ≤ t 6 ∧ (973 / 5) ≤ t 5 + t 6) →
    (∀ i j, i < j → Sep (across (σ i).val (σ j).val)
      (t (σ i)) (t (σ j)) (φ (σ j) - φ (σ i))) → False

/-- Cut the sorted circle at shared site zero. Reindex the phases by site label again. -/
private lemma seven_sorted (h : Seven) (t φ : Fin 7 → ℝ)
    (hp : ∀ i, 0 ≤ φ i ∧ φ i ≤ 360) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 120)
    (hc : ∀ i, i.val < 3 → t i = 120)
    (ha : (373 / 5) ≤ t 3 ∧ t 3 ≤ t 4 ∧ (973 / 5) ≤ t 3 + t 4)
    (hb : (373 / 5) ≤ t 5 ∧ t 5 ≤ t 6 ∧ (973 / 5) ≤ t 5 + t 6)
    (hs : ∀ i j, i ≠ j → Sep (across i.val j.val) (t i) (t j) (φ j - φ i)) : False := by
  let τ := Tuple.sort φ
  let k := τ.symm 0
  obtain ⟨ψ, hm, hψ, hd, _⟩ := rotate_phase k false (φ ∘ τ) (Tuple.monotone_sort φ)
    (fun i => hp (τ i))
  let σ := (turn k false).symm.trans τ
  have hσ : σ 0 = 0 := by
    have hk : turn k false k = 0 := Fin.ext (turn_self k false)
    change τ ((turn k false).symm 0) = 0
    rw [← hk, Equiv.symm_apply_apply, hk]
    exact τ.apply_symm_apply 0
  refine h t (ψ ∘ σ.symm) σ hσ ?_ (fun i => hψ (σ.symm i)) ht hc ha hb ?_
  · simpa [Function.comp_def] using hm
  · intro i j hij
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sep, hd]
    exact hs _ _ (σ.injective.ne hij.ne)

/-- Within each shell the selected sites are distinct. Cross-shell constraints apply
even if the abstract index sets A and B overlap. -/
private def labels {ι : Type} (A B C : Finset ι) (f : Fin 7 → ι) : Prop :=
  (∀ i : Fin 7, i.val < 3 → f i ∈ C) ∧
  (∀ i j : Fin 7, i.val < 3 → j.val < 3 → i ≠ j → f i ≠ f j) ∧
  (∀ i : Fin 7, 3 ≤ i.val → i.val < 5 → f i ∈ A) ∧
  (∀ i : Fin 7, 5 ≤ i.val → f i ∈ B) ∧ f 3 ≠ f 4 ∧ f 5 ≠ f 6

private lemma same_pair {ι : Type} {A C : Finset ι} {t φ : ι → ℝ}
    (s : Shell A C t φ) (f : Fin 7 → ι) (a b : Fin 7)
    (hc : ∀ i : Fin 7, i.val < 3 → f i ∈ C)
    (hd : ∀ i j : Fin 7, i.val < 3 → j.val < 3 → i ≠ j → f i ≠ f j)
    (ha : f a ∈ A ∧ f b ∈ A ∧ f a ≠ f b)
    (i j : Fin 7) (hne : i ≠ j)
    (hi : i.val < 3 ∨ i = a ∨ i = b) (hj : j.val < 3 ∨ j = a ∨ j = b) :
    Sep false (t (f i)) (t (f j)) (φ (f j) - φ (f i)) := by
  classical
  obtain ⟨_, _, hdis, _, _, _, hsep⟩ := s
  have hm (k : Fin 7) (hk : k.val < 3 ∨ k = a ∨ k = b) : f k ∈ A ∪ C := by
    rcases hk with hk|rfl|rfl
    · exact Finset.mem_union_right _ (hc k hk)
    · exact Finset.mem_union_left _ ha.1
    · exact Finset.mem_union_left _ ha.2.1
  apply hsep _ (hm i hi) _ (hm j hj)
  have hnot {x y} (hx : x ∈ C) (hy : y ∈ A) : x ≠ y :=
    fun h => Finset.disjoint_left.mp hdis hy (h ▸ hx)
  rcases hi with hi|rfl|rfl <;> rcases hj with hj|rfl|rfl
  · exact hd i j hi hj hne
  · exact hnot (hc i hi) ha.1
  · exact hnot (hc i hi) ha.2.1
  · exact (hnot (hc j hj) ha.1).symm
  · exact (hne rfl).elim
  · exact ha.2.2
  · exact (hnot (hc j hj) ha.2.1).symm
  · exact ha.2.2.symm
  · exact (hne rfl).elim

private lemma labelled_pair {ι : Type} {A B C : Finset ι} {t φ : ι → ℝ}
    (sa : Shell A C t φ) (sb : Shell B C t φ)
    (hx : ∀ i ∈ A, ∀ j ∈ B, Sep true (t i) (t j) (φ j - φ i))
    (f : Fin 7 → ι) (hf : labels A B C f) (i j : Fin 7) (hne : i ≠ j) :
    Sep (across i.val j.val) (t (f i)) (t (f j)) (φ (f j) - φ (f i)) := by
  obtain ⟨hc, hd, left, right, h34, h56⟩ := hf
  cases h : across i.val j.val
  · simp only [across, decide_eq_false_iff_not] at h
    by_cases h' : i.val < 5 ∧ j.val < 5
    · exact same_pair sa f 3 4 hc hd
        ⟨left 3 (by decide) (by decide), left 4 (by decide) (by decide), h34⟩
        i j hne (by omega) (by omega)
    · exact same_pair sb f 5 6 hc hd ⟨right 5 (by decide), right 6 (by decide), h56⟩
        i j hne (by omega) (by omega)
  · rcases of_decide_eq_true h with ⟨hl, hm, hr⟩ | ⟨hl, hm, hr⟩
    · exact hx _ (left i hl hm) _ (right j hr)
    · rw [Sep, show rad (φ (f j) - φ (f i)) = -rad (φ (f i) - φ (f j)) by unfold rad; ring,
        Real.cos_neg, mul_comm (Real.sin (rad (t (f i)))),
        mul_comm (1 + Real.cos (rad (t (f i))))]
      exact hx _ (left j hl hm) _ (right i hr)

private lemma label_angles {ι : Type} {A B C : Finset ι} {t φ : ι → ℝ}
    (sa : Shell A C t φ) (sb : Shell B C t φ) (f : Fin 7 → ι) (hf : labels A B C f)
    (i : Fin 7) : (0 ≤ φ (f i) ∧ φ (f i) ≤ 360) ∧ (0 ≤ t (f i) ∧ t (f i) ≤ 120) := by
  classical
  obtain ⟨hc, _, left, right, _⟩ := hf
  obtain ⟨_, _, _, ta, tc, pa, _⟩ := sa
  obtain ⟨_, _, _, tb, _, pb, _⟩ := sb
  by_cases h : i.val < 3
  · refine ⟨pa _ (Finset.mem_union_right _ (hc i h)), ?_⟩
    rw [tc _ (hc i h)]
    norm_num
  by_cases h' : i.val < 5
  · have hi := left i (by omega) h'
    exact ⟨pa _ (Finset.mem_union_left _ hi), ta _ hi⟩
  · have hi := right i (by omega)
    exact ⟨pb _ (Finset.mem_union_left _ hi), tb _ hi⟩

private lemma common_labels {ι : Type} (C : Finset ι) (hc : C.card = 3)
    (p q r s : ι) : ∃ f : Fin 7 → ι,
      (∀ i : Fin 7, i.val < 3 → f i ∈ C) ∧
      (∀ i j : Fin 7, i.val < 3 → j.val < 3 → i ≠ j → f i ≠ f j) ∧
      f 3 = p ∧ f 4 = q ∧ f 5 = r ∧ f 6 = s := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc
  refine ⟨![x, y, z, p, q, r, s], ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp
  · intro i j hi hj hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    all_goals first | exact (hij rfl).elim | exact hxy | exact hxz | exact hyz |
      exact hxy.symm | exact hxz.symm | exact hyz.symm

/-- Retain both selected pairs and the three common sites, preserving all pair constraints. -/
theorem reduce (hs : ∀ {ι : Type} (A C : Finset ι) (t φ : ι → ℝ), Shell A C t φ →
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ (373 / 5) ≤ t j ∧ t j ≤ t i ∧ (973 / 5) ≤ t i + t j)
    (h7 : Seven) : AngularExclusion := by
  intro ι A B C t φ sa sb hx
  obtain ⟨a, ha, b, hb, hn, hl, hm, hu⟩ := hs A C t φ sa
  obtain ⟨c, hc, d, hd, hn', hl', hm', hu'⟩ := hs B C t φ sb
  obtain ⟨f, hf, hinj, e3, e4, e5, e6⟩ := common_labels C sa.2.1 b a d c
  have lab : labels A B C f := by
    refine ⟨hf, hinj, ?_, ?_, ?_, ?_⟩
    · intro i hi hi'
      rcases (show i = 3 ∨ i = 4 by omega) with rfl|rfl
      · exact e3.symm ▸ hb
      · exact e4.symm ▸ ha
    · intro i hi
      rcases (show i = 5 ∨ i = 6 by omega) with rfl|rfl
      · exact e5.symm ▸ hd
      · exact e6.symm ▸ hc
    · rw [e3, e4]; exact hn.symm
    · rw [e5, e6]; exact hn'.symm
  have angles := label_angles sa sb f lab
  refine seven_sorted h7 (t ∘ f) (φ ∘ f) (fun i => (angles i).1) (fun i => (angles i).2)
    (fun i hi => sa.2.2.2.2.1 _ (hf i hi)) ?_ ?_ (labelled_pair sa sb hx f lab)
  · simp only [Function.comp_apply, e3, e4]
    exact ⟨hl, hm, by rwa [add_comm]⟩
  · simp only [Function.comp_apply, e5, e6]
    exact ⟨hl', hm', by rwa [add_comm]⟩

end Dimer

namespace Dimer

/-- Horner evaluation of the first ten cosine terms, scaled by 18! · 7276564^18. -/
private def cosNumerator (n : ℕ) : ℤ :=
  let z := (127 * (n : ℤ)) ^ 2
  6402373705728000 * 7276564 ^ 18 - z * (
    3201186852864000 * 7276564 ^ 16 - z * (
    266765571072000 * 7276564 ^ 14 - z * (
    8892185702400 * 7276564 ^ 12 - z * (
    158789030400 * 7276564 ^ 10 - z * (
    1764322560 * 7276564 ^ 8 - z * (
    13366080 * 7276564 ^ 6 - z * (
    73440 * 7276564 ^ 4 - z * (
    306 * 7276564 ^ 2 - z))))))))

/-- Cosine at n thousandths of a degree, scaled by 10^8. -/
def approxCos (n : ℕ) : ℤ :=
  100000000 * cosNumerator n / (6402373705728000 * 7276564 ^ 18)

private noncomputable def cosTaylor (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, (-1) ^ i * (x ^ (2 * i) / (Nat.factorial (2 * i) : ℝ))

private lemma approxCos_floor (n : ℕ) :
    approxCos n = ⌊100000000 * cosTaylor (127 * n / 7276564)⌋ := by
  have hd : (0 : ℤ) ≤ 6402373705728000 * 7276564 ^ 18 := by positivity
  have hf := Int.floor_div_cast_of_nonneg hd (((100000000 * cosNumerator n : ℤ) : ℝ))
  rw [Int.floor_intCast] at hf
  unfold approxCos
  rw [← hf]
  congr 1
  unfold cosNumerator cosTaylor
  push_cast
  norm_num [Finset.sum_range_succ, Nat.factorial]
  ring

private lemma tail_decreasing {x : ℝ} (hx : |x| ≤ 3.15) :
    Antitone (fun k : ℕ => x ^ (2 * (k + 10)) / (Nat.factorial (2 * (k + 10)) : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [show k + 1 + 10 = k + 10 + 1 by omega, Nat.mul_succ, pow_add,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hsq := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hsq
  have hpos : 0 ≤ x ^ (2 * (k + 10)) := by rw [pow_mul]; positivity
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [← mul_assoc (_ + 1 + 1 : ℝ), ← mul_assoc (x ^ _)]
  gcongr
  nlinarith

private lemma cosTaylor_error {x : ℝ} (hx : |x| ≤ 3.15) :
    |cosTaylor x - Real.cos x| ≤ 1 / 200000000 := by
  have h := (hasSum_nat_add_iff' 10).mpr (Real.hasSum_cos x)
  simp only [pow_add, show (-1 : ℝ) ^ 10 = 1 by norm_num, mul_one, mul_div_assoc] at h
  have lo := (tail_decreasing hx).alternating_series_le_tendsto h.tendsto_sum_nat 0
  have hi := (tail_decreasing hx).tendsto_le_alternating_series h.tendsto_sum_nat 0
  simp only [mul_zero, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_range_one, pow_zero, one_mul] at lo hi
  rw [cosTaylor, abs_sub_comm, abs_of_nonneg lo]
  apply hi.trans
  calc
    _ ≤ (3.15 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hpow := pow_le_pow_left₀ (abs_nonneg x) hx (2 * 10)
      rw [pow_mul, sq_abs] at hpow
      rw [pow_mul]
      exact hpow
    _ ≤ _ := by norm_num [Nat.factorial]

/-- At most 180 degrees, the rational conversion changes the angle by at most 10⁻⁹. -/
private lemma angle_error (n : ℕ) (hn : n ≤ 180000) :
    |127 * (n : ℝ) / 7276564 - rad ((n : ℝ) / 1000)| ≤ 1 / 1000000000 := by
  have hn' : (n : ℝ) ≤ 180000 := by exact_mod_cast hn
  have lo := mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (Nat.cast_nonneg n)
  have hi := mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (Nat.cast_nonneg n)
  unfold rad
  rw [abs_le]
  constructor <;> linarith only [lo, hi, hn', Nat.cast_nonneg (α := ℝ) n]

/-- Certified error in the integer approximation on the entire half-turn. -/
theorem approxCos_spec (n : ℕ) (hn : n ≤ 180000) :
    |(approxCos n : ℝ) - 100000000 * Real.cos (rad ((n : ℝ) / 1000))| ≤ 2 := by
  let x : ℝ := 127 * n / 7276564
  have hx : |x| ≤ 3.15 := by
    have hn' : (n : ℝ) ≤ 180000 := by exact_mod_cast hn
    unfold x
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h := (abs_sub_le (cosTaylor x) (Real.cos x) (Real.cos (rad ((n : ℝ) / 1000)))).trans
    (add_le_add (cosTaylor_error hx) ((Real.abs_cos_sub_cos_le _ _).trans (angle_error n hn)))
  rw [approxCos_floor]
  change |(⌊100000000 * cosTaylor x⌋ : ℝ) - _| ≤ 2
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2, Int.floor_le (100000000 * cosTaylor x),
    Int.lt_floor_add_one (100000000 * cosTaylor x)]

end Dimer

namespace Dimer

/-- On an arc of length at most π, a linear functional below a nonnegative
threshold at an interior point must also be below it at some endpoint. -/
private lemma arc_endpoint (l x h A B k : ℝ) (hl : l ≤ x) (hh : x ≤ h)
    (hd : h - l ≤ Real.pi) (hk : 0 ≤ k) (hx : Real.sin x * A + Real.cos x * B ≤ k) :
    Real.sin l * A + Real.cos l * B ≤ k ∨ Real.sin h * A + Real.cos h * B ≤ k := by
  rcases hl.eq_or_lt with rfl | hl
  · exact Or.inl hx
  rcases hh.eq_or_lt with rfl | hh
  · exact Or.inr hx
  have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < h - x by linarith) (by linarith)
  have hq := Real.sin_pos_of_pos_of_lt_pi (show 0 < x - l by linarith) (by linarith)
  have hr := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hd
  have hs : Real.sin (h-l) ≤ Real.sin (h-x) + Real.sin (x-l) := by
    rw [show h-l = h-x + (x-l) by ring, Real.sin_add]
    simpa only [one_mul, mul_one] using add_le_add
      (mul_le_mul_of_nonneg_left (Real.cos_le_one (x-l)) hp.le)
      (mul_le_mul_of_nonneg_right (Real.cos_le_one (h-x)) hq.le)
  have hi : Real.sin (h-x) * (Real.sin l * A + Real.cos l * B) +
      Real.sin (x-l) * (Real.sin h * A + Real.cos h * B) =
      Real.sin (h-l) * (Real.sin x * A + Real.cos x * B) := by
    simp only [Real.sin_sub]
    ring
  by_contra! H
  have hlt := add_lt_add (mul_lt_mul_of_pos_left H.1 hp) (mul_lt_mul_of_pos_left H.2 hq)
  rw [← add_mul, hi] at hlt
  exact hlt.not_ge ((mul_le_mul_of_nonneg_left hx hr).trans (mul_le_mul_of_nonneg_right hs hk))

/-- Both same-shell and opposite-shell separation have the linear form above
when one colatitude is fixed. This formulation also covers a pole. -/
private lemma sep_endpoint (b : Bool) (l h v w a : ℝ) (hl : 0 ≤ l) (hh : h ≤ 120)
    (hv : l ≤ v ∧ v ≤ h) (H : Sep b v w a) : Sep b l w a ∨ Sep b h w a := by
  let A := Real.sin (rad w) * Real.cos (rad a)
  let B := if b then -(1 + Real.cos (rad w)) else Real.cos (rad w)
  let k := if b then 1 + Real.cos (rad w) else (1:ℝ)/2
  have form (u : ℝ) : Sep b u w a ↔ Real.sin (rad u) * A + Real.cos (rad u) * B ≤ k := by
    cases b <;> simp only [Sep, A, B, k, if_true, Bool.false_eq_true, if_false] <;>
      constructor <;> intro h' <;> linarith only [h']
  have hk : 0 ≤ k := by
    cases b <;> simp only [k, if_true, Bool.false_eq_true, if_false] <;>
      linarith [Real.neg_one_le_cos (rad w)]
  rw [form, form]
  apply arc_endpoint _ _ _ _ _ _ _ _ _ hk ((form v).mp H)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv.1 Real.pi_pos.le) (by norm_num)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv.2 Real.pi_pos.le) (by norm_num)
  · unfold rad
    linarith [mul_le_mul_of_nonneg_right hh Real.pi_pos.le, mul_nonneg hl Real.pi_pos.le, Real.pi_pos]

private lemma sep_swap (b : Bool) (v w a : ℝ) (H : Sep b v w a) : Sep b w v a := by
  unfold Sep at *
  rw [mul_comm (Real.sin (rad w)), mul_comm (1 + Real.cos (rad w)), mul_comm (Real.cos (rad w))]
  exact H

/-- A feasible pair in a colatitude rectangle gives a feasible corner with the
same azimuth difference. The corner need not realize the other pairs. -/
theorem sep_corner (b : Bool) (l h s t v w : ℝ) (hl : 0 ≤ l) (hh : h ≤ 120)
    (hs : 0 ≤ s) (ht : t ≤ 120) (hv : l ≤ v ∧ v ≤ h) (hw : s ≤ w ∧ w ≤ t)
    (a : ℝ) (H : Sep b v w a) :
    Sep b l s a ∨ Sep b l t a ∨ Sep b h s a ∨ Sep b h t a := by
  have cut (r : ℝ) (hr : Sep b r w a) : Sep b r s a ∨ Sep b r t a := by
    exact (sep_endpoint b s t w r a hs ht hw (sep_swap b r w a hr)).imp
      (sep_swap b s r a) (sep_swap b t r a)
  rw [← or_assoc]
  exact (sep_endpoint b l h v w a hl hh hv H).imp (cut l) (cut h)

end Dimer

namespace Dimer

/-- A positive gap passes when the separation inequality fails strictly at
the proposed angle, with a margin of 30 times the square of the scale.
Gaps beyond a half turn are tested at a half turn to certify infeasibility. -/
def test (opp : Bool) (t u g : ℕ) : Bool :=
  (g == 0) || decide (
    (if opp then (100000000 + approxCos t) * (100000000 + approxCos u)
      else 5000000000000000 - approxCos t * approxCos u) * 100000000 +
      300000000000000000 <
    approxCos (Nat.dist 90000 t) * approxCos (Nat.dist 90000 u) *
      approxCos (min g 180000))

private lemma sin_spec (n : ℕ) (hn : n ≤ 120000) :
    |(approxCos (Nat.dist 90000 n) : ℝ) - 100000000 * Real.sin (rad ((n : ℝ) / 1000))| ≤ 2 := by
  have hd : Nat.dist 90000 n ≤ 180000 := by unfold Nat.dist; omega
  have hc := approxCos_spec _ hd
  rw [← Real.cos_pi_div_two_sub]
  rcases le_total n 90000 with h | h
  · rw [show Nat.dist 90000 n = 90000 - n by unfold Nat.dist; omega, Nat.cast_sub h,
      Nat.cast_ofNat, show rad ((90000 - (n : ℝ)) / 1000) = Real.pi / 2 - rad (n / 1000) by
        unfold rad; ring] at hc
    rwa [show Nat.dist 90000 n = 90000 - n by unfold Nat.dist; omega]
  · rw [show Nat.dist 90000 n = n - 90000 by unfold Nat.dist; omega, Nat.cast_sub h,
      Nat.cast_ofNat, show rad (((n : ℝ) - 90000) / 1000) = -(Real.pi / 2 - rad (n / 1000)) by
        unfold rad; ring, Real.cos_neg] at hc
    rwa [show Nat.dist 90000 n = n - 90000 by unfold Nat.dist; omega]

private lemma prod_error {a b x y e m n : ℝ} (ha : |a - x| ≤ e) (hb : |b - y| ≤ 2)
    (hx : |x| ≤ m) (hy : |y| ≤ n) : |a*b - x*y| ≤ e*(n+2) + m*2 := by
  have hb' : |b| ≤ n + 2 := by
    rw [← sub_add_cancel b y, add_comm]
    exact (abs_add_le _ _).trans (add_le_add hy hb)
  rw [show a*b - x*y = (a-x)*b + x*(b-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hb' (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx))

private lemma scaled_abs {x : ℝ} (hx : |x| ≤ 1) : |100000000*x| ≤ 100000000 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100000000)]
  linarith

private lemma triple_upper {a b c x y z : ℝ}
    (ha : |a - 100000000*x| ≤ 2) (hb : |b - 100000000*y| ≤ 2)
    (hc : |c - 100000000*z| ≤ 2) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    a*b*c ≤ 1000000000000000000000000 * (x*y*z) + 70000000000000000 := by
  have hp := prod_error ha hb (scaled_abs hx) (scaled_abs hy)
  have hm : |100000000*x * (100000000*y)| ≤ 100000000*100000000 := by
    rw [abs_mul]
    exact mul_le_mul (scaled_abs hx) (scaled_abs hy) (abs_nonneg _) (by norm_num)
  linarith only [(abs_le.mp (prod_error hp hc hm (scaled_abs hz))).2]

private lemma shifted_abs {x : ℝ} (hx : |x| ≤ 1) : |100000000 + 100000000*x| ≤ 200000000 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 100000000)]
  linarith only [scaled_abs hx]

private lemma threshold_lower (opp : Bool) {d e x y : ℝ}
    (hd : |d - 100000000*x| ≤ 2) (he : |e - 100000000*y| ≤ 2)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    1000000000000000000000000 * (if opp then (1+x)*(1+y) else 1/2-x*y) ≤
    (if opp then (100000000+d)*(100000000+e) else 5000000000000000-d*e) *
      100000000 + 90000000000000000 := by
  cases opp
  · simp only [Bool.false_eq_true, if_false]
    linarith only [(abs_le.mp (prod_error hd he (scaled_abs hx) (scaled_abs hy))).2]
  · simp only [if_true]
    have hd' : |100000000+d - (100000000+100000000*x)| ≤ 2 := by simpa using hd
    have he' : |100000000+e - (100000000+100000000*y)| ≤ 2 := by simpa using he
    linarith only [(abs_le.mp (prod_error hd' he' (shifted_abs hx) (shifted_abs hy))).1]

private lemma test_corner (opp : Bool) (t u g : ℕ) (ht : t ≤ 120000) (hu : u ≤ 120000)
    (hg : g ≠ 0) (h : test opp t u g = true) :
    ¬ Sep opp (t / 1000) (u / 1000) ((min g 180000 : ℕ) / 1000) := by
  intro sep
  simp only [test, Bool.or_eq_true, beq_iff_eq, hg, false_or, decide_eq_true_iff] at h
  have hc := (Int.cast_lt (R := ℝ)).mpr h
  push_cast at hc
  have lhs := triple_upper (sin_spec t ht) (sin_spec u hu)
    (approxCos_spec _ (min_le_right g 180000)) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    (Real.abs_cos_le_one _)
  have rhs := threshold_lower opp (approxCos_spec t (by omega)) (approxCos_spec u (by omega))
    (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  unfold Sep at sep
  linarith only [hc, lhs, rhs, sep]

private lemma sin_rad_nonneg {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 120) : 0 ≤ Real.sin (rad x) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · unfold rad
    exact div_nonneg (mul_nonneg hx.1 Real.pi_pos.le) (by norm_num)
  · unfold rad
    linarith only [mul_le_mul_of_nonneg_right hx.2 Real.pi_pos.le, Real.pi_pos]

/-- The two azimuth directions give the same cosine. The smaller angle
therefore controls the lower bound in either direction. -/
private lemma gap_bound (opp : Bool) (t u v : ℝ) (g : ℕ)
    (ht : 0 ≤ t ∧ t ≤ 120) (hu : 0 ≤ u ∧ u ≤ 120) (hv : 0 ≤ v ∧ v ≤ 360)
    (sep : Sep opp t u v) (bad : ¬ Sep opp t u ((min g 180000 : ℕ) / 1000)) :
    (g : ℝ) ≤ 1000*v ∧ 1000*v ≤ 360000 - g := by
  let a := min v (360-v)
  have ha : 0 ≤ a := le_min hv.1 (by linarith [hv.2])
  have hb : a ≤ 180 := by unfold a; rw [min_le_iff]; grind
  have hc : Real.cos (rad a) = Real.cos (rad v) := by
    unfold a
    rcases min_choice v (360-v) with h | h
    · rw [h]
    · rw [h, show rad (360-v) = 2*Real.pi - rad v by unfold rad; ring, Real.cos_two_pi_sub]
  have hd : ((min g 180000 : ℕ) : ℝ) / 1000 < a := by
    by_contra! hp
    apply bad
    apply le_trans _ sep
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sin_rad_nonneg ht) (sin_rad_nonneg hu))
    rw [← hc]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · unfold rad
      exact div_nonneg (mul_nonneg ha Real.pi_pos.le) (by norm_num)
    · have hm : ((min g 180000 : ℕ) : ℝ) ≤ 180000 := by exact_mod_cast min_le_right g 180000
      unfold rad
      linarith only [mul_le_mul_of_nonneg_right hm Real.pi_pos.le]
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp Real.pi_pos.le) (by norm_num)
  rw [Nat.cast_min, Nat.cast_ofNat, div_lt_iff₀ (by norm_num : (0 : ℝ) < 1000), min_lt_iff] at hd
  have hg := hd.resolve_right (by linarith)
  exact ⟨by linarith [show a ≤ v from min_le_left _ _],
    by linarith [show a ≤ 360-v from min_le_right _ _]⟩

/-- Tests at four corners certify the whole colatitude rectangle.
All integral arguments are in millidegrees, and real angles are in degrees. -/
theorem test_spec (opp : Bool) (l h s r g : ℕ) (t u v : ℝ) (th : h ≤ 120000) (ur : r ≤ 120000)
    (xt : (l : ℝ) ≤ 1000*t ∧ 1000*t ≤ h) (xu : (s : ℝ) ≤ 1000*u ∧ 1000*u ≤ r)
    (hv : 0 ≤ v ∧ v ≤ 360) (sep : Sep opp t u v)
    (ll : test opp l s g = true) (lh : test opp l r g = true)
    (hl : test opp h s g = true) (hh : test opp h r g = true) :
    (g : ℝ) ≤ 1000*v ∧ 1000*v ≤ 360000 - g := by
  by_cases hg : g = 0
  · subst g
    rw [Nat.cast_zero]
    constructor <;> linarith [hv.1, hv.2]
  have ht : (h : ℝ) / 1000 ≤ 120 := by linarith [show (h : ℝ) ≤ 120000 by exact_mod_cast th]
  have hu : (r : ℝ) / 1000 ≤ 120 := by linarith [show (r : ℝ) ≤ 120000 by exact_mod_cast ur]
  have ht' : (l : ℝ) / 1000 ≤ t ∧ t ≤ h / 1000 := by constructor <;> linarith [xt.1, xt.2]
  have hu' : (s : ℝ) / 1000 ≤ u ∧ u ≤ r / 1000 := by constructor <;> linarith [xu.1, xu.2]
  have lt : l ≤ 120000 := by exact_mod_cast (show (l : ℝ) ≤ 120000 by linarith [ht'.1, ht'.2])
  have su : s ≤ 120000 := by exact_mod_cast (show (s : ℝ) ≤ 120000 by linarith [hu'.1, hu'.2])
  have zl : (0 : ℝ) ≤ l / 1000 := by positivity
  have zs : (0 : ℝ) ≤ s / 1000 := by positivity
  apply gap_bound opp t u v g ⟨zl.trans ht'.1, ht'.2.trans ht⟩
    ⟨zs.trans hu'.1, hu'.2.trans hu⟩ hv sep
  intro bad
  rcases sep_corner opp _ _ _ _ t u zl ht zs hu ht' hu' _ bad with h₁ | h₂ | h₃ | h₄
  · exact test_corner opp l s g lt su hg ll h₁
  · exact test_corner opp l r g lt ur hg lh h₂
  · exact test_corner opp h s g th su hg hl h₃
  · exact test_corner opp h r g th ur hg hh h₄

end Dimer

namespace Dimer

private def selectedBit (mask i : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1

/-- Descend through indices below the latest selected site. Close the cycle
back to the greatest selected index only if there are two distinct sites. -/
private def cycleTail (w : ℕ → ℕ → ℕ) (mask top : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun j => bif Nat.beq j top then 0 else w j top)
    (fun i rest j => bif selectedBit mask i then Nat.add (w i j) (rest i) else rest j)

/-- Sum consecutive weights in the selected subsequence of 0, …, n−1 and
the weight joining its two ends, always taking the lower index first. -/
def weight (w : ℕ → ℕ → ℕ) (mask n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i rest => bif selectedBit mask i then cycleTail w mask i i i else rest) n

/-- The part left to evaluate fits in the angle remaining after traversing
the arc from j to top. -/
private lemma cycleTail_le (w : ℕ → ℕ → ℕ) (mask top n : ℕ) (φ : ℕ → ℝ)
    (hw : ∀ i j : ℕ, i < j → j < n →
      (w i j : ℝ) ≤ 1000*(φ j - φ i) ∧ 1000*(φ j - φ i) ≤ 360000 - w i j)
    (ht : top < n) (k j : ℕ) (hk : k ≤ j) (hj : j ≤ top) :
    (cycleTail w mask top k j : ℝ) + 1000*(φ top - φ j) ≤ 360000 := by
  induction k generalizing j with
  | zero =>
    change ((bif Nat.beq j top then 0 else w j top : ℕ) : ℝ) + _ ≤ _
    rcases hj.eq_or_lt with rfl | h
    · simp
    · simp only [Bool.cond_eq_ite, Nat.beq_eq, h.ne, if_false]
      linarith only [(hw j top h ht).2]
  | succ k ih =>
    change ((bif selectedBit mask k then w k j + cycleTail w mask top k k
      else cycleTail w mask top k j : ℕ) : ℝ) + _ ≤ _
    cases selectedBit mask k
    · exact ih j (by omega) hj
    · rw [cond_true, Nat.cast_add]
      linarith only [ih k le_rfl (by omega), (hw k j hk (hj.trans_lt ht)).1]

/-- Each chosen arc has at least its assigned weight in millidegrees.
The closing arc uses the complementary bound for the extreme pair. -/
theorem weight_le (w : ℕ → ℕ → ℕ) (mask n : ℕ) (φ : ℕ → ℝ)
    (hw : ∀ i j : ℕ, i < j → j < n →
      (w i j : ℝ) ≤ 1000*(φ j - φ i) ∧ 1000*(φ j - φ i) ≤ 360000 - w i j) :
    weight w mask n ≤ 360000 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change (bif selectedBit mask n then cycleTail w mask n n n else weight w mask n) ≤ _
    cases selectedBit mask n
    · exact ih (fun i j hij hj => hw i j hij (Nat.lt_succ_of_lt hj))
    · have h := cycleTail_le w mask n (n+1) φ hw (Nat.lt_succ_self _) n n le_rfl le_rfl
      rw [sub_self, mul_zero, add_zero] at h
      rw [cond_true]
      exact_mod_cast h

/-- One millidegree entry in a packed table of gaps. -/
def dig (x k : ℕ) : ℕ := x / 1000000^k % 1000000

private lemma dig_add (x y k : ℕ) (h : ∀ r ≤ k, dig x r + dig y r < 1000000) :
    dig (x + y) k = dig x k + dig y k := by
  have hd (r : ℕ) (hr : r ≤ k) :
      (x+y) / 1000000^r = x / 1000000^r + y / 1000000^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega), ← Nat.div_div_eq_div_mul x,
        ← Nat.div_div_eq_div_mul y]
      exact Nat.add_div_eq_of_add_mod_lt (h r (by omega))
  unfold dig
  rw [hd k le_rfl]
  exact Nat.add_mod_of_add_mod_lt (h k le_rfl)

private lemma dig_tail (w : ℕ → ℕ → ℕ) (mask top k : ℕ)
    (hb : ∀ i j r : ℕ, i < j → j < 7 → r ≤ k → dig (w i j) r ≤ 90000)
    (ht : top < 7) (m j : ℕ) (hm : m ≤ j) (hj : j ≤ top) :
    ∀ r ≤ k, dig (cycleTail w mask top m j) r =
      cycleTail (fun i l => dig (w i l) r) mask top m j ∧
      dig (cycleTail w mask top m j) r ≤ (m+1)*90000 := by
  induction m generalizing j with
  | zero =>
    intro r hr
    rcases hj.eq_or_lt with rfl | h
    · simp [cycleTail, dig]
    · simpa [cycleTail, Bool.cond_eq_ite, Nat.beq_eq, h.ne] using hb j top r h ht hr
  | succ m ih =>
    intro r hr
    let f := fun i l => dig (w i l) r
    change dig (bif selectedBit mask m then w m j + cycleTail w mask top m m
      else cycleTail w mask top m j) r =
      (bif selectedBit mask m then f m j + cycleTail f mask top m m else cycleTail f mask top m j) ∧
      dig (bif selectedBit mask m then w m j + cycleTail w mask top m m
      else cycleTail w mask top m j) r ≤ _
    cases selectedBit mask m
    · have h := ih j (by omega) hj r hr
      exact ⟨h.1, h.2.trans (by omega)⟩
    · have h := ih m le_rfl (by omega)
      have h' := hb m j r hm (hj.trans_lt ht) hr
      have hadd := dig_add (w m j) (cycleTail w mask top m m) r (by
        intro s hs
        have hs' := hs.trans hr
        have := (h s hs').2
        have := hb m j s hm (hj.trans_lt ht) hs'
        omega)
      simp only [cond_true, hadd]
      have htail := (h r hr).2
      exact ⟨congrArg (dig (w m j) r + ·) (h r hr).1, by omega⟩

/-- Each digit adds at most seven gaps of 90000. No entry can carry
into the next one, so a single cycle computes every packed gap test. -/
theorem dig_weight (w : ℕ → ℕ → ℕ) (mask k : ℕ)
    (hb : ∀ i j r : ℕ, i < j → j < 7 → r ≤ k → dig (w i j) r ≤ 90000) :
    dig (weight w mask 7) k = weight (fun i j => dig (w i j) k) mask 7 := by
  suffices ∀ n ≤ 7, dig (weight w mask n) k = weight (fun i j => dig (w i j) k) mask n from
    this 7 le_rfl
  intro n hn
  induction n with
  | zero => simp [weight, dig]
  | succ n ih =>
    let f := fun i j => dig (w i j) k
    change dig (bif selectedBit mask n then cycleTail w mask n n n else weight w mask n) k =
      (bif selectedBit mask n then cycleTail f mask n n n else weight f mask n)
    cases selectedBit mask n
    · exact ih (by omega)
    · exact (dig_tail w mask n k hb hn n n le_rfl le_rfl k le_rfl).1

end Dimer

namespace Dimer

private inductive Cut7 where
  | box (k : ℕ)
  | a (split : ℕ) (left right : Cut7)
  | b (split : ℕ) (left right : Cut7)

private def cells7 : ℕ := 232

private def tree7 : Cut7 :=
  .a 97300
  (.a 85950
  (.b 97300
  (.b 85950
  (.a 80275
  (.b 80275
  (.a 77437
  (.b 77437
  (.a 76018
  (.b 76018
  (.box 0)
  (.box 1))
  (.b 76018
  (.box 2)
  (.box 3)))
  (.box 4))
  (.b 77437
  (.box 5)
  (.a 78856
  (.box 6)
  (.box 7))))
  (.a 77437
  (.box 8)
  (.b 83112
  (.a 78856
  (.box 9)
  (.box 10))
  (.box 11))))
  (.b 80275
  (.a 83112
  (.b 77437
  (.box 12)
  (.a 81693
  (.box 13)
  (.box 14)))
  (.box 15))
  (.a 83112
  (.b 83112
  (.a 81693
  (.box 16)
  (.box 17))
  (.box 18))
  (.b 83112
  (.box 19)
  (.a 84531
  (.box 20)
  (.box 21))))))
  (.a 80275
  (.b 90000
  (.box 22)
  (.box 23))
  (.b 90000
  (.a 83112
  (.a 81693
  (.box 24)
  (.b 87975
  (.box 25)
  (.box 26)))
  (.a 84531
  (.box 27)
  (.b 87975
  (.box 28)
  (.box 29))))
  (.a 83112
  (.b 93650
  (.box 30)
  (.box 31))
  (.b 93650
  (.a 84531
  (.b 91825
  (.box 32)
  (.box 33))
  (.b 91825
  (.a 85240
  (.box 34)
  (.box 35))
  (.a 85240
  (.b 92737
  (.box 36)
  (.box 37))
  (.b 92737
  (.a 85595
  (.box 38)
  (.box 39))
  (.b 93193
  (.box 40)
  (.box 41))))))
  (.a 84531
  (.b 95475
  (.box 42)
  (.box 43))
  (.b 95475
  (.b 94562
  (.a 85240
  (.box 44)
  (.b 94106
  (.box 45)
  (.box 46)))
  (.box 47))
  (.a 85240
  (.box 48)
  (.box 49)))))))))
  (.box 50))
  (.b 97300
  (.b 90000
  (.a 91625
  (.b 82300
  (.a 88787
  (.box 51)
  (.box 52))
  (.a 88787
  (.b 86150
  (.b 84225
  (.box 53)
  (.box 54))
  (.a 87368
  (.b 88075
  (.box 55)
  (.box 56))
  (.b 88075
  (.box 57)
  (.b 89037
  (.box 58)
  (.box 59)))))
  (.b 86150
  (.a 90000
  (.b 84225
  (.box 60)
  (.box 61))
  (.b 84225
  (.box 62)
  (.b 85187
  (.box 63)
  (.box 64))))
  (.a 90206
  (.b 88075
  (.box 65)
  (.a 89496
  (.b 89037
  (.box 66)
  (.b 89518
  (.box 67)
  (.box 68)))
  (.b 89037
  (.box 69)
  (.a 89851
  (.b 89518
  (.box 70)
  (.a 89673
  (.box 71)
  (.box 72)))
  (.b 89518
  (.box 73)
  (.a 90000
  (.box 74)
  (.box 75)))))))
  (.b 88075
  (.box 76)
  (.a 90915
  (.b 89037
  (.box 77)
  (.b 89518
  (.box 78)
  (.a 90560
  (.a 90383
  (.box 79)
  (.box 80))
  (.box 81))))
  (.b 89037
  (.box 82)
  (.b 89518
  (.box 83)
  (.box 84)))))))))
  (.b 82300
  (.a 94462
  (.box 85)
  (.box 86))
  (.a 94462
  (.b 86150
  (.a 93043
  (.b 84225
  (.box 87)
  (.b 85187
  (.box 88)
  (.a 92334
  (.box 89)
  (.a 92688
  (.b 85668
  (.box 90)
  (.box 91))
  (.box 92)))))
  (.b 84225
  (.box 93)
  (.b 85187
  (.box 94)
  (.a 93752
  (.a 93397
  (.box 95)
  (.box 96))
  (.a 94107
  (.box 97)
  (.box 98))))))
  (.a 93043
  (.b 88075
  (.a 92334
  (.box 99)
  (.b 87112
  (.b 86631
  (.box 100)
  (.box 101))
  (.box 102)))
  (.a 92334
  (.b 89037
  (.box 103)
  (.box 104))
  (.box 105)))
  (.b 88075
  (.a 93752
  (.b 87112
  (.a 93397
  (.b 86631
  (.b 86390
  (.box 106)
  (.box 107))
  (.box 108))
  (.b 86631
  (.a 93574
  (.b 86390
  (.box 109)
  (.b 86510
  (.box 110)
  (.box 111)))
  (.b 86390
  (.box 112)
  (.a 93663
  (.b 86510
  (.box 113)
  (.box 114))
  (.b 86510
  (.box 115)
  (.b 86570
  (.a 93707
  (.box 116)
  (.box 117))
  (.box 118))))))
  (.b 86871
  (.a 93574
  (.box 119)
  (.a 93663
  (.box 120)
  (.box 121)))
  (.box 122))))
  (.b 87593
  (.box 123)
  (.box 124)))
  (.b 87112
  (.a 94107
  (.b 86631
  (.a 93929
  (.b 86390
  (.box 125)
  (.b 86510
  (.a 93840
  (.box 126)
  (.box 127))
  (.box 128)))
  (.b 86390
  (.box 129)
  (.box 130)))
  (.box 131))
  (.b 86631
  (.b 86390
  (.box 132)
  (.box 133))
  (.box 134)))
  (.box 135)))
  (.a 93752
  (.box 136)
  (.box 137)))))
  (.b 86150
  (.b 84225
  (.box 138)
  (.a 95881
  (.a 95171
  (.box 139)
  (.box 140))
  (.a 96590
  (.box 141)
  (.box 142))))
  (.a 95881
  (.b 88075
  (.a 95171
  (.b 87112
  (.box 143)
  (.box 144))
  (.box 145))
  (.box 146))
  (.box 147))))))
  (.a 91625
  (.b 93650
  (.a 88787
  (.a 87368
  (.b 91825
  (.box 148)
  (.a 86659
  (.b 92737
  (.box 149)
  (.a 86304
  (.b 93193
  (.box 150)
  (.b 93421
  (.box 151)
  (.box 152)))
  (.b 93193
  (.box 153)
  (.b 93421
  (.box 154)
  (.a 86481
  (.b 93535
  (.box 155)
  (.box 156))
  (.a 86570
  (.box 157)
  (.box 158)))))))
  (.b 92737
  (.box 159)
  (.a 87013
  (.b 93193
  (.box 160)
  (.a 86836
  (.box 161)
  (.box 162)))
  (.box 163)))))
  (.b 91825
  (.b 90912
  (.box 164)
  (.box 165))
  (.a 88077
  (.box 166)
  (.b 92737
  (.box 167)
  (.box 168)))))
  (.a 90206
  (.b 91825
  (.a 89496
  (.b 90912
  (.b 90456
  (.box 169)
  (.box 170))
  (.a 89141
  (.box 171)
  (.box 172)))
  (.b 90912
  (.a 89851
  (.b 90456
  (.b 90228
  (.box 173)
  (.box 174))
  (.a 89673
  (.box 175)
  (.box 176)))
  (.b 90456
  (.a 90028
  (.b 90228
  (.b 90114
  (.box 177)
  (.box 178))
  (.box 179))
  (.box 180))
  (.box 181)))
  (.box 182)))
  (.box 183))
  (.b 91825
  (.b 90912
  (.box 184)
  (.box 185))
  (.box 186))))
  (.a 90000
  (.a 87975
  (.b 95475
  (.a 86962
  (.b 94562
  (.a 86456
  (.b 94106
  (.a 86203
  (.box 187)
  (.b 93878
  (.b 93764
  (.box 188)
  (.box 189))
  (.box 190)))
  (.a 86203
  (.box 191)
  (.box 192)))
  (.b 94106
  (.a 86709
  (.b 93878
  (.a 86582
  (.b 93764
  (.a 86519
  (.b 93707
  (.box 193)
  (.box 194))
  (.b 93707
  (.box 195)
  (.a 86550
  (.box 196)
  (.box 197))))
  (.a 86519
  (.box 198)
  (.box 199)))
  (.b 93764
  (.b 93707
  (.box 200)
  (.box 201))
  (.box 202)))
  (.box 203))
  (.box 204))
  (.box 205)))
  (.a 86456
  (.box 206)
  (.box 207)))
  (.b 94562
  (.a 87468
  (.box 208)
  (.box 209))
  (.box 210)))
  (.box 211))
  (.b 95475
  (.box 212)
  (.box 213)))
  (.box 214)))
  (.a 94462
  (.b 93650
  (.a 93043
  (.b 91825
  (.box 215)
  (.b 92737
  (.box 216)
  (.box 217)))
  (.b 91825
  (.box 218)
  (.box 219)))
  (.a 93043
  (.b 95475
  (.box 220)
  (.box 221))
  (.box 222)))
  (.b 93650
  (.box 223)
  (.a 95881
  (.box 224)
  (.box 225))))))
  (.a 91625
  (.box 226)
  (.box 227))))
  (.b 97300
  (.b 85950
  (.box 228)
  (.b 91625
  (.box 229)
  (.box 230)))
  (.box 231))

/-- One base-million digit per rectangle. Labels 0,1,2 have the same colatitude. -/
private def table7 : ℕ → ℕ → ℕ
  | 0, 0 => 70528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528070528
  | 1, 0 => 59462059462059462059462055860051707058604057720057720056806055860055860056806056806055860055860055860054735053264053264051707052496052882052496052105051707052105052301052105052203052203052203052154052105052178052154052154052105052105051907051707051907051907051907051707054880054880054880053863054376054630054755054630054630054630054503054376054376054376054121053863053863053863053340053340052807052807052807052536052399052262052262052262052193052124051986051986051986051986051707051707051707051707051707058604057720058165057720057720059036058604058165057720057720057266056806057266057494057494057494057266057380057380057266057323057266057266056806056806057037057209057151057037057209057237057209057209057151057151057151057037057037057037056806056806056806056337055860055860056337056337056337055860057494057266057037056806056806056806056572056337056337055860055860055860057720055860055374055374055374055128055005054880054880054880054880054735054630054630054503054376054376054376053863053863053863053863054735054735054735053863053863052807052807052807051707051707051707051707053863051707040722051139050560050560051139051139050560049360049360051139051139051425051139050560050560051139050560049360049360046786046786050560050560049360048104048104046786040722040722050560049360049360046786048104046786049360048104046786046786043931045397043931040722045397043931043931040722042376042376040722040722
  | 2, 0 => 59462059462059462059462059462062648059462060293059462061100061885061885061100061100061885061885061885062648063498063498064523064523064523064774065022065268065022065022065145065145065145065145065207065238065207065223065207065238065238065268065391065268065268065268065391062648062648062648063391063391063391063391063483063483063483063574063666063574063574063756063937063756063756064116064116064472064116064116064823064997065083064997064823065170065213065256065256065170065170065342065342065342065170064823059462060293060293060700060700059462059881060293060700059462061100061496061100061100061100061100061299061299061299061398061398061447061398061496061496061496061496061545061594061496061496061520061496061545061545061496061594061594061594061691061691061691061885062269062269061885061885061885062269061100061299061496061691061100061100061885062078062078062269061885061885059462061100062648062648062648063022063208063300063022063022062648063391063498063391063574063666063574063391063756063756063756063391062648062648062648063498063498064116064116064116064823064823064116064116062648064116065513065513065852065513065513065513065852066187066187065513065513065513065683065852065852065513065852066187066187066846066846065513065513066187066846066846067491068123068123065513066187065513066846066846067491065513066846067491066846068123068123068742069349068123068742068123069349069349069349069944069944
  | 2, 1 => 59462059462059462059462055860051707058604057720057720056806055860055860056806056806055860055860055860054735053264053264051707052496052882052496052105051707052105052301052105052203052203052203052154052105052178052154052154052105052105051907051707051907051907051907051707054880054880054880053863054376054630054755054630054630054630054503054376054376054376054121053863053863053863053340053340052807052807052807052536052399052262052262052262052193052124051986051986051986051986051707051707051707051707051707058604057720058165057720057720059036058604058165057720057720057266056806057266057494057494057494057266057380057380057266057323057266057266056806056806057037057209057151057037057209057237057209057209057151057151057151057037057037057037056806056806056806056337055860055860056337056337056337055860057494057266057037056806056806056806056572056337056337055860055860055860057720055860055374055374055374055128055005054880054880054880054880054735054630054630054503054376054376054376053863053863053863053863054735054735054735053863053863052807052807052807051707051707051707051707053863051707040722051139050560050560051139051139050560049360049360051139051139051425051139050560050560051139050560049360049360046786046786050560050560049360048104048104046786040722040722050560049360049360046786048104046786049360048104046786046786043931045397043931040722045397043931043931040722042376042376040722040722
  | 3, 0 => 59462055860051707040722059462059462057200057200054735057200058354057200055996054735056604055996054735057200058354057200058354057783057200057200057783057783057493057200057347057274057237057200057274057274057237057237057200057237057200057493057493057347057274057200057200055996055372054735055996055372055056054735054896054816054735055056055056054896054735055372055372055056054735056604055996055996055372054735056604056904056904056604055996057052057052057126057052056904056604057052056904056604055996054735051865053338051865052611051865050306050306050306050306048649053338053338052611052241052053051865052241052053051865052147052053052053051865052977052611052426052241052241052241052193052147052147052053052147052053051865052147052053051865052241052053051865053338054045053338052611052241051865051865051096051096051096051096050306048649051096051483051096051096050306048649040722040722054392054045053338054392054392054392054045053338051865054392054392054045054392054392054045053338054392054045053338051865051096050306048649050306048649054045053338051865053338051865050306048649040722040722059462058354058354057783057493057200057200058354057200056904056604055996055996056604055996054735054735055996054735057200054735053264051707051707053264051707051707054735051707049360049360046786049360046786046786040722043931043931040722049360046786046786046786043931043931040722043931042376040722042376040722
  | 3, 1 => 39238031189019163000000031189019163032160029786022330027165027954024216023289018512022077019685013582020241019706013589012747013171011290008366010782007658008020006412006186006296005755005157005695005022005427005090004402004323003487005952002535003049000000000000000000015166011282004855008360006829005925001790003007000000000000003843000000000000000000002463000000000000000000009639000000000000000000000000000000001823000000000000000000000000000000000000000000000000000000000000000000000000000000000000015193016938012275013382008370009669003492000000000000000000014401011287009933009186007544005429006623006046003011005480005135004036000000008525004215005541005804004848001792005168004988004454002466003104000000000000000000000000000000000000000000000000006840008693000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007035000000000000002988000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009050000829000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3, 2 => 39238031189019163000000039238045544034338036358028349038246042122040021035825033170038911037757035293041699045384043518047387046531045651046164047518048001047096046669047131047025046971046918047149047210047096047127047043047157047104047586047829047377047271047166047412039570038443037269041284040225039680039125039627039489039350040119040337039847039573041080041499040552040014043876042911043695041911040877045376046182046360045741044460046752046840047034046928046537046100047101046888046458045208042537019731027418023359026941024962013203015957018283020335000000030042031260028316027405026934026456028090027634027170028202027977028147027520030453029620029192028758028922029086028646028536028620028314028702028482027863028867028648028204029408028976028538032424034954033540030860030041029193030457024426025206025961026692022184016696027399028976028088028757025455020934000000000000036629035974034614037593038064038296036961035651031663038526038792037915038983039210038382036652039434038842037621033929030047028317024407031240027819039741038559036029040357037993033233030091000000007000050816049277049917048477048069047656048332050543048995047236046810045940046301047507046658044117044881047360045628050284047075041948039597041359045127043033044629049805046156035918037919031633039803036130038153019542031842034200026622043277040057041861043577036386038433032093040363038593036692040535038767
  | 4, 0 => 59462059462062648065513059462059462059462059462061552059462059462060526061552062541061552062051062541059462059462060526059462060526061044061044060526060526061044061299061299061426061489061520061426061426061489061489061520061489061520061044061044061299061426061489061299061552062541063024061552062541063024063262063262063380063439063024063024063262063380062541062541063024063262061552062051061552062541063024061552061552061552061803062051061552061552061552061615061678061803061552061678061803062051062541063498063498064473064473064949065416065416065416065416066330063498063498064473064949065183065300064949065183065300065183065242065242065300064473064712064949065066065066065066065183065213065213065242065183065242065300065183065242065300064949065183065300063498063498063990064473064949065183064473065416065416065416065416065877066330065416065416065648065416065877066330067217067217063498063745063990063498063498063498063745063990064473063498063498063745063498063498063745063990063498063745063990064473065416065877066330065416066330063498063990064473063498064473065416066330067217067217059462059462059462060526061044061299061044059462060526061552061803062051062051061552062051062541062541061552062541059462061552063498064523063498063498064523063498059462063498065513065513066846065513066846066846068123068123068123069349065513066846066846065513068123068123069349068123069349069944069349069944
  | 4, 1 => 39238039238045544050816031189019163037432035504040253033433031189034069038521040771036678037901039075028349024253028010019163026022028784027844024959023841026864028238027762028433028646028752028316028198028587028530028637028414028521026358025841027275027721027940026778034703037270038476032571036321038026038841038620038913039059037797037568038172038470035834035339036631037255031434032914030246033258034651029629029315028997029823030623028836028673028347028563028775029195027680028120028552029392030997045783044362047007046336047281050050049446048829048200049969043625042870045649046951047419047651046616047254047488047090047289047208047324044946045446046278046771046687046519047007047107047066047125046924047042047160046757046877046995045937046422046662042095041299042412044226045242045738043487047880047557047230046900047837048748046565046228046711045540046522047476051654049311040479041057041624040060039848039635040231040814041950039386039203039808038984038765039379039980037868038502039122040326043899044938045945042610044747035978037319038602033947036763039341041727046759043955000000016981014452020333024319025321022682006889015984026281027206028752028094024791026722029782028506021449025719000000011902031742034937029323026628030489023563000000000000037821035918039803031633038030036130043277041715040057043577026426034078031842019542038286036386040363032093038593040535036692038767
  | 4, 2 => 39238039238045544050816039238045544039238040940043438042552044084045927046320048048047667048504049318045544047141048802049028050586051336051757051443051864052172052529052732052908052996053040053009053059053096053121053140053146053189052582052785052934053109053196053134048960050538051300050203051715052446052805052944053121053209052727052866053082053258052289052572053005053356051402052136051986052852053553052559052842052983053193053263053123053193053263053350053297053470053401053574053745053813053951047141048440050159050752051563050643051225051794052355052269049688050294051334052129052518052712052408052794052986052931053027053095053122051906052298052684052877052945053013053067053115053149053162053135053230053257053203053298053392052959053337053525050888051471052254052467053230053605053018052904053176053445053712053663054406053975054238054602054497054706055421053823055846052043052430052811052607052885053023052985053359053560053160053319053531053433053569053801053897053704054068054427054617055011055714056403056157057491054239054948055642055285056635056987058280057741059527050816050816051421052280052987053334053547052015053419053677054018054353054621054224054887055015055535054761056047053176055812056298057664057283058240059509059171055390060078058975059864060730060730062367063156062397063926064664065417062397063926064680063989065384066090066782066782068091068726068726069341
  | 4, 3 => 59462055860051707040722059462059462057200057200054735057200058354057200055996054735056604055996054735057200058354057200058354057783057200057200057783057783057493057200057347057274057237057200057274057274057237057237057200057237057200057493057493057347057274057200057200055996055372054735055996055372055056054735054896054816054735055056055056054896054735055372055372055056054735056604055996055996055372054735056604056904056904056604055996057052057052057126057052056904056604057052056904056604055996054735051865053338051865052611051865050306050306050306050306048649053338053338052611052241052053051865052241052053051865052147052053052053051865052977052611052426052241052241052241052193052147052147052053052147052053051865052147052053051865052241052053051865053338054045053338052611052241051865051865051096051096051096051096050306048649051096051483051096051096050306048649040722040722054392054045053338054392054392054392054045053338051865054392054392054045054392054392054045053338054392054045053338051865051096050306048649050306048649054045053338051865053338051865050306048649040722040722059462058354058354057783057493057200057200058354057200056904056604055996055996056604055996054735054735055996054735057200054735053264051707051707053264051707051707054735051707049360049360046786049360046786046786040722043931043931040722049360046786046786046786043931043931040722043931042376040722042376040722
  | _, _ => 0

private def packed7 (i j : ℕ) : ℕ :=
  table7 (max (i-2) (j-2)) (min (i-2) (j-2))

end Dimer

namespace Dimer

private def weights7 (l : List ℕ) (i j : ℕ) : ℕ :=
  packed7 (l[i]?.getD 0) (l[j]?.getD 0)

private def allHeavy (a b c d : ℕ) : Bool :=
  (List.range cells7).all fun k =>
    decide (360000 < dig a k) || decide (360000 < dig b k) ||
    decide (360000 < dig c k) || decide (360000 < dig d k)

private def heavy7 (l : List ℕ) : Bool :=
  let a := 2 ^ l.idxOf 3
  let b := 2 ^ l.idxOf 5
  let w := fun m => weight (weights7 l) m 7
  allHeavy (w 127) (w (127-a)) (w (127-b)) (w (127-a-b))

private theorem check_heavy :
    ([1,2,3,4,5,6] : List ℕ).permutations'.all (fun l => heavy7 (0 :: l)) = true := by
  decide +kernel

private def order7 (σ : Equiv.Perm (Fin 7)) : List ℕ := List.ofFn (Fin.val ∘ σ)

private lemma weights7_apply (σ : Equiv.Perm (Fin 7)) (i j : Fin 7) :
    weights7 (order7 σ) i.val j.val = packed7 (σ i).val (σ j).val := by
  unfold weights7 order7
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt)]
  simp only [List.getElem_ofFn, Option.getD_some, Function.comp_apply]

private lemma heavy_cycle (σ : Equiv.Perm (Fin 7)) (h0 : σ 0 = 0) (k : ℕ) (hk : k < cells7) :
    ∃ m, 360000 < dig (weight (weights7 (order7 σ)) m 7) k := by
  have hp : (order7 σ).Perm [0,1,2,3,4,5,6] := by
    have he : List.ofFn (Fin.val : Fin 7 → ℕ) = [0,1,2,3,4,5,6] := by decide
    rw [← he]
    exact σ.ofFn_comp_perm _
  have hh : heavy7 (order7 σ) = true := by
    unfold order7 at hp ⊢
    rw [List.ofFn_succ, Function.comp_apply, h0, Fin.val_zero] at hp ⊢
    exact List.all_eq_true.mp check_heavy _ (List.mem_permutations'.mpr hp.cons_inv)
  unfold heavy7 allHeavy at hh
  have h := List.all_eq_true.mp hh k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, decide_eq_true_iff] at h
  rcases h with ((h|h)|h)|h <;> exact ⟨_, h⟩

end Dimer

namespace Dimer

/-- A rectangle records the two lower colatitudes. Each higher one is at
least half the pair bound and also at least 194.6 degrees minus the lower one. -/
private def low7 (a b c d i : ℕ) : ℕ :=
  if i == 3 then a else if i == 4 then max 97300 (194600-b)
  else if i == 5 then c else if i == 6 then max 97300 (194600-d) else 120000

private def high7 (b d i : ℕ) : ℕ :=
  if i == 3 then b else if i == 5 then d else 120000

private def edge7 (a b c d k i j : ℕ) : Bool :=
  let g := dig (packed7 i j) k
  let z := test (across i j)
  z (low7 a b c d i) (low7 a b c d j) g &&
  z (low7 a b c d i) (high7 b d j) g &&
  z (high7 b d i) (low7 a b c d j) g &&
  z (high7 b d i) (high7 b d j) g

private def leaf7 (a b c d k : ℕ) : Bool :=
  decide (k < cells7 ∧ b ≤ 120000 ∧ d ≤ 120000) &&
  (List.range 7).all fun i => (List.range 7).all fun j => edge7 a b c d k i j

private def check7 : Cut7 → ℕ → ℕ → ℕ → ℕ → Bool
  | .box k, a, b, c, d => leaf7 a b c d k
  | .a m l r, a, b, c, d => check7 l a m c d && check7 r m b c d
  | .b m l r, a, b, c, d => check7 l a b c m && check7 r a b m d

private theorem tree_valid : check7 tree7 74600 120000 74600 120000 = true := by
  decide +kernel

private theorem digit_bound :
    ((List.range 7).all fun i => (List.range 7).all fun j =>
      (List.range cells7).all fun k => decide (dig (packed7 i j) k ≤ 90000)) = true := by
  decide +kernel

private lemma find_leaf (x y : ℝ) (tree : Cut7) (a b c d : ℕ)
    (hz : check7 tree a b c d = true)
    (hx : (a : ℝ) ≤ x ∧ x ≤ b) (hy : (c : ℝ) ≤ y ∧ y ≤ d) :
    ∃ a b c d k : ℕ, leaf7 a b c d k = true ∧
      ((a : ℝ) ≤ x ∧ x ≤ b) ∧ (c : ℝ) ≤ y ∧ y ≤ d := by
  induction tree generalizing a b c d with
  | box k => exact ⟨a, b, c, d, k, hz, hx, hy⟩
  | a m l r hl hr =>
    rw [check7, Bool.and_eq_true] at hz
    rcases le_total x (m : ℝ) with h | h
    · exact hl a m c d hz.1 ⟨hx.1, h⟩ hy
    · exact hr m b c d hz.2 ⟨h, hx.2⟩ hy
  | b m l r hl hr =>
    rw [check7, Bool.and_eq_true] at hz
    rcases le_total y (m : ℝ) with h | h
    · exact hl a b c m hz.1 hx ⟨hy.1, h⟩
    · exact hr a b m d hz.2 hx ⟨h, hy.2⟩

private lemma top_bound7 (x y : ℝ) (hxy : x ≤ y) (h : (973 / 5) ≤ x + y)
    (b : ℕ) (hb : 1000*x ≤ b) (hy : y ≤ 120) :
    ((max 97300 (194600-b) : ℕ) : ℝ) ≤ 1000*y ∧ 1000*y ≤ (120000 : ℕ) := by
  have hp : 0 ≤ y := by linarith
  rw [Nat.cast_max, max_le_iff, Nat.cast_ofNat, Nat.cast_ofNat]
  refine ⟨⟨by linarith, ?_⟩, by linarith⟩
  rcases le_total b 194600 with h'|h'
  · rw [Nat.cast_sub h', Nat.cast_ofNat]
    linarith
  · rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero]
    linarith

private lemma inside7 (a b c d : ℕ) (t : Fin 7 → ℝ)
    (tc : ∀ i, i.val < 3 → t i = 120)
    (xa : (a : ℝ) ≤ 1000*t 3 ∧ 1000*t 3 ≤ b)
    (xb : (c : ℝ) ≤ 1000*t 5 ∧ 1000*t 5 ≤ d)
    (ta : t 3 ≤ t 4 ∧ (973 / 5) ≤ t 3 + t 4) (tb : t 5 ≤ t 6 ∧ (973 / 5) ≤ t 5 + t 6)
    (ua : t 4 ≤ 120) (ub : t 6 ≤ 120) (i : Fin 7) :
    (low7 a b c d i.val : ℝ) ≤ 1000*t i ∧ 1000*t i ≤ high7 b d i.val := by
  fin_cases i
  · rw [tc _ (by decide)]; norm_num [low7, high7]
  · rw [tc _ (by decide)]; norm_num [low7, high7]
  · rw [tc _ (by decide)]; norm_num [low7, high7]
  · exact xa
  · exact top_bound7 _ _ ta.1 ta.2 b xa.2 ua
  · exact xb
  · exact top_bound7 _ _ tb.1 tb.2 d xb.2 ub

private lemma arc7 (a b c d k : ℕ) (h : leaf7 a b c d k = true)
    (i j : Fin 7) (x y v : ℝ)
    (hx : (low7 a b c d i.val : ℝ) ≤ 1000*x ∧ 1000*x ≤ high7 b d i.val)
    (hy : (low7 a b c d j.val : ℝ) ≤ 1000*y ∧ 1000*y ≤ high7 b d j.val)
    (hv : 0 ≤ v ∧ v ≤ 360) (hs : Sep (across i.val j.val) x y v) :
    (dig (packed7 i.val j.val) k : ℝ) ≤ 1000*v ∧
      1000*v ≤ 360000 - dig (packed7 i.val j.val) k := by
  rw [leaf7, Bool.and_eq_true, decide_eq_true_iff] at h
  have hh (r : ℕ) : high7 b d r ≤ 120000 := by
    unfold high7
    split_ifs <;> first | exact h.1.2.1 | exact h.1.2.2 | exact le_rfl
  have hi := List.all_eq_true.mp h.2 _ (List.mem_range.mpr i.isLt)
  have hj := List.all_eq_true.mp hi _ (List.mem_range.mpr j.isLt)
  simp only [edge7, Bool.and_eq_true] at hj
  exact test_spec _ _ _ _ _ _ _ _ _ (hh _) (hh _) hx hy hv hs
    hj.1.1.1 hj.1.1.2 hj.1.2 hj.2

private lemma overfull7 (σ : Equiv.Perm (Fin 7)) (h0 : σ 0 = 0) (φ : Fin 7 → ℝ)
    (k : ℕ) (hk : k < cells7)
    (h : ∀ i j, i < j →
      (dig (packed7 (σ i).val (σ j).val) k : ℝ) ≤ 1000*(φ (σ j) - φ (σ i)) ∧
      1000*(φ (σ j) - φ (σ i)) ≤ 360000 - dig (packed7 (σ i).val (σ j).val) k) : False := by
  obtain ⟨mask, hm⟩ := heavy_cycle σ h0 k hk
  have hb (i j r : ℕ) (hij : i < j) (hj : j < 7) (hr : r ≤ k) :
      dig (weights7 (order7 σ) i j) r ≤ 90000 := by
    let p : Fin 7 := ⟨i, hij.trans hj⟩
    let q : Fin 7 := ⟨j, hj⟩
    rw [weights7_apply σ p q]
    have hi' := List.all_eq_true.mp digit_bound _ (List.mem_range.mpr (σ p).isLt)
    have hj' := List.all_eq_true.mp hi' _ (List.mem_range.mpr (σ q).isLt)
    exact of_decide_eq_true (List.all_eq_true.mp hj' _ (List.mem_range.mpr (hr.trans_lt hk)))
  rw [dig_weight _ _ _ hb] at hm
  apply hm.not_ge
  let ψ : ℕ → ℝ := fun i => if h' : i < 7 then φ (σ ⟨i,h'⟩) else 0
  apply weight_le _ _ _ ψ
  intro i j hij hj
  have hi := hij.trans hj
  simp only [ψ, dif_pos hi, dif_pos hj]
  rw [weights7_apply σ ⟨i,hi⟩ ⟨j,hj⟩]
  exact h _ _ hij

/-- Each rectangle and circular order has a subsequence whose required
azimuth gaps total more than a full turn. -/
theorem seven : Seven := by
  intro t φ σ h0 hmono hp ht tc ta tb sep
  obtain ⟨a, b, c, d, k, leaf, xa, xb⟩ :=
    find_leaf (1000*t 3) (1000*t 5) _ _ _ _ _ tree_valid
      (by norm_num; constructor <;> linarith only [ta.1, (ht 3).2])
      (by norm_num; constructor <;> linarith only [tb.1, (ht 5).2])
  have data := inside7 a b c d t tc xa xb ta.2 tb.2 (ht 4).2 (ht 6).2
  have hk : k < cells7 := by
    rw [leaf7, Bool.and_eq_true, decide_eq_true_iff] at leaf
    exact leaf.1.1
  apply overfull7 σ h0 φ k hk
  intro i j hij
  refine arc7 a b c d k leaf _ _ _ _ _ (data (σ i)) (data (σ j)) ?_ (sep i j hij)
  exact ⟨sub_nonneg.mpr (hmono hij.le), by linarith only [(hp (σ i)).1, (hp (σ j)).2]⟩

end Dimer

namespace Dimer

def polar : ℕ := 0x75301d236744f1d04273d21ce4e73551cc5a72d81c96c70e41bfa86cfc1aa2c69141a0686626190c8633818be6627c988f861ff9870461829851061261841660e51831c608898128601a97fac5fbe17e3a5f3217c145ed8179ee5e4c1787c5def977005d819750c5d25174125ce4173185c87971245c0a96f305b8d96c425ad21676057e4157c054f614dfc510e138804d2612ebc4b3212bce4ab5129da4a38127e649bb125f248da1236848da1236848da1236848da1236848da1236848da1236848da1236848da1236848da1236848da1236848da1236848da1236848da122dc48b21220a48531209847f691f1c479791da0470b91abc4650117c44594914e044d91124c444d1107643ee10f04439190d88432390b9442c710a9a42681092842299082441eb106b2418c105b8412f903c440b2901d03ff70fde83efd0fa003e418f7943da40f6183d6d0f49c3cfa0f26c3c6e0f03c3bb00ed4e3af70ea603a390e77239800e48438c20e02437aa0dcb436b00d8cc35f48d5de35390d3ea347d8d0fc34008cf0833450cc1a324b0c73831128c15c2ff80be6e2ee00b8922d690b4282cad8b1442bf20aece2b930ad5c2b368ac582af80aae62a7b0a8f229fe0a6fe29810a028261608ca0203a075301a5e05dc0148204a38111704362109a0416e101d03f7a0fa003e080f6183d040f0503b920ea60391c0dea836380d2f031ce0bb802bf20aa002904098582328084d01e46075301b58069781964061a81676055f0148204a38119403e800dac02ee00a3c01d6005dc0118002ee005f00000
def angleBase : ℕ := 0x50b36550b1fe50affd50adfc5012625010fa500ef94f76624f74f74eda5e4e3e5b4da0584cfb504c534c4ba9494aff484a504249983848e138482a3747733646bd3646083645543644a33843f136434a40429c3841ed36413f364091353fe4353f38353e8d353de3353d3a353c92353beb353b45353aa03539fc3539593538b73538163537753436d53436363435983434ff3834633433c834332e3432953431fd3431663430d034303b342fa6332f12332e7e322deb322d58312cc5302c322f2ba02f2b0e2e2a7b2c29e82b29552a28c229282f28279b2627062426712325da2025d8b425d6b325d4b225d2b125d0b025ceaf25ccae25caad25c8ac25c6ab25c4aa25c2a925c0a825bea725bca625baa525b8a425b6a325b4a225b2a125b0a025ae9f25ac9e25aa9d25302424b32024372023bd2123432022c81e224e1e21d41d215c1e20e41d206c1c1ff51c1f7e1b1f081b1e931b1e1d191da7181d351b1cc1181c541e1be2181b771e1b06171a95161a251619b515194f1e18e41818801e18141517b01c17451416db14167214160e1815ab1815421114dd14147611140d0e13a30c133c0e12d30b12690912050e119c08113a0e10ef241089081022060fbc060f57060ef2050e8e050e2c060dc7020d69080d04000ca0000c3d000bdd020b7e020b1e000abf000a61000a040009b91109600209060008b10408590008040207b406075f0007170c06cd09067b00062c0205e509059f09055100051c1804d909049002045e1804150003d60903ad1e03831c034c0e03261e03042102da1802bb2202991e027e24025d1d023e1e02020001eb2401b10001a22a017309015418011e0000e90000df2a00d62a00a40000a22f007b0900792d00752a00732b00712a006f29006d28006b27006926006725006524006323006122005f21005d20005b1f00591e003a0000381c00361b00341a003219003018002e17002c16002a15002814002613002412002211002010001e0f001c0e001a0d00180c00160b00140a001209001008000e07000c06000a05000804000603000402000201000000
def angles : ℕ := 0x1ba209af82f3e0da383cf10fee8453511e904b41132004df61441c552c15f605ceb186b8662c1a9b86c7b1b9f070711c96c73421d0e8760f1dbb477db1e31c799e1ed607c3b1f4287eb420158818f20b1083e52144c863c21fb0899522f248de223fc092012501895f425f6498ce267009ab126e7c9c7f275a09e50279a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f1228854a3382915ca57329a30a7a22a2d4a9c62af78b1e62d6ecc06f32254cd2e34088d5cf36cc8ddc9379b4dfb138148e0f138640e22e38b2ce31638d9ce3b739008e49c394d4e5a939874e68a39bf4e7da3a118e8b03a62ce9fa3a98cead23ad00ebd03b180eca53b3bced393b5f4ee0a3ba5cef233beb8f0393c530f1d43cfc0f80a3eff8fdeb40301055242a510c4743b2800004401800000000111400000000000000113800000000000000024180000000000ed4c410f1191c4b3913f4c00001585857fe00000000017424000018bd0652f1a5dc00001c5b075241dbc478b4000000000000007dcb00000000000000000020a7000000000000000000088a9000000000000008cf40000000002443c00000000096df000009aa000000000027c1c000000000000000000a34800000a43500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a79c0000000002aaf0000000000adc42bb04b0b42d94cb9e730fac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004112000000000000000000000000000000000000000000000034c0000000000000000000000000000000000000000000000000000000000000000000006b7d000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ccd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b5a4000000000b05300000b3272e24cbc060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c5000000000000004119000000000000000000000005bda0000000001927c000000000000000000000000000715600000000000000000000000826b0000000000000000000000000000000000000000000000000000000000090bf00000000000000000000000000000000000000000000000000a12200000000000000000000000000000000000000000a9f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bff4000000000b2cb00000b5842eaf4be1131d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071cc0000000003b78000004b5b000005422000005bee0000062fd0000069760000000001c3980000000000000000000000000007bf1000000000000000000000008b2400000000000000000000000000000000000000000000000000000000000981d00000000000000000000000000027c58000000000000000000a72200000000000000000000000000000000ae7c00000af470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d374000000000b77700000b9ff2fb64c1f132a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117c0000000000d3dc3d7e0000049f1000000000000005e7400000000000000000000000716a0000000001e0c000000000000001f310000000000825a00000000022c70000000000907f000000000000009455000000000000000000000000000000000000000009cb000000000000000000000000000028d14000000000a7e300000aae300000000000000000000000000000000b1dd00000b29d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dfb8000000000ba672ecd8bccf305b8c4613329c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092442af30d57439d30f7c041c3122f44bf413c1054bf15dc45c8c1854465cc1a4286efc1c78074a91dd2879d51f1747ed2204948368216ac87de223908b0322ffc0000238288ead2402491ee24cc495a72602c9a5f272889dbe27b5c9feb00000a17e28828a31428e4ca41b00000a51f00000a6a40000000002a44000000000000002af98ac9a00000aea42bffc00002ca4cb3dd2d48cb65b00000b82a00000b95f0000000002ec74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc2f2f88cbedf00000c0543042cc1c1309d4c32831220c88532c40d23535ea0dabb372d4e07c3903400000000000000000000000000000003a420000000000000000000ea370000000000000000000000000000000000000000000000000000000000000000000000000000000003bfa0000000000000000000000000000000000000f6720000000003ee58fe270741800000f9f445f313ea4529a000005ab9000005faa1912c00000000000000000072911d8d479b01f0f0000020d38000021edc89cf22f988df123f8491c624eb00000000009830264180000000009b4e000009e1627ca8a14728d58a55829d34a8432a4d8aa260000000002aff8000000000000000000aeac0000000000000000002c87400000000000002d260000000000b6fe0000000002e9c400002f2c40000000000000000000000000000000307cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c68a000000000000000000328fccdc234000d64836c44ddc137dece2c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000003e6541d3b0c4fc00000fb9849d214c6858a4180d0628e19c3469331ad2c6d531c4f473201d3dc7885000007d922031083d6218608a51231988e6e24170923e2508495fa25eec997326cb09cdd276989f4928030000000000a22128cc4a4ad296a4a7992a5f4ab552b484ae032bb8c00000000000002c5c8000000000b31a00000b3eb0000000000000000002dc5c00002e10800002e58400002eb1cbb992f2c800002fb20bfd530374c1db00000c35300000c44f000000000316e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000320c0c8ca00000c9f900000cb2332ed8cc4733598d0a534adcd883373a8df62383dce3f939b2800000000000000000000000000000003aabc00003abf400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bfb800000000000000000000003c6d8000000000000000000f72c09584367f10c644869135b45650178b462f91a6806bb81bef471ab1ce3875651e3cc00001f1687f9c00000844221cd88a0e2309c9014248180000256e4977c265049afc272889e3f27f78a174288c8a3bd291d40000297d0a66b29daca8d22a700ab942b574af1b2c33cb1a52c9e0b34900000b47a2d390b5ae2d83cb67600000b73c00000b8642e304b9802e8f400002ed6400002f1a400002f6f0be832fe38000030624c28730e08c47300000c5d831940c6c631cf000003207c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8f3329d0cb0632e5ccc26332d000003372cce5533d98d279351bcd9eb37848e0663878ce4b639d6800003a3a000000000000000000000003abe80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001241076f829620000039600ffb04afa1516c5c941813463ef1aa7470be1d24479f81eec07f032027c823320efc86c0220d489a3231b08dc7241ac92f9255c4974426acc9c67278449fa7284d0a2c42912ca5c029cb8a89f2a820aab02b03cacb300000ae082b9c8af562c258b16b2cc34b4a62d8d0b7ba2e1e8b9370000000002ec10bb632f06000002f32c00002f5f000002fa1800002fe14c02f00000c12d00000c22100000c35231010c4f400000c6bb31e7cc88132560000032a64000032dbc000000000cca400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033588cebc33cf8000034100d0bf344f4d1ba348d4d329357a4d7a837228e0373890ce39139824e8533a5a0e9ab00000000000000000000000eb700000000000000000003b0a4000000000000000000000000000000000000000000000000000000000000000000000000000000000ef840000000000000000000000000000000000003cc301283078a026590b40c32c10df743a240f1fc3ec20000044b9121bc4dac1498c56c916c1862b21a6806ff41cb8c75c91eccc803f20dc087fb225bc8c44236908efe2414492e7250a8956725f4498ff26d349d8827ec8a14c29144a5d229d28a8b12a844ab732b338ae1a2bd7cb0a62c7a0b27e2ced8b4482d4a4b5782d75cb6a32df00b87e2e7ccbb602f314be212fb34bf7630078c0c330448c16730824000030aa8c2fc30d20c3e5310d8c48031468c5b231890c69631c00c77031f7cc88032480c9f632b0ccb8d33168cd2333790cea233c08cf6233f04d01f00000d0d5344c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000345f8d2b234c9cd39a35030d47d00000d55c35728d6a33644cda9f37bb0e22438fb0e50d39cb0e91e3a820ea403aac0eae63ac70eb523ae1cebbb00000000000000ec213b150000000000000000000ed1600000000000000ede100000000000000000000000000000000000000000ef0c0000000000000000000000000003c0f4f0c70cc8838470f3c40000000000000000000000138dc0000000000000169445e4b1883c65ba1b1dc72a21e1507afc1f67c829021ccc8a242395c8fb1249449398253680000261fc99ac26b549d1700000a059289c4a479297e8a8d02a8e8ab9c2b3b800002be1cb0ce2c81cb3392d1b8b59d2d8acb7522df6c00002e3e8b9542e850bb222ef54bd362fa3cbfdf304a4c1cb309acc30900000c3f031100c4d931488c571316fcc60731a6cc6e700000c7be321380000324940000327cc000032bd4cb8c33154000033758ce9633d50d00a00000d118345ccd1cc34894000034b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d37035248d4ff00000d5d700000d6ab35c4cd77b36118da9037010e00838c18e4ad396e0e7ab3a5ccea473a9eceadf3ac4400000000000003af40000000000ec1600000ec590000000000000000000000000000000000003b6ec00000000000000000000000000000000000000003bb0400003bc1800000000000000000000000ccf038620f438415a115604915132684e3913fbc519a152485620164105d301841864a91a0dc6ec11d30c7a511f3a87f7d2115088df22f008fe0244cc93c725424964525df099da000009c25279789f742864ca3a200000a71d2a7a4ab4d2b2a8adf600000b0862c72000002d0a8b55a2da14b7112e0ccb8bb2e630b9d62e8b8baec2efd4bca62f808bf5630288c1e630a18c32430f00c45a3128cc4f331624c5d13187cc66c31ac8c74531e40c7d532190c8f132570c9c5328a4ca9132be0cb8e3308cccea336a4ce6533c8ccfdd34244d1413466cd1f434930d2a334bd8d34c34e88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034fa4d507355ccd5de35920d6b000000d77f35f90d8ac36bb4dc5a38134e33d3936ce5e139f24e9873a954ea873aba8eb1a3ad24eb7800000ebd400000ec0100000000000000000000000000000000ed0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef8c04b143d4b1066c0000125704ce400000536800000567015fd85ab0170785eca18aa8663f1a6a06d001ccbc78e31f8bc80ab20c8887c5230888ee824b84942825a9497dc26434000027210000027aeca0e200000a3fc297ec00002a56cac102b5a8aebc2bffc00002c9ecb3b42d37cb6042dcb0b84e2e358b9f02e9d0bb3f2ee1cbbdd2f254bd972f90cbf9430378c22130d70c3f731244c528316f8c60631948c6e531cacc77631f04c8063224cc8dd32480c9ab328d0ca9b32c08cb6232f1ccc2b332f8cd4e3383ccec833dfcd037343b0d19a34918d29c34bccd34834e74d3ed35104d49300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4d9357b8d65735af8d72535e28000036148d8b4365d8dba437414e0d538ea0e536398c0e8043a6acea703aa7ceafc3aca8eb563ae0c00003af64000000000000000000ec5700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a8c0000116fc498013424506214e44569916008598016bdc5d9517bd8618a1952068c01b03c6f4e1d54c7ae420044827e213a08973236ec907425168959b26034993e269ac9b92277489eec28004a21e28c9ca52c29c8ca90b2a9d4ad202b9d400002c40000002cdccb4a72d734b6ee2e048b9302e6d4bacc2ed38bc162f170bcb12f598be652fc38c05b30680c2de31054000031514c5da319b8c6b431c00c79131f54c820321a4c8ad324e4c9813270cca4c32b4ccb3932e78cbfd33184ccc33354ccde233a80cf5634028d0bf345c8d21d34b18d31c34dc0d3c535060d467352e4d50b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d54f35980d6c735cb4d79235fd4d858362e8d91b36764dbfe37564e11738f70e5623995ce8203a6f400003aaa800003acc4eb5c3ae1cebb13af6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027091178849a500000000014ee456c3166ac0000171d45ddd1818c61b7190d067d41acc06e671c63c776c1f36c81ea2112c86a822c6c8f4e247e895ce25c28997126a749bc4273989f1d00000a14228d5c000029964a84700000ab8c2b8b4af7d2c314b1fe00000b4682d65cb6ba2df58b8f500000ba932ee94bc2500000bd302f60cbe362fcc4bfd830480c26130e68c4cc00000c5f831a2cc71c31d88c7ac320ecc87f32320c9103254cc9dd32890ca6532bb0cb7132f58cc393325cccf933568cde8339d0cf2f33f8cd0943451cd1f734a7cd34534e68d3ed35100d49235380d53135604000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035710d6d135cd8d79a35ff4d86036304d92136600da3c3715c000038564000000000000000000e9ce00000eab43ac30eb373ad84eb8b3aed0ebdc00000000000000ec2b00000000000000000000000ece6000000000000000000000000000000000000000000000000000000000000000000000000000002de8000004d57142c853e315bb80000172845dee17d4060ab18c68646319b2c6a4e1b64470b01cf0c797a1fb2483bc2183c8860232f490dc24dec973d261cc9ad026fdc9d19278d8a06400000a28029230000029e08a9692ad08aca12bce0b0822c718b2fa0000000002da18000000000b9d72ebb4bb6e2f1f4bcfb2f6f4be022f950bf042ffecc0a03078cc31f31150c58200000c6a931ce8c7c932038c8573238cc926325b8c9b6327e0ca7f32b14cb0632e28cc0e331c4ccd3334bccd8f337bcce7b33c14cfbe341b8d11d34734d27a34c80d3c335058d469352e8d50b3555cd5a7357d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000358e0d74035e90d807361a0d8c9364a4d98736794da9d372bcddfe38664000000000e6a23a154e9de3aa48eabe3ac4ceb3d3ad98eb8e3aed8ebdd00000000000000ec293b13800003b238000000000ecdd00000000000000ed6f00000000000000000000000000000000000000000ee3e0000000001436c0000000005a03000005f7e00000000018d8c65be19bf069501b2e06fe31cbb475eb1edfc80ae000000000228448e590000094f6262a099d9270ac00000000000002869c000028eeca5bf00000a8a82aa2000000000000000000000002cfd0000000000000000000b9a02eadc00002f12000002f73c00002fb4800002ff40c0c430598000030f70000000000000031d60c7e7321d4c8b832400c98b32734ca1332968ca9b32c80cb6532e94cc28332a4cd0a335accdc633894ce8333c34cf9534128d0f934690d25234bf0d3a035104d4923538cd5333560cd5ce35874d66a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6ab35ebcd811361c8d8d2364c4d98f367b0da4836bf8dd060000000000000000000000000003a7b400003ab1c00003ad0800003ae40ebb73af7400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4c85105150e05746168c45cfd17eb4624418de864c31981c684e1a6086bc51bc5072281d47478081f5e4828b21d20898322ef08fef24f98966d2683c9b3a276089e9f27edca0cc28b9ca3ee293c8a6ee29f98a9cb2ae8cad6e2bb08b1452ca14b3bf2d3acb6112dce4b85c2e5c4ba822ee50bca22f480be262fa84bf5d2fe80bff03026cc18b308acc3643125cc5c331ba0c7783201cc8933247cc961326a0ca31329c4cab732bf4cb3c32f00cc043310cccc33350ccda333808ce5b33ae4cf1633e74d02334358d182348acd2d534df4d41e352f0d50d35574d5ac357e8d64435a44d6dd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d71d36074d87e36374d93b36664d9f536944daab36d74dd5d37a80e21939298e60b39ba8e8893a7f0eaa63ab3ceb1f3ad18eb6c3ae48ebb73af70ebed3b000ec123b08cec463b1a0ec8100000ecb23b328ecf80000000003b540000000000000000000edc00000000000000000003b83467451a60c6ab31b3b47030000000000000000000000000000000008c87000000000000000000000009e2500000000000000a37f0000000000000000000000000000000000000000000000000000000000000002e32cb9df2ebb4bbfe00000bd872fa2cbf0500000000000000000000000c28800000c4f100000000000000c85a00000000000000000000000000032c14000000000000033140cc8e33438cd8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000365b400000000000000000000003761800000000000000000000000000000000000000000000000003adb800003aedc00003afb0000000000ec2100000ec653b1f8000000000ecc5000000000000000000000000000000000000000000000000000000000005773000000000000000000193d4000019d7c68991ab386bf91b8a871611d184774200000000000000000000000000000000000000000000000000000000000a10100000a42329498a6262a06400002abb0acbc00000000000000000000000b5e00000000002e50c000000000bc702f5e8bdf62fbe0bf7100000c06d00000c16430940c2ed00000000000000000000000000000000000000000000000000000000000000032f74cc5f33288000000000cddc338e8ce9833bc0cf4c000000000342c4d16134828d2b000000d3fd35270d53735618d5d53588cd67000000d7040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003adbc00003aedc000000000ebfd3b03cec1f3b1000000000000000000000000000000000000000000000000000000000000000000000000000000101c45617164505bf017abc615318f7c665319de868b31a7a06c141b4e86f631ca3875831e16c7b2a201a88550227a08c12238e8924d00000989e2709c000027e10a09a286aca2b829318a5c729b14a8b42a698ab802b534af0d2c168b2ce2d01cb53a2d978b77e2e27cb9bb2eb2cbbd52f384bde92f990bf652ff70c09530358c1243072cc2b630d48c485316c4c6d631fd4000032434c99632878ca5f32a94cb2a32da4cbae32fc8cc30332c4ccf3334c0cdae338a8ce8833b94cf3c33e60cff3341dcd0fa346a4d25034bd4d39b350fcd4dc355dcd5c53584cd66035ab4d6f535d00d78a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7c936308d920365f4d9d9368d0da8e36b9cdb3f36fb4ddde37c64e27700000e64800000000000000000000000000000000000000000000000000000000000ec0d3b074ec3d3b174ec7500000eca300000ece50000000003b4dced4c00000000000000ed9f00000000010a3c000016a385d5c0000062a70000067921a2d069e91ac646d3d1b97c70811ce84768d1e5707c232054c862d00000000023c00930a00000994d27338000028090a1382891ca35229570000029d58a94200000ac092b74c00002c364b3492d1fc00002db4c00002e43cba292ecdcbc3f2f528be4f2fb28bfc8300fc0000000000000308ac000030ebcc4df31824c72c0000000003257cc9e700000caaf32bd0cb7832edccbfb330f8cc7c333f0cd3e335e8cdf7339ccced033cb0cf8333f78d038342ecd13d347a8d29134cd0d3d9351f0d518356c4d5ff35930d69935b94d72c35ddcd7c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7ff363d8d953366bcda0a36994dabe36c58000037064de0737cf8e2953941c00000000000003a85ceab700000eb2800000eb713ae50ebb63af60ebe83afe8ec0b3b068ec3a3b168ec710000000003b2d0000000000000000000000000000000000000000000000131c11b105abd17634604018b64655b19f186a1e1acdc6c621b6246f9d1c2dc72ca1d75478ad1edac7e2120cd087f32319c8e81242649490261449ab6278a09f44285c0a27f28e24a49029a48a78d2a210aa682ad50ad242bb98b09c2c784b4472d5e4b6a52df0cb8dc2e7dcbb0d2f058bd1b2f888bf232fe70c09730430c1c030800c24c30bc0c3d6311b8c59b31b00c7df323dc000032824ca8f32c50cb5432e60cc1a33160cc9b33374cd1a33660cdd933850ce8f33c24cf6533efcd015341b8d0c734520d1c8349ccd31634edcd45a353e8d593358a8d67635b08d70e35d60d79e35fa0d83100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d86e36580d9bc3685cda7036b24db2136de0dbcd371d8de5b37e30e2d1394d8e68200000e8d03a890eabf00000000000000eb723ae50ebb50000000003afd8ec063b054ec343b148ec683b1fcec933b2a4ecd23b394ecf83b478000000000ed553b59ced7e07cc44abb176f8607218c30658f19fec6a531b2606da91bb306fea1c7c073021d41877fd1eb107d7020058850c226c88e0f2407c922d2584400002706c9f7e28254a2b728f08a4c82972ca7c42a2eca9ae2ae28ac732b8ecaff700000b2e62d50cb6702de60b8b200000badd2efbcbcf42f7d4bef82ffd8c06c3058cc1d730a24c2c800000c3b431258c52c31950c7753223cc9a300000cab132cd8cbb932fdccc3a332e8ccf7334e4cd7a336d8ce32339c8cead33c98cf9e33fe0d05134298d0fd34554d1d434948d2fa34e6cd43935364d57735834d6a235bb4d73835e08d7cb36040d85836280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036370d9ca36890da7d36b58db2d36e0cdbd8370b0dcd237ab8dfd938c34e56439aa000003a39cea303ab1800003acbceb513adc8eb933aeccebd23af84ebf13b004ec0f3b0b4ec493b17cec743b220ec9c3b30c00003b3a0ed0c000000000000000000097784d9a17fd462961947c67911a7b86c381b9c06f7b1c26071b01cea874b71dac479991f14c7ef320634866e22c048f4d00000935c0000000002749ca07f00000a3ae00000a5b800000a8ab2a67caa8f2b198ad4c2bc38b0c52c9bcb3ab2d804b72b2e13cb9652e9dcbb8b2f264bd9c2fa64bf9930250c10a307f8c27030c80c35e30ea0c4483149cc5bc31b80c7fe32454ca2600000cb3032ecccc35331c8ccb5334cccd70336c4cdf1338b4cea733b98cf2033e60d00e3419cd0c03444cd16a34700d23e34ae8d36034ffcd49b354e4d5d5359a8d6fc35d18d79035f64d82136194d8ad363cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000364b8da1a369ccdacb36c88db7836f34dc21371d0dd1737bb0e01338cec000039b1400000000000000000000000000000003adc800003aec400000000000003aff0ec0a3b09cec433b15cec6c3b1fcec933b2e000003b36cecfe3b43c0000000002b87000000000192b80000000006bd80000000000000000001cdb800000000078561ecc07ddc201c482ff21f308c4c000000000252209850000009e310000000002928c00000000000002a640aa812adb8ad3f2b888afe02c64400002d1b800000000000002e860000000000bd42000000000300e8c13230698c29730c20c3b600000000031368000031928c76b32218c99900000000032ebc000000000cced334bccdac3379cce283399ccea233c6ccf5933e4cd009341f80000344b4000034754000034a98d32134f14d462353f4d599358c8d6c535d58d79f35fa0d830361dc000036404d94700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d981369a4dac136c60db6d36f08dc16371a4dcbb37570df2a38134e367396a4e6e10000000003a904eacf00000eb3300000eb723ae40ebaf3af3000003afa4ebf73b014ec203b0ecec4f3b18cec753b22000003b2f400003b3bc000000000304614b94641f19a7869071ad706d9f1bf3c71ef1cbbc74001d43476f41dfdc79de1f2ac7f4c20754845a2244c8d83246c0000025684995d273a09f2b0000000000000000000000000002a99c00002b100ae0b2bbb0b0a52c944b3f12d498b76f2e248b9af2eb00bbcc2f364bde22fb78bfd730344c1c6308e4c32830e60000031200000031594c63f31b40c7ee32418ca1632c84000033094cca600000cd6033684ce1d33960ce9733b5ccf1033e20cfc633ff8d0733439cd13e34650d1e5348e8d28e34c24d38235090d4c035560d5f235a28d71b35ea8d7f3360e8d88236320d90b36540d99500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9ce36ad0db0a36d80dbb537020dc5b372b4dcfe37674df643820ce39100000000000000000000000000000000000000000000000000000000000000000000ebf33b000ec1a3b0d0ec483b16cec6c3b1fceca13b2c4ecc23b38400000d344557c198c468a01abe86d411bdd8719b1cebc74aa1d6d476bd1e26879981edd87e362032c83492170c8a6923b1c92e42535896c8269d89df5280c4a368291c8a67929ddca8712a59cab482b0d0ad1c2bb88afc02c5ccb31a2d2d8b5e72e0a4b9492e98cbb702f1e4bd832fa24bf83301e0c16f30988c2d330efcc42e31360c5143156cc5f631b34c75d321e0c98c32a64cba133088cca233484cd9e33768ce1a33a50cece33c34cf4b33e10cffb340dcd06f3438cd155346acd20034944d2a434bdcd37134fa0d48835488d5b835944d6e635dd8d80336128d8913635cd91d36578d9a33679c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036880db0236d5cdbac36ffcdc523728cdcf437510dde037e84e0bc38ef4e5eb39c5ce7d23a498ea513ab5c00003acd4eb533adc0eb8d3aea4ebc43af44ebdf3afb4ebfa3b04cec2c3b0fcec513b188ec743b254eca43b2d0ecd20f2bc5a4c1a8606c6a1baa470d71cbd475031dc0c77f41e3d479f31eef87cb31fa00812820e988610221d48cf7244d4953525c6498fd2724c9ffa288a0a54b00000a8492a504aa352ac94acfb2b784aec32c1fcb1582cc04b49e2d8c4b75b2e640baa92eef4bcc52f71cbecc2ff2cc0bf306bcc2a130e38c3fd31390c550317d8c631319dcc70d31f80c86d32604ca8f32e58cc9800000cd933383cce8933b0ccf0233de4cfb233fbcd02c34190d0d83444cd14a346ecd22a349f8d2d134c7cd37134f08d439352b4d54a3577cd67235c18d79836090d8ad363ccd938365f4d9c036800da4336a14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036af0db9936fb0dc3e3723cdcdf374bcdd7d3772cde633805ce12939044e62b39d2c00000000000000000000000000000000000000000000000000000000003af84ebed3b014ec1c3b0b4ec3e3b134ec5e3b1f0ec8a3b26040281722c00001b8d4000000000749d0000078980000000001ede8000000000000000000000021d900000238c4925f0000000002683000000000000000000000000000000000000000002b730000000000b14600000b3c12d564b6e72e03cba3d2ed4cbc642f5a0be682fda8c06700000c24530cd0000031234000031770000000000000031e500000323c0ca0132c30cc1000000000033820000000000000000000000000000d05d34264d0d034508d17d346ccd22234a44d2e434cd8d38334f50d42435264d50c3569cd63a35b2cd75e35fb8d87836400d94536624d9cc3683c000036a40dad100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db0836f84dc3337210dcd4374900000376fcde0b37a88e04f00000e4390000000000000000003a994000000000eb3500000000000000000000000000000000ebdb0000000003b04cec2400000ec433b148ec6f3b1f4437217af06dbf1bfe0721f1d0dc763f1e0e87a271ec3c7c071f3f07eb71fe8c816120fcc865d222cc8b0623d9c938625da8994226c649e98287a8a40a29c6800002a818aaf72af98acd02ba70af7c2c168b20b2cb7cb47f2d84cb79d2e304bae92eff0bd0a2f82cbf083001cc101307c0c2da30f1cc4af3146cc5fd3199cc70931d0cc78732068c8e9325c8ca8032e20cc8a33614ce01339eccef433daccfa433f84d05634238d0c934414d13b346b0d1e634870d28a34bdcd34934e68d3e6350d8d485353e4d56b3580cd69535c90d7b53610cd8cc36548d99536764da1b36978da9c36b74db1d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db53370a8dc7a37328dd193759cddb437804de4c37b80e08738644e461399a0e77d0000000003a9ac000000000000000000000000000000000000000000000ebd400000ebf53b028ec1a3b0a8ec383b11cec62126f463141c57c737f1d64077931e61c7b6e1f5247e291fc608004206c482952111086c0224588b5a2366c91da2577099a526dc09d3b28288a3df297c4a8ee2a794abc82b2d0ad9c2ba08b04200000b1f62ce74b46c2d808b78d2e438ba2b2f11cbd542f96cbf5730138c147308f0c32531028c4f231750c63e31c6cc78232084c85932270c92c327d4ca7c32e10cc8533604ce7633bbccf6733f70d05134224d0c4344d8d16c3469cd1e134858d28434af4d2f134d70d3c73505cd466352c0d4fe3552cd5bc358acd6c035d38d7d93619cd8f1365d8d9f8368e8da7c36af4dafd36ce4db7936edc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036fb0dcbc3742cdd5937694ddf1378f0de8637b3cdf5f383e4e1fa392c8e6a539eb800003a5e0ea763ab9400003acc800003ad88eb793ae40000000000ebbb3af1800003af90ebf73b018ec143b084ec2e1330c653b1ccb875441dd2879421ecb47d0b1fb747fb82028c818b20cc08410216e08829229d88cb123ba4931825c289ac6000009e4f286aca4dd29ba0000000000000000000000000000b11900000b2c72d1a4b5362db1cb84e2e728bae42f3e4be022fc1cc000303d0c1ea30b70c3c331294c58a319a8c6d231eb0c812322bcc8e7324a4c9b7329f8cb033301ccd06337f8cef133da0cfde3414cd0c6343f4d138346a0d1de3485cd25134a14d2f234ca8d35d34f1cd430351fcd4ce3545cd564356c0d61f35a34d71f35eb0d83636304d94936730da4d36a38dacf36c3cdb4e36e28dbc8370180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000370e4dd0737550dda1377b0de3700000deca37c48df9f384cce2303936ce6c339f1c000000000ea7b0000000003acc000000000000000000000000000000003aef800003af68ebed3afecec083b0504f8519ce874df1dba40000000007cb6000008056204b8000020be40000215d08714225f08bc0237c800000000000000000000000000000000000000000000000000000000000000000002c78c00002ce30b52a2d7d0b7812e40cba7a2ee44bda02fa9cbfa93027c000030a10c37300000c53731864c6f631d78c835322680000000000000328e8000032e0800000000000000000000003413c000000000000000000000000000d28200000d2ee00000d39134f10d42c35250d4e2354bcd57835710d60f359f4d6e935de8d80436230d91636674da1e36a74dadd36c74db5c36e6800003704cdc4f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc8237534dd9937794de2f379e4000037c24df5037f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebd100000ebf03aff052541a52876a01e2807a921f1dc7e502007481df20acc8396211d8860d21b98888022b748d1823d049169255e4994f273c400002818c000000000a8c52ae9400002b99400002c0a400002cad8b38a2d16cb5f32daecb8432e704bb342f11cbe502fd50c05330518c23530c94c411313c8c5d031abcc78a31fc0c8c5324a4c9c2327e0ca3932b10cb8633020cd06337fccef133f78d05334318d137346a0d1dd3485cd28434ae4d2f134ca4d35c34f18d3fd350bcd496353f4d54935658d5dd358a0d67335b7cd74a35f64d8613639cd96f367d0da7336bc0db3036db8dbad36fa8dc2437184dc9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dccf3765cdde2378b0de7537af8df0637d30df923806ce1a238a5ce52939bf800000000000003aa10000000000eb2c00000000000000000000000000000000ebad00000ebc73af60ebe4154286b50000007a4f1f0e000001ff9081a920d8c84332144885ee21dfc88542279c8c3a239b0908d24ab096ad269d49e0a27ef4a170292ac00002a6d8ac8e00000af452c098b1032c774b3892d168b5282daf0b7812e414ba7d2efb0bcfc2fbfcc000303ecc1ec30b60c3c5312b8c58d319a0c74432074c88232550c9b632938ca8332b0ccb4c33034cc8d33620ce7d33db4000000000d13b346b0d21b3493cd28834bd4d32834d80d39734f24d432351a0d49935400d564356c0d5fc35908d68c35b58d74035ea8d837362f4d9423671cda4b36b20db4336e08dbc036ff4dc3a371ccdcaf373a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003746cdde0378a8de7337aecdf0337d24df8f37f4ce05a3876ce2cb3954400000000000000000000000000000000000000000000000000000000000000000000000000003aef40000065c0587a1b7a47a941f1f47e5a200a881ef20ea485592189486ff21f5c895e228b88bb9238009027248f49451260f89bf527de4a12428b3ca5fc2a408aaf22b6f4aea42c1a4b1462c880b2f72d26cb5692d8d0b7c12e210ba012edd0bcdd2f7a4bfe330380c1d830b10c3ac31258c57c3195cc72e3201cc8dc32500ca0f329c0cb0532ce4cb7832ffcccbc334e8ce3133c8cd00f343d4d16634754d24434ac4d2e534c74d38734ee8d3f03509cd458352fcd4f435494d589357b0d63735a04d6c635c3cd75735f00d827362c8d936366e0da3b36af0db3736ec0dbed370a8dc6637288dcda37450dd4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd7e378fcde8837b3cdf1637d70dfa137f94e028382b0e22438c3ce58539d08e82c3a2e8e9b83aa34eae800000eb253ace4eb4b3ad74eb6f3ae0000003ae40eb9800000ebae08fdc5bc71c1c87cc41fa848072208dc83f2000008748000000000226dc8b36230088d8423efc91db24f9895f0267289d6f000000000290ac00002a908ac2a2bba8afcd2c628b2642cce8b40e2d6acb6762dcf8b8c42e610bafb2f1a0bdcb2fb4cc0c6306fcc2b230e6c000031598c64831c80c7f332324c99b327f0cac832c9ccbba32fb8cc2c332c0cd6b33798ceda33f1cd0af346440000349b8d2db00000d37934ec0d41800000d480352d4d4e63552cd57f356bcd612359ccd6bc35c14d74935e44d7d7360f8d8a4364b0d9ae368b4daae36cb0dba53706cdc583724cdcce37420dd3f375e4ddb100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dde137a78dee537cacdf7037ed40000380ece07d383f8e26d38d48e5b739d9ce84a00000000000000000000000000000000000000000000000000000000000000000000280b1754871a41f7347fa4205c08330213948691220c888f7227288a9b230588ce023978909424aa894b025ad49a872788ca19028cc0a4d029fa400002b2fcaf792c16cb2142cbb0b3c12d24cb62d2dbd8b7bc2e500b9fe2edc8bcdd2f8f4bf43304c8c22930c6cc40231394c5c931aa4c77f32148c925327d4ca5632c84cb7f33044cc4433204cd05336f8ce3933ca8d015343ecd1dc34928d2b734c8cd38d34f00d3f635178d48f35310d4f9354a8d58e35708d5f13594cd6b335bf0d74435e20d7ce36050d87b3637cd9663679cda6536b94db6236f64dc4f37228dcc537400dd3a375c0dda937784000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037840decb37c44df5737e6cdfdf38088e06438294e12438a40e37239740e7793a160000000000ea920000000003ac780000000000000000000000000000000000002c0917bd800000000080ba00000843b217ac0000224b8000022b088b902341c8dcf23d24917824e24958a00000000000000000000000a58300000000000000000000000b2a900000b45200000b6b92de00b8452e718ba822efccbd5a00000bfbc3069cc29b00000c47100000c63431c480000322dcc9893295ccab832e00cbde00000cca100000cd603385cce9133e04d06a34538000000000d30600000000000000000000000000035438d543355ccd5d635824000035a64d6f900000d78835f2cd81136158d8bc3647cd9a536890daa136c80db9b37048000037304dcfb374d4dd6e00000dddc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003790cdefc37d04000037f24e00c00000e09038340e14e38ad4e394397a8e78c3a19c00003a750ea9400000000000000000000000000000000000000000eb762073800000000000000000000000000000002320c8df623aec90312496c00002598800000000000000000000000000000000000000000000000002ccf400000000000002dd10000000000ba4a2ec14bc732f760000000000000000000000000000000000000c77b32134c91c327b4000032c60cbdf330f00000000000000336ec000033ba8cfd7342f8d1a000000000034d50000000000000000000000000000d55800000d5bc35878d651359fcd6df35cf8000000000000000000000000000d95f3678cda6136b74db5a36f54000000000dcf8374c4dd6b3768c000037840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dff800000000000000000000000e2da0000000000000000000000000000000000000000000000000000000000000000000000000cb54620a1d55c810420b288485218d887dc225e48b0d22f308c98235888ed123e50910724cac953125ca0991e27350a05728eb0a54129b5ca9db2b2e8ae922c4e8b2162cf14b4982d59cb6342df14b8892e528bac52edf8bce92f92cbfa330288c28630dd8c46331510c62131c00c7db322b0c97932920cb1332dc4cc373324ccd213354ccd8f3383ccec333cecd02634430d1ec34b1cd33234e70d405351b4d49e3534cd538355a0d59c3573cd5fe35980d69235b00d71f35df4d7c436028d84c36244d8d5364e0d99a36874da9a36c54db9037028dc7e373c0dd2a3758cdd9b37750de08378fcde7600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dea337d60df9c37f80e0223818ce0a438390e12338678e2fc38f58e61b39ec4e8833a408e9e13aa5ceae33abd000003ac9400000000000003ad7038d01941077b520c5884d1000008829227188b5a233948d9f2399c8f2d24250915424afc94d825b5098c226ab89e5228714000000000a82800000adf12bf04b25f2ccdcb4df2d6b8b67a2dd10b8ce2e63cba4d2ef04bc782f774bf3900000c18730d8cc45000000c61600000c7cb322880000328e8cb0532f34cc2a333b0cd4733748ce03338f8cebd33db8cfe33432cd1ac34a24000000000d431352600000354bcd56335718d5f5358a0d65b35a24d6e935c68d74735e94d80136118d88b36330d90f36548d9b436850da9436c3cdb8737000dc77373a4dd5937644ddc937804de3800000dea137b5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037c0cdfb437fdce039381e4e0b9383e4e137385d0e1ed38d0ce41739930e7d43a27c000000000ea993ab8000003ac380000000000000000003e3819fa07a060000086cf221d88a1422ea08d3323ad88f6c240c090f224948930d251c49680261c89a56270e49fcc28cbca66629fb4a9752b17caf262c3b8b3802d154b5f62db08b78b2e144b9d52ea48bb4e2f2f0bd702fb3cc02600000c26a310f8c52731830c6e600000c895325a0ca3232be4cbc133214cce133680cdf933a08ceb233bb0cf693405cd08b345b8d24c34c90d3f83517cd4c6354acd58f356f8d5f13594cd68135accd6e535c48d77035e84d7cd360a4d88436320d90b3652cd98d36738da2e36a30db0a36e08dbf8371bcdce437550ddc1377e0de2f37994de9b00000df0237cdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037d88e01038144e09138340e10f38530e18938714e23b38e20e457399f000000000000000000000003ab70000000000000000000000010cbc6ab61f12c871e223148a6322fdc8d8223c149080244cc91f224ac0940925304961d260889a0a26f949dbf28504a49529ef8a93e2aafcad9c2c15cb2182d27cb5712dc2cb7d32e264b95c2eb64bb942f130bdb52f998bfc030444000030d30c518317f4c6de31ed4000032570ca2d32bd0cbb7331eccd3c3365cce5233aa8cf3133d80cf993404cd0bf344c0d21034ba8d3bf35238d4f435564d5bc35878d64d359fcd6df35c30d73e35db8d79b35fdcd82736148d8ac36414d94836628d9c836824da4a36a9cdb0436dfcdbf5371a4dcdd37540ddbd378a0de5e37a50dec937bf8df2f37d8cdf9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfc0381a8e0aa383a0e1263858ce1a03876ce21638a20e3cd39258e6ab3a064e8d40000000003aa70000000000eaff00000000011f386d711fa14000022acc8c482374c8f5624344924424bcc93af251a095ba259bc97c4266fc9b9e275c09f4128acca5f72a448aa8c2b018aed72c618b33f2d6f0b68a2e074b8e22e694ba652ef70bc942f524beac2fd64c0ae307e4c33c310acc5f031b4800003220c00003288ccaef32ecccc73334d4cdf23392ccf0333d68cfde34034d045342f4d16534754d2b134e1cd45835490d588357acd64c35ab4d6da35c30d76a35e5cd7c735fd8d822361f4d8ac36358d92f36618d9c736820da4536a14dac436c80db7b36fd0dc6737360dd4b376ecde2537a38dec337be0df2c37d7cdf9037f08dff400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e01e3830ce102384fce17b386dce1f2388b0e26538b54e41139354e6d93a0ec00003a5640000000000000000000000000004c231c06c80b422c148c99238948fa82448c92962500494ad25594961b25d989817265989b57274b49ef6282fca42029d58aa632af58ad4a2c038b2b22d18cb6d62de84b92d2e7bcbaaf2edacbcdc2f644be432fe80c04b30668c2e031078c50931b1cc7a5321f8c94e00000cae832ec4cc71334b8cdec33a9ccefe33eccd00834228d0b8343bcd1653482cd27934d40d423353c0d5b83586cd67c35b6cd73a35d9cd79735fd0d8203613cd87e362a4d902364bcd959366c0da0536918da8536b04db0036cf8db9836fc0dc6737360dd47376dcde2537a34def437ca0df5b37e38dfc037fbce021381480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000381e8e11c38564e19538740e20a3890ce27c38ad0e32139154e51339c1ce85b3a41ce96d3a860ea9c3ab3800003abb454211d4f484f423b34905124730933f252a8960e25dac981026300996f26ab89b58272689e78280f0a1f528eb4a6f02a820acfa2b984afc82c9d0b5022da94b9032e71cbb472f008bcbc2f5c8bed700000c03230610c22a30db8c4a931770c6c0321bcc94632860cae100000cc6d334c0cdea33a80cf5834030d0603443cd1613477cd20b34904d2b234d48d3bc35230d55735874d6de35cf4d79a35fd8d852361f4d8ab36410d92f36570d989366ccda08368d0da5c36ac0db0236d00db7d36ed8dbf2370b8dc8437364dd4b376dcde2237a34def637d68dfbc37fb8e01f3813ce07f382b0e0dc384280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000384c4e1cb38814e23e389d8e2ad00000e31a38d3ce3b639368e58d39d84e89b3a4dce9933a8a8ea9900000eaca15f6477b721c1c90a724888939625404966525f089917266e49a6626c480000273c49e2c28004a1be28db8a51e2a148ab5c2b904afa12c40cb3a42d898b7c22e858bad72f140bd092f6fcbe722ff48c07e3049cc27330c58c4553162cc6b931e64c94132850cae332ea40000334b8cded33a90cf5734030d0bd3443cd1bc34830000034accd2e734d5cd3f435170d529357c0d6b235dbcd7cc360a0d88200000d906364d0d98b366d4d9e100000da3600000dab500000db2e36dfc000036fdc0000371a80000373e4dd4c376f0de2637a38def737d74dfbf3807ce04f381fce0af38378e10a384e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e18b38888e25a00000e2c838bf8000038d9ce39b39000e51b39724e78d3a2e8e94f3a694ea323aa5ceaba0d2ec6556204888efd25f38992b26a049bd0274609e5a27e54a02b2832ca16a28a2ca32529128a5fd29e64a92b2aaf4adb72c234b33f2d220b5d22e118ba9e2f07cbe4c2fc00c06130438c1b830980c3a831124c4e731878c6b631f80c90232870caed331e4cd3e337fcceb833db0d02234354d17f34898d2ce34dccd3c035180d4ab35478d546355dcd5df359c0d6d135e38d847363ecd9aa36800da5536aa0dafb36c88db4c36e74dbc336fb0dc15370e8dc87372bcdcd337478dd6837680ddd737828de40379d8dec337c40df7537f58e03538254e0f23852ce1a238738e1fa38894e24f00000e2a038b24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038bb0e37338e98e3d739020e43900000e49739314e51e39864e6b13a0d8e92f3a694e9e63a92cea8816cf87be52483c9d9b29450a63d29d84a8802a66400000000000002b314ad4e0000000002bf1cb13e00000b3fd2d564b7ed2e98cbcba2f760bef730464c323311c8c65731bd0c827322f4c9513278ccb0100000cc1633490cda833aaccfa63426cd15034a98d35134fdcd496354c8d5cf359a4d6fb35e28d81b362a0d8ea365ccd9b300000da3736984dab936cd4db87370a0dcc537574ddf0378e4de8000000000037cb0df4f37e48dfb237f540000380580000381dc00003834ce11100000e16c00000e1c300000e22f389b4e2c100000e35d38ea8e3f5390f40000392980000393a8000000000e54c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039620e5f239864000039998e68b00000e6d339bd4e73939fc8e8603a59ce9f93a8c8ea4b3a97c4dd71d6e48edc2847caae12c504b23f2cce4b42f2d480b60d2dbd8b7642df6cb85000000b9992e9c8bbb52f3a0be142fd00c17b30e6cc5a131a60c790325a0cb2c33134cdf0339dccf8034004d081343fcd1f500000d2e334f2c000035468d5f235b0cd75e36208d91336684da2836ab4db3236eccdc2f372a0dd2237660ddd037908de7800000dee737c24df5337ee8dfff38210e1053860ce1fc388dce27138aa8e2e338bf4e31a38d40e36a38e18000038ee800003902400003914ce48400000e4cd00000e51200000e56739660e5d900000e65239a38e6c739bf8000039d34000039e04000000000e7c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039fd4e8423a17800003a254e8af00000e8e13a3e4e9273a684e9e43a9b8ea9b3aa5cea8817d6c80ef25dc0a81f2c474b7012dfb4b8d42e6e0ba9700000000000000bd1e2f62c00002faf0bf85302c4c1cd30b8cc3f93182cc80332790000032ebccd6533c1cd01334658d21334c20d38034fd8d46a355340000358a4d6ff00000d834363e8d9ba36924db5536f68dc5c3735cdd5037724de4037ac4df1f37e34dff9380ace093383100000384a0e14738628e1e738890e29c38c44e38138fb4e42239158e48800000e4d2393b0e51c394cce54b00000e57900000e5be000000000398a80000399a8000039a98e6c439bc0e71b39d4c000039eece7ee3a07ce84d00000e89000000e8bb0000000003a3dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a568e97100000e99c3a6c400003a76000003a838ea683aa58eae33ab70eaba11b7474d92408ca3742c858ba0b2fd18c01830398c1b0309dc000000000000000000c51700000c62600000c7e400000c9d932b44cca8339a0d01400000d1ab34cbcd4a23563cd6e535d50d82c36258d8fd36590da2b00000daed36ea00000372dcdd6437830de8837dc4dfe438150e0bf3849ce190387d8e25638ad0e31338dbce39938fc8e41b00000e46f39228e4c239440e544396a0e60939998e6bf39ba8e71539cf8000039de8e78f39ed8e7c839f7000003a00400003a0e000003a1b0e88e00000e8c000000e8ef00000e9293a528e97500000e9c33a7a4ea0e3a8bc00003a97c00003a9f4000000000eaa700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eae93abe000003ac4ceb2000000eb3800000eb563ae00eb8f3adfceb2c0f51c7403247bca67b2d6f0c18932000cc42333b4cd94338e4cedb33de8d01634180d0b0343f8d18e3476cd26d34d14d41335370d5a435c88d88c36794da8936cb4dc6437630de4937d64dfb13816ce0ae38400e151387b4e23938a10e31638d74e3e7391b4e4ed39530e5fd39950e6a839be0e74539e4ce7dd3a090e8693a2b4e8ef3a438e94c3a5a400003a694e9b73a77cea153a8e0ea7d3aaf8eafb3acd8eb513adb4eb873ae80ebac3aee4ebd13af70ebe83afd0ebff3b050ec1f3b0a4ec3e3b144ec5f3b1b4ec7a3b21cec933b294ecb63b32cecdf3b3c0ed013b440ed1d3b4a4ed2e00000ed380000000003b50c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed493b53ced5100000ed513b544ed4f3b53800003b510ed203b3ecec51106447b3926844aedb2f820c99434a60d78936b1cdb4936f20dc45372fc0000376b8000000000de5d00000df0337dc4e014382b8e14438768e2f539008e4ff395dce5ee39b40e7a53a0b0e8ed3a4ace9a23a770ea1500000eab900000eb203ae08ebb23b038ec663b2e8ecf73b59ced9d3b744ee023b8c4ee5f3ba2ceeb33bb68ef003bc90ef353bd58ef6500000ef843be34efa03bee8efcb3bfa8f0063c07cf0353c0fcf0483c14400003c170f0603c198f0693c1b0f06e3c1c0f0753c1dcf0783c1ecf07d3c1f8f07f3c200f0803c1fcf07e3c1f0f0783c1ccf06c3c18cf0593c138f0413c0e800003c0ac000000000f01200000f0080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c004efde3bf3c00003bec0000000000ef7d3bdacef443bb08ee5f173e48a0d293d0b79431544cfcf35ffcdc7937da0dfdd38140e0c0384bce19b38814e238389b8e2a338c10e33838e68e42c392dce53d3970ce6bf39eb8e88e3a3e0e9613a8a0eae33ad64ec003b0d4ec9d3b33cecff3b4bced8b3b6dcede33b8d8ee5e3baaceef43bce8ef6c3bf1ceff33c070f0433c1a0f08c3c2b4f0cc3c3a4f1063c480f12c3c50cf14e3c574f1633c5a4f1763c61cf1913c690f1b43c704f1cb3c73cf1d23c754f1d73c75cf1d83c764f1d93c760f1d83c760f1d63c754f1d43c744f1cd3c728f1c73c70cf1bf3c6e8f1b33c6acf19e3c640f1813c5c0f15e3c52c00003c4acf1203c450f10800000f0ef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c358f0a53c24400003c19c000000000f02400000efdb3bce854b61ee089ded2d0d4c40a33f54d8dc37f88e3b3398bce69139bc8e75139eb8e8093a188e88c3a2e4e8e63a4dce9633a6d4ea2e3aa84eb103adfcec4e3b444edc83b874ee723bc44efa43c004f0833c2b0f0fc3c488f14700000f1af00000f1f03c8b4f24a3ca04f2b43cb90f3063cd08f35e3cde4f3903ce98f3bb3cf34f3de3cfb4f3fa3d018f40b3d050f4183d074f41e3d080f4233d09cf4283d0a0f4263d084f41a3d054f40f3d024f4023cffcf3fb3cfc8f3ee3cfa8f3e53cf80f3d63cf44f3cb3cf00f3b43cea8f3a03ce5cf38c3ce04f3703cd78f3453ccacf3103cbccf2d43cad000003ca08f2713c97cf24c00000f2280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c810f1be3c68800003c5a0000000000f10d00000f0ac090d832e0187f0843b29050b90d00000000036f3ce27539840e8673a30ce91e3a5dce9ce3a890ea773aa7ceac93abcceb3f3ada0ebb43b098ec913b3e4ed603b884eed60000000003c06cf0ad3c4d0f1883c7f800003c9a8f28c3cab400003cc2c00003cd10f3793ce4cf3c23cfbcf4173d0d0f4663d1f4f4923d29400003d314f4d33d37cf4e93d3c4f4f83d3ecf4ff3d404f5023d40cf5033d40cf5023d400f4fa3d3c8f4e73d368f4d23d324f4c03d2dcf4b23d2b0f4a13d270f4953d23cf4893d1f0f4753d1b8f4603d144f4463d0e8f42e3d084f4143d000f3eb3cf3800003ce40f36f3cd30000000000f2f00000000000000000003ca2c00003c9cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c85c000000000f1b900000000000000f134091f033420f97c68042219ca7152edc0ca07353b8dd4538ef0e73c3a604e9da3a8c8ea893ab74eb2f3ae00eba63af3cebf83b104ec693b2cced203b620edeb3b93cef093bed8f0583c28cf0ee3c5e4f1fa3c928f2ba3cb74f32100000f36000000f3b700000f3ed3d078f4363d188f48b3d2c0f4ca3d3dcf50b3d478f52e00000f5493d554f55e3d598f56c3d5c0f5723d5d0f5743d5d0f5743d5ccf5723d5b8f56b3d58cf5573d524f5393d4c0f5263d46cf5103d428f5043d3e0f4f13d3a8f4e33d374f4ce3d318f4bf3d2c0f49f3d248f4853d1e0f46b3d170f4473d0c4f4113cfc4f3cf3ceb0f3873cd8400003cc98f3113cbf0f2e700000f2bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ca48f2423c88800003c780000000000f1790931400000fb6048171b6f48c770000000000000000000000000003a19c00003abc0eb4600000ebea3b0e8ec883b2b4ecd53b3f0ed433b5a0edb03b868ee7d3bb74000000000f0960000000003c700000000000f30c3cdd800003cf5800003d04800003d18c00003d254f4c300000f5013d49800003d57cf5873d66400003d6dc000000000f5d63d774f5e23d798f5e83d7a0f5e83d79c00003d79400003d780f5da3d75800000000000000000000003d604f5753d5a4f5623d56cf54d3d518f53f3d4dcf5303d480f5173d43cf4fe3d3b400000000000003d2d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000943c340e0fd4c48a3142b47333241b4acf500000000000000e02b39918e9913aec4ec053b15ceca83b3dced443b63cedb33b764edfe3b90cee673bab0ef123bdc8efce3c0a8f0d63c5d4000000000f2923cc40f3843cf30f43000000f48b00000f4c200000f50f00000f53d3d59c00003d680f5c13d77cf5f43d85cf6263d8ccf63f3d920f6503d95cf65b3d978f65f3d97cf65e3d970f65a3d958f6553d94cf64e3d918f6403d8c4f6203d830f5f53d7a4f5dc3d73cf5c13d6e8f5b23d68cf59b3d64cf58a3d608f5713d5a0f55f3d530f5393d4a8f51b3d430f4fc3d3b0f4d33d2e8f49600000f44c3d090f3fb0000000003ce40000000000000000000f31c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f2970000000003c8b800000956c34770ff4849331452c58771e1b4944b2bf58c27333f88d9ef38670e7893aae4ecc83b464ed683b6d8ee023b930ee953badceedc3bc00ef423bd94efa83c024f0653c2f8f1163c6ecf2533cb84f3223cd8cf3db3d124f48c3d3a8f5083d4fcf5593d5ccf58b3d6e4f5cf3d78cf60a3d870f63e3d970f6763da20f6a63daccf6bd3db18f6cd3db4cf6d73db64f6d93db60f6d63db50f6cf3db30f6c63db10f6c13daecf6b13daa4f6973da0cf66c3d94cf6453d8dcf6283d860f6113d820f5f73d7bcf5e63d774f5d43d704f5b73d6b8f59a3d614f5753d594f5553d510f5333d460f4fd3d360f4b13d228f4603d0d0f4093cf70f3c53ceb4f3953cdf000003cd2c00003ccbc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f31c3cb04f29d00000f25306d0025a90d38c40541271451ec164905fa61f5d498132cab400000000000000000000003af84eddd3b8b0ee783bb0cef0c3bd50ef9a3beecefde3c004f0403c188f0a23c400f1583c6b4f2023ca7cf3313cedc00003d0ccf4a400000f54c3d690f5bf3d7ccf60b3d888f6393d98cf6773da28f6ad3daf4f6db3dbd4f70c3dc70f7343dcf8f7473dd34f7523dd54f7563dd58f7543dd4400003dd2000003dcf400003dccc00003dca0f71b3dc48f6fd3db98f6cc3dac000003da44f6813d9c0f6673d978f64c3d90cf6393d8bcf6253d844f6063d7f0f5e73d744f5c03d6bcf59e3d630f5793d574f5413d464f4f03d31cf49b3d1b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a68097e42ea50d54840d91297052911675860621996c825026f1cb57a31c100000374e0e4773a82ced073bbc8ef3d3be1cefcf3c054f05a3c278f0bd3c37cf1013c4f8f15e3c66cf1f53c928f29c3cbb0f3833d034f48d3d320f5023d5b4f5cf3d828f65c3d9d8f6a53daf0f6d13db98f70c3dc78f72f3dd3cf75d3dddcf78e3de88f7af3df08f7ca3df3cf7d33df54f7d63df54f7d23df38f7c800000f7bd3deccf7ae00000f7a13de74f7943de14f77a3dd88f7483dcacf70c3dbf0f6ea3db60f6c63daf4f6b33da7cf6963da2cf6803d9d8f6603d954f64a3d8ccf61c3d828f5f73d798f5d23d6fcf5a13d60cf5593d4bcf5033d354f4a63d1d800003d0b000003cfdc000000000f3a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cdd4f3133cbb01bb50b9b035c40f080416112bd8533a16a2c612319c946cad21c0c9f682e0fcc94535674ded939788eb493b8b0f0053c138f0953c368f11e3c580f1a03c6fcf1e03c800f23a3c964f2943cba8f33b3ce24f3d63d194f4e93d588f59a3d744f6353da44f6c83dc50f72c3dd5cf76c3de00f7923ded4f7c53df50f7f03dff0f8133e09cf8373e104f84f3e150f8573e164f8593e15cf8533e138f8483e0fcf8363e0c0f8243e07800003e03cf80a3dffcf7ee3df88f7c73dea8f78a3dda0f7563dd0cf7303dc70f7123dc1cf6f23dba0f6dc3db44f6c63dabcf6a33da60f67f3d99cf6533d900f62d3d864f6043d794f5c53d664f56d3d4fcf50f3d374f4ac3d1e4f45e3d10cf4283d03000003cf54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3a13ccec0b260c5443e661105c4d511472455f616660609319ba06cb61c848770e1eed8929b2a224bf4c33c2c000038c30e98b3ba00f1203cb30f30d3cd34f38b3cf20f4033d0f4f4583d1d4f4923d318f4e23d458f5623d6a8f5ee3d8c8f6af3dc84f7883dee0f7e63e0ecf8863e2ccf8ef3e408f9233e4ccf9423e53cf9683e5d0f97e3e640f9983e698f9b03e6dcf9ba3e6f0f9ba3e6dcf9b23e6acf9a33e664f98e3e604f9733e588f95a3e520f93f00000f92a00000f9143e3f4f8ed3e328f8a53e1f8f8543e0f8f8283e044f7f93dfb4f7e13df20f7bb3deb8f7a13de50f7793ddacf75e3dd08f7263dc40f6f93db90f6cd3dad4f6923d9b8f63d3d82cf5d83d688f56b3d4d000003d37c00003d28c000000000f4490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d03c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052820000000001781c64a71aacc000000000000000000000000000c0ca34114000000000ea5300000000000000f3a400000f41f00000000000000000000000000000000000000000000000000000000000000000000000000000f8590000000000000000000000000000000000000000000000000000000000000003e7f0000000000000000000000000000f9fb00000f9ea3e77c00003e710f9b400000f99a3e618f97c00000000000000f94f00000f92600000000000000000000000f85800000000000000000000000000000000000000000000000000000000000f74e3dce0f7213dc2cf6f30000000003da48000000000f5f800000f58900000000000000000000000000000000f46100000f43e085f83a66116d8000014ce4000016cfc5ea5194e46b3b0000075e51eab800002555caab93040400000000000000000000003c764f37a3cee8f3f83d0d0f46f3d2a4f4e100000f5173d4ccf5663d600f5b33d7f4f6423da10f6c63dcf8f7ac0000000003e1a4f8b93e400f92b3e590f9753e65000003e6c000003e74cf9dd3e798f9f63e7f4fa083e840fa153e85cfa153e848fa0c3e818f9fe3e7d0f9e900000f9ce3e6f8f9ac3e68cf98f3e61400003e5bc00003e560f93f3e4b8f90a3e38cf8b90000000003e17cf84700000f8233e054f7fc3dfbcf7e13df4cf7c63dea8f79c3de38f7713dd50f73d3dc98f7103dbe0f6e03daf0f6973d990f6313d7f4f5c63d63800000000000000000000000000000000000000000c04843a61361c5218167085d90184a864551a9fc70291d5a07a4b1fb78832926220ad4a30c0cd21a37454e5483adfcf0373cad4f4483d218f4c23d3f0f5353d5b4f5a33d6f0f5d73d7c8f6233d8f0f66d3dad0f6f73dcd8f7753dfa0f8503e2bcf8da3e410f94f3e648f9b93e7b4f9fd3e864fa263e8c8fa3d3e944fa5a3e988fa6f3e9d0fa7d3ea08fa843ea10fa7e3e9e4fa723e9a8fa603e950fa473e8e0fa283e858fa033e7e4f9e43e76400003e704f9b93e6a0f98d3e5ecf9543e4acf9003e348f8ba3e284f8883e1b8f8623e150f8393e0b0f81d3e03cf8013df94f7d53df1cf7a93de2cf7733dd70f7453dcb0f7133dbb8f6c83da4cf65f3d8a4f5f03d6d8f57c3d504f5233d410f4e43d31000003d2184bce1529c58d017f78000019b1069bc0000074e700000000020bb8000026eacafd30000000000000000000000000000000000003d544f58b00000f5fa3d8c0f6640000000003dac0f6df3dbe0f7273ddacf7ab3df9c00000000000000000000000000000003e888fa470000000003ea78faaa3ead0fabe3eb3c00003eb74fae73ebacfaf13ebd0faf33ebc4fae83eb80fad73eb3400003ead0faa500000fa833e9bc00003e93c00003e8b000003e84800003e7dcf9db3e720f99f3e5ccf9460000000003e38c000000000000000000000000000f85900000f83c00000f80f3e000f7e13df08f7a93de40f7793dd7cf7463dc7cf6f83db08f68c3d950f61a3d77800000000000000000000000000000001107052d216ba45ec21955868a71af486ea01d084793d00000000021ab8000027a5cb23431b88000000000000000000f2053d17800003d844f6493da00f6b53dba0f71b3dcc8f74c3dd90f7913dea4f7d63e060f8553e23cf8c83e4c4f9903e79000003e8c0fa723eaacfacd3ebe000003ec70fb263ecbcfb383ed1800003ed44fb593ed70fb5f3ed7cfb5c3ed60fb4b3ed08fb373ecacfb1e3ec38fafd3ebacfad83eb08faab3ea80fa873e9e800003e97c00003e908fa253e840f9e53e6e0f9883e55400003e480f90500000f8dc3e334f8b03e284f89200000f87400000f8453e0d4f8153dfd4f7dc3df08f7aa3de40f7753dd38f7253dbb8f6b63d9f4f6413d810f5c73d624f56900000f52700000235e0f0044c6f166a4611b192b46ad31b7c870ee1ce5478ce1f6b0823a000008a8b23970a1a12d2bcc8da35bbce1303a354ee983cbc4f5373da90f6dc3dc48f7463dde4f7ab3df6cf7f23e028f8223e134f8643e23cf8ce3e420f9403e5d8f9da3e8ccfa833ea9cfac93ec1cfb3c3ed68fb813ee30fba03eea4fbb13eee0fbc300000fbcc3ef44fbd23ef4cfbd03ef28fbc43eed0fba93ee70fb8e3edfcfb6d3ed6cfb473ecc8fb1a3ec08faf53eb68facd00000fab03ea98fa913e9c8fa5c3e8bcf9ff3e734f9983e5f4f9613e51400003e468f90a3e3b0f8dd3e334f8bd3e2b8f88e3e1f4f86e3e134f82b3e044f7f73df74f7c23de9cf77e3dd54f71b3db88f6a83d9a8f62c3d7b4f5ae3d634f56b3d52832120000053f61802466f31a92870111cc0c75d61e1687d52207dc0000000008e5000000a49f2dc90cace0000000000000000003cf74f61000000f7a63df68f80c3e0f4f86d3e26cf8b13e320f8df3e420f91e3e51cf9833e6ecf9f03e88cfa823eb58fb2100000fb623ee6cfbcb3ef9cfc0900000fc243f0acfc323f0dcfc4000000fc463f12000003f118fc413f0e0fc303f070fc0f3f000fbf13ef7cfbcc3eee0fba23ee2cfb723ed5cfb4a3ecb4fb1f00000fb0000000fae03eafcfaa83e9e4fa463e848f9db00000f9a23e61000003e560f9483e4a0f9193e42000003e3a000003e2d8f8a53e20cf8613e118f82b3e044f7f53df64f7af3de10f7493dc38f6d23da4cf6533d84cf5d23d6c0000008f8c3d641379c5ae6198286c7f1be8c75171df847a911f3d481b22188c8a5223910920025628a7912e648ccbe368ace3f13ace0f0af3d320f6e93e0f0f86f3e284f8d13e400f92e3e568f96f3e618f99b3e70cf9d83e7fcfa383e9b4fa9f3eb40fb293ede4fbbf3ef78fbfb3f0bcfc5b3f1ccfc913f268fca83f2b8fcb33f2dcfcbd3f2f8fcbf3f2fcfcbe3f2e4fcb13f298fc9c3f210fc753f190fc533f100fc2b3f050fbfd3ef90fbc93eeb4fb9f3ee00fb7100000fb513ed18fb2f3ec30faf43eb08fa8d3e95cfa1e3e800f9e23e70cf9a43e654f9843e590f9543e50cf9323e488f9003e3b8f8dd3e2e8f8963e1e8f85e3e110f8273e028f7df3deccf7763dce8f6fc3daf0f67a3d8e0f5f63d74c46f615604615e1aee871cc1d30c79ee1f2507f22205a885f2228cc000000000959b26418aa792efe8ceab00000000000000000000000f7c000000f9383e5a0f9963e70cf9ef3e864fa2d3e90cfa573e9f4fa913ead8faed3ec7cfb4e3edf4fbd100000000000000fc940000000003f3fcfd193f480fd2b3f4bcfd333f4d8fd393f4e4fd393f4d8fd333f4acfd213f450fd083f3acfcdb3f320fcb500000fc893f1c4fc573f0f4fc203f008fbf33ef4cfbc300000fba000000fb7d3ed60fb3f3ec2cfad43ea6c000000000fa220000000000000000000000000003e5f800003e56c00003e49400003e3c0f8cb3e2b8f8923e1d8f8593e0ecf80f3df88f7a33dd94f7263db90f6a03d978f61911e2856b618adc6cef1d8587b871f8cc82e32153887a4226ec8de624750958d000009c6e27e80b00630264d26237b80e7f73bad4f3bd3dde4f9633ea44fabe3eba8fb143ecf8fb663ee30fb9e3eec4fbc43ef98fbf83f068fc4b3f1e0fca33f330fd153f558fd8d3f694fdbb3f788fe003f83cfe203f890fe2a3f8acfe2c3f8b0fe2a3f89cfe243f870fe173f828fdfa3f7a0fdd83f6d0fda03f628fd733f568fd403f490fd073f3a4fcc93f29cfc963f1ccfc6100000fc3b3f0bcfc143efb0fbd13ee60fb5d3ec80fae03eafcfa9e3e9f000003e924fa363e84c00003e7bc00003e72800003e64400003e560f9313e44cf8f53e360f8b93e268f86b3e0ecf7fa3dee4f7773dcc4f6eb3da9433ac15e74641f1b9cc77781feb8849d21c308b56236388fb524688957c264889c9827f88a30529808b5713148cd60d387ccea9a3c3fcf5be3e4f8fb043f064fc423f1a8fc913f2d8fcda3f3f4fd0d3f47cfd303f538fd5e3f5f0fda83f740fdf53f864fe593fa3cfebd3fb40fee23fbfcff143fc78ff263fc9cff273fc98ff243fc84ff193fc50ff0f3fc04fef93fb9cfed23faecfea73f9f0fe643f928fe2f3f84cfdf53f758fdb53f650fd703f52cfd393f444fcfe00000fcd53f31cfcaa3f1fcfc613f090fbe53ee8cfb5f3ecf0fb183ebd000003eaf8faaa3ea14fa723e97800003e8dc00003e7ecf9e83e6fcf9963e5dcf9573e4e0f9183e3dcf8c63e250f84f3e02cf7c63ddf4f7341270065a01c158796b205ec88e9235a48fa324e50959f25e6c9963273d0a05828e4400002a64400002eb88c9ba3671ce5153b524f3543df28fb0c3f2b8fdaa3f73cfdf33f858fe373f95cfe763fa14fe943fa8cfebe3fb30fee73fc34ff2f3fd3cff6e3fe8cffd03ffcd00024003d0023400b90032400c80000400a9002640085001c4003900073fff8ffeb3ff80ffc93febcff923fde8ff483fcb0ff0e3fbc000003fab8fe8b3f99cfe423f86cfdf23f778fdb33f67800003f5c4fd633f50cfd153f3d4fcb33f1bcfc2800000fbbb3ee54fb6f00000fb353ec80faf83eb94fad000000faa700000fa6700000fa283e7f4f9dc3e6e8f99a3e5e0f9553e488f8ee3e298f85f3e058f7ca0d8505abf1c8287b7320e408ada2468895c225f409b72275589f2c28350a42529d30aa4e2b4b4afeb2ca2cc034338f4dd773a0c0eff43d69cf9d43f360fe563fce4ff5a3fde8ff993fedcffd33ffb8fffb400210015400b500394013d00704023500a84030500ec4043d0129404cd013b40515014840515013c404e1012c40495011e404550102403e100ec4035100c7402a9008b401a1004d4004cfff33ff44ffaf3fe30ff663fcfcff183fbbcfec43fa60fe823f950fe3d00000fe0d3f7f4fddb3f6a4fd873f500fcf83f2b4fc603f0e0fc103efa000003eeacfb953edac00003ed0000003ec5400003eb48fabd3ea40fa633e900fa1c3e7ecf9d73e6ccf97d3e518f8fb3e2c4f865130b068ce1f42c85792334c937c266e09d8827db8a2ce29240a64629f40aae82b76c000000000b5f02e1a0c54934a48e10400000000000000000000000fff2402f100d9403d90111404a90143405690165405c5017c40641019a406b501c84078101f640829022b40910000000001025d00000000040941023e408dd02264087102124081d01ee4078501d3406d501a640611015f404e101194035d00b34023900694010900193ffb8ffc33fe5cff6800000ff2100000fed700000fea300000fe6e3f8e0fe143f724fd7c3f4b4000000000fc873f17400003f07400003ef6400003eeb400000000000003ece4000000000fac400000fa7b00000fa323e830f9d43e66cf94d3e3fc5d531d53c874023b84959726ed4a17829400a6c42a79cab8b2b48cae932c5e0b43a2db78b9652ef40be223291cd6d839220ee2a3d468fa233f71500534062d023e4095d026f40a1d029d40ac502c540b3902d840b8502f240be9030a40c7d033240d0d035240da5037840dfd038040dfd037740da1035a40d01033540c7d031240c1502f740b6902ca40ae5029640a0d025c408cd02074078d019a405cd014a4048500f640329009b401b5003d4002c00003fefcff893fdbc00003fce0ff263fbfcfec73fa80fe513f7fcfdab00000fd2a3f3f4fcd100000fc8d3f1d4fc4700000fc1800000fbe800000fb9f00000fb563ec9400003eb6000003ea30fa653e8a8f9ef3e67438f713b5c6c4b204089115260149e2a28f34a9202b19cae0b2c3d8b27d2cfe8b5512e014ba9a2f448bf70306d4c3e333d44db2d3a070f1333dee0fc6c3ff21021a40cb903c840f7903f2410150417410a104384110104474113d045c41189046e411f9048c4126104a1412b904b3412c504ad4129d0496411f9046a4111d043941075040e40ff903ed40f2903b740e91037b40d99033a40c2d02d940ac90262408dd020a4077501af405f9014c4046900e7402c5007a4017d00264002c00003ff40ffbd3fe50ff583fcbcfedb3fa14fe2c3f748fda43f5d4fd4600000fd003f39cfcb600000fc8500000fc5300000fc063efb8fbba3ee1800003ecdc00003eba0fabe3ea04fa440c72800000000076352243c97fb279e4a4402a640ae992c6d0b3422d81cb77a2e390ba2a2f2f0bf32306300000317e4c80d34be8de563aae8f36c00000fe1a4050503684118904ea413f1050e41479052e414f105494153d05554156d0566415ad057441601058a41649059841675059b41645058a4160105684152505314142104f84136104c6412d104a2411e800004114104244103503dc40ea5037440d2902f440b1902974099d02364080d01ce406650164404ac000040355009a401f40000400fd002b40000ffc23fe5cff403fb98fe8b3f8b400003f734000000000fd533f4e4000000000fcd400000000000000fc520000000003ef3800003edec00003eca800003eb047f6c000009ea0292e000002bcb4b3f12db88b85c2ebf4bc5e2f6d8beec30578c3b6000000000328b0cc2835a64e1773b54c00000000000000000104b441655060b418690629418dd06434193d06594197906634199d066f419cd067941a05068741a2d068d41a2d068200000000041965063a0000105f84172105b741649057e415a90556414a80000413f104cc412c9047e4111d040e40f85038640d55032340bc0000040a1d024f4086101df406900000405280000403b80000402b80000401b1002b3fffcffa43fd1cfee83fa1cfe563f89000000000000000000000000000000000000000000000000000000000003f05000000000000000000000001473000001c08c855b256f4a3032a36cae152cba0b7802e95cbbc32f934bfa2303b8c21a311e0c6bc323a0cafd333f4cee936420e3943bc50f7213f36500e740ee505964199506ce41b7106e941bd106ff41c25071141c55071941c71072241c95072a41cbd073341cd1073341cb1071e41c2106fb41bb106c841a79067f4192906374184105fb4179505cf416850589415c1053d4148d04ec412c904774112103e840ed5038140d35031840b8102a6409b50233407d901b840669015a404ec0000403e500e4402d5007340114ffe83fe24ff283fb10fe923f97cfe2b00000fdde3f70cfd8e00000fd5800000fd2200000fccf3f2d0fc7c3f11000003efb800003ee60ace900000b6952ec08bdbf2fc7cc19330b70c41d314fcc789326e4000033760cfc834690db73396b4f0d4000000000000000000419dd073441e49079d41ea107b241ee907c241f2507cc41f3d07d141f5907d741f6907dd41f7907dd00000000000000000000001077e41d58000041c1506cc41ae1068d419dd0660419250618417f905e4416b9059341565051d4137d04ae4112d041640f8103aa40dcd033940bf502c340a1d02484081d01e94069d01870000101430000100fe402e9008b400b0ffca3fd9c000000000fe99000000000000000000000000000000000000000000000000000000000000000000000000000006444000000000241349f1f2ad2cb0b02d61cba032f928c0f030910c4a431788c719320c8ca6933220ce9134218d267350d4ddb939e9cf27a3e81c000040c6905a841d2d07f9421290854421750865421b10872421dd0879421ed087c421fd088042205088142201087c421d9086542135082e42071080841f7107a941e11074741cc5070441bb506d441af10688419b506524186505fc41701058241505050e412a10471410e5040140f21038d40d41031340b5502954094d0233407bd01cf000010189405cd0143403f500cd401ad00083fe88ff3a00000fed00000000003f928fe2e0000000003f6fc00000000000003f4c0000000000fca000000fc462d27000002f658c1b53110cc58c31f58c90a328d8cb46335a8cf77345bcd35435494d6e538070e9bb3d0dc000000000000000001082c4231d090d42455091c424890927424ad092e424bd0930424c50932424c90931424bd092a42490000000000000000000000042269086900001080a41f2507b141e05076841d3d073541bf906e241b15068a419b1062d417b105a8415d1050941345049741175042340f9503a640da1032840b9902a240a09023c4086c00004074c00004062d01434044900ae40120ffe00000000003fc280000000000000000000000000000000000000000000000000000000000000000000154687468200f08a2926b6ca8502cdf0b8772f3ccc11c31458c78d32328cb00330a4cd4c33948d06434980d44735870d7de3663ce27b3af30f5f13f3f501ed4156507a34242d09964273d09d54276909de4278509e44279509e54279509e54279109e34278509dc4275509cc4270509a642611095b42515092c423d908bb4223d084a420c507fe41f9107c941eb5077441d5d073941bed06db41a6506564184105d9415ad0530413d504b9411f5043d40ff103bc40ded033740bc502d040a210266408c1021d4081901d3406250157403c5008940078ffb23fdecff443fc3000003fae0fe9a3f984fe453f89c00003f7b000003f648fd763f4e8fcfd0cc20627d1f804000000000a17e2b89cb8ba2f5d0c1b7316b8c97832f48cd0133c78d0393453cd2493510cd62935fecd9bc36da8dd0939650ee813e0d80000000000000423bd0a3142a950ace42b490ad442b590ad742b590ad542b510ad342b450ace42b310ac742afd0ab442aa10a9a429e10a50428840000427ad09b0425b9093f423cd08d9422890886421a5084c4203d07f041f41078e41db5072841b8506974197905eb416b9056f414c904f3412c5046d410ad03e740e85035940cd902ec40b250292409f90266408c501e5406c501484037500704000000003fe3c000000000ff0000000000000000fe6b00000000000000fdd3000000000121606e5e00000000000000a7ea2cf600000309680000328b4cdca34020000034cb4d43c35514d63436060d9e836e98000037bb8e07b3a2a0f131000000000000000000000010b5742ed10bcd42f390bce000010bcb42f210bc542f0d0bc042ef50bb842ed50bae42e850b9342e110b7242d28000000000000042aa90a684288509ee4267509804251909284242508ea422a508884219d082241ff907b641dad071e41b89066a418ad05ea416a905684149104de4126504534102903c040e71035040cb0000040b78000040a3d02414082d019f404c500c14013800003ff6800000000000000000000000000000000000000000000000000000024641429c73ab22c8494a527350aaee2da20c04a312acc8a033140cfd734824d3233546cd62435c9cd811367a8dbb137594df083826ce21f3a87cf27a3ee2c000000000000042b650be3430d50c474311d0c464310d0c40430f10c38430d50c32430bd0c28430910c1c430390bfe42fb50bda42ebd0b7d42d110b2642c190ac1429d90a42427b909d0426510975425590935423cd08d1422bd08684211107fa41eb5075f41c8906a74199906244178d05a04156d0514413390487410f103f140f35038040d6d032140c3102f340af1026c408d901c94056500e7401cc00003fff8ffc200000ff6900000ff0c00000fece00000fe9000000fe3131ca4cb0433a6cd20c350c0000035cc00000364bcda1436f84dd9d37d1ce0e0389a8e3e43aed4f3de000000000000000000000010c7b433090ccb433290cc7433110cbf432e90cb4432c50cad432a50ca1432750c934320d0c724317c000000000000000000000042da50b2142b4d0a9c429150a27427a509c9426a109874250d0920423f508b44223d084341fd507a541d9906e941a9d06644188505dd41659054e4141d04bf411cd04264100903b340e39035340cf5032440bb1029c4099501f64061101114027000004009000000000000000000000000000000000000000000000097980000000002d0e0bed931f5ccbe533e3cd2fa35904d84b36544db2737074dd0e377a0dfa138520e2de39194e5dd39d1ceebd3da1cfef3412d108a042ce10cd0436810dcf437250dc5437010dba436cd0dab4368d0d9e436650d94436290d84435e10d65435410d3a434890cec432c10c6e000010c2642f650b8542d290aee42b390a8c429a90a474289109dd426e109934251d092042341087f420ad07ea41da1072341b750698419490609416f90574414a904dc4123104674105903ef40ec9039d40e09034940bd902be4092d01d74058500e800001006e0000000003ff5000000000000003fccc00003fbccce24346dcd50e36104da3f00000dd0a00000dee737ef0e16a38c20e4953984ce7833a390f0303df300000000000000000000000438b10e504390d0e3d438dd0e30438a10e1f438550e104382d0e05000010df3437990dd1436ed0da3000000000000000000000010c82430c50bda42e790b3e42c750ada42add0a94429c10a264280509db4263509654245108c1421ad082941e91075f41c6106d141a29063f417d105a941575050e412f5049741115041e40f8103ca40ebd037540c8902e8409d501ff4061d010d00001009100000000000000000000000000000000000016e4c733d232589f5929cecae1c2e890c42f332d4d08e35028d74a369a4dc5a37550df1337ff8e0e4386cce357393ace66e39f8ce9493aa88f1c03e4b1012e000000000000010e1943b0d0edc43b190ec043ae10eaf43a990e9c43a450e8b43a150e7f439c90e6b439750e46438b90e15437e50dbd435ed0d32434310ce4432410c3742fe10b9642dd10b2e42c290ae642b050a764293d0a284276509b0425750908422c5086d41f99079f41d59070f41b19067a418b505e1416510544413c904cb411e104504104903fb40f8103a540d41031640a85022a406c101350000100b7401e0000040064fff83fedc00003fdd4c6eb33cd4d2f300000d98337234de7100000e119387f8e2de38ea0e54239b2ce8453a6c0eb0e3b17cf34f3ea2d025541e700000435bc000043d6d0f6843d290f4243ce50f2f43c90000043c350f0743c010ef943bad0ee343b510ebb43a890e86439a10e294378c0000000010d46433bd0c93431490bed42f290b8242d790b3842c4d0ac542a790a764289109fb42699094f423d908b14209d07df41e55074c0000106b54199d061a4172d057a4149d04ff412ad04824110d042c4104503d540dfd03440000102544076400000000100dd0000000000000000000000000000dce4000000000957829b40000000000bfee325acd17f35498000036e34de8438174000038bd4e3d4392bce57539c14e8853a7d8eb593b2b8edf73d2f8fbce40d98000000000000043d890fe643fa50fc343ee90fb0000010f9943e310f7f43de10f7143da50f5a43d490f4243c9d0f0c43bbd0ecf43a350e44437d90dcd436850d47433a10ca5430f50c1942f410baa42e110b5e42c3d0ae642af90a6a4290109e9426450936423c108644206907cf41e14000041bb1069c4193905fe416ad0558414bd04da412c5047141169043e4100503aa40db902f6409ed01ff40604000040400000000001005e0000000001394c00000000000002b81400002ebc0c59833a40d637366b8000037f08e29439158000039b34e7a13a1c4e92e3aaa8ec173b5dceec83c034f1463dee0fe6c416750a6e4366d0f96442a91109443d510bf442d110a744265108b00001106c44191105c4414d1042440e11026440210fe943f250fa643d750f0d000000000439790dfe436650d52433910cbf431c90c4a430890bfa42e9d0b7d42d490afb42b3d0a754286509bb425c908e142255084741fed07ad41d75070b41ae906684184d05bc4164d053b4144504cf412dd049b41175040340f19034a40b35024d40731018b40524000000000000040200580d1f4388e3e288ccb1ae2e148be2b32200d13436294dc0437c4ce1ee392b4e66239cfce8c93a660ea633ac68ec8c3b7c0ef463c23cf1cb3cbf0f9423ff2106c20000000000000111554468111804450911354449d11194442510f9443a110df4435910cc442e910b044271107c44171103a440550fc843dd90f1e43bc10ec0439750df5436b10d3b434510cc5432750c744312d0bf6000010ba042d1d0b1a42af90a604280109b64248908d542219083800001079741d1106f241a7d0648417c505c7415b905434140104e84132d048c410c503f340dd902f7409d901f300001016e404ac00004031cb50300000000000000d3a000000de2800000e3ec39a68000000000ea9c3ad98ec2b3b378ee483be8cf0f000000f3663d23cfaad4042107d10000000000000111f20000000000000111ad000000000445f5116c44565115044519113c00001111e4442510e84431510a2441f1102c000000000000010f1a43ad10e49437fd0d8b000010d13000010cc0000010c3f000010be742e30000042c050aa10000109f442579090f0000108700000107cd41de4000041b45067a4188505f6416710571414b50515413dd04b841171041d0000000000000000000000101910000000002ef38000000000d09c36274df7838a5000003a02cea953b0a800003b98cef223bf78f0873c778f3273d19000003dae0f7d23f67d03a142810000000001127d44ce9134d44c3112b744a99129444a09126f4496d1246448f112314489512104481111ec4471d11a2445ed1151443ed109f440f5100b43f590f6a43be50eab438c90e08436cd0d88435750d304335c0000431ed0c1d000010b8c42ca40000429d909db426250937423940000420f507e641e45073a41b8106854196505fc41741058b415c905544144904b4411d103f240db902e94098400004076000000ed9400001c5947cef25e54a51c2d5b4c26d32048cd14357e8dd873900ce6f43a680ec203ba20f0073c320f2213cb5cf3883d0a4f56d3da94f7d13e3c4fa063ec41008c418dd0c3544071128e000011480451b9141744ec9139f44e29137544d81134944cc9132744c6d130e44bd912e944b3d12a7449f912534489911c94459d10ff443291092440810fa943d5d0ed843ab10e544389d0df94372d0d6e434f90d0e432b50c7b4305d0bb042d210af74295d0a03426b9095a0000108ad4215107fc41e8d074641ba106bc41971062f417a105ce416bd056c4143104ca4111503bf40cd902ab40995021f22518000000000000000000000000000db4338988e8803ad2000003c0b0f2713cf7000003d764000000000000000000fa1d0000000003f538000040dd908cb4399511fe450c915604571d158f4548514ad4525c0000451a51451450e1141e00001140444fd8000000000000044e18000044cb112fb44a61122f4470511884453510d544161100243df50f5043bd10ec543a580000438140000436850d3c000010ca1430dc000042de10ad3429f000004273800004247108c042199080b41eb1074c41c7906bc41a340000418a8000041719056341481049841039038200000000019e4475ad0000094ba00000b5dc30f8ccf3900000d898381e0e72d3b3c8ef913c7d0f42e3d94cf7a93e154f98900000fac93ed6400003f640fe9b000010091405f9065c42d75109300000000045b45170c45abd162b4569d158f00001155c4550515264542914fc453b514de0000114b2452511464450d1140344f41136644bd912824491d1208446291107442b5102343fd10f9443d8d0f3243c010e9b439a10e34437310d97434ad0cbe431390bf842d390af542a6d0a42427a1098b424b40000421c9081141eb9077f41c6d06eb00001068641995061f416e90575413a9045d40f3d033e102786be80000086a00000000002a6c8000031624d1a536e1c000038efceaaf3c26cf5b53e01cfa233f070fe013fcbcffc8403610167407cd027140dc1046541544000041c2d07dc430811079453ad17a04647119b24665d18ef460f9179b45df9175f45d05172145c0516e045b4116bf45ab5168c459e916574588115ea456c915784540114844500d13c244df512f3449911203445b1113944349109e441a5103343f1d0f9043d650ee943ac50e3e437250d53433e10c4442f990b8642ca50aca429a10a044268d09404236908724210507d841e98000041cf1071a41b4106674187d058d413e9046510f1c00001c3408c5a00000a06c0000000002f344cc1435194000039db000003ba60f4a93e764fe5240169023340fb5059541a79072242041088d4241d09754294d0b2942fd50cba435d90e2b44765158e464f91b5d4717d1c90470811b2e46941198e465ad19484649119004636d18b54628d188f461ed185646105181945f71179e45d81171f45a6916114560d153c453c5145b44f01135744ad5127e4483d11d7446791165443c80000441f1100543f250f4f43b510e57437d90d38433550c7043038000042d0d0ada429d10a0c4268509354240508944217c000041fc107cd41e01071141b19062f4165492d50000000002dcf4000000000cea20000000003ae58f2fd00000f9313f9c902f041b390890428a10ba64344d0df7439a50f3543e8110094419d112644775128b0000113d3451b5178946a711d8d47c5d1fa147db51ea7475ad1c6146dfd1b5846cbd1b0746b751ab446a251a75469791a48468791a0746769199546545190c46311183345e75170245ad5166445705151b452a513fc44f05134b44c3d12d344a59121b00001119e4448110e04417d0fdd43d650ef3438a90dc2000010cf1432210c1c42ebd0b4342b5d0a670000109c04253509170000108a2421f9082d41ee9076c41b387ce72690800002bcd8bf4831824cc1f3468cdb4337df4ea563c164f7f93f925011440e51081042f950f2f442b5120744d29147f454f9159f4592916a445bf1174b45fad18834645519a0468951aa4474c11fa44876522ce48b852249484b91fa7479c51d704750d1d16473a11cba4722d1c5c471151c2c4704d1be546f2d1b9a46d391b0446ae11a6946729192746201182c45f551727459d115fb4550915044521514464501913c544d0d130144afd123a447d9116e44395105943fbd0f1c43ab90e404374d0d65433d10c82430490ba042cad0ab5429f50a054273109734254d092d423650862420404e2100000000000000000000000ca7600000d60700000000039e8400003dc38000040f600000422d50cd2000000000452d115f045c59182f463751934467411a21469c51ab846d211bd2471540000475291dbc48005222648ff924aa4920123b7489c520c547de11e68478e51e09477651da8475dd1d45474b51d13473e51cc8472b51c7a470ad1bdc46e351b3b46a5519ec464fd18e84623917d945c8116a34579515a44548914e14527d145c44f59139344d3d12c644a0511f5445a00000441b10f9443c910eb24390c00004357d0ceb431e10c0442e350b1442b6d0a614289c0000000010984424bd08b53389c000000000000000000000000000fc0600000000042ff00000440e513ce45b65197446a851bb0472b51d9d478c51e7c47c011f4547e251fc5480fd20b348485218a487b9224d490a925db49ca4000000000000049139226c483f91fd647e911f70000011f0847b4d1e9e47a111e68479311e18477f11dc5475c11d1d473251c7146f091b0f4696119fd4667918e04607d179c45b5516924582915c645605153c452c1146a4508d139544d3512bc448a9119644495104543f44000043ba40000437f90d85000010c98430710ba042d950ae742aac0000428b00000426b0679e252f0000000000ccc400000000000000e99d3b750f1af00000fb7d0000107974346111a644ea91576462b51b67476e91ec50000000000000000000000122a200000000000000000049079247e49361252e4960127144a1d529624a555289649d3d259e48e5522104836120a2481b1203647ffc000047e400000000011f3a000011ee647ab51e54477f91da64752d1c9546f6d1b1e46afd1a5d4666518d146129177d45ce116ac45999161f4576115494540514b84509913dc44d2112b24486911a644305104a43f4d0f5d43b9d0e6d437c50d78433fd0c8143008000042d150b0800000000042974dfa00000000000000000000000000000000000000000114400000117de46bad1d7f0000120ae48645226348ca923a448f89244e4921d24be493c12553496c5260a4997926ae49be5286c4a6a12a6900000000000001263849079228e4853d2118483840000481c52038480011fe447f191fa847dc51f5247c611ebe479951e0c476c11cf6470e91b7946c651ab5467b919244626d17cb45e1516f745ac1166845881158f4551914fd451a5141e44e2112f04495d11e1443e91082000010f93000010ea04388c0000434b90caf000010bf2000010b33000010ab0496cc000000000000000001270149d5127a349fb528344a62d2aa800000000000000000000001249048bdd21b2485e921420000120d000001205c00000000048010000047eb11f7147c591ebc4798400000000000000000000000000000000000118de00000000045cd80000000000000457280000454d914a14515513be44c90000000000000000000000043efc0000000010e4c00000000043354000000000000042d58000027f38bc8d00000d8a53976400003c138f8cc3f1dcffd200000000042ae510f1451a00000471b91e0747dcd21fa4906d25e649acd276a4a04928b14a44929424a66129c44a7bd2a164a98d2aab4abbd2b2f4ada92ba34b2b12d734b69c00000000000004a08925cf4907922c648a3122514885521da4867521614851121244841120c9482a5206a4802d1fae47d3d1eee478a91d63472651c3546f311afc468a1199946301187745f91179a45d3d1705459b9162245759153c453bd145344ed9131744a7911af444cd10b6440ed0fc043d010ec0439090dc4435050cbd431f90bf942ee4526f00000b0443258c000000000ee7a00000f7fd3feed0315418940000437ad101e0000118f8473ed2048486f123064953c00004a351298a000012ac24ad380000000012c184b0f92c634b2152cc74b4152d3f4b5d52da84b75d2eaf4bcfd2f314b9792cfd4acbd290a49a7524db48de1233c48bfd22c248a1122464882121ea4872521a800001214b4842d20a9481251fe847e111ebc477c11d22472ed1c5046ded1aa3468491934463a918544602117bd45dc116d745a29163c456811551452cd141344dc912f74481111864441d108b440390f8c43c290e8b438290d85434010cc0430e493580000000000000000000000000000000107d600000000000000000000000000047fe8000000001285f000012a884b1412dc84bbfd2f874bff9306a4c339310a4c4a1315b4c5d9318f4c69931d24c7e932204c90932614c9f532ed4cc21326f0000000004b5652af44a139266a493c124b0491bd242e48fb123ab48da5234948c99230448b0d22a04897521f648645212b483051fef47c691e41477591d66472211ba746c3d1a29467711940463c518a34615117b545d951714459c91621455f514d8450c513b244add123500001113200001102c43e98000043a790e16436310d4b2a9f8000000000ee45000000000421600000000000000000011972000011f13482a800000000000004b0bc00004b8492f9e0000131e94c96c00004cc5d33680000000004cf6533ee4d00534134d0d534534d1bd34874d27534b04d3bd34d34cfe132834c2752e604af71291b49c9d25a24957d251d49369249749151241048fbd23cc48ea0000048d0922fd48a51222c487112158482051fa747b280000477a91d07470891b8746a751a4e466bd19600000118bf4607517cc45de916d645a0d15dd454d5148c45029130c44a211203446040000441dd0ff043da90ee4439690dcf23e54d4ce00000f90241610000044b191944000011e7b48afd24984991c00004aa252bbb4bb2930774ca2d34344d3a535874da5537694e03938524e22d38bb4e39538fc4e41d39194e489392a4e4c5393d4e519394d4e54539534e551392b4e27137364d54d33134c2292dc54ab3128b649c6526d349a312646497fd25b8495c1254e494a12503492f924984913d23e048dcd230648a5521b34833d1fe947dd91eff4784d1d25472111b9146cfd1a9a4692119f54668918fa46299185145e9d175245a9915f94552914c444ef9133644ab5122844685111644229100143ddd0ee933c48fa1c0000113080000000000000129d5000012d840000000004cbdc00000000136b54e3040000000013c31000013cf64f61d3ded4f8c13e464f9553e5d4f9813e5f4f9753e594f9553e524f9353e444f8e13e2a4f86d3e0a4f7dd3d684f1953a744e08d35894cad12faf4b1f52a454a241284649ff127b149d9d271c49b4126ac49a15265e4985525ed49685252c492e9244848f4522e6487e1210700001201447c7d1e27476011c84000011b8546cbd1ada46a0d19d6000011928461e1182045db916bc45821157e451c113e444d5d12cd4490d11b4444911097440291bcf000012b734c40400000000000000000000000000000004fce400000000141550000000000000000000000000000000144435109d44110000143d950ed9439c00001437450d95435650d21432950c2142e750b1142a0509ed4188500553d9d4eb8137ee4d341318c4b88d2bca4a7f529af4a58529134a31528764a09d280149f6127af49d8d273949ba52670497e1258149415241048c600000000012122000011f22479d91d71474651c69470451bb846d7d1aac0000119f84650d18e8460c5177945b01163245471148c44fed136e44b7d124d446e5112839fac0000000012ff34f05c000050d5145d2000014859526000000529694afa52ce14b6c52e60000052fb94c0e530354bef52ed94b9152da14b0852a694a1f52775499a52555490c5236d48c15224148765216d48435203947da51e91476e51cdd4700516a143c5503193d9e4e95536ed4cda52fc94b5392b6a4ac612ac74a9d52a234a745297e4a559292b4a40128b14a215283249ecd273749ae92639494e9243848cd522b4488bd2127480751f6b479740000475351cf1472591c3a46e051b2546b211a0d466c118f3460d9177745b9515c7454cd149f45039137c44b95124d56e715b0c0000000000000000005644800000000157f00000000000000155f400000000054eb8000054b5151f854475504153f494f6553be14e88538fd4e18537454dab536154d615345d4ccd532114c3952fbd4ba55279d47915101940704f33139184d54d317a4bb752ce14b2312c364af812b8a4acd12ade4aad52a884a96d2a074a76929834a3fd287d49fed2775499b125604914c000048d0c00004847d206647d3c0000478d91dd8475e51d1a47170000046e751add469f119ba463dd183345e7516774577d1546452c5141b44e02bf210000000000000000000000000000000173f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155c900001549e5501d53a500001531554b8d52b054a0952235471151650000150aa541354e2852d79474850d0d3f444ed15373e4ccb1306d000012dff4b69400004b3c92c984b0f80000000012bb54ad792b2f4ab552a4b4a711293d00000000000000000000000000000001222048585204100000000000000000000000000000000000046eac000046a0119b8463b9185445c99168a000011554452eabf2100002bd7900001d3406e5a99da5000018bf56150000005f69579a80000176445cd5572005c2fd6f905b5816c5b5a64567e2596496377589d9618557ed95e02571995b9d56b755a215659558ea562ad583855fe957bc55e11570f55a6d5629556dd554755361524e53c4d4a755181141ad4f58d391c4d34931f24bf152f684bc2d2eae4b9412df34b6552d684b4dd2d064b2b12c7b4b0752b8e4ac092a754a79528c749ea12687497dd256449101231a48955212c48325200147e751f3947b511e0a476951d40471d11c0e46d051a734668d190545f3d172f45a3d15f2afc8400000000000000000000006fea80000000019a9c000000000626d400006137c0000000017d1e0000178785dc5400005c44d6e085ad3000005a34166865919d626b585d5608c57ea55ec6578d000005757d5d15573315c8956ffd5b7656bc15a6b5679d5966559dd52ca5369148c6510593f824ebed367a4cddc00004c34930714c0412faf4bd352eec000012e8b4b9612dfa4b71d2d664b3452c404aeb92b194a7c528c749e700000499c125434905123494885c00004838d207c480551fae47b780000478391d3d473511c0146cb51a59466d9187945f511730afc840000af7d800000000000006fbe1b13b000000000000000000650658eaa0000189f8000000000608d000005ea5400005cd9171cf5c15d6d8f5ac0168a159df1666959575645258e9d634f58abd62595881161b658459607857f715f4357ab15e1756b01569e543ad4b9d51a4941b04f3a1382c4d41d32ab4c91931e14c5f131174c2c9304c4c0712fe74becd2f514bc752eb74b8752d864b3c12c554ac8929ef4a2e8000049e11264d49451244348c21229e4872d2161483dd208c47edd1f4c47b851e0a476791cc646fb00000469b11926461f6bf21000000000af84a108100001daf70000000006d5d1abb300001a3a66736c0000000000000000018d7561e71842f000017b8b5e6a577eb5d28d71a35bb7d6d8c5b1356b185a79569215a2f1680459e89674159ba16632595f964ce59081637558b355f0c569d55434539d9490f50f813ed54e78136984d08d33ba4cd4532e84c9fd32164c6b5317b4c511310d4c2a530724c0252f694bb352e314b6452c544ac5929d74a4e5289749d592614494f523f848e3122b24891521d8485ad2090000011fb447b5d1e68476291cab46f2d1b204674abf2100002bf2100002bf21afc86be3c000021a127eef4000077615cefc00001c33d6e5f9b5336c4edad8b00001a3e466f7d97376442d8ba56249d86dd60a4d7eb15ec9579745df81765a5d35d73e05cd89727d5c80d718a5c46d70395bd696e805b6ad6cd95b029677a587e95aa2550214dec5209942994f4c939a54dc01368f4d87d35ae4d4f934cd4d17534274cfb133b24cd19330b4ca6d31f04c52930a34bfe52ea74b5552c034ad6d2aaf4a56d280749c8d25cc49569247449009238f48c6d223548705214d481951ff047c1d1e1d474c91c7fafc84000000000000000002bf2100000000090f3c0000000000000789a8000075198000000001bf3a00000000000000000000000000065038000063a9c0000615ed81845fe8d7de15f0c17a845e5cc00005dfa977635db7976645d5a974765ce19729b5c6d570d25af5965dd577d00000000000000000013ee84ecdc00004e01000000000136a74d8cd35be4d619354a4d43800004d18933ed4ccf532914c7940000000012e7d0000000004af0d2a654a419281c0000000004956d24e500000000048c3000004887d2130000011fca47b691de9afc840000afc84000000002bf21afc840000af96a4b9d0000214fa7f81800007b171de2900001d265734dc00006ff5db4ea6ba95a66b67d359c0a66435938063a1189fe61f6d85dc60fc9820d60365803c5fc797e865f7c17d675f1397b3c5e8bd79285e09977295c66d6b02589615ab354ef94d4151c6141294f5293a6a4e7c139774e3f538834e02937904dd5937174db6136634d89135ab4d3cd34404ce3932d64c5b130024ba5d2de54b4b52bc24a95d296449fe1277e49a2d261149659251c4909c000048cc9223c4870520ca47f4abf2100002bf2100002bf2100002bf2100002bf21af99c0000000021d2800002068c7d3d1ed7879ab1e076755e5d09470f15bc7a6cbd9aac969c39a3a66755997b064a59902e637c58bcb626b5885461e918666616f18515611f183446084d80e85ff117ea65f639776d5c0c166c357a115711540b149a950db13f5d4f1753bdd4ed793adf4e98139e24e58d39264e39538a34e0a937e84dda936aa4d7c135364d1dd32ff4c61d300f4bd592e974b47d2ba74aab129334a2d527ba49cf126bd498fd254200001244548d1d22c848725fc76000000000788a9d33872b2dbfe16da400000000000000684159b5066285962364f01916663fa00000637118d09631418ba76293988fe61ed58673614e584055f53400005acd5625b00001531a530f545b0505c93e504f7313d474f30d3c3f4eeed3b374ebe13ab34e9bc00004e6b539294e18937a14db80000000001330d0000000004c0092e7d4b3e000004a9b8000000000000000000000000000000000000000000002bf21000000000afc86bf2100002bf21000000000af9da59c70000234f986e4000008206c000000001eb5976cd9d22b719fdbc936e051b3fd6b1cda5c067ef19ce86692197c56553593bc64bc1917d642e58ff763d198ddc631ed8b2362749888961d1d80425e0256d72591255c175524d4d8851b4d427e4fd2d3ec34f8f13db54f4b93ca84f0853be14ee6d3b554eb553a8f4e825393f4e1e537b44dbad355d4cf4132434c60130b74bcb12da04b2612b0c4aa2129804a3ed287749fcd26ea0000125e04935ebf2100000000000000000000002bf21000000000afc84000000002be7e000025e0b000022d01885ec000081885feb57af6de16e75075c8e470f55bf3e6db49af5e6a2d1a59468abd9feb674d19b7b66a699904660b5975865a59950b64e259210642858f3a6376d86395f55171f15a0a4000055e1950205246d44955050540b45009d3f9a4fc393e824f7dd3db44f5ad3d234f2753c554ef293af84e8ad395f4e23936f14d55933bc4cbc932224c2252ef04b7812c474aefd2aae4a899299d0000128040000126f2afc840000000000000000000000000000000000000000000000000000022f9800000000082400000000000000073cd800000000000000000000000000000006902da13467d9800006734c000066c519a4900001971965640000064a6c0000000017fff000000000000000000000000000000000000506b00000000013fff000013ee24fa793e544f82800004f4e400004ef5400004e8d400000000000000000000004cb6000000000000004b3940000000012abb000000000000000000afc840000afc840000afc840000afc840000afc86bf21000000000afc840000afa0661c2000023f138c81e1cbc84f35fd957c621e2547569dcffa72b65c1786e4d9b1dc6b9b1ab3e6a0d9a53d68d6da265682a99fbf67b5d9e04671559ab06645d97876580994856310982ad5d9e96c1058b6d5a7e54aed4b6551abd433850a9542135060540f05017d3fce4fe213f3d4fbc93e674f8713d8c4f2c93bde4ec2d3a324e21d36dd4d4d534644ce3931e74c1052f284b6092cf64af752b504ab0d2a374a476bf21000000000afc84000000002bf21afc840000afc84000000002bf21afa1c00009941c00008d9fc00000000202b47c520000000001d6dc00001c3526ecedb7776cff1b0ac6b5b5ab606a955a87369dcda67769649a3bd687d9a03a67a259ce366d21925f620500000000000000000000000536c948ca00001449951004000050b4d423c50699415e5044140c2500cd3fe54fd413e6e4f6493cb74ef5d3a1d4e19536af0000134fa4cd180000000012ebe000012d0b0000000004ad66bf21000000000afc84000000002bf2100002bf2100002be8a9fe48000000002388d86c220bcc7e45de9d900001dd0c74845c87b70009bc116e1b9b4f86c659af726b971ac656ad6daa556a599a77f69695a3d768855a05f67acd957562b397d5b0000000000000156aa53b6949d9518b94593513e4000050f15432c50a4d4249507e941ab5046540ca500c93f4c4f9b53d8e4f2a93ae94e4a9376c4da4535b04cfd5323b4c4512f5b000012da2000000000afc840000afc840000afc86bf21000000000afc840000000000000afc84000000002bf2100002be8f0000000000000000008553000007c3ac000000001d7cb736e9c4da702edbcee6e549b5ca6ce41b26e6c189af4d00001ad446ad25a95c69df1a5a968f89a226662458d8c5feb173f65a6d9607b55fed500252ba1472c51a3945f15155144b851071438050cd542e550a5141ff506bd4115500ad3f474f9953d7d4eed539ee0000000004d99934a54cb9131b9000012f64000012da4afc840000afc84000000000000000002694495d3e318b87d2609897e0c800007a755dda274c41c9c4715d5c17d6f6e5ba0b6dee5b68b6d1a9b34a6c8b9b12c6bc75ad1d6aca9a94569db5a5a166ecd904e60800000000000000056539512b52fe1482a51e2946ea5192945ab51431446e5108943d050df542e650a5541f85042940234fcf13e504f2053ab34e39d38054dc7535544ce31325d4c25c00004bb46bf2100000000000000000000000000000000000000002be940000000008d4a4000081dd400007dd19e9b000001d3d473c7dcacc71ad1c2b6700c9beeb6f279bb666e8cdb91c6db8db4bb6ca8c00006ba75acae6882995e161ac579fa5bbb1650756fd9537f538694a295260948dd520dd479200001464a0000145a75154944b55118543bf50b2541da503b13ff84f8693c3d4e98c00004e22d36b44d37933a6000013137afc840000afc840000000000000afc840000afc86bf21000000000afc840000afc840000afc86bf21afc86bf21afa5e5b8a9058e24f683e0e065c7f925efee78ea9d8fc75049cf8e72d25c7217120dc32f70329bf866f921bd266eb61b89b6d9b9b4516c909b042694fd98b26243c00000000000005752d54aa53cb14b29529fd49d700001488751f81473951ba54693518f5459e5152144a350ea542b65071540cd4fb9d3d034ec853a344e50937644d621344b4c9c2bf2100000000000002bf2100002bf21afc84000000002bf2100002bf21afc86bf21afc86bf21afc86bf21afa6e6ff89170e29ef87a6614c880ec1f55d7a441e37277941d97975321d1d57415dcda7730f1cad77264dc6ff711fdc2136fee5bd706ecddaf0c68519903e6088975f85aca56153560c55265538b14d7a533254c1852da14ab95282549b65256d49005216947ff51d49464c51539445050d3541504fd553d5e4f1993b684e5d537844d8eabf21000000000000000000afc840000afc840000000000000afc86bf21afa86615f8f8f230c88958a11ef807c1f45f7b8dde89d78d65de4176c40000075a31d50474e0dd22573d7dccaf72854000071471c2bb6d6f5a71b6547586475e62d6e44590255a8f55241503253de94ec3538314d57000014bec00000000052b6c000052749491f52045470a5181544fa50bb540e34fb7400004f3653ad74e362bf21000000000000000000afc84000000002bf2100002bf21afc86bf21afc86bea3991365120907f2298e8595606737fd5df8ea7cba9ed247a625e7b8791d1e2bc78431df85771add96c75a19d3b874405ce5e70035b00d6722d8c965fbe172fa5a0915e2555f595340549fd51bf54401504153e0d4ec5539ac00005369c0000532454bd652aed49a95225d47805156d433b5047940144fc113cecafc840000afc840000afc840000afc840000afc86bf21000000000afc840000afc86bf2100002bf21afc86bf21afc86bf21afc86bf21afa9a7f8899b9245518b5221a48847d60a8280e71fd057e3b5f6de7ccb9f13e7bd65eda17a89de6cd78e49e073775b9da8372aedb942690959303611f177c05b12d61c456c8d56555562d54c254fe55332549ad51a55451950df541e54fbc53d594e93535ad4c4c52cbd4a0b51f39459650d89424d504c6bf21afaa6813c958023a50894e61c21850320c9b81622012600001fb057e3d5f6f07d475f16c7b77dea7300001e3f7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c8152d59490e51b25448900002bf21000000000000000000afc840000afc84000000002bf21000000000afc86bf21afc86bf21afaae69339213230a189a8e1dd68572a0e2e825f2072280bc200bd7fa5dfca77e2edf4f87c56800007aa04000075761c2c36afc000000000000005c204000000000000056278000000000000000000000000000000054d440000000000000000014ef55372d4c9b5291947f5516aabf2100002bf2100000000000002bf21afc84000000000000000002bf21afc840000afc840000afc86bf21afc86bf21afc86bf21afc86bf21afab66b4392be63e678ce9a2a04884361b96863721406846060f0c8335608608107a00097f07df85c7d2f5e17773271b3f2681198fcf6061574c65a49161db5725d5bba000015a03564a400000000000000000156300000154f30000152dc54691506d53cc14cc252966bf2100002bf21afc86beb19b47a5b779358e414d8d9822fd58b26a26e988fde211b87a2a19678521a0fe000002073080c79edb075b69bc3100000000000001791c000016546000015ede00000000000000000000000000000001591700000000000001559e5516553165472d4f43afc840000afc840000000000000afc840000afc86bf21000000000afc840000afc84000000002bf21afc86bf21afc840000afc86bf21afc840000afc86bf21afc86beb3a159e6eca977624f9291d5a43578f19800008d5b2325f8b142269c884e8000085d1612a57ea91e18d712d5ae3066e698ba35f60d70b75a2f562fd58831611d580b80000000000000000015c7f00000000056ab40000561a0000055715546dafc84000000000000000000000000002bf2100000000000000000000002bf21afc86bf2100002bf21afc86bf21afc86beb3a1aea701697b12552d9426248bb912fe40ee8f62e36dd8c2822ac5894fe200486c36018879cb1c9236c7599eac6390d7fc65caad6a835928d63ad58ae161c558348000057bc15e7e578055d85000015c260000159d5561ed5724afc86beb3a1d0a704d9928a5f3895866518c934ea496b907e63b178d2ba2eac8a41223ab821f5ecca73620000000000000000000000000000000059514000000000000000000000000000000057bf40000000000000000000000afc86bf21afc86bf21afade87089dd4a707e995aa600996c06569e938a246728fd6238bf8ca562cc983eddf28f7480db917693119375610f400005b800000059b8000005938c0000000000000000000000581e0000000000000057286bf2100000000000000000000002bf2100000000000002bf2100002bf2100002bf2100002bf21afc86bf21afade91e7a1e2678809c6ae6b77998b65c3694d5e4b4f90fca3d218db1e17767e2a9d6b400000000000000000000000000000001688900000000000000000000000000000000000000000000057e3ebf21afc86bf21afc86beb7a7a7688929ff8e78589c86666a8972f253e792f9a448f8f7121cc300001d9d96fdc9aa1365fdd881b5e76400005aab169a3000016794000000000000000000000000000000000000afc86bf21afae69330a22ea80129e4626c9c987fa58a79410e489c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bf21000000000afc840000afc86bf21afc86bf21afc86bf21afc86beb7a7b8a91a8a213678e89b24a620f9633250789237a24f180c3dde9670d0c000066a9d8a685ef4d72ce5b1516b460000000005a0880000000000000000016483afc86bf21afc86beb8a7be692a8a024a72e999e4e5dbc953e24d0789fae055078119c49e6b97d9b9b62ce17c865cdc16cea5af6800005a6f40000000000000000000000afc840000afc840000afc86bf21afc86bf21afae6a050a254279d59b5da62ef966b0000000000000000000000000000000000000000000000000000000000000000000000000000000002bf21afc86bf21afaea92e4a0396734d9a00e5e36955ee2dd2826ede391000000000000000000000000000000016cf700000000000000000000002bf21000000000000000000afc840000afc86bf21afc86bf21afaea931fa04da73ad9a1be5eac0000000000000000000000000000000000000000000000000000000000000005a71abf2100002bf2100002bf2100002bf21afc86bf21afc86bf21afaee9357a0612740a9a3623a6c84ba9ea4f000000000000018ff9000000000000016f3700000000000002bf2100002bf21000000000000000000000000000afc84000000002bf2100002bf21afc840000afc840000afc84000000002bf2100002bf2100002bf21afc840000afc86bf21000000000afc84000000000000000000000000002bf21afc86bebca4e3a81cf9d196413385ed1edc573d61b73a68c499195607ed785c5c5e5705a5bcf16e1fafc84000000002bf2100002bf21afc86bebba4f0e82199217e1ca37c52dd21c6e601a4fa64cd1835d5e67000005c5f9705cafc840000afc84000000000000000000000000002bf21000000000000000000afc86bf2100002bf21000000000000000000afc840000afc84000000002bf2100002bf21afc840000afc86bf21afc840000afc84000000002bf21afc86bf21afc86bf21afaee93f69400a21bb7d385d4eb6ef2da6e66535984c35eb7973cb5ca8ebf2100002bf21afaf6583889c05f88a75f0dbe1d6a35d967b618a97c225d3dabf21000000000afc84000000000000000000000000002bf21000000000000000000000000000afc84000000002bf2100000000000002bf21000000000000000000000000000afc840000afc86bf21afc86bf21afb024bcc8410de9c373281b4e4682998ed060fa2bf21000000000000000000afc86bf2100000000000000000000000000000000000000002bf2100002bf21afc86bf21afc86bf21afb0a36d5813d9e1df718e9af1c66c06bf2100002bf21000000000000000000000000000afc84000000000000000002bf21afc840000afc84000000000000000002bf2100002bf2100002bf21afc840000afc86bf2100002bf21afc84000000000000000000000000002bf21afc86bf21afc86bf21afc86bf21afc86bec38e6ee07bb78fc1c754afc84000000000000000000000000000000000002bf21000000000000000000000000000000000000000000000000000000000000000000000000afc84000000002bf21000000000000000000000000000000000000000000000000000000afc86bf21afc840000afc86bf21afc86bec68ec7a08a2afc86bf21afc84000000002bf21afc86bf21afb1abf21afc86bf21000000000afc86bf21afc86bf21000000000000000000000000000000000000afc84000000000000000000000000000000000000000000000000000000000000000000000002bf21000000000afc84000000000000000000000000000000000000000000000000000002bf21afc86bf2100002bf21afc86bf21afc86bf21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afc86bf21afc840000afc84000000000000000000000000000000000000000000000000000002bf21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afc84000000000000000002bf21000000000000000000000000000000000000000000000000000000000000000afc84000000000000000000000000000000000002bf21
def cutBase : ℕ := 0x1b000001dd000001cb01e4000001df001a0019001901df0000001a01de00000018000000000000011a012801e101e100ab00a900a8018200000171017000480000004601bf00440043007801d000000020018501ed012301cd00ea01ea00b3000a01ee01e4020f0001000000000135002a000000310000010c0029000001f800770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f002f01900000011700fb00000226000000fc01f6000000da000000f301c9000000d2011d000000d6000000a400000000001c0000006f0000022d000000cf0088004b0000007b01fd016000740172005101ce0220018b0012021f01ee000002210218000e00fc01d6017c0216021f01a4005d017d002f016c000801d80015015a01c50000016401a9000001d901c4022100d201cb01790179008a004501740020000001cd0008000e00d9000e000e013301940131002101310239000b015d01fe004300510227015202370033017b0019013800c4017801b9023d000000000176006c0000023f0033004c02800060008a0241011600160081013d013a01ee012601e80139000000a1000d00f7000e003100040002002f000000030003000000020000000001150000000000000000000100000006000000af
def cuts : ℕ := 0x900000f60000f3f6f200c5c4f5f1f0f0ccd8edec00f4e9e9e2f4e1e1e1e0ec97f3ce96decdc6bfcabdc9c6c983c6b8819a805b29c5c5282776787600d2d1cedbcd750074ccd8cb7473d5737370716e956d697200936f6f676766475c7f4c68445a67427b57865679553a33764600383130302d2b2a2a25252424df73de3adcdcdc6fd374904d8ed0cfcfce7961ddbfdcbbdbdbda6b68b66c65b59b74746a69693a3e613d5c60865f860059599a5857626955005e527359505e5c5e565c5a5459532e4d288a5d4b2d6a212020866077e51f1e1e8be2655c1d5b1c1c59727455e466497f39d263867ccfc0cdcd33714ecc68776b3131767666697e656f6464636c5cba67794544445b5886645663555447536152c1515050bb3f63864e4e5c345b5a4ecd5fcc365e5dcbca36363634993432c14c32328c8b30862f2e2d43c1dc4040463f3e34866f40e6e898d4813b94e1d1e039e0cddfdfdedd3786cb8f7536c948c948c8474645454443434241357186353434916b2e25292124b99c222121895e209220201fd9671c1bd8d76621d5d4d47ed3d3d24c2e581e1d1e1d1a2827902625242423235d5d508d305b165b8ab71388578710dc4c0edb9049d9d948d8d8d7d6d6d5d5fbd4c1f2f81a1af21817351781f1c1efefeeeeedebeae9e8e8e7e7e6343434e67d3333d87ae686e682d0d3bdc7c677d1bfbebebcc6ba9c73cbc5521dcac950c98686c85bc8c7c7c7c72cc586c41e11647d757cc4c3c3c2c21c86081b1b1a1a192e582c05297228272625252a27264c24245a2222622132218584544c30472f6e2d2c42414f4f5e3d3d3c3c47603b294943422726383e713d563c3c44545c40516b2a293a4f284f38374e4e4d4d374f37604e53445138422f372d4f2a5c294a4d494d4d48474b4a35353535351840173f161615152e142b002727002528232323222232001b003121302f2f2e2d2b2b001a18191817161812000f1718161411141413091110080c00000c000b050009000000000000000000000000
end Dimer

namespace Dimer

private def jointFirst : ℕ := 0xfd1932d7d4930044db940064d1520024e3160074d2930034d7940054d0b10014eb160005d3930044d9940064d0f10024df150074d1d20034d594005441870014f1174096d4130044da940064d1120024e1150074d2130034d6940054d0910014e7160005d3130044d8940064d0d10024dd150074d1920034d513005440c70014f5180097d4530044db140064d1320024e2150074d2530034d7140054d0a10014e9160005d3530044d9140064d0e10024de150074d1b20034d553005441070014ed174096d3d30044da140064d1010024e0150074d1f20034d6140054d0810014e5160005d2d30044d8140064d0c10024dc150074d1720034d4d3005440a70014
private def jointSecond : ℕ := 0xd049282977d9c048a9b90f0943d99bd8bad91d7962c9ad189739cd48378989e8c4c922096be9b5789ed907793e999778b3b913094a59a5b886b9c5882f2985a8ca0926697329ba68a3390c6940499ac8b6d918194d89a6d88ab9c9b8324986e8c1c91f8967a9b2f89b4903493a798bc8af0910094709a40881f9c2e82d897db8cdc9270976a9bc48a4e90e4942599b58b9c91b794f09aad88e49cc4834498828c2f9203969a9b4589d0904793cf98fc8b2e910d947a9a5388429c3b82e697eb8c6a924796ed9b7a8a1c908493fd999a8b52914994b89a6b889a9c80830098668bd191ed96429b0489869020938698ae8ac090f6944f99e087ed9c2582a397c28cf8927897739bea8a7090ec943099ba8baa91cb94fc9acd89479ccb8347989d8c33921296b29b4689dd906993e699678b379120949b9a5888559c4f82ec98338c709257971a9b9b8a249098940099a78b5d916794cd9a6c889c9c938314986d8bec91f396629b1f899e9027938a98ba8ad890f9945e9a2a87f69c2c82c297d38cb0926d97639bac8a3d90d8942299b38b9791a694e49a9d88d19c9c8330987a8c239200967d9b3e89bc904093c498de8b1b910294749a4a883b9c3582de97dd8c51923096e69b5a8a00907f93f599858b42914094ae9a5d887c9c7482fa985d8bcd91e8963c9ae4897d9cf4838398ad8aab90f3944199db87a39c1f828b97bd8d009281977b9c048a9a90ef943799bd8bab91d695679ad1895e9cd48349989e8c36921c96ba9b5789eb907093e799778b3a9126949d9a5b885b9c5882ef985a8c92925d971e9ba68a2f90b8940199ac8b6a917894d29a6d88a29c9b8317986e8bf091f596739b2f89a29030938b98bc8aec90fe94619a4088069c2e82c497db8cce926f97669bc48a4490df942499b58b9a91a794ec9aad88d69cc4834398828c2d9201967e9b4589c0904493c598fc8b2c910394769a53883d9c3b82e197eb8c64924096ec9b7a8a06908393f6999a8b50914494b49a6b88849c8082fb98668bd091eb963e9b04897e9017938598ae8aac90f4944299e087af9c2582a197c28cea9271976f9bea8a6a90e6942999ba8b9d91c294f29acd88fa9ccb8346989d8c30920596ae9b4689d3905893e399678b32911694969a5888539c4f82eb98338c6c924f97069b9b8a1f908593fe99a78b5b916094bb9a6c889b9c938304986d8be491f1965c9b1f89929026938998ba8ac490f894579a2a87f29c2c82c197d38cac9269975f9bac8a3b90d7941f99b38b92918594e19a9d88cd9c9c8327987a8c1e91fd967b9b3e89bb903c93c198de8b00910194729a4a88239c3582d997dd8c4d922c96db9b5a89fe907b93ef99858b3d913494ab9a5d88729c7482f9985d8bc091e6963a9ae4897b9cf4838098ad8a9c90f1944099db879f9c1f828997bd87bc81c4833b802c849580d6824b8bcf76bb814782bc8c8473f1808082158b6e777a817d82dc8ca1742f80c182378b7c74d080fc827a8c267398806781f28b5c77aa818382f08ce4745580ca82428b82765e813782978c3c73d7807581fb8b6376fa816982d58c9773fb80ae82238b7274a980ed826b8c007360804581d88acf77b381bf8312801e847180cf82468bbc76a7813f82a68c4173df807a82028b667701816f82da8c9a741380bb82278b7674b280f582728c18736f806081ea8b437786817f82e48cab743680c4823f8b8174d9811c82938c2773cb806e81f68b6276dd815682c08c9673f38086821f8b6f749e80e182608be07340803f81c68abc77bb81c1831e8029848e80d482498bcf76b3814282bb8c8473ed807e82138b6e773e817b82db8ca1741e80bf82368b7c74c080fa82798c267376806681ee8b5c77a2818082e98ce4744b80c582418b8274da812782958c3c73d6806f81f98b6376e2816682cf8c9773f8809782228b7274a480e382628c007358804381ca8acf77b281a982f88016846d80ce82458bbc7686813c829d8c4173d8807981fc8b6676fc816e82d78c9a740380b782258b7674ad80f2826c8c187367804681e58b43777e817e82e28cab743480c3823c8b8174d180fd827e8c2773a9806b81f48b6276bd814b82be8c9673f2808182178b6f749880de82588be0733f803b81c58abc7ab6743578f173777a0173c276ef72d17a4573ee7827733c79c7739f74b072b67a8073fa7876736979e773b774cc72ca7a3073dd779e72ea79837381745672a47a97740278b6737079f273bb765a72cd7a3c73e177ae732979c57384746a72b17a4c73f4783e736579d773af74bc72b97a1e73d5774772d67906737d7450729b7aa6742c78cf737579fb73bf76d772ce7a3f73e477e2733479c6739774a272b47a5673f97862736679df73b674ca72ba7a2773db775e72e0797f737e7453729e7a8473fc78b2736e79ef73b8764772cb7a3773de77a7732679877382746272a87a4773f07837734579d273a674b172b87a0273ce76fe72d378f6737b743a7299727b70c271bd7cbc6211705b71587c5b6255707c71847c9e61dd702270e27c3d626170a771af7ca661e4704271437c536235707171777c9561ce7ccf60da7c32626e70b671b97cb161f0705671467c5562537073717a7c9d61d57cd060dc7c3a625b7082719f7ca261e2703e712c7c426221706371707c6b61c37ccd60cc7c1a627670be71bb7cbc61fa705771577c5b62547076717c7c9e61db701f70e07c3d625e709671a87ca661e3704171417c536233706a71767c9561cd7ccf60d37c32626a70af71b87cb161ec704b71457c556250707271797c9d61d37cd060db7c3a6259707d718f7ca261df7036711e7c42621e705f71657c6b61be7ccd60cb7c1a6bf16ad06b7b6a636baf6a816afc6a076bda6aa36b5f6a3a6b9f6a766ae169fd6be16aae6b756a466ba36a7b6aee6a036bba6a9f6b476a226b856a6f6adb69f56beb6aba6b776a576bae6a7c6af16a056bd36aa26b5e6a2e6b9e6a726ae069f76bdb6aa56b736a436ba26a7a6aeb69ff6bb66a9e6b3f6a186b7e6a6e6ad369f369e567ba68c266b769b066fd685e65c769c2677768a3660568e666df6843648d69e2678568be667768f266f5684764a069be675a689765f768e166c567c6645c69e3679a68c16685690166fb6857658769bf6767689f660368e266c7683f646c69c3678368bb666768eb66e56845649969b76705687e65e768c666bf67be64596454637a63d363416415635f63b362cc642b636d63c0632c63e26350639662ae6439637463cd633763ea635763a562b0641b636463bd62d463d9634b638e62a2644e637963d0633e63ec635b63ae62b26421636b63be631363e0634f638f62ab642e637363ca633663e5635663a362af641a636363b962d263d46342637c62a0629c61ba622f616a624e617561da613b628d61a362046155623d617161d1612f629661ae621b615f6243617361d46139625a619661de613e623a616c61c06123629861b6621d6164624a617461d9613a628a619861e0614f623b616d61d06125628f61a5621a615e623e617261d261366256618e61dc613d6239616b61bc612261156033609f6cd150ba6cee50616cae50d1601a60746cc250a66ce0504f6ca350d56025608f6cc650b36ce150536cad50c06cf1506c6cb650a46cdb50396c875113602f609b6cd150b46cee505e6cae50d06013606d6cc250a56ce0503a6ca350d26023608e6cc650ab6ce150506cad50bd6cf150656cb650a36cdb50376c875c865c505c6d5bfc5c765c375c5c5bed5c7a5c435c615bef5c6f5c065c575bd55c7c5c465c635bfa5c715c225c5a5bd65c775c3e5c605bee5c6e5c015c565bc15bbb5ada5b675a875b875abb5afb5a735bb35ad55b065a7d5b7f5aaf5aef5a5f5bb55ad65b655a825b865ab35afa5a655ba55ac15b015a775b7d5aa75aed5a5c5a4258af590258635a1a587b58db57ef5a2c588658f757fb59b2587358d357c75a3e58a558fe58015a10587558d557d75a26588158ef57f35903586f58b357c557c354ac56e753dc5703544d568353ba5787549456c353d256f75432560753b457b754aa56e353da56ff544a567f53b5577f5490568753d156f3542a55ff53ab53a45325536a52945393531a534a524d539e5322535d5290537152ad5333523253a15323535e5291537252d0533d524c539b531f5355528e536c52a9532f5231522e519e51b3515c51e1516351a451505229519b51ad515451b5516151a1514a522b519d51b2515b51cc516251a2514e5219518d51ab515351b4515d51a051355133509e50bc503d50e5505950b050215129506450b2502e50d9505450a15d06412e509350b9503250dd505550aa501b511f506250b1502b50cd504e50a05d064d034cf54cfb4ce74d014cef4cf74ce54d024cf24cfa4ce64cfc4ceb4cf64cdf4cd74cbb4cc34cb24cd34cb74cbf4ca74cd54cba4cc14caf4cc74cb34cbe4ca54c9f4c734c7f4c454c834c5d4c7b4c104c854c724c7e4c3f4c824c474c754bfb4bf74bdd4bf24bc24bf54bc74be34bb24bf64bd74be74bbd4bf34bc64bdf4ba74b834af34afd4ae34b034ae74af64add4b074af24af74adf4b024ae64af54ad74ac74a854abd4a754ac34a7f4ab54a664ac64a834ab74a674abe4a7e4ab24a604a5a48f3490548d74a3248e348fb48b54a5048ed48ff48c7490748df48f548a74887485f487d47e7488347fd486747e348854803487747e5487f47f5486547df47bf4419448c43b1449c43bc444c43ad470743cc445a43b0449143b2443143a243a0434e4362432e4394433a4354432a439d434c4361432b439043394353431b431541b142524195428c41aa4248419342ac41b0425141944288419942184190415a411b412b40a2414d40ad412140904159411a412a4099413240ac411d405d405c4cff3d073cfd304a4cfe3d053cf3305a4cff3d073cfd302a4cfe3d053cf33ced3cda3ce23cd23ce33cd63cdd3cc53cbd3c673c813c653cb53c663c7d3c5f3c523c023c053bfd3c073bff3c033be63be53bb73bbf3aff3bc33b053bbe3ae53ad23a863ac238e73ac538fd3abf38e538dd38bd38c3380738c538b738bf380537ff3452349a341d37f734513492341133ac338d3399335c33aa338c33953359334d33193332329a3335331133213292322d32093210319c322831ac320c319a3192314c31523119318c31313151311130b53094309c3091309d3092309a308d308c304c3051303130523035304d301930153c5e2c622c1220113c5e2c622c122bfe2bd22bde2bc52afe2a622ae22a5e2a52239c2a122391235a235123522331231d222a22aa21912188212d21482128211820882095204820282cde101d2cde1be21ade14881448142d1428139a1392120a1110110c110a1109102d10181010100c100a1

/-- The low four bits give a length. The high bits hold a symbol or a subtable offset. -/
private def jointPrefix (data : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight jointFirst (Nat.shiftLeft (Nat.land data 127) 4)) 65535

private def jointSuffix (data e : ℕ) : ℕ :=
  let start := Nat.shiftLeft (Nat.sub (Nat.shiftRight e 4) 3336) 1
  let mask := Nat.sub (Nat.shiftLeft 1 (Nat.land e 15)) 1
  let pos := Nat.add start (Nat.land (Nat.shiftRight data 7) mask)
  Nat.land (Nat.shiftRight jointSecond (Nat.shiftLeft pos 4)) 65535

/-- Ranks 0 through 7 split. Add 8 to a joint code or 1288 to an ordinary cycle mask. -/
def jointSymbol (data : ℕ) : ℕ :=
  let e := jointPrefix data
  Nat.shiftRight (bif Nat.ble 53376 e then jointSuffix data e else e) 4

/-- Remove one whole token, including the first 7 bits for a subtable entry. -/
def jointRest (data : ℕ) : ℕ :=
  let e := jointPrefix data
  bif Nat.ble 53376 e then
    Nat.shiftRight data (Nat.add 7 (Nat.land (jointSuffix data e) 15))
  else Nat.shiftRight data (Nat.land e 15)

end Dimer

namespace Dimer

/-- Each entry occupies 18 bits, starting with the least significant entry. -/
def cell (data i : ℕ) : ℕ := (data >>> (18*i)) &&& 262143

/-- Triangular storage with a separately checked offset and unused entries set to zero.
Correctness follows from testing every decoded pair including the zero entries. -/
def gapCell (g i j : ℕ) : ℕ :=
  let u := Nat.sub i (Nat.sub i j)
  let v := Nat.add i (Nat.sub j i)
  let base := Nat.land (Nat.shiftRight angleBase (Nat.mul 24 v)) 16777215
  bif Nat.ble (Nat.land base 255) u then
    Nat.land (Nat.shiftRight g (Nat.mul 18 (Nat.sub (Nat.shiftRight base 8) u))) 262143
  else 0

/-- Take the weakest of the four certified angular bounds. -/
def rect (g : ℕ) (lo hi s r : ℕ) : ℕ :=
  min (min (gapCell g lo s) (gapCell g lo r))
      (min (gapCell g hi s) (gapCell g hi r))

def GridOK (p g : ℕ) : Prop :=
  (∀ i, i < 256 → cell p i ≤ 120000) ∧
  (∀ i j, i < 256 → j < 256 → test false (cell p i) (cell p j) (gapCell g i j) = true)

lemma grid_intro (p g : ℕ)
    (h : (List.range 256).all (fun i => decide (cell p i ≤ 120000) &&
      (List.range 256).all (fun j => test false (cell p i) (cell p j) (gapCell g i j))) = true) :
    GridOK p g := by
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_iff] at h
  exact ⟨fun i hi => (h i hi).1, fun i j hi hj => (h i hi).2 j hj⟩

/-- The feasible corner need not furnish the smallest gap. Its own certified
bound suffices because the rectangle uses the minimum. -/
theorem rect_spec {p g : ℕ} (ok : GridOK p g) (l h s r : ℕ) (t u v : ℝ)
    (il : l < 256) (ih : h < 256) (is' : s < 256) (ir : r < 256)
    (xt : (cell p l : ℝ) ≤ 1000*t ∧ 1000*t ≤ cell p h)
    (xu : (cell p s : ℝ) ≤ 1000*u ∧ 1000*u ≤ cell p r)
    (hv : 0 ≤ v ∧ v ≤ 360) (sep : Sep false t u v) :
    (rect g l h s r : ℝ) ≤ 1000*v ∧ 1000*v ≤ 360000 - rect g l h s r := by
  have eq (i) : (cell p i : ℝ) ≤ 1000 * (cell p i / 1000 : ℝ) ∧
      1000 * (cell p i / 1000 : ℝ) ≤ cell p i := by constructor <;> linarith
  have corner (i j : ℕ) (hi : i < 256) (hj : j < 256)
      (hs : Sep false (cell p i / 1000) (cell p j / 1000) v)
      (hw : rect g l h s r ≤ gapCell g i j) :
      (rect g l h s r : ℝ) ≤ 1000*v ∧ 1000*v ≤ 360000 - rect g l h s r := by
    have hc := ok.2 i j hi hj
    have hg := test_spec false _ _ _ _ _ _ _ v (ok.1 i hi) (ok.1 j hj)
      (eq i) (eq j) hv hs hc hc hc hc
    have hle : (rect g l h s r : ℝ) ≤ gapCell g i j := by exact_mod_cast hw
    exact ⟨hle.trans hg.1, hg.2.trans (sub_le_sub_left hle _)⟩
  have cap (i) (hi : i < 256) : (cell p i : ℝ) / 1000 ≤ 120 := by
    linarith [show (cell p i : ℝ) ≤ 120000 by exact_mod_cast ok.1 i hi]
  have a : (cell p l : ℝ) / 1000 ≤ t ∧ t ≤ cell p h / 1000 := by
    constructor <;> linarith [xt.1, xt.2]
  have b : (cell p s : ℝ) / 1000 ≤ u ∧ u ≤ cell p r / 1000 := by
    constructor <;> linarith [xu.1, xu.2]
  rcases sep_corner false _ _ _ _ t u (by positivity) (cap h ih) (by positivity) (cap r ir)
    a b v sep with h₁ | h₂ | h₃ | h₄
  · apply corner l s il is' h₁
    exact (min_le_left _ _).trans (min_le_left _ _)
  · apply corner l r il ir h₂
    exact (min_le_left _ _).trans (min_le_right _ _)
  · apply corner h s ih is' h₃
    exact (min_le_right _ _).trans (min_le_left _ _)
  · apply corner h r ih ir h₄
    exact (min_le_right _ _).trans (min_le_right _ _)

end Dimer

namespace Dimer

abbrev Box11 := ℕ → ℕ × ℕ

def anchored (a b i : ℕ) : Bool := i == 0 || i == a+1 || i == a+b+2

def initial (a b : ℕ) : Box11 := fun i => (if anchored a b i then 255 else 0, 255)

/-- Truncated subtraction computes minimum and maximum using kernel primitives. -/
def fastMin (x y : ℕ) : ℕ := Nat.sub x (Nat.sub x y)

def fastMax (x y : ℕ) : ℕ := Nat.add (Nat.sub x y) y

lemma fastMin_eq (x y : ℕ) : fastMin x y = min x y := Nat.sub_sub_eq_min x y

lemma fastMax_eq (x y : ℕ) : fastMax x y = max x y := Nat.sub_add_eq_max x y

def leftBox (x : Box11) (i m : ℕ) : Box11 := fun j =>
  bif Nat.beq i j then ((x j).1, m) else (fastMax (x j).1 (100-m), (x j).2)

def rightBox (a b : ℕ) (x : Box11) (i m : ℕ) : Box11 := fun j =>
  bif Nat.beq i j then (m, (x j).2)
  else bif anchored a b j then x j else ((x j).1, fastMin (x j).2 (436-m))

def Meets (p : ℕ) (x : Box11) (t : Fin 11 → ℝ) : Prop :=
  ∀ j : Fin 11, (x j.val).1 < 256 ∧ (x j.val).2 < 256 ∧
    (cell p (x j.val).1 : ℝ) ≤ 1000*t j ∧ 1000*t j ≤ cell p (x j.val).2

def SymGrid (p : ℕ) : Prop :=
  cell p 0 = 0 ∧ cell p 255 = 120000 ∧
  (∀ m, m ≤ 100 → cell p (100-m) + cell p m = 60000) ∧
  (∀ m, 181 ≤ m → m < 256 → cell p (436-m) + cell p m = 194600)

def Capped (a b : ℕ) (t : Fin 11 → ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬mark a b i.val → ¬mark a b j.val → t i + t j ≤ (973 / 5)

end Dimer

namespace Dimer

/-- Even at opposite azimuths two sites cannot be separated by more than the
sum of their colatitudes. -/
private lemma polar_sum {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (sep : Sep false x y v) : 60 ≤ x + y := by
  by_contra! hsum
  have hc : Real.cos (rad (x+y)) ≤ 1/2 := by
    rw [show rad (x+y) = rad x + rad y by unfold rad; ring, Real.cos_add]
    simp only [Sep, Bool.false_eq_true, if_false] at sep
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (rad v))
      (mul_nonneg (sin_rad_nonneg ⟨hx, by linarith⟩) (sin_rad_nonneg ⟨hy, by linarith⟩))
    linarith only [sep, h]
  have hl : 0 ≤ rad (x+y) := by
    exact div_nonneg (mul_nonneg (add_nonneg hx hy) Real.pi_pos.le) (by norm_num)
  have hu : rad (x+y) < Real.pi / 3 := by
    unfold rad
    linarith only [mul_lt_mul_of_pos_right hsum Real.pi_pos]
  have ht := Real.cos_lt_cos_of_nonneg_of_le_pi hl (by linarith [Real.pi_pos]) hu
  rw [Real.cos_pi_div_three] at ht
  exact ht.not_ge hc

private lemma anchored_mark (a b i : ℕ) : anchored a b i = true ↔ mark a b i := by
  simp [anchored, mark, or_assoc]

theorem meets_initial {p a b : ℕ} {t φ : Fin 11 → ℝ} (symm : SymGrid p)
    (hs : OrderedShell a b t φ) : Meets p (initial a b) t := by
  intro j
  have ht := hs.2.2.2.2.1 j
  unfold initial
  split
  · next h =>
      rw [hs.2.2.2.2.2.1 j ((anchored_mark _ _ _).mp h)]
      norm_num [symm.2.1]
  · norm_num [symm.1, symm.2.1]
    constructor <;> linarith [ht.1, ht.2]

private lemma meets_left {p a b : ℕ} {t φ : Fin 11 → ℝ} {x : Box11}
    (symm : SymGrid p) (hs : OrderedShell a b t φ) (hx : Meets p x t)
    (i : Fin 11) (m : ℕ) (hm : m < 256) (hle : 1000*t i ≤ cell p m) :
    Meets p (leftBox x i.val m) t := by
  intro j
  obtain ⟨hl, hr, hj, hj'⟩ := hx j
  simp only [leftBox, Bool.cond_eq_ite, Nat.beq_eq, fastMax_eq]
  split
  · next h =>
      rw [Fin.ext h] at hle
      exact ⟨hl, hm, hj, hle⟩
  · next h =>
      have hs' : 60 ≤ t i + t j := by
        have ht := hs.2.2.2.2.1
        have hd := hs.2.2.2.2.2.2
        rcases lt_or_gt_of_ne (show i ≠ j from fun he => h (congrArg Fin.val he)) with hij | hji
        · exact polar_sum (ht i).1 (ht j).1 (hd i j hij)
        · rw [add_comm]
          exact polar_sum (ht j).1 (ht i).1 (hd j i hji)
      refine ⟨by omega, hr, ?_, hj'⟩
      rcases max_choice (x j.val).1 (100-m) with he | he
      · rw [he]
        exact hj
      rw [he]
      by_cases h24 : m ≤ 100
      · have hh : (cell p (100-m) : ℝ) + cell p m = 60000 := by
          exact_mod_cast symm.2.2.1 m h24
        linarith only [hs', hle, hh]
      · rw [show 100-m = 0 by omega, symm.1, Nat.cast_zero]
        exact mul_nonneg (by norm_num) (hs.2.2.2.2.1 j).1

private lemma meets_right {p a b : ℕ} {t : Fin 11 → ℝ} {x : Box11}
    (symm : SymGrid p) (cap : Capped a b t) (hx : Meets p x t)
    (i : Fin 11) (m : ℕ) (hc : anchored a b i.val = false) (hm : m < 256)
    (hle : (cell p m : ℝ) ≤ 1000*t i) : Meets p (rightBox a b x i.val m) t := by
  intro j
  obtain ⟨hl, hr, hj, hj'⟩ := hx j
  simp only [rightBox, Bool.cond_eq_ite, Nat.beq_eq, fastMin_eq]
  split
  · next h =>
      rw [Fin.ext h] at hle
      exact ⟨hm, hr, hle, hj'⟩
  · next h =>
      split
      · exact hx j
      · next hmark =>
          refine ⟨hl, (min_le_left _ _).trans_lt hr, hj, ?_⟩
          by_cases h32 : 181 ≤ m
          · rcases min_choice (x j.val).2 (436-m) with he | he
            · rw [he]
              exact hj'
            rw [he]
            have hi : ¬mark a b i.val := mt (anchored_mark _ _ _).mpr (by simp [hc])
            have hc' := cap i j (fun he => h (congrArg Fin.val he)) hi
              (mt (anchored_mark _ _ _).mpr hmark)
            have hh : (cell p (436-m) : ℝ) + cell p m = 194600 := by
              exact_mod_cast symm.2.2.2 m h32 hm
            linarith only [hc', hle, hh]
          · rw [min_eq_left (show (x j.val).2 ≤ 436-m by omega)]
            exact hj'

/-- Split at a grid point and propagate the lower and upper pair-sum constraints
on the two sides. No monotonicity of unused grid entries is required. -/
theorem meets_split {p a b : ℕ} {t φ : Fin 11 → ℝ} {x : Box11}
    (symm : SymGrid p) (hs : OrderedShell a b t φ) (cap : Capped a b t)
    (hx : Meets p x t) (i m : ℕ) (hi : i < 11) (hc : anchored a b i = false)
    (hm : m < 256) :
    Meets p (leftBox x i m) t ∨ Meets p (rightBox a b x i m) t := by
  let k : Fin 11 := ⟨i, hi⟩
  rcases le_total (1000*t k) (cell p m : ℝ) with hlo | hhi
  · exact Or.inl (meets_left symm hs hx k m hm hlo)
  · exact Or.inr (meets_right symm cap hx k m hc hm hhi)

end Dimer

namespace Dimer

def ordinary (a b k : ℕ) :=
  bif Nat.ble (Nat.add k 1) a then Nat.add k 1 else
    bif Nat.ble (Nat.add k 1) (Nat.add a b) then Nat.add k 2 else Nat.add k 3

def gap11 (g : ℕ) (x : Box11) (i j : ℕ) : ℕ :=
  fastMin (fastMin (gapCell g (x i).1 (x j).1) (gapCell g (x i).1 (x j).2))
    (fastMin (gapCell g (x i).2 (x j).1) (gapCell g (x i).2 (x j).2))

def split11 (z : ℕ) (y : ℕ × ℕ) : ℕ :=
  Nat.land (Nat.shiftRight z (Nat.mul 8 (Nat.add (Nat.land (Nat.shiftRight cutBase (Nat.mul 16 y.1)) 65535) y.2))) 255
end Dimer

namespace Dimer

/-- The three-bit index skips exactly the three marked sites. -/
lemma divide11 {p a b : ℕ} {x : Box11} {t φ : Fin 11 → ℝ}
    (symm : SymGrid p) (hs : OrderedShell a b t φ) (cap : Capped a b t) (hx : Meets p x t)
    (k m : ℕ) (hk : k < 8) (hm : m < 256) :
    Meets p (leftBox x (ordinary a b k) m) t ∨
    Meets p (rightBox a b x (ordinary a b k) m) t := by
  apply meets_split symm hs cap hx _ _ _ _ hm
  · simp only [ordinary, Bool.cond_eq_ite, Nat.ble_eq, Nat.add_eq]
    split_ifs <;> omega
  · simp only [anchored, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ordinary,
      Bool.cond_eq_ite, Nat.ble_eq, Nat.add_eq]
    split_ifs <;> omega

/-- Every cycle in a feasible box has weight at most one turn. -/
private lemma weight11_le {p a b g : ℕ} {x : Box11} {t φ : Fin 11 → ℝ}
    (ok : GridOK p g) (hs : OrderedShell a b t φ) (hx : Meets p x t) (mask : ℕ) :
    weight (gap11 g x) mask 11 ≤ 360000 := by
  apply weight_le _ _ _ (fun i => if hi : i < 11 then φ ⟨i, hi⟩ else 0)
  intro i j hij hj
  have hi := hij.trans hj
  rw [dif_pos hi, dif_pos hj]
  let s : Fin 11 := ⟨i, hi⟩
  let r : Fin 11 := ⟨j, hj⟩
  have hsr : s < r := hij
  have hφ := hs.2.2.2.1
  have hv : 0 ≤ φ r - φ s ∧ φ r - φ s ≤ 360 :=
    ⟨sub_nonneg.mpr (hs.2.2.1 hsr.le), by linarith only [(hφ r).2, (hφ s).1]⟩
  simp only [gap11, fastMin_eq]
  exact rect_spec ok _ _ _ _ (t s) (t r) _ (hx s).1 (hx s).2.1 (hx r).1 (hx r).2.1
    (hx s).2.2 (hx r).2.2 hv (hs.2.2.2.2.2.2 s r hsr)
end Dimer

namespace Dimer

abbrev ArcCost := ℕ → ℕ → ℕ → ℕ → ℕ
/-- Depending on the certificate, bisect the first, all or none of the selected intervals just once. -/
def twiceOnly (mode i : ℕ) : Bool :=
  Nat.ble 4 mode || (Nat.beq mode 3 && (Nat.beq i 0 || Nat.beq i 11))

def cellCount (mode i : ℕ) := bif twiceOnly mode i then 2 else 4

def cellMin (mode i : ℕ) (c : ℕ → ℕ) :=
  bif twiceOnly mode i then fastMin (c 0) (c 1) else
  fastMin (fastMin (c 0) (c 1)) (fastMin (c 2) (c 3))

structure ArcState where
  last : ℕ
  total : ℕ → ℕ → ℕ
  path : ℕ → ℕ → ℕ

def extendArc (window : ℕ) (w : ArcCost) (s : ArcState) (k v u : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (bif Nat.ble (Nat.sub k s.last) window then w s.last u (Nat.add k 1) v else 0)
    (fun r acc =>
      let i := Nat.sub k r
      fastMax acc (Nat.add (s.path i u) (w i 0 (Nat.add k 1) v)))
    (fastMin (Nat.sub k s.last) (Nat.add window 1))

def throughArc (mode window : ℕ) (w : ArcCost) (s : ArcState) (k a v : ℕ) : ℕ :=
  bif Nat.beq s.last 0 then extendArc window w s k v a else
  cellMin mode s.last (fun u => Nat.add (s.total a u) (extendArc window w s k v u))

def arcStep (mode window : ℕ) (w : ArcCost) (marking : ℕ → Bool) (k : ℕ) (s : ArcState) : ArcState :=
  bif marking (Nat.add k 1) then
    ⟨Nat.add k 1, throughArc mode window w s k, fun _ _ => 0⟩
  else
    ⟨s.last, s.total, fun i => bif Nat.beq i (Nat.add k 1) then extendArc window w s k 0 else s.path i⟩

def arcRun (mode window : ℕ) (w : ArcCost) (marking : ℕ → Bool) (k : ℕ) : ArcState :=
  Nat.rec (motive := fun _ => ArcState)
    ⟨0, fun _ _ => 0, fun _ _ => 0⟩
    (arcStep mode window w marking) k

def arcBound (mode window : ℕ) (w : ArcCost) (marking : ℕ → Bool) : ℕ :=
  let s := arcRun mode window w marking 10
  cellMin mode 0 (fun a => throughArc mode window w s 10 a a)

end Dimer

namespace Dimer

lemma cellMin_le {mode i : ℕ} (c : ℕ → ℕ) (u : ℕ)
    (hu : u < cellCount mode i) : cellMin mode i c ≤ c u := by
  unfold cellMin
  unfold cellCount at hu
  cases h : twiceOnly mode i <;> simp only [h, cond_false, cond_true, fastMin_eq] at hu ⊢
  · interval_cases u <;> simp
  · interval_cases u <;> simp

def ArcValid (P : ℕ → ℝ) (u : ℕ → ℕ) (k : ℕ) (s : ArcState) : Prop :=
  s.last ≤ k ∧ (s.total (u 0) (u s.last) : ℝ) ≤ P s.last - P 0 ∧
  ∀ i, s.last < i → i ≤ k → u i = 0 ∧ (s.path i (u s.last) : ℝ) ≤ P i - P s.last

theorem extendArc_le {window : ℕ} {P : ℕ → ℝ} {u : ℕ → ℕ} {k : ℕ} {s : ArcState} {w : ArcCost}
    (hw : ∀ i j, i < j → j ≤ 11 → (w i (u i) j (u j) : ℝ) ≤ P j - P i)
    (h : ArcValid P u k s) (hk : k < 11) :
    (extendArc window w s k (u (k+1)) (u s.last) : ℝ) ≤ P (k+1) - P s.last := by
  unfold extendArc
  have hl := h.1
  generalize he : fastMin (Nat.sub k s.last) (Nat.add window 1) = n
  have hn : n ≤ k - s.last := by rw [← he, fastMin_eq]; exact min_le_left _ _
  clear he
  induction n with
  | zero =>
    have ht := hw s.last (k+1) (by omega) hk
    change ((bif Nat.ble (Nat.sub k s.last) window then w s.last (u s.last) (k+1)
      (u (k+1)) else 0 : ℕ) : ℝ) ≤ _
    cases Nat.ble (Nat.sub k s.last) window
    · exact le_trans (Nat.cast_le.mpr (Nat.zero_le _)) ht
    · exact ht
  | succ r ih =>
    let i := k - r
    have h₁ : s.last < i := by unfold i; omega
    have h₂ : i ≤ k := by unfold i; omega
    obtain ⟨hu, hp⟩ := h.2.2 i h₁ h₂
    have hd := hw i (k+1) (by omega) hk
    rw [hu] at hd
    have hprev := ih (by omega)
    simp only [fastMax_eq, Nat.cast_max, Nat.add_eq, Nat.sub_eq, Nat.cast_add, max_le_iff] at hprev ⊢
    exact ⟨hprev, by change (s.path i (u s.last) : ℝ) + w i 0 (k+1) (u (k+1)) ≤ _; linarith⟩

theorem throughArc_le {mode window : ℕ} {P : ℕ → ℝ} {u : ℕ → ℕ} {k : ℕ} {s : ArcState} {w : ArcCost}
    (hw : ∀ i j, i < j → j ≤ 11 → (w i (u i) j (u j) : ℝ) ≤ P j - P i)
    (hu : ∀ j, u j < cellCount mode j) (h : ArcValid P u k s) (hk : k < 11) :
    (throughArc mode window w s k (u 0) (u (k+1)) : ℝ) ≤ P (k+1) - P 0 := by
  unfold throughArc
  by_cases hzero : s.last = 0
  · have hd := extendArc_le (window := window) hw h hk
    rw [hzero] at hd
    simpa only [Bool.cond_eq_ite, Nat.beq_eq, if_pos hzero] using hd
  simp only [Bool.cond_eq_ite, Nat.beq_eq, if_neg hzero]
  refine le_trans (Nat.cast_le.mpr (cellMin_le _ _ (hu s.last))) ?_
  simp only [Nat.add_eq, Nat.cast_add]
  linarith only [h.2.1, extendArc_le (window := window) hw h hk]

lemma arcRun_valid {mode window : ℕ} {P : ℕ → ℝ} {u : ℕ → ℕ} {w : ArcCost} {m : ℕ → Bool}
    (hw : ∀ i j, i < j → j ≤ 11 → (w i (u i) j (u j) : ℝ) ≤ P j - P i)
    (hu : ∀ i, u i < cellCount mode i)
    (hm : ∀ i, i < 11 → i ≠ 0 → m i = false → u i = 0)
    (k : ℕ) (hk : k < 11) : ArcValid P u k (arcRun mode window w m k) := by
  induction k with
  | zero =>
    simp [arcRun, ArcValid]
    intro i hi he; omega
  | succ k ih =>
    let s := arcRun mode window w m k
    have h : ArcValid P u k s := ih (by omega)
    have hl := h.1
    change ArcValid P u (k+1) (arcStep mode window w m k s)
    unfold arcStep
    cases hmark : m (k+1)
    · have hz := hm (k+1) hk (by omega) hmark
      refine ⟨by change s.last ≤ k+1; omega, h.2.1, ?_⟩
      intro i hi hi'
      change u i = 0 ∧ ((bif Nat.beq i (k+1) then extendArc window w s k 0 else s.path i)
        (u s.last) : ℝ) ≤ P i - P s.last
      change s.last < i at hi
      by_cases he : i = k+1
      · subst i
        have hext := extendArc_le (window := window) hw h (by omega)
        rw [hz] at hext
        simpa only [Bool.cond_eq_ite, Nat.beq_eq, if_true] using And.intro hz hext
      · simpa only [Bool.cond_eq_ite, Nat.beq_eq, he, if_false] using h.2.2 i hi (by omega)
    · refine ⟨le_rfl, throughArc_le (window := window) hw hu h (by omega), ?_⟩
      intro i hi hi'
      exact False.elim ((not_lt_of_ge hi') hi)

theorem arcBound_le {mode window : ℕ} {w : ArcCost} {m : ℕ → Bool} {P : ℕ → ℝ} {u : ℕ → ℕ}
    (ht : P 11 - P 0 = 360000) (he : u 11 = u 0) (hu : ∀ i, u i < cellCount mode i)
    (hm : ∀ i, i < 11 → i ≠ 0 → m i = false → u i = 0)
    (hw : ∀ i j, i < j → j ≤ 11 → (w i (u i) j (u j) : ℝ) ≤ P j - P i) :
    arcBound mode window w m ≤ 360000 := by
  have h := throughArc_le (window := window) hw hu (arcRun_valid (window := window) hw hu hm 10 (by decide)) (by decide)
  change (throughArc mode window w (arcRun mode window w m 10) 10 (u 0) (u 11) : ℝ) ≤ P 11 - P 0 at h
  rw [ht, he] at h
  unfold arcBound
  refine le_trans (cellMin_le _ _ (hu 0)) ?_
  exact_mod_cast h

end Dimer

namespace Dimer

def jointMark (mask i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1

def jointHalf (z : ℕ) (r : ℕ × ℕ) (k : ℕ) : ℕ × ℕ :=
  let m := bif Nat.ble (Nat.add r.1 2) r.2 then split11 z r else r.1
  bif Nat.beq k 0 then (r.1,m) else (m,r.2)

/-- Evaluate the index once before looking up its interval. -/
def snapshot (x : Box11) (i : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (x 0) (fun j _ => x j) (Nat.add i 1)

/-- Both copies of the first site use the same subdivision. -/
def jointCell (mode z : ℕ) (x : Box11) (start mask i k : ℕ) : ℕ × ℕ :=
  let r := snapshot x ((start+i)%11)
  bif Nat.beq i 0 || Nat.beq i 11 || jointMark mask i then
    bif twiceOnly mode i then jointHalf z r k else
    jointHalf z (jointHalf z r (Nat.shiftRight k 1)) (Nat.land k 1)
  else r

/-- Reduce a numerical index before reusing a table entry. -/
def atIndex (x : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun i _ => f i) (Nat.add x 1)

lemma atIndex_eq (x : ℕ) (f : ℕ → ℕ) : atIndex x f = f x := rfl

def jointEdge (mode g z : ℕ) (x : Box11) (start mask i u j v : ℕ) : ℕ :=
  atIndex i fun i => atIndex j fun j =>
  bif Nat.beq i 0 && Nat.beq j 11 then 0 else
    let r := jointCell mode z x start mask i u
    let s := jointCell mode z x start mask j v
    atIndex r.1 fun a => atIndex r.2 fun b =>
    atIndex s.1 fun c => atIndex s.2 fun d =>
    fastMin (fastMin (gapCell g a c) (gapCell g a d))
      (fastMin (gapCell g b c) (gapCell g b d))

private def inCell (p : ℕ) (t : ℝ) (r : ℕ × ℕ) : Prop :=
  r.1 < 256 ∧ r.2 < 256 ∧ (cell p r.1 : ℝ) ≤ 1000*t ∧ 1000*t ≤ cell p r.2

private lemma half_cases {p : ℕ} {t : ℝ} {r : ℕ × ℕ} (hr : inCell p t r) (z : ℕ) :
    inCell p t (jointHalf z r 0) ∨ inCell p t (jointHalf z r 1) := by
  let m := bif Nat.ble (Nat.add r.1 2) r.2 then split11 z r else r.1
  have hm : m < 256 := by
    unfold m
    cases Nat.ble (Nat.add r.1 2) r.2
    · exact hr.1
    · exact Nat.lt_succ_of_le Nat.and_le_right
  rcases le_total (1000*t) (cell p m : ℝ) with h|h
  · exact .inl ⟨hr.1, hm, hr.2.2.1, h⟩
  · exact .inr ⟨hm, hr.2.1, h, hr.2.2.2⟩

private def pos11 (s i : ℕ) : Fin 11 := ⟨(s+i)%11, Nat.mod_lt _ (by decide)⟩

private lemma cell_cases {p : ℕ} {x : Box11} {t : Fin 11 → ℝ} (hx : Meets p x t)
    (mode z s mask i : ℕ) : ∃ u : ℕ, u < cellCount mode i ∧ (i < 11 → i ≠ 0 → jointMark mask i = false → u = 0) ∧
      inCell p (t (pos11 s i)) (jointCell mode z x s mask i u) := by
  have h : inCell p (t (pos11 s i)) (snapshot x ((s+i)%11)) := hx (pos11 s i)
  unfold jointCell
  dsimp only
  cases e : (Nat.beq i 0 || Nat.beq i 11 || jointMark mask i)
  · exact ⟨0, by unfold cellCount; cases twiceOnly mode i <;> decide, fun _ _ _ => rfl, h⟩
  · have no (hi : i < 11) (hne : i ≠ 0) (hm : jointMark mask i = false) : False := by
      simp [hm, Nat.beq_eq, hne, hi.ne] at e
    unfold cellCount
    cases twiceOnly mode i
    · rcases half_cases h z with h|h
      · rcases half_cases h z with h|h
        · exact ⟨0, by decide, fun _ _ _ => rfl, h⟩
        · exact ⟨1, by decide, fun a b c => (no a b c).elim, h⟩
      · rcases half_cases h z with h|h
        · exact ⟨2, by decide, fun a b c => (no a b c).elim, h⟩
        · exact ⟨3, by decide, fun a b c => (no a b c).elim, h⟩
    · rcases half_cases h z with h|h
      · exact ⟨0, by decide, fun _ _ _ => rfl, h⟩
      · exact ⟨1, by decide, fun a b c => (no a b c).elim, h⟩

/-- Unwrap the cyclically ordered phases, measured in millidegrees. -/
private noncomputable def jointP (φ : Fin 11 → ℝ) (s i : ℕ) : ℝ :=
  1000 * φ (pos11 s i) + 360000 * (((s+i) / 11 : ℕ) : ℝ)

private lemma joint_arc {p a b g s i j : ℕ} {r q : ℕ × ℕ} {t φ : Fin 11 → ℝ}
    (ok : GridOK p g) (hs : OrderedShell a b t φ)
    (hi : inCell p (t (pos11 s i)) r) (hj : inCell p (t (pos11 s j)) q)
    (h : i < j) (hj' : j ≤ 11) (hne : ¬(i = 0 ∧ j = 11)) :
    (rect g r.1 r.2 q.1 q.2 : ℝ) ≤ jointP φ s j - jointP φ s i := by
  have bound (m n : Fin 11) (hmn : m < n) : 0 ≤ φ n - φ m ∧ φ n - φ m ≤ 360 :=
    ⟨sub_nonneg.mpr (hs.2.2.1 hmn.le),
      by linarith only [(hs.2.2.2.1 m).1, (hs.2.2.2.1 n).2]⟩
  have H {v : ℝ} := rect_spec ok r.1 r.2 q.1 q.2 _ _ v hi.1 hi.2.1 hj.1 hj.2.1 hi.2.2 hj.2.2
  unfold jointP
  by_cases hlt : pos11 s i < pos11 s j
  · have he : (s+j)/11 = (s+i)/11 := by
      simp only [pos11, Fin.mk_lt_mk] at hlt
      omega
    rw [he]
    linarith only [(H (bound _ _ hlt) (hs.2.2.2.2.2.2 _ _ hlt)).1]
  · have hr : pos11 s j < pos11 s i := by
      simp only [pos11, Fin.mk_lt_mk] at hlt ⊢
      omega
    have he : (s+j)/11 = (s+i)/11 + 1 := by
      simp only [pos11, Fin.mk_lt_mk] at hlt
      omega
    have hu := (H (bound _ _ hr) (by
      simpa only [Sep, mul_comm] using hs.2.2.2.2.2.2 _ _ hr)).2
    rw [he, Nat.cast_add, Nat.cast_one]
    linarith only [hu]

theorem joint_input {p a b g : ℕ} {x : Box11} {t φ : Fin 11 → ℝ}
    (ok : GridOK p g) (hs : OrderedShell a b t φ) (hx : Meets p x t)
    (mode z start mask : ℕ) : ∃ (P : ℕ → ℝ) (u : ℕ → ℕ),
      P 11 - P 0 = 360000 ∧ u 11 = u 0 ∧ (∀ i, u i < cellCount mode i) ∧
      (∀ i, i < 11 → i ≠ 0 → jointMark mask i = false → u i = 0) ∧
      (∀ i j : ℕ, i < j → j ≤ 11 →
        (jointEdge mode g z x start mask i (u i) j (u j) : ℝ) ≤ P j - P i) := by
  choose f hf using cell_cases hx mode z start mask
  let u (i : ℕ) := if i = 11 then f 0 else f i
  have turn : jointP φ start 11 - jointP φ start 0 = 360000 := by
    simp only [jointP, pos11, Nat.add_zero, Nat.add_mod_right, Nat.add_div_right _ (by decide : 0 < 11),
      Nat.cast_add, Nat.cast_one]
    ring
  have fit (i) : inCell p (t (pos11 start i)) (jointCell mode z x start mask i (u i)) := by
    by_cases he : i = 11
    · subst i
      simpa [u, pos11, jointCell, twiceOnly, Nat.add_mod_right] using (hf 0).2.2
    · simpa only [u, if_neg he] using (hf i).2.2
  refine ⟨jointP φ start, u, turn, rfl, ?_, ?_, ?_⟩
  · intro i
    unfold u
    split
    · subst i
      simpa [cellCount, twiceOnly] using (hf 0).1
    · exact (hf i).1
  · intro i h hi hm
    simpa only [u, if_neg h.ne] using (hf i).2.1 h hi hm
  intro i j hij hj
  by_cases h : i = 0 ∧ j = 11
  · rcases h with ⟨rfl, rfl⟩
    rw [turn]
    change ((0 : ℕ) : ℝ) ≤ 360000
    norm_num
  · simp only [jointEdge, atIndex_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, if_neg h, fastMin_eq]
    exact joint_arc ok hs (fit i) (fit j) hij hj h

end Dimer

namespace Dimer

/-- Expand the eight private-site bits, then begin at the first selected site. -/
def orientedMask (a b m : ℕ) : ℕ × ℕ :=
  let raw := Nat.rec (motive := fun _ => ℕ) 0 (fun i r =>
    bif jointMark m i then Nat.lor r (Nat.shiftLeft 1 (ordinary a b i)) else r) 8
  let start := Nat.rec (motive := fun _ => ℕ) 0 (fun i r =>
    bif jointMark raw (Nat.sub 10 i) then Nat.sub 10 i else r) 11
  (start, Nat.shiftRight raw start)

def jointWindow (s : ℕ) : ℕ :=
  bif Nat.ble s 263 then 1 else bif Nat.ble s 519 then 2 else bif Nat.ble s 775 then 6 else 2

def fixedGap (g : ℕ) (x : Box11) (i j : ℕ) : ℕ :=
  atIndex (x i).1 fun a => atIndex (x i).2 fun b =>
  atIndex (x j).1 fun c => atIndex (x j).2 fun d =>
  fastMin (fastMin (gapCell g a c) (gapCell g a d))
    (fastMin (gapCell g b c) (gapCell g b d))

def leafBound (a b g z : ℕ) (x : Box11) (s : ℕ) : ℕ :=
  bif Nat.ble 1288 s then weight (fixedGap g x) (Nat.sub s 1288) 11 else
    let q := orientedMask a b (Nat.sub s 8)
    let mode := Nat.shiftRight (Nat.sub s 8) 8
    atIndex q.1 fun start => atIndex q.2 fun mask =>
    arcBound mode (jointWindow s) (jointEdge mode g z x start mask) (jointMark mask)

lemma leafBound_le {p a b g : ℕ} {x : Box11} {t φ : Fin 11 → ℝ}
    (ok : GridOK p g) (hs : OrderedShell a b t φ) (hx : Meets p x t) (z s : ℕ) :
    leafBound a b g z x s ≤ 360000 := by
  unfold leafBound
  cases Nat.ble 1288 s
  · let q := orientedMask a b (Nat.sub s 8)
    let mode := Nat.shiftRight (Nat.sub s 8) 8
    obtain ⟨P, u, ht, he, hu, hm, hw⟩ := joint_input ok hs hx mode z q.1 q.2
    exact arcBound_le (window := jointWindow s) ht he hu hm hw
  · exact weight11_le ok hs hx _

def check11 (a b g z : ℕ) : ℕ → Box11 → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Box11 → ℕ → ℕ) (fun _ _ => 0)
    (fun _ recu x data =>
      let k := jointSymbol data
      let d := jointRest data
      atIndex k fun k => bif Nat.ble 8 k then
        bif Nat.ble 360001 (leafBound a b g z x k) then d else 0
      else
        let i := ordinary a b k
        let m := split11 z (snapshot x i)
        atIndex m fun m =>
        let rest := recu (leftBox x i m) d
        bif Nat.beq rest 0 then 0 else recu (rightBox a b x i m) rest)

lemma check11_sound {p a b g z d fuel : ℕ} {x : Box11} {t φ : Fin 11 → ℝ}
    (ok : GridOK p g) (symm : SymGrid p) (hs : OrderedShell a b t φ) (cap : Capped a b t)
    (hx : Meets p x t) (checked : check11 a b g z fuel x d ≠ 0) : False := by
  induction fuel generalizing x d with
  | zero => exact checked rfl
  | succ fuel ih =>
    let k := jointSymbol d
    let i := ordinary a b k
    let m := split11 z (snapshot x i)
    let rest := check11 a b g z fuel (leftBox x i m) (jointRest d)
    change (bif Nat.ble 8 k then
        bif Nat.ble 360001 (leafBound a b g z x k) then jointRest d else 0
      else bif Nat.beq rest 0 then 0 else
        check11 a b g z fuel (rightBox a b x i m) rest) ≠ 0 at checked
    cases h : Nat.ble 8 k
    · rw [h, cond_false] at checked
      simp only [Bool.cond_eq_ite, Nat.beq_eq] at checked
      have hr : rest ≠ 0 := fun he => checked (if_pos he)
      have hk : k < 8 := by
        apply Nat.lt_of_not_ge
        intro hge
        have ht : Nat.ble 8 k = true := by simpa only [Nat.ble_eq] using hge
        exact Bool.false_ne_true (h.symm.trans ht)
      rcases divide11 symm hs cap hx k _ hk (Nat.lt_succ_of_le Nat.and_le_right) with hl | hr'
      · exact ih hl hr
      · rw [if_neg hr] at checked
        exact ih hr' checked
    · rw [h, cond_true] at checked
      simp only [Bool.cond_eq_ite, Nat.ble_eq,
        if_neg (not_le.mpr (Nat.lt_succ_of_le (leafBound_le ok hs hx z k)))] at checked
      exact checked rfl
end Dimer

namespace Dimer

def Rejects (a b : ℕ) (x : Box11) : Prop :=
  GridOK polar angles → SymGrid polar → ∀ {t φ : Fin 11 → ℝ}, OrderedShell a b t φ → Capped a b t → Meets polar x t → False

/-- One low nibble per step from a block back to its root. The low three
bits select a rank, the high bit selects the second child. -/
def branchBox (a b : ℕ) : ℕ → ℕ → Box11 :=
  Nat.rec (motive := fun _ => ℕ → Box11) (fun _ => initial a b)
    (fun _ go z =>
      let x := go (z >>> 4)
      let i := ordinary a b (z &&& 7)
      let m := split11 cuts (x i)
      bif Nat.ble 8 (z &&& 15) then rightBox a b x i m else leftBox x i m)

/-- The route tag stores a, b and depth below the branch nibbles. -/
def blockBox (p : ℕ) : Box11 :=
  branchBox (p &&& 7) ((p >>> 3) &&& 7) ((p >>> 6) &&& 63) (p >>> 12)

abbrev OK (p d : ℕ) := check11 (p &&& 7) ((p >>> 3) &&& 7) angles cuts 80 (blockBox p) d ≠ 0

lemma leaf {p d : ℕ} (h : OK p d) :
    Rejects (p &&& 7) ((p >>> 3) &&& 7) (blockBox p) := by
  intro grid_valid grid_sym t φ hs hc hx
  exact check11_sound grid_valid grid_sym hs hc hx h

lemma fork {a b : ℕ} {x : Box11} (k : Fin 8)
    (l : Rejects a b (leftBox x (ordinary a b k) (split11 cuts (x (ordinary a b k)))))
    (r : Rejects a b (rightBox a b x (ordinary a b k) (split11 cuts (x (ordinary a b k))))) :
    Rejects a b x := by
  intro grid_valid grid_sym t φ hs hc hx
  exact (divide11 grid_sym hs hc hx k.val _ k.isLt
    (Nat.lt_succ_of_le Nat.and_le_right)).elim (l grid_valid grid_sym hs hc) (r grid_valid grid_sym hs hc)

end Dimer

namespace Dimer

/-- The polar grid has both symmetries used in the split propagation. -/
lemma grid_sym : SymGrid polar := by
  have h : (List.range 256).all (fun m => decide (
      (m ≤ 100 → cell polar (100-m) + cell polar m = 60000) ∧
      (181 ≤ m → cell polar (436-m) + cell polar m = 194600))) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_iff] at h
  exact ⟨by decide +kernel, by decide +kernel, fun m hm => (h m (by omega)).1 hm,
    fun m hm hn => (h m hn).2 hm⟩

/-- Row blocks keep individual kernel checks small. Each test reads the
same 18-bit entry used by the rectangle evaluator. -/
private def gridBlock (k : ℕ) : Bool :=
  (List.range 8).all fun r =>
    let i := 8*k+r
    decide (cell polar i ≤ 120000) && (List.range 256).all fun j =>
      test false (cell polar i) (cell polar j) (gapCell angles i j)

private lemma grid_of_blocks (h : ∀ k < 32, gridBlock k = true) : GridOK polar angles := by
  apply grid_intro
  simp only [gridBlock, List.all_eq_true, List.mem_range] at h ⊢
  intro i hi
  have hr := h (i / 8) (by omega) (i % 8) (by omega)
  rwa [Nat.div_add_mod] at hr

private lemma gridBlock00 : gridBlock 0 = true := by decide +kernel
private lemma gridBlock01 : gridBlock 1 = true := by decide +kernel
private lemma gridBlock02 : gridBlock 2 = true := by decide +kernel
private lemma gridBlock03 : gridBlock 3 = true := by decide +kernel
private lemma gridBlock04 : gridBlock 4 = true := by decide +kernel
private lemma gridBlock05 : gridBlock 5 = true := by decide +kernel
private lemma gridBlock06 : gridBlock 6 = true := by decide +kernel
private lemma gridBlock07 : gridBlock 7 = true := by decide +kernel
private lemma gridBlock08 : gridBlock 8 = true := by decide +kernel
private lemma gridBlock09 : gridBlock 9 = true := by decide +kernel
private lemma gridBlock10 : gridBlock 10 = true := by decide +kernel
private lemma gridBlock11 : gridBlock 11 = true := by decide +kernel
private lemma gridBlock12 : gridBlock 12 = true := by decide +kernel
private lemma gridBlock13 : gridBlock 13 = true := by decide +kernel
private lemma gridBlock14 : gridBlock 14 = true := by decide +kernel
private lemma gridBlock15 : gridBlock 15 = true := by decide +kernel
private lemma gridBlock16 : gridBlock 16 = true := by decide +kernel
private lemma gridBlock17 : gridBlock 17 = true := by decide +kernel
private lemma gridBlock18 : gridBlock 18 = true := by decide +kernel
private lemma gridBlock19 : gridBlock 19 = true := by decide +kernel
private lemma gridBlock20 : gridBlock 20 = true := by decide +kernel
private lemma gridBlock21 : gridBlock 21 = true := by decide +kernel
private lemma gridBlock22 : gridBlock 22 = true := by decide +kernel
private lemma gridBlock23 : gridBlock 23 = true := by decide +kernel
private lemma gridBlock24 : gridBlock 24 = true := by decide +kernel
private lemma gridBlock25 : gridBlock 25 = true := by decide +kernel
private lemma gridBlock26 : gridBlock 26 = true := by decide +kernel
private lemma gridBlock27 : gridBlock 27 = true := by decide +kernel
private lemma gridBlock28 : gridBlock 28 = true := by decide +kernel
private lemma gridBlock29 : gridBlock 29 = true := by decide +kernel
private lemma gridBlock30 : gridBlock 30 = true := by decide +kernel
private lemma gridBlock31 : gridBlock 31 = true := by decide +kernel

/-- Every stored angular bound passes its corner test on the polar grid. -/
lemma grid_valid : GridOK polar angles := by
  apply grid_of_blocks
  intro k hk
  interval_cases k
  · exact gridBlock00
  · exact gridBlock01
  · exact gridBlock02
  · exact gridBlock03
  · exact gridBlock04
  · exact gridBlock05
  · exact gridBlock06
  · exact gridBlock07
  · exact gridBlock08
  · exact gridBlock09
  · exact gridBlock10
  · exact gridBlock11
  · exact gridBlock12
  · exact gridBlock13
  · exact gridBlock14
  · exact gridBlock15
  · exact gridBlock16
  · exact gridBlock17
  · exact gridBlock18
  · exact gridBlock19
  · exact gridBlock20
  · exact gridBlock21
  · exact gridBlock22
  · exact gridBlock23
  · exact gridBlock24
  · exact gridBlock25
  · exact gridBlock26
  · exact gridBlock27
  · exact gridBlock28
  · exact gridBlock29
  · exact gridBlock30
  · exact gridBlock31

end Dimer

namespace Dimer.Order00
lemma t1 : OK 0x0 0x2c2fe1799bf16fb0bf85f71f8bcb8d3128b1045e62f597b47f11798be3d5365a1e1635165bbf2b7d63fdbbf2b7c25f2bd56eb9135175be9eff5be9ef947ec1b33f3aa6a59788bcc5f1eb0645a1e6519be4582e72e75188512269442c48917d8bf65fd1fe45f62f9e7f36476f858d459e2f7e71d7f8bdf9c75f4ed55d6fa4d44d4436f97be66fd8bfc5e36ff73f6be01b460c2b101aa2dfd97bf38dbf1ec8bc09691e816200ebfc5efcf4ed55d529b226d978da8ceb3ba289a355d3994588e6fa0bcbbee6fa0bcbbf92c35d31b26a26a2657b9bcc5f62f737d95fe206e37d0ac806a597ecbd05d95fe212e1258164039bd95ee6f8b7497b24be9a9905f65fcc9792cf399d9aae922a2c957dfbf2afbf7e63f7e6ccfcea9a8adf7e7417957c8c8b851604901c2f11799ba1c240ebe45ef313bbbc88ada23473c73f8a208c47480510dbe5efd8bfc5e13bea623518bfc50b9cb9e0a2788021b10b2f11798be3db8c8ae3cca8b7f85f71dc7995798f62125e89b2fbe78f62305c7be2f3125a248be39e3d88ee7917a1dc754c19124b4409612ee32203606c0ddc6ccd71d578bcca69002c4800e74e73e7477c39d39f6340cb63c2c6a2c097ff35d784bff9aebcdd2f6afd26a26a2457b7be9ce12f457b7be96d036237d3562350bbcf9ff9a2bc5dfa34af27d462c465d784bff99bb3ed55fa44c7cfc5440d03d144d1aae9cca2c4c9780b577f25e02d5df2969ae84d935135170b8574e7c97f0b857527bee5fb021e09b86ac86a3e7017c2c7bff47b394590d1fd1df577e15cbddf4b4df263f82c8764bc0594b4d7426ca8b85b4e8917489bbc6cddad51b3f98d458aaf9b7dbbf097e4bd55f36ffb73ced3cf4d490e6a2b7ff980b01ff9151804872c7f5d7abbf36f437e9ba45bc18b71243955e04098b789e47a120a6de6cf2fb7f6fc48af1f66aa754d45d6fa2bf85aabd45aba992e0a5dd890e4f7dbdf8579b792befa8c6e18376243939c25e137ea6264bca4081ca767590df4d4ec5e75e77b3245146121a8f9ff9849ba98802f85e8f670b39d596f6648a28c2437be8af6f7d2ddc6d3cf4d4dfccddd8eaa8d3179881912bbe46fa768992f0165cd032a25e731662c95ea90322a7688c6e9bace915fb7edfbb1b3374d574e674c45162479bf82e6efc8bc39e39ebd857b7039a8845e2df62f4e71178b7973cdb84dbb9a81cd5b2f3e73eff3effbe7297029775503ba3fa3be4efd7b0af6e0779bf82e52f1af4c195108bb4e89174d1bc23b364d521731a8b3c5e55fc5e12ff17957497a3b0476e6a07353f3ff3c17f1741ff41ff817090097551203875ebaf377e55f9df8b70d0dc480ef178239bf49f6fa0a316e1a1b9c1d9442957e94575dae448ed1dd148b4369665348a54d4d4436fa2bc45fc5e95f92c23d762038bdf6f7e2df2ae3efb1b0536ec40779be5207c5f2b9e40d83551b8051bb9d866ff73f73f6be601b46360005c5c773daf8c1a306e6acee7ee7ed7cc84740900097391abbdf82fe2ed2d386c8b20760b2246117297917812d10a5ca5f7289d9cd122cef7f8bf8be0b895094d91308bb83c8a5ca5d4d9104b44d0f3255d1da9b22a37a3787689a1e64aba3b8f5994d5364526d1bd1bc7acd0ed1343cc6e9aaa2c4737f25fe6ff73cf382f3ba01c82e02f05e5d67425d7403a5df577cddfe37a1bc08dee80708be45f68f9f61011ce04081dc78fbf52ef26a20f7111cf1ce2311520115fee735132bf8588bc8b516062dd00e737c2bc5bd1592b872bba01c62fb17a33df420139c08888a9ba36dcefd4bbf37d73565fae82e72e7136237d78ffeb61828d817381cd4b2fd97c53d5d080d77f6bd3b00be70207b5ff0fbf82af0caeb8b22f9ef9dc623ad006457dcef0fdedff0fdedf3a7e244c19313317f3166ee871012c259bae753b00688ffd3c258fbfba9d80351b222b79901fc47d8322bf6fdfb71006c0dcbb73a9d8015bccf574c5fe03f1a72359566c47ee3cc60c8a23e5cf93074ec01b0377eb9dbe8015bcc496cdeae9aa8b2ddff8bd19c4f380773f73cf38064b49681afd5a24bd25f70e013cf228a310d48bcefccd9ee0738adf7e78a7b3a10002f05b3a00c6d834fe702f52f8033b228a310c820ee770bc45f1ce56d3438481d7c8bf85f66bc008da6c7395b44d0e2145802ebf9df3b700437a1bcada2687101ce6e98b60c8989f95ea8ada2073c73ee8f74593dc792bd515b44d0e2239cd1f11ea3a5dafdafa1b322baa2b68876e00dd2e75118bec5e8ce79c203c5f3ce5cf985cffaf8773c424bd1115f4af29700516a2d25a247b108ad1592b80273e4bd39eed85371905cea4e3cd80304bc8b1dcf3ce001ad79e79d4dc4773b1b006e9cce944a597d34e76cbdf9d9d2e7cc09688b2f974dd44b197425a24f38047b11fce05d9d00677ad48f620f9c8a8ae9bb2e9147b1012c25cba4552e01e2f3165b9c9ef99be62f2e7b8d2e38486b9ff2e72e7b8d118add2bcaddc754d71c45c6443af917f8bdf9f85fa18512344bfb8e22c455ee32264703701fed71d535c799718023be4efdc6011cf1cf7180173973dc60002fdc64571e6321bc95e9ddc64571e64f3b3b74ee3ab8ca8945e896fbbedc6cd71d55c798d1ec406b12e24bc8b1dcf718064b636c6ee366b8eaae3cc68b78b7b8ea9a524a2de2dee366b8ea9983224968971b9d458900e := by decide +kernel
lemma r0 : Rejects 0 0 (initial 0 0) := (leaf t1)
end Dimer.Order00

namespace Dimer.Order01
lemma t1 : OK 0x8 0x2a2fce7397e3bea2fce7ff64197fbc2c6a2cae7fe73d7d73ff39ebeddb574fe935135162bccdf9cf5cf8af337d9b906d46fa6ac46a40fce5ffcf8af40ff4595e5eb462c463d7d73ff3dbb7aea883226397f1508320f451346aba7328b11b9e05bebdb9e05bebda3cd74d1935135170bf9bf39db9f85fcdea4dfdc7f61adf1ade1ab21a8e5f02f85e7bff47b3945918efbebfcdf41fdab7f4acdf3fdc5164373c0b68f35d49b2a2e17f37ef38b3bfb0d1c449bc6a6968c46ab448bb5fcc6a2cd57edbeb9db9f55fb6f0b7f877487786a486afe7817aaf81ff5191402483d7bebf6df5ef09b374bb714491aaf0206bde06ebdea20500c03995b58b66482db79b3ca1de1ddf24578fb3553aa6a2c57f0b88ff88ffa8dba952e00120cdfe6fdb7cbffa8bfa841c5624673d7384bfa988dce040c337f61aa4dc66f3ef384e648a28c24351cbff9c26dd4c4817c2fa3d9c2c616c2d0e648a28c241ebeb9ff9eddff755fec89b39ffd9064546dba8962f31f5f46f87744b576ac8322bb798dcfbcf0ee885cec5d8bbd7550ee8841915bb6e90644febfbfed9af5d55dbcc6e988a2c481e72170378f390b81bfa5f6ba3364d44d4522f8ae3cf22f8aecdfe3cecdffd6fad8e59a6da2c23379d6f1ab1a8dde42f22e6efbeffc3daf3b394c58c06fc57f9fff9ff293365d6f198b079c85fa5f6ba33654522f8afd6fadee59b0e8d519bc6a69e965355a245d6fb2598d45812eaae3ce12eaaeeefdddfbbbf2764efa5f13937fbafd74caae3ce3ce6ef44fd68c4ed89db5414352355ebff390b84bdebdfbfbf7f7efefdf90b94a7653b295150c480c7af037aabdeb9c7f38fed2d6f5d9a68a24083060c8c1aeb643926a2c30630c1829fd64040d012eb68d4412eaae4ec9d84bf5b226d5d6e99955d55d55c9df6b377a53313b68276d4d5d6da619c99d9fadb5baabf6b1c2e5544ee0c62b935ba335215b72d9d35ba11288013bec92235162be45c25d83fa8e8a462019bf15d55fb7fd47452310079e0c1927ccde0e71ab0a60c1d27cf369a49e68d402200faa27fa266ccd9e5f5f8cd26cf302f2a9a9440289f4a47814cc46a40fcddf7af6ffed1b5be43ba7fb02c40217917d1ece1604bb4c16679a94925ea8c05d2d473a5f14995ff0819fd2f131180df8afb9eb7858aaf7afd91c95176bed6048b451473100df8ae6efcc7eb7945922fd6fb5d576b227866c8ba5b304bdeb84ba49527f9312abc13e44ef35262b33db55d2fa5812233666c0b301aa3affcc3d7d11a8b1225c1dedce3cf12e0efde7b7716ec1aa01aa0590bc4ba07f40fe81fd85c0b897897c579159b9030b020c2083e967cfa07fb820e02a90a01f5e06f35ff35ffa37dbb8b760cd00a2f007983a6381035124d1c35134711e323e2a2fff77aebfd9412cff60d45feef5f53ce69a88369634bb5263cffbf57ccde4deafd9b957fb266d7ca8adddbbb372982b37228818edddbbff6e6827fb828006a2e1791789731ff897b17f8e246c5c0625bb962f3203cdf8ae0efa0fd27fa4fecaf731b9066ac802929428779f79eb9f0c11623c6238354067394a14a879371a4f138fec0186a891eb6052853adb4a68d0e7fde4e61420e99b79d79fcc2841e53558b825a312341feb6bce12c5c005bbed7f9849fdc8587c8e3fb5a35a4fae7297f731fdc69c27f61fd097f7221fd09af7e003540635507e6ef5f7d07ff5c3bc13b02c8089769694388f3ce0c1593268026969ca7dbb92390072fb77463c7224455fdbc1f8d6ff9cff30f4a5bb923856e940353916303be83e87a7a429bfb5016ae9d58befb76fe959be65bbb7679ccecd0e4a881debef847bfa54541f4341f0c791cab574eab776eed5d53fa4566f9962dd9eaf5debff798419101bee4fb37cc03c587f48a1de22dd6897897634a448a5ef6ee18869ed4a05f0dab675bb84576ffdd9be7fb22bcc665bbc4729b7fdbfa44fec3bc45e7335db4b37ab9cdabad76ced76d544edadfe0019a8b355e12f12f6ed4b8e960901b6f557077debcd717ac1202b9db9f1984c240f3c893b091377853b2764ef5da10ac09a76f3feb4349fad2b79da6cd6266a4de7da7f104f86f3debffed20f37af80733f44806aaf7debafbc83937041824034b4b48e50858b4914480fe7817ccd4612085c85d81d00a34bebf0cd081d1a9185c0b81702d85d4bc57940030b0a61610c2c85ec591a1041c0058bb172305a004362ef1c547f394d1070962c920185a8a113297fe9e97c7a1a80bd754faf037d1bf350bc710085b3746b76b7eb60079409aa09242517dbb62c8322fd7faec5b332baab37445179a3ded888e7ffac89d995d559ba235bc44151067483fe79064ced7b9068715d9ac5a114f0b858b2442b67a47d9ba232bade77ad95a7eb218c0a0ab3f5b2427595d7eb4a2944bb6d2ccd4eeff62f89f4f694c147fbc74bf5febb16cccaea96bfd1045ade2ed85db088eb776e0840035162bf85f99d4b848b176ea8e8a54b0c4b1762e0a254bd1d18c88e9632fd2f7381001e6fc57077dbb36720eaf5d55abc657990066f039ae2335deb0cd6872f5866b4c03d51339eb9f79ff5e3fa988dcf9cec0fbc7918e3bcffaf31fd44937103cf0585c973f5e545ad3986ab208f3d3322821b3d1cda85bd354d3faf3fda661936041e2626f3c93fa339a8cde7de7fd79930e882326e083020c220cd907042001a903f397ff3b0bb1796ea62340be6680446dd61644d62f32a5c47ebfd6d1c448bd8ba971042ec2f29e23a5dba231024c8c7309a4dd4b2177b50985a8c4334752ea5a891331733a9d13a58cbb4840019bf39eb9f79ffde7fb4c46f37b73f0bf9bf39dfd86ac6207dba88d1c43ebda3ff79976e9dfc7fb4481752ffde6163ffed12c5d8bff68966e44edfee23fdd531064406fa37b47118af252b576ac832268e22ede666b49c6b76b7ff75441916bb4461642f56a5ba88dcd0a41915ebaab17d2c83228b6f5d558385b7aea89da275bccde7de7d7688c2f354b37b37ff6cd7aea88322b757993fafeffb66bd75576f31a3886e900a2c480 := by decide +kernel
lemma r0 : Rejects 0 1 (initial 0 1) := (leaf t1)
end Dimer.Order01

namespace Dimer.Order02
lemma t1 : OK 0x50 0x545f9ce72fc77f45ca6f5d50d3197df77aeaaede610644d4595cffce7af337f9ff5dfdb759a8a6d5d14feb2fb7b3484a6da3156bb446a2c5799be0c1b3769616cd87f5e14be8702da368a56235207f060c1d182932f265e24e162319b0439ddbccd7689060c1767bd7441935141c90b645acc2df13b5ebaa914491cc6a2c46e7816faf8167ef93752d9a8a735d765ed29a177261c91535170bf9bd0d8b6579cf9cfe259ce8441e5dbc6ae0ff0bf0bb5bd93b570b92379bd4df60e6fee555b56a1247f5fd7d7f3bfa4f251fdafd7a70333fb04fd560e5fdac1ce354635507e85092bf02f1d483952f0b85f1d4292a965858c850a1eca1c17721772c92a2c42850bb3e6ba9364d44850e3ac57f6b145fd49aca69c6b7c6afa7ffbc98de7541ccaadc2c6a2cd57edbeddae7b57aef79db79e9a2aa5e6b42d1c350cbc3ba43bc6dbe1dff5d35eba7e7fef79ffdb4ef3e0237fb4fd74134ebd77aef5f4a17bbd9379f37db7eb4aa77aee0d56bb220e21dcbf5d6fb84ff7a2fc3b947eb4df690d490d55efc342efeff3ff3e1bf1d94a6481702d85f53c240bcaaf7d7bff395efacbb644197178b86b195b2bc578fbfacf19d32b4d17470446eba2f084a2cad094499209b0e1777d0b5bc478feb2ae78494dba8ecd2510d3b76d5ebbb358269ab99ddb6575d294848a5092a5deb62ce69a883c758aa69414b13a4c85a37a6cc5ceed952e39510cbdeb42d29beeaedd32b65687dde8cd76da6db534a354dbb17d24d36e6dddb66e9aaa6722c376ca526d9122616b7bb6530966e4510d45a2f8af436ea4270bd8ba970906a5c4cbc2986265e28e62439be6fab7b2bcd710986d5a78bfa893a29a3016ea312f5d51494853d0e614c44376d8ac56a7c8c2cc9386b0d107b96dcd0e730c3560cbdebde7694de766a197bd616c836a37d35533e674c1e2efbccd7794e041c6bb27f73f5d53107089b920c8393616fc9c205b4680b68910d4d2d2d3c5b1796ea16234b4a1b752a5c62219b7aed10832ff70d34cf19e54b8ca37ed5fabb76d5dab0356f288bd7016af1cd7ae109d2bd77aeb5a93a9757af1cd132d265a4221e2e131474f4f4af320caede51668b94e6bd50d3c99b79816c890a162e12c24588579cdbcccd7a20c83bb799fedaf5d14e1c86a177886f162cdbccf1b279b7995685b9af5416c89b35d0e3c390645bce6cf4de71ce5dbcc9b762d0934db9b7bed9af5d510644c4ec476a8945890d2fa17777da5f42eeefefbcd7adf64d44d45a2f56f697e8bd5bc5bfda5e2dffbef7dbe59a6da2c20b7936f1ab1abddf42fa2feef7effc39af879ca62c6777eade0bfe0bfe5216cb7de331634be85f7de6bd05b2a2d17ab7efbdf7b966cd79b42de6505bc6a69df65355b9229b6792cc6a2c357eabb4bcd5faafeeffddffbbfe766afdf744ed5bee9b9dd6abe6bb4bfdde89ced1b9db6fb6a8286a46afd7a17357febbfbf7f7efefdfdfd0b94a1e78df243ca545431233bbfaaffae2bfe797c93512418307c60d6fb27c93511abf55f9df3b357cdb535ab7dd336abeabeabf3bcd7f77a53373b68e76d4d536cd5fa2e82f48867269b736f9dc1f148ab793314eab94cdbab7d4434db2aa6e694e08b9d9e4911a8b45cd5f23ff850e04e46255bf55e8bf8effee42722b11a5f060c93e16f1f38d59060e93e79d23d24f346ad17c29e3fcfc89b502dee69f38d2fae7fc05bca2fe8602dd605b46a147a62357bbff5fcfffcfff7336f39da446250be8bee4f38586af8336c12986724893518a6584e383e65e34bf9d2840cf9978988d56fd57dc84e627bbe6d85b2df68936e6de1443cd3e4a8a85f45dc1f36f0b2adf36f7db349a16c8b35ea8d5faaf36f1b4d532f35df5fdf6816f1aa91f326d9abd29934cb3ce64db9b67966936ab69c88f5f446a2c4c97877b4bf25e1de1dfe1dfe2eee2ce3488d50d47efa17c973f7e07fc0ff81ff03fe0b016cec10c170e08162305c0cefe8c1792f92e36f9169b9033a0ce8433b82e16d9ddf610e675ccec033b0148f703a92918a19ddf8779fbc13f827f04fe52d24f92664a28c28530a14d67a33a7c95164bc3bc5dd69ec0cf4d47efc16f88df80bbeb3a69bc002b3814af18159ccee4bef3267530f302efe2867dc6fbc04d37800277e9c085dcfdf48f4eb591ce6e93cd0bbc3bca7b3482ee54e286e1d199951fa6f02ef42ef45442ef70f5a8bbe9b94c169b9380a21a8b45f25dc7fdc7fe45f0b51704245c38385c460b815dc97c970398a2c15dc574214588bccb51732c21ca2dca2e015d805162332dc22f0e728bc07226455be1dfc1fe4ffc9ff93ff27f877b4e733e08e323256414a1422ee2ee7effc8bbb5227ebffd7e82eec2eed5c0f177a177a66a829428528526db4a6e6ac9c13a7a1268c16ea6dd3053c14d7eb30b41c9b6d4d5c1f916aeb63e1d6b82759d37d800bc778c0ae691600f9165b9720a38ebf01945abb238436c04a11770b69bec8edf2bffda089e137d80009e0f817679dbe04184eb591ce467f05dc0bdafc33091eb90dd3d6e7b3547e3e72919aab2c27cdf72b7ddf7ad00626d94f3f7be4fde9881cc4737d0a107df43051ec40df91a3f2ffbb1b7dadf699cf1ea7ad3b7dcdf70f3e2f526a4d29db388d9f955c1feb537dadf6318d9ff5e8dc106cfd7c8a8c6af779fbf83e57ffb9838859192ed2850eb3c199660b1cbd041c178d9dfd0120012e72353868269916c5a284bb81d92fd6e517c5c3094e3abadc089b736d37d968bccb4a7e56e49af991d3f06fc2505f4a6eabc16493faae5aaf19d966fc5222a4d45a564b965089618c84a7f8efb47a9ea4cebf3b15f9c1d44d10715dc22c68779fbcf2f92a2e0ff4853367ccf94aaea285dc5ddedaa4d7c971f0b37de6befbeb596da6a0b616c2dd05baae6d32d9a4df0b65f6e1ac24d45becd5e525234fceca0b4363723eabd78f3b066cdb9a5560555f48073b6741cdf6d4d55ce0cf36417e37ebefb040c73bc76abb36fbc224a7c1779f85990ef3f7c23d095164bfb3536a6e08388fde885211ec85885df11c821ec0cf54dcee05f869abe0d1cd1f3315d66e0fc96b11f9d9eb5faf954ef59d99955aab3360d353b6df5b7dc6aa17769e7690e5aaec4dece2eeaeb2aba17786adf77dda7df414da29b4a778aad9b7d0773bc2283a6f76ff58e4ee986a7719891ff10d4586afc9729ff9970510c6246abc3bff7ff35e0a218c4869794e1c29c38d2f9e69cef7db8bf66e77456ce82549f540afa35214e1c7ca1bc7031e83e329e0026b581670086a90b3697ff8ffdf7eee265a661b32e1119f4b166d2fe6cf59afd319ae98dcd0250efb223661eea27ceb387bbebddf09eec6daf6e72ebeee090a6fb48eb7d9f666a774edddfa294dd24eefa9e789f7096cfd9faaa486afd73f7ae7f0b70510c62434b4ccb997a2fe332e12ab8b32e265c271665a4cb4848a1769c3942f04f2946afc34a49fa092471022cf5a693f394d12b92100723234e1cc174503104000b17c44705d305dd82e90e80222c5b872d97dd5508505f25a17e79164bcc979e24ce8533a1142f42f42f88eceb33a50062a99d80021767659d33acce9060bc39cdd21336d0895c95ee1c01edf92b81707fdeade9194fd1709d17a22572a257407765995d57409c9f9c1da6eaef931b7c1d4526a5164cec33b0945e2ee725d4ba482e082e0c5f27d4e50ce843e029bc5cec474d17485124826d2ffd3d2b0f367447a52eba48ae9e9367a6e916f091bee6d9e5114d096a74d36d8d412c243db4b8e545bef7db494b68bb3166b94fbbc8bd9f7da9b586912159ab7da0bf45d9aadf94f48336e29ecd56ff14674d36db7db533346a1c78234e986b37bbdddf040c4db4755bd9a6da11233d3703cef39de38c3a6d973bc9b6448813bec2545b352735d74845dd75a092ac87b28817175e4fb65d79beda9a911f454a7f88008b158d74349dbc1000635cdac738eb42f1ef25ef84313ae1d9875f42868bf941dbdc3b331494bdb4ca2caabada2a15363cd954fb692d378ab16622df706fc43e65c228b66df614e895ea6dcdb147eaba1ec4afd30698edda6db50d3b4d2354db699b690e556f626f679b6a2d895ea6dc353bbdddeeeff17779331a3b1dba12bb34db422a075269d989f708952fa93e0f815262de0edc27d80338913981d49c4db49b68910d4545ff83fbee9da7bb848d17357cb3dca6264bc53f36f245bd04208001038ef8bba300f5b18aee4b57446322a5d9984cb20838122ea2d99ccb27008bc39d071b265ccb51cc57747145c264b03b98c9969090daaf0efcd78296309156f098779fbe85f4cbae851f9510735c99e224a89236cd331a5fbeda685f738d42ecc16dddfaf77e05b8b5a4dac371ab39dbe5f332c7299132d99a5f2cc2de1a8134c926fd29c1e16f89d98daa66686fe67ebefa22aeefb5eec37da0fd7a705bc60b78988fcc79d49f8ba1cf4f3e13b9da6f8064bc3bca45dec4462a1a88fdf86e51529fe20022c5635d0d3e6e080031ae3fb9e3b3a3e88463a0d66547a10b6239faf19e6e0d666c38726999dcaa7cd1759dddf9e6e82dd5375b199e6ff32da5265c4db8ecf69eb51a69a937db4b4bbbed8d7cc2db3ac86fa0b70d43902e66411cf9bc298f9df51ddf5474e1bcdc2209a82fcfde05496371e6c37d00611cc731b7c636c305b40b68910d5eeffd7b67ced3102d85b8289cef9dc1228399631142e6afa1788785324067424d17967e28932e65b1a884cf28a7c2cc979b70598388f8ba9dccc21a48b25c69ec9c648e49a8735c47355e32a5d9aa5fad2997844aea2c95ca5cbac945d28b0734185d6585932f11da4dee9d248848a65ccbf348b69f99060f6555a2eb82572625d70881274e592c35810d70c532d265a244355bf55ed9f3b4c4fd7e77beeab7dc9be936f302d9143bcfde9cfcd95173b877fdbb98cae762ef3eeab09141cccd70a7936e6dcfbaaf36450512c621f9e85cd5ffaefcfd4c37d831202bbbef55f9defb66405777df3b42b2005b22cd7aabe7d1799616c881c1eaea233a16c2defb6606742d85ac1ced1335eaa6de63f3c1722f3cc513f397545cfbaa6748a9da224b5e6546f7d5759975d51dbe63cf2ba88f55a816aebaaf3644f3cce913dbeabaccbaea8edf337d807bb886755ddf685e19a2ba8c486cf7b42d9166bd528b99616c8b2735ea8c1d89f35eab9da24dbcc99616c85f25c0a50c46cf7b7cd912ebaa99606f1d0a61e070df29f6ccbaeaa0a248be5b132d5d44e7607249b091010e742323816f9da258b361aa83981310cea8b99616ca6de162bb42e4542707cdbcce7688e2fa142d9145a16f3b449b7999af553cf3cf4ed119d6755d44d37d379f6ccbaeabcd912baaeb3a45beefb3ed9975d51dbe67bb88df601bedce6a2c480 := by decide +kernel
lemma t2 : OK 0x8050 0x2c2fe1799bf16f99a668b349689e2f328b1045e62f597b47f09b34e9cade629b226a2cb77e56fac7fdcee719f75c8b95ea9a8badf4f7cf285f991728da229b886a9a6865da2e24b448f620e9cbbe2f0cdbc2c9765d9b79984e9ced11a79fead25e39c6f179856cadd2be8a4cc56cade9bcfb6667e7552e9147b11458901ce9ce7ce8efe8b94d2baa1a6b2f7dcfb55b6f3103226a2c097ff35d799bfcff5efd3759a8a4bda299d72fb7b3484a6da3154bb446a2457b7bf060d17f69e759b0cebe793a1c0b68da29588d42ef83060e8c14997932f04b8588c66c12a7db7992ed120c1838efcbdabf49a8a0dda16c895985be2769f6aa45124731a8b1325e02d5df0167ef13652d9a8a535d7644df94d0bb930e48a9a8b85c2ba1b13174ad39d39f6dd8bdac5f4e4290d5c1fe17c2c4379a9cd0ae2efdb0efb9becf3f737330e71b25f70e5beefa1ad363ecaa80c6ad77a1438af80b4751f62bb85c2d1d42924d65858c850a1ecd8e0bb90bb975a5458850a1c77e9ae84d935121424ceed262425226c8979e04d9f5a691772c6a42452cc6a2c557cdbec4dd09797b2ed79d979e9a290acb9f679de777823bbd275c1abed8b3a44fb734c3dfcbf46a8806acf7e1b1a17bf7f9edbf8b274ac919005f3a0ce1103a369583043d45933b082cd9d0848026c386c5ddff19d724b68884438ecbbbcb4dd22de12028b0e1fb7b6df3343b97730f80afd69a869b1a4af4aff24db0082cc848a512b9f95b3c7b3eaa4a7b4dc3a274e9bbe3f6622d54100267c843b8744b65104d45a6e8ba2bd09ba909c2d4594b848392e1e791e8a970c4859600e6e9b56f857a569ae123097a9e37ea5b3df518dc46202ebaa2929f27a1cc29885362f42870bbee0e71a90300e2e4d4618c7e7b940c01f9d4bee682d8011b98bafe8ccfc243534b4b48f331786ea162210b7becedf329da22197745658063dd110a15751125d3becb2cb000d49f1fe1631e611dd11d23af777f55ff5fc77da6fb0a240690b7ceda49335eab7db331d3a2f3b447cddb9af5456b13e6bd573b446e9cc43c6fdcefb007c89eafb3bec02f2f889f66214244ebaeabcd9166b85b237edb4a2da63cfcd914fb667c88f68393d46e7db32ebaa3b7cb47b4f9b22e9df67db32ebaa3b7cdf6018c2588a2c480 := by decide +kernel
lemma r0 : Rejects 0 2 (initial 0 2) := (fork 0 (leaf t1) (leaf t2))
end Dimer.Order02

namespace Dimer.Order03
lemma t1 : OK 0x1098 0x2d2fa17777ccd897e72ef1bce5beba60ca262e306a2df601bedce6a2d17ab7a1f1f1f1736c26dbb95c2d805b73f302bcf0896612cdda2fe0e71a81d8d5eef4287c7c763fca9f9924f8c81c58c850a143ecefae98326a2642850b4bd0917fb733ea1a701df1a9909e6470bd917b2c34aab9a3bf235905f8c45cbd498b28b0d5faafe3e292f9d873b76abfabe761cedcc6ecddbe376e0837694ec6ee8ddd324bd25feacddde698ddb161bb6ae772edea9772ee5dcbb7aa29ea741bb741bb7073b377cec41cdd853a0dd839a81cd5faf86464685e85e85e85e5dad438d754250be57ebfebfebe1092c81726fd7ac49702e12caf402030f6109c737a39a9dd02ee0027457515d62902ee357cdb0409c0bb8a081381771515998563a05dd00102e6af740bcdb02f86cdb76b35b773472a1c0e802102e0e6a77379340bc0bfe3090714ac2f07a320389b0e1f1f1e37cdb09b6e3d7d21e9f19203a88cd374bdcd7269aafdf1666f52570bcb50d4a68dd90e4ab24435a97d91f5035b38105bbeaef1c8d352f36a788e7fab352a2497eae43fd59f4d546da48ac52ccf78b7b1647c5ba161710753bda4dd94847646b8f09ec44ea2df8da0770770d7ecc05f1faa8b706eca248d1ba36e68431bba377454585f4db0bc77d2ec3c7001ddc846edc01852994c107737638f0ee8fd81dc0dd8032139cd45e3e3a2fe2e6584cb7224b996132dd92e21e34c0e5a1cb4c8674af8c960932d65bd8b2d6594b596f6643d8e8396e8396e099672e658839cb0c741cb0762038a7c7c7d5e6b866bbb95c2d805b715b02d21125092bb7341ae9301d50579e46450d40f0738d4818643b6286e97b2cdcdf6737e9a892de1b92daa671e0e6337caddc3d8b313c1d3596d5410c407e62cf8ce10ad818678cdc8c0479e41e353b8560f0837361a8986e563f3077f160ef2eb54ba25cbc788c7cf0d14bec1828e3413f959e3f90e4ba2d2011148a8056da46dc9c67cb71bfb325a1cb4c6637b9a7e60498d805af9ac60f1b8dfce03d8dd3665010308f08c6c183c4c47c16c28a16d031b5839b41ce817930095d6288c1b8026bfd71e458382c1f33b811cc18306010e73519b13baf46cadb1b8b7c98fd0b137d806fb738cd3166ed174d4c4e7435ece645bfacfa2539d94cad477b0104a040d2d232f92e6580317271e9892eab3f33842c7c6d2fd98d332c05e505cfd99239aa13ca055168a8192f8a5d4e72cb169d3c9e186ce5305e79f200e87d6e0d68c72dc080566d13c103beef59cb7cb821cfac0e5803139cdd3d39af02fa373cda7cc4e9e9c20ef86ed311b9fb6eedc5befb0df6e0709a88f6d61a5457cfce98bf27077c3960580bcf058322cc7077cc7d75492fb27e410777d754c1911bb05e729342b67c737889eaa7a0d2798de4b660d754f666c60116a230bb171cfc1df0b035fa8760c89f5d55bafeb3dc0931017c6425ccf47020ef98078a44181cca2b32eb547aa23f3975ed7d74c195178be5742a38d48ea17d75522452399eac35c5be645bc5b86baa6364592f0f4d564b60f0d523b98c6c3583b931b2a7d6c6ca2df30f2c798b7a0d7884f4f6688ff440900b35ce6a2c42d793bcb5e4ef2f6fcd9f9d353516be83fd07fa0ff2ee0bbee741c12e90b88b0b7043c05c5af67444183060c0e596b2eba5d8060e025d70839cb860c1c52e940392925d22277bfbdd7fdcd9a64dc6f2a22d793bcbdd8b14d353fbd9de7629f4508061778ef1fe61d12ecbac1b9b11105f17bd8ef1dcc1b8821837000160ffdb065edc0c183838d673872cc74cbddc3b33da72ca9b995135116bfc7ffc7ffc588bbe3160e0f1722e2362dc10f01716bce59cb397b988839663e2dde2e00e5c01cb70839cb83960ecf17900e44f17984ef10fca7f94ff29fe15f853e1b041d88c9caf5caf95966d9a5ecbdbfbce997b6a4409609a6a10fa8b317d6d16202c5de3bc7f987478bf160ee21f519b418304888917c21f10f89b40d83b3421cc1c306e44007788077700087c43e041dd75b35ce044e359cef17e2fc5c1a88e6610fbfbd49f109df44f8f8f4527cae57e57c2806f2287385cf8d3947307820ecab34b9f7f7a6279b40fad8020f0d8310d8f07611b18f24d1983a60e9ac40e9a454d3639fac03790ea1ce356353fbc43e22feeb96ebe1616becdf77f277b6bace044ef3a64ef62c451242cc45cfd53ec58b3d16233507628e46bfa2dc78544f2f6590afc69853a3de083b093dfd175fe0887c141d9f987345483872f09bc68a9e2472cb0b189defef7350951087e89e89dd9fa3bab3c728bd97bc9aa2b4bf61616bdfde5af027d13d89091cb662277a93917b2e7ca8acc25aa10fd13d45d8ba2895d0e5070682cc21f027a93e541ab3525f2f6c34d2a1de1acd0455fa60d343b68b8dab7dfe15fd63517b2e7ff223bb235fb9b804f6262f65efc5998daa036c1b068c1a30682aecd072e3c22a2dc666e17b23964598d4585afe9ffe9ff097b76a5e4b88078a5864b29611eb80a3833125a213be0ffe0ffd55fd5e6b0d7100f26b00d69ac335b80a38333d5a239a34f269fbb0f605e08068da31182e847bc43f3a903769316cc23b1f70390d5216638fd5d37749bc1016ea4b66614eb82fdfda50c0176733479a1d228caacbdf56f43c1016afd5f6a07ab80e3fcd6258ad614253e70c4eece6693948350ea772efb5c2628a101aee4679bd3c3dfbbdc707267b758a61bb701bbde7cdd91bb073818a46f6ba5b3728ba015fa9bcf7bf700ed75a6e7676bd76ba009beed0d6e73dd86683d3b5d20ba21c6eef2daaff3b5e8ddd378f73c14349dae9146ecddf6bb4a576bd76bc42352353fbce3f7bff7bff83c4d1e10d4db9ce31198a6ca8da124d3574dd7178202dd097a96aec071785dd5092e3d0988e67051caf78f5c00ed14467405b8c1080816059d6759dc16a2d9d6740cfbfa53884405ba0a3a12a9084b37433aceb3a58fd233b45407f36890101f2a59ba225de779d907789d2ebaa5d704bac2e5d907703060e74ba82f2ee4b2474272243912e853061002f0594bad494db90e40b80a976025d8168ad8ae060c005c39d00edf5fd11ad637d43905da1a443afde26f0451bd0c26220e172c534370686c4fa1d3b430751b27051bc9d0cb43884457fcff9ff3fe68ada421d5808ad15be3f0023623f9ff9ff9e05e79b82b281d452dc1782e45d1515a15217522b488790c5d1b9c974aeabb34e534f44c507ce53168a82e02dcd8779b54e47405e00b49665bff10e2c1663488ad245d078dd102e04e05dc002c0594bc165482f28e08e91094747200e6b6e9f5a93aa999e0bc737a3ac5205dc102f02c7348ad69dd3da729c0e45608ac1c8ad59d6b4ea922b702d3ea7a4564e417ea7a828669422b4807553ca446d3f7f2c1708ac915c427e6642638fce9be3f95fb56040b11da83aa0d48a251d3bf5fd0d7437039e5d7ee536451fa45bc426ebfa2797b2a3b7784300bb62191b1116f450062773bf223db4dcca88bd97b2f745eeb25eb38347c2f5ac466a0e68f598bdb9ab9aa4574e697b507aa27939ad590f65102e56bccf6d5af3436a6a10fcd310f96a484cafe1794ef820385c458b45746d3c08ba20f8b077bc788802e8722112d1a1b8343635ce07283aead345b675c800039753357200dac93bd37426bf0bc7927cdff7433a0ae1d9b75fd9b66f9a45a1dc3b331494bdb4da1955213e1b4542f4e14d9567b69228fe2a2c59888e3f574ddde78861016ec2bf4eb8179f13b9addd16e218686ed0da3d40916d0e638fdf1f44eaa0d02bf117df1e71fb66f3dec27d77a3a2aa0e6acc8ac0ce3c686d5af1cd29a1b5355db0316f10f45be86e70860074c45fe36a826a915a2b8b788e5702608ae2de21e00567492699272ec7d0d34348226e8ea7d0cf9921671429c7d0dd16e9a1b8000b63839addadde888b710c343745ba004bfaa7283d990f6bc9bfa67f71ed1a1a3ac59b434222a723a199a9a1c68711a1912235116bd95fc2dc6084070b81c77c721d7436b11e2eb506d5c72ce5c1b072c223d296fb23d747b00072ea59e381cb073a0e403bc730ddb7608140765b863d73ac623c52a5ec4a5800cb94b7c52ddace3d48296e88c97e4f92d23d70054b8f725fb81ceaa7e193a6217b6afd5bc005c0e557250277e18299adc8eb188b34e981b42f734f3de36213bdfde04fa62e7f91f149d33cdbc26c008313646c431ba280313b9d9288a355e2cafa6617b7f7be3df1ed55aea9cdf5e71677c100dce32ff1ae09a728e72c1a9dbe6e936e136a6dcc1c5c740600a6aa1c52ccfefb370dcc67405e53be08081622c5a2ba369e045d1065d60f262200aa6e44225a1837029b635ce07515251d4768b94c0001d4582a0e00daa881e3b49a54e2ed774843a320d66497ecd637d6849bf188903700ec53706b3361c3934ca6f2ab43347d0c0a8c3b8875378f6b81ed76973075dae806e21cca6eab325d8da72d9b0bc26c01e8820f8b1eb309b2a7c7acd45868dd0c6df3c548f59b41c1f1b81d924eddb586a431b636a6dce13610725d42cd00ddd1603df1a9daec6e04d840783d1a26dea536e60dcc6d000ad6368694da09b74223a401536b4dc0e71336626755acfddb1b536e709b00d668ed53ec3d4da29b489e6e936e7416b1eb1b881b51d096c4c7739e387a9b731b4536e70061663a705e0e36aa4dc9bb188636c6c0b9cf80189d9ae3fd4de550e7c734328f5119f4a6d332b1ce9ea0be54de14c7c81b4ed7aa3a70ca6e2111a9fde71f81914636c6d4db9c26c38d40f142410f97b876896697b87688124413985af277bfbc9ded9263a784ce80b5674d6100acf9ab80c8bb335b9e7d6e817926bcd6ead652ec01880747accd2445af2e7ec9e634e46bfb3435fe0cd7e31122af00ec8f59a3d1b705d11cbc245722ebc6a45d48baf128f4b0b0ddb77c40a0391d698f5ceb188c2f8c9d244260e1ac35a1268f520ba1c72fa44a3ab38f5d9dce7113234128a9ad35bc51eb9ac523d738011d22057e8eb15d45cc1970345887b25ad373a8a011eb49117cbf9836c9a2af927915748f623d88741262446277dab627f77107cfa5a37383d8043b447f79c7ea4eb4d090bdddb03eee21e8b768dce0f6010ed1026a9448843e4ef527027d6559a5eeb5d561222f6f8f220c0fbb88798db46e707b00ad7558510739902ece95be8618dc2432bc69a1cb69c9710a6c8b43cc017c2f5df7cf16831600ba35165e5a5a1e61bb44975e37688f3ca6c8b43ccc971052c01cdf0ae4ef10fee6b20375fb0645bafd25ee2229a07a1e63c5ee20bd801bb4463626cbd97b60c8a018d89be34bd84068799dafdaec6e2375c8d0ed7637101ec021da247acd5aeaa5d09702ead4376849eaf5d9cb667b54d9156baaf168adb9c83c6ac960c8865d799313bebaa87689a1e614b13702fa5bce6b1431713ded536455aeab85e0d85675365fb089d031eb356ba5c7ca839852e05d163cd42a67f4590728f59ab5d514b6c909b1371eb366baad0f320a204c44bb2e97b88f170ec72bf53645a1e622be27c143d83222f794e505832f711a1e647acd5aeab2586ba2c7ad5ae9a98db4894a3d668b78b78f59ab5d529b22c9792d4d9131b6371eb356baad0f321da23e00b35ce6a2c48 := by decide +kernel
lemma t2 : OK 0x9098 0x545f9ce72fc77c26cdba7bb79841913516573ff39ebc69ee74599fd9a1c9516bb446a2c5799bcf279c37aec9c83467ce63e5291a9f2397c8cb94e14a0cb96891621d3c37af24aede66bb447e72e94b0654556e49064576f31adfef38e72ede658b492bb60ee32ecd7aea88322d7688d45883ce42e06f21733666fa5b3514f6baecbda5345ec9872454d4522f8ae87adc8bc8bf5bb276a917246c57c57c57e9c349d6f1918df1c99bacc77ad908ec3eaad637f118cdd19ba61e79674237ccde73e98cdb628e75b6a1ce356351bbd0a13779bbcddfd3848a7119095f217c7510e74bc2917c753b5974b2cecb3163214287b2870bd917b2e29516214285d9fb5d19b26a242850a12770636a69618ed1fa5a17ba6669ceb78d58cec6f91bed46fe30732ab70b1a8b025d55dc5c7a5f6b1e71e71e718db9d9b9e81079f09a89d84bb4af360972c655755727625a09a65572c1b7f86a13bc294e0a13b6a027606f93b68c2d06a627744ee9b0e6b49a0fd13a61935b03c3dc363e502589db5113b277aec0d07f50d1c5507f401ee109de12764ec63435944ec9f5248a07b7414c86a487355ebe1111133642e42e42e42e8605b3aceb3a05a40966771c94dcd8741741540b204217ca6bd7bd7bd7c2a2426cb1af5eb30ab3da3e4102ea3fcf1f8140a82848eb4bec16002c0b5139485762770bdd49d5ae2177e8249d9487c78e800b4302c04410e4e615d92a24508a5f181637e90af05e6f204309d2d4605a104bbe36d509dc44067dfdc4afdc407a5b3ace80bbc70e719ae2a7c602e05e4b897a8847c755a80b712640bf3615dd4922e08290c90e26c38775f557a770448432abd7a771a689dd1512baaaef1d3b4d5be88abbd2404a05df1c8b63b7880eca236fbc5efbb353ba9cd76699e864d5456edabbc74ed353fa239278d80b2301d7616b371a48f76b72aa2e97dac631118e0bdd376b60742f6d4d466c85d8a66ccdc9b6992702b820ba10cde03168b9b163a8498cdb14cd6020651ecd75beb658f8893376b18d21e9699050c64c66ccdb6a066f183dd17ba2a2c3849de493b6a27678c43296168353087421d308ae3e25866fbe3e534589db53561d97c43f361093a25936026f3a5049c43744048a148a0875f6b108aea0c55101379394810d3b2c59ab308621e4d5a0219086821c334e40df8228fd03086547cf8d010d1cd851a10e8a8b0e142421912261eb6874d202fee22764efadf33d0830e79a4d6e821a086e42881103f9810e21ce6a27171e9722f22fc2fd2d0f8e6474b849172ac097e97c8e9852e0f330296852d314994b843852f130b1d2f720725e4b47731ec408f500a5a14b7448bb121c52e2e24efc57c57f37e83c262b9319b8c557ed726a626bba71370926dcb8f898f1890ea9e71111627e6f0738d58793c9e70bdaf806d1ab3c5fdcf05300c2baaad8b92f6c97d35156ba224d4dc3523b88fcc147a018c846e71111907d3a8d4966e230cd89b016461184720e80d231320f0a5fa75083c4e371ab0a7adc8bb4b1518b22fb94eb74d3585839a6363a871bade1a180c9239c1ce0f3a93491cd6019b8336bae7be333adf5bc3400cdd635604bc83e1a80455c75c744277e38cf800969284d89bd1aa1b5a6ed6c6e782426e2e98e6b04de5308621f330dcb314b4296986c8887ccc04dd09b4c6acba78288e066f104de26219b62a1a6e918da7ddc63e00c6564f30cdbe336d1e4c24219bca136eba68d26d12204789f13710e73544c499bbd71364ed310ddf87ade209b51cf144c18e21a37399d517c5ece162ba39117c7928061a0a8af8ff654ba11ebf9131205f0bf17b38596ef15248448b0963e22432f832f8458fe6234b4fd3cc1c969fc4b3a5c163484b93b097d57a18061cd74eeb0af0840a2a320e4c54522a294b9b4869ca5964960a79c1b87d114b84ce97d3d2cf21d2ebb5be42cd689adddaf18b35a42401557f8739ba7a7a57999b2eb79459d3d24ecf1d289514a8af5f67b5c41933d48b19fcf474c49e76740aebaf36544a2c094e12eabae927280e62bbbe814927c4c405f1928e62ab6290110f300f14bcdbd995ab32db5596a2373c0b039aea4d951015d64d9176526b00e65bb86fe01d16b7cc60742247816b7cc03c5220c0e605accbad564a209b69296cc53daeba5f6ba6926922a51a678488cd99b42cc868a526b2981f3135a6b10f304310d35d509b2229745e9aa29626f0d523b9826d35886426cab3589b210f33b2dd910e935e213d3d99d9f68e111462045ce6a2c48 := by decide +kernel
lemma t3 : OK 0x8058 0x1617f0bccdf8b7d83077c3a1e161bb439e2c1dce5d53064472d128b1245f62fd97f47f09b34e9cedf33cd91351678bdf9c75fb9d11a66ed15d76b9687d9a1c91dbc453b44a26a21b7cbdf3c9e4f245dcbe73cdc4520bf4c46ab3ff7c8e4e5e8d4bc4263f9e0f4c463a78575e49687990ed12a5fd5b4d6ba6a22cf38e729da21dbe63b3e49dbe61db94d72ba2ba9788a9766a7689e6c89a8b12039d39cf9d1df09b35d9edbcc40c89a8b025ffcd75e34f73a34aea4a699a48725452ed11a8915edefbc793ce19f449a060cf9cc7ca5220600d42ef7cbe708dbd9cceca1231d3c33edda5b6f325da22cb0165226ca888b76a0645b6f321d5e71ce6dbcc316252db621acb669f6a9032297688d4589e6fe0b9bbfa6e9afce5d396fae9832e37e9b71833a8abd8057b886a21178b7a1b1b1f1736f136e1caf46f146e045c21458a2845b839c6a80c6a10fd0a1b1b1f27df395f3e348f3cc920d4aa00b1b4dd378dfcafbafd9036451fe51657b00af710850a1c77efae98326a24287cdf43ccd9d9d39a701df1a859ebae7d157af715ec2008d66834ae1f0b1a8b3c5e55ec6c525a3b847612afead1dc23b06d275ec3b9deed704ed748a7c75a05aa235403577bf0be7d82fdefc28acb0593220bc0b84c240b84bba1b5a8ac190141c1d004d870d8d8f139b70e34a3f48b78d0c12028b0e18177cf8e2de121f65af8fd928a8ad44bb289058810ff4513400ad598b0a3b8d7f6a7694e15ef7a67a7d3b9775ee2df43037689009ab37eb54cf91535158d888bf8b94bc7b812d311e031e2f0a041074014d8d8be3c6b8693a370510368c6e14d8264053d14f797bb5f00da6258c42f3be7d06a07839c6ac337ea6a6a6a5f60e9e66c3558592fd27d11d9cd703d3011f9da3fe8e39cdcd566e63ddcd5173199f4406710fbad8006a69c30ed1a605c6d1293c005abd1e2f14e06208390904212264692f752e798f40190e38a257b2f70ed1343cf27d4bacb8f725c47a10054d12f38c3691674f4f4a3bad74124f8a8902635e1da49b8836813c3b447c44fb319d0172e97b82f6101459a7cf1ccc25ede698f400e5b368798f23b92e2349fb4fbb88b1004244e289f9c31cfd0f321da26cbef7497b0087688a6c88bdb493cf01b2f7105ec0343ccdd77bddc43dd6931bd0f33b5fddc407b0087688d2cd39aa6a2c480 := by decide +kernel
lemma r0 : Rejects 0 3 (initial 0 3) := (fork 0 (fork 1 (leaf t1) (leaf t2)) (leaf t3))
end Dimer.Order03

namespace Dimer.Order04
lemma t1 : OK 0x10a0 0x5a5f42eeef873a8be39f7d86fb703b0e1c387c6b7d9349351635168bd5bcc5a73d2bdb65cec5cf4cea3c9e40906e3c83b973dabf8747ee607709b6136dd6cf598f45cfd20fadf5dc771bebaab8c2e373315c6d71b173973973e8801430794c158e6af77f3a62cf9d65df395f3e38b1f2f90232ee7c9cbbe729be780c396132c265bad9cb31caf9ef9c4525b061f702976183851011761cbca47d6cfaf0980b1cc8efe3be4efefb0df6e0774f4f494b4e6fb2692a2c65e7e77637d74c195118b596f8890340df333eaa7d99bcec2d1eec195158b7c6441906f3369b540731f9cbba2fae9832a2f17caf71dc7c4ee3a667d771a03d35c6d71b534e350e6e3ecd5306c1e1347d6cd71e1103bdc705c2ccdf601bedce6a2cc97877f8f8f8c7a2ee02eee8778bbcfba6ad759ec5de19f571fb3b3dd773b773d67b4be78793c03dbd5b1ec771dc7b1805c6d71d39d171ba7da67b70bb8bbbecf6e1770a8206a40735619191f16759d02a215992e5a928cda136bc4f5168ab2f001ea2a8acba001b544ab21d002f733ae0c1792eec1736e0bc971b6325c6d866758e07433a0ce838459d04114407161c3e3e3e27afe491e684da4075119a52d35e6b934d426d99f66a845e5a86a5359ec872559a3dcc05f624c8fa81a6d0208f6b5de391a6a536bcda9e1a39f9b59a95147b5ae43ffd9d3529bc2a28ed4bb66753e1267e69bd3dac47a9423b1ea88c8582a10d7eccc44f8dfc42549cfcf759ee8a8b0ec62efb1ec7624571ba34dd130e213dcd71167b70061935f34ec3bfdcb9c08fa60219ec009ce6a29191f1e47a9748f528df9c7853b8d55d4575cdcee0bec341c92dcd3cd5d42009170525e1ae0df41cae81e39e7e2e8e2762038a64647c64d5d695ad1d9e2d07c5e9b3b06fae0df6d59b3b39d880ea8279ecf6539ea5fa280e71a70afd06ac919183064b90f33d4d421cf397b93ccc62f556f6fb8cd38502f84130a8a7a6201e7b3d9ce70356b4e03be113fae6ac91918678cdd7cdcd4d6e2cf8ce3ed730b3e3380226de7f603def473ae1f0e1f279136fb5bed32d3c3525df59c55581c9462a76d45bee54884b91b35c3d5d58936fc70d887b0f36c6f183e326d40f366c37e9e88ba35a34050e157609f44c5bed6fb4de3138148fbe86fa0e6c02850ce5c6955e15574ed469a9880b6fadbee3615564be102787b370148877adb93422805224aa20a20d22285fdde7c21dbe846fa0ec07df5dbea0bba1bf5f6883a28dba00181fbed6fb4ccaacf334d1aa8a5a46dc9c68d77d70e6fdad68db9d804f2d0dc1bea031a850e63c43b7d0df41c78d3c1eaea2ba983966df77ddf749f1d7e333349e389a6df6b1b9cd30df411f21d67f7d460df5c014f7dd67fbde8e67133e9537eb37dcaac4073578f8f8a9bc21a1efba6f931fa10486063b901d0472393e7c879ba1a2596951614b910179ad66b05e227e72c62c87e9a8b2fd1a750a729f1c0a69c31007239397993b75d5a25c522ca9722acfcce24ae62567e67005dccc0993032ae8e7393d3b2cc13be9eb02f02ed4cbdf64a37144aad9a95dc57708a1eaea48956b2c3d5c5886afe47fd783450d65d7013523a44d0fa57e4d203bedf3de3a5660aad9a95dc5770880a1be7847a574a55e0fac8ab323dc22288f7091c97be84545262a2aba60e450f574b22d05750ba9dc9fc2ba0aee26653e21d5d704c1c472f5e690717b90c92dd00405015d3d4addb7445f1f6226661294e57415d072039ba7a515ce671fa6a3c080ecf0cf8e0ffb3d6bf4209056d07f3f73b0d56748bbe9be3d39612c6e787b68f7d84e7b440718bf98f6d68be545dcf82c0dfa9b2a2917d4f282a6d0b321aa09cc29626d9de7b83c052df4b3da23126bb6793dd6923accf8feaa359d77d22294386a90e1224751dc35516e12277736679edf489edf55d6655755a6a2117328a00ae94b03801cc7d76ad69e69be60c6da81cc235975a6adf40dc3b2baccf694d34952eabaa3acc7a9293cc2a9726d9efda9317a3817c6552cc7ad56bb397d5d66c26d6fbcfd6bb2a284a3b32ab55766d8d353b6df5b7dc6aad762cf58cd55834b09bf94736fb050efa59be853bc556cd4ef08909e3ea6456e3a51a9da661ea891ea9b56684b7decb1e524515d6462497451a6198afefab8fa778aad995dc225755dc24418f44099f7139a6e8ae916614843d53b31fe9be634915c73ef3da2615122c2d8fc8b537d1a68845cca76aceccdd95d6aafa429db6fb99850ad2a76cd556cd47082005b303cefe08ed11ce6a2c40909097e70420b9f9c38c40382544265d82105d2ec08c4038698d3c8ffe37d571bc8acdb36a5ead51aa336c5d668d9cc09ea8a54592e8769b12fc462239e39d4401f9cbbc6fba6faeae326a23d62359f739f6eb000d4412a213e2e0841778b811880704a884f2bc1082ee578118807214214e64e1ad08042a2a285f9b3f3a02a286ba3cdc23575b91743e2da9b5d97e1e826167ab500b911c0d6be806c2c9ba11d690776791983a60e98b9dd1ee362d3532789f5006d80de551728b108ee6ac87e7e2f95cb9d441ab299f861bfb9f9f8be57fd7c0dc356133f837f60c2224da95349ce6b60b5a80100e6aa3733616d83d8c2e374039cdaf631efb98ffed843b7403b75c8b75f310a14a7d1b148e10087a5a8ab3b1529d73151569dd4562b9e1c0f93d055c2f2e85b5f5b5f3fb3a2be7be79760b06592ea504bca221a74282af184583cb3141d57a9a54ec8977c5eebdf3a8831616bf8453f74bbe2ff9e12e0b271f4d7f7d611126cf3fe7d39d48f3cff9f40100e6b36cded69254e30cd9e31c9553a51fe63be31c314a3fc18e8a69aa1ddd84f443b4dbc788c413be4efa88071bf95e1d81b228ff0b0f588ae6e74b3c0185ec2ff67f21c036300675ed8c010def6c600f514ae3667d754a2f5990103612d9855ea9e780d913c06c25b30abd53c0066e645b11bcec2ead60ca8ac591be4048379990d521cc59681eb3512620e6071d24759b26ab1d5a7c2e6bcf9ef639028ecc2aee8f0edae360378d55f6dc721fb5b15da012d99499f3157afb70d406d0c10365806c21de0abb35c7844a371b9b850ee3328b116effe2ffd9f617b92ebfc01f9cbb85f5d30654412c25e122036c1e166c354e6e6447fc4289ebf8b8dc0059fee7351647ab2c0acb08019778165acb8f512a5e2065dce7d73e819f4202b5bc13ecfafad1175c43eb73b2594b8f67dc6c610152e3d780165acb7911e881173835a6b7d73ee363080cd75ae72013ecfb39449cc44e5cef761edf4fb8d8c201a318f63b8d69a24fb567971a6c6e84891b8c462363d8ee36e60eb8dd3ed12e37007fbb8c46e37381ce7e6ccfcea9a98340c0a06100a6de040d0360d13cdc4306e754be979aa8c2436b1ec7b52f1022e7688031b136c1f9b840c2024da9bbf68a8c1b8010340c71d13cdd6a91041b0605c0e74bacec16761239deb79d049759d8820f820179af39765d9a7a37e91f5c23e8a2b3ba0ececbb86106dca4897525d4882e489770595a092eb07c8e88ceab34887b9d7d45786d0703a5d733a892eb800465dd19746d703eb07039cc4c46fe37bdc6f703b0a25237f1bdcdac3b8de44e31192bad7581739f0064f9b5d7ee4b60106f5f87b4dc29b9c468071beab8de4561fe8992ca582bfb184054b857c10acb7911e8811739cbfbe3db3540afc45f7c7b97f6c7cffaa2359b26aa8dccdb93b8dc0e937ace1ed37b377392d8058a256b67509f4de120098b311880900616bcf8d24c2c6b9eda5676cf3aeb1a8927b8e130d8e9bc269bd15b4b8d12dba1230e3b1d4e66a1b3d1489247a995b769ba25c6e00c902d8e08e723acdd204d9f6300b8dce82074de21ed37b377392d8058a257b18d0ec6171b81cd1d9bd8c469be9b8173ac400cd44bc7b36abf7195516bf226a2957aabe24dd080a971ebc00b2d65d8a23d1022e754bacb0262c201c5f1ba00f9128dfa37cdd8351f2bb1ae5ba91105c91e2d5d9168812d0c43c6ea4b2b41c92dcaea224b70048dba92f25fb811cef179821d6bfc5e8017b54caf35b5bbb3bfaeac4e57a87456894ac21d28db8395c39b9c0efc45a56cadcbac3b95eab95e084fa5ef2be653ae772bee51104555953ca36891012d5d83bec241ba72f7d887c06d28a08f0067bb6786c7b181b44df62159f99b34e6ae1b70d4a2c244baacf036f8a26838058b32b373b3dec725cf688192b4efd00df62325f5d3b0f0001c286230a1005a6b4d0c42d34200c84e8814dcecf7bec1df6121b3b4de887802e3a775ded34a4d1427708b0606d2e384ad61e5fd1b4bf5cfea4245c79ed080142189050c19b51237ebd546ddbea2306e000346d59dc0e7133662675536fd6fcdf83bb81daef1d8a77bebfae75fa0105114598bea778202c58e58d734e6ae282962c51401b573925a3b0d2af707800e5fb7449c64d14bedf6137daa368fea5fae881b51d096cbf5e420ea36edf537d700014c70739e56774788764f63a8de225159995f481b44f36044b0e0206d11f442eaf6fb10877d0368806f7d8802e73e00bf6fd0368806c0ddfa01bec43fafee144df7c700dbfb1bec278dfa8e860f7d02888e801bdf62fd003790168fb9d46d0b3304e1434d46f2a8b5fe635086d6fa1cbb0d76e0767be4dfebc1f36971a20383db4731fcbb0d76e076ebe66eb9151675f5dba8d876ebc1040efd2b799aedce8288fa2155f52cd5fe352e812d101c89fef2cbb75ce8288fa23b5e132cd7c690abfe28a3108d922aab8860e9d85d614c80a21eae741300ad6aae79aab8482f631f4166f443c014ebeba6685e9e7faab447d6e002f4f580305ec6b12547d7051f5c2245abf562cee075ab0932688fadf597ab817e7baab40049440a368b80f5bfe1120ee882714b35148b15f854713b2d4eaec222bf9190f47425a278be2a04b57623c5af34096aec4543373ab5001975a7a7512a5e9daabb75998d75bae887e380e1a945848596f3c88f3d10855da751025d3b118cf739720154f57708a8b54f7d64598c1ad35c5bb184066b9678219f61da253b88d76e7397f7c7d148b0a67fd3b888b7f0528fe9dc46bb73a5d8059b541245d9b56a310ed1209ab3e3108c7eaea96981a77110ed1309169a44f4ee222d7b7d228768874e69d1b2243bec3b440374ee23d5d501739f003e73185efcca6e3cc692b6faea98322b8d1185f66ee621f994dc798d256df5d5306450ed129dc430bf4dad40025fd3b88c174509777d88127a1583227d754f3dbe913dbeabaccaaea8ade643b44976012e84bfe7ab533da1256b537c9fd68f29c9125b37abaa1975e6576bebaa0205fd22627b57550ed10ade6573b0bd47dfd2a2c5798390120d25b37abaa2b798f3db580f012eaaef53b86a135e82a07f5b59906e97b54efae9aafd59614c99e9fabaaa36446eb64afd7f6dd66b575456f320a228c478be57c97df5d3528bf16dc798c19159b1cf94f4d66e6229dc42baaae7ddc6cfae9a95ddf77d496cdeaea8ade669bd4b9b32574ade6369be9ba4b66f575546c8a1da23e00135ce6a2c48 := by decide +kernel
lemma t2 : OK 0x90a0 0x1517e739cbf1df19720ca5fd2a2197c244190632ecd7aeabfde63516373c0b7d7ee74772f694d34643926a26a2e17f37d73d8b65756907976f1ab0f3d9ecbf3f69d1488e7b526d42ce7afc867f69fda6bd5fd67f7125f23a2a4e9b3db3859dfdc8aa6ac46aa0fd85e2bce5e72f397e1c57e521cbe00b072397cdbab4f6ea654b43e7955a5fce060ff3bfbaedfdd878125614c5136690e0b772d5b5bb84c588df99ce4f65b9934688b8f8595cec2c65ed5d3fa5458af6568483c6a197197b575484890e60cbd6b69cd74d4a6f8b26c99a3cd74d25a2545d9ecbfad1a4becd6af5d843d3346cfeb528e350e6ddecd53fb26f5d9b32c68f2d5b33478456cfe634688d45883ce42e06f89dce8ee62463ed743190c64d25831c3510c710d4522f8ae04f3d9ec99b336d3a3481d6f39dbadd5bd6f39d8a59ceda9433406a62337466e9b0999b6ce722d5aa2c0fa31d6da046a1fadb464c33a406775b62aa1c99bac1ce3564351bbc0b3aa2dddfb2fd97ecbdedcc23b65e08bae18b072397cf6bed65339240c9397b1439bfbfce072f6d6b29d00b28b1dced78472fe9632fc8f088e195863b5976b2cecf6b26ecb3163a1a27f339fcc499b18f063a18e8a698638a2c18e22c5b2bbc6234d490e32e32f7aea84730448863ed6d3dae9a8cdf14cd930c7dae9a4b44a8a59e59f8a31f4b18db56ad8e9b63a65d793dafb58c6069bb58c606992501a9c31b0c6d4d38d431f4b492618c63c26cd84eab099b336318c6048b1b5021a309831e76b6618f08bb231fa3bf3c3632c2cc86a2c897077b8b8b88cbdbb4b7700efb77b1d34fb56eeddb470683638ff75b1c014231f13f4319427fb4d8d203c9ede4fa6a487352fbf0b88888afbd7debefc21258cbefac40cb9de760be8ac89761632e64cbc1f48004b9d8e7612b57c7cf757425ea25c6d0847ca8485e69cea448f3b0e917324389b0e1717171dd7eed23cd49b490ea2c961ae11e9da6a637a2cee1f769eee13081927240c932180fbbd07b335b43695144d4bcd778c469a883fc6059ba1d49d5e32a5268498708c7b1dbb44566dece9a903c37e8eb330be45aa295207b2fe18fbe25bafb58af52c35992dec7b1d7366d8e1ba1d2d95513e558cf0e25b2442c3c5b87d8dd6ef01c206318ecdf4d842b8d30e42144014a70e7351388888c4bc4bc4bc109780c8972a376dd7c6eb809dd3b097126aaf76304b905ba91105d41f6a7b772dd86497be48bb121c52e2222204089b89ecf13ec97200debe4965ab47f5295ba121d45ce79ecf660cbbf28da01b46ac43cf67b362fa97d79f039c69c2df61ab1c5c40b8d9b40f33d4d55abd85ce24da70a731428f4537f7d07f51fd48c48022222e4fa751ab85dadc0dbacd540fb9420378f6bc79929a4f558822223cf568c70806b582631b5461806aeb6ace98f91159b15cf181494ee622f5e1339d0e4cd3c7e71fda6c347ad43ce4a25db3fad7ee515ddefd751503ac11cf7e4409b0d22eac4b7f22c1b3c0b8dbb847040fe9a88380d8e11c69d036eef18073a06abf5db947f5236ddfba3439ca691b6edc67f649fcd71fd67f72a9a1e44fc69fdaacf1dce1bf628175f8cd9328f42a7c5fb17ee23ead5fda6037ae4ec9d893cf7bb29d905ebd3043fa8fea5fae8c827dc90e6a71717140f6ddfa96f0b24d462c246bb73af9c72397c9147dfc157462c41c8e765ed4fabb1a259695165f3bcf6894e16528f672025aabc69ca9e8457405eaec524b4b7521200d4b116a7c94627c6072538a4450fcc409711217bc6042f78e979ed24060dd6c46247425c6dc8118028f761a7c9a79cbcb5a23772ddc2c57d9b8cbd93cc57835618824b2cb0b0ddc24cc2691c8a8a4c5453766d21a7b74b24b058ccf6de32f54d355f96ec33f3e98d22c3096ec4397ae21ca04b84baaba43b105ba916ea42401a478739ba7a6ddd9be3d32c2459d3f4fa348aa1c63eb4880d1b91741388f47447b7fccd17b4aab25b1b60ff1e7b44a281a295fa480620dd662597061da211525fdb44b18802faf19d33997bf6d11e883759b448ae1f30086b2f50c51732b91f7e9101f264c1dfb0ed1103cb61fdfb688f443d995ab3793d5573b0b227efe95162bd958120f1a808cbdabaa02440732a5c9b02f0e8c404f56702441399e8f4ed9be634708e4fed9be634794e4fed9be60653b31eb5592886edfbc540c959dfa486eb310f34b607738d138fbfb74f5de17acdb1e1178ec7e39b1916601f675acf091016295b329c62b33cfb65192ee79b3368cfa5ef4c6bb6bf73344b6366aa2f4bd4b79896d2d97b557e916c7b1f4d51bafee1aa47732fd2f7632bf4a8bdbf492de6765ae1e5ee213d3d9b0dbb45d7f11325d9f7f5122245ce6a2c48 := by decide +kernel
lemma t3 : OK 0x8060 0x585e22f317acbda3fb0bdebff3d94e7bcc69c9ad75546c8a2e3446a2c4917d8bf65fd1fe7db3a53be95154be12f37e6e7db32ebaa9f798d458e6fa0bcbbec2f3373da248be39e39ee38847e72ef1bcad8fbf52ef26a2f7689eee21a8995ee6f3c9e7432e762e7a3ca1431bec6e65df806d37d84c86a6aecfff929f76f6d51b222b7994b2fbe7be7096890f9d97df384b457611a6a5ca5259261229c2ac8d77c75fc6fb8d2e3848de7aeb51b8d128d9115bcc5b7fa19dbc5bd9b491a3555ad7586b09248ad62af4ee23c730248872cd4c58901ce9ce7ce8efec7ce94dfa544b2f0920681ec6cd3ed56c798d45992f016aefe9bb9d1dce9a1ed35d07b20f64d2581ec1a883d8035170b85778f3d94e7a568503cdb797e83273c3bb3acfbe9bbdcdcccb4eb7d36745ef7375532560356bbdee74c59f39f39f3e1457e521f3c38b072397c9ba46e14b4a922293f3e5bfb95dc577098b101b4dfcce7f376ec79fb7d2d37c4a2c0f601dceb2e7d694d74db185060b1b44d907b000f69ae9a4b44a8bada9596d21ed1301c883d8029b40e721ed1014da077e87b4400f68eb33443d57643d84e1663516279bf82e6efe9ba6d4bfaf7115ec01a8845e2def3c793c9e6c9f458f10a283564035087ef3cf97cbe6a9e458f1022831640369ba6eabfaf7115ec0279ebdc6bb4c6bd323b0a06746da372af6015ee35e9a4b72544c2fa2f9bf3612d9855ea9ec8f67d7ee8e9014f13f2e903706b364d531b95ee22bd806351658d8d8993030fcc3c41202c5f58b6a0625d09104801a634c23ff8df55c6f22d374d8e728fd1f991a50f42469a52f0a04c093596afa99e0f752fb3514ae1e8a9225fbf3974ad8fbf52ef2a23268864e21efd000d4562f8599e3891080736c5f58be3beb0a87df62fd0c480a79e2e7036824e1f4243c62fa9a9a9ae7de66c3558412f476735845f27e203e040a77e7e2f732efcac317d1019c75a100d4f3dbaf2ebd7cf98cf23d091622ce9dc43caafeb5598156ab2f1b4a7290812d3d31129f2ef8bd1a57e160a3a27938867bf40069ba693bfe6c43b44a7711a6de3de885d7d9b1cc7cbdeae90853e22b1447c0182f9d557e7bde22a67b4d8c18902f9cc5af3c811d79ea36446e8058a258e6713ffc7ab3d1b222b798865d8768968f69a364456f3208008c400bf22fd447d25b447f0d447daa23f71b447ccd22a3644cf733fb18053bd32ec029dc429b7b7d8840f0a806e9dc44bb00c2ccd39939aa6a2c480 := by decide +kernel
lemma r0 : Rejects 0 4 (initial 0 4) := (fork 0 (fork 1 (leaf t1) (leaf t2)) (leaf t3))
end Dimer.Order04

namespace Dimer.Order11
lemma t1 : OK 0x123109 0x543faefbaa1f70fee1fdc3fb87f4f4b54f67e2b2b1921b55c6b50f9a7f34fe69ff75eabf0d43e3af55baea375c4c70931cc7c4fc898d2634866ca48e9794e1c29c39d2f98fc6639e6931d1341a823aec6d25134f8707282691e84773e491a9144a3829c3906fe630358a3a282651b5593f31b570bf784d76435287c13ff354f61145fcc708a2fe63480a7c0de4099943f31fe663367a98d321a53a475d8d4a4c43bafa491f294040d009ca98ffd7b96b5afca7d2b5f8d31d31fde0278d70ebb52e5ee36875da6364a2cd7f98e3c475e29a69143facf8ef1de3beb6b291f4658d4c709ecf7a2394788e33210a4c690d490d486f8da87ceffd43f01e43a28cc690586194064490d2d3853d43229ec256e5a737306c52a25eba053d680ca4f613d84dcb4e27bb9d0fb8ba23ca8a4f513d48648a16d38720ff3cb5dcd4bf1fd28926bbae9ab71767668b5dd775dd775d30de4828aa1a72add493b2cc8d38700eb36d705973f0017895957c670671b69fa2fb88fbab777d15eee233c9ec634a0081f19c434fa33c085d9764dc0fe867510b0394e68e550095185e517972298296277baf525aa2a3a4caab582fbbab55f7287aa9e71cf243ab08e61cbcf9ec75599d859cf255f957d4635f9726db6349b638aa10faae27b80b79ef768df9233286a01780efbbeefbbd2d663a5a574b0a1a7d83f81128e333fa58a1d442e2242fa6cc5a9cf05216a10fbdd7a92d7d852dd529789d69307f01ce25be24f9ecc8d7dd7d496f446349ae5839983f81673ca1a7ee585cb028a1742de0b5aa885c0001d6682c4b8efbbccf2c07943520bc2178ea8fe4821a4457552693956ef324b7b324b80e7bb8c693411fde0b15060beaafebcd670ba0545c5c93954501627ce7524d4095184f1b97a40b395a19e48e560242289fc913f9227f73883dd5d6aa1d8a50e93095193ad584f750c4709887a7045edc4944ba60060818e9b87223a6e0e5ca78ea3c669511d216444fee260c2067aa604861edd300f4dc5eefbb5eed34d20b4162e94c21e69359a4812f97264973b3c433602ca827bb6bc4b7b6b957d6d64b7a5414e58db96d04e3eefbb55eefba86abdd88db5c47eee4322180fa4c356f3535f3105eefbb5eed34d65cb02a4b78789450ba1742c9efa6ca25a00c5510b80051a1642e034261d69b2679b4db056e3e29ce4f4f1d4b0beebdff00229c707265162c33c289a0380ddd8140f339c98fc610a2634829470fc37c3ae404c7131c52bf6a84861a87d43f954c9143ea1fcf6728a5130d094497597be93407c7bbe53d62ddc90c612df08fab1ff55693e279f0f94f58f03b9a2d0cde2c4a29bd9d8f5963e266f4f2ece2282569a2d2219a7a39ad16903a933c14e0f33e62032f72a76306bb43f5820e2adea716b59f4c91b584b7c23d1cdf5525bc1eb1a166f4474e897c72706c478e88f2aa72797aa8cdc0dc788f9f53a88ebbdcc73ef29f3f4f523f54258c1337a797673cbc1136bbcd0412b4d169146faea40f74b7b398edfeda5f0e96f83a60e09c92b65c7dcf988c40019c081a1102d6c45029e0677b71de063bc4aa5c7c98b096f845d525d25e9754370f2aa169c6c33a8284f6e1f42d0921e9c525e23a0c9aa60e3911e52ebc6d27a9e6bda41fa030d2895f54c083f441f28aa64514cae9a2d2219a7a39ad1690224d40eaafe1dd3e6b3cdcad8474df36295d2020a125be03f8ef3ed1579966b36b8424dae11b5a5bcb9c504c47892139c1d789104c47486c475def1b4d70fef72e591164414d169096f2fc7f239ad025be00285a43a34d3da4ad8895b39d42dc1df3568b4269d17baf295d0a95c999209943fd3d2b0f367447a524d24574f4f1bf30c9449230de61f65024936bff21e971c92dfac3f4df6230cb0ded2c61a11874910cf54531eeb967ecf4d531b494b68b66291d7298e63fccc61d4d54c7ace44d4531a0bf45b352be53d209862afd1731816a74c74cc4ae95cc3035bcd19c61b4c6d4ccd1a9bef0469d335661d70f781f1030d1d4aecc61a117863af879e1e14d7878d81fc0f94b7879e1e3d70f741865e1e318644888545a5d5fd2a10e4391ac50f4ca2a390f4a204e44f31b55354521ab67928511ceb385a00a355515bba8bb033946aad6dadb48bb33a4403ddc2e7eea8f378440c0123c7ba019cf0f052de62d6e2e59433aa40cd00269c7d78d9119a5b150c3927546bee41ee0e5219b5b6b70d583c7b5b7407e3c48aa3c79201269ae9ba1adb5b29ba701f28686b661835b8001b6d6cc3702db6aab39d5afd3f73c3bc3dc3cbf03a0f1a17f1c0369f1a7dd0c55ad6a30f887b0d1d8af196bf92de579609ff46b6e6b6e705bdc99875fdd71afa51a95d00bddc18c3298caaddef7e5d31d0607e263a2428703e50fa43f27734de114b407963131d4c74564d2dea38daf1adb35b26d79461b1865440e04c379abf04c74d31d33514c706fcbdd3d840206833213678adf0533b3d0c330d7530da8c36a30c91da63a60382f4b7d007bc46916db24a5b4d6d92de0e30da869da691a8c3697d70f752bb137b398764d8c37d54d448f7cb8b9c5cb6d0a9f6d0447a90fc1ada487e0e7ccc61a11617819dcfb26387a7d371b01fd0fe687f16d735b2c778d6e10c3221184450fbce2920e2674dc2ff2adbaaba93b01f2e36383a6b60d6c01c869809f78c30308f6ba0c3430d1303f80f622886a2c0fd5b50fcc7e1a4c71891a2f5d967a2989eebabf987807dd9169ee49b380a5409ea2274f8ce6f74bdd2107c80cf74845041f23dd7dae863f59ee967ba5aee3deb210faae420ce0f4bc2c339f03e0c42414f91eefba04e825c225867ba5fb213d4f6b5a4f5065c528bc0001f75a9d4499f8071de14456dc997c997733405d37567ba422820f91eea1e57f2b45adb5f98c4f745cc731b5bc6b6d15a2c93d4197156efb945e003dd51d7419fdd30bbff7567ba59ee96bbaea33eab213d5d672d2b1b4c64eb77d829ce517d1798fd01a3c6317dd4f5efcbb320dc066c4f625ebb238ed13d8a04f6113d30f45e8be97d954c9ea4c699aea7b78d0c1f293dc44f63125fdd4f6238a098d3df47d3d286f77c9d68e4627a89ea424374f4f4ce70c4c78a39891aae35eebd57aaf55eebf0c75e922375c36eb84dd71ae35a13b24c69109101c6be3742fa6a27f220380e0351be65111aaf55eebed521a4b901e225b35c76cd1acae97cc6d342f738d42d9a03c37d0ebe40701d936680e0daad07c0758d59e1b4cc639fc688c9eb321be97c079aa21fb08ee460e7d78d5583c9b060d4068d43ae1ef03e2131a3b0decd31a621bf0f5d835086e9e3a77421ba80f1a03c4c498e89fa23a7a49e937ba4d42f69e37e51b54072598da90d1fa97bc15af2698e99859ef264edaca63660aa438614473ace168028a55456ee42d819ca295d37a6d885d99d2201ee933ddd55e7bc220600e5a3ba019c94f836efc1ba6e265f219dace0668062127d78d9019a5b150c392754761f83940f4af1e9bd370860f1fa6dd06e3c731d964024d35d37469bd3786e9c1bc868d3701835b800b37a6e037065592ace756bf4fdc54ca9ba3e64b8183574780bee74d3f68ee68cad5b5126ccf8841e32f196bacf6efe593621ff4d36ed36e705a3e33313f86fc31baca359017470680f3759407956ef7bf2e80e810dc407590188ba3863c1ef247c487ee090fd1d73b4dd35b280e9f453f2310e1c8b276efd4bcaa5e4e21a6d9b5969bca80da03cae26060379a81984074d01d33564c69efe34f610739859bcdfdd9ed364e038469a64a98da5a70ded8d7ce03b26d01d8d535123df487face4d6cb30c186531a407639562cd31a66617cd3d6b02c7194eeaa77371b06ef1963b2d379a6e31d9240798fae86fa60380de448880e01e836fcf73acdc1fa6cf82d106dda6e20db81826a8461134569baaba93b06f38d88ad69b0d3600e647f31e847728e5340618fb71b647b406906e36b473c22203480d1221a875d0ddb3f0d3120330f47b39e1c1640731a1ccf0fc3867298e0c32298e110a398e633c9424450bd7685cbde09926ab7949b9909345cb391444f53ded5113dc37e1588a5efa2e93d2c2cf7635a18d610f01a21c26237bc07501d171bae37cd9c6b66a7b87d5388f1622567327d374dad80a6d662ece8bad174d340cf8bd50f63fbacb55c67d3d9ae1f06f7885d10ba6d6ccecc00d17bb9eee162bf677cc0f945e945e945e87597e317522f522f496f736b24b7b81b46044b0b13d27b94f2bfa186f672424f53d4f7f244439296d6fb193d224f533199c1a9b7255eabe9dd6dade4488dd700f0ab37bb9c3ae0d5bdb05a055b9b5c0ab703289108c2228e17949b9471893df672f7635d8b16eb4977b48abfc223a8484f513d44886a57d576cfc34c4437e1cc75531c9be861e6406451af75ada89c6e03f0d10a330e4510b9d5339517871af79e1acadd7a289e1f87a35525226e79851cc7d3091042f5d43642ff26ba8c49aada5bc3f0e636680c8b75d568b4f6032280e0398d99b5d5583c07c4ecdaeabc34430f33dd21701fba68e4d04a2ef8e3c9fe1291c2c4f58b86188ce499cd914144ed7c2dff8688221ce8c3cc667da3edbe60b380cc3cc2774469669cd504c450bd750dd0bfc9aea3126ab696f0fc398d9a0322dd755a2d3d80c8a0380e6366dd75560f01f13b6ebaaf0d10c3ccf7603f7489cb4d9317ba9ebd9a319e4ff091767313d4f5ade6186d33926d3645f912358bbf2dd7452f0d13a5e9e8c3cc28d1d27c5ae35bcc7a6380c8a0330f331da234b34e6ab1dfe20085eba86c85e334d75189355f8731b3787e1cc6cd01916ebaad169ec064501c0731b36ebaab0780f89db75d57868861e646bc5774f1901e33a9fb9879901916eb49c30e19d40645e1a27ba93442fdd6272828db5d69b2a27476f7fd1aa43239848a473355fa7be0f4d6f3045248c36d755a6c8a0a2263b324c450bd750dd0bd27a6ba8c49aafc398d9bc3f0e636680c8b75d568b4f6032280e0398d9b75d5583c07c4ecdaeabc34430f33dd767b6baa80d4dafd5af66d36449ed15b5d540696f4f59827fdb5d569b22c7689e1e4a7acde18ab4f59b4d9174843d41bad7b336baa6b7988622630098dce6a2c := by decide +kernel
lemma t2 : OK 0x12b109 0x7dd8d7d2ff7635c7bf8f7f1efe3df946d8f65d689091aa1ab8dd0bf778d907f20fe41fc83f80b41642d2bee80b01658f48a4d2b40ceceaa60749c2316f32680167cfdcf540257ddce642e02db54a89bf68a19c9cb1b0ea908b260853926f74d1c8b5464afbaf55cb24ac3415380390590bf749df7445cac6933dacf9deee57bb9eee31a4c4925133ee81299811a689cc3367533b834df65bdd53498d28f77b28dacbddec9337bbeefbb74e88bc4a285e9bcae9b98c1da6dc100634dc69b7071bd3766f4dcc6e0d360e679b4db69b0774903a92918a1a35f1bb5ff296921c935161429850a6b3f59f4392a2f7635947ee94762c931d30cc6bd47d1c51b53571b7bddc1752fe0f80f740acbcfb01e40d088cf2717bb8faa7526f77dd023acbef0485eee46b7074267bddf7472f2cbec07dcb02682270723e7c16853e7be108c45eee3ea9d49bddf75f3d1af6bced6d1c7fe05eee217bb91ae75426069da7e0d240ea351bdad0022e117134e6d3937bbeed43a395c32e2f771249bdd69957c938db1a9e2c5eefbaf4d0bddcfc931472287bdc4c780901f80028ca34aac946e7331474b2c9567392bc6cc1d1c30f626e928feee51e7bb46a7648a3a6628c8a386298d651aeb598f923749571be37c6d26c61118a3a28e8a88a328eb528f4df1298025264e62886a2ab7a2fddab621fc43f887f10ffc2c45a8bd57dd11622ca9a8b83386a47c6cf7432780cc9c68bb5ea80aab47ffbbc2db5c2c214b2f77277309e38e781e0ca77219ef75ec91767c90d76bd5054e00e116a2feeb53ee3d9eea2face4cf68022226e4cbe4cbb9a12c5cd592391eebf3f175a8a67707bb064d6c227cf77ddf76e9a667e71bddd1ac779eee8e4468b6b6b6dadcc60e6b6e08030d6e1adb82adb5b1b6d6e637035b0733ccd6d9ad83a0e03a9291b21a95e35d5b14fe29fc53f8a7fab786b45a9f2b4699192b20a50a128ca3e373928da910250914679a97d8856bc9190a3a28e9825094e4f352fb106d6494851b146d4d5052850a50a186d2972ff4bda7c732466398de66a23ce1c4680e9b46ba5fbaf75eeb222d1d56501a40686f99ea9b30b41c30da9aaadbd34fc2d45c4588bbcff0087d4e6d5d1f04ad64599383e927ee9a3e22c9ee91c3e012637019c20e5868f9021e8676ef64b402555e4b461f88cea4642047371ff30b618c0f740a653b14c9ef1a060b0f6f1a7fb78da9c18fb3df7242d000d35e360a851022204af1c401635394d3f34f8e7999c7fc8067185620c467a69f85f334e1655ab5b47772e6a7ba43b09e44e815af0b647d4529f949c2c9f0131a7f025cba71825cb2d071d30c187e4086f0e44da0bf88c8f763da9e9dc847523210d60be87a025f6daed78604bc45b98ef74c5009d159efd6b57bb5af698ae9642facf14905a530af93adaaba6e79b1d066828be7894425c35e9776d256bd1a62bb5e190e2c327126f61a3c41677e3c33ddf753dd4429c2f85953adca54d3f5af61c7fc8875b730efc7f6be0309181a769f8653c45817bdd267e033c6841164acfeefbbeed4632daa3a4a8dc834fdebdd98849d9c18c6046abe6ab5b3d6101e7252eae611f740a65388907a1ede34a49cbd7b944b29ff38220489f1fba22906ea96dc89977045ebdd8d4e4834fccbba65dd8c4f7c76506f1df2beb6c41ba46c9163665e1b2c7ddf7513ddf75a513ddad7fbb5af4c77114d36eff5ad09bce4a12cd9eefba9eea214299776241b77e71944c328e0346b795ffed051c1c22278483700156eadd5b1b794f6b781a6c319ac89556739468bb6b930a34b49ded7e177fee76612c7be4374ab36e7942f6e78ed161ce50e7235cabb108d69a2991ae35c6b8d70181a68d6588d1aca359043e2373cad182d447d1f25138983326474b5080ab3971ba837b38e283c09583d09c7a60de971fe02e3fb6633ebd21ba677ba5a5ae758ce4a563201ce6f898894eb2a448a7e1ead06da9d528d4538dd3083e40fbc4d67d7a118c647cb528fe51fd2f2d2e8f8956eac9e5a8d8c51ba3d5bac6ca58947fad7a3bf093758956bc90b5b26851d45b85037a3a03a4577c49b80de806fc612798c97af486e99e791f3da6df5391e327c2b6b2736b2a44187ca2b41b6a754a3514e374cfb2341dc5f608316c018bf61f44c5ac86e99cd3581a803c06e9c45120db88d3b7c0a055a06b5e809af26f6e326a4eb5e41a6dd5af2441360ded241c6ea0dece38a312c849f02c4d22b5e876f90386e1893ec4ea3874d4405c7a60de971fe02e3fb164cbbb19f5e90dd3043bc3b8a930a97a14ea2ac0a02ea846cfcaad5a0db52f3cb5c4d7e0dc0431bfccf191e0db19ae0748bebc0c3808c641bc7706ea9d920d6bc849f21ff7cd6bc8a3f39986b5e9e4eb5e876fd93487473b7ca65f3309b0d21ba6b77db595ea2ac8a69c63b669cc76d506f2ade3b7c1485227002adf83d214119c861face755bc7bbe84e3758878df86486eb10de43546350ebf1bab757ffa3d9c42c8f75a50fbb8afe4a24f7af27b10e4a6ed296251bc68a3432c4e27bb490b8d68769e9e62803842f99c1036b9c97e891004ecb28b9c990f0d04d28547dd1a7c0352c6b83110a8cc7fbcbac10c770eca2f7799e733cf750a93f7618cc7be7bb239239eef8ccbc630e5ce1c8020e5a9a1a50a0abfd0ba163ad46b6a1695aee27b85a2d3dd166359a2d2b75927a58cdaffc6ca3e36baa171ba4f0f0a3c2ab756c6d8ea0891acb55c146586354ff55e42b3c8be7c98ace9512ec9fe43c51acbfdf8c075444446881da419547c980e6bb9fefb10eb3cfbc5aac9a75512d4b5a207688ac8fb1e6d770b69ef46bb1faa69e9d5cf516a9d3158f146b2c31001a702ff4c67898fd5782ac0a45755d51adb5ba0c567567a4b7bb3d022ea5a38eef1d0384107a935d29976c87a2359607379a35b2493a80441c00a2eb5059080e41bed52a74de9b4d374dad893a7055b06bb852afed34f69ab62356ce734e8946b2643d9cd7721a0b1a35f1bec8e4a8aadf4c13367ccf9593515d9d12fd7f28ca89f941afb6a8b2638d731d9361d6636a6a80e0380ea03aae6c9eb349bf0197db86b093514c7a2da679944896bacdf8f55d41f0ed5faecc605a9d31d331abd57e181ade78cef0da636a417c1ac6aae70679b20bf190d9fa06443c3c76ab6698f088c31d4c3430d0a68c34698e63c98c8cdf03e30f674c6585991af8dcfdd09517ba51c1342851b5521e369c6d10a4fdd8a3c87a27b9512128f21eb5e931d353378702fcd75d842e8fb6b98752fcc660183419b0c9655be0a6e67c27bcebff86c86f2b0b23b147451d3011563a800ca0bb695785615618edb271db40ab0763b67d94d451b4f4a03f87851e6ab6226f6728ec9b63b7d54d410fc6d0452a89544aa0bbc277fd499499483618ef20d839f3363bc2242f033b9f213de9a4603f554aaa2daec770d6d30a3228c8846330a31d7fc3cc886a2c := by decide +kernel
lemma t3 : OK 0x1a0c9 0x7a5f42f0dfd2fa1786f98f75d4c64d44d45a2e95fa5fa2e95e5bffa5f01c0639669b6b0a03c30f1ab1a875e85e8b1d7feffc3baf3b394c58d86fa5785ff85ff2980ca63c662ce97d0b98f75d406545a2e95e6398f72cdbae6d80f32a03c6a6998ca6ab4488c3ec96635166bbaafa5faeeab0f7e1efc3dff8731cc7c4e4d31d4c74daaf75f4bc75d13c346f0da636a8286a46a43742f5d43601fc03f807f00ff42ca53b39cc93b295150c48d86fd5686fe3ff64724d449060c1918353190e49a8b5dd57e1f87aeebb44f1531d336abd57aafc3dd63ae94cde1b4786d4d461ebba2d05e910ce4c61987ae9879ab452b93314eab2930e95ea218c32aa6e694e08bc3ec92235168bd7547ff0a1c51c8c4a57d5781f9dffd151c8ac4e97c18324fc07839c6ac830749f3ce91e93ad46ad1785247f9f9136a407a34f9c697d73fe203cc0fa1880eb20346aa27d311a875d0d85ff85ffe89879e1a446250bd17a3d9c2cd760cdb04a619c923f23127aa3960e9ee34bf9d2840cf4f71311a95f55e8a8e620eb9870194c688619878513b34392a2a17a2ec1cc3c2ca5730e63669360322dd755aeeab9b56da6a4f775bebf31a4078d520f9861ebbba9327bd9cc30cc3ecb35eb556cc88f5f446a2c4 := by decide +kernel
lemma t4 : OK 0x9089 0x1d17b8bee5e31ff4594afb5434f65cc6bed51c7994191351644bc05e9df33405d0d855dd66a296f68a63de5f6f669091868c5411a235112bfbdf830703ed22eb3618f7e14be8720346d14ac46aacff060c1d18289ee27b8938588c66c10e6f6f30e34483060bb3afb41526a2839301916b380f89d97daa914491cc6a2c4297a0bfd7a0be37fe87acd4523ed765ed29a28c9872454d4422d15d0b8be56e2f717f8938bd0a83c7b78d556c4588b90ec9da84592322ba9bec1cc2b9556d5a849108542bd4f92815a4374cdfec13f541839ff6b0738d518d4dae85092be82f1d48381ee108bc750a483d2c2c642850f650e1464519649516214285d9c7daff49a890a1c66eea1f0f28a3a08e9442b39aca90e21a7243c6afa79c7931bcea839955b858d458e2e76f77625ede84632f6197d34507a3ea18f70d5b2c1da03b83b783b8f7d32fb4718cbda465f88c71a47be82697d5f57de9421d764197e4c6d1ef4a08c2383541191c700eca3df531c21c7a2f83b2838d263486a486a3d7c242c2a02e02f86fc765299105a0b177a9e1105e51eb9ebfe70f5eb1ed95065c5e2e1ace57cac95facf19d72b4d168111bae8b8425171684a24c904d870c1bd0c8711e31ef2ae784918751d9a4a2c387e9e534d254434ddd08c26ab95e334294424566b26162ce6b1d1ca3dba498f7fe6929a501da203b8a416c562b154d628098fb3439243153962914b3db29430c911c5d5b5cac9a43297b6c996ca0a19a8b4592bd0bba90822dc587b09043d84f70a6184f71473121cda57457e563ec24616f53c42a893a29a3101d4622fb54525214f439853110bdb62b164d8cc2dd6e324e1ac3541ee5b73439cc30d59b2d7d197b4a0cbd9ab65afb018bacc6fa6aa67cce983c598f3023ca7038e02320ae47bea9a83844dcd07fe9c7fec07c58480d01a20344886a696969e2b8bc7750b110c0731bdbcc08d10e386969d661ee767319e07b0589ea1c82820edebbade81716500bec37b8c88609d2e29121421ec07b49ea4423474f4f4af3ff49ede51674bc69c064479c980c88c3cc42858b84b0916215e661e66ebaa0e837b79871b2fb4538721a8a3886f16298799e1a633716e2f75d54064444e9dcc6744f0d1b75a1c787a0c8865e6cf41978e71ede6186e2d09318661cc6ccbed550644dbcd09d884a2c48 := by decide +kernel
lemma t5 : OK 0x8049 0x439d39cf9d1dfd16533ed50d359731cfb55b1e620644d45812ffe6baf337f9a1bbf4dd66a292f68a675cbedecd21230d18aa5da235122bdbdf8304cdda79d66c33af9e4e8720346d14ac46a177c18307460a27b89ee7ec2c463360953edbccd8d120c183ecf3ed2064d45046d80c8959c07c4ed3ed548a248e63516264bc05abbe02f8d89b296cd4529aebb39cca68a3261c91535170b8574262e95a73a73f89273a12079b6f1aaabc2f8588656b570b246857177ec56dfb944522a124bf6fd9a7bb52fda4374ccdcd0db560e6fdac1ce3546356bbd0a1c57c05a3a9070a5e170b4750a48a596163214287b2870a3228cbad2a2c4285089be9ae84d935121428ef5b7ed628dfab6d6534e0878d5e4fd8eed8de7545691170b1a8b155f36f37425e5ecbb5e765e7a68a2969ad087b86a597f6d3edc4dbfedcebd34fb5b1af3b4af3e236c693af41353ecfaf9449f736365e7c98da75d2943ff6e5dcbb83583af1593af531c27dbd8fedc43cc6951931a435243567bf0d0bbf7f9ff3ee7c76529900580be7765f84017959efcf7fe733df59b6c90321b46dc3594ae9595bfaa95a68b488fa7a2e10944c5a12893241361c386f4221c478ceb97a7f84918751d9a4a2c385e9e534d2545843d8e5a7352eecd609a31686634a98eb6dd52bf2f4a32db69f70c36a694fb69f6e212a7da57f90a5128b45fb4983d916632aaf6730e95d56db29430c9104329db6c896ca20c5b5b54ac990d16a7d62a742266a2d168af426ea4270b31652e12094b84f70a6184f71473121cda57857a569ae123097a9e37ea09745346203a8c49f6a8a4a7c9d0e614c44221d168b54f9185991dc3586903dcb6e68739861ab165cfabced28bcecd4b2e7d80d036237d35133e674c11b663cc9772ee0d5fb9481c5fb93af54c81c226e50340c4d8da26f09d03c4a480d1a20344886a1d74251c461fdb6f325da234b4b4e14c5e1ba8588850ab32979d9cfd8589ea1cdb65284986d22377b26ed1329f60ddaa564c53ec22289e50cfa52ff214ba4f52118a21ba7a7a48a8190879459a2ca775d50d31b4c3cc80c890a1a2e12c24588405e61e66eba40d03db799b1b4fb4538721a8a3886eb675e75e75e63666835494f87ad224dd6870c3ecd20644bcedcd179c739b6f30c33168498c330e63669f6a903226e3623b544a2c48 := by decide +kernel
lemma r0 : Rejects 1 1 (initial 1 1) := (fork 0 (fork 1 (fork 2 (fork 3 (leaf t1) (leaf t2)) (leaf t3)) (leaf t4)) (leaf t5))
end Dimer.Order11

namespace Dimer.Order12
lemma t1 : OK 0x1234151 0x1eb747757ffe8d0e6142c4696d252422c0815163ee49b39b540f71d347c81100281804bc5460e0108e470c809ad545cb9ee8d2c26c48d235d4cd2cb1a59788d3ec32c9c5f20861236a302a20e315a1f7e31762d6d9c3d81da2c8c62eee630a34cf73ef54231280240d31622f12fd468b23625a1e897e29cc9ee8b6972374eb21a596127a52e9e84fab90e4f4b01dad48d89686a4a0fd8fbe9c8b8f55c0eade72a421a5b4bb14b52d86ac6965e38f058b0809696862d0117084b12d0b5aa83d80f602f390022c08162a8933f1e9c3f2ea6d40826012f151838042391c3202545f61f4a2e432c65ceb5432c65ed3d52234b6f6ded46997dba9a5934b6f6dec9d6f714cbedd4d2c9a59273371e670cbfe0e2e4cbff8d84fee61f858fdcdecaa3a5d81510718acc5742129967f4ed4178f809d1605aa474f42da0b649e01efbb1a13dd16d2e2dc8c24f53d0949c84f4b1a5a1093a606834625b78f6a5175252170483b36aeed7f039c97fe16fcc660bed2ca0e44788f9e799320d2ca20242d696151e46872389c723a99194cbb323200b5aa83d80f62f5ee0dcb1366096343d107a8c31d57af670d3c16c807363494938bbec9cd503d73a0c03d01080717087b94f0007177172a7e803d8449769654fd007a911859ba3e8ddd9475eeddc10774711bc0c1eb9d01d1a6503bfc1d1e24888c746986cfd46951a66cb11167c96866d0c9659c4d46d1c1da71a3e91b23d8d64035568a07a9118cc3d4a8d31c5c51e83dc431bc87a951a65e5ec0f7f113d83f4de7d4cf31a89660748d4b88e2dd5ff660727ba594b2ff6214515112d03bdd29794dd49eee53a4c8f63d08f52a5baa0e8066801ed6b906d47887ac4626c47111ba232c88caa30878bf643e6b4784083ca5cb32972352d64a5fe84fed8c0e591d681d1ee96367dd2960576283d16a16c44b445a8d4f64779c8c3232c998c8c8225a2b89a006cb111674974970246d3de662380f1736646eac49724336824b90cb6f714d90659096ae9a6f373e7a459c302c7eeacd14a0f52231987a951a638bb53d07b89254f659fba99934cfeefba16d27a42efa6253c6bd7b8282d8dca029afef49987e9090807bf81efe2546e2e61fac9ca8f11a5c46ccf55e391b9686ab56f5fd38d5862bd7b546951a641c8c0b91fe5076c8946ca8dd5ee941fe783a5a91b09fd99a88d8964d07d4764e5dd8323abd7b37ba5d391d2eac8c7b4f33e4641517af738a0007a1edebf57af6a9600e707a5687a4ee16cbd7e3819b11ba7a7a3e8f0dc27a34c66fb7a34ff533ede8f3fdc4c40d70d74394fc6eb70a7588edeceb3c7c70d60cc6f7260a218883250991b57cb570b57c40483237ae1b4cc984edfe20ef0db3d521a61f6187d840d71f6d5f0de6773081fe80fa9d19430fa9111ac7de8ffd83d184cc041ba37464c3ed45aba00506049d837c9a6ff522289fbd6819a7faf03bd7ded1fe847fb0ef3f7b004075b6cfc1f533276dfb6f9e6cd620026e61be271bf69c47c374ac3594181837c9aff5221a561f86ed57a803f0df11adf8ae9fa7a006c93c83b65f68edf076f892a9adce9327fd6946860900587e61be248738fa90d4d6d780c9a6ff687d41f5317573b46b12ba369a2e1bf73841d83d69ca76f70005a1a625f6fcc0e60d70d7e909acce37e04c429a39ffee13b1887f751b8c461a01fee1a0e7013870b12ff6bfda6167bc893a0a6aeb7eb7697e7e25623c86621880ea0b028545e9f1cc5d87c021211755f033808485bbd425b78f079b5c0f2d670cb911b02d9230a0a4fafc7840320b1c8154761f8c5fc7820cb2c17c126bf2e68da788417d8dfc0f2622129cc8166602662265c00060ccef3744c8011bb39df6e9264f11056df5b076fd50725bd6e41a283901aa62f4016a826c404fd3457f8ca042daba3ed3bd8b1fba22303a67c147353fe01dfafc9db469f8d87f8ba63fb9d109394ed5f800c3d05f0f174058893849b57e16afdc6230ae0c6ceb5999b3f256678c81049b51076d6f5ec826c30120e7f11978ffee04fa5dadf46b7ebf3856c6b7d265d32e7400d3f8cca8fe37fee05bd7f493949adf73a035ca1dc0c37cae3741ef107e849d2197fb52191ebc4061bd62102060dafd7e31c399a01fed4cd3433e0bc048a5e49210e5299699ca996a090c76034b5cb14f18b4f5e0233735948fc0fc72c3fc9943961fe4221b10b10717dc66483fc0406a901a718899ac6acc344f9eb09c52a7d1621c9c1e343c9e265b04f002754f03afc11838b94e46c723a7fae888e2d6fc6acc115981eae0738bcf3310b4102f1b4c100098825e7c0fcb62dacb581e2e2751ee5935ed862935e49af899738198f5e46f57fb821b38051b39ff7a40d88374998000837c3799e35e88409ca7fa9103ea63c713be71aef9e40fb25084277a8306192c71b1f6a3b56cc980f1a6724704301e248fb0f69406d787fbb0525366eee48f1196e1631dd96c363d8009a4d123c75fa5ffd3027e567dea42752622141e35f08fda02d4008f7ccd31d2b622b56fea6537dee99488a7439854686237df0ed38f5a0932edf7c0149970001ca75677039d4cf81f33c4dadfc6726bc8e98044d7fb4cc92a4fd8f7327880a88f1203b9531d19249d272963949c5ce0887297bc26b9ca40e52a7ca216a8d9aaa69f1effd834000c1a11001f26d1e2199a83e4a027b992b6642264221b201fe3c210dd00049a7b4f79324e003488c2dc4f0b04013d0ff8b5b51d03b1f1f90b4e1fabfe8109fe0125301b59b8e1726f1b374ba369f69c9d8cbb5d15a994994df7ba230cb3c0b609e09397af86766e8f0e863b3499df7846fbea65d1549970001c260e765396aff70b5f3559b81a8ee332d6fb054cba65ceb120b7019ba779818ff6037fbd406d01e406dc6c0018a7ce57fbfed8c46ebc4d2c43fd03104201d5235adf66ff6a66999c7b9a9bb1a68a6e7a9ca4f645340799bd7d324ce3949adf738124adbd7b9e74ce394a65a9a672ab754a694f1b75a9e7e320e51e24d526d7034171dc619aa5335583999c4694ccc364d99ef81e63e7c9e15b5ea9a9dc031072fd3b95d3c3b069d4d4f81e60799c592fe6a660c3e441fd561c9988e47ca70ca7a674c12722b8f016e423c5702232e9a6035564ddc6e004191c999cc835586c83e9afd62223dd3ee5aa035f2f267af64c129ed461f27b25c88e068bde8061f299cc99884446ac37eb7f6679c2c4773d7028610c45f328ead408292852183b90e450923df46125fea442128e37fec1e8c03d8088374004245d1f47a24521f64bfd4c07704f285d1e26234bc2fcf20d70d711bbb874e11016c81358fe789fae3e6f72a77b388841c90588de330788b188957cf5b8c42da5f8007d0f7f073b998fa4cc5d1f4778f94f46859d6f59d1a1e8cba32c469706fad3fcbe94f79c38331959d99adaeeb56d7406423dc7feef614a030deba3ca8f0915d3505d5eb2f4d3a43a1f4a43a3b7c0406b9621e2ff69668f8479a0c72b97d3725804f06f5e82e905d3884395a6689a5e3959cb84f693f83505d65704127c22e845d08ba1f4aa9f22eacae729595c0e310e52c457d98b0f2d2e9a5d34d38be6a12122121412ce11bd91bd5fee086ce016cf391f7a40d8b57472c0005ab86bb978d7a21027283ea447fbfe93bfe944e7fd208cb69df35ce1369ac4a4ec1329b87949f4f549b87133dd06460dd13b5c5b6467225473e85b4251cae713048f6ad817ad4e74d280ed5befd8e1d980427df90c4c1e3e1e206de074924a9a9db5cae52701322fd639c28a13dcadde838a0390a0acd8e16b13d1e59320313c2d713a931109aa33a3bda02d400c38cd259cc1e3bdab7e4e54f577395221093ae572959508949d9613d5ea49c7f02395deaf0051cae0003051677039c1e87b4d341ed07b51243e9330e79ef92937afc341334e5672b33bfd4942cd41e8f22b13a8845e4f943e5efeec83e5723c051a99b2fb5dd789a5883ce54f7ece660021e9a38013ae50300e54884a7ffaf03405ef7af73ce699a20f71cb8443957b903d96d9c2cb17af66712be81928ae62198fd95d65733569ca4e54c729124a6661c67203e0e22c88a700c442389ae6a7c3d872c47e3cbd64b39272c3971cb117ac9ae588d27deb8124bbdc0226440e2e06f2c552f64b9cb99853a7cfc44f3da5f96de8b6f67396201d5fa4446c37eb7f66138581aff9e8e45f9f195d2c1ae9cfcace8fa3667e616be44acfaa4774e63ed37bda84848848305b384a477767f1a84a25d18fa3eb0fac3eb574656cf94d17fbfeb7fad1eebfd68f745237a8482490251746b0fe8e59e3e5b05fd65747d1ed3aaa672202877590f23da486cf55047b4ccdcb33e81d9c7d29f9877601d1e747988852f717af5f2e5a6a47176972d524a4d13c4422eca52fa0f1a90cc3d4c916cb817950614fb396a9e447b31a5c5505b4bda72862117c8f1f4fc245e3988af74f0b4ffe91613ce1d43cc69669cd501537ee5aa0207f1ece5aa50f30088b431b4e4c06430f598b5d50064505102621eaa8db85acc0954f40a4dd8f94e668910c8dbcdb597afe41915ebae8d9991c3cede644b74d357ba48e91ade4904a677cb4e69ab8dfe4fc2cc14508148209d899b9e16c4b33db549245d1c18b40a6374707f24c9245070bd19510606844b34e6a82dfe63b3e881effae8fcc93134b507e2a3f848bb39894ff31f936449afde717f1ab98d2cd39aa0f47db26e5a6aff589e1eb3643dcb5532441e86a40180752d99cb54d5ccae7a258bf88e8c0d400416e2e7ae82fb294ee8c48de8461eb307b8cf4ee88a245d9aa1168ae52fa0f1a90e73ebfd22d9702f2a0c030f5987daac288a3981ae8af74f1986f2cf58cf21e67fa44040c87980408fb55fe9103b44e8c9da416d2f69ca3a372d4c95108b9b600e4d68d501fd984bc70b00e33e80806e5aa6ae6263f9f7250dcb553245051131d9926203d90f350f59b3adf99e9abd2ed934c7aeabfd22752aff4bb357391e97663b799819153a06813a4eb96a9e66832cf02d8ab96a935ecc87338dc334e8dab9907e1e8a6a9ca8528669deb5730a599448b72883e86bf23e3573109db72d526bd9985fe9772d5027ff4bb96a9ab9932441ed15cb541eb5bee5aa6ae6487650f5996df72d54c91187d110c4053005d5ce6a2 := by decide +kernel
lemma t2 : OK 0x123c561d1 0x28efd3b908d69f1f6823485a7c7da08d169f1f6a0330b7a051de224515c8d4457a4778847700477426f51dcf5a1f6a30fe477e36bcdf50b0f0776a8ee87b51f612826a161e0e0c64ae90ac9726ad84023ba4964b07e0a5a481924a136bfd39f4654aafd29bf256781e34b9b07caa43490d21ed449a8477c274f98d530da4cedbac87145f84b52195073c81a48d66b7a7908e9f44784d14a153391131f6a43290ca9ed8160f973a90d22219d486e877f937d09293e2093d157aa2bc4865219574fdb56da26183e8b6fba801b5ef56d780336a434034582ff0df2eb724672517461eb487ad8ebe80f5823a3e8eba3a69d772a767113dd38735e581835c35fa36229e8d8b19f5d3d19746404c4298a7a3435757527323cb53aad6b7475d1d303dc1ef845cb1cb16a6aeb7c37eb7914982409a203ea8103a22c0a151ce64e62d7de01a7045d57c40f01090b77a8fd78f0796ef1ab47e0527d3d308061163902a8d7dc98af4c11a7185f049afcb9a369e2309f4efceda1622129b540ad58099886ab8000c16aef374354006dd9ce93749f47c44169cabb59dc96d6556df5a48e2d61d310fd50200f1f8550e72494599273e8736021e02b86dff12500e5b5927227807dd184f2883b676e99f009e6486ff9b100e7c40fb8f3c7c57de4de466bb65dce8831827697e0184f2278f35d00c544fb6b4f742c4458e113b15e3ffbabdfa5d6df49cfe625b7d1aae6ab9d016f72661d7d75f540b651e70b6fb9d01af95241d6e54e3ff77bc5fba0bfc40747551d101a86438f7e6c46ea04e7bba10321bcd5f821a43a6ad311b6522e3971aacd5272e53559aa54f4ff36cf2672670aa3a6ad135123bbbad8fa03c08b6c6690f4fdcfe6a8282f81d3f0c70bb46107616a30988507b55cd96d13c355c1dab9c0cdef43a3bc95b354184011df8d490342a8081a151e4f9abf06923dd85498aa1b5a9eefb924784d7e323bd4874d5cc9d457fa7d30d6506ab3acb3a8355822f5c7ca48b5356e51df1a9f5ba141031d6e921aebfc8700e28449ac93d494b35130ea6a1d8c05bc163f070e06aa444daaf74926a9fa7f4ea9c8c5135a946228668c4f0d7f66905b016837ea4c0622527348ad5086a84454c6a16be0873519f3d308b14002a7eece98fc9392dae8da7da727608b9b9aa8d544b774411342850627b43340b2b57838883b57352051cd1aa96e10d577068d570001a87073a1996b5afe3859a41d4ff57e41392dbf0d57355ce7a02d2066e93a7e43e8730cb8d800315521c876311bae934b1090c0c410807548d5b7d9a43a6ad33088fddec7a1e2f7bd7b96586a92dbee73d00923f7b2c3971aa56586ab53354aa9b5d41ffee0513ee3a0f20fc1d45b2b040e469f899c299cecb36eadae0682e3907e4d338d5a2a90df04eb65666ad354912508a51fc2d3be38953be71b4ef4ef94ef8d52a77c46ac44122446 := by decide +kernel
lemma t3 : OK 0x123c5e7537012391 0xd963569a7c4d8cfa388492ca492565b2b9ae5c8b2a459502623ce0e235373360b3830988f314dee9c13104c47511c47893dee377b89311d77a934d11d77b926f222c6af67122ca9165b29d322e0064791e1d344b7a4b74391cc894092dd1aa450c8c308a5304a74f3edc8f1aa96f05c2b76024b71e6d5e2702b762c4057120c544f44b7a6209a27b64791a1c72e4791e7abe474e526022493e6191857abb9508154684015b713cbbb05513fabe0364791e3c88723827688d04b80d5fce47911a4cba23c0ad2a0944b963fe8022e266090e47565a8ecd0c8e815b7abe69503edf66d013cb67968da572164744e74d0a82723ac8e83d5fd5fd5fd5dcbeae0484487d5fd5dcbeae04f213aba77aed2bbd5c0933000b81e9d95d65077b3ec57753d69a4e := by decide +kernel
lemma t4 : OK 0x123c5e753701a33d1 0xfe := by decide +kernel
lemma t5 : OK 0x123c5e753701ab5411 0x386d25aa8a2d9656 := by decide +kernel
lemma t6 : OK 0x123c5e753701abd0451 0x350fecfb595aca007f1d20b69ae2b4d537f978bf00a6ff0273c1656 := by decide +kernel
lemma t7 : OK 0x123c5e753701abd87491 0xf03d94acae667f8f27526 := by decide +kernel
lemma t8 : OK 0x123c5e753701abd8f10511 0x171 := by decide +kernel
lemma t9 : OK 0x123c5e753701abd8f183551 0x171 := by decide +kernel
lemma t10 : OK 0x123c5e753701abd8f18b0591 0x923dcb86a66b1aae5cb6726ab6ca4da54 := by decide +kernel
lemma t11 : OK 0x123c5e753701abd8f18b857611 0xbceaadb22e3e67289225acaeb6dec529039e60740dea684995e2cb1123a547513f2e3cb1a5b4458b60d505ef783ad2b24483880d734280d528295c566b042381da7559d52780d4b2a6a32f57efda57216951d63462c6241123a57695c8f6e949dfafea3389ad13a2a9af54a0242da79e420ea9400bbd714a143837215aa34a8416d449695ce82f9bd02b00f3748fe79bfdbf1e5913cb6f37a7964f2c11e5b07eab128964dd6ca99cd6dbec51276fbe169d37b165c815c0042e4671e782d687d89685ab1d55f59b16c22d83390ade22d845b08b6411533af96757d904ec056ea82b805970627d85fad3c4add57259626cd597000859702057c2ff13d4b9b4b348ef6c597205700108eafea0ef53242e627b024cb55352b768b640d5808fc9aed9a318984d7c22f2ac74057b0671265ca06bd52ef08ef6072c0405ae5c73940a86f536a6e624371ec22b82cb1330320ed0c83b4e5872c444b91dec0559c0b596710b9cb074c2bcbe53e633833908b19dab6ecd8b610c855715412dc2a82ce529494ae52b965dacb0a50202458fa9a3562660e98ea74c9ab116c082b2249deafe7dfae39aa0acadd89f80ad800c56565ec8b7a6e02b82a845b628b604fa9de6ee6e3cb07960d128104857960cf189618d59627edf135f6f8b74b2e40ad89e5a79bd0047eb2997f2941d1300eb2c2cb81706e5e0cb9e415bbdc0cd2970674e23cef733830b523f981c1c4ae3e234cef714a5a5770758552b2c2940b4ae796c1128ef3748fe79bfdbf1e5913cb6f37a7964880ae22db9b2ef816a602b68b640ac02f1edea95b815bb50595aca5013658096fba172e2948266234a8852ad6950aa01134a52073d1a93aa46312863a582838ac4a2591098a1bf6f4431897396165c165c8815c59a00e56b2941160a5124ec894 := by decide +kernel
lemma t12 : OK 0x123c5e753701abd8f18b85f3651 0xfe78d49cd29930d2b37075dee66952a9f8d639d366e0d0adc1d7075c19d3f376602e0ddc1a024f07505967e234988e8a2a911c4780d11d6021e349dc714049ef7a6230a02911d03671a82ef79e48f6b90854283a09d36d227832b3432b351def1a0e659a2752413000a058b1a5b6a7289fec891ad2f068701c44e85bf6fc796c006a5ad8796d12805c04d239c1a1ce350adc1a214a0b905a0716ef734a45a50258fdee03cb60468ac4698f154208acb3f11e0513bdee44685e370bbdcef49da4062751c623ce350a0485ce0d2a23fce24b7e5223439d3dee77a8c02588e23c88d0223ce988ea2340a03729c7edb5b000a68f91d424c469c1894090b911e1541393a92188111d530e3734bc6f7b9a54ef71e5b03418307209d744711c478085ce0d208eb111bb8340e0dc405bcde7210b11d77bdec4740c4ea447511c4711e344687cf3a500b123f11f0744e0485c48f814173eded054796cc1dede7bd421dea17dbd833834388542b41700a41683bdcd2938b16940963f7b80f2d811a1249de0ea0ada540724d638706eae360b1a32d1c6b9c53bd7066978dd2b026024f075c1d77b15a8ad6959274b9cfd2b037074938180534a9a56202e := by decide +kernel
lemma t13 : OK 0x123c5e753701abd8f18b85fb6474751 0x7f21b621248e582 := by decide +kernel
lemma t14 : OK 0x123c5e753701abd8f18b85fb647c6791 0x461e39816640a0520882a125172a30f0c85482852072e690c141c93335ff79d625d51c4148aae208 := by decide +kernel
lemma t15 : OK 0x123c5e753701abd8f18b85fb647ce791 0x44af0972b887ca125acad39de58d49f13221571e47af0249d959d72dacad3bca625ea9374c141d81e540ae99db40a85d81c4cc3820c5e9d54a4e99c1798a949c1058f188ea45862a31abacbfaf98a949c104c084a59cf2c6f2c74ea7cd05779509e57cb78e4ef2e37e619ca58d6358f19e58f31630297971bcb9e56493d6ca5077972249d057104c3db3c9d72172c6b189392c790572c791244b1e03bcaf1172b33953189040873e622fa647cd0d998f2bde582ba25c490573de5fd1deb914a4a57294080a67d5528013990a141d491636393a91bd38e9cbd539036a32b959872964402816a20e3454262a9683b515703021b8eb6791aea4299fd638254aa5af5338b58230ee1d69a00afb71d9f588ed50a39251c32fb2a06bec47115883502bc0573aaf3d495c22994990d4731254cbec2815f39aa520998877ec4d58bb55c90940d4b6961c0d7abf321a88c51cf35f12ccc3aa9e65cd077e4b6bf34c9154a4552072314cc43a821f0c894b2b95217bd4895b8ee49919ca81bf990a7084ae028940aece1daa2ccc39a552073113ae4a999cb9707572e29494a441011dea49457f315a6367a455291cd22251d6247245884a30f0723b5fca392508acec259187eb425c851cf3d39dc74ad01512b8e42595c92c9da129512a25699c4f16b0e816758451a629988718e454d623e640d596e64cee24ae217203b551cc89395480a02299d1cc54115af94b2109cdb64467a76d826842efddebb12504bb8e46c2552b5dac8d4473dd9a5735f64ae444562b15c8aa345711d092e0e352825c87bdc567a56d2b177b9a5488ed9d19e0bf677b865792b465671958670cb0954ae61646a0ca658295a880315a769510cb230f41fc33865288d2a39a45a0e414562b452c794ef71c05034ae65c9138abaa489c14b9b83428abb83aa204a67fce21afca4551ceccc736d19c78654a4c33918ea5270946720aa50bdea225bdea29414a44e79d5035673167371f71c0b15720ce015e4a52931206b3aceb495792b4c95c4942823921f65692af92b4d1952360a08e0e68504751881b9e51d475f67c838e428719c3e633908cf12e482c4e6951c8553995db60e21952af61959c65632a19627233865624ff8d2bb4a9a54528391eccace7cb8b8f4452b86734a8a507294898966d9f53fa924112f0691204b388527150483b9d4c4b539deb910f7b88406d0940df2e3797225c8589c412d2e3d22489d23fb075cc2be02717ac55d1540740b00e4fd23f80d5281229489866450d22c5903566472a5a09ec42f7a89e55b467201d5293a0a9dea29494a04e9d52a1abd4c95c73e83b0ee6bfbd36722755959cc79f648ace642ce2cac83a55028aa15409641d59c591297ec59a82c838e0360edac8572ce4673d0aa24ec5502ab96728aa08522a915409cb296bd805fd904b39fad25afa8b56cd41c89d41d792b8f2323ab4338b0f158ae4551cd88ea2a8e681548aa008b9afd90a5266aff8ac15a2a885a6e9c8aa41414a4e20e68507252c943fe31c82a9c7c25792d7d4a5064354a4ca507246b8b991c7a454a45258752b55ff0ed29410671a2a5660d4093954294a4ea91959a9c82c912224e455073ec528294867194a14e8529148fe22c4838a452d02c74f4fea879ea4942a83ba50d21409d442a81151d3ed50a61d3243714a4a572940aa4a5052813a46469d53e78f626a3ae54e43e19cfd239112e4275675a32b54feaa96876ab4b966b7220b44e625d158af4e339a10e6e44b695da545283b4b1208a52249ef722388f224a2402249c9f80d52916313c30e3abaa76c2ce1548f99f35b4ed459c859a842b9670aa455059c2a91541c4d22b285272cc8eda06b9250aa05502264293889eeb0571548a0ae4fd78e54540e81b9f80dc897753c43dee201b4493dee2150e29414a008549cef72240a24827bdc89ef714a408852a9524a941cb8f427402139d46721668670c48b2344e0e48b10ce03a3bdf2a1bdeba22374475dee77a9a549159aef52d52803927bdcfb7b2796c63bd4ef5ca52ef514a0400ea9a9d2b934a84afb24ad0d7891c84522994b4a9a57391d5ec8c9149e27221a900869174a8ed2a596235194d4a06700d19de751e519a931819628435c8623ad2a77ac83206c796253bd474884a29494ae528294094a012384e59fd4a9d57a3548d6a5d552814cc5e3a9414a40e19c7554a050a0f4f8cb06a666254a010e29a74218b43e437b316588075ad6b74a8e5874695c9e582a52852b94a4a57294834a9120e2fd91afe4d5d1a582e9534a40e44d4c518234a860a5a5482a9494a01a5407137e193128ef50d82903b109e56b2b93abea0281b510ee455240dc03701db8f48eaf73c0d7234c81a05caa540ae4c62340da7b28644a433993385587a9c65872352da5878701b94a5019c080362a8f4f5330b0f85a0909a52b94a4ead7d12dc47ccc421491ef5314ae529304e15401c4681b495197a9c95a19cc9d7cb8f5881a338338f229481c8ceab4ca5ab972e690e57e9a39e465c8ca8a95c4cb9a431032fafd352b94aca5670ce16294021f79708db1cd2b934a9331954aa57266202506714ae52b94aca5252b15401c96bc8a574cc10cc152b8b180d187883495cad4f9d6a65612a3d8e44ae3d533baae5c06d154012b90c06ccc45722a83a84b9ec8aa3662a8a562ab8ab4b38a5252b31568aa00ea0812e9584bf9a8ad2db3991915b71a206bfe2b15ef7190a7e62b515c8aa533bf2e5b67339ed62222b158ae4551899e90e390baa08c3c455dc1d529400c7bd7749644a41fd1a573695c080ed95f7d3809b2c2941c11a546e912a94034a9a54d2b38b4a85892d2a0393359999c667a99a294972e1150992661ad699899872e18ceb81eda3a90412e4c732af0eab307171e4e841d5f09726565ec2a90412e3c9c30f44dec7de5c99d8752b2940aa010a522479f6797164671cab2338a5252b8aa0051124e6991d76dc7ce6e4cc215ec72c344ba660e981044eaf396f1c0a3cbe51972de381424149c9accb974d0072c1394a3091f74fecfc06e4cc454751e391f7efd9f993266a673912e4297950d3d70993985294cc07e2ae9b85529119c19642ec45294cc29414ae528013a650a115362b92ab88c72389272e72308c2bc9a38ea9afda8cb15494ae2ab91dfac1160653caceab22589712cd2ce475b050249959829415c11328508902a9390c1501775fd11a3b3f58e64ea3b166473f32cf6ab323922c4ea2139f6463bd8e58911d5f324a20ce115cb0a572941ca50529004b9714a055052b1148ac83b862ce51272a804154e217bd4482f7a8a52528139244bdac4a380dc128ce44b9cb10522083131c1d6a731671b2fabd54abe7b10ed8974cc4483394a50eec39541d4db0f93295828ce3416a25cf6154a660aa01041293124d32e68501a05831494a1279982ad1540aa440f9ea829039640bfb080b331854285502ab8aa055202fd40d9988902aa9fcb35063805b1c8aa2ca5a55220748c8d7e45942f069154074aa404ea1d5b351582b4551c06b65f53215d5331158ae455383a45296db78f4e6c4751544735ce6d39a05522a80137edc7429330252a901607342839266666690c5f5546f2cd154822a3f562342a901541c0589a129540ab45502a9144ba660aa04114b20570eb8b2f9f6380dc6c8ce394aa96e2940aa00e85c8ea857476bd3d285087618e24f4e397049dcdc52b81cb0a50711394c4c71ca559ce15482241cd97b1cb0e57155cb85502a814cc15408200a0681b9f964758c4d5646716d19c42b2b38a5272c15401c50ddaa15c88549cd2a2141c4462b3faa41def479954009209669ec916914206a9480a251c59d912be7d54d572e03bdae2948212d5cb5628aae6e1540aa04e58897154082127bdc88e23c89289007221a0681ae5882c2d5b35bcd65ec196430e19c6998991279d726602662660e983bf67eafaa0bc1d6951dfa25cc06e6952cb08552ac1c619c2a957b5c6839a544529295ca5729594a05500187f546714a4d3315396ced9d2172e2941c656b2c695110a9414aceb2c29414a0463912a50744c294898bf293911c4711e77ac59d30542b21c52902150e29494a0a500288e23c09ef7227bdc5290120494b23a6664b9b970021f48e7ebce44711e44688effb9a3e4016c40dc88d1c24ffef90fa0e6170b8e588d36471733311f9277223447155738557144b880bbaac894aa44e843580a5588f0aa1856ef50aa45dea3b29893f57c612ae40c59cb0e5714610017d559a8ef1c0aa04e59c1d625d3311204b2f2e6653582b820896712d3b590ae99812709988902a912cde3902c893963c058295408a249cd323ac14822a5efd230527133541d4293544a10110575136ac706e8283560aa44876a14a90ae2994211620582bac7d52ab8aa38820a482a172249c68feaf9535e54d76da44d73473e633832d3286b961cb0a5008897127abe3ec8ea729c44b8b23c04764a739729a6ae5717abe54606844b4bbc50412e4898ce7e7d9f9bf5afcd096a5b896b014670659cb44c6704a339125152c11deb67b519c88928972152258109c5d3dea4a4f7b9deb44910177a9a54b1c8f1253f247d1b79acd3cddeba23777a8a50ef514a440e4379bce2cace015d5a2ab9714ac449684e3944ae583a74a570139cbfacbbd4bbb025af645b477e304415d13048efbcc5b20fb7a2cb830454f5342c468e99a8e89c020abf54a6a5084a6f241054762416251de5194d5cb3432cf796261c9ac4a941c443388e5f298fe5280cb3961c9052087281a7ae3cace58529295d3301120e31784b433bce9ca06f7a8a522a803a1cb351ac8b7dd6d72c48138670a37519cde6968ce3cc85713cc33932e57295694a400e568890270ce18d01a06f7a8e19c7284a94822409463f5a89071395e7a9f3395b2a50529042cd394aae5c2a929594ac0a507396269cad51d29494a0a50208a9790d27396f1d65c021bf7d359a328f3aad396242209f310ce0cacd6eaf635bc1d44810ce17e62919de74a520739add2e97bd7368aa000e4a9a7cd65fd5d563e6338e58d2a2141cf63e672ae4671cb0a5059a5292cbb040cbd5658529195acb0e58b2b9ab56565282942cb0411a50952929401c9f90d764162434a8e482c7ea982b9bef12e52b94a055262a50723c9658452b9cb1120a5252ba66094ae26bcd4fe0947023c214b2173e435c63a681394c625c1112e72c1604ccc8954a0e5c0998028 := by decide +kernel
lemma t16 : OK 0x123c5e753701abd8f18b85fb64f711 0x336f1b80e03c80eb8df1bce375107009a5722ab2b390523709f5c074562b0588e801d1572371b99eb711ee8ab931d0d20455c5194798591c6cdeb5154989008aa23924aa51e154822a8eb670295455c40058abb71e2b2211547455c518063424eaf861f2b80681666210b9637a8f9c96aed9cd2c7e5c42d2949cd76e64a151095429c4096ac893905392161e0d4c8ebb6d6170b5a0812cc84e1425cd18f405c02d04673e2b515c4709525f58aba2a8cb0f157014a8aba99eaf58aba2ae8aa602673e2a8e796732a0689675dc772322138cae8cc3b24c3c565771c0d036a1339e896c3a928e69125b12540e2593e788f22a591d56d427cc11c58055902960162ae890772248025092d12963a0c1c587426b0f185bb64647222a85780111cd3aee3c2131d43579f63442cc1ced70f9a9422a84e68aa143f288edb70b30f232350db6fea2760a11542726da0544277ac550a0e48c702d2321402c4903a8964ed02b9a4e2a59c28cbea4c3383abefca52267d8844a08e259ac590293c0588d0b00dc8ac56a2a911c47885a5c795409a2a89341cf22a89205c88f22a85502ad214809d0088739e9312400e6e9999999c99c46e3720fc6eb8de240701e4074519479c6e0380f1f3ea992a947855207434ce9b2385a954082265c59194712532e68415240701c06fa08424c946f8a306084997646185194785194799c6e0d0130352dc94799899739ab2b39810e092a947855208aa39b0b239b8f0502e03a2a9312011547455c932052aba0a496c8e7aa5508922c08228cb58aba662f1c2c624a2ae42a28ef558749474cbd23124411158284551c591573422a8e46ce794625c8f18f984e621c08bcde73fee68f993ae5509b9f3ec4aae5dfb1a664b12e028bd4758296dae6853aa640d9ce21741482663f03b912e829154026449e25c5520998428539264c573b6c4ba66093f6db3a954266092a25c10860af3d3d3b693a99f336cc1d1b6c49093ccc15401d3305979d871270429540aa4e9982aa9fd9532399ba817247d5c59ea658cb3238b9c02814f9e4cde3893e04132484a15891cd9dc744fbcc8135c7b821b31542839b3150283b10c562b915442802230732a8970aa13305502a9044a38a66452d8295470523854291644c1c494829382167f2ce3bf0156665cd028732ce2cf6a054b66622416719c4b39405a9a311d60d2160b5128e2643050b1c7225ad902a1446997341d330125cf659c2ab8aa055a2ab8aa055202999191a42baa3a8e9cd212702a81045124a4e4ca150a505a08aa44a170aa11240485323429646125543855088d08b01d91e4793351de6f38151fe7f381805333351d4780051620e9da552aad104de387068e9980360a410571218c8f23312ab8882b23fc05765382c8f323ac8ea440d12823e4b624899ec7d465cb2204c96ccc093854c4933aa71081411cb353225de685282b8ba71668210a85088ea2a8ee982c4a8e0a551e216270a2b0508aa2398220318742b9aadd13e0dcd4502c55c5500e0e8926723129548822a03e3724e083279565e24426fa93a915777b884850839a6723ed7230fc989395cce58208c := by decide +kernel
lemma t17 : OK 0x123c5e753701abd8f18b85fb6c6d1 0x180cc380e654420aa4461f11f1547455d158284e02455d07f489549d057455c40d56f358281526544b95c4783ab1e01b1245522a81043908a46ccbaa552082a767335230e46db3e2ac44b9c1a556899c908232b32b32205427a826499dcd0028a674428efd2276f068e912ab8aa455a2a91540881f6150a0549305aa93b6ab51f92ab505741481c8928520b1285520734ccccca4a3568038dc06d35ba9478d33ac39b5331ea9540aa45570155c48d3391e47124591e046475276e14ed2a81390b29e654b5995c95481d78f49331daa1a897449154020ae29912e47991e471245411057355bb67cab696fff7c6834709a5cd56ac520a852a807068e996aae52de9ab05570041376a3aa149d55a6a893c4804214aa048574e60a0ae4ca6258971548aae26afe4756ac155c4557045040c396b959ce55ecad339d9518775623e8b39aa677607133104ebb39bec510370aae429448154881c91957c50ef13932b9cf2af11596dd22162467757f58dd5894563c9d5631279ce13ab4b6ea2491e7895adbf2e12b2712b24462077d324b67e0685892073cb1d095ecad3cd81c607104df7721bf9c788acb6e895b23a4567a90b32bc596212783ad2b3b4ae2458d63c075ec12e24a1a8283880a06d797cab1ac70575544b9180da2a81714a455a52b294090ae890529104cfaaa500247434eaeace664ed0824ce63aa14084a8520757ea459cf079cff50048aa14114689dd4e2a805ce7c1a10178342a91039ef573834b56702623ce0eb4d59c2aba248080bc19203a672bd4d339f537556900bc1a38a50266275c2c15cb3a24696dd8ac799d4d383431829016a3ac55dc1d27068e6844813ab5aabab55a297a352aad3989172d9fc8dfabc30ed0ed57fa552b5330e6998bfb9548aa4550088e6b92a81213a0c6bd5aad654c5631d63216dfeaaa6b8d1d2e47ab834dd4aaee0d2249cd02a8013cd97d533104cf0ec3b0ed34cc5b3cf9a4cc3a10bba9d209be824e1050273513e0dc44e0ae0401d6824f9a1422a9c1d214aa001c1a38a246460a4ea4b7a9e3abd4d3a9a1355350298e6707c1bda40850f33ea9da76feb0e2a9a467287467b2e5449d2662ab4552074cc43a89a7d36208137fa9a4c81af3ecea7c1b927525606a121ae620769ab518ea50eeab3560a662cae26ad0418f53b2c3919d19f4a8ed2b92cb024e552020876747753a7df4e3e998e95c9a5473473d2bb4ac8410634f6a18ae1e5b4a9c1d6958b4a9a54e0e9d1aacfea59eaa33c493bed42b90ba9f06938805d2ba2414a45a540281b8052ab8aae2ad1548aa040e31fa6ead56bf3ab90efa6639fb3f1138973918bf5143fabfbf5cfc8eacea6391f918aa6972f90aab9c12727340aa455073ea7d22a5739a240aa450a3d4f275287412e950e983a240bf5aad03a96ace658a15401dc2e1541dc74174d7d85591c2ab8aa045576154090a9a6d1540aa044b97c8b97d99eac8e2c6b1e3d91311e22941cb98971541b20ebb2460e48b29494ae528295c5502528118849548aa0eafd12eaad695c8a5026889277e912a93aa39c15c8f9f7aae32943aa65d2e9a0e45c8ce7d32aad48b48a13bf12e113e0ddf991ecaad12bfa6a5085b744adb4a8a502d2a4483a14a4ef5518b6d02f06ee0d00a557154224809e02f5302c46e88d0aa4550022c82a14aa00e42f074456e0e8aa85c2af7b8a505293294834a9120a522d2a1411d06344e249d40c7ed6a05480d6835afa7f4d184ab6d2d2ad2fe50a1c1d0201475951daae23c9311f9951e6fb1f323e02ba75a79aab4f1234c8ebf4e8aa13a9db0b95cd38aa0c76d0411a8504a054d2a2949a6610a0e12f07496f6bd6c551cd1577075a542a855683f695cda572015ab0550a08076cafbe9c04d9614a0e08d2a32e3e2a9c1d694b4ace244949ad2a173e0d10a1052076070ce8d57b49ed6451a6ac4cc3cb1ac7532d982801478afbc5f78d9890272cae4c70875c12e55ecad33b2a3ad5691f2cbe317b10ae2231a469989028995cc8e156a3c2a91540aa04109acc89384576b331eac1c2ae9b933055022a907eb53305559ca8e0aa45502ad1548aa00e2994b5ecd3563c2ab8ab45522a9124c04cc2e5f6014aae2ad3560aa45502a91064791d41481c9333351b5680323c8e8f9e478870755c7d4cc1548aae220882c4939a0e58deca9159c53ad3e58f3031d50ae42954080bf607fa95400966f1c82a0c5671733abaa96cca14219aab98982a915401c50f2c6b9873cf7ec6596aedab8f2890027462e4c7173fb1d5fd5ca3a8ce44c2cb803899ea8c28e7d38b1e556dadb58d6dd3990a8751d5b393958d0a4e3e79d2251272a814eb885704cc4449546718aa45572940aa0044ea98be79d5a69928789704cc448114522c6b1e2c78f2ce2cc49554751e2141d181a1e9cc0e266126634d7d951c44d449044813925f3d951893842e6a38890a42b971e55a2a81548aa0411eaa5b0571357d58926ac154022bcab6e81d22563cfcb8caf1e55b74a520877956dd03a4b6df644bbcb91250e58cc5663573e73421a3f60ce18d3ab04672d9c81d7b2254a04e7cd65b29f372e29414a401120e82f2ac6fabcbe5874aa04e6a7d507d552802940a66cb55597b30aae892bc7c5290596006573455a529295c552528154021c96ce9ab54ab78f80e6ac45b04d70ab1385505291540a25a25d13116c0218ed42ba66226bd56b66ca574cc4482948893f58d3e075ea58de79ec643e79320502d2e3c82090a928e4a8e2c729edb512e42a957cb22557155c98a5662a81548aae2a81540808d1d7dedab38d500ff2abaa382a8042e3dd91e23c06cca12a80401b8b3912e892a8124cc448115289574dc2a944b4cc1d302ad29494ae099889052913a66642da8f023f600bce47824c26a25885ff54aae2aba2db04cc2cbb117fdc85f6c9d3209982aba2d844b15044150a550252939a75dd72ab5f80d12d47118529fa816ab50522a81038d1f23c0988f383a8989c8928900242f0648e6affdef39ead568f9d569ab05507555d5caa83b8d57444b8aa4512e6ab56a3c08208aac8e016ab405aad555f644ba19d5591bfbbb10aeaacea2559c791d933557572aa9329695481c0d585c9548aa0155a85cc49556a25cd582a83988c625c9534d54d6ab4d584295409f544ba0a011558d7f2aa90573562ab4d586ab849c2241ab0552242c481549d058282b9e59a5cae62519c8572ea945cbe4075aa76c49706912004e8594b4c4c7f5314848259317298ace54778e1010511a16234074aa4008ecfcb263fa472a59c4e9d56573b6bd911a7d32a90396709d544ca5ce6a47d23f891f448fb63cb4796cf2c011729ab9572fb00d7b2249c0e7285ab2e0104d9755ca850872ae624a2d803a260a0c54e54d6ab512c52e06ac39a91f48fe247d123ed8f2d1e5b3cb004862a26f51371898bdc4eea2716c22db145b0f3740268a7b42d5c793b913c1a4e31548aa0441c1a653fd912e82907efd638c8623c88d0bdea21a2688ea23488e2388f1a23489a88ea2345c78154ab11e29598aa111a1548aa0550202cd2a1411c16d13de6bfef4f2cd2e573855227a9aa5a8970aa40e6a95bfab856ec56ec10e6ba2db64aaec2aba2db044c102b2b773700e9e47916ca2d93cb408b60c11eafd3fa7923bae55675caaa3cb2b3885d8f24cc441409e0772aa76e5551ab0550897144c1541c45fabe998e4eaeae3ea9c7cc0ebab8f654a8e195a25ce5852812941c6285657cb38f3ec19c734670ca865622b94a045655959c19c89729481c26fb56aa0ee3cca5207205963e9f6b85512e3960aa0e8922a804118bd52fa0a4e28a6b66e6d1950ed7368ca9330a507556aa590aeb2c4481548bf48e556973eae217d886a3c8834b8f2a8013355cdaaa5b8cd58ea751c6070688507355d512726ab9e72e155cdc52b13e4b2b9acb1330e6d04cc154270aae2a81dab6e1564734a8a507295cd13113512411205124ea2744caa4eaa2744ca0ae4ecbab3ae18a3d4d5a8f1aa855e27c2a91540212d12e44d4493560aa0e7d512e6a8971aa85502a81548ab455020b29451319c312aad3ccf20cbea312aad3ccf23c76e7ebec3395519cee7919592ab4e5b28cb56aca5656b2a294002ab465632a35622409d0624f2e7235619cfda6d9614a00a502a9aad1948cac9faaca32b296d50ce9b4e5852b94aca50272c0cae3e94ae52903d4a520d2a44839ab65bc759892c7546714a4c33845aad19592ab512e529035600aaeae03aa57195186714a565852b8ab4a502a92940aa010a5273e8972597d519cf56867ada32a44bacb0a502aad44b449540bf244bacb116c021aca5542e154a25834a9120a52d2a3a662420a0ae6446702ccb5572d582ab800a2f35794fa712e8926ac13aaa352a2d5217c21d09bcd0ce3c415c991e2ce2e60a04e6ace3de517316c0aae282b4160208a86c54ead54295402225cd58829154fe7f15481d78ed5fc1112e26a90be108d057504cd9544ab4a2c550099802864675c9d322a := by decide +kernel
lemma t18 : OK 0x123c5e753701abd8f18b85fbe691 0xc07bae03999c841661f2ce5c06e06e2a996cf9704be512cc914cc424bbf639cd70795f794c6f1c9c490570437e4d7cbfa2f1dc0e6b89a0e140b1547455c1cd22ae830700b18f1c6db301c0790548aa39bb5c87678591c88ac56230ef7022a8e8ab922ae206bd56d8c7429331078dc8c446bc9182bbbd73415022ae26c780d0281603f30ce10961d830ee3463b90264bf9744a455c05c0420362a806a152a60a9debbbd42071881a25e947b3bd711604c141da2868140a338d337a8ce040170b18f152467bf2589315ef4191c1287bdc602f7bdea1aef5a2a84ddee02104f4e4551c86f7aec0097488950def509c7cf6d882d23dafeef514a4e282a3a0e58c4977a9052ef5ddea3890dc82b821bf7e8293825cf797cb07bd7277ae42b17a71967a770ce3960a3bdef44bdee6958813f30ce415c0681a9a54d2bacb05a571325966665259cb810560dd6d9ed9e6eb501e1775e34894c074d919c9980ca328ca3cc83891af01d0d329f79989974e646802120bc0681a0519c0874560b05c08aa39a0c6b0349b1f55b722b18fdee04551d15724cbd3beb033933d20ed4cc03b46265ddac89475406bd51572004224b8989d28ca3cc8d29a53c72b8b29d3041a3de6bf7e59aa96419cbce475f9bd5f06566865bd5d6da8ef5c13de9277a88e9972fabf4d0396f391d7fddbd5f010210b8b2b3991db49c338933e57c62e58720478a5a33832c96ccc4a9402086710ba65ca069568aa5eaf8a56008489274ea33832d52e5028cb0140ce397f01ae58219c08195902950cb39a06ccc294065808672646673f8a9cb011054777a85aef5a24bbd4892ef51c905741609a0c19cb7de099cab6845e4c4c49cb0e57136023b95cd681b124e72c395c4c11f90b96dfcc32c85ce582c := by decide +kernel
lemma t19 : OK 0x123c5e753701abd8f18b8d5d1 0x3060d418359ad6535b72f2d08524c9e4336029dea07bab6f7ae2f77dda91f773ddc8af77dda02e474b6e5e58a09d7b00bb4ae49704e26808b6fbb625eed7abc71a89820f62f19373c33182ceff52073786cefd5747e0d1c4d994f29d563a426a859de538926ab881d91e47ff7c8dcd58e8408f51e22ec758db72084fe3e0a40151b9d91e4738e8c68f9919a384c36416706850ac76b7f706e2f1ae0dc5e6e9e6ec08d94e8b5d93723c8c8eb23c839aa7b07ddd1af762bddf760d0162372142541c4f7b5f14988d09c9459afbb89307f18e30bb88c0a0e8304249d91313891f6fb7a330eb892e02020ce08991e47991e5e6f3591de723bcfb3e11e713d5f098d1e98d1cd1f323ac8f323c8eb23a276f268f991e446ec8eb8d7fb844e2413a47ebedecf2c3ede8c04c0419c1123a60c460588dc04950735028991d61668bea0470b7225a2f216a666a1ad5134b56358c2d6762c795faa5673f34513ae0d0e4485b9c1a2141e5b03902dece706939a5647118d18bd505ccaf125fdcdcdf7d80c4c74ae2b2c39a1e6f4f2db4ae466ad47944e62b206b82d97788cb189646ac355d78f02c8fd50b53a9e21715bc05a058096f4d5892b7827c00689689c7fd05470f37601ef700979bfdbf1e5903cb6426a := by decide +kernel
lemma t20 : OK 0x123c5e753701abd8f94d1 0x81fc985092895962cb012d52e6d58ce87b2d13d7b8252b2c013173cac381b9703b66c587af0272f4e12e58a8970a58b34a8c18fdeb6024db33d35afa06559595d95ced9ebc65724657665724ef50f075158ad695b4ac5a54d2a6959cb9c1d569492cb00ca3092c5d0e1388783ad2b69589c492cb011cf4a1a5240 := by decide +kernel
lemma t21 : OK 0x123c5e753709351 0x10170170170170170170177750920b28ac80aca07bd7eacec5416882c2f1cce23e6423cda9ca095c40ec555529650803f2e3e5a7cb4748a42b3a4bf1a85c5deb3881aa88e23c7b708addee77ac0442ecda03b3cc60e4166d8df1d71842e75b9b9d79353ad9c4dac27d5c89ce6e6575ba6e876fbdc4005df7ba75bef3483d5fcd87422ea9363066b8b1bb240eef47b9ae26f35c8f4dd5b12f35cd79603fec63fabb9af2d04e6b905a236aeee236c7260348cdb5ed3f1b5dee239cb14fbdc8009e988ea9cde6b9272a3a872a8d309ee5c69ce3953d5dc886cdd9bb378f4d13fd433419271b5a17d32f8f0dad8275e79a8e335c866877b9e6a19a4d26f0d97711e7eeee502f350cd734024aeae50f57716693ab7f26f2f57713164e4c23e09b11e001275bde163b552dc0c478a6e510e6aa279ae64949a0da78a7a88dfef11b989da7fbc47980d57571c1d09ea6e50d54f35f1e323427c3a29a4e079a990905e9c3988bb1e9c625d4711c0506ad50301432c658cb2fb8e73d5dc80432c65b7b5160a1f63ec7dbaac8e4b69754b7a87335a11c86d9635afbd4035d3715563fcb75e6f34f4e23b29f2dc89681ae6b35d3754536abed2711b96ee66c3221b4d588e23cba6500f9f619a8d50ba6cd0551ef3e79f911b8b1f081ee9a346356e9dd3c6aa19ad08f4c8b896e8ee67d596cad5ece445951809959c0b481497512a0f51065b83d46991b928a2388f223cca70949c88f3bd0affa88ebbd2c7a88e9ca9eaee462600387ceb99ff77462cb3636d8a54a266c239b12b9b2349d1f79e6940392c7cd800d10a1e9eee6c152488bd32a7377df9e699b001f284f34cd247379b11c474f4d1269ddb7b42798a2329b824e24d3e46a839b04f4ca037ef5aa4ed3ed3f7ca380a8e2879d7249ca101cdb9b79cd9f37374e69d681c968fbccb7b9b9d5cf99e9a010f399435ec12ccbce6e9e600c2003001293380613200f4d32dea4f0f968ce280ac7857b4e1f2dc493a8fb02e47f043ede0291604eb49438191fd1cb93d371cb91cbc14381d99397f3765dce8024602efbdc8500b7bc5d7cd400fc007e08cd28110359cccd038f4d2dd003f0508ba81ae6de99006df7b937deef96801f09c3a640403f5b2e5f2d1b65cb65e003f104c059907a704e12a481509f0e427575f36092dde9c23a7502807c9d32124f0553244f88a711e203b7bc42057016bcd7219a132084f82227937bd2711b900b95199b00dedfef11b922986143895755d69e9a5b8e92744719a13aa9bee3ce5c234d82d342bcd12e3a6416eeb77d369c72e0a6f1a6d69a401f741113ce5c365dc4ca2935f767543b9aaa6ee0ea6e401f7440493c113c3cd2a833482b1e64249df5383b83e356a643cd7d8d546ad79a4a6f101e6ba249e65aa44f9905372880e9713da924ff2dd32048cd8e25d3494dc0ab8b66f37eee6f1e73684c4b425c00347d8fbcdc7f9b4524f9080e8fb734a291c44fa1c8f23a5d4cd280355afefbe8cd828474eb9d48477de2308ec0206f9b094c4ebbb777911e24f1b563d39f949ccb1c771b11b8e64478ee369a23c5d67599277cd12e69a486e6e3cc823a10cd0517a71b2e5b2ee74c8493d339a74dbd89514de9471da69007dcca6e0a6f0a6f50bae145388e889e4a6e40e6d406e3cc86b300f71dd24f1beff361ccf4fcdf372a3c2336975dc7990537f373cdc8df7b9a64081e9e79b510cfd1085b9b227dd4f03b3ae275a7a9d3ae3520749a31f7de9befa29f36186581680b405d972f57cd978d976287239b736e6e39ecec9c7374e11034238dadb5a1d97822334989da73c40edac2765e09c5657c7d97749be209a65755d44a0500c264009c40ecba96bda72d6c5f97392c722650c63bb4d6397299039788299ad7f7de9e6b439e1f6f0fba753e69d7e6a093cebc3e65af110b69b0e9d7872e45eae25af576196dee9b5b19a51e693a261c0a3ee49ca1d3ade49223348f98152dd36175d9771cbc1414cf9bb2ee827356bef4fcd2875206e3de5be5ba49cb5a493a7ba3162c27b1cb1639722d784f4ccd27458a2383cca7138a79d8fdee4475c4fbd73313a9382225728213e11db4ef92527119b23b3e1db5c53a13e3bdc4736d3a13e29bdb6bc6d6d91fabe7abb3d3c8eb65db65e211c44f02a8e738f4fcdca8e89e9a5d372e7a3c990a27c3f9a99a6913fcd754b5a669a46683bcd63970839703977c7d97738e5c0e5e216eee54c3348cd749bc0a0cd207b11e84cee036a49d144149fe8f00fb8a2aadfa1ae6b9ca058d9acfada96f5b2e4df2d003f74f0e996cb9439e75615f9bb6f4c9fda1594223cfb01d27cc0e81bd4de28561650011f96e42fbcebc02bd93af3cdf574b7af96ce4d36080d736280d137c327f46d34a011c0ed3aacea9017076d7950f56b36bc0cfb5e9f9b466b7cb47a601f200fc007e94de221ea4527fcb433608258cd27103d95ceabc85d57293ce5e0908a1e92d33518e5ccd75525d5f30e5c84ded1a684057ddbdb83bd853af324def8e72ef8f04a6e84f85370a80da79d7965033484df0d5f7990077a9b3c924e4d55bba47eca6e50d50082fbcebc4076d78e50e2760ba6fb1cb88e542793a6693a75e6f3fe5b922ca132144e74dd11d2eb88734d239703977c70d977441619ac8e5d575137c308e3d33368cd6f968926f43b2e4e5000fd6cbb46cbc13a4de091fd9b891fb247e4dee29a29b809be3123fa137b49bc94de23d1e4b7753785372a8b2b59482c6ca1630aeb1dd32d56ad4b9724de590c9fda02ca93201f2dcd5ae2ffc5fe8fff38bfc09bcb2193fb459511e8d4847cd273aa66b89cba4ca5de8f2872b5948219f9b1e6baca89866b98a9f7330672aa077aca0d656b2b17cb7278b9e48d1e2d595e637f0842cf165241708da943363c6e8 := by decide +kernel
lemma t22 : OK 0x123c5e7537812391 0x143451295613dc4ede3e67bb85d28f1e5654b28153b12a6e88eb20d7a23c73d639dcd0b8271c52e52f4f2860ce114dc29ed77c6abfde23c8475d3466036c6640c02579b91fe9a84f7647e4a6e0a6f50a6e1a6c29b8429b929b81139a0f01b406bd511d54615b4f45e67ba9a729ec6a320a968911c4711d733d9949f511e3b8daaec7497b1e677e7f3dee77ace54716b4728258e71a2588e9d457fbc475f0ecedc7933d5e68519a5120526f02c7bbb941200843fddf3eaa268f5560b4173a839ec497d3aa006401e3a0b4f943a85650af9eea1d03a259e7ce46a856f90a8750acacae73a1593cc856306e3cf60db8eef63b31ddecca6e7ac723c4c725af421a5f4e71d4488244a54e792dc79ec791e250e09f1e12d829d3c8f1c152036ff90250d275023a86f92ddec744b0286455348e892b78b7ff78b6516eb22db045b0057116d81994382b17a15c1084035d416e856fc86f9bb33909e4b6919ec725e8b594143ce70671260b5c1647d385ccf996bc0281b80076897009ad0472d704deaf8e2b269ecc42a413d81a191827b0343c431c9eec41e0cb107b3d54a791e3bf559a0b6144c69e27568b29e478b2b389ee323c8f1d91e64748629ed3de23bd913dd16bc03547feeecb1c42cbbd30138af3905b340dffba47d11ec758d02b897709776977c06679e234023fef91851524ba4bd64bda72757c02a4c53048c1b1f090d4435bd5f1c41684ceb92c2dac96874e828a0562624ea4e03c105c3ca125a9ee89945302a47db01237b03e1d230cde7a144b3384b9a4e8a88a898112d0ae215c051bd2484809d30b401c06115ef652347c0986b4e58cdd492cb0902d25cad394ab2a17e6 := by decide +kernel
lemma t23 : OK 0x123c5e753781a33d1 0x1d076cf481012 := by decide +kernel
lemma t24 : OK 0x123c5e753781ab5411 0x2fb270ad9b660c151a86a56566c959593b2c454 := by decide +kernel
lemma t25 : OK 0x123c5e753781abd7451 0xe83a5b66813e2 := by decide +kernel
lemma t26 : OK 0x123c5e753781abdf134d1 0x973d274e248fd4dd5f1c5c4f263bf3a4dcbef817dbd0b4f2d1e593cb26 := by decide +kernel
lemma t27 : OK 0x123c5e753781abdf1b657591 0xae659894a75a9474494b51a6944b6bf519c3147aa262db9b80ad019d12410f526b82520b581582b8900884b5d5718baa6344cca4e873d4638f891efd5226a56359fd4928c6a24822624add1df916c801a07589fd5ea7882102d60560ae24021d54d6a7f519c20fd4ea9244c4adbf2e44951319c892287a489808b6f2ce602b68b6401016b59415c6b55a78815b02b805700ad802354d6450d568cace32a139ea78815c4f9b85a0adbedf891fac597207968104fe6f40ac021e5b0259415c48043a250d2b760a5c918c6a9a91416172590e5c82b60570cb9898796cf2d1e5b3cb04 := by decide +kernel
lemma t28 : OK 0x123c5e753781abdf1b65f023651 0x3531ce66a6c7f52631807109b91994ac8d56901cd333aae4822abf4caa667212d5a402815ea791bd580fd40e5cd4a556a752b2ceab912938c5e247d4113276eeadf910e14ed6aad74a03a644b3315345500d2a3935a995cb56265d55a08073118c739182624d53fbf0ea5522e0d1c43ad136a98838a19c40b0e26db3b0ed96cd256a1cd0f966972b9aad18b21da2f7f55b38a0f4cec2ae572fae439eafd22638625534e6481d5f56b5a30a46a75ed572e85ce366973f972b979a15c43cd55ab293a1e242699cd7d2b9337aa4a0380daad7e2a8e1379afccc3257125cf54cc4cba03f559c9191835c6f230a5ae172335fed6472660ace2cd044263f6ab2b383ae421783a4073a45b3f81d8c0689b035d1238591c4ae448973e22ae028e631a02e31fcf7ab8d155a31c82b810aa68267f2cd2ce366469d9c1a994b52dc876a9e824272661d10639a5039af5cfd23955a91c8e7049a724ef074f6812627734a80e4997c06a56989d74ccce476b8840c56a2a8c07134a80e26b70b85dd6aab4892e87730b0ee24c0ce24b9adaad489595c8c493132e80fd539234fb1b3234ece1daa7de7071d1968ceea518e830639a3a9a1d4ad0eafac8d3a3f3eca278d98af6b1548ab81cd98af1a0ecc2f5b1574551c06e51376b85c0275dac5791e0e03da864578d049159cfd8155277f0153249f32749def718bf50391dfbf5caad6eaecc0b8e28eaad41329db55a802ed2a39889d49490e0e81c8ece1d91c766b6e7d3adb9328567021d0e9191aa9da48eac2bd82f3b49221d193b4a31656721d83069d0e9db060e69644656680930140472314cbd855b566b752e9b670999c864cc392d9c1a99899271060bdea088e6ecdad699928ce4cc107443c04163be99db0ed49da4933ea8438a98c5eaa97d9863532fabeb157455100b40539035f2ce2cace613a25071016822656475dc7714eb0b3052b8b2b393251c8f710148ab902663f2cd3cb3951ac83a0c623459002e13ae47c00b3f80a85323aeda0522ae40299590740a4411932b2faa15c5c1c14902661640d31859059afdc1b908299db69db55582252222db3de7c6a38b22a6464730081c8aa6dbc6a216a2ae027152608efd4060a0e7d23fa0ae713e6b76dfd9a4d1c5923faa9f1eaa9f3c84788cac654882954ae19520cad33f6ada339c6a604168d2e978343800e02ed2a38a39d695250a00e648829582069238c713569149820e1903498093a08e8276c8e141a7674cf91c7aa2ae0291cc11c06ccc4553a9ac803bf35bf9adef5da544717e99fc05054734610473a99ed77544ad4ce164696d8752b50258752b5dcf479a11b75c91a074cbe5cb13ae4981d709d49644b681dbaa5720b195b4aacf4adf908aa695aab40ed2b9265b33ab13b133076ce610b80a3cd6584a9a997040133b0c419ddfa098e160e171f6429347355688c639fefdf97df025f7d17df00916739b69d09d7b419c01c5535daf4ae70b55a789732356528d268d634befa038c5b4b14f4ac0e247aa6ab3ac8d1362aad63a44c4875a26ea264e82c12334012bda8a1d13ae82b352204d2bb0e95c4434e790a109c75569ec0867d05f9669f57a875f54ed278ed2c67d555c92539f7aab3496baa53ae1430821e1d73f56c9f3287d44dd555a23b5e3b5f50556a15bc65aa8ce1949d0ae0ca8eaad0338c60912a957d56411c0181a11fbd526c200e7550e93de041883a88681972b34b393226d2a25838895c6fd4f424b8265c768ea3ae189898c161a79e9884634b2b92c994206311a02e69c0532eaa874132e1d566967389a47416e881063539534fb1f2ce2cacace3b10d4ca552b955a8e7c217014caca8ace094880f9c2cace054ccd33c0b266671e59c7aa72b20e59059593122c072199b6702996b41d4cfa753107c0f27b059079b2f11362cae4a8226666a3a8f009da31fd9fa801d23f6c8a86505228ceb287a7081d6686759e92c00e20b1abbafe48d301aa7ceab55ee7e3355c45ab54a1e59c82c67372c1f30c2b94a1b8d7645340277ea9949490e0e81d654abc95c600e16d71741692a68038275cd5ace626f8ce24961958ca8f4556acb1657304cb89265652b04d26649cf420ce12cd4cc4cb8c58265dd4de7821643f26b6288c7cc9d270614cbe7540c6945c103afea48d23a8a6e48c123444203a81a8b2140cea9313122ab10672c771033963b982dc1032ca929353944970143e6ce162b0507239357d664276d019c07133cb262fa910461679e89ab4e609d0e378d0723ebf83320c8be22aa9fd5cf3df88c68993820c689c3d12850056c0ae10af2d81e5a0556a18c7f573d05f935c7d44ccad144ccac654a9f57245ea912e1958ca90e27cd2290e2fd46389ab51348d4c7f654faaefd7215bc9a818e0bd0d40c082fdeae7e2fc9f9aab235263059233aae60aa73215d4c16b720b4147042b82311d4672a49e885650c630adeaa8ce3c4e7a2ab406568473e827d1ccaaa5352c314d48673f102b828444a44b358a04595f233e54f1b9a5473d955a9c91232b596a5adca91e645c32b1951f44148b039f54cc8c8e18ae720b1707dee01273da8f503d6586754e18e95c8553fb2abfb3f11958ca8f6d94aca8eb2c154d7ecb2ba03f2e5ad1d6a6a3f238bf26a3ae7e91827473167e4d7246a6a5adc791e68717e651a275352638d0628555afc338b931619c5991c91619cd2c1411c5862b9cc28eb9538b0f55afc9506582339524f13cd0d158ae416b4a805a9d73722a911bd85520ef720b50608ce489195a25d005cc0051d23a58907695c85bad568672898ce3c85624ce31d2d530725550d4feaabd955aac1c6754a438b2a775fd53dcf7b231c9ab154e61da339f93f57e2fcd8583dae3aa71d9d4d556aaa6caf554670ca4e32a0ce55682120d94cb5519c329419581c6546b2d4bd8f33ddcfc32b20ce6db42519c7a9e6b2c1595ca3215519c32a19590672734d54390165870438bf3d53239fb4ae20e2cb12727e8e6339f92091951cd55f5717355a9d66639d56aab3955466ac00145569abf84b9c1a4cc2e4aa40f570680e2fd6471640afa89f21ae659a19c99028ea3a813ec31a0859fd9f9a656da9c72c58f4e004695c4c7a70013f67ab5a5828390b2caf189257a7065ea3b49cb3433995519c329195b05e339124e6b2ce699e338e56c52804355cb96522ab9714a0a5252803aab23922433955a32b44bb4a9a572059608c6ab4636502a6a4f53cc0e2b2d54c73d5312aad3cc462b38faaca3abd5a540b2c13823f63ea919ca9232b46974a93dee00390c49b4b54c11d0523fa3991554fe7bf1418f1ae42c0b2a6a9ac07e19cf57f6da9ac1d2c48390a1cf67ea2a9fb7e48e95cf2c0bcde9e5b248bcf194c5d10e26b5e59354e033896382597e98ea928e5cfeafc8a198a131c7c78b14008495cfabfad4ace54744e0e86c83071aa84e9e3561aae0287c740710ebbaa4a3bf5a8fd572d4843fdd01cb9729daa4f407626ae52d75366a00439535728146711df01104e80e62caafab9fafec59ac12ac9172a593b5492891caafdad22a194556aacb07d5a2744c0b173518eb8b90f558aa704b4e572fdbf059a19c72c395c1180e2fb4672cb55a9c8e643395519c329195a15c204596ab539ead568c488671e19c788cac9551e753995519c32a44c02b867b2cb55de786546ab8672caeb2c002b6280737eaa8ce5495944a3395519ca9232b01713c80eb2ce6aa25c718e42baa8ce0195acb5519c032b595d65738a15be2d781162811862c965f56ab40519c7c338e52762e689d4b25568671caf43b9d28339652073595ab51b971cad8d543965472e301595aad512e0415cb8e56c08aa680eb29db5519c32a42b8419caad248ce5951ab455519cb29195a15c195180cac654b2c595d657159615a865af00215a595d0484c48c4c48a9ade972c8a4a0138c535716b88d48b3f02b82704d6cd031c48ff9bfdbf09e5b3cb4402a9cfd40ae0a1016d9a0c0acca657ce744c02b8005705fb22522598b1d021c6346386365b2fe4b6cb0e31800d2a39e82c6 := by decide +kernel
lemma t29 : OK 0x123c5e753781abdf1b65f02b4691 0xdfdfad7570b85c91a4673eb892eaceb8b390cfc034fbacd04283e170b5856cd0071fbf67efd540e6507a4abead890cfe0820b9f20fc6e961deabfbccb66738faa6761d738b3410b2b3800e867d71361f2afaccacacd3ebb6d74e10423941eb0afab9b2b0eea2d693eef54cc4cba1e7b30ad9c28ea3ae2339b385fa65cf4acf39e788e8732e44b9323a8eb80532b23aac812c8ea5810e86c8eb0eac3b6541d41e92b8e8467365b385c2f73fb9f495c87326152ad98761da64ae234c9da76a1a6083b56572508cf532b8f0273a2896541e75f541d0741502c3ac8ebbab6464c49a6675087454e12cd06234cec3bd0b2b38b38063eae2ce6c39da76d3ec91a5cec3d7ea703ab04df875a59ad87f57d5c4fbccfe072cd67ab80eac14eab9c4a973d2644a25c074cbaab2b38001c4ea010954aa552b495c64993b76d7a901d32b2f8e4b9a08aeb5d50a9999421ea84cd4751e041838180e2591d4755cb80966b264034f69ef00003c9973cfb1e7b31669f60432043badaa96a48f2cfaa4115a3b0eed87993b41d181abed8773ec7867067d519c270ce4ce15ea6cbcf9e06c75eb80509fa9f36cae5a0edc2faad9a417bfec4d51a1cf54a6ae2c27b17385c5ccce170b40b94f5721c65318313b4edc28ce1952cae873c83396528737d32242d5f3efb4c4912b91b0eb2b923b4966fef1cd2ab440f643929d5499d5cf5218d4e3cf92a62fa99c8f3e39f3c087a2a4752c275403310800e16428c5f628398bea8d519e4671d702141e0c14abc95a00e191cb9075689a520cbe397aa253b49d544ea7215be7908ce3a15c1958ca8e0246275f3e3fea89ee0a7284f2c0873e4d49f26ae2d70ea91610069ec4a5af0822a7f60eb80f4ea0183a10b9437f7aad287004e0b60a9135c0899cadfde1d19a98244d83382f2c499874edcce7ba661ec9970400c98d4ebeab660bcf0cb649a1dfb1a30bb0f326225c088ca8eb53888ce339323a84cc143392a7cbf8c5c85833840f8670a9e4735f8760bd4394ad4cc39a11dba96b538e4d518b57cfabf2e49b2b0eea647c76895f64cc38935a94d5c48d3333338932e5ceca343aa4c76d19c196298716118973c66d997e46275d331fb0a65d0faa73f6153c8e6bf0e953e169a11cb9fd89aa3153bc952e7b41db4e2e7c8c1a875ea8761daaa8ce54cc9952a33865470413243233fe83980ebd5852a76b5921d3b529a661d4b692a95c99899873c254993e6108577ec12896ab49326ce132e8998283a98209c944c670eda9c3b4ed4a9c992e7fe682b867021c4f6ead6ef346743bcf10b38a1c5538f1da338f11950cad0768ce3e2791e6b2fdbf19c3e646569936719c032b595d0339529655152803821c48d0d9d87507a66c98c1c2a54f9d4cc48439c510ebe7d55c2fd3a2474518bec2d5e8769b29aa339720ea5712a95c195189228924699f2ff89219c0899e9217c5664673bd668aa220ce29482661656708add3055019c529039d05fab6409c3a635248ce5c8952af096992b8eaad541daad3984b3355077fc1a3355c55206ad1541c512493333ea95480aa010e82a64194d497276bd3a5467265ca52739ae6834cc2e54a40e87af1cb0967b5fa7b6e7d3622a9ca93b46734d2790cace1d4672a49e432b3c95c1e6c45e9c19c995119c99715494ac0a50270ce194cb5519c71948670ca8e48927cd65b2ae54a40338a52528043a0918759d726761e6571e0ed8780299595c92c8ea5811eabe59cc5959f56a37112cfaa55132d96cd4cc141c1330532b3b68ce3ea338e585291107ea1faf4e4cccc14009d32b26344d642882265f5fdd73330533f4caa40e209985931dd6a45b255227105322cd4bd952c4338b2d9fd48aa72266fee62c33912e72c010eab96ce7eb3276ae4aa4010e5467dd6249c8626610a00e227d5263059651d666172a5207d9f92a5a25c1658246877ea97df8c60867065a1c3aae467067f14c9883a23f3283b652a9ac4923a1ec7df94a44cf99cbfa0ae72c0438b083f64cb65b34d9c2d41997aa625d00e46dd665b2f654a29401cf230ce1da53295c2e4cccd3a1d91a316c333533339656b2a33904afb0f9b971cf230ce09614a00e998295add510ba6604af61952cb165734cb9cb8100485aacbcfb61e2feeb9595cb01dab2b3519142ce2ce2149d0e4259c09959f57f5a8e1d44d1669670bd55cae51f3e315cb9aab48b95ca313b3350e026ce4cd46b999710403ebfbc73417bbedd4a9efef0e24c2fd33b481da83b6a69668ed998d7f6dfdb3d96d9d5681cd55a4994a8ca8d321a9972cd044ca141c104e1d724565e598e65155a27556a39c7399a2610e24685cbe315c9540891357d8b38b93b4f9a544a95a4ae3392b48ea546bfd2b4ce4ad1f322a3c7ceaab5124e19caad69a4c932b92a8043a08c72899498b9e6fd223a9540a249c6531734123365350a999fc048b332b3ea9018a144938c5668c56726626616565b255222072ce2cd3c62d54b7f415c550aad1038aab4896ccaca16a70967166a0ae31a270570556900a16710ae666167265d331d3b684cc26ea55a2a83560aa055259c2ab8ab4004d0efd22624ea27d809532b931c599d7f5825ce18e4ce552b0e8ce32007085d5380533050825075cac827b80590a319d7119f166a650a76818e546f0504cc13aa7f60eb933060d2cce56684a44b2252a99a2a87410801c4cccd38247f67aaf2ce62cacd3d4b2b3552b3951b96419734e40752d07c76c864104cac9b34a8c9b39324e5472649c16c17ec00e265cb8e07cf8c609f233fea620e7c785c815048c8e2ca1e9c2de6953816a490c96b2c857104f48e6eb8e5077d5a5959caaa2119c32a3356aaa38d580774b935c272fe6af13850595d004e993e755a49222e1958ca8f405962cae246992744bd380b93b5d0585ce0039355c8ce0cb7aaf1417abeac4149ce58305cae57282123961cae99701614ca7b4f64e916bc2e97047aa62f042e7d578232a43f6eab95cc11603e4f7eaac8044ca55641da291257182d859a00e265c628133132ef5565e7bd57312c82cd2ce3e3c2cd2ce549898c3200710571015246a9a960438c4b5d498bd5f9911df129a8040454d4a6bf941e35619c8718b0ce1216b0b4c42d2477c00426bf9357c91f99d0ae26242d08d42d8056c0ae000210aa71d57bd551755d0ad72338fa815b46b010912cf60418a1db04635263fa398ce42cd3867109cbf93570ce3e8d673faa3d8e477c4fab2eecf80c7002091dffbede8b2e00d53888ef8982bec5976008085172b7dcaca85e531231a97bf18c1439357a8bfb206712b533fbada4ad4cbd52512e19c7a8201d1ac1618c5a3caf396a466249c10338832ceab97ca3295a4ad195a6610659cae5280414cb94c60a40032ce5872943892a71451de16faa0016923be021357c8fbf54ac83bea92cd10ce454b389668673f5948b658284195022ca3276d7e27a9e479acb520ed949cb05529057040389f67ea9b2b5af13cc10e431687935219cfc9abaca9a9951d582a9409f20ce3d4f994a565890870413d89aa76572f654b4eae59d4671668659cbf4c1c04b350339f9cb050726aa5024d6cb050723960a1049afedb5ec791c3385f9aab4624eaceb91ab0ce395d519c7c9ea90ce5974d2ad05961d12c04f57e284fd811faca6313010ceb2c485a11a8cacd673755ca4e19c4723be265de91de410b343388ef477cbbd002bb34ade810a2582d80056c0ae021008c72cbeafabeac254e18a059609cceaae4966a42d22274a265f283ae508165657246284132b21698810438c5e0aa79352c6 := by decide +kernel
lemma t30 : OK 0x123c5e753781abdf1b65f02bc691 0xe1461d737f7a84780ab9bfb9248bdf894382408ca8ea3acc9da25a074254b560bd44e1a759d66647f103a1ea60299187bfbbea5078002499d77d77a591d4bf622e77ef323ad5682126526d9e0e0039f412c9da523444df1ca64750754c120439d5bfbc3ab9431402ad52d4b47550e09c115952d5b3534e400d67e993d8fafeee7569f16af36710b5427ceb495ad38212d820858df3d88fb0b5fd666755077568c69c132f3e2d5c63416b004423ab78f8627b2b4f655ec73d4e7cf63ec7deab66a235a2d541dd508fc2d0594d481a3d5075efa6169343aa1f3ca3c4f0514e4b52d755c0ae2422189002d59317b09ec97742841d312783c5ab82d82b780b42dae27977c05959a9778031a0570816c4c5ba0602897cb392ef2ef516c165c881821b2a5aacb672b85ca96b85a864710116932a30ee9918799707e59c6cc83c6bff4e9ccf16aead3283fab538a34d124e99596ca148965725410e50712eea4ea2048997cf54cacbeba774efeee00e09165e31000e0b0821f46bbebbd03daef9aef9339a9da552838013304e595cfec2fdeaacd3966b12bf4c1da64b680342ac81db555a08a67fcb394512bd8a34d32b216cf4e4374ea3c0997416db40e9999a8ea3c03159ca8ea3a80a2740e427ccba0902265f18d4d3c5aedbace8cf524ce845ca4ccd43be9d2e5892672ab3957bf321d382fd45cdc8a30c4f69970403e7cb1e3ecad6572b3230eb1e149c1030f48e9d62602d734318a28998d2cacbe7c56e85086231c2a2790f16bb6f5a8cf524ce84cabd9acffaab5524c80ea552a95a4808fc2d0591933565c8881b59d2d5989260b49aa235fa97b3b9f9329683b416c363dc050f655a5f673d95cad3a966398ce11db23068cbd94ad195a120b3892642d059ba712338b2e44410dacf0ea5779d39ebfb9243d95cae5699d531cc902d5912f13c5b28b6c4410d4e87cf516bfa3573365f556afab7ef4f9672ab53312050e7a357964a1c4df6aac95481d058e259194d48b3d578cb5519c32938ca5335572e2948aa41120656724cc4842949c4d08fbd5fd932b378e4b378e580e9d467165f2cace18b4cacf73caa0512c1044fb1265cb8e565cfd319c8922a810398a670ad95cb244ba6622400927f5598292e56431f0ce44a3bf14a0b2e44c8571042ce556dbe7d8c9557df9e7d16c88199096726573330550029999875e790a4cd584009987bd58922a810390acbeafa7ea954082de272a915bb045b06208a8725b44ca1d47d5705ad0509aa5ad57aab44dcdea9540823f528753aaeabc62338fbd5713e28474485b0592ff5befb3e197d4f89c0ae0ade815b202b80057000ad815c25a33916dec8b64b2ec432b2faa946a2dfab916c965d89d12d13116c02189026565635ca1895ba14213d5c259598931e277012cd1605a16d447f11fc97f977c088fe223f649778989a08fe0823f69974bbcbbd044b44d244c05ad66cbbe45b22b76977977977c49776c8b7eae45b6000289428444bcb352ef2ef516c165c8815c45b00608673df4cc572f547e4755689efd558d71df9e593150782c791d55a7d7f7aaa3aab4a1c3e39118c10426b55aa26b97aa0f5bb6ffed48678a9e39a35544b55a69999313b6aa885882b9800a1d44ea1725a96bf6a3966ab1ae14c9db3abd445489299890870143473a43553b72ab559d719aae6acc49603a2ab7f763b4aa0555a82ba660a10410ea271cdab526240e8431a0299317aa756abaab39f901d55a6abdeaceb4fa8020bd59d6ab5551c6aad57b9f955466ab9c4b97c505fa8c52ab532d5aaace55520ae6ad478d5480aad21481cd5fb7f53555aaad55514386aba65c04f8f0410e4d7f573d51cff473a26f8f9d568ca8656713c955a883167154d56aab395542aac6b8e42beaabe705a4513112c0512faab40acaddcdc08b6040c56e850056501144d67f52aad393531f54c5d5c703af646aea8ce18a3a2415d9b6695bd45b2005700ad8165c0209883f543dbfbd9c9dfc73232a43aab4f99f18e557e9e556a72a52da9cc8fc8e7a9e6b6ab4654744c4d4894add1df8b2e116c09e47556815b02b88b60010c5facbbae6b234e8e69534f23cc0eb29f3aad596aa0ec15015b6041952caa355a4aa572cae6823a650a10f44c02b86a94aad215c0e89608231a8e68620ae2421a3d5fcfbf58cfc862b9319978673f554672cb1120e2fcc0e2831462fd46276d56aa59cf23cd655cd568c59e632a25b55a12b4c896ab4552042839f25569f3294acb1210e082a9a314294d689e18a6b8d531f5710ae08f55e49d727519c790b572e5950f98ce1952cb112e2a80389aa56f05cb36cdc2a9044b02b68b6010c5f9f18c4b3455b3a1a32a25a769556aaa9124e6ad5675caaa15482ca5155a32d54671e23295569c656b2b5ab2e155a0832a32154a4e6ad94aa55a8f1aa8550c597600828e7fa8984218d0448996aaf63c5065432938ca9653131fd4e0560ad1de56f516c815a045b008aad44b4491952260219c04d5f5675c2b7428415b85a1557571d59d72ab4e89aaa1caaa6b8e0896889800560ae2dc4e45b200624295ba16cd977c2b740c2b77d856e856ed16c1dc8b6c155a2b78089608960570410e644d5e79e3172870496a14bf244c14198216dbc96943b9a2a5ab5344d0b55f7e2087301247346a816aa9ea9893d049ad551438284214a260a0cc10eaca96ad9c2d391f16b32841d33ead5682129d57bd551755d0ad725ad3d40ad8212258218ed99c2e170b4e1d5e24085c98faaf53c965287354d7d323164b2e55b2fa861e12feee4d57315eafabeac232e572b947a8ed9d590c54d1541c1fa8c5acab97d555a7cd65704203aca92a35fab13ae0b2941321ab92a := by decide +kernel
lemma t31 : OK 0x123c5e753781abdf1b65f0a611 0x13f4b52d72aa5a9fa9ac33ea248427956cfe9199dfbb6461dd00e26aaedb0efe042a4aaceaf61490aaa661e0d1308de6f70625ce0d0aab5c1a038c6a0a8490e12e55e7cf6569c50ecc8e22e556dbcf53e6247526bf9ef54b57564572e891a6718a3d44e87a8c5ad467aad113ce7f6feaf91d55a891671448d398357c635f92a5a245a61fe9b16a5a96b4ef55d53b775aad5949d0e6fcb9aad556aaa95c32b3c9f4e09df992a6bd5b2b8a0c59c49fad4feaeb142469d6961deaa702785a876a1dc65877d561ebada0278d08eeb6b0b8f4c3bd995a746aea9336635cfc1ad3d49ab418b3ec5cc8b11fbbf7c4aa5712b50d6b2c8ce1f3792b30e95a6c8d5f1324c3c6ad0958d586704b152d8b9a272cbe19c2026b96d074aa552a95c7392a84dd4d859182d9c2d33a45f5577526752446a1ad0ceda4b0f50f1169d524d6a720ae5c508cec28ccea50e8ca6a4d0ed43bf67e6c2599118775134a9a2a8fd1a98a6bf91d04d538b96cc3b506a1dcf54ca954ae19592b465470ce1949e8329233be9b7aafb1d55cc7e460d5f580275659d675a79e4ad1958ca8e68761dc5cd7eb2e170b5f9a4501cd008f6ea43398ef54ca8ea9da638969448e48a398ed26cccae64681cf62e5aa0c589c8fbf2e6ab4495fb19f53f52a454c3f6ed754b0fda74c3bec22a430eb85e3769c1310d9faf2562a96ac802461fb4d0ec578d59004c7186608eaabd8b38f1fa7ea548a98e3f699f4ea91ad42c3b5ad955a12bb3275dbcdc5dc6a600172ab4e28e25268b0eb9cd077561b39628c25d2a45722a9cce253f68fda129952180b87cc4b15cd2a294383a0769501c05085dbd8fb1e3f4fd4a91531c7ed356afa754c8217d544a505484aa552a95c725698f9c75303600b8054aa5712b115771a8c481292920098e6c98b2c3fe6024e8393349a1116819c26db385c6fcb6c14d5d55a7c5628c48639a81425c04c758ac141c80c9ad15569c749827e358799035ece3501cd06460e345508103515400721b10a71724534273d0646462bc6ac802399cb28ce476901a1c6c53072626b856cd616ab5239f990ac7f648a552a95c72c3c34c81ad902e6e3501dbac54249d7b4096951a2a800e71727e757d586423a93aee3501d44d2890fec914aa552b8e58786c2b662a4eac803912a954ae3a4475830721d084df588aba2bc68201b22b351fb0119dbae6bf22e248e287fd619c5252401c9f9d5f561889bea928504fd44ea269440b2f88ac338b98ed62b85fcc09158ac14011c58efd4b9fcc6293aa569e4ae2569f32615f62e58b5a846732b6974a4efead2a695aab400ed2922e704a5a81b85ab6738d730c3d2c3e09739f158ae695b4a0df9ce0e8134a80e71513824a4cb1c2dc2ab40e468467a91767f9920e614640a4320524ad4341ce352411d884decf54a898ce1897e6fa690f5db955a19c7c338f89d58e0fbdcd294e4671e243634a9a5769501cf8671f1143933cd072346731f33c84e756357b0caeab8cac65427403d962f6952d073e804a9af5589356712c7047c9ae0ce18c8d189556a0b0ce48a15489706710c8c8e7e6b72458b4bc1f7b80481d55a19cd2f07dee69483bdce0e93d5602028e6b7f5c9131c31282d44c0a339fa8ce46557b3865232b5498e3cd00502d3cdbafead2c481ad2a03bf34014748e95c85eab3a47f695ce4231a6b701356712c7048754d54e54faaf241d2e96474ae0073c90eb14264c := by decide +kernel
lemma t32 : OK 0x123c5e753781abdf1b65f85d1 0x96afbf5a9484d7f23318d73b052b1cdaa0e2433d36472d6ae61f57e6491c675faf26b8d9cf347edfae5cf67e468a9afd4c49930b500dd5ee79043e6ca83a03b05553fb6d282c1254d0bddf15395380bddec00d6566821c2f7a7a9ec088201d83d5684de041138b704317b0ed9143b7d5afc8e27a972f908c6ab53955fd8e7b3b983b5f6fe39d42e689d0eb8e7561f516f3d021972338f21a119fa933add67296f50960f0b51226c552295aed59d048c8641d46a59b8035959a08d67127c14b7a849face16c3d4856024898896074a5e05b052c199e03047e6672cf85d476ae2fc52e8b20f05535535216c556a259a45c3e3c4b110423cf5615b2fa96566803288479eafcb38f2e60c69f1882b0560ae24002218902d79673e9d3cf9ea408fc49e1011fc4485b1316e8018a27d55959c0570b2e440c10c62a1d4be31250e082289bc6285a260513fad56818add0a00aca02191df4d434b6aa8528973418add0a10c10eaa860685b74d43802087516af364c692b75aad412db58edaad4893912d4276c225af7ab08e7c93ab32e609efa65454f32fccbf48cf524c8a39a94bc6674339d680b436ceeac172ced9b9ec084fa696850960a504e8ce08dd3982e8a9041195c2bd4fb1ea4fcb3fa9525af87584265c96b1917b8ce518b24c015149e592d49673f1885a44c150b95c98e16b44338b9314316275465734b34fa7567bd512e043c6258b9a19c7c78208fdfa926b0adea2705805700105524c8e467c78a9ea519e59e272087b0b528cf2cf139043be9d5618fea270d55adb4a41e0d6da544c670c4bf27aace31297fab85d3c9ae0ce46ace91e17504aab4339053b573efd922555a19c791f338c588a5c83d556a1592e615fabfb008672ab50ac9c0ae09c1a2c5022a6aa736d2c468 := by decide +kernel
lemma t33 : OK 0x123c5e753781abdf1b6d551 0x179ec8d7d531afc955a8fc3ae556aa6a72a53e9be7a8edfd8efd531263e6ec0d085fa357d4f24533d50e237745ea71ba1ab9ea2b72b7890088968d7bff3ea59fe0b5a9ea8989e17c02225a1ea27b343e0bb7b3f18d3aa638e2aad59a16c13e03426af2ce18bd8ec2b789e17c021ea89892b7827c006896877ea26e42c39a9e6f66e05b66f9bd13cb67969e6f44f2d19cd0f37a796c84c3969fa616a3bd99d036ddbdcda1c5dbd81afec6fd9869c4cd0ece96676bc76acacd35ace27d4dfab38a5c8d54d04cbdfa9c195e049060e163a48e18fab9538b91d73f18e16b0b42cdfd891f6fb7a03418e7eb0ae09d723348f02dd10af2dbcdebedf8c08504267413c151923d5310b602d46a282b92cc := by decide +kernel
lemma t34 : OK 0x123c5e753781abdf1be511 0x2cce89d13fd833952ce2c28eb06a4c61cd23952cd979b284d2a954b46419d8f92a957b19d12385c99427857d5d1dae03a191d0ee560c1a9c6916cccc88ce039a11d52fbb57d040a8e19035cd82f87248e1363dea97973f5197d4670670bd527b1e6cae5cf988670673d5b2b8a2a59c8c4e4678674d59ad676145dc1c876d9c3bb6e38a398938df1bce370b2b393abd81ac3c33996c4562b15827000471371bb0f7810dd011c6296dda6af1ceac154f48ca544a832c4e19c8d606704a339d310586734bdec14011c4a4fe1dd5c011cd060e43b8591cc2fec0315277bdc8aa02cace00239cc26d660ae5c496818e3763a71bb0f7810dd01c863533a8ce0ea339152c321ad364672245a2bdec14011d2384e4d549fc3bab80391a075ed5c5fee08ece37c6f38dc41839185035f606b18591c842ecdc522a80e736b3e0bf04dc8d4e3441eb62a840803990f6a92e8ab8120c8c45644120c8a14ef5c4d8ec0d535ca96fa68954ae3e842f3d898e80e7c0519c42338e2c31296c8ce415ca4d01c339624d6ce2ba5277bdc00758b58e01769491d0e8cfaa59f98c530b23862dbae974a4ef7b9a56007241c0344a339865632a5960a66646732cada54c2b67131d0262b5154ef7247bd713a80cf6001473a196de951d28946734a40e7d0e65b60b66a70ca5228e6802a7e6d2c53d2b03909ad316b49d529abac5099c86352f96ded5c51cf3123b3f562f77ddae27fa75d395353952c2519ca2a5b072a58a375fd9f99fee1208e47b0c59c402f0ad9a196b7e9913390febf98221d137073f6ea3392244d52cee2c14d791cde4d49c338c09ac2b268227f90317a379e0d44d911f5317c9a98c139aa72a59d5bbbccfabdae03984dbaa638c32d926c991d5b332b9067d71a73da8cb06039ef54aa5b24e5cfaa96571313cf16bcfcc093056743aa26d35bbb9346eaecd72faa7df6dc824628ca3c594d4bf536ebbae793cc9da3380e994fbc8e0399f41438c6a5352d7050f8edf553ee50f617aab23a93d889afaa5fa0a1cddaadab6fe7c450ec31a931273009bc2b66a721a65d9ccdea9280e8c78aa384dc14ae368ba66265d017ac1c5959c830720beb85ae35cc850b23abd44fafeca67e170b25877222bc4c111cf3ea590fa98e366664bd381092fac5500d00741312c88ac138238981cff7fd508eb857b1b3fb20a31c0dc034100a039b8d721bc63b90dd361eeb107901229edab3426f0afa80605037021c3ae33d04519478d928ca3c02bd132e0340dc02e37877586e369f7b1402e64c02074a383851d042cae4a4692bb6c3b88b6e00601a7b059012e0ce0424b661de9c99701444303ac1a0fcb340d6e03b01e0a6439b973f77a825a99800598323825429142940e676c3f61eeb10791021f6da62b97b1df9a0670bf2e6067265ca3ad395830b23b6c560a088ea9ced61d99c178441c70c8eb523a4dc9dad33ff5f68839324ebb308abac71c501c491da8ce13b052d2074cfe0290ce21afa94044560a08e914d4bf397f044151cd5206c60139e5c8ce115f0c8eb432ce2d7012323f9d5d11c0f67e82317b3757296b3e6010338e5197a8659ca33bce821fee80e2317dbcc67266a467065b8d407120ce3944a3380519c788b5c10418b0ce396a5e9c659260671cae419c72c014cb94c412501d32f0413823f1898d498c4334712fbe80530a4dc45f8773ab82fbe808d1ccb58ea12811da8cccadbf980a1f339775196ed4658b5c18910438bfdc11d826f0b8587721a65d9ccdea9280e8c78aa384dc14ae368ba66265d00e91eb664750819eb4b1a644ae5c028ce016001d9daf481a44f375fd9dac3af6453873d96528d268cbefa03a29b930b23858771d1fbd578a1973f8757b1e6b293a12a71cab96c8ea338c3380519c275c06b9609d46701da656d293a339a560738a695c93276a6ad53932e0872bc180ef548c40b91aca9339c9ca13ae082a9fd61e6b49ca63f9f11043be1d198218a6ae7a0991dba988c818fe07a3f023b1cd0b41350628 := by decide +kernel
lemma t35 : OK 0x123c5e753781abdf9491 0x70a04d25f31501349241b5e4d634535aa2c83c4b3a46777aa84c96d161a27052a54e9532fa0b64ed8640de78efd589a1f46ad9f6a7ea13cb2febf9021cc84e752dd572e314863b5893f5a29e739167a33c3d89ab21665ead5bd71458a47f5ea339e572814671cb008e5873e6219c26c8e73f5fd95c2b65f5c7aaa7191e3f40dc3f681dcc3684e61df1171aab588f0352dc7ab4a8ce20437191261c954a896ab43388c93092e997421a2fd9862d9c3b675b2e737cd6580471233a6b652b773701bd526297454d1898a6b65ee686bc8433955a7cd6580727eb04f66315367f193b99f9edb72fd3f5adc6aad1fb7ebd320e843015c5331d52fb1e3f5d5c32b39f43c84c86ab9cf2ab3ae3cc59cd0b435739e28b38212783a0253c1d0301475568ba9d5a999c6f074e2488cf2cfcf549aa073834381a54d2939c518901c04f09f574f9d490a5af67aa40e905ad39f37737015b02b207960f2d101c1685a1112c504f8686da8b60b1e58ffd5e5a0016348c13b52b0b8fa7232da2b97a754b5a05c163e222b2140b197d5ec20899cabd18f622502b80a85638c4933003393e503502648b34620a8f952d0374a8e72c0ce23960099cb98761dc9912c63e4cc039f18e7e68d4ca49658c71902c6acf51621ac165028ce3c5a5432b695c096587323e876a9d3546d170454c638c89499f114cce423281cf9e3b5b32dac36b0f85a071db85a87726409e1409ceacd96d61730db23c1dcc340fb26610e23dec9d44af558e25ace68352b9a5432b695c945a12e596019c876c3b5dcf3a5d00ecafd6cbeafaa80e66fbe1b587c2d0397276c3b0cf8b69f319c3293d0051cc3390ce404f0e53e606744276bcc1058eacf39e69534a9a560d2b380a38300ac9fab12331b70d60dab4f0749549d24971ae028f0d3c31ff1a78f2c01e5937e5c05796c0554c91a4b5e73a7c50e85af08a69e69df54ea01e46a8a1d3cb989607c8c455a3dcea9ea7579929250a1d890973fc5cc9cb999a86b3359bab53bf4207013167514cb4992683d9a458fb34802d2680 := by decide +kernel
lemma t36 : OK 0x123c5e753789351 0x1017017017017017017237f9845b5640563cfb1d4c7da7045a6d3c2b4466c54f2443c0f760567da7e349d49ce26c0eaf892ce2a2be12ceb8c7c76f344a482d110e693677a3d2524b8d9d78eaec5ae29bcceaf891babe3abb1cb9040113df639511e9ccd0f350e5c09d5f1cf8ed004f3d9a4dfefa4e82de83b1d2d2772c523c52781b4f5885bf1b8c1c6a4e638981c69c4e312c3db180ab14076a9a73c746819e7f136764bb19176300554acef4e245a211b500f3e7b327585696a33c806707856091bcf61693ba6c9e6bd62f669a91fc09be123f6228048fb1f49cf3e923a716936cd275005f72fbbd3850eae9b42389959e8d7cd4538a6f763958d0358e2475f0ece2c6759dad5d401cead0ad1127339d6d3ea38168d7923c72478f2558e79a4d63866913e325e1cb903e3e9b1500e6c4ae6dcda4b9b0ce6fcd4a47325b24ec845497360a90a91c5373c816f49683b14fcd476673755471ca34f219a1e6c136e3c8cdf47c04079a86a9b905433f0314d23c8a7e6a247491e49381447511e233ff363f3991fd1cb81403dbf77374f63a354b499f53d9e6c2b485648b77f87789dc466ce757cf3615a224746689523b1c0359d5f1c6684474669407a3ce5c09ec806c7094468a2571cbe9af3d472e472e026f68807a9ecd349f269a0ff7c8fe84dec72e026f83972397888049755cf9175287755e43893a6c138cd647b4dc8fdec397249b1a3972709bda34d0807a9ecd349f269a13adeb1aad34081d04df1dee247f426f6137909be2201ce0ec9fd998a9f143bd3aa467923c91a3c5a856d1fe8553165285708ba943368 := by decide +kernel
lemma t37 : OK 0x123c5e753f2d1 0x70de190d83ee6b9b04d5480c6789b06f06e98e16afc696302a3d28a2148c0af83e594a661144a1f6160dfb00f724964601ee4cbf70da1b9183a8e84c0ea0d435c891466524df0ee4c0c356fbdf6cf8de7fa86add0455b82f8891d56e8a0a523ef23235078df1b8fbc448debfef1b92c18d798c11100f44709b837ab384dce5f2da04e8c26dd78da1b1cc1cab751071269f0647fddd6ad871bcab7410ff74bd73b34e482a2c78a6c1fad264c981852c2a7fa0ed7e4a0f9173cd2b76f67e72ddd49397aa98f81aa986c2383e8ee8ef98fa0a05fea3ba9bff63dce723d93b906e88ceb103700380090204944912864860682182c8688480ab243800e02c6c5e6b6293f81649b8f3794cc2400570c86c1f735cd8290d20319e26c1bc1ba6385abf1a58c0a8f4a28852302be0f92197fb08a2512204f57348deb237aa4a04cc7534467bb30f57061ab76cf56eaada61bdd40b0dbaadd1414a61bd6d9ea3c328ca3c86fbe71be371f78891bd6664bc6e0c6bc6c0887144837ab4cada13908cb07e36f9c8c552d9c2add1479156e983e8005d1572513163a24bb002b07fd487482198fe83bfd90d44abb3219261bcce4ccc4711e404c8424cc47d39dee44c99b04cecd2c7f3d4f3f38d5487a655654b28458a3ba3be63560a053902ffb1ee7391ec9dc83744683bae02db9fec31b6cf0089d7024a75360fa2182c868f101563ce90e2cb014ef938a2df746ac13c53308a2500e := by decide +kernel
lemma t38 : OK 0x123c5e75b291 0x2d38710581c759d6740ed3952213f8ef33cae993399d21622e6d21da91d8c562b1799f74c99d015185e2167ce9df94ef69d6de6903d84eb17b08ddcdbe337d1e72e5000ce6c8df11ee7d5ad19a66fa3e20181c436ee6fd1e04e6c8dc6dc254dc8901d4d2deaa297dc0da728b29703680d116407540dafbbc8ce1181c8f9b17b119b3b0a753c79e3dcced4bc6b48f8a1dec4725b5a687a3c923fb1c137b09bc84df091fd440136736744ae647e0b895daef486cea66813a9df86693753d34980b2a18ac9250fb0bcef3a85f4158a939dcc2d94f44a44526a7dd6b13daa1d2ec8cbb1858276aa7d22c4f6a7450617a85e1585f6a0e2a74ef6087b09d62f611af3d446ef53ab2a46e46f88f758d891bd3a8af4cf13f5df5de80219d6363446facf32f11b91bd88db823a23f734198268211d4c90e21b7cae55e235120b2a46ed92280db8243aa8b62f539f763e1a350b619a5bd51abec7b5df2c75df1d63578f6896828d5a5fceb121685a27ff8b2e5befc6fbec010ead44c45b2278b6516eb002091b3991be5705c8df9d974a421a9df8e7aa1a39ef5886b95a0b48a10d9599e97a88dea9df811e5912cad6074effc410ce2368f390ceea6eade3e098b2830ad8527c82cb5697ed4fa01f30bc0e5dfbbb99858540b1199316752288503a1162d2dea697852fd4c8ace4b75df0e5ebbc14be44f9b04a20d39f77d77d77aba650e669ca2a3c793e06161185e0769de5ae9de094ef602758bd8f3c46e46f88f73ac48d23700ec4129c16b30200704f3e3bc09416b6737d12cf11b807d4c108deb5df1d66d88301652184170006b4020b038ee3a42d0590bafbd31421275a2165f71ced39253cdafddc96eff2dc908c442c4b9cda8090b41642e75a416108468493813fe6b9bcd0ae67b42110bb67494d1c42d0590b4161e90b2173aefbdd482c28a118a10998ed150e73233498ed75054613c692dad947f326f286d6c0daf3bd63349cd71034b5d698a32c65d7dc9275a41ce016f62354a344eb5b87b7045bd903b7b73671383556eef39aa10885d5035cd6002ec847cb6b3c6dedbd8160a88e975642c6012b89c1c09fad3766f4d813e22e46d37a6e7502e679c9a6e75d36e43494a6f3a807dd0bab7bcc537f36080cd264f34cd3354dd4ddcdc68537053788800d37b4e89266829b903d37510b12d2dddd5755252690b035ba7cce48d491f69ba7d4eaceb95acebe68269a6689be218881f10d79a4926f2f47b49be4de66c4007ddccd0d972d9776cb96cbc39ad9b89a5b4ba6974d3442c85e890bc9d68275afbbb269bc27f4dd216f6deea23a53726f75008f36b49a6d6c093511d19a66be3c9bca4de11135b2ee8233499b59e329379301d37165431598a507af0c8cf3ac0ddc2fb505e3e30fe3d722186e1af049a09eb4d708682c9af8105628ca8c3b2dadcc9cbed7dafbc6b1c02e0701a33ed0449c0b4101058dfad9d5ea5f6b1e3d1304e64827cd7de5d35f6174f230a60879f3e5b74c25829392440baee06ae62db3121a45f7135124e08ad37d0a0e06428c356d4a67691250e5d42cb5a4f639a7b816d118baa8a244571234ba9ba674ee9d5015b3ba79cd2df2e4493a23f82feb410a2eb3592261cd13ffc8b640112c59aafbe27e2792fe084112d50457334b6974d2e9a6a85e8d0bc12d3d581ba356491747c0d7dafba5f7411635793471d4935f097dd26badb49aedf9ac8ebf147abe30606e4d7f12892682ca42e06672cc7dcdf7c0995c985d8220f3924a72b32b83a7245ccf5e2499ac4d2fbd696d2ea89a593b4fee23426691413b87ade9c3713c4612a6e4424fc1a54511eb2e6d2ea23a8ca334995c30308697eaed2da5d51395ca06b95c00e571288148df11ecb8ee43d4daae0a8ce9864cbbf391e04e0201a02512c493a890b802d672e73697591d074b96a37800d699700395c59423082e2cae09665356b9718a0934b3417333962b9c0a209315656b283a72500e6 := by decide +kernel
lemma t39 : OK 0x123c5e7d251 0x5a70f8bee6dd038ef1105f63bc463b80539c5dc7c9fa914567487cb331cd160729086fe8b80e0c77625ee5dd118a071f27ea45159d3230ee6085a13022d845ba3c689e1aae0a774a21cb33437e138101efe3a8e11ca86c793f4e548f27e89e0530011e9180e64 := by decide +kernel
lemma t40 : OK 0x123c5ef211 0x1c37477fbfffbff3d77d7ff50c0550210dc8a10890d1dd1de0917fb12197fb09fec1bf47fef47081fe87fa91fea47fb07a309988374e8e803fd280cc24 := by decide +kernel
lemma t41 : OK 0x123cd191 0x14776968ee11fc23f847f08ffaeb8bc8a10087740c218f17c77a35a9dd1c1eb07b11c64601ed46894ee8e08acac6460d7477b4ff69fed3fda7f6f6558fa861bd408d572284207d911f607d846f51dd1ddb5ea9b5ea07d81f6107db57e8dcbd1c200fa03ea40fa903ec8f4616ae80100d8d94853870a70e623e3da7b4077f61e2e8b27f005d151a5385464afc52be119afee07593ed35d1d3593f51b546d4d48ef8423f8ff0f5a01dd907e361b568c7cf113b0427fa13f61b62335a8d2623f62bf151b99b9b9db9497f001c9a357a227a93b92291f949c69483d521f7e2f6d5eab7fbe03b55918c4e7b58fd7ac53d01cd81f992cd3f88a6981fab8d02c46381534e92c67896a909fd4037a0661f052319e1f949c69483d52247ad683fb55c6b094cd5643aada005cc19b6c1eae0fcf43c534e874946c03d5d79a1f527a377724c1223688ca642a3488e9e8ca39270991b64644ea547001d286fe6c6928949fad37c8da47ce1b4ee88900e897be67345a6fcc9e03c9b5ea3dd314bebee551b307e94e4f51f1e48831bcbd411d35e69ddaa36a176f0c38eb1592eff574b6d33168916916a919191fc929980eec7b0517ad9a60c86b46f0e9afc629a6141fd47ba66e772907e8692a362a8d883f4a5bbfb3de2820fd29dc221c9acbc6262b2050b25585c78b9f919043fdd27106d2d523e98d80112f897c4bf734ee94eee02c62d4606c61a885de290f8e231b72232727a793083f4f1741938f636fec551b9b5ea3dd301bf4ca5f9441fa5453bd3ba4e53bc054711d4711c141488ca720fe120d3a0532a36a8da999cf39b71991de451dc309564752852851f2a38c8f0c934c8c3238c8cab2320a8dd51b9c5300399c1187bb0a4cbbbaa308f658e0739b9d1b76fe8062a38846a46a := by decide +kernel
lemma t42 : OK 0x12b111 0xb4b0d76961af9dff9dffd1be5a73444d4d586ed2f0df07ff07ff05d0590b110246f0f539b8808a16c2f2a44ec1046eacec2db85f06616d00e41642c4485bd5a6c73a6e18202285e06c6e44ed81b8185b0bae8c0fb2cd2da5fe488f59334f47d1f47d1d53d32288c0d19f69000b585d8c0e3037060741f4781f46e60c0c08dd9d81b3a01d54c4c1af86febfe52d24f926a26961afd1a3ac86d3561bb4b783d025f72fb844414b50b420189a5e11b8158ba9bc78c8d086a17729c097dc901c9af1b5e388cd5d9f03bc7888fcd2cf24ccccce9d4f46181c37b704606e00e8fa3237d77e8dce66e8eb5dd88dd9ce2349ba4f35d1bddda5fb7474c52535d1b57464d86f8f76e8eba3a2a26a2eb7697d6ea1fd43fa87f50fe22e22d45c45a581db78c7aa0220d8b1b7786de1a3d5081b71b73359801c22d45c4545dea6b6396b70c1011a2cedddb913b355c162d9c5ba0ed9dbdcb348b4b6961efe607bf8e3b6e6ab99a5c1c3b64ef4711476c1aa10d51b7666841cd57005ace2e1ab0d5701db717d1ccf46e606a80dbb39aace807525236306bf5bea7fd4ffa9ff53f86bb4e3e7c9fac7ce3232562143d1f4786ff9e8da913a5fa5fa3435a13a3ae8e98f59ebfcd5b509d1b746d4d5d6f62debc6a2d45dc5be80ad69c07edc45881e9c068fd43016d5b540242226a62351621f3c44ec0f1a3f74de80347ce985358bceae15209e18f118e5a834c311a8b11450071794f78d45dc5d6ad6dd00f9adba8edde3608a7d74ba180b6adaa0129a7f372e46bc7119ade5b4dfa1e97a289733a5cbf38876dc76dcc76fadfadfa3647e224443330b7adfadf41e120876e1020edb803adfadc0bdb11a0ffd9942e60c0c08dd9d0d500441b76739badfa561f481ae6cf161e8ecfca02f58a1ae800d75f6f2081ae418f9e8f89556d07993ecff1c87b607251119a93c39e231ebd61bd356b9934307c798edb6e7fca8c77b220c40d93af7d346397bf222f241d5db7a2d44e97fc7c29f9d9c4d39f893c446af7d461bd35e4f5a1a88aff303c882c76da919f9275d8f897e1808d237237100329f8561f86ed8d3956206e1cb6b10817bf21e63b6d48729f86e9941e1be3111697be0309d72756aeb876da979e1107290ed81acf6fd1d211c8d63261cf119095bd2e5f9c4083b6eba7ac37a6447eb7bcd607819e3c60537260600e7633f8d58d586fd6fd7fe5384b724858d2d0b4bb37f23e645254ca58929e482c7394edae020a609eb212c1249004b9c8c4850848dbb4b69654f319a5b5108b1ce53f1602045e0b4bfd962dac5e438c50d8bdcc01a0e8ac8780238b62e53d11f159f0210dcbf07087388f053d082d2c29210c53e934eb665cbecdf7c8407333bf4e7d19675bf5bbdbf5413ade9035cba32cc37c37e8cdee488873a3c22a7afadb2daf284ffc721f36a8071fdf6717c2e358a87ac8f593fbf190cda31dec887a784c43f0a9953bfa98d36c042a6518f9aa1ad4a2c7130b41c22348daa7d6abe21e23d658172f86394e6e5880bfb0f591eb2c5f751fc67826ba24535e270f5b81c9ee837fd6ff2000b6a8421e23d658d4f26906b93215b80e54e87bec5420fa8f5b434bc4227316306be1b9e5f2545d6e129cc35e913986ba2bf338c0d7eb7fc24e2b0d9806bf6bd6fa6fe7af0befdd5186cc1c08f9c6ae8f72508fe8c8adfc90dfe50ebfd1961634b0d7e8c0d649a6ac374386e986e885211ec859a11ed4d269bc1ca8badda9b8b6d71d12719022e36ff99c52e82fb880da42f91b7907676245a76cc3ed0e06bc81834219ba3f67504edf06845214eb7547d6623a73fa36dca15bfe57d3c964768e8eba3a691b13d687ad0f5a0932f7adbe83201d6f1cb16a6ae8d084de71a59614d423ca71e9d8979fb3747d1a83d99269d30fb8d3474655528f327791e4793c70f2cd0708ad1f1073b676d0eda1db4ce8cba322cc6a2c := by decide +kernel
lemma t43 : OK 0x1a0d1 0xf4be85e1be85f1b80d3d66a29dd75d9fb4a6ba3261c91535168ba5743e3d6fa2f4598668f6ad1648d4af4af4afd38690c3c64428effe9c498e3ca203ac37a69d699f0ee2186d503980eb0738d418d43ae850d2bf42ff9e88713dc2d17fcf42924f4b0b190a143d9439d197465369516214287d9f75d4064d4485098661fd366d1a127bad2470c36a6aae68efd05f948ecdf4e50cf858d459aeeabf14f775f4bfa5f31b4b74d474bf09abc3d775df0f5df57c5a10d5ae9636abd57aae73d2d5ebe79c150daacb2d9f6af7bc30fd12111351e1d31ab3563aba9dfa7b1ee176c179a8176d02edabc3a777c98f8f94a77753bb82249ff0c20fabfc61a1a6bc3a6d575ef48457b3906c7c8d4453bb0bb6af0ef1f8688fd2e15e1939e0873bc32d45d8bbf0d67230769d11a60bb28a176539176c1397fe8eaa77753bb9d80d480d486f0c8c0742e85d0ba16844bd33ae06e42b0389f154250bca643686d0da1bbf70de1bf5ebf74693fa3043cf471b7fba58a0388355f1be36b6b46b0449420789d870dc1e3500a02ebc6838a724ec8643759fcf08949dfcff99bbfcc4ae2acd75d9fdac5855162569396273670ad96ceeaceab13656d24ca83938f751665742c0c7fa499d0f9efe7a25ad3835427ea9339a35a2c21a8ea2ed0986ac58e7aa89bd0f727313ed13578746bd782501d10efcc59936ebdd724f18a6b4fb23d528e61685a10ce287bb4396365a9aa6ae6c38569c84673e6c942e6d256c87e9fa7e9fa7e8952b3ab71ae4c8c765745ef28149cd19196a892b7935c8717971d5260d5f5a3164a815d070c59e619c1280b01632f16673ecb23a00b840d0a781032b69da825d2a3867084b658755099c06868ae59f57d7d54266568b120288d250e6840d19c604ee693de826073473a947d5791cc4185993f5e9e1f57a776039f5c6b6caf016065b2b971621ac9a8172039ecf549aa0c590fd12e1fb0cfeab60ce5b3b66c59cca0c9a4d016d2a033f1b405b4a80a4c9c6205cca4d2c591c3abc1aeea98f51fb86df3ecabe02e26951cc10f5655f5cb6640a0e8b1a47cdf7c3f6b756497263a0c57280546ac9d58891e6dc35925d27492e8a6f2d88aa9920414813ece17f1c208a626295c8a18fd6cf5bd6d68e17b9cea091856cfd37918035c3732921885921df91e3f5738d97457eba5460c84d58b5d027b6f48143c49ae9f32ee730eed775ee2cf317b172f2d189cf2d08ed5cb972cf2d09859ffcff9b480bce652c52c90e8db72edbb6b9e43dd9df98fd3f509b909b63c96bc84d42df417cf3ec8672578dbeace191d46709b135643f4fd3f4fd09c743909a57a7339a4413f40b1b68147371b07635830c81a4d9c6a3b135b664f909a5ac7e83b82519c32930147418adbf970ce6950b1d5205c8deab24146ad05f76be56fce28e2479b1df9d26e5f7c1e5b210b3cfd3f7f9ff35cba1ea86ee684db2ed3f4fd3f4757338fda0d5f1fa953f479b240ce49631c9d42c34e48c4264cd85dd3ec7b095bdf4de7c65755d07ed1958671d089eafab084d0e87bfaa504ecc0ce855901867293f94d2a00174a986dc0a3a5462db7f54933dad2afc33d95d8a3a9f7bde873ef70bbd6ef58926dc39d4da771d0d62ce36a9f1a4dc1d447c684d33f7b805180a2aee0e8c9b77b9882535606b4a405b4aeef734a4805cc5530e36cc3bb8d730170e34e6e3d13b3309341348439e77a8427bd08aa64170d6951a2b414c0b12680c40a69509593b15a8ad01c07481d68029a540d2bb4ae64c7540a324b14db87bdccef783a43c1d695808101402da5627b4926dc9a32ff6e0fbdcd29149214a3dace817e94b4a5a52409d2a695da547046bbaec0bf3b21afe2dc0b4a0a3f24d9aa4f06810cfc3723070dc4661bc0d91e915728ccd4cd438a635b3d2a28969518a5020f2c5aeebae3804a1c4935dc205d2a116bacede6d773f569034e9b244a314e5dae8ea6316b98739d2e2c29870d5f3eb67e73e0d34a4e72289fa7ebd1a9949a0fdac22f737b12d2cd293918fd3f74a8ce0d905724683d324a1a49429540000a3b0b89592b7a25112d318972423e0351d12805cc5aefba9ed6bb5a39af7b25fcc6ad80b8130d661a9a9ef51d195eb88a85d0b43701eeb80e2bde821363d15ee60e7c0ef7a058d6363a522682bb4ae4443686d0deabe349b21e356a4cb34bc6839ac74a4c05da57250bd1a17958afe07455c8f21a58dc6fb9f1b4aa552b8e688aa141cdc6e35a18281360ca1aeb1ef60f7ae02ef5c41318f157017022ae02f7a184c92e4d1780d24437bdef52d20d291695c8dd2e449ef5278d62c296d2a78739c92e65a85ccf321b792722ae682e951b8dcb16ef5da542002ed2b9228584c10035c8040dd2b8110bb30fefc5a57244a314dba3502fc42776a5ba54260281474e5c06d8a32bb9a85e56757550bc43686f8d9abff1bae379c6f238dd641fb951875b62b18eb200ec48092345d86b800efe0c073456038ac141a2a80e3f64b953f4fd7c54dd9087ed16a638c506acd592b314826fd8a24ac1d257dcc1d632b4695c11a56d2c482213dd4e72058ab90a10d6f2e03a5a53562cf356c2eea0d5e415cb8fd2b1023b4a85892d2a039910da1bb12a7e1803671ba54cb4a9c550b0d415c0d0f7d2a141da5d2f4e1c3579a57695c005a52602e492febc1a3b2a46a5b05464e942e942a7068ea3e723f80a4cf80d26e90907224c9524b4ae04c257d982a58923e0351d128c92e82ac714871701ebaeb895b41af75d9b74d22739a4193042b86e08478e63d5820963cb1d47a963dda56079a2c41ce64026c384f5fd577cf1097865486ef9e34d7874544eeb7b9afea6a0ac8e6a62dd94666c8d07b356ce534119047796fd48df8ca893ddd7d2f98ef2c6350d501d0b692876fc7679b9a173872624c39a57264866e7d9a30d3d2a786fd22546184c64f66a44d45870f87e1c2bede1d3497c36a92d7b39f0d8109c4786d4d584fd786d6b5e4628d766d1ccea4626216b313d02059f810f427dea9544eaf21314a4833f587c36e49ce0d0383a27142d766dde73aa4a69534aed2a011e680ba0b9e9509bc38672f0f3f1cb8305b6ce736726f5490ce0d1c7cfd8a6de97ea54491d9c168414db9aaca5e8908a57282666e7d7330cab99fc3a251c339c2d0bb681c7cb832ac3eae14a3c3ae0e8a4dff57de7d5f85fb0e987875e1d45b326ec98648d4585cdf9226130f89d8a5efd5ba98bbfd4b0e038bb834e0dce642006a2c0ff8a7a61e8bd17a2f45a7ab1873dcf4ed8fb2a134595366bbaea7baef1384cd74ab03f81fc0fe07ed9ee50a1b03f449ee1fa6f772340a9e89713d507ab1c7a241a1209e9e927a405c467901c9e96214f7ddca75089ee53a44f5322a7e982dbbcbe43b4fc42802b516a89ea6313be487a458861c4f7113dc2fef11e2a911b800cd3f2505df4177d0193d2c429ee53e05df64e3513d4c8d16532ce0e5466ad56a87becd23506a25980bbec8f944f533f1907e453d7bba67e88c2891c713dc44f53d4f527365bfb9cc8b9c1850879ac42a1ce4f53d4225890c84f4b13d2b18904f4b0df98c9ea7a9ea7beebabb0e2549974cb9dee96427a589e927a9ec1ca6f05ad11ba2ae754227b0439f9d36a84c6474a806c406290d7a57a57a5742d38dbae91b355eabdd6dcd335593616e7839c30f03fba9216d7f38da5428d6eb4cbe7baca4775b334cfb74dfa6480f30df1312865f23232cfe83c1ce35648c8e93f0d43146acb786c43da79b361b41d507d6e75a8e4fb30cbca6c72303caac42930f45b498654db1a5a772d892ce59ddad885ae435b31ce0e73a5f01953b3b3a880c20375731f73373d501d6356787aecdb866dd070b41a113d127a8e16d45ac10c5aa436ab92eeb92b6eb292e033dd714c4d76ab2876ab2c38dcd9a512b75eebb18c300f88a68985f58c8a88e786a46a03ad5868d22b42638a7c171e970a98c9d1150738c449b4c66cfd882d069a80e984ad958db30e7a81f141cf2746a1d0b8e8f34c6d42efc3417f10e348d4525aacb58ec1d9cd29e81712c5d50b582259a7ac2e2d080b71c9c4d32eef49ed83e1015e4c69e7d3d0b600c638bbee8aa0645a5869c5c1cc3df4c698e63fa7c98c847222a1956738c3507fd90a683a162c962931a609ae6fd1ec80f113d4f669f6282f8575b08e939d2e581ba65ceb18dffcb36224237fd83051ca213ddcbd121186fc8c6680e4b01e56ebdd7f4ff4ef6038435b3c8880f29e9fa9bd3598d2a6f4d222894b9bf880e3ef9515ac8352030271f4e24e0941a64fd8e41741138043407586f4c523ac1f67e26b8f5953fb6888abd3fac8ae455a82dfdf8a29d65711251e31d1ffd9a03006ac480f89d8d9e8a1acc6b1a57237d4ee37914b1915b581ba2ae701a95318bdcb9eb19c3e01c5d1573a203ac64006ae363af84c3c4c43701f869887c34e8ca70a53a32d122c4175c5cdbd9c2c7758b9aa6717f1d6cb9b4869cf59664bde0921234b4cd3d3dc697f2e9e525858d286e4b01c0681e070601e80e99824ea038bf73a1a03a92e7da8501c07843586d269051ae894a6dbb4a7385dd6bf542876758075a572eab4e465a7232d0b9222b4248e163bcc985e3528808add967143a143cd2f136732cd750dabe91c6f1b7a8e6662b51599ef423bd0002ddee224d2163ca0477b8412ca4d093d8293e3c8fe3a7bf027477a0e750be9497476530d53c013ac2e1c3856cbc8c1004f9ef90185a4d495a33a9dc0c39a4a05eb009347afd5ef5c0e52d2a3380d6ea6904d3baf49a7dbc0b75936ba39fcb4fef5c110e248c49ea7be1ebbaefe8864f53da771c7e13cb89889ee24b34f53105f2cea4c489e33d9cd89228618d3adba90742199fe41d62c83946a4f5326380d6ef101d747911e14c63ae18751f72dd65853e1bd3f225e5c8449cb4b660f13f135d81d1454b427b9dee120bd0e8b4991c4d27e63492e8c74748b4a3bd2ef53069e0f7afaa01eb3d6629e98d3bd2622647973bdc4316ecb3423e2dfe31c980b102429a1314f53d194f5f13a093da03425c47adddeb9c06a23100374f4f4fdb0191879459870d73f0c87252cca8ba3dd639ca6fbb732230cc36d7e8a3430d946aa634ccd1eccc748ff0dba3c4e8f3291185d8b91c0c8ede1672b666cdf7c0c88f5d55bafec11293e2626f65993dd6954b37eaa83f8ca0d06f333d54639862891ef0ac17b7811a6241ecd76af6f24b5906a85d7760aea42244807f1954d533dc0e06450683b1aa5f40911ea88bae67336638dcecab4a7acc53f6e548bcb54a32cfb38501c06d2ecde5a29ad6b29f6661c363e1a4e684b4d5864a534535436cea456278c6abaddd64cb92624f53d507cce8de4f5983522cac969e7cb3496aa99fe63e58e4531113d293d754394f775d3495489128f4bf848a03caf4bb348d14c96b2bb5ccc3853d492fc94daf692317469ee4e37469ef7a4df9224e799850e1add759458aa1cce2b64d3187f6d70652cdc6fd1b322ae67f118224e5ce09006a2c4 := by decide +kernel
lemma t44 : OK 0x9091 0xe8bdc5f72f18fe1366dd3bdbcca0c89a8b225e02f4efee74772f694d0464c392a26a2257f7be793ce15f6c9e83467ce63e5291a9f2397cecb29c294d965a2458874f0afb924f6f302344717d37dbdaaab465e39c08d11ede63b3e4bdbcc716924f6e43d96ccbed50468941913516254bc85c1bc85e1bd9b196cd4523aebb2f694d7464c3922a6a2517c5687add45d45c6dd93b528b92362bc578afa70d20dbc64637d8a1356908e4d31be98d66eb0de987366eb075a1ce7b64b3eb3c4c2ca3836da8738d58d56ef4286e5ff4fd12ece412bfacc969f28b190a143d9439d197465c52a2c42850bb38ebab364d44850e3ac5b3758a28526b29a706de35633b1be46fb51bf8c1ccaadc2c6a2c8972adc4658eba97d4bea5fdeca5ec52fa04a97e13523bc4b896e1af36a89658d2ae55cab70d2687dac69565926fdc370f25c36ac92e7c7334c07193dc3e27b11110742777380e0323bd13874ce28f7c23ea4b6ba274c3303d2631d858b0d470da9c370c2302daf511ee1b5e2a0d023878eb871dee3db878509d2a1310a214c86a486a7d7c22366c8590b21642d0b9bff6cd813ed1fed9bb3646859bc679c1dc66b9bc5d08eab58a905b20b20421794cfaefaefaf878d2ff4b19f5eb1f9f0ce49c54fd8a868a9255a2870a1d449969c4a53926757339c94e491eee9112c443b28ae04049807de220cd750a9140ecb144b6a707bc2b82078930f1749c22d3e1c9ccea8530f96cea5912ca1c92dc27499d46290ad2309e3f5189142567b47c8f1f8144574262b1569d8ad205427aab1d00d623474249c3406cc3d3c81cf8345af9691f2d1cc4583bef4b7a8f969f2da097cb4f96ce791af2c442c08cbc20ed58b140016f3624d796402de5af2c995ccfadffcb71589263a1cf535a92dfd5f3e59149214a7dace397d2d9fcb6f969f2ddf2dbe5a3a0225c4b110eca2b81008933e3828c50428505808810b9669f2d905920b0c041784fa856c82290452d4e058dfa42b8857050481065a8a0b428963911763112f3b2054b77408b42489632e25b14845a234e7168b0845a3eb813f88fbc7b1400f9439a35927421605a2340d64f96824fa6d79a9e69439a49ead9a5bd39b0ecb7adddf19ae4789cf01ae4335cd7942c3c51975acc905a0b0292f5108882d065c4bd16291207a842c8590b216e6dedf7f9b0cedf7b912885e10bc736468161d74dd596f435c66b9800b24ea35b8f0f70bcda83e69e6b7e5c97942acf17078a4399209b0e1dd7e55d3b822521953ebd3b8d34e1d1513badede3a769a82a22acef8f00b230108c2d66e3491ef2195510cb1d7dec47bdc7474d568ebce8da9aacd90b62bd66ffdb3766f11ec04fb7e5c90166f18b4eab58acdb14cd6020651ecd0db1b658f889330ebef6bad0ebcbc6415dec9acdd9b6d42cde30fbae8e8a8b0e170dc33c6e187a168354874cd92e1b564e4cc3c115d752751a43603940e1b5356150e25815a71168f508b4806d0750d275628965222d69c45a25bb845a41e698029a5ba4869840848152ddc96ee22720de6896e900e6e15a1bf2ddbef7407cb4f968c96f4522958f0adcc4bab9c22ba87fb456280613d21e4fcc512f4445800893374a43c865482fe43a290e434c7e43a0f40833335b218a3f40a19561ff78d090d01c3a50e897590e22451a8b0e15d486d9122611b636cb99338be3f531b652a1e8c22425bb9cd21a28688510d44e2d2d45d45c458cb5174307032065c228b95644b197ccd300cb3e6601ea07a99060861c0f710658cb02a30001ea07a81ea428e88cb51c319081ea07a9189052e21af8ad086bf83ae932558ebc6698a6f8e505fe668d5d3ffb09a35891452f1111907d3a8d4996c4619b13602c8c2308f41d01a462741e14bf4ea50789c6e356148db517691cdda39dca616763593b3158a1cdb106de1a180c9239c1ce54bd49a48e6b02cdc59ba2e59bacdb71b7868059bac6ac896f8e79a04ab3d7250349f3cd1a518accf99d412409a3cb1e681a90a1a2a4c7b6a6ab27d20a729fade6611ed3234c307d9bc4e67e20be0372373bfd462a0b4fc78342f322a7639faf4c60f43d7c7fafc806622fe07fd88281dad1eb414f167ff7a7fda8c0518ff7241e8d8360003ac914e4782001c2356259b62a1a6e9ef7c4e31ecdec3d07d946fbdcecb3686cdffb93090966f2bf1e8dfea2443544e1bdbbf08dbc4c7d7ff5c34c42e1a010380523dc16277b88416e2fc5492112241178447138a58f8896cbcd9788bae1634b4fd3d69fc4b0c1c8b1a5f5d99bebe8528c76f71637e4c84905928c3348051ab4b98fac8ae8c5d6748ae844d05d96c7f391d23df6584588bdcc049a41e9620b417c5800f703dc23cef300f610b11452508eb42f68cba841f503d4462886e9e9e970cf1d2895e32a24e9e95e766c86de512fbd91d71064cf522c67f3d1d13105b8b814920244822c094e1017c65b94449cc03d9a247c879805f1901a0c0a201ccca7665d6a9cdb4b4b66297b5cd914ebaa5162f670acdd9b077d9a75d14a4d653eccc385c9ce6ba69ab080662c1eb503a374c86f334e689d2a2307b4bc45d3febcccf55293f3389a261bb4b4b66291d7432c75d3493491528d33c24566ecda1664345293594c0f9987d1c4733f1fa446a8448b0b17f354d3fee1aaa2e671723df797659ed4290ca6a87d29cc566794228a7eccecfe47088e51886a2c48 := by decide +kernel
lemma t45 : OK 0x8051 0x31cee2fb978c7f8e72e73974193dbc2c6a2c89780bd3bf1ce92f817377caf5bae5448d444afef7cb9d25f4af7e7baf946d2b11aaf9e05e95f2ef8bc49685891ce5ce72e5d2f1785902f2ef8bccdd75f6b75f75f65b32fb4d5d289458952f21706f9e76750df52ebaebcd935135128be2b9e75164ae45f37876f8d58d421fb3aa2dddfb2fd9784aebc29ca462c643792bbbbfb3e6c8edf28b279d9d22f9b2a2516d3a245d3e6c8d662b6a88b98d45912e55a4be79d5d557e2ff17f8bfc5f4efb9dbb9eb0301a921a9f5e05d9d5777d7e77e77e77e77e77e757544ab059605603124373be86f557be8ebfb2d24d4490aeaabe2e4d356fa2345f3645244f2536b8f868685d94736121ba69d9db9e366a764dd95568ad1597dda02459256fbbecc3b53ba070e8a89a8a95ea2d5d1b7c6df43e28411ec54bc6240fbe4aeaaf4dd75e15149e562401020408120781b46ac429e7db751676eceb532495be6f1873959dcff1457555d3b09aee76ee7a6a2e47ee7c3d300d39460f4bc708f8a6d331339f10d52ef777efbe6f43c8769890a2d5da2c3a988cea1ece64488b8a47acd22c59d0c02cbe4ccf4276212f1be3c2265164ae4ae76f52ecccbaea9ddecea13b7cc6a97a97e9ccecd574912eb49c3b73b7ecd5249164a2eb5d7a1e61db9dbd6baa5364552e84eaa5fcd88d52eb982322c89e5a1d4875aeaa7dc413a44ccd9a85fa32516242f3d0bc37af3f3a46fd8e7dad8c9a89a8b45d2b5e73174ac8a81e6dbc6ac6a1d7e74c5ceb9f39f384cfb853948c58c46fa573afd940cb63ca2c5e7e748a8195118b69d122e940c8d662b6a88b98d459aeeab374bd09784bc25e12f097edaf96271639a9a90df3a6edfbfcff9ff3fe7fcff9ff3fe7fcff99ba7ea892b46516212943ab21d590e624623797b7eaebd75fd96926ca24caf3a8198b6a6299f68a48d29ad8c98724546e97a36c969aafdecb7df44a588beda1b7b2c5af7666e7d9adb7b6c49e1ca564ccd0e61954c38bba26a2977d92446a23166ea2bd15e8af457a2bfe9ee50a28a3129597a96fed40ea7daac483060c1c2b4e34a56212f3adb317b6f9d6a61295a81e30e72b30cbb42f67dbf53308db45a4d8c99b5fb501d31337ca6c6db1b50da8d496da46d92e30d384b6c69b1a66c634e9cee4078836b337340eb4690340dad292237e330cbe524d39481e25bc77ff27a880eb103bc9494ebd231b046ac406a9d7bf52dec7b6f36342c4e74c595bd9c2c376fd40cbd4cec9438e4a50888b836f650bb2cd0e8c5451b53ed294d8cb44965d83a7b85af7dd65bad327d24769aa56488c588c62e95d2bdb7b1b334fb553afcea1db798db1ec7d399d9aae9222f44b9b6f6df66a9b991373437565a1cc2f67ddb7992ed03439802f6be74d5b6cdd4f76de609565e136db9f6b6dec6d3ed6db46a40d72c452ecc5fe232516279bf82e6efe0be1bd1b94bb3514c6bd1e73994d7464cf922a6a21178b7a11b71171179b72b5a845c91a2df16f8b7f4e1a49b7c64424522a1244336f36e56b5da8d46f4d46f546f5afd5639f346f58f9c6ac6a10fd0a1c57f05d1d443852f8422e8ea14914b96163214284f2873a32e8c86d2a2c4285089bf1af546e4d44850a3b45a37ac09f1936b29a726df1abc9ebcf6a76bb7f8c5691170b1a8b3c5e55ca5e35fcdfaf78cdb19d23523bf8bf8ba3bc2b578b9634abcaba3b477c6d56169a55cb125e078d847746e478a441db60b23b2a1d51db544a53b1bba08e996d4a7a376c11b567b6978b54ee7c6609a09a2d65afa510b5e63bb773e47b6ed74a4768ed1dd7b537c6c5623b2a47641359dae9108ed1d953476d5b8e128edf5f769411ee3fd88cc00cd409bb377844b58daf146ecbb5e833dc423523577bf0e0be0be0be0ba0b6770588ba1eb7c8a0239d8222f2cd08104218382fcd882c165014e4c17caef7f7bfbdf86d993b052258ddefac817456a4f456918eb8e53d33a8699dcc16e6d23171dec7c1f3f5005d94a45691c5916482e114480b448e6b02f060e1499ca2162ca711675456851402ca5ff3fe7f8e1dd96c2e1261fe720ed6a3a8b455fcefddd5abadc348ceb6a3380580b830ecead5071d4b94c1e6c46ec18325c70140ba9ea29927e39168ec8ba2c1782ea9e39b53925115b1571629913a4900e430ed83c4bdff9ff3c27ec3394a33a1c02c05f0b01723048e8202d2a02c05fd384ce74ce911d490aa89a60bc16a214a3dcf2839ac8b82a0ecc149220c735a9aa8287155074551544a41f85d4eb0ae840ac15c483cb408056d0c59a80b017fcff99db0e838e49e720e952cc05e0b9661002f12a02e41d005e360b474210daa8320e452f246a0d6dbeab123a25980b01652845aa4d780ae0a11123130f2d1e582316534d1595f4405247061817fe6f14b5618743b039a26849145b2879a1513fd4049305c8b512aeca78bfabf9148b8b34e545308acb05c260b29786d705822b47c80be6ddc5245a55f3e5d6f8163be3be58e4615474114247c3518405f7cfe9a05d6f815643915a22b08c16f6c8ba2c8ba20a7c80bdf33cea45b63c245a1101b4a1c8bc77f17c0082dce170a82e885ae3e9fab8058405faf7a2d48b822ac0896866922e245c028940321361c2bafb33e835f2a22978d7af6a0f6c67d3551bb4be48a4c456c16a2da50b136a45808a2e6aa6de9c4115888a01ccc91824f3536f36e64f66327a3a555ec994dfe7bae8e8a8b0e147776a3b6a476060e87fa3dc6a090e9a43a6c675ae46a61596b8a641f820418e39ddae8c12c8eda9ab0c12a7e062dde98148b490d2221dfa6507f255b3136d96b5a758771a856cf4d6b13da2336f16f22f73009a1a6861121844418221a15a0b43ecc87b90850e0222dd0010f5abac034cea84933b2c4ea1348d3a22b2667a7913a49209917a1c8b90ff47b8d4a1d22b2650e915915b80322bad6fb81e9e874bdda43690c82bb5d08c3a9bcd0d091dd487404799b7246a2c3841dd0c14db912235134b11711604a5e2244a5fc7245e414b802678b94bf8a652bc0c8bc8f523d4dca4793fefa601ea07a99fb2581cbcd97881ea8e6e43dc429778a5f2581cc28644107447a11070594b29729792f071c992d0038c029641ec47b9192d00310a435e2df16f8b7a169c68d7a46c9578d7f14c177e8ada587d41f53055ff06b00a37cc37c4dcd1be521ac4a299b791745030cf8c8cd70b48a53c4a2e1b2ce4d86c3876a2c45140399e309773546f46f82ea627019a8de8b946f583aff8c452d7f10e55623b1b6470b45069804e669859bd581430e31176c8b152b0d01bb62f8a04c4617f1e23c28da3429119f37640691a72529d43b25371fec229b2678af65fea421a882a6c4d933e7b2800e014dd431b4001ce16ff698f3454a6a2939622a8f1134fcc7c8f44772e3458c8ff4223f1a9bd1ff48d0800e0218da00633ce5fc8f523da601a7469d191e030e51be22b366a3749cc94a37e36ab468264514d94ebbf8cc0529c17955daea6eb1f43253758d29fed07fa9806d83b2690ecb75eb89c29bc6360186f88d588d586e21fe1d0f133bdf46e8ed33a3e8d09121cc2988d2d3e4f6a72397f0b1a40d81430e31176eea4084a0fd30988838501644e15d9305c541c24a70b48a8064cc9812115086bea605ac0a5e935a40fa911047d8252e0e5800d6852eab59406b400f1496ecca0d04b097c6904ba28f6025d0fb101ba920e479a1765988a5e11d28a52e9945caf6132291eb37668dfc8f533f48d73f464515e644588dd3d31af4ea133e24e626e48ba1e64d3ecbfd1e8790ed313b3544ce44daed21eb3612b645e61bb44020611d4d9168799f4e3dd12917990ed13ddc414bdaa6c8b2525c63d66e8e2343cca2c18f59809163b5d19fc47acdeee221da256baa8305ed7d754c19141c29e70a8dc4d9cb667d741cfca91cc8256e879845de75aea94d91419e687330b6cd250a0a8e624916160a122828731a1eab95fb33b3e88850bdb5aea94d9121be7e122a37a378f599c5fcc355e399dcedcd3b9c739a1e648b49290d438f59ab5d529b22f144098809006a2c480 := by decide +kernel
lemma r0 : Rejects 1 2 (initial 1 2) := (fork 0 (fork 1 (fork 2 (fork 3 (fork 4 (leaf t1) (fork 5 (fork 6 (leaf t2) (fork 7 (fork 5 (fork 3 (fork 7 (fork 0 (fork 1 (fork 2 (leaf t3) (fork 3 (leaf t4) (fork 5 (leaf t5) (fork 0 (leaf t6) (fork 7 (leaf t7) (fork 1 (fork 0 (leaf t8) (fork 3 (leaf t9) (fork 0 (leaf t10) (fork 5 (fork 7 (leaf t11) (fork 3 (leaf t12) (fork 6 (fork 4 (fork 7 (fork 4 (leaf t13) (fork 6 (leaf t14) (leaf t15))) (leaf t16)) (leaf t17)) (leaf t18)))) (leaf t19))))) (leaf t20))))))) (leaf t21)) (fork 1 (fork 2 (leaf t22) (fork 3 (leaf t23) (fork 5 (leaf t24) (fork 7 (leaf t25) (fork 1 (fork 3 (leaf t26) (fork 6 (fork 5 (fork 7 (leaf t27) (fork 0 (fork 2 (fork 3 (leaf t28) (fork 4 (leaf t29) (leaf t30))) (leaf t31)) (leaf t32))) (leaf t33)) (leaf t34))) (leaf t35)))))) (leaf t36))) (leaf t37)) (leaf t38)) (leaf t39)) (leaf t40))) (leaf t41))) (leaf t42)) (leaf t43)) (leaf t44)) (leaf t45))
end Dimer.Order12

namespace Dimer.Order13
lemma t1 : OK 0x1234159 0x211f0fff0fffab6f6fc307689005c38076e1c04610702089ede64d37349c5e25f8a1848d75f3ba20efee13354775cec0704209b2ce9f1b2e25993fa7752365c43d111dd68783bb0101859a431b6f6f7298ec24186f6e758028414c8c8690da89a9e18148a14c777251e2a7e205dfc2079e206cb11622c45bbb852289145d45d45d45dc5cb3c2051088337771dd84cc7ddd477425d1dac7f2a01dd4277a7be44b27752212345e8bd16e2e69c2289c9f5d82a2f3e692a7534912cc0e836ee3b8b7b5ecc0e4cd74aa41c8b2cda51e9d9d58a31aba03540da7bd845049e7aecb3d17060e248a46ba58d9d7745d13d35d2c0274c4f88b51aa901d01269ddd8a7a03e3bb8891aa8e3b6b78ec471dc63b7326e4a9dd321dd4422f8e16e4108438b776b5fd23c3ceedd9dc93d9d9620495503bb0eec0406cb11622c45bbb852289145d45d45d45dc5b1610288478aeee3bb0978d8a86e3b884896058b804b0b451dd4848d17a2f459db9661144075d907cc9a2ebbbafd750d06ba532e9974fdd7b4cba630564c06e401fbafc4dc821133c987e9ab4c0f60385bafc090482cee8a16b653bbab5d283a4f82f45ad8edd49a2d9dc5ac944fad77a70a345f8964acdd7b9c5010edb6a76c2225bdae2f54fc601e3c7705354521e3876c21c5ddbebaeeb3b08677440eec3bb00eebbbc583b6bf78c76551baf6717a7730fa521c4dd7e0e78a88f6765400900a2eebbb7afd6ebdadd00473945dd2b5dd8b70b66ebf1c08c2306c5bcf021dbdd7f4e36ebd9ceea3ba8818d8c74e431b7e206120c3ab7e1c8691f6a1b0647b615dca23d3f38e00fee150880ece60fb2afc50c246ab823e8fa3eb7bfe8fa3ec1127e30548cab0438098cd863d9820fb047da078823ee8be134c29b281c98ad0445f4758eb0870340de8337a10deeeb6f421c20e38005f4edebe83bf47a27aac248dec31c7092adbd70f09d05430937a90cdea437adeeab0ae4841c70d2ad0012017d4574574570ae148624c578af15e2be57d3080c4072529d7d7c9a60aa42452bd2bd2bd2bf2be904862e57cac0a0158020788d60e3c1cac223558e720deb4c80e8157955ef5da02a1015d57fd76008db7edbfe5fb364e3fb8a20880bea2ba2ba2b8570a431262bc578af15f2be984062039294ebebe4d3055212295e95e95f959b3843150bf29f906f5ad16f42adee4a64e5368838e268834e221bbd6818f20eda9da3b7c48721b33d333b54963f259276f95734d0369b07b39a6814cded1ad901ff02411395d43f2b089572adc36f698edff0f8c051dcd3b39880d669cf3d68198d9b7a4beff03c73958472bd57396e5716a73fa4982002b015800ae16e766d32057250d857a4202b0feb980319cf560a9eb1415081ce2403855fa51e5796e71f4dcd82b40dea37a899940edc382061210da1bc27d3f225339c7f908b088684027b1f77922c242c6cccad08d411f007e2a236b028f080c7b98d5169ef5ad493d22345f47609e0f3e6a7a63c45abe68d072d55ef09518f82246a2cd0d681a7a4031c620e39441cd474ef86a3411a468278224be00c5430401f1e078402a9d1159c4613ee738bebb3cda9e80510225e1a887658144f100a2c412f3e07e5b16d06ac0f17137f605bd5ed5c4d59cbd5e586dd9eaf2c0dce0663d77d7635461210de4cea06ce08f507b6a24eb0050803d77d7635461210ddebbce8a806ce081cf0a181e0784e8986c39c1b8836c1500aa440550dd1627dec71c0068b9200f573ae9f0985b4ed2447de9d92e1c7a4a11257aa109dea0c012fa253ae2fc07dd202e9f0985b4ed2447de837bb1f41819ad1086d42b3fbd755df38cc3258cd192835eb4ed464c38b82b9f127a18bfddfee05a70880ea977f2efc59fc078a7bc246172dc2c43bb2d86c7b0688e5a9f9a2e6cb6289e919f825d3d3a08904f5a7c8fc0e22ffe8e38440e786d8b0154402110f941d1d44c24ce912c1580ac4001c760fd144c27a31e4f81c3a917ff471c241b5e7d61b49f7b82a9090feea35108284311fde07051146228b3ef8768468a0986dd3ef8028981b8000e53ab3b81cea67c0fc37c4e03fe33bd5e474c022682b4cc06a64ae082654ea93f63dcc9e26274478901ebdc268d4ed3a55e9657a4e2e70443c4bde135d5e90557a534d2cd6a77664aa1b66185bffc10121debfafdc20803f3c0c0572d483620d0084ecf651dc2a5a3c2476469d41e2d40bbb826d3d81e19df0d987cbdeec3785efa2f7b902b8986f89c1b8837506dd86c202a1046ff1e00901fa3579f09bb0f8884862a93f46c97e498d3d5ef18f825171209e80f1a6db4c069a024bfdafc4048d50d3a7c445af345b8900e2ddd5e763888fb1d61111ed7f109192fc488f53e222dd7c0cd102d0ad589fdaf455ff80c402671724ffa9d13a9c0b1669e219c68b9378d9ba5d186f0a815c0ac276761e976ba0dd61b40aa4fbdd0912f722916230cb3c827d3af8d1029e6ebe1b99e1bc44fc79387a3b349f7d61b741b44c36e003d49d826e073bb290f0ca747701e2d7cd566e06a3b8e1b80fec1586dd06dceb122b701198d9d0d9ea87aef1ebb930b260e0ae3c0015c443d7c98be615b1440a89300ac002179f5d59841b670540f5f02a0111860a61437b4df5c1128343d8f0a81ebe44055200f524743601e9524c2b90054fcad1dcc1da6fae0809840a1c270803910d4150ae5a88150ac1b1106c50624e302b0ea58c241c3eb5066993925ef86c3780420de221938570d97bd1120dcf3db0d841b42f7e61b088c0e0d81442f781882a7b9d24c8dc3a13ef703ffb0562001d1f717e9bf811b01fd9024982b415a66a76a7b9d1bb1a68a6e7a9ec47c55368e80f86f75f4c986f11e202e70443fe527eb9cb75ee4bd7eeaf4b0de561b669c7e5528a73c0ea8a48bb966c93b676c8ed9607476cb30dd534a26635047cf5df5fc50c2421b837cc24a59c12f544a0cf5882719c664d0e304208c9de3b1120a8387415474421240ac88460071c04004910db30d0c1c8086652118038a204e47b7170e226370c11f8481dc0478e1e3860880ec29e0ef01d84478611963c200055f2327e1644bd7495fa57c201c5e4735c741019ef0204138ff221a013cf65bd7944776f2000c05dd8d601dd48841f655b1aa3091aaff4ea06ce08f2fbb6a24eb0050801f655b1aa3091aaef5de64540367040e7850af4f5fe44af50a2ae055b57a15ea4457baac8b0f6f638e00345c9007ab9d84da9a1515d622123ef96c950ddf3c82f67214eafda20d471c2bdcb6f2850ce0ce683dab665afb7983e91060808a68846e13e389f915120309b5342a2bac44247de9df35d25c3686fc3c0883986f0def30f0f0238daf73b582740682b81a9b63a693044a0e83c2705fc221bdac7c68934e74d2f351201c7ae86ef56a7c6a69304407d74940ae130a8404a045118c6bb4f916120c5ea98b58381d89e0985d104ce60845a9117b511326bd498af512bd08ce787fed5ec04064e4afa7aea51026079bdbdd5ea42457ae5420807c50c2478bc2aff020ab44af5d5eb801bd111677039cee89500817d002e1ce1e4488175e7c0044f84752526d9c74fd5a945534af46d22a15cb48d4d5857a6ac21e622a0390d60978b13fb40203ba2eb3dfbdf2441740a1b100405ebd518af5135dd1a6f4848be67acbcd8f36bdaf544055a05cb403d715ed7a4050901db6819d43eef22444ea44f8a2a4a1db44daa9a05376605247fdf400721ac0580406f45def7f4d4ef7c9105d927e69401017af5462bd44d77469bd2122f99eb2f363cdaf6bd5101568172d00f5c053240753baeeb7bf91104547240a911104cf5957b14e88e54315eb57a4cfafe7570635e957ae744b7534400c2775dda69a7769dda8926f49998b4592bb9ef934eeebf0d061baaf5abd66775344a2c10a6986c88acd40447183b4388e1dd3b8708e4fc886729030ea59ed1d35584d3fc4295371bda944f87c04752071c04038bc2a389d96a71184457f235ee82f0d7bc8803346a7a25936c7f049fc243c201c5e151c4ecb5388c222bf91af7d7bbe345b7c3bf6af7055857b8895294f14ef8510a7a70b00ab2af420e57a11034e53aebbaf6f087b7933ba07762bd88003c6e7753b36b3c239ce4a0163a26b3c230280613247501361d9804573d678460500c245b3916c7407732fc11982dbdabdcaf70558222880bff1c8776bd5b7a224ab266048055b57a0b6fcaf42216d6f7f057b100022e737adee5a88eeb7b06c441b0bede631bda94b1848387d48334c28ab0af7055809a88864eeed7ab6f4441573cf6af4055a2dbf2bd0883d62ac0a22dbc0c4633dce926eae1d07b7bb0ffdabd8800c4ffaf4998238e7c221ebd664768b6ef496253bfecf85ebf674e68b0dfc77708809cbf54549746b098fbcc58fe5d63591247ac88095e86a3322eebd99c0c54257e5b22ee5982b26bd22c94257bc92e020fd77bf790b37fcbbd58afaf9777cbc07cbb9883f55e9157a98998c11f1f655ef303090def6b04c11bd53528b11e1c13803a7aaf559ea88a314c1d35411f7c7f1a45d24f8f3279c7e1d3a88a3015c1ff0efd11e84411bdadeb51c654150ab04b0558269a5823a2a21b66184c1c80a77a423007144a0fa70a214dd3b870860fc86fbce43a1c4d45fbe21a3b6bfc136239840507d38510a6e9dc384307e437de69fb4ffe33d047876f804788845c980ae14470da4468023071c08c223b508e0a47f038e00e388001173a9daa217e9d928649147b02e1c44c6e1e4a203bc9888b40023e9aaab4ff227b40c122e5bc08d02a88d6907e588daacc175c591bf96f0b095fa294180bcd3a334854b2de613c88e5c21522a0fa41da265bcc0765a90560d4cb798f333d5412f06c5d896ef72862a677a726e455af54e2cc1f1def81eeeb361229577cf97937c70cf5733e578e66cb5f729ebda6aa0f55f67a6eaea88d910102152202157759abdaa737cc828845887b2dbc16b306bb2528241fcc25252cc922f2e9be461c96a630a965bc2cf0eb52387907f32dac7cb364d5393b93e9b12cbad4e69a9c9cb1f29aa918b6bdaa7c68453b50d1413b130532270edd8b403546c07a2e56bf12cd39aa70e351293123d7b546cc8ad9fccdd7d10c5dd06791aafa6bf69669cd511bf7a67aea81dfabf3106fc7d7b545399a244eeb7af9af69a82bccf642d7b5586c89dd0d482a15b759abdaa20fe6573d124dfe23f0bb000175c591bf96f0b365d0602eb4e8c44afc28d2152cb7859b9441f708548a83e90768996f302a0ef8a48150a83b44cb798f334e6aa55beba17f854a8a55f33cef70ce82a4596f317d0396f300816f6a82a440ed11c31762595328270d8a47aea9a9c69fe122a0e0d8d1aaf1ccd96e8f40429965baf6ab0d91010ad7b54de8548883f99051039b3413886f42b26f854a8b2deab9b72a63f67a7889ecc28f559eaf02521b7c746e794d04951387d306d57b54e1bdb586c890e66e511dde9ab57f03228b671f47af03227f7998709d6130a701fa2c36459306ebdaa15786c8883f9861f440a7b30542a0ed1195fc0dfda27abd9a49fd2efed1027a5dfda261b22af6a81df4c1b55ed503b7b6b0d916497bebdaa5b7e1b22f57b3107f31f1f1086d3bc33b0003d5ce6a2 := by decide +kernel
lemma t2 : OK 0x123c159 0x108f847c67fc67ff65a4b888cb808d77dd914f421009c6fed1bdc6cb64bc840556cb66608fba7f74fee9fd7db57111d7011aae35c8eeb0840304023e3ec8c1c7071c1c6bab7a0dea41c690be86ea71a1c7014bed2406362fb5411f0f465ecbd352c61213d62afb08d35bdbc0fed0e373bf45a0d30c962c0ce56d6be9ea87ac24795f6ebed59e83d503b50028874f040759d60e30db41f52400fa3ad7d3d50f5848dd72305e40ed43ada8cd981eb879c1da85468c8be91b1f80e338ea35a7071c223fb2b5bdc3fb4838d20e35b57d81c70071c01c6e7a920272e76b3fa8f7deecdf9dde122638262b4d00c47da018ed306478e37f7d8f44402fefd9f08fec220bd1af821c701011efbdbfb38f09d11bdbc85bdc423fb438d220b921fdd468413c5f4310bed7dafb5f656d33b8c5f6d5319603afb85f6cbeda9fdb97dc37b447f6e0038dfd9c7397f6d4e7f600e73ea9689a38e9989ea69fdb1c6d4d4d411f87ff87ffa0e0dc46cdc0421be3723018420182011f38ce338cf288871b6a1500aa41c6907186ea71a1c7005419240665064434e6d0f53de2cf304081979ade384d66f8e391c327c40698d3f16d709ae18585bdc2fb0a7f6c9b2dce08d16699d3741d07fee067aa41c708966ecd9ea8492834cc0d21232afa0c0701c8e4120f01c1c98f460334080e03d5686ef562c80f75d577ebe5b42720e2c6892d6203a061513c446283c0dee28494607066c10e38420de516f707ae64d23c9181860690f11b41efb8c7bd57d8512fba0cc1760e380480ff6cdd0741ffb819ea9071c2259bb367aa124a0d305d484880e19f01deaef74c7a1f2040701eab4377ab16407baeabbd672058d125ac1140ed512833d608d0a0f03293d7037f679c48c38e113039cc6068ee4cab38f1dc00ab6c7ab30308789049a6069141c15f71f75f6046cce3e908cdcd6607181b80e380480a0e830341b8083020c01ce17505a0b4162ede522b108590b6748590b17746101d582e8ba0cdf1d7c3921eb84d662ea47a3ececeb0260e04e407cc307066e4e500cd09033a438ed161cd6afb14ad802a165271579bd830f2720ba909142e85f3b42c5dd1087566838130a6489ed14b5c0f2af023b27534073121b4d2d9c0e21db300e7d411dcc5f9b310ee2cc9b741e85d12d8759ff7971e2744b44b244c683f13f971ff9bffd67be419ef867be99efb2016cbfc6a2e5369b519d0d647c128ccc75c0e8af7972b3aa0160db90b32b4d81c039b3005f2817cb85814fe5f444a8f27cbc038811e1aa729ce730d7b8ee9517a76af61daaf0ad60a291ab1297cb9313d3a846023b2653c2e0e3925362c7ce7a6eae5b05cb67014435901d94f03cae17b9c43b8358c44a7d2e02880e3b729a0151ab329b1715a6edcc0f471d12c52ef15e64ce680542c794744b14693bc716ed3e7bec45918fbaa992036761dd852d5dd6e56f2fa91d5aff3df2468292fa39a8c3afc09e34d0219b39adeb92531c1d72b9591cac8c1357b693623a472bbcfa7ca0e4754e3223ea08eece1b01e0389187d74de141cddac1c217b6b0731ea8e4cc2e533b509888ad52fb0bda88a39e62479b1c43f791b07976f508727df1ef2c3af01376b81dea04e937435b2a9f7727dd9f304795d9c942a58a0a1a841ebdb4f5be0c3d7010ece5b251e56076023b189ab031fc0f47e0479b1c503f7eb5d9e48e5679cbb7a8433ab5ac2bb32c8c2c3b857660cd11d9047573d5f811ea5099adc66cc9ba7dd63a087d5f52c7cf7970a58ecad18823d8a13014c4752fd817f7a87c08e4fb31a1dd4c11dd66c138703844e3b31563cd3a4dc8cf31cd6406ce162996353c1105d1764980bb0080f08ed6a78f2c7805d08616a345166dedbde421ddc3ef45b57f21323e5c47472130a02ea456a196f16c70e7cb95cb02616793d61abfba4c48c0e112b53a7458b5885f849bc513afbc0208877d96345be6e6cc63bd4e8b59d980bb045f8facb5ea54ff327c8b0332779e482ec0bb01c5236240986da2815cf2627f61760092005d41682d058bbc548ac421642c8590b17746102b05d1778af8e883fa39f2e5f2f0487ae13598ba9178ef1bc85def108c4fd900983836b2a6f636b62c11cb4440e2124219632c0ecb242bc7594f94a22ea8c001c9812e3d3fcbb69bdc94498bcf0e313ff9762d37b93c5c2ea42450ba1742f039b422b00c8c9490921153dc25cd88adcc26cfe5db0843a8e14b206069295814d89d9db5e38927cbc02934012e1b96cf637637d368cfa170269b7269bd379afb3ffb002313b39c70ac3689db5a180fd11b324a270486772c8698234dacce468735f4f84b44db23bad0d6a96c8285d852589b6acd6c283ecd0b6b637db5a1262c836e157052644fcd3a0925c07c074693441ed25c8c2b26bfef67237a8ab64c42e42c8dadc992840f28c6af6f804022ad8d00156e4cc2a1d3693a6e99021f13f34ee23c1a8738278885c99297afece67e17dd6170ad706143547474d7c8b1a4d7f1c26869b5b9129d42c2e116e5a398282dea7f2f05fb22518b3033d614cb0f2d72d1ce28e2e0bd5cb9f2e412088a2dab6bcc0c0cd283d6bed35f005d8c0e00f5bfbd1c424981d15bdc60690a2dadb5c13222e21eb48cc0d2303c2a4ec1857db53c266c4cf0300a58cbfc92004409eabcc5d7c7a690637f813be5d91e00738460c4f1708b66845b18f6711149018460e07a0fd2ec09622a23a7ad8900989823ef8f157f75deb7ae241380ad1aa7c7ffb01cf3c94405d60b4498b6cc35fe4d080657e7aff0f9fd0e71c03f3e0b8a65b802ae6748f02462f332cffa17f10822f9ebf91e878346a12053e29911e84f041c6b9d39c9c424719504e4e4e68e3a2a208f87a32ff1c6b0909ebe35f610bffededfda2fb038dce1a78631686186408359823e34ea1ea4a11f5f6a1758cac67a057e34f09d3e3c9f1f84eb079f6afa7b633d357fb01deb7ab150a082059b3348bfc51a488683f351346f1d0e3084340234744f5f353e1e123451d3d6226da9d078e68058222a068907ead6f7918184441c241f253773fbc820f901044e47bcb9bbd30877ff4400cd40b6a0689f7ffe9091116e15eb1087a2118d313d0a808f869f0fcfa4061c3b2ff1f09185b304f04627c0621b3af63a445a44f144f94e25313fb67be989fe0100985d67be1c2e64860f8738b3ab12b3e53f15ed88fcba1fdf9a9f2e471c268f63a2737107d1fda207dd09116a881880279fc88acd89ec45403d6fee03f111e6a25e77338e944f420fba03e88fedc019205b1c11ce94786750f7b1ec234aa1fd2f8fedd16de589cf411481199f1ed4f1d82117c23fc6d047f0823ec5a2217d885fce0ff2a8f731a53d26805103bda103104032d9c70401fdc4a251b091b4d0d9a7e97c6466f663cdec7b1ec789c7b1cf5e107cbe5e347fdc0ea276a74c884aa9470e484b31b3446a781e07981e60784fee8e3aa226a2 := by decide +kernel
lemma t3 : OK 0x12b119 0x16961ae1213b2fa38e8c035d7de8e3a306e8de67a865ebec065f00ce04611aa01ab0df0a8a8e1be1be1bd06062082361bd6613c794102f81e0174211d116d7180f98f01eb08174ad017605d804176adc649268026c3842426b3ffe9e909cbf19405159a32c75b148b4d566cc1f8a1f7247491847b35a2f3d4a6b0e3211866d4a8b09c46cb5f7353d74d541c0be69e98193313fb34392a2d96becebfe9a6aa0f65b1703aa7ec39084ad6deec5d24cf4de9e93ecc5ceb8a545b8efec0e3088437f1f82fa1c71000d45d6ea2a2d2da5ecb0310429a59575bf5bf5bbdb0310411bade89c5b8bbc6e2c0a20a01b1676d359cb91c1b4f07161058ff53835bb1475adf938d61add2390a1e071610e2ec42eddc5d8e8b776f21176f4e4340512c9061c5c03640314a8a886b86b86be165f445bd08a5f6b035c9829df3ece6458626561cac2395f5b872b89c74e5700f6f95bb39ebe454140253924beff0219c3958408e4964838e72b0eb74e684089b1cac2847addc370c923248b0c41cac122395f5b872b4e7cad39f2bc87080804831cae0395de3e4cac1cee57cadbefb93d7c862a5c7cc80a42a2a264c0de3367dedbbdb54246b0d436f1d5a7260766c5756a4b3e1fcb03ee48f5f2aa00d9c56b98fb08973b4338a7623d7aa0e99c9cb9f99e545efcdcfed488e26e4b1bb38f5f29ef0eba2309d8e606d81e38bd95f24cd22d349420c50edb15508b8bd88ac0e7184b04a531db711ebd5074d08ee751728b45f173a1ab21454749f6cf04341a8c37d7da5f4bc837b3c33a1b307b03c75ce9a764e749f7da6c046830e72b3a3697b2d7d86cb802f03c1b2c211835d7d9260bec013d73ab81f02fa109d18968e3c287b3840784bcf4b93fff848d1c74c7af59fa3fb638da9a8fee56c6061818414d1bfea79d7dce434ed81db08617c0c6c9e553f9e5f43b6e23b6e733433c53b73837b28d2e5f7f94e86e6269eb81ebe713d8c595a649113b2ba6493e5cebc858e55464f46f4e635c9a0a1e6490f81ecc0c216deb7827419142100f5e2838002fafed78f0c0df386b98a9630e2f7e3b71fc0f1e43e8e4476da8edb518bccd351aa13872651a23d7a6fc7bcbf7424905efcc0c30308ad5e447a1240c360f5e018b8d5900d4121386f41f471d1863dbe8e3a308f7c7bf094e544147a71d1f7b025defbdb87dec09120120438c10e30838e6338c4a11d1d01c7071c0164021196a2dab14a72475b1636a4845862628f3f862c5bbd8a98efe3c01b3c46bd97cc578a11f133c3853dc5f2f21f77a97446a3f0ec26070edece2f972f62da3e0781987ccd2c937b43a8a94e2f944572f09c744d8a5f4aac60f596433662c84f5468593de89eef4e424cb1894679a1027be53df612333396606ce156be282f9226c87ad8a0a3be2d98b4fc2d60387831634e1bd0724c28380381ceae07c141842553cc709e55a846c7f9eb83d7848ad99eb62760be0d9256c1eb03d6105d6ef6d0d07b71b98b4784e2a8b15c5ef2e2e5915b98c1e6a2dedbde3b11615648c22c0ed960456d5b658538e6cb08d96a2ee91420321f16b538bc6cb807175abc959318c71ee4e3c2826984f07611b8f7bcd8127540ef0e3c28f7d63d1dbe0e32c29c97879ce551f8d700921f023d8718414c89b338c0a10f50203b838e03d1f78f03d68679e9a55630e76e3e7af0f5b053234e1ccd4937b4187f288af3bcd1d82c987ac96df19f8f22853f087242e485b7e1eb03d611d4eb5e8becc829b810b9225a49f83b7c061bb6f635c476f2662c806b3475d9bab47254436d2419f8a18fed314ec17fc866d2534f298939c6474f4cc60efa3889293d3c2c5f779db34ca27deda56645d2f68e4959974704a304f0be721b2727201dfdb4dcce3a2e67cfa7c109a71803bc18dc3ef6269c601deca9c7186e5a2322869a736fbc74731f6b09f900a001978ba71ff8195138b597c90d064566c9aa3679832ecd88903b0166203d9a7a8a5796631aa967847c2e401527924c78f223d7127c4d984d81340909ad474f5514de8cc19766d0915b65b6cb3d4b03206203d9a02c521e6cc7ad54b3c23f17210810c37179ea3f8e403bc2b1c74c76fc2f4c32dbc0c3ec71b17bf29a80a93fc7c0b1301076f331dbc1dadbe98e32aa7151db7f2ec2f78187f16decc0ef08a0a3cdfdf9b871913018cca75ce8d44d74404a8e73f5819128a3b6cc8a09a8d159a09d55b3ccf2e54f9fa230e0c7dfe9d2aa41cb169fd33fc4d43cad242f75c9626d387b9413db85f0660dd661b7dcede56483fe835486b3663e17a5d9a0c8bccde2f557ecc2b488f573b65d0654f517d9e6625f74df93d5afca8acd93540eea421ec2f8358b33d76d216eda8775676efff038e99ac56de42f030fb17bf1fdb35503bbceda4c0ece38966fcd556b4e89a461fc02ccfef0888a07b1f87191c64461f8ccd96bef4bbfba63d75541bdd24db97aab09103bc9b1660767ade66c92229836b036966e976922ac7c2eaa297f7a6e1666ebee76ebe130fec0e3088e8fa3bb7f04c3f6210fedce6c047377f84006a2c := by decide +kernel
lemma t4 : OK 0x1a345199 0x7c7c4a3e37c6f8d94651849121b28ce374c556ca36a784e1a1b670e1e1478586b869848a32cab50a33cc128c1dd3a4404b2023c870f1c3045102c401c8e5f372f77765c53ccd9658483ee54c581ec8a0bcd6b35ed47d621d4247293f2ec95058c522cce5ef825fe22dab24d82b1d80298c7a8109870f1ddc2de68fbf1fce4809c045cebd5bdc4359e6af702405e75a0673245c8360130e7d0f3253bb8442278e1f13323ff9e1dd0dee57b890cd990917f777e1f18a8c8629dd4c928258589aec8d0bcd6b35ed755b150b9d5f3241617b6bd00e6cd60610e181960781c457b0506714b4163148e8bcd6b35d1668f04dad9db842d16833920d8bd16f27a04f403a460c63b58b7a2d008751db65780f7d995cedd1dba1a601efc5b4caee25ff025ff660746135b34363afe1bc490690dd6bb91aee1607e630e7f981fa98ca2632c314767272f476a468891f0dd603d7a12346ac0d5b03a3f341cd77093567a8b498f0cd691f6d3b61d94f1794b2f5d7be6eb5eb1eb3aa18c36a34e6830587f86eb0dd57ad05072bd6d770999907c250d00fcc62481a0f7da069836b2f2963b49ecc58d3c6e4a26f8df1b92b63b0a80f7cceee8f4f80ee67a414972d8c2d763a12dbd28125e37c6e4ad92592e49ea09cfb919d9f63864d9a49cf83b498241497262f9d53a13162104f01f07215eaf8116de940f0773a3dd4264f3e0d44b72d1b2109b16ba0cd30d0e690992dbfcdeb66f3023d114d0b0bfcf94e855f53b9684972d00c59cfa0be7c05e9c73d9008ece1cadaf31ab602bd186e9b2c4fb1d1f9896d4a612c4920cef34334526e02972d89c954d003592b678d428766ecf8d1561cc8100a039f35ae284d4f8e9d1b1d0c5b289b13670a859c8ec4dba386e1dca6e12e040239abc047261b61d85fc70d6b68e18c30456c2e8bb01f2f2c05886680eb16406c749b70be2c8d93676c370faedb01cee5b2038b1d280ac45ac5a4f89a3dd928ab092157972d18558f32b968dd962c92b420981e510b1213d504544055e0abc9ca189ce06586e0de1b815602ac0114690d0ab092651c3ca00f361578452ca4d0a9dd1822b6495b86c21c32b470c38b264d57a854a006cf572d055ba0b72d318055b1e50a6dbd48093478394736b4963d3df81443855b0ab073bdd6cc64f49153a092cffd0570ab70ab48d60857aecd68055b9d1aa03155b08753703f5051c34caa7e911ab5b60f78d2b453069f49e6a46eba05fcfa21b00ecd52aa08e574f8ac7bc907e271dad808028ea67b50e5338b2cd471dd0ab215694eb66363948dbf0893cc486ebd1a008b16e93c68a752e1f04f1dc07ce9b407dd84045ac76942ad372d8e1ce6a2253aebe4c7b44c3e8b6f27418d2647671e0d77109ee144fd98a3d128f0bb56c770c12219d0e07fe1e14523b259886f250dc27d3e9af8a246a1c3cc7793cfe9b6ff73a2992114f438fddf703e3c049d9c782355e24130031ab013d55a507fb8055c16d74d2ad351ced186786cb516b50d5e44fe78a87646009fb10ec095128855ed3915a56d156a7aa61b88374f4f06e8558053da8e83705a740d164d1e521d1ae014310e63184dd572d0855e21acc2af00b121bcce3c614de6a1f590691ea5ad2b599d950d8fbaf620f81a71adcb50d307115f63ba9976c4f762d8215642ad31ea9fcd005c40e0cf3d4b56e7ee2ea8e96dee8484c2770080abc427baabc13714ab26d27ffbf0cdc92ad018b10187d90e7244e0fb3a6034959fee484e60fbf6d13f991ecb44a99ca8b55987f6fd3d48d5621b29912c8331d13f99f6d4da545d3d2dcfe87ae6709a2a270f24829e64b13fa298e1a73a767b874556a1607f75febc34b6768368729959a3d9ae6e1e1ea51a146de1e2652241f27e800ee8564de39b6cb662af4e35f6a832238e8a4f969cd351c6deb1728e322d612277545e9f310d3a580e4446c8b4d2d5ae11ad4ce6fff6663ba15697759ddc92c0c8189bd38d7daa0c88e3ca72bcb53b4d471bba5222f4ec18cdeb17044231e6cda341ce9a8e343924cf6fabebda38dc71e351ea44d8f9885cea97fec8c736916621f60b4948913dd697e6fd4d4118893bda3b68a6304623924d14c884724232a3d4d1f6166cc74f55fb49e3b22b18793303d1f511cf5a6aff4dee62d22cd05a4ba1ea69b24a88231197bc63868a6308de3c22760fa03456695710f39730ab0c76d8eda0de53504622d8e4c11b86f334abc762ae9b1d95508c889672ec83618ef055b363bc22ca7bc78ec8b98ec890c3014ccc973b99fa26bb95918e6d22cc5e582d252244f75a5f9bf535187064699ed8d6b341cd6f9935ddc8a0f660917e3c387e83d9734d46208e599aeeab7f612ca34d486e0fb325126e87436bd995118682f82d06462dcc4683f8f26d8387269855a63b6c76d545c8b75dcc7a3b7d31dd7abe199aa0e6b7a93417f798ecd1f7aa9183742f0c7782ad99ec22c878292dffe0cfec8a322cced5cef77dda96a2110331af35a884437328ff363ba6197d631db53571be374f7cc4ae1612ad987763a683b4393703b3494725dcdf7e66167d35170b01f4659a2a270f0abb220515d25753331e9da5663b8b62d6673e667d76d386f4f3f8e1965db44ed59da7ffc31dd333e15642f0c76d06f31db3553871a89499c370e259a73548ebc07a4304b106dd8ef00b363bc225360d4de598452c9d37e33780fbb1d9107e31da407dd858ed330a3f771dbcd8d1ae35d6bfb637b7cb4e69ab8de1d12c36722a4da79269b509330d3b7b3cb31abf466fca89c3c9b16670c55bccd9245d306d41b69663b7da488a1f0baa94d475b1dbd858ed3308dfdce28c0c70bfbe698ec31de6225b328fb3ff2461c344006a := by decide +kernel
lemma t5 : OK 0x1a34d199 0x6adc8c8947eefbbeed4b774f54a8d35d7394435d6d74233dd2a6ab756eadd5be37f450450a1aadd170b78ad2b5c500a3d3e615c500a3633b5de165684b93b5d2c22ebdf29a453a3b1f06a877748a92b483504d7785cb38d51dae9615afafc1fdaeebbaee53ca802e3391ad0678efd1f3a78f21d306a72212c8d7ba8bebe6ecf3fcb392a0ddca6ed74ddca6ea845182aea56b4eb3a93035408fc842dd74869a605b80f825de918792ac7b5e1984d558c76fd20e0af769aabd538ce7c5ae458b2501521e4cfd556a7b54befd18f86501c822e11141246abcf73a68d60ffbf6bbae98d4653c48b51aa2901d0289fc13c7699332ed32f932e8dd2892ecd7659e3543996ba56c01d74925332719f5fd76472665d930b09f8393ae964cbe3264f136404c775355eeed57355ccbccb243087e71235d83aec5b91ae963d231c4c25c90b8e98626bbf8ff5d8aee68585d85df9c68276c83fbaf66a9a8b4135d4cd60c11431da56e5372d978df1e3b011c2438841abd93c6f774c7773356b61448922875dd7745dfdd04a9986dd225ae966ba51a4fd27c8e53fcbb1dba92345f8964c717538a055be9f0dd0f36b34878339cd5c11cf841273c15162ce73620314c8c8c6b8d71ae35e1d563e8fa3ec16f6269a360043cd34042094daaea3235936ab2b755843c6fdf2197eea358e4e238944f8db6bf8436959359fb44a3491a978c51b00e428e1288248fd39b366d140299b6d9b46abd5610e9aac21e039f90ca3947ad3b2ae49bebc9333ff4a46837000e38ba49bebe1fbf7051ea5a20f9c42277ce255e1d5712318488d3f7eec6451caab70cfbaff7ab21b4436951b9ac28f4755e521bcab644ef5a270aa43790449e0a4e1504a31f47d956b4d00255d9a814c44f55eab076a1f644c226c7acab0acc2784e381210923f4e6cd99c50021e09b58d39d881479ecf65c5ef6dedde4799333dbac341f70ae5135648c8c191c98f6d51631ef0b5e4a3fda8f74c7ad335274a8da2a36a6a90e79cbdc84580bbbad2802f095accac9f8d8c6645790e4769b553b4044da56dac222dec5e3c40ae534113e22e4ed2f79274efe6e49a02b415a62b569a3ab5a680cc89dd89b5c1f7b536b255a60978c01ec23acd59b2f3cad80c76e62b409e98edd0415a0ad36488b7a84d855864c25593d896d348fcd06da0dd16b2845ce6288a675b922a0fc0ae05711ab1246460c8f6be1b54116c7d5e5168421ba4374c25b1af4ba4c66307f6d01e1b4786d4d461e8b9191967ed48ccf45c83a6ba5a2f45cf3f8fedf1ff29259f9637e5b7a4f42d30693ca4a50a186dcd5d973bb2110d9ac7deb0d2bd2bdf346577cf3821a4a50722a99f76f39f39e0dce78406ce7b0ff61fc89d16835b25c312b501f168034121ba4374d10ed9b1434a8752aa73f431e683f716db55eb5ebeaf6055b82bd8ed42f5657af4abd2a8516c76d06f75acaec8b38476b3c1f168483e3bf0fd5e8499a8262d084a78486ea0dd33b7ef99a9fa86e271d05201ab0a3f75a5e9b501d1f7e8b41a980a8861ac27dce02944e11eebe3bb9dde03c7598546ec76e7448f138825968330d6dd87420387bb85803eaf02915450c76ec76e72634346b92a6b8d71ae4ad8e92ce5dee8c0cd01c8a1812fb24526b8d680f8e92be87d96cd3463bb824576bd281258d71ae4ad9259c9ea0cdc8cef7836f707a70cd15a74d80e1e4fbbfc1c9151ae359d3b6133f2501ebd9a68d810e112e48a647df0276bd281e0ee74373726c84e86d42796b65ad4b351c438461421c31c30fa0f436d363ddea8346db16f57c1341bc8b3c2d8c516845b4fa9b470ad9a2f4a30a13228068d7b51a2f4e04e316ce149b3a4e2a98c5f4fccb2d51855a6056864d3ba319384e31db044d34c76d8eda9f1c1bacf0818886fc74234cd2519eb47ae8983fd5e14e88836d06c1ce696678469c2f87e1f871ad4566b9e19603d21763b73ab54806a292b4ad806680cd2aa34e62e12817b5e093cf466c2d79ee45ac1997d235566fa304b8880e9f88b5aa3b1814f1a0d997c47046b16c56b94f2b50b5a39ef3fff5ac76bdbb5f9daf064c3b722d402b4ad8bbbb9e9f3f353c247441c34c1291da2866b14f44074c5071352b50294050668d84c569dddd4589a7e03c46a16e44c05a18160e412e80f060ef830c04b93901c389c63e95ac3e2d073a7daf6a0972ed78062453da740b7b5e818d06cfc38ef1de3b2b61b1dd63bac764cc0e14f0eebe375f84cba031b3483759134f32ed32e98ca8f20ef91d7e1120facd35d2a2c5b804bd5e4168464773ee64f063b02c0ce2951d599513e1d30c926498ee3b2997c741b77e71921e79a1b0ae1b666e0fc0d22d04a1cf341b0739efd18ed05342fd31da380a61895bd94c7798ef00f1823d16a1077e7a7825e19283e21763b73ac3ffc3fd069a356a900d56f2421c0739580f4ea3d94f3ebd5dee94fb2bc5f6fa7c078912fa7da7181a9dddec84077b011eca318b6a0da5ebd6455b92c13c087c1ce5043be5cf651b3d0d88c1b04836d06daf5c988783782ac91d702130c90443906da9471753f7f47efc1d5f4e93184f46309cd346c9040872087da70bac1b0836087efdd906f1f2eafb6f5a437506d32209b9da2fad3c7c051903d4fa3fa6854420e71e04378904c2462d411bd70df41049ee837f6fe38b1ad351cead4ad277456ee618ad2b772876f9639b01de87f690d926416e15a569413cf5f87af8c7793ccbe1399b98260d70c5b116bd0049d1693b24b47ad48e3fe633d4918ed59c613b7d8b1856d148ad2347c07f87270309986dd0cebd7826ea3a60faf4c25c07dd655fa44ead06f2a0de41b6926f4f6359e4f5ec366f34c5fa460199ea631128c94cf025872611c5a2dbf7836d954eaea26c043c1b015658eda0de04d348c76cd38e02d526814029d31316b33ba685dfbb2ab8cfe2199493ab58237fe19506ea0da63eecdeb85aa3269b38a30cccffe9000841bc4dd5e667047d7406ac406a := by decide +kernel
lemma t6 : OK 0x1a3c159 0x7dd8d7e3e251fbbee947eea6be2d086af74b1a35c6b8d739e9672be79c150d1acb2d9e51fdefd074c226a0a3a619191d5dd3534e5bcc8803966f34d0b2d051b51475198be112308e9aff188669a28e98a3e96c7c437b6c972c8c4537b628da841ca3447f57851464e6f60e71465a946f5146519462efc31e74ec8a28ca35a8a8dcded1bdb9d00d480d5c6f0c8c8f1be37c6f8d89b99c2e14cda041166866d1c11ae4b394207619982baa01403d4f50714e49d90dc6eb005e11d49dee80bdd9c7367100b01602deae6ceac0c7f0af80b045b968d72d1ba9b0389b38579b2d94a6c0566c7edff6420ca647f259996a12c0500ab9b63a32d7c04c8b45aa1302941169c4c1aa5509b2cd49712a84db2051d0b34f43dc99d2519cb4ad743b0b26d4f515f38ee442c4f7214ba26eca278d9ca6802e69e90d80b5d9efb21143dda1cb1b2d3b411c11d1cc02c0580bfe602c05f538c487661519c8ac91052a95caa572a25ca815845c9918e8770ad9874451ccec879f796f384ed2716448e1da4d79644aa56f9b532cc26e84a605cca4d10d64698770376710f1951d72b95f2f4939a300b91f5038751cf96c411dc55249e57be5e0dcb7038ac49318d59fb5ecea0ede79aaf0c59e62ad6d9e8ff378d586015e5d90d9ebf9c9d0f5443e112c13c087a7aca7f2e0535781008f72d13e5f450c61b8b9681a6c29a5cb415780e424c56d3aa411dcc0597964093b4a1f339903ea86e4339163e73d37572d81c17902e652683cd921c3abe3b632b857d70bead18868ea4d09d723a005b4b5b72d1ced670d44a4ec02e534047486ac3b729a31683a331cce70f57215b125c554c9020a70a58f8920eb7f1cbf1cb21a72d9eb7ada017fcc4da1ac99851d028240ea3aa54edc0e6eca895079a34006b81e0614c310b2439ec2b65d146208e97946466819d4da0bd1f1fbc53b960589ee8ea4d92d4c5b208ec41ad3a0a4be8e6a3336735bd712a33b6a547570cb6160ce119bb49cf6133ebced0b79cbfdf56ca9644ad729c17de59d4b19e887263d51d8d6b21421ac1a9ab35785887712448b3cd8e2fc6d3d6bb3c8bb70b0ebb3bd71d8f3c3aba1ea6b5811f1a1d38f79cf7d33df6462ac79a749b919e639ac901869d0a772d01f24dcb46b969a6dc07cfee5bae5a5cb7317bb74e4f6e8e476a0429c47cba4dcb40b96972d1b8d62817cf3918b4d9dcb624ac9e693d389245f8f9e3c1e799a6db55d70df4a1a422af0020dd171a92099c6c171b26b00b5cb624c9d374ee016b96c4f6922934037b81612dcb607414fba1afd0a4502fae659f9286cd619f1a33256843c01b3c15b556dcb46294c03cb17ba7ab97024202493ddc284c356b96844e577ba39f77199ce390ebf69cba6dc82766fa88a3821dc05d042d489462f7747dda817be83585156e429b68f5ba0a0f964a1ab3e64f2c94ad6a9648838f990b855b91b5dea32d07045c07ab6b615784f99b5bae5b920c1438858df6d6849b20ad72dd72dc23972d9134455e5cb6b96cdaf268108bf1f1bbb5aedcaa1342e4b9684cf4e051d4eb835c286a5cb4289734db05e8b5ab4dbb3092fb371b3933b3a42e43592f5f2b21724967e5c9f9a772f5d36e0d69d26be7a25972dc112d72dc90558e28e2e80c298f8f75d05cbeecdba69139cd20c983fecc9c71ef1cc7ab0412c7963a8f52c7bae5b03e68b107399009b0e1f1f13d7e35df3cc24519571bbe78d3451d1205107a3ee6bfa9abfd91910f5ab8bef72a74a1a0c7be8766947ebf195127bbaf358d69aa0391914f5abf1a7b10e5945286e87e87a6665f8ca8b0e128ca9f692946d4d0f4d587dd4a8eac45aaca57b9e83e44c3b8b26d1cedb2cd49a4e44b9efa03a0aa9fed7753627b043df82d37ff406a2687c9c7ca6ee3509b470a04e09c0b41f2231e16c134149a7f94a17baa2f84b7bcfd3f7063668501372d2e5b5cb4269e7054d7c5a516845cb714db901f77e49bc1cf528dcb2d871d01f0739b358f72d18f53cb3899b9fcce51d1573b12a28e89a9b01f280fa407c1d04ccc435c266555d4e03e9a2d9828e889f5f4d7883d35f85fb21b2ecd88e98147451d335108d3a238452244c23928eb995ea08f38e52851c1ca6e291c022ba65ce8344544862006a2 := by decide +kernel
lemma t7 : OK 0x1ab119 0x7a5f42f0dfb9d1dcfda5353190e49a89a8b45d2bb8be56e2f717b8bdedb4b74d1038be11a8f3d9ec94bebf79828440661d87fb0ff31d4b114074cd4d6cf5a301e53ebce8fea742db6cab657089b2bb2bd2bf6b80f4ccaf045476db036753560350eb8e472f9b97dcbf59fe702a0c79775eeb299c9243b0379f21bc37186e30dc3ac9c5247dc335c4f73759332624f5ee97627b20e9efeb17f70ea2c61656eb2f2967677593765818b1bf339fccc6d24d3931d766a8b35d1b7e61e672b7b762cda6ffda61cc7d2ed2feaf690774bc231c74c10f4d81baf759eb78f5eeb7dd35ed57b14fedcc8e98d8263680f1b2aa6d98f75d34956cb98d3d08726038e6338de660ed6aa637f70605f238c83333470e06f60781e06fedfde0644fec1fdbb31303a74c781bad9a63cc226a2c := by decide +kernel
lemma t8 : OK 0x9099 0x1d17b8bee5e31fce3174a42a545b2f09507419c6ccbed51c798d45852f417fafdce8ee5ed29a8f643926a26a21168afd93cf66ada0f1ede3f3f69d66b05c3807b5056859e9dfc860ad35ea1560ae48e89dde9859c2b9121b5523653536b8bae2ee5f72fb97e1257e525cbe00b072397cbbab4eeea607a87cf2ab4a0d1405c2a1185745092b0a3b005d448a810eee37aceee1316237e673f98f6d24d391eebb3545912f174e36f682a544e2f95a1a0f1ab659c6ded521224399b2d7d691f69aa83e2ffa4d1ec7da692d12a2ecf642a11a4beccde84610f4c11b055a9471a872eef66a82bfe8530aa60478deb30478456cfe647b446a2c4a9790b837c4ee7460df13dee1bbd8ebaef64d24d25945dee21a8945f15813cf67b366ecdb4e8d200db717b0dbab46d81dc9c619271a08a01353159bab374d84ecdb38bead60751607d181b6d022f6c4c0db68c922d203986db1550e6cdd60e71ab21aadde0472397c8eb1d65339240c9b97fb3b97b6b4594f92150170203ace03128b1dc1d785ccc65816a72c7611e03287590eb2cec8eb26ecb316437e673acd8a443afb2555dee55b48eba6a175f5f8b66c9a3bd8eba692d12a262d074188b308d54b3f7b29ad122c778b923ac75f7b034d3ac75f7b034ce49046aef6ddeda9a728b983bc275566ecdf7bef6048b1b5021a3099def075b77bc2229ef632fbdb6ad471d31c754cddee23b3dece3f477e781c6518598d45892f6aee2e3b2ddda3bb8b575f5dda3bb8638ce3b17e00e3607b1c7471d30cbc65ebe9c664e98e362c38da8e3d17ddd921c7071c23bb70d0d77bef7defbda1a0a4348071a01c690d490d506f8444460de0de0de0de4d518c06837ac417c254c9c050acbe945fe82ea40bbbcfe2bc4082ec0bb080679e8591f1d6a453d62132c505d4809a781042c4fd19ee82ea424b8bbb2cc99783e900090181761125d8a40625c4b51262d121240232c4544b29f090927175996502f3417521c2e9e3c6597d89f88a413241361c2e2e3baffa3d3e49f1924514487a3ede311a6aa0ff18166e87527578ca949a120cbb3642c0ecb6a027a813d5b0844b18875e53f668b45e53156818c929aef71dec91d22c6ad96bee1aa767674d541ecb257f14a5095e84af4807a755ae63f8a380bdefa77be8c54cf229257f83fbdf28066e9cb796c89fb331e329ecf6681ac4a846831470638e8e3a2a2c2eede1c00911c708985f3c59d7ec5ef70e39006b2da1c688c510d44222292e92e92f0625c0624b953baa2eea43ba50791c1dd8489712e258177569e13225903ba94eea42d3bba8eea3ba9894fbba998905222236af6af6af0655c065ab9314f2bdca72b8d37e126023ef5a358914044445c9f4ea3508b7b605dd66aa07dca101bc7b5e3cc94d27aac41111326072727bdb386d5014ec350db517111142d48d2a2cd2a2c406072e2da8df02c41fb01af1e13a607aec9e3c9a04c7dc5edac336260ad31eb456e13a0ae38bf24469c36a740aa9ab125ddd029b2e14618b016aedefe517d851882700eef69d68c938a0cd9e80ec8e38acff471c2386e1ab38538641ce82a871a40593ed64fd351491b935d066d00ac23862258fe01200aa055224d08ead08d202340c71756e140174775230965b62d454c0b05cf1fdcf1ff1e3fb9d4efa53be98ccefeeea63baeebe3a77f2019ba4f5a897c4bca42b9902ce15e90ad460623e24502b8d28f0ae05611750aa05522f1bdb4878616982b595890d4e2e306ec1f776152cb78591ef07691ef8a0ca7210c02401717116a7c94627c6072538a4450fcc489622da88de3c9cd1626290765b26189b50312cc1f900230c5a670062e5fb2f659cbf8ace19a2554ce0f52c26deb3bb972f0a80be4c00ba0108020eee51109b0c58d306e15fca5070a3104e0071e3efe288405d8af4f500f67e42bcb138bb8bc330717a0025630bec26a3f12d21c21bd47752189f976598bb211f65805c05f8b00eee3bb84494f9494c9601dd22c02ba93ba8eea4633397c1dd891c4c486e9e9e56ba814460fbb3b53c14430801cea30d566e5dde5bc6a659f4f8f7deddd0768e1c24363e63db55a346d1144bc5d227e152a2717cac0d078d404e36f6a809101cc7173d702f0e8c404f56702441399e8f4ee5bcc07708e415cb79871e5390572de60653b31eb55928912df5c4635602cc407b34f514af2cc635436c0e3a60f8c11669c7c199101ec854898b84cf2476a768f5a6af87cc8972adb509a6a7d703ecc8249829e73fe9af471c0126c92a38dc436c0e3a60f8c116695794f8dee53e25db846eee4d1c74cd9307ad046e6f4470c3046c23811b5354e3e0531db09d5019f7d0be023c7b7b3047844da9c796f32d803b838c8e322cc72fb41f488d089517a3f4b7b54e399b2f09f3aa690ae4d511b99848d8473ef277659ed42cb75354ded4e64a3fe4228a7eccecf9c708992869d84886a2c48 := by decide +kernel
lemma t9 : OK 0x8059 0xb0bca5e82ff5fdcf82f5dfcf75aeb3d935135108b4572e7ee79168aea68de51b4d0f14da35623536bdf3e0b917daeb2f8f42490e43162313bfaefa2bcf746c8ade162773e0bcf75ae94d95148b457a1ee5b469aa3dcf75aeab0914e163516254bc85c1be79d9d437cfb5d753ec9a89a8945f15973cf3a8b257b17d8bdc7cdc2079b86ac86ab77df3b3aa2dddfb2fd97b8aeb8405d70c590c86f257777cfbf3653ef28b279d9d9f6baebcd95128ba972b48bcdf9b2359839d51db914b31a8b125e03fee79e7c961adf9fbb4f770d490d582d9dc9682e82e82e82f92e5d2acac97489235df43786b637c6ff769eee289232586be2e4d3547388b895b1f7ea5de571a3567b4463623a24afd832afc88dd3eeead6f770cd8f5e4cab0cfb3350a209a8a45a8bc9792d95ecaf82aec01024bcf1798908ac95c35c5bb9bf09e8602b120a4a4a54df9b8b70ad24393b34e5db4d585ce07b9e45a2b22d1b40368d58480679d4592b81dcc6fb0d5845cefcfc5f2bc3b2efc6ac2096a79cd64193a393c2403576bbbbd8deebc3b4a771890d2d2d35ad75e4b6f492344925b31e70b2e5e040e3a92d025a1620102072615d82cbe7977c5eebe11f7f18b2a6d451ece4316120183588e4c1c09c4cc67c3eedc733b3542691388895a56f321da264b63792c299212621109876890ec45bd8768892d9b24bf616133888b70d72551ccac3eecade651b22f77eec248844442b0ed11c623c73271f66f5784e2a9a8b123a5fcee1bd79f9d237acb9f690326a26a2d174ae62e95a73a73a73a73a73a73d167344e2487353573a62cf9cf9cf9cf9cf9c8ba25494905846fa573af3ea065b6f28b179f9d5973ed20654462d6595a4481a0646b37d3d56db2296635167bb1aca5a6bc97e4bf25f92fc97edaf96271639a9ab8de0be74a589b01602c0580b01602c0580b01602ca5a54244a8c12c414ca1d590eac873120326b136aefabbfb96926926ca23360c1cf75aeb3d934934951619b060acb9f6965934934951614b4d636c969a84de1136390f7844d89b0f626c260b04dd3616414b1b43dd61c24a7d8e84cf4f2979e24d026c6d22b413373ecd07b0f620f6be7e334380bc83db507b298728e89a883de11e644880d4522cc594be17c2f85f0be1645c29b9428a28c40a569ac4385785785785785785710f2698bda28628ac483060c13cb07814f2b637dcda690511a71ab0a0c18307f583c95b0738d38d5845194b69c2b614b2692e16935914948da84c3db566b854a72613741ee993587b4a7a6fcb4d21f307b6a870da8d42194a0bc72569583c63fa2018f88d134f575c9e1c9e8b0ae9604e234086d0f8a7698219a3f01ee5d94a64bbc43848c53be87df7d6df72a0aabc2c228e6fb9439c8e27a4886fde7256b5a54d977ba54c7dd210b16fadbe9b3aca10fc9e0dd2b43de15e86a2b649c0cbe494f21cd7ed3ebd328e087faf93d46fb59be833317e9c229be86fb881ec4d8c3c969ce114d7dcdfa2633f211acbf72fdcdf411ab101aa75c4d887dafaef0f7848a7280b1305c8bed7ad7acca3d665a7c2cbe78382e45f6b94a4b4f564f8cab5a316524418305ad6b726d22ca29626f4424b04dd34b4933bb5a6739f8c4a905d962fc79cdbdf64287313495b2cf206d45106997694c88b90454935109fce4a41ff1c8a54fdc2a63d03cd930b154aee1bb8f697bec85d966b659d13324d64aad33f410d724a0d16723d45322f70ddc55609d9651062c4064d626c998e4a883dc8c8fd3c95244102a4a1ec89d523907bca2fd0ce051333c6473dd6ba692912a291cd57522ed6458accbad548d5a599232345c297ec2cf1927e61647c732c9b3793d514b4d61ee443da1474d233940f6c51b53509b29626c3de8dfa454828ecb17489b02c04b41326b6920f694ec94f4d44f9512bb34fcfa75575869dabae1de5a8a3a6655780e5ec74a353b670daa8b8d4e1abb3926292350d3868d5be9fb7ea5501f1c97ec7534a778aad9a5de1125bf1fc5069929a53b4cc0f662ff11399f803516214bc6bcf3af394bc6bbf3af715ec1aa01a99de74a5f05f05f05f05ca5e5d2acac9748a010de46f8d7a37e37d7b8af61450166d9b5efc3f1672eb4ba4c51cef6c14c55e4200a5e35d08db0681abc3f42870e1ba6c4c1940373bf29a167916abd95149a8b1a894598b117117117117117117467e208ea2474012bd2b9b78b7c5be2df16f9b7e57a6262e57aa802e70951512e752605200de3881881ce2186ac842850a151fd6a95fb21c6ac23975ee2bd846bbeba378a370c2983a2ef7b8daa106d81b41aa6dfa9c79e43c81dc1ed846ebf7b701f7766ecaa3e151e1cefd09ebeef4c06c0da23b881b0873ac9ea371d4d63f045473101ba3d7a6dc7c0db01bc2e72e7a93a74669171b143a13aaa8b94eebd94a1eb6453d6a8a49c88e1369830037806c220d7ba2b0736e4efe8108006e0f5e01ab201a9ddf3af46f36fbaf5ee2bd816405f3a8a884df3a9306640521c40c421862c8515109be7be7f183853ce22556eb04010831614bd1bb075ee2bd860e6e9f8ba7c2f9f2ec93b8a9ee58c5d4ef4f8657e14f7ca2f9b09ce13985f3df3f13fc256b8be0ab83a3e26e27bece2f845154fc30fac9f5963a855f25f5b16e6055f055f2025df04b9ea4843ce88da1349f580abe3eb08835ec8afaca5e51d46902101f5c3eb803cb31640359b66babe4eff16084d8bc84046bf87f7cf692a2eb74284a7734faea0286d337139d172bd9514a8b1acd09519f6fae9a48095128d144d22a740c23b364d578e64fb8883062d7d754c191415b58322830675aa8210e45b4d981ddad2ccd96be8e7a69aa83be7b0654faee367d659371d15ea4c412f0dc167c55eb0c3bb07b30abe15f5a74c343b6076d586e3503b097f92629b270681dc3501b03664f46d389c43bc70abb35c7845f77d17f10ee332bdaebf0ef322363af7235ec32001a8b1edf80fc23f34ce5b3407f11f88fb6b54cfaea3df7be674584898e464669a066a08c5bc8447ce3b8dc1e20e3187441d4e38088f955c6d71d24034bf3638e9a72fce8e36a6a6af0fc69f87fe1ff87e34ca9f9553684110c0163787f58c1960b6765d1778a82ec0bb08ce88cf3df1e524ba82ea42473b0705c1832ec1d18a72c4ac773b060c18304dd3b4a932b1c60f14c900c1e1d82e1d0c7f1cbcc121dc2d83d62f34049759d7b9ef812e80ba112eab3009765df47fe1e079ff872a176110098388a1ddf4dc9a62cdedfa1a75991120e02ea44ba12ee88da04c05f9492e813deca2bd5c5ac08e2a0bb002ec02404bb2ef17079a213130d31a611fef6d514a88698d388fc47db5a88f954e3d909d350d3d1d15673ca193b8d21234691f0bf6a68c29ac4b4fd1c298a3438d244679ef07992251746e373532d922183c47e7de9bfc38229b810d3c84211081b5ba6e8885298d3038e0200209d983d142812c84ccafcf3418f62a530289be7b3766f9f54c14d5df91513513dbe52f5d37425a240157600c15761244023245a8be660ce120c5c8b93a7e497884130a09e2eb1f8e8783bbb94388f3d4f7c286441040728496092eb54968e842ba815837481dd804978901e2fc59150331cd80fe03f80ffca9acbd03690834c9da86c80fc99f5d12bd2be57afbc4e38400182aaf7d67470a37546f203d5d4140704157fcaac032728de2272b915332a23ef6f84b577c40c241bb9ad1410e5f23a5162009e01859cc2aeaafc446120bd017e0ed34a47d6fad09d1021e021c2030d67b9f6f0ea3091b1e166d097e969c2d3da74090ed61dc8c5fe08a318fc053e17188a6bf4876471c1c70946cd3fefd4a76501548a36842b28e1071c0059b490039c2c15a6c9c346ed8236a6a737b3d911dca183c24767f1c83e183d17115eebcc84728a08845496c8fa3815c443b7ac7dc22fb7dad6bde01946c29d94221088db760e886d9e8dd165d904051b80ac40028ab3460779a74c6ecd1b51803689d922d3b11bec93eb2512f500157e873905081b0ac6fb09086fd114037ccfe33f747a4a378e0ae6fa089850ada3a26fbbee8d1b7899e9d9440051b0701bca361146efd0a933cbb2080ac0040648f3c38cd923cf0e551b6a287887aa3758d58d411ff0fe23f11f1a645946c89cd4a78760ee08008c4049104e64d3037bef888c245fb07b1d29d4460d83fc8904e20984061c260f51848c3070bfcd4d6f7d9205e2a0e12539143b1cc9812411fbbb441128b85f5df3f45f6025d0fbe42ec220d3f11556aed7dddeac0bd47437a89eac220a1fd5a8beba284037b0eec40040bc11c8f34402ecb311495a12d10a66d51c4097fb38b1138f00a2e133496a314ea26c74ee9d448774ec445a084bd11409612f55e2693addc20974dee7c392ab044b67e5692ab556a8fbe20f560e157c49611eacbd6f48d08776002372cc0acc72492f1ddc29a752ffcc2c63a65256c3b44292b69d44157fd993116840053cc1a711f88fc1222b798caff91e1d83b976014ee20a733b354a6fc885d69b8f32095a56f321da214bdb46c8acda278768856f33d5d563a5308f46c88ade614bd321340a4b662b799eaeaa59a4bd122b7999346ee3cc977a33f8496cdeaeaa1da253b888306d9efd22b8f32095a56f308b4effeaeaa8d9143b4482b0efaeaa0c1d1aa838488f39904ad439923f9a6d439985ab490b0b3cca50afd2b794ea6343d57d3d13fdfd9925e84fc2b37b5f5d551b22c3848beaeaa8d9178a204b9a7c09792584880de4d01bc28561da23b0b361aaf1cc537f8828ff006a2c480 := by decide +kernel
lemma r0 : Rejects 1 3 (initial 1 3) := (fork 0 (fork 1 (fork 2 (fork 3 (fork 4 (leaf t1) (leaf t2)) (leaf t3)) (fork 3 (fork 4 (fork 5 (leaf t4) (leaf t5)) (leaf t6)) (leaf t7))) (leaf t8)) (leaf t9))
end Dimer.Order13

namespace Dimer.Order22
lemma t1 : OK 0x12345192 0x3ceec6dfd82f801e080512c6441ea9422c24930800a8191c67807cdc7d7f008c4d24ae402daf93ba20b9095e3f407c3134626e46271006f0799b1400e334760989ef74928495c942fbf48ad8b278d8f63fb742f97dbabf61125de3bf738c70b1c477457e82bb4847757ea42157694cafd85774017eb9ae9768e424901240e2436184893883070a33ed29b188be6896cf3dddfb7b2d44fb6f45e423f006891e72fd8881787897798cc15de2236adae15dfb215dcbbfb78cfeda7dba2f736382fb749b1c2221a8681bba371de11dd2bb48e76e47b22239f47495de2bbc25147714997bb2cbf7e37cff0a52ef15de23b0448755dfdb44867ec9ca5d823b4fb79f6c22331cb6dff15dcbbae60aed3edc4002bb032edcd7073b88738b12302c0fa741b757395d87b92610420aca2bb757d16519c9bec0c6c76296208458d8ec424ba1f4f2c6c6e462b88b0e80c976ef88b34666891abec35128a1458801677cf482474042c59ceaff13e791411c51163f2f8a205300a71013cc81e6adac621d48ece6757357fd53c6a041de64544042b48bb6a26530e36200d5fc1c0b03f49c1c9054d5b611c9a4e868937438f839161cb8fb808f3c09dcef2c79611008f3d0d73a20d5fc6e9c8a0864e905c5020813ef37217a05e839009d49f8c28593bbcbe5fc886af89bab488c2b8d5a53756e0f2b80bd827739201d84e9e9dc640e49e32d02a227dee5fc653ed420d6f3c6c74098271c700802739c7a10d4c29dad05849da706dff440720049be93993d132b926ccba709a042c7a358f44393011c8fb6649c3f0e138085351234dce7de1fd2fd113cd397f19cfa53f34339f2724273f58f027ac7837fa424138a5fe9ba6f9b68f8f2879a91078e51870ad9236e8380122769343bf87c77273ee8f0a65a693c09e6c220390dc0ddb2868338225170a81dddefd804080c90379372409e319e0f0f72231699f19cfa53f342cd87493848701ba0681ee3e22119fd2ff95f4b70924c1101d45459c9b3447e5682df73b1d9f52fe724e4721ae7bdd3dd3e9b4cf8f6ff077e3a39de35b4fa2177331bc7e26c49421e534381db1c132446ad8888e71cead442c9e2c185f2e3348dc82203abbab8cbeeae0e75707576701bf0608188cf17577907b7c5dbd11d5bbcae000c783d2eac8ffdc18ce11d5b01fb4bd0779401e1ef6f884356ce73abb93e452dcee13e11d4944c3f8ee8cfed72fe0c4b546742026d683ab59c77cc10fa71cd5c73bdbcb01064eadea6172ec0956b2003abd93dd5f0ab1e07a5f925eba6a534f188b4793abb663c1cf339d5c13268804f094c81d9252dcee13e28a92893adcbf83b48dbb3071fab90804767d38e6ae39dede580832756f530b97604ab59003f3937ae9a94d3c622d1e4eaed98f073cce75704c9a2013c24903abf318e6aead44a07b497f1e36dfc78827b976440079c7d1fe6c39ceadd5813a22cbf80761515e9de5e79212c728d73ddd1f94ec4d5cebc9d86ada12675f8680fda756d3af8071b3a3ca21158ab53769e237684de97ede5739e2662466a2877311862521f95d8313406689f6e080a3f94ce2f2100c0f9f7c944aa68749e14d2c866a6c186b6d4d73187438e9390291c76e90ecc337211b3167720b3e31d0aee39e3abeaec339e264914f1e3319e2a6a40203d9e49fc11677054c439cd4d5dabbc7788c2896ce5d817117049c46518bfd85441c973fcece1a94584857b8da45ceb7f047cd48363f954fc40d3a43e000b1f227ee8e8868ff77635d03cd39a734c7dd9ce2a6a39b39d06b3a3fd3f31fd9d1826c1535d798b16743b85444c26eacad87b7b93b9e4441fc68f6c93699a0dbdadfb1abcbb783abc44a94a7817785109d967ba78d76f43561070d58440d3fe4d5ff973dbc9d5b8d5c33ba035710eadc0034f24fcd5bc39ab600fc9c1d35631e2d0e73ea2fe705db9ccdacf6778a70400b1d119dfb3bf8a04c2649da026c3b300800fe6853a21b3c27fb219dcd5d33f2c279611181dd5a1b08fefe44413b3bb3bf9b18f47578890577a3c45d08c0fe54a6e6366078d005fbdbd3c5ce8f90e8fac799b8edfeed6ffc76ff48287673fe3aafbc0814f98fa942b8701b7b1abc757976f044cc7f9ac5e97a36f444f27a73e3ce1c5eddbe12a5fc356036fc2f42216d357f80bd8879c00b6f83833fedfe41e6c439d3efabf144ce7fb1d5f8a04c243d1a9a3d82a7e1d155ff92557d74974b86dee2f70083abc4412694c0bd2f46de88976fb276356036fc2f4220c5edf82fc357001fb17b10013cf42e2f22056b813a5b3f8c3dbd21de575605106de062011c0189d3ab6807e19e5600fc1e887874356ce756b96863d9c5e93315af4fa6b9ccaf8bbc657c8fda28879d781b545a356c7ed11ab66d37cd6ce9c22ad4d9b33cb39853958b33b21fed8f291433ce49f32bee435f947c53af66fca289232be8ec6ae6537ca45b4f83dccdeb0b31492144c474d9fe02f948837fd99cb6c29f948a9f330f719bd233d0d64248cfc337af2911ab44ccc6e770d76ede781dd2d6afc6d5f44a07da69145ed07c3c4d1b69c6af058df87a238a228cfbe2894588825cfc005b371a73ab9dc1dff33923e08929903bf587fb3faaeaffe77967cef85ceed5ceff0e55e4fe793ec6afd17132f4bd62f58bd6ad8cb632a2350b21642d6357ec33e0b3a0b416b1a3ca23d4544f9e776e776e960a6d4c49c4652bfca1c42c75c7c88e6bcfcb51f9f827e6a42f1fc136218d8e700150f9f714744147a2b03916a1e9dacdd586ba175d07d24911b428e28f869e5f4e8c49947e2d3c2a224a3ca3a47f72773c8829fd45ace47c674f0fed6fead5f911fc25de22116b9c5fb85131df0ff846c5abc223fa41c976110c6dabd6d089a9771001e207a65de073b882d148f4e717b92f39c46e552d3f82fd11f924526e15fb833cf44f7645c77c61caee0a3d0805ceb1fb666b9ddce2a40220d0c797ad554ccfe6b93bf58a9a7089a9f5322a1642c8590daf97f4d4b57a2114a8b4ea4b696f29fa774b6663ab85b85ba46069f3945ed567bb217d05b85be4d05be61aa48c0b053e57f2d48c78ffa6c375f34cc86f92eed2669dcd6495246f6f53bc4c6eb3246919bacd86a8f3999244f5dbbdc6b300137c66f8f8a4a599244e8f44f35fd8f0b15dd149e337cdfbdfb20c7cb364d5246eaf0268c6ae0cd3adf17c2734d4d6ed3ca6aaa7ad35754c8e9853b50d11936260a644aec55f66268f21a6cc18d9914eac0f447769a38b34e6aad9fccdd7d139d376fd375e9931418bcb6363f57ed84bc70b1e9f3df76d25bccc27893337cc6966d1aa79e692caa70847f48023c7252582afb6354bf247d14b3730b68402cb40c8a14cafd2629f78ac5ccfd22357554afefafd227d7e9bacc5ed519be6573d12c5fc46a3c010dc2beec0ddb1d091cde8a3a4689f4f6922b1aabf66aec5ca1a7812211ba72107387a7575585108b98040babaa11a0798792468846c898ae4eab5c8d9133bf8ebab24f67bcdceb0fa239be63ccc86e94dc91e0391b227998d7312381697669266cfb9a48ac6aaad6077998d737abf2cf799b248981f1ded5ec6ae9aedf35747e9175b9f6893a4271b721d46cfe667dc79eaee8dac667999f7d27737ccc76f35634d2545b8fe17edfc8fd22c9236eaea9d591b22337cc7998c5fa241b1091a476af66f7bc9bb63a468879667888d5fdee91a2246d2ede5a6877ea409c9234429a6922aae7e78f91b6976f2d354cbf697f2d53c4556fe8edd59bacc7e9171becfe88d86bd98d5d5614422e6206caf9bacc81e54dd66d0fa274e49bacdf6c6de6eb31fa4466f9954f09ca914960df0fe559569766337cc697697ca9102bccdf3343e886aeab2d88635237002eac68bb66f0fb9ce6a := by decide +kernel
lemma t2 : OK 0x1234d192 0xf3bc7ffc7ff85bd07ec79d838183ee3e1b82c3ab7577f6d213eda3b85760aedde391b6f01c458d252592edd7d24c26d04b19107af2886c249308071477f79b241ceaf822ee81d31d04ed7d105d8bb3d7d110c53e017afc404db98f0e64767305bddbbe2b4129825888c4bb487865a8950f887b02c3f1c773a9f4392584b87a20881619de81e5d858c39c9fb9ed447b6108538bc805bb3b00b77687f1de19d812dbcd172211d7dce0aa790e657b2bd95ecaf657b2bc2dd95ecaf69c2b039a8dd62075118b98bd8bf17f90751393bc9ae663f8f3e7c626cdaa82019a06d3dec2282723dba94edd31792a78a3a1d5e58d9de6d526863d25023ddd0dc8793c062c2079e43ea0c18b80377c5cdd7a08d1762cf1f6c32aa0dd6317b94c2486ee3c6ea4d1bae00726ceea7a5b051e80b33b0e7be4b19d90564c1bb0090e6fecf18b79e043750dd44c0317317717e2fa5c145e8e6f7157dceaa7caf969b89c8f36ff5059ca0f64ca7b6f4f76cc7d9b549724b91e515122e5b8450094dd0b4f0590d8718b42861cb6dcb6dcd93f95b70ad3af677e61cf8fc3f36d787c835fc82d53af6b1871bb3afc2d82edd3afc5b6e6bc7f2cf03493afc5b708954f6de9eed56901b57dd5a63bd42093f96963dabaac7f84e288317317317317317757adb84914525dce93a4e4ebf13720844f43ef69687e9c9ec070a75f812093ce0b6be46dccec829f5fb38a01bdf39f049d3af63741c8b6d6dadbc2c12db45b610d6ddb823b3b037620d1000bb6a7d6dc9a0ceca8275eda1f177a1f4a438887275f086ccd9d39939c48fc77c770e336390bb03750dd08384f6e3bf03f734d8ef42ec0a2228d716263cf6c9d7e23009719c33e75e25c46d351e6176898e6c6e98b7137ef68530703da07c5d0cd8ae60fb6c3fcfe4db78909cead829037b14b18a577f6d11dc14bbc4db7900ec0d76adf4930928258c883d794436124984037a05f5f8fa070bb46324b007d5d03a63ebf8072010d75ac3586bc2b835c170643989e4ad38d274a60d7eeeb586b9170108a7101b470222b4f49d229b1c481924ae402c0e136cf35d21d00435a1bceb9d626e2536486b02568f3e1b335dc8e0d6bac0e6bb91c40789a1bcebb27dcc2533888e13d278467638903455aebc7e80f8022689ac04bb9fa69f627d840d61add5f91f8c1ac83586b0d7eaf0c06ddd0de19b01bc5cdea43137241abc14d67cfc92f53584bec9b4dd5b7782f6d1d02dee58d860ad04711183ef7682f2fd833edef3cb5a9f5eb96b6293c59b55004f9f04750f62efa668a262b4124a1257221031ae8761ece2591af1aff94254e2b18e9e35e35ebddfa8189b114d8f7960d8a42773646bbe4770c488d3e817a105af3ee63a12062f600b5f31da7dacd7874fb86edc3f6ed1d989eabf248c5ec796110b8e147674ec26b136bf429d926c99fc22abf24c6ae905e817a91a2156e1357b19283417b05eb800bdc2aee51ea1a4b55e1ce48d27a0739bdcdee6f737b9bdcdf16fead0c617298bda2073175bfadfd6feb7bdd2090c594fd0d838f052b087ab1daa7f5ff3fefea9920c52b808507807a3e7a55fbded17e8444dbe6de28ecd96e5fb812092681bc9b4c02ffd76bf6226a013469ea56f3c085ea17a8981d6feb7f2be57366e06271127fc1ec6849f73a8b880709d8d3a019f8b762607268db9d158cfb633e1a6e61c2dc4dcef7dbbb0093e061e16a763e9059e509b5adc9b8f5cc90a07f47135b81fe8ec0915b77c26d371281f09fad35215f45ea665b5f4f069c990f50f06d3b89f0350f50e140659f09e30381ead4c4f6ea391b8ea5756917c9b4e39b99e1002300f2f6a1cad00783a0194995a0af2b72df0cb7f201c00f76153db14f86b1c3c5093ac48703b7702d5d92e70afc7323ba99d1c51eb2dac2f72721df2ea6e47c04147b43ca71d30b525fb4805e90ef8dbf5d1a30b00f8f1ca6669d2f2fa797d643a2ad228d3f40fc7c99e380aeabaaebfaee7251fdd8a0c78f91f6d709d93816c1e7a53515b55d6ab1019df6497de958733679094800555fddd81dd81b77c2784e29b24087dc03ef9a4fb95d681a112709aeb55880da815d69039a4e13aa2e2032a3aa38713fe2e116f27af97a13c22393fcbddf2f470d3de5f0f2f763ab89fab439b0881247c039309956901c26848f984d99259d55be62785cc984c0ab4839c63f9a4ecc78fd587de9d94208933d1c9d839873a061151df439d302ab2021f7c75a9d942123814c283132c98c51e27e9459b1004751f151ddaaec6c613f97a6e621151fc51e5ee797e3cbe1e5eec751364be59c70e1e9f2ec8ab581f8bf2f8a68678717b90ed63846bbb355f6915e8ab1ac49c9c9f97c3ab89d8ba8bdf0762f6015f8f6c94ac1f36f0fb7e8f4c5ee5530206fddca466e41bf245afc5df02efaae9c66f7f148f402bf1131c47e1f186afeaf262100923e51b022354d54c59d0dcfef806f1a9d2c274ec925a8da56e559f6477192d2c06f311d9333f4e30543223e78ba15e90af48fd54db2d627f2815f45ea61ea86d815f5630ecb6923adfd6feb7f5bfade6af86e124310e3f69c6e4bd2f6fdc23cfc27642f62983ee5e96321c8c70057c221c007827dbfb7f6cb89f87f7152b3e96d637c459fd1734a3e16985583daab5a03856b77ab9a6987af4e7bde69a53153c3e2fb26e5d873c5fccff481a22cfdfb8c4e8b4e92149c1f5b4789aa747177d459a0d426b8b5a3da3bb8dcc312ae16cff0a12fd7db264d7ecb4c12898bdbf70be6aab7c1b02400e249a06f26d307d382be9c94ae95e1c99d5d1ca0d75378e421487b51db173a4a7476d4ec726de074f15185e80122cdbb1659fc1e7e5323b4c767ce256a3b04a4aa3fedfdbe9880ca2c204aeaae35df589d366e5f462203cdbeb5336a330b801f7ad71f1fe483e4a56984f4da4cff119efca62a7c4f8b1c0a577ee4c44abf7bd31ff39ecd9ce967fd9b383ee668613d213a267f0a567f212299ddf4daac27c622be9b789b06d3e28c02a605ef1a8eda55e55d81d89e39d56b13c717a85e8523b2849575d575136b1db4eda89b36f0ac7619a7005ea3b83533fd563b942593c63f4cd2592f13c39c67bf233de118556e1302f77298edaaee844336fc06920e77ecb3f27ff1e2e846627a4eddfe0ddfe15dfee8057a541c77ea14de394ac223582d4d8d5fa5bede96ff7f492fe23fdfc5052b752b80eb7edb1e96057d7cbe2a95be6fd4e7b99c17e839d7ee4fe6fdfb6f359b4957ee3217bf0f8d1b147706b11b94ecf68682f64a1a326b4b0302bbe967a9ce4f4f9c48cc7af67536b5fd34a02be8bd44c07652bb82e28aed5dae3df38444074c448f7d818d8ec52c4108b01318f3c0a27538031b1d8841ba1f4d8e36372315c45807473b9323843e965b33475e7cd4f4c788b57cd01a96a92f797bc3a9191f63b0b2fc9a716100d63ecf7934a3612a1fdfea3510b5f8f14c74ce7f15998359f00f2691d715230c967753a4691d263b3e58ad4ca8f0062748f1e4efd00b359c59cec96e4d11cc68d0460217a46cec12391660fcb9c506bc92fc983e8420d4991f469e711bf674a3b11a4cc86e06f9691bc6a041de74544042b569eda8994c38d880037f0703e4f49c1c90571d6d84723148d126e871f07a2c3971f7011e7ad373b2b195844023cf235ce88037f1ba7a282193a41714082b4d99b92fd0bf41c846ca3c6142c9dd95cae13a21fbc4c8da44615c7ea53236e0bf5c17eb15ce4807749d3d3ad93ef96c5f88cb6b9f444fbc9649f99fd1231de9d6d02a00393bdfecd5a7c4e17ec6d370513d240056be938e3d110c03d4410ddcb6a3e693e889b0811012ff09aeb84f8d9fd22100833043762d63411a70f12fd83d34da4443665f8c2bbb9fe27234049d3851e921cfad3bb0f7d72da805a64cf0af7fd36b4ffc11132b95d172788822d5dab4d12351d1db07b7bfa6f7f1a6b918a08e073abfe22c1ab98933d136d9f525f8240009a6aededea5efe8870f797025e5c1f1dcfe7ddd24e121c6af79ae7f89ad38d3412498224fb3ec03fca11106a4038a88ba396d03cbd2177a23133d57fa348e478b39dd3f83e9bb0f02cff09d8f7223892cbee75473db396beac560d11cb53f345cd96c513d123c25f53ff6a04ba7da6088c8f893f69e723f6382cff57ec220733f58b17ea20108879b304fe3b220e6964487499fb9f4741329ec7ec21fb1186b006e7091bf48c0a9f1da4e0e677594210508620bbcac1440988f123764c27df005110ddc46dc01f9fdb991b02e0bcff838f882e482cc52a7893f1d75623c387f87eb258c41facf9e376e77e8387f08eca8039de4fc9b15ac2682bd79e56af23f5cd95739eb57b13ebf5a9ea69d589d89e93b9d895a4eb123565566b0bb6a6ab0c0dc0dcb1d15d9418420749678816ffa5dd8a22530a36002dd49d23dceaa6548ee2e7520a4dddcdbdf17eba5de58838b901d0539cfc599c3a3376469d41c4d404ea7fc0d5fe7ee87d3deebf713df49ef725fb887eb15bdf0defa3f431dca2fd084878c5be3a7c442b3f0d65eeacc3f391f6d3c8d04a6cc04e222da98fecf2763fe1e7fa644367e00b52478215ab423afb8a813881cf730084cd6beb0ec3a68f6c3f62fd8844a6c0016fe0f0b7b27b131e6ba9c0855327b59c524522c449a07c9a51a013882eeb9f115cf44fd04d9c0fd9f78411b737bd108db801a1f74e7ea4bafd0070fc61f87eb4fbe211459ce8d721ee828ee0385b46e921c0047611d6b1c83a8ee381458b57959ae3f5d3afc387672331b3cd9dfda35191d133df931ba849a10046fc9a63afcfc2367ef172b08846c8d8848c742a0569893e88887f72341b5412614fadffe44fbd049ba21cb6f1bd4fbf71bde088f733b869e9efcbf422109fb850bf6208db8010aeb7ef33707e621ce29420691b9f4a574af09e23c5f4299c7b88d820985c2840012b23638f441e6dad5a34f75543923c211751d47201f39006c69208d0ad89c3a242be92c9e1429f797e47cbd230b90ec206e06c4c9efdc4ef78277bf112c70d8ea3c5fa19efc88bf5220ed3451802e127940ec91e7d34e36772d95a68894af09e2fd4c2e1402009591b1c7a265b00f7561ce10d59dde0091f36ee8f9c882342b6270e890afa4b27850a7de5f91f2f48c2e43849ee58991a64e97ee77bc12adfc44b1c363a8f17e867bf2210da5a6900e2c206fe3d8f5a6088906dfb47e8a3b9ca3c8fe13b9de0f84f01101228fb27118d481d1bf144267c2e5fbe2813090f56b8eb023a48e993a4e9ef86bf70085fb88824d2985fb7ea7bd111bdf39fec7e837bd13df97e84456b3efc17e1fb0e1fb5fb10013cf42e2f22049bad34b67f189f7a4388d91b02889ef0311a0f00007d5bb9a7b72c34e1fa6559e870fd20fd6739f616c90cb5d525682bdc82af057a02bd015e87eb9c1257ed35fb4cc52fdfa6ce9995fbf429d33829d17a59cfc761e05c1920af7424e595f4356546ac9f2e74439fadf80ae2b675ee79c86ac96db533d0682bdce3f4fda63f58fdac567f954a2455b65e34b6cb2b55455b7885291e5aff0fdaa6944cc6a := by decide +kernel
lemma t3 : OK 0x123c152 0x79df9de67fe67ff25c4bc4792f25f88033965b064b02e8344e91c47882cb60fcb9d54cdcefe9ffd3ffa7f757077d8a530705abb8eeae0c77dbdcb5c0b5dd0cef098d784e77f2f9475f2c796113639f68ae73abca5af9afe5dc83a1d5dde580f2b827d0d6a3d301e54f284473b94fb4913ed0399b2b9df25bd629216205a99e60e2b4bc0046b53ae733aba6bc8c887bda608c5aec6b4fbf9087b8d047014422818e9f2d74f969c2504ca610f5073bc0c89bdda19e0e635d9289bac0b0eaf40f798709ae714448dc7c511d7dc239df4fdcd9310f516bf8c1bcd31bdc0a08c6b98d444246c7e0c75db1ac6ced6d8c780965f655e5848dc0becbcae0d8cfdef3f47ecbca0e779669a2c6e448d63e27e508a87a921ea077bbbf66263c6a315808dfd105812f206163217fe583f786830333e805900ac6ccf08b184403d62db1d6c74d3ad8d6c6db1b538a46bec03afb7cbec17dc50246e5f71aee8891b803c9a474b1b9971f48da8240a238633858dad3ff8da58d97dc42c67efa5e1e9636d8c29c7ee36300458d9ce6a6ac7ffc7ff4375f7d8a5307041bb8eeae0bf789b0901370137747fbc268de1103bf58dd1bdfb86101034bf422fd4840c4dc2ddfb841d081bafd80bf5c08188e175fa0e720723852fd84448076661c9636ee725afb0ae2f5a18e0e2ee791dda2c136b6be6d028b2d92349fc4025db9757090248d7d8553ae58d9165b403990dd8ddf366c789d1bb8102089b9abbfafec9ace2c9289bc1927bcc31a8dd1c826e41c1a374725414a66aefe8ebf9071678c8beab683b11bc6a3030a8963221e20f3c16de387e3d4c16c2dee5e76604d998e16f7df942da07268301621f28530282a6305b797d86539d881c656018dda3e206546e08c6d03b477aa332a10901c6e0619ffec1e949c8341937107734433c11d044de831375d50089bba0118d92f9a0b6b8b2fdd062226ee8300550731e0c8f9ab6b80b1bc6a31d9288220580301bf3e4b9580ce5fe3bcd42ed432b98ee8297e9b3a400b0e02040e7df00c7bfe431fb1e79b3c2027a9b3c60c7869a44005f9e06c9e630b7cb300ab04b0ec944c988c92137867c530137137037047b609bd09b89b89bc9be1088273570cc68c71400dc1064d93720d273e588182060e635110853823428d7206f78e15f7f4f926b1b9e58be605c2f7f0045b9ac4377065632ae0c3ecf09fbcc7c8e7c8b734ecca85fa0ecaf4a471ccb734046e089398127d286e91da3961ac0ca8442403905d05d05d05d05d05d0ddd9d80b5603ab185d85d85cbbb907566838130a6490585c11a7a402646c1064aa702d059ab337d5d54f17ae19362c9112d53c34da8ce86b273ad9ad54d2964c17bc046533b59e7c04c4b5efc57becc80534786359022b0c9b17e383dac1c21c813b37b20e3a160dad8e52ce4d95c9d073ca16553687233a2f93e370b069eee34b278b542f1b489e53bdd809394c1c58a19bb0dcb95cb9302036761dcb0eecf6483856ce169de88e2e07fd199a8ea62faedb071b79b8b2a4c5b244ceb078325b07e75d9e5ac0e2743d81a83b651a30aecdf502c92bc9f78a67b43bf96c94603b0afab64899d0ecdf364b0afa954b43b239c738967b8a48e45325379a3c1ceca6a6f4537b9271ee5d2e5c19087efd6bb3cd67c0e0b1ac4da4a0e68c2d3ea9f765b7322460b5ad064a0e6c2d417d5cd6b3eb9985937a67bfba0748a7ddc76e3eafa9463e7c7adf52c8c0ea0a7dea71fdd03811e0b989c366a4a0cf87ee4fb31a1d2338ed58e846ec4c1d9a9bdd8401d58ee2eb974b976b974b970642ac929e73c58c9e4794606ce17ed537816353c111f23aace9df06c7be44ece7422a9c08d02d0639d80e779d1ce4e03873a0a6858e2c0f3826d5f7954e448f5f6e4dc5b8de3e9c081b2b0f5e665fefa7db79b162fb7679b9671233e58e16e9f3f67ef080431561861781d14f5c139637e5e0676ebc6e458920682b427dcc589ef25851773ae7d6cd22f7e01cef62c0c78c780168e77cb92009ae9aee8fb96bb711259f76e227de260d1e468f717bf8254ff607203d736691413b634d178de4d3479043063c655f5fcc63f232aecac6157de02fba0731be15b32693279398c9bc6f04c9d2e6846557d8532f7e44cee81db6fea599939318f7470e77b073be01a8357d632bf9747c2374073dc6ed0534ecfcb2cf4eff071407631ab6c37fc437fc7d7fa03cbb880b2463f058e2dcec0193e2d8e1c79725378173a79f28b3d3123cb0894502e4f10df0e7170e47be5b8f008f7c0a39d4e742121ee2915081589233d95d07c09622a0e4908185d85c5d97772e0acf1187bb38250cf44a967417661248128f6d7b1b06b5e4ae402907e483e20b74b9b894d23efdae4663c049f747bbf1c9df0ec526d06d4d2f5692c083dd3c9b948ff47c870176ad59059dccfa1c80bacde595731d3e9a48914e76b951fcad630ee750a187655d95737a3fcd0fce572be5e9de704f8eca816533f2b4d8f3463c3cb839e6347871fb3f67ef2d9d47e9445af9693b1371817f394c567879b04aafe1507bac506926ee6b9af5c2d9f7735c5818fd2b2ff1df94c2cb2ff3df93a27302ffcad1cfbbcd270063e2e9fe9ccd220e616f9069b18526f8e7d3e63a615ba418de14dfa49cbf23f75972ff3cd87156657cbd32385a6f8c6b18b167717d5f914b9e5cb2ae63a7797244135d5c4d2c88617617c387a4b2b30b2592a9bc10ad984a1553c88a3c190de4de4a00e82d6b56bc19122ce479e66afc0ed19fdb2f9d3eafeeb0b95aee2dc80bfc5f612529c8cfeccbeeab9e16c820cc66ce2966f759bdc195f07cca83cbb4db935068d947b9b8b1c8f060f94f2e06c319b9acf7f0b7c02df22ccae1c646ff0273c0f2ecebd4671e5c8241118dc8b9257795bca5e54311e548f0e2124ca8a3c3084afb0a784562267818193b9f29fb439a6938bcad8e296027243098675f94e3533c334a208da3551f149b43b13cb92655cc0caf93989b9dc3583bdef1077e7258d076064e4c9ae09296bc940a4fb490b0f087a9f6a01d4c6eedc90a60e0c9c9935c1c6fc4de799151021e082990381999bf4b7ef899d133fe0b175ffc7177f8c7a2050633d13396ebee35cf62698f2acb87a748bf6b69cccff4e5634d2f44e34ee114bdd91e5d466fd2dfb4a23d109da520b3c6f9f057d1315f8a8c7e4d0496c654c540d31d300d6c7440ea2e7788fcbfa46bec0fdb81d87325c1bc6805dae68359b9dc1dfdd3fecfdd540cebc9f607b1abe06fec4ac563aca135ab19e9a84dfc5c530e4dad4d0910dfcdb181b51d042280723c39d486140f86c6ecb4900c9b9d18591f0e6339368f170a1136d486b5204c9239a129340577e66fa4f0669442c8f3ccdca123c337202089a318ffe68436a9c8b54ef02125e6289c924daa6d8fd248a4e0c9d7bf0480cd684d4d47edf80cde1163884a6c01c8fa07b56ba88188c2833ede566788f3513f433e17f4448dc91b803d9973337967765402a3f187919bb207e210259ce9471e6f63d8f611a562594fd9ae33773cb93b59fb23303bf587e9bf22caffe77d27ceed5cef85ceff0f44b4fb2d3f866fcabdddfba90a60f02548183f704225131d880029184804c3dce435a5e69da5f1199bd9ff97099bc4c0f789e73a89db55ff2e19b952212aa5192e484b31b3441c7cae5732b995c258e923aa226a2 := by decide +kernel
lemma t4 : OK 0x12b112 0x1fb7d9de13ceff6f9bbd8b5333bd9deceffcf4b7969199de586ef4ce7ee08033804a359268461aa1abfdf84259d7cf6a3c3c02f706f6732fa007fbffde072b041cdc049ae6ff7d6614927869edb4ef99c46aea78dbca1198fe5801ca63e4071b803e8dacf2b6db0e44926741361c2797c93493e4ab3ff99f434f2ca26d796be23f969a84df0dfa7dcb2a4c86fdb8b37668725458709bbb8b7b33776adbbd3561d1e2739764b9cf8edee5acf8619476fa777493b31c018a4c3af943b3bf024ed27d9a31f5c52a21f644f8443512db849bbfdbff6ffdbe0eff4b797d83813d3e7046ddb81fb706dbc3a93edf2a65b75b75b7db7eb6b6de0db7870015b70436de020b9c8cb6f44a2c1eff9797d02a1f002292e0fb6e0cf99cc5c3604bf81a47482c9d2d4ea87b2db32765b622ecc96d87e716d8424102d2376f76ef0f6bb7a405b6100c02dbb97dde3e2ee9635c88f33b11de831645845b6e5b6e6db71b71f64ef8ee3cf604d0fe16dbd36dbd3edb772dbdc952ffe032db05b6100e6c862909677b3bd9decef9d63ac081703b0bd3ef1373e08af2d032633bc9895c1eeb6f8aefcf818754e3c1840257b1ea6414ac29584008d439e35d409039e39cb93ba59ea9b8bb2c7028918a315e2b1b646d3155b56973926f654120db167a2f8b92b1581f1720db4e7ae7fca61b636e728683cbf2b21e544d00fb1c797e5401487a5678ff3a12969e500fa0720db247aab7f429be29306290b9d163c62891c4ae4ae4aebab1173045477512bbda404468d22f27fbfee4db1f2f2fac797e39c2ce4e812fba43ba9882295b83d2b08fb5049b13167527a4ed40cf76961838c4c1db9755638148333eb6b1930dc0210b6fc6adb92439dddaa8bee53b8f80667f09f1a96dead4e78ce1476ed8e0d44aeaac0e22ea5b90a2e690e4baed1f24b85f781113720e053178e5130a56109aadbb53291c78eb78e3c4d47e7ed89889ffa824257f1480fa00b816dd8d5b74e745a698a771bec6bcbf4849634e09a5694ad10953b2796fbb0b3df914d386a603b22824250a1f67894561274d56198ba1b16a8a7ef2c4c1361c944df2a0d3353690c7afd4c881dfde8a009395a28315c0e43426b2b4c86adb6cab50e71ab0ddfedf077de7e7b18b03dd2e58ef2d04028d738461199df3ac29f0a196c001dbbb93a774893707e2baa049841b0198ee721bbb7b02e37763776a9f740f85062b008973d6380c9a987392b5696a349ea69d6e0e23483ed87db56dde1a8a7b35cf8d5b49b3a81d5eea68318d93c9ba9ea48b90f85b6e25b6e6c756d993712db673871c036dcc98437673de8cde6a6b41ef030f805b77e7ea35f49a7006364f2a1ce065bc0bdbacdec7522dbbb3b13ed3846a1c26b9ff2100440f13ee46a4e260ce87ff91d1d9683a8dca7303aa3ba8738b6ef5b3df2ce483695b0392b08c2978e6172dfccb7f1c9ef6af1c72796fe3abf1172d824f7e3e5d439cdd56dc85fa12918736e404f7c39b7001fdd0bdbf8f23a55fa0e0db613992d3d71f9671e3094e739b03a8ee7323be04f7e654389903c4043db6f9934f37481d365bcc9a6dbb6dbb5017d7f6b27fe157e938148428c59efa40e9ad98e3e00c31ac1c9fe9ce4ac79e05210a2db62a4f7e2db6a6b68cf44ce25a83089ef871600736e6f6df0ae47360ecad23db3a656001b58664546267f49efa6e47e19b03a2db6a4f7e52731674f6ef6f929c6e0f6e54c5249b18a82c89ef6b18739b5c7b6ddcdaea14525a4f59504f7e654021ab21a8279dffdffefdce1c6d4b3fdf4c4b6e6ef14f84eef727c11fedc0001e47c0e1bbd1723e6ef8478ec529f79f6f0a99fedc4fb2f76593afb1fdbd1223ce45b3a3a3fdbcfb7906ef7efc49f5fb577fcfe363748c10227db8fb6e00377377dc9bbe15fb37798f31e0857ee844a0c2239c78de377377477c8f9211bbd69396c60efb79b180416436bc2585f11eb11c2996bb11b32c620931743538588f88e45c2a6421325bf784886f93e711df589937390b1209581dc5254750b179709a4d8305f21bfecc99e52f2961634ffbdcde173618f7139b4c7ba4d7039248c9f0a1ecdd9e63dc504c9c4cf8041cd6bb6ffe9c0211e06384f2aa78404eb0c7bb082ea5a36cfcac5e4e01a8fb7dbee8f2f675308e71eb0c4b6fb6e5278f6dc44454d7639a19dc8938e295b78f6dbfb5cebc8272bf0074f0839507f57f447cae2c08bfd0f47cc00243893f6167535c2cf5b6f0ce39ee61c8c0cd9dccfc5b7fb0b094cd8dc68304219e12f0f65f75d300836f800fcc9a10cfed0ab694d326e4d7686c7afcc68f08e7716a5ce9e9b6eee470737137a8b3ac7df971df89b42795c03eea99b39e04f1c780219f246f9b1d6a53f00293b500143f71a3491f088f8e78f59e539dee80a1c2736fc89f748042ce23f8fa39ab1ef8fe6f9b08e2476db1cca5bedd063c2dfc2723b26d39aed0fe6c7841ef8e7436f8c29a98264fa4eb702687e275b800a4dde739cf805be0550f3ec1fe7e4ef2805be5e50045374bfd19a508e74eb0358f73899e3efe1e8509f90fba84781cf6794021f345e989d7f8e585c64ecaeb2602e4fe543de06a10a723f1a1fcac27b2abf0af2c7cf5ae4c794abca436f8c347b67a76020b030f606f6ded8d42b10a6445a5b4829ba0c20dbe1c580275ceb9d7f9c93ac1de51c7b674f2c00723f8ed1a9e6b10dbf0bc68ac5a434bff0de52cc0aff059d6c450f6c7c29fe0e79efe1d04869029e9b0422c9f6fe425134d201b7b58c39c8cf49f95d4cdb5334919ccf4eb9cf97caa8f8fba8800d276f280dbf3ca010c590c26f61c9429e1616b8484d8784d4ec343ecf2998da4c2d74e62cf32fd96e4a91e455d3d23af833d0d3ca8ba672b6e1cfd5bdd189c6dbd2c38fa9ff8a005b7767526a4e19c43dc8ea45d6c0ebaf59b88d765892793c247752d3deac5b7fd8584c2f8e49be395438fbf6dcfd47f8ae960f0ff00148fd2d46e4ffc539cc4d75a4d1ae46341a9f8eaa377377837fccf666ef84e3c4fb1a0efb785cefff36a88f6cc767f13cfee484e9ff63e20e3772ae9784d6977392690ddcb632aa2cdc9e419c8d3774760efa3b71a0a43776627b90a6970d8c01c0cf32a20bbfcc5d2ba2a8d35673a04f48763f2d528e628910cbd86a330f06c513d6f27deb01edfbe51ad6ce9aa99ef18d54e6514a65ff47f2d548928c1320a7812ddabc0c6b76abec379b2063146a005ae26e85a48095158761863d08d58725ab1a5b789485a9d31498b858c522d8d5013810398048a0db3a835af073209121a0114ecd6cdcedf5a41df66295e6e6c8a75d51494bd46b2eb4d49194d3c7966f361cd923c22db71f6a38598f3cf9f24f1513d95d37bcd32ae0c67627c0efe504ea98accf753aabd955ef1e731c38eaafb033e18f26b25d06b899f29c9f158bfd3df00f960fb786b197f0d8e99ac46de42f0d0fb27bf3edb3553e557f49687fa60a65fd80bed6067df6c0b37e6aab5a75899687f00b37dbc222281fc7cd8cbca45a1f8cc5d7f51e80005e077d925cc05b53cd10fb1c903beccf55019d789b36db833a73745663d69757274ea5d5c50daa9d726feeb166e27c88447da8e1662cb9f5a5c7dd3796a9037ba49b72f556122db79362cdf6fcaf3364917b3c1b59569666976922ac7c2eaa29d0fe9b8599f93c7fc86001bb9bba534c0afe14d63f8c1f6d840d9dcce768bf886a2c := by decide +kernel
lemma t5 : OK 0x1a0d2 0xd7bf617f77f73b9bf736934b74d3535118bf5bcf2793c89b89bb4fe44dda922f226f526f4d79fb769376aece35635187ef97cbe46dffe575d75df29bfec9199f92d762ad7d125d75d77cd6bb241131637e7f3f9bf6d24d397ee8f354597ecd5da6b5e9aa6dfb6b5eaa4dc886dfdfb6d7863937939109bfdb534f57726e44f96692d57dbb5a598d4591afc77f3bc6bd5dec5a9b1de5adf2bb8001577b1a2d740aeee73773db3ff5c7e19eebddd36db79a48d9236a2d4013ddfb48d3dabb8a3ff2effff6a4f64091b812372064d7334f74c04455dd5dc0e540b8193db34b852bb93923004f6ce735355fbf0f8dfbefdf7ef00e4dbd8efbb772040e003f900de0c7780063bf731244e7635fbeb305be0d4b50d705bc0184a9bd188ac11d6ce59c55952e05b0b81782c71c1c90d6bc45fc833a89a5a509e16292e1640b816e57c599854674899997c76c645683e53ffbc434c3d8aa5ad3ca05b8b821f55cf30b1ee5d891ed070d461f72e80c5d6d3a5af349d8b00300db2054800e803b670d85adb386ab589d427047e7b9cc3bb25a1ef02e05b4b4b53487421392b5ad81bb37d5b10d68537f1aa6f604200e0ad7ae3ea105473a4a1ab66bd088c7f730476155ac2cf699981702da429a3a1ea67909b497322ed9999c0dc51d1335852376260976863c26b4cd5db8fa8148a850e372e08d0ec6772e8c55901dccf219fc80c719ec382eb51e691acee697ad996b66f468000dd58d4da0819f1aa6f024078e9de6753ae3a4f85adbfdc39fed006e6e364d3b68f7463f1c098f62cd167714b5916b734e48b5e490060184b007412d05ad8a35fc5c3c63f76ae785adc5d2401b996dc25afd1f0b90591aff16c806aeebeefde403998d6dcb6781c98dcf167565ae6d007161817bea455900e285adc5adc023e260f61168d7f1adafc873a0b1afc37d1e416f813a35e0791c39f27477f8179a5936ee6a05f932fcab1e6781d392c9092407321361c2797c93493e48f5fae75cce5944daf2d7c360d3509bcdb86c9ac5049a0dfbbcb37ea666545870abbb13692abbb564d3561d199997c01b473294c0a3106468d68ba23d0d46de97113d5d2cce14d88341f1f2537149cba09ffdb1e033fb5cba01347b54e5204f643dc9835dcb007139cb803fb5b35f9afa272cd7e127b766bf3a48037368be5770b8fdb0e246e000dc8f3ee3f326aef8e6e00aef8e600fa9e0c059ce00c03d16a6d004cdcf937f35f9af10795c7e00c0fc577ae77a6f775189acd1d008b89a4ba249ee923a2b57cd1e55448d4556fe2aef1af8d7c6be35f92df3abc000fb3d431359dd9981d5ee753abda3235e54d56f56f56f56fc6fee5372850d56f4522df18ab392685e4f070a9e4e90c4d2eee9ac03d232d470478c1a47707a616ac6b5535551ef943935851b964079eda7b3bec8f243c99bcf57ba4bc7808b84802339b7bb7483e674d3d3ffdc4b9f974b474b53ab9fb133d43c298ee43082286e50dcde4f0c7c20a7f94c8f17ac9e1d5ff93c501ed8e50dd10fee698eee2afce286e6fca10f1757a89155d803abcb1d5e422ff299df738a4286e09a7d03863c14476116c35d04a1ca183e6a7286a1b9ba166737a757a28750590a460e53da87a1f1e7b687e9b13dd2874c0f6c770d1c09c2407362314f8e3bf1df8efc7796b7c6ae002384d5eb5dbddd5adeee0f7707313755a09406aee731abd4663bc9915beab7857fb94a09b6d9b1abb66141f10e54937b1c9c1249d5137a9e4c8a9da7fd5e10483d8808ae06adfada7011a78f49c80e27b3893d1c3a2c15c6857e252d3afb615e0ce15f90afc4ab1a07063fb381bc3411cffdf7e894ec6746f2cd75103deac8457c570b386ddcdee850afc429ad656e493857bb02728d5e8b9d1ff188f8c4f2515f4e13a76ab7f01dc5738ba8adef7bd3d8e515d56fba9800af9c06272ae0545a2d63693851712249df38957c26af1e31769311b0af76204e534c33eb3f26b42bd215e941351852aefb1ffc3e95df0d3538d61abe7e6adeadf096bfdef0caa29262fbb13c39e2fe67fa405270a2d425faa37a9e14e898df69e5ba4ab581bfa4f34d183444d0c9575a68145b4eadf0c609009c4ab7457f598f0e28156e18fece06f0d1634e0762578f8c18325c8bcb3bb2bb6abc81bd2bba66ab0cc5e0de5abc598bc0110ffcce26c3731eb01f4795364b4d39126d58bde7a3f007835ed62ffba3f0082037a2374d059df91bcd047dbb11b623794d58aef1afcd7bdd6863833c92c3500782365d0c0f74b9a6c589c66bc93db9237350bc0051ee74363bcb5e3bdf18fc3a049a10fa739ae0d73e919924cf0753cf68cd346cb922a4a0f91800edddc9d3a4dbd71d252d6f9ef7bbd3804826613a7468ea7ba98d71400dc5adc17cc49d29b073eaeacb5e8c216b26c2ba8c9d01d0797b2d9cd46d5d2e6676ced340c8e47e5b4d9afaa7bca53c343d4a6e98b5edb79a4a75a69109ed93db554751f737c1abaa30b885a000453db491bf18385abcfed0100508db813db8335fd686bf0a1af20834d001d316bb12d72334d20213db246d4d371fe1f261126e006caef6342206f8511e98fd65764e5a6100180016873989a3514f65abd92d651c820c7f2076fe65f547e2851b891d969dced3e0d648007d11a414f19df6d93b063fb364c7c8086fcf901f11f826108615b80f1cf78e268684c6c7f0c00665b4fb1fc311b69fecec01a4fed7286a1a86c2ff1dc90e328750de2accf9e62b3567034f849177e92698eee2fce286e6ecb5431e143577c8f00e236e000fb6a98881ba23b337348b412763b8040167394350fb218ed018a1f53c43f1dc19df1c70811bb36368ed983769826d34047729ef102a38a037ef27831c2ad346cb4bd9f88f6516b948f9a68007f74872379468b373a999ef9750e72ade089bdef0ef7e2416b237ef7486f7e37bf2c60ddce1769b7bc1208dc4809c2d70aff2756f85dbc122adfcab7f1cdef6a09c24785783a8aded72699f0846c91dbde0def04ab7dd90defc7cba8a4f1e803aca47b7bd002adcf206f1094f79efbfadf7e894e7763ec5faa7167ecdae2b811d797e80e7801f3846f128dc87f857f13a45fb4d0ad9df9a69046da859bd28f8566997c01e64f86bca159fe3477bebbdf4ceac4d4c7736d926a4fc614a272a38acdef6a13591fbdf4c8b6a4a37bd1f56f7a0223d828b86e1bde8e2c002246f69c180280def4090fecef52ca1d06b385795a24fc11ba068237446dcc23b6d54fd391bc89a68a1b11b60a857edce18d86f7b69a8e70c7f91adaf821703340c50ed9c13f9001d63c01b7350c88dd67936237804008de235623578f3bdfbefde06eaef7efc284a0915dd32fdf4c556eaef6cf0a0fb3b670aef15de121430524aecb15dd5de0ee52215de2bbc57789b93cabbee4a509315de2bbc42c4757f8b0be1b586b1a6aec446d9dfb183411058b18bc4c5e0903e161b86bddf0a9a95f934999b9be7e6c9d93f17304412ad72cb7bc1677e46c9bab6208756cd071d5f8458d37ef00c35426f9b20ce90057ef576d1e1655d1de3891860f534b5610c0f5160b2d4092814c7b8924a4a01edb9274e5907a8060e6b831f8e25b5c50b5b8b5b82f9da3cab5839e0a7040e81cc6bd0990db7690e5e2d6a5875c2092e64bbb1eedad529a015c25427ca4d3032d0293453362800c0300c032d618c1d2c04c09d363a05368231678c672e5af609d21c585c8096002d618f76103d48b5f2be5ad88b5e16bc00fa529c416b62831affcead9983a000a16b73ab70046be6d934a0b5b8b5930f3f725af0b80a41f85adb6eeaef36b49abfe3b3ab60b7c0a21c5ac000b39c26a3155babbf87c477e998e864e9039235359e7d28d4c43521e08f1f4ed4f94cea7c0229f9db8a1a86bcf22e43abf27cc28d14ccadc6ea7c03a9f739efd64d3da7bb0fe8b3fbe4d09ee9c9ece083ce3abf1069eccf91e6aec18d8e352c541e379e98ef8aef0bf0f3a78a55ca55d30183f557c8b903cd1d3b619df15de11db8530916b2cce68a6e3ba002bb3667ad0be18712139f7c736ff036ffc0272bb576a6d9a490e714bc3da3a7ba9827e561fa847800f390eaf13d5b07e14e1d5b15b3cf8722b5a54f45acb0b595dbd3101e00f83159cd1ec757976f4a64d76f62b67494bb7a2e6ede8098e87fe8c1fabd8bb7a38b0008bab82858d80bb7a0008eda4deff278677c42c794756ceaf00955f9b7f0ead3219d4da6362ededa6a39ceaf3a7c018a6eadce27899e6265acb598b33d27282e7f7dd1908eaf00803abc462c46357b0fedfa7af1aac03729f12c837ec51f99f6d4da545d3d2dcf047d733d8d15174be499e4d4f0aadfd9d496b31e209abf8c2bb257654d3a6fb2bba226968fdc1f4d1f9347ecd1fb61a86e6992592e573dce1614c70246bb89cab803a9b9e3443d5da2bbc24acdc9e4a4f3b957744cd8fcab9abba37e715de6522177fc0bf9a46ca8bc5ee7f9383dd5d539be65bafebc3a9489313c79a7bad2fccdfaaacdff48a9ac0c38ff93913ead73f3c454cf4476c2d4969a9ad6b6331f0001bd868efcf38586af0791f3c732094d41c74bf665e68ab19fe75755e681737cc23645060c1aa835af07320912da0008eccc6b9c01b4e6bd98a579806445aea8a4a68db4b74d350e525babaa9c917ecc79e6968c27357ad353c62f921c9506b933351c3b05428c97053362ee79355e4d803c2c64d5eaa6f462627b1de469dd31ddd8f58c16774135b314d1fff4dcb0358b33c46ce3933c0181090c23700531df00b333be11017b9953576554f153b16a2a70298aed9ddbde4448ee8ad11fc87ffc15dd3321b76f217863bb5dbc9bdf8ceecd54395150f09ad8a92fce6f0e6f18ee998ee9992680017b35ed92e603b773cd127b1c966bd99eaa023abccc0445e66a74888de16772a236f3341b4f68db4ea787cc69e9cd7a7ba2d74d5d2eaf80657966cd7b732ecd0e4a8ba543c96b166fb60da236d2cc94fca770baa91dbab799835ef55333963bbd985925d47e0049751f8e768bf446a2c4 := by decide +kernel
lemma t6 : OK 0x923112 0xa4bdabb8f3ba4ba4bbbb79a81ad5ed5dd5ddddabf4bd414e776e6b572c02f3c0d3491d35dbc4c123648da9ddbbb03f9700246c91b246ce7cbe5ddfe5a5d4e648d923673539aa0df0b8c1bc1bc1bc1b856450dd11470a1bd0652fc5071f742a7a431a9630e24374443788c437206837ac17505c1497ab4923f66ab6d41672f31e7ce7a67385adb2cdece20272e2d9bed9d9bdacdece2092842a6bcdd5c32c66dfa27f7389141ef13733ad76d350805dfb5279c4191f26e682d566f67210b4292e24e508f6d15819853db10dd750fbbb3cc402e897c580ed876532c7539fc9bb558c58b3b0f4fe729b59bd9df94d767121bde5993fc2e1d98d928bb87a731f34ded09f6a78a109535de9c25bf269bd0b20ad3cb431ac6f15f88a4d8b6c5e59c052c8f6af89b8eaee4d77158903793a7418dfa50dc1c43d9d6116cde8ceb1624972a6bcdd5c300249125e49cad1c3c5d185ddf97f6672777d2585e24c86ec92fe0f68fa4bd2fb26c3d185899d5d8b8b8730d246d539e9ce9afcdf34f7fd37a67bf7164416e97372331fcd6397f905809e1c5963162ce48671361c2797c93493e4b75fc67a6672ca2c96eaed2e34d486fc53a7271260286e4f6a1b967bbafcd3db545870e1726c70fa6ac396febf6296066b3fef4f92cffe74936e619b38199d23667dcb1664b7ebf6737d3d2348d75fb80f20cc1237336489b8e3491d13b3bdb52fb82c4aa8b0be70be7f2eedce6f2ff4cceeedd9b9648d989ce6a260fb8bbb497497497497017fe5df9750624b953307d83ec1fcb7042dd11459df31dc11b82dd102de202df01983f44e2e4744a5fcc30a3885f7717f12e7f587030e12253f88a2c528712ba9c1c0a4b9c1dc0c6b9c1e29f69dc0b6b920372052c77a7c9464b525cdce38821088ad3b3bf8e7ce082e6fe7ad3fdbb3d1f9a9c70f775254729c7e63a61ceea61339536a83772e600b70285bbd96b05bd333ba05bd01089b308a68eea053a76e59dd4c2c71072a60719e48e293403408eec28e126e5e8710b77c3cd23880b7a60b7a6e7ec4cefa78b81dd48775dd0d7bd981af20b773ba4f63ce06ecbbbe1f5b73c3e581193ba4b8f8cee272d62d4e486c7314b8dabdabdabdabb7a3eb7b06f86b3fd52420eb4306fecf0c5426142deed344a6f6921832d5c9b95c18fbc1c4be7e2b6b05707dc2c3e937b34db24b7cf89d389ec9124fca61ce27da15a0aa668d228d5b04f95d5a05bdb1f97bb08dc8a0ab78b88c52ac6dd43d5a558538ac21f59e064b5362bc578af15bebf2ba464649d47a2e382ad957c4e55a19260d2ac91a01f805436c6da13d78a257d26ed27634e0a6e6c70f58a6bb3f6745994dc2c25383e9f3d348ef2f8a2797d63b21c2b4e855a9bd49926e06f49bde261906f130c82ea6f182624fbcbdd15c56147ac480dcafdf15e2b2929726e040087c9247c5561cc39e311b81f2fc2fcbf21d4dea13e1ead84e109dc899304d247df01c4f36787235593c9679fba64e273ca655e2bc565306b90109621087cc9660f672ae55aabf17024ab249d576361dece190c9b92acbd9b0739274575078bcbe1d80888ef2f76531042129e5645475c12ce8528789b03c2bdd810dea13393c0aab5f27af50c56cb676370bf2f8a67057269bd6f6c71bd2b1c00ae5307fed2cd789fc66760aa561a6f531bd776884ec1f52638fa177c52307e0d53227a4acff15b4e9af571b87e48e307f0b16ec0852ecf24f898aacff14c841238861349da5bd6278e3884ed4cc1ffcc333fbd1ebe3136236157b62129c581dbd7768ed1d90426313c29767c2754c411e2e0aa0552346b26c69c918ea7171737de6b59adacf27d359344d416eb4fab441d199c42dd8da8d561a656793709c55b302446f2824df89b4f33be235691bca80b16236c46f2811cc9bf3d028dd11ba66ac77692e91e83dacbfdd68eec67b81ad5dbdc98324f4a1274904c21d4575707b822ad5d23b363cf4d7723cce0e90328ee43780c842868531aec96f6c9f263ef4c17ab7b134d149d92a9d527a4d27f1705502a90860d0a4803cc4be0d15849d0613e8e8b67faac299b508891a47e4f4da7022246cce91b531312785de7f89e97dc24184dcb38079923841758d304fddc3f9ee6f631d8e9d69b8110b246d51b9e6798e11e3bf4feacbf903ac6230b011b673514f660e1462e163e15b79f027b381019ded2c70b743582de9ed07317e6d7d1ed67143ddd4a286bc35f48f0af40c442e8a720b47cc2b9a10d1a64c2308ecbfce72f3fd60046474ff1200a582dd9d38f8dd90aa93d74c5eb4c5c667842bd29158cfb05702b888c1f087a4e7ecebb286adc772c9daa325b25029ff6645e26e835d24fe5ee4a51126e6836724eb0359e5037adeb7ade8561b230e173a872147741b814c5c0ae7dc2ac15ca6f70f13000ae53db7b44da00ad6213bbb7b4a50dfb1f846f05df1400815c0ac222162e8beb8fbf09dc094bab03ceedb52370ce1021e705508da258e4449ae93791447dcfe046f2cd7221c3b789c3811bcad0788cfbe1d8741741b9046e19f930b36acd72256a453260501a8a84fb3b2682b53ef733abdb7261c56fc3812a8a68134f75e5ac419d64fbdac7288dc2743d7cca70f174405bbcbe10501e46d12ac6b20b1a150ab1619b13a02979fd0181c46d9e88236ce6ac73573bc1bbbb777f4e456ccb0983eeec270a3df042a411e047879c40a7abb91777841dabb8291996e023c2457708964ec520aa2bbc57784c50770524eecb10846eed45d5a129387775080ef220b325b8a933a728e7e4c4e2e245c26578122e118bfc12d118aaec75384e2450010392c0f9f27924026937e6284b822b9bd1a1950e24eae58c5799df11a34a01d5b324bc4978458d306e1583dab5324134f56448375162e83dd026c028e8d9b039cfb81b24e1f084850ce5cd72ea8e02c98517664855440e7de31e2c61cdd398eec0787a153ad4c9189f8b9bd40aa4613236159c8382b59c6a12e3ee4801ca53fe3756df9ad44267b9e50bb2c92ef975700ea7bc702444d7cc74d7643841384c29f9b09aece271926ecf277431769c1b549f35d8b6d0cbeceb162ab5925c0c9a9af09aece00ababcfbb81edecf6f609607fca4f9af6f87021ace0b160ad9bd4dd37c4fbe1c1a6f6d37b23dbf0ac59adb37c210176ef250fb839d5b5af6f87b7c3b4de8c0f6f63ca134d13937a4c92ef97570009244fd7ebcf7447e3ecbf6c7817fa697da91e6c7bfba12c6230b3ab6731307f2dc1c2985110d5a54e33c7ede099a3c397540c290963432dd0468aed33e1e8976c400e691f8a9c8e8912c7356f53a8062ee604bfebef58ff6c7e6700e4a7f2b4e14f1c068e5faa0d6c4e29a3e153bb71d1d820318aa314c018b620f43096750ce6094d0db1098ff0d16cebc9e63fc33b1dd775dd457d9dd3cd8ee90638d63af3d9a39d6387638384528d12b99da56e59dd4c911e7babe3386699a6e01a046770eee2271569dd5d8da383ab48676e405e7910ee8e44dc79c0cee8d3f83d9dc33bb58b54399f2119ea556e27340760ecf2a6c009acdee037b8888429f39607f35d0c9cf0011eb696056c9e8d2a67f35c0011e0478596cb9d1b4ce1810497d2c08fb57779205e1f1934eae080d02221808f8dcc923cd37a58150a88b9ae005778aef090a5c3ab54609a102eaceac45d5e4c258d43ce5768ead11ec088ad7917877f7c1d5e59ae4483a681207771d5e1303b9b810756598c0f6ce1cdf7ff21c94fc61ceaf8b54c024acd722055ef1705891b126e26327d8ad5d499f23740ead8965fb82b1f2c7090f5349cc12f33c369e29b9bd71ac1809ae558f1cdc461e069ceac831135cb731886f9a8fefe5530f1744253f436d5f879129ba19dde268f7606f49a0b7b4cddda7564ca6e3ab67a21d5b398b1cc1ae2dded52626e501aac636c4c0e601f7746e6433a6295174f4fd3e19e839e545d3394a7a2925449572ad45bdef72af89c17654304e4a7280f6e09a73c295484b0e33c1b95190eca3c4fc5da28076f14703d7c797ba2b1ed973698a42cbf7ac6f78b996f2d9e3d65b6a08d32db61a6f533b57760ecbd77691811c04798591bd8448261191a0630b427e7221bd6f672e4f022a9ddeb3577f069347d9eaaba7c57ef48fc8a7765992eef1f3459239d37ca88b1d02f92c0320791b248d18939df2d650f247bc9958b33eaaf17c8f90d3dd5d52f3d8a46c8b69bc1af6675755628963980efefb631ab016620279ae27ef2cc635422daf938c03a8fb03322116d72ad02444cf247649ac9a6a0a7ccc9686f6286b01662757a34825f4359a35aa0205e220346de667aaa8dcc835120d886f4a72de634f15bdaa0a9114e891b2229937c3555af8488f39946b3418396f24a9906c9d0e64191839888ec7ad5341ed5f25411f66b2de64893abe9677a2756e398d2dbcca6d4e648c426a2214284258269a90d5af92a2b4d9c31d23a22d66cdecc890b3b11277733b468212059ddd26e3379358fddf9c8c0346b13cc676e66956de846dee5a159defa60dc2baaa01bd6f5bd08e2192ade67ac22ea3d213d930d783337b63630ceac20b99db41c6776a6aa6687d5fe151831d0b41c21e7ecc6ce91b3ba47f66611126ccee491fdd5584fcfbe85f0cef1edeccf611353c36d9ac7f0cbec92322ccc2aef0904e6613d7f6f698b9996e99d76687245585dd92e04e62fb23687306d692d571429939b94d53ab29cc7cb7a4caccf2844d9396fd913272dfb446a3dce6a2c := by decide +kernel
lemma t7 : OK 0x92b112 0x292e3ae79c658eba97d4bda6c68807dbbbdb9a9cd566d9d19766c8590b21642c8590b1962527365581580c4e61d766e0df06f837c1bc75b493493636510cb1d7c5ee74d566c45defc0f6c9739ba7b34f9035defb980b3d0fb777b73bbd933e32a26a21b6a2c6da8ba8ba8ba8ba8ba8ba8bf4be67cc1441440ce6257e563ac6de2bc578af15e2bc578af15e2bc5636c95f2d7393f173aa0da4062406240ac870102040bc2cd9eda038d584850a142848d3675457217356103bbef632fbdbcd40c3ae73634c3ac8a47dd15b89d5140868b9c026b9a86d94ceba4d81ed731494bb3fd994e8b243c1b24dce0a1ce52438d3e87ff1d480e6f8ae6c1c86e9322fbba99eacdd36491501e8683d8ea4871b519d3818adb6ed5ecfcdb7291270ec52313e39cd16b1c736d4396736b836dc6c9f1d5b69c498de1a94990043a5363786a736db6ece6ac873559b1b76efb77dbbeddf6efb273ce52352160102040b1543fd47f2711bb2c52cc594850a142840a04ee29642e62ca019766ecde8aea4d966e9a675ceb9d642c09c3a6a75b38a75b1063f1cdd9b7076738384eb4c7b99e62ecb0463dcc436fbdaeb8436e9a5a68dfe9fcf53ce69cecec943d17dd45e39a253292c29b518f31fe19d878cbef3a839e6c127ec080d0fef63eda5cc3edba5a9ccd2d2f6843f7bc2b37ded11e58c50277069b9def08f1a4d33d60eb2ef65880f6b9c5ed9d61920cc275e01725250816133fecfa8d581edc22196251f6c6a10c2c707267e29d7136c09d653acb107d8fb76748700f1f18724fdfb39a2d3af0a75a53a339c1d865d3ddc1c80759339bdeda71d607c77253cb99cfc3131680339f2b1849d6d3ad9cc590e68902040af35d75eec9a4a8b1acd42850af35f6afd934951630ebb374cc7254436fa7a475f67bd948eb1d7dee49d30eb2c6a601b6f6f7b2296ae2793e28f2f8756573c6db38d6200eb7b48dc0aac97b73bdb13fdeebbde14fdf9dcabbdb6b9cefdb0d651641c7defbdf7be9b2749590e73888a63e9cd910888bdad2c46b352eaf38b3723e45b4f9812a212534193dbca2c51515d6a946b5e35cc5d4890d661d766c75b49612a21f739ae99d63ec844aa35624359bbd97de8d7807db9986d8ebef7399d646b828073958475c930b1c0a1f6c8f5c4d2376dbd34eb1d73ae9d734eb074eb0647736ac3edab7ef8d5defbda43d54eb933af275b12463ecf5aaad26cd92da977bc736e6c8de13739b0c2ec73792e011c47ccc2384490e23def6dd2371c26490c1f64919166477b767d9ce6a2c := by decide +kernel
lemma t8 : OK 0x9a0d2 0x232f177ddf1978bac6fd975af526e4d44d44e2f959738cbdc5f2b717bdb79ac681ab1cd51efbe7175c5c7bf1dad76ad776cb65f5cc58e6637f2b8f7afb4193dbca2c717cadedb4b74d350bbb2eb5eab65ecb5f6a8f1e66ddc89a8b125ed5fb9c3d1f4a5e52f69b1a204f6e8f6e6a73541be0b0f7fd41682d05a0b41682c3ddb48032ac0ac062730fbfefebff5ffaffd78fad24d24d8d9441e8fbc5ee74d423fee11d60d606c973ba7b34f90359afee602cf49edd1edce8f64cf8ca89a8aade45b8b0f64311622c4588b11622c458eaeeb3bae280a2806c47372b1f64345745745745745745790ec9e99bda28628ac47102040814e7e070034c9a6ac24f19191897e3be34046dca382381573563bb697983d261f673634c3e914b93b26c70f4026b8451aa43291d6f2c1f6b98a4a4a42a150a85769a05712aa149d8f9f80f07b287390005b2a0f667a78576681a80236d539927d11b6236ce107c7c8574d48736491bcf4744ac473547bffd90db5db5f084e5404691ed0b11c44445c583f626e390ead1f30162d68c589060c1b071a7c2ca0f7fdd1092cff69a5a4b596b2d6f0fe9a2d6ce22d6c418fc7e7953e1e62ecb40463dcc4d364f2cf238a8d2d4e61e556e448ba0bd380be9a04821d5e1303903f334531e4eaf1d5e26336735bdd3521cd92eaf3d1d10b11cc3effb4cc725452374dbdc29cab70a43d109c2fa7fb5b99046841cfca935131c5c531ec01910888386a447abc8eb36ddeaaf3983effa3eb49612a26f70c7b446d7f0a723dc7b967aabd494dc2c4f739ac3929ee8b248a46c1f55af848a21cadcfbd53ab75744ee0e57c8b0a21e6d9a664f3f666a7dce6a2c4 := by decide +kernel
lemma t9 : OK 0x8120d2 0xc4bf6b9e7de7e97dac79c79c79c79c635e765e7a47239aa01a99d61642e42e42e42e42e42f8ef330f10475623a03b599b03794b490e49a8b0e1e9666de4202f296517c712683951e051c201891ddac6dbb699d9e31cc390c6a8fbb449863a18e9bb5f53f768951535128bb1722f22f22f22f22f22f8ee330f10475123a0095d95e2be2be2be2be2be2bcb3e330f10473123a02c6c5f3e79e7c76e86b1dbd2074c4affba6188a930e798edda890738d590850a142854645fa074d1acea0f99edda9a710835613863e9631b8b574b26bb479d76b229291b5098c6d440f337431d3094f34f98fdb5239abad9494ddbf6c7dc64c81e4c950f870ebe0c5252ecf29147dc10ec39caa0729a07478771523989f8627c159c73dcdff89ee76fff36ffc0211db6e35fb60f76a67b70cc7d39ea76dfddda94d026471a3374d10f80f910ed80ed3ae38b2738a3ef77fc8e9283deaedb27d03ddc8c12c554525288ee308e447aceb645834866eb3ad95b43194bd36e453d6a8a491c80ceb3df95a83bc42099ca5eb1c2d3c557924b675c6ed458471806ac806a777feb337d6cdde6ef3779bbc639d729d7c47238b201e79e79e79f56b80f0f62abf0a79fcfa5852cf43165422142850a1516168ee10ca2e1411f60cbe10cb91b832e53e9614b21062ca774b337a28e9619ba6969266d294f44279d96210769e66854f751239a1e1a1c189a5a6edfd1bf4b26a0fac7743c11e9f0d2d29cc21c63c22b5f24f67dbc2507f6b218cb11dacfce634fa53fc81ffb01ffc4023a21f01da21f275cc076b1c3e7b47e8b68fb9d9354f2bb5d1f2747d1d9639444b2e8a7eea9f858aaf89a73e71e6b2e9ef85e4e2b1de25dacb0a4a5e1fc411cf0e4dd2e8a049ddac9bc9ed2f04eddc90d11169c0cca6df9f81de211d2c4a431b4a199686dea44d34e475b32e77b7e84718062c806ed6a3d3d6dee9187b33d99e062b235c4bb6063ac74fb70014e8c33776a73cc26631cfde863dfbbb0d60c64319619b867eec3454562fa7daeba6927c544f9f3e9f71ab33eb707818dbcde51dbe354eafa3566f36c1bc7775d6cd093ef0a7d91730b0254465ef5d3492895128d1483bbbdeb66197c22826a3fee35666515c9078d54a3fee35c2cced666fb5b49612a2e9666ccd84f1bf9084774b2664d85886318eb522e7bb443d530c7d2e69f3a5cd3e58853e29a0e46ed7daec70bb9804775b767d60c72695b0cfd989b0c6d4319576b4266e30ad9f6839f738a98948b53ac6b4ea6e7bb58b54d3e1b5831b15bedd8ec71ab56c74c65fc1db1d3350c734fa3a3f8f9e39b962d1629c28d59863fb631d6b041999e7bf603a534d3018caab9eef19b107719ba187a2063e4d14b01eb52716753fc18f3b2cc4452128504d88d69a35fc458d7130632d8c8b306318f0d43dc7ec1b223fd8c631f4f43d3edc36400351644b83bec79de25edda6ad4c0ef07783bedddbbdd6a9ea7303bcb379eddb4630f53968dab35fc7cbf6477239c6f2dfeeafdd32db79aff6c7eda92c9ebcfa6ffe7636a09e7b8399fb63f6c16ef63ae7d1d6ecacda44b7746833b776ed99fd8c3dd93aa11d116ef35b11d7f36ee99f56ec82363843f6db1c4381a81a97df86c57debef5f7afbdfd937040a42614281a53451802bf4a31ccbefac6172204f0b9ab0b8306dd8276a156398580bf3587791fc51a80b13a2b0205dd3eb2da97f9c5081c04e05c1714754b167b1ffb1654ba97a2458b97629a7a2a0c0a7e394dc812c507f1f3b85a3501c574faca6508e8976b4bada343c9b8e140813aa9c8a0e2054e4616c2e6dc0270eac74261736e418336d629b4ffed4f18f372e4d72ec890ecf38334ffc6855900954f8972175f7f82085a8e041d0c2de947c8e7639d80c3cedddf9d80fc7cec01717f385c356dc29a7fb3ae902cc6c27e50b59c34c638b13cab49949b4180744b8dbcec4bb93229123883133a79573b0e704973b082ce25df2f323f0ff9070ff816e5e647f3480a079a05878ad8f22ac744883e48897b2636f33c10cb8a3c6130bc0e0b39b35f98289712712f5f8cedc229a7b4a4bf08fe7f04ed8428e02fc20f31db25ac1c2464d602d0558e2cace39d8029526e6b1e75dceb9e0c7ab6bdf46ae77b0124301361c2bafec392d3faa2c961af8b06d3531bb1b1c96d4e4f25bd76b1665a4e67bddb5acdc0fa726545870dbbb765afecd76dbb6af11fbb13843f6d4d5874625e05f86e1accfc1e8e4271078520eb1d2a51a0d394d66b50919e1cbca17f024687b893244b913912bfb98d0897bcf1a1b9a3491dc69936135c58892dddbbaf7eef6348c0bf9402380bf873ff8161cf47f3ff814431a41e16f28e627038ec84cf4fbe7db3fc7a8fd20a8d31a07e3333eb87f385a71fb66d4796d32a7d70c19352da26149cc66d5bba2a2c2f94a628f6ed7dd9bafbf128275bbc637f30496e100c4253662006a2a0fd8c4bc4bc4bdbb040a228ee40a201887644b95507e83f41fb376b783f6d2109d9f3f25dfdb4f1785760862f209d41fa2b172385f27b76314713f2930d57c1466e038ec3849d0fc4b27ee4e9ee8e8781bb30fc3764439d6e58dd837601c6eecbe8e2e29872d4739f6201839b77f17f17ea7e78b93b08439f045c3a103171a838dd437532ddb74d5f4eecef79e4787daadd2765ba4a36ea1bbf9a95ff68c3760dd80486c0629b1656a28671c10c733e32ede67ba201de0ef825e818b561026a603bc9a0ce3dab4cf2751c4db7c9bf88d0738738852fec969b1ef1140afdc43a78a2d2bcc724bf89ca8c2d620558d8b9bef3ccf5058e4fbb6aa66d4ce9cd516ecaf791d6ab87b87ad5a899cdf70e570f06b1bcacb6990312695ae172fd347402c2407dc25e52f63aafdcaa2fe7b198a9f1ab2ddc4bdbad39adbb2323e4d1931a9e8ec2b2349bac8565f15118b0e157c23e9c1cc0efb5786d5a93a55ab927a09a9185a4147eed826a4e941ad2533c131e21c79c2e15a3427859a32a91ff6f3b3a7ff60754419158772666bf6e7d03f8da624f0725391a6ddc1020e6677189616b9f0890a7251bf99fda7f69af3c4e905b5db5211769851a00f8f108b2754769c3f64a4e2ef6a4097eb3270fc1bf09a534d3c3edb1b534dbb40de667e916983acda771bc6c7088d300fad40933ee7f522fd44a341d10fec1cd7e8814febb147bd1afd6bb20738c2016bf6201a8a7b3f8ee9f936f1724205e48acf13725af93314ef7e05539593851b8e417bb27ddec9ff81ef005f681ba8ef1a0e6e6c4db391ec4f0b937391110b8a61c24762763d4fc7c10914f0ee151a0e88fb6edf43dd6ea55384c4a6848afeebbbf59ddb3c075fa91aec9b9e2218738b218806ecbfaa4f5d3185aa2e733efee3fb88941f0877ce56ddebb3455e7e82c9f1968e7271e062fa209b0e8bd410bfafebfb46b91fd84877427a7f7121ea4fe0da2ba3e67f040a789d06d9a14f604839fdc44a370a1a3cfc733fb57ed376afeb3fb9850da2e3aa871e0cce1c208313c8bf66989a8e4ec5ce090bf71128d03f9c24fe5fb4ce1f836e3ef17ab683ce976c4d9ff7e194e1fb38e513b276c4dd448e8f41b43cca0da8351e4781d639e21112ce91efd46e662f53b1320bfba37edfa4cfaec802216dcbf61c3f6bf6201ab01aac79dd7debef5f7ee70e5fa4ec5f7d31507eddd8e15bb4a7fb606375087364af3922058192ec6c725e486b6278b1c9dd3f452cecb3988f3ff39fd1171e7aed674fa24d235fd85ede510d848ecb311a6ee1bb8446fe278b0b1a57defec1c2b532413512d1fc3e4ed4d00e9d132986d3c43873fcf066d8e6e2c84e897817b43e16fcf3b363ff607448c11fba3b09c94ed999bea9b916d84fcc49c0e00f01b69ad6ca33071071216b58e85d964a284ee4a9d6da42c5cef620c7401f02cdd20e1112e85d9f9e711c14f9d6cff380e369c5b8daf7dabdf6400ff09c59a9d7bec848ed6a6cc2803f63ca1765a25df33eaabde9f24557d21a0e704973be27d844897fc72c35a4ff9b0cfbd4f82d5a417a88e9cff088b570671d1071d46003f62f6129cb3008062a0fd9bc1c29851099da3f845c718891070e419e45ca47c41079a7f271845747eb3a9ea68da87b8dd4a37532a4ddb26946ee22353e22ddb2700d6ee1dd0c5bbcb7785fee45d1d12f9feea1c6c439fdf27789daef25de159ba1ae4fc3af2484b3b50438afb26ebd656acb2d5e2bfa1eeb56590411c2411355ff8955eaaf135caafa2a9a8342409ec09075abc445b48d2b772d5e5ab628314ff019fa3c208313c82f46dd26e09009244dc7defe7bce0b81e751bb8401fb1bb8558fbc8af5b60b81e756053f28258a4fa93f24c9c14f79c1639e211062d06ddb56d98269a8748bd800fd8bd88062c060d716e26fe69fa2f6ab18dc1a96f31ef77e399d9a1c95174f4dbbf1cbb6dde106a459d2f4fe279114d7322e2507fd1f0a55e6442f1fc1361d12efff1921ea7c5bb2a2867c47d6b519863f69556bb9a7f001ce98b977fe7c4c5992df35a8463f9e22a9ccbca273beb4f335fad34b799f6d11e726481bcf223d9862cc635592df6faf07dc9a09f193c3ca8fb0332fd8584cf4752de3d3d63d4527d639c4e325dbccccf901e7dcb71db1b35552bfbc0ccaa732a1ef25bcc79f1951b7b32b5669d6a819a2713883d65366f98d3ecf6aea9fd2229694366f8fad5634dabbf64fe95216c95e730addd76f9a99a0c1667bce9a36e7e91aa0e1529b5a856cc9bf3e4bc7f37ea6b6654456ebb5a7f6eb361489fd2669d30fe8b3f4cd59a4b553afe65bb066e877ee7faef1b5de6222142a366b04d352151a1786391049328be4aa3ff3be8fdc15a4d5a9512137591e20cb3fcbecc70f18c5eaab8f3dc5ea4733e6b3f0fe142732ff914ccf22b5ec79bae66a758daf0fb41c3f6d4d4a23cc299013fe7b807e1079c8651fb670ecd34fd534b87f42f8f0fe007ecd2ef08bf314fda93c32ff1b1913662cb9f4fdcd36fcd352bb3772718bd69cbf469b61a6a767e6206bcc29930e7d9f33f296dcd66f67aa43accf28c45b9dcdbb4f0fb8a63225bb517f0ef9856fddd2111a8f006a2c4 := by decide +kernel
lemma t10 : OK 0x81a0d2 0x1de7617eefef3b0ba378cbdeba20c9a89a88c5fadf62d95e73e73e73e73e73e73d167344e2487353530bb1672f3979cbce5e72f22e89525241651bd95febbd64195dbca2cde761632f7ae8832a2b1632e56911064191acdf4f5576c8a598d45912f9aea5e6b6e76e76e76e76e7db5f2c4e2c7353549bc16c2ea5c9b81702e05c0b81702e05c0b81702ea5b0b3668d4dc510829943ab21d590e62406cd726df5efaf7d7bebf35b4934936365169af3d1ed6ba8f49a49a4a8b0cd830465ef5d0cb934934951654bcd636c969aa4de1c326c72d1e193726e4db461258d26e9b0b22a58dad1d61c29284a16c7724133d3ea5e789343a4d8da4568266e7d9a68da3e076be7e334380bc9a36a68ca61f9de89a89a368da3c264c9cc489cce00d4562ea5f0bf0bf0bf0bf0b914ad4dca145146232bcd6d6fe6ff37f9bfcdfe6ff37b5b95b4d6ae8a18a2b11e79e79e7a49ad3469c791ab09220c18307f583c95b0738d38d584d1d4b69c2b654b2692e16b35914948da84da36acd70a94e4d26e9a3a6cd6d1d03e9bf2d3487ccd1b54386d46a6b729296b71cab32856760f1c2fc2fc2fc98438a6a78a0ea417f93717b30469a7ee469f449269e56c1ebf211a1cd6ed0f8c087b47aeca5335de61c246297f5fd7f7cdeb4e3093fb894fee5293b5abcd7e4f89e4f0fec93d320e50e72389e836bfb1a248ee4e276b72b5a3835e86a6926ace0c9f4079253c6873fb4fed3497c5f87f5ab9e49c970af453193e32f956b9136b3aa8a60e73d2249f853cfe8c12cfeb50793e35bb5be4f5126eb269c9b187da74120e71d1667dc52dcf7764910f3f8639fdc7f7133571406ac406afd726dade83fa0ff084e546bb468d0b11e79e79e8f50e47a47ccaa9c8b29220c182d6b5b936916554b937a2125926e9a5a499ddad339cfc614c0a8905d962fc68ce66f64287313495b2cf206d469d7694c88b845831394489352d5fdb6ae124b5ac53a2c58b217e34e72cc923f65bb85fa59d4d3d129cb35960cbed6ada4c9cb38139a1f45a73812d6af0b0e27e6a97e23ab65b36af0a55c30b0da84260ce55c30ad5e5abc462c406cd726c998e4a8a46e9dabc29ca9c26b7d109c2fa7fb5b996bb420e7e549a89962fa3dad74d24f8a89f16afa910eafb9eeccf4f5519ff99232345c297ec2cf1927e61647c732c9b3793d56bb0a979ada39168d15dd348ce51a3668da9aa4dd4b936d1e8bfa454828ecb174c9b02c04b41366b69268d29d929e9a89f2a2c334fcc345c2b75ddba8ea41865774d257f59fdcab576add5bea96ae3451ad5c9522459ca39aeda9a9a3b7671cb5dd48b3346aed5dd93666b57aeef5a6b74aa872fee1499a770924676c73478fece3a414b36bbc22b37f1fc5069929a31a998d198bfc4406a2c4 := by decide +kernel
lemma t11 : OK 0x89092 0x2c2fee7c172eff73e0bd77e3dad74a6c9a89a88cd317c8b457dcf22d1595b46d343c5368d58d51d9ff05c8bed7597c7be25e390c58daefa2bad746c8ade16773e0b8f6b5d29b2a29171ec89129b53722cd23541398d449893ce82f2efcf3b3a86f9f6baebcd935135132bc95d4592bd8bec5f62fb17d8be757cb13881cd4d4cea8bd97ecbf65fb2fd97ecbc8ba2549480e2c43792bbbbd75f9b23b7ca2c9e76767daebaf36544a2ea5cad22f37e6c8d663a7aa3b722966351639be82f2efee773b97b4a6bdd93e49a89a8995ee6f3c9e4f2b6ff7292f4979e79dfc07336e58de551b9cd24bd25e79a3780eaa6ac6aecfef97cfbbde7fe435b1351525e24bc2a286b20d65858df9fcfbb7b6b0914e163aba1b94d1b2a25b7ec6dedaf575456f316dffbb8b72a758e0f541af8a40ce91fabaa3ce6649124b247a666a2c48 := by decide +kernel
lemma r0 : Rejects 2 2 (initial 2 2) := (fork 0 (fork 1 (fork 2 (fork 3 (fork 4 (fork 5 (leaf t1) (leaf t2)) (leaf t3)) (leaf t4)) (leaf t5)) (fork 2 (fork 3 (leaf t6) (leaf t7)) (leaf t8))) (fork 1 (fork 2 (leaf t9) (leaf t10)) (leaf t11)))
end Dimer.Order22

namespace Dimer.Order23
lemma t1 : OK 0x123415a 0x37ef63ff10f69097ecdde0e4bbcc835ee2fdec781ed2bdc6242bb9bbdfb594d778485777ee79e889ede780044ed707b7801c5cea07c4213f3255f2af957cabe55f2af18fdb1eb2d9a881d44f8a5ca5f13837731ad087df8a5e20a5d0d0c57f9c4d31121e00040e33207e4a3e9880729f736281c892ba338a0563627ccc79636a7e982ee1108bb4e01e19f800e801d17db91ecc8883056358c2dcc5903856513163c00f888431163177863205fc289aef92b39aeff0edaef50b182ce62c6111e2b1afbc359638058e2003c40fe43a69636b18873965a43dcccd31fa150b31b81c9cd5dfdaf45fb084fb6fddfbd8f31e882668817efdfbf7efdfbf7efdfbf31fa167daa6207313e5d69af89c17b991cc21f7e8d7888d743427d1e799c4d311ef1ac78c001111117d794ff300d0388e53f4cc0393ee216b8156793bf111d8823c6f8b3d3b56aeaf546139d9d321c2ad3d659e72e4f453ef7de018921d3eddcd54d732cd7167e43bf221c7a913b1a6821f4fccbe9d905cc09732167b9c45a8720607607fc7d8811f50f0e4a07877bb210e43948c6664f43a75389f67dfb571eb634ccd1907d734fce22189f7100c1eb5eeadba7e3242abdf1b74fc5753628838bea4fa907cf830ec48867ae73ecfaccfd33b66c699f0f44d78747f22626bc3a392899ecf8cf44c0727dc4421893e97bf4fc64fb3ecfbf6e6626b9f7ed4c4443d8f5ede9fc94f87c541e726a35d1b1e6de6dd91ddb9754dbc4164c6bc6ba6b2e719a2930589afb1e3298b084faf6c241cc9f4223c689d63fda013ec40078c10290e53efb3c43e9c19e310e74fb3ec1b8eaa576aef3af8334c43773d7f5de1063f89047708b9cf83d9e5ce22c5483d8190e6a27f94bf67e9f18f8d2195ef34fd4f0a6847d3c91e69f32f5f0aa7d114d00c97dcd03e7f4da18fea9d890ae6677ecebbc41e75dc5de62ca270bfd77d7717798b289579006e7b9c6290f73317abafb274f0131909af19a188835ae131084f986a6216b98feb59d96c70a9e352a569e61d3a627efcf2215331c319e7f32603199e2335f00ecf67f6d3c307a627669dfc8828f8ea43923e3da95c5c8ec87be6d592400f08884a43df459fc05d9207bea0c66353a3575c8d8460ff3221b5a740811e7cffff11313f173dcfe619f99504c051fadc8c9360b9b9e24093f17bb9f448e2d83dc5c83cf8a3ccbf3bdfa44653e3f798340fdcfd224543e3ac5d37a9e3eff29112ad4a783d5079f9b449ccbf23bdfa4546138f1f3c7ec9bdab4c8da758822c6b4f275e803a6766c1f8e4c03df93af9c1f826214fda8f59b953931b1a3be9fbce0fbf4ac229e751f06dce0fd83de0aefcc58c22281eb687bfad09d78879d80126ada60f3078fbfa09e7118e71bb9f656f5b9073233daf3e0a46ebceb84c45d3c635312fd8f3b0fe35b0feb271eee3581b9f98dcf0e6086fac6a4f801d33c9f9340f7e6c78894f250310f9efa0d81774cfc20b2f380cdccebd0bfcc767d110f07facd83de0aefcc58c2224abee73fe0bf03df18b1c461ac00229ede005f63ce3730511e881171028946bcbf26c3975e0a3d090baebae0511640c4683c024563d3713324a7ecf3b9a3f6586b43f40f7b687e9963107ec3de05d9b1802c6ce7783f63a017dd7969726972d8e999ac6a6f362e711b98b1adbfe2c6cde5bcf94803b3149555352bb5b7b0dec75d92ef11ef186322adefdd8c45fbbf7631045cc92a2006e6e0d1bc243e6a77a21e0009f1cb5100c4c086f4188788041e730444446adc67be330db7961e26208b93db5935dfb2111f231886a1a0f646716c39129ccc667db62189ba17f295e39bc10874992308dad1bcdb9532c9b7a8b0d2c348480e7f33edb22e086d4fc8a1b6f1ac3c44218881dfb863103b0d2de66144430cfcdbd6b32db6136e821e66db088dcd87b6eb9808711801b9b0c0edb735c136e231ce40d99f0885d886860a6265be5daf38431864fa941e70912ecc7f003c865db9e72f38cd27101ee8d0835ee18a1136ff910e548f340437313f5e60019dd3dd1bc54c41f66ce99c3e38c1100ff6e65ea99ce12175490b0ee9cf50462a07fa626db0cfc317661b9b5a2177f6b8a45de21fb5d14de1987d3854532ef0a45de3043382652eed7b5a1774d89808f8c837af15c914fff46243919fb1ce72632e9f883a7d8d0c47934c91351a9e173cc4f67a9a90800f67927f0459dc15310e755badbe182963090aee0e8a2587f9b5765fbaaa208c1ae8f271045cca3763da2af34c42971cf1628b18c6fe6d456709039b16fbf9f507acc0a29ba62ff9fc0475dc58c087c40e4598517f211623a9c5ee190fc6a7a620d3a43e001b503d25cdce2fce2c09fb289920e6285b8cf747d531079fe71a3fddd8d740f3fb4a508b22f9753b829c8be56f7143bf535ace3c76357e54dd1826fd4c667e20ff4ac78e601d117fdb3d4cc4a725642f4cf731e84411c274ee614bea76320bb3d4cf5122003853c18b71b003d334eca053fcb2cf88bfed9ea61940df6257816f0cf7131163177a30870c162c7954399a2883cf26adba78c16f225610730958440d3fe745ff2e2b7967ae257176f404ae233d7000d3c93f256f0e4ad9ade4e0e9ab18f168739f7e316cf396db9ccd7e8076cf22988e6f26a728b99ccd1d8830ae99ec2180772c481371cfe5d5fe060e4598453a9a9cc3a74c4a2d1579a264babf7c701fb3099f11d6cb3f0007239f36adc0a74c41cbb3f09de72351f8ca67fc69f6e4accdde5c33d279767970ccf4b095bc39950cac650257099ec267a86c462471b9fdd750c137e29ea88040f83887f1133dfc45cd8868f4ec3325726fe0735ea07f76e622e47c7e44a330f1cb31fccffe68a07e4641e2f83f4c222abfe6c624633833f997e22ec4b27040f83a3d08861dc3c0a6063cb99f3ce39a91914eba7f74ffc755f78109591733d2cf53301fc57195895e67b816f04c469cc7f9ac8ee661316539839a56654ca5708945ec7aa77133c0b7b12b032e612b08892c3a24c200051eb6f83833eadfe41e6c4639c777e57fc7c6b5390a310f11b06233d2cc647f95fc72453241f3dba799c532e12b87972257092ed1602df99ea67a9108f3c4cff657e67502dfcfe9a598181abcf0da9249448e0953f0e91aa2bde5ddcea3cbb8cde8959667a5980cf41d49b919853dd902d9c2eba48caea5780433dcc44107e75b1d30bbad7972e761100b23ed049592b02570026b38c35bd028af2ee256465232c6660bb23d49340b78736256065cc02110c2edceaa72a9c0b73b106256fc17e12b86b7b52b88c00ad7b57dc731ecf615813ba15b1e304708903d0acdf9eb809d00a6277dc95fe32f67233461e8c78ad8a97972cf6133d1e719ea4241f1fcf0e4ae1e5c91120a73256e4c407c67b9e92bc679865232c667a84ac95b8adf0e93631d15af9e9e733ca65839826c456ba934cf50e63cba1884a709044fd2cfc0038be390598b4eadad6f0c6b7a35bd320b58c441659fb8095b39c36eabfd14c5d52b23174c4adce7899b47272a5a6e2dbccc9f2b6e3e4ad895e60db95acad12b626226576b6e1214ef31907322adcf5f431106fdfe6218dcc94c42f5359164531175f67261463399f92993090cacc7f5acecb6385481732504d4c4fc50f52ec98cfd3cfe68a2033c431b1ce0017d526e4eb149db3fafc7d8b828e989d922fe740a3d14f522d43d3b59bab0d74543de69ed4836851dc9ba31ada98ccb27dedb27b1a0fbfad8d33051c55face9b1e63d088e286faf3cc29727905d62e961a24416b8d394ce3f2b29d866414f0f57da5d0dc1f7f5b1a672bc0dfa157e687f0697c4c42922e33c6619f50e66e51079e3bcafc236055e1a1fd20e634b84431a2af5b42269a5e2002081d8f79b826dc478b383e9ce7d4ee4d8e6715ceaafd77cf4b798f9867c10d275f24a677c886880cfcb54b7996201631026e53b92c7ca1c678a6e61fdde9808f13f0f8f30a1f30ce22993af963b4ce496ec3007cd1a561a5bcc6fb500b10986b9d9ee7df6be86122fd9f3c0c46e6a52a535dfc13f00733c17913437cf003d111cf32fd8171cc78702f0f61e231493f2279b46f9ae8a3651f9f9b1a4b6cf54dbe02af27a2c5cb33c9986f0e8049e84b0ec5e6dfccce579f3dc2af89b7cac5e1128db171e7061fdd61a2445fbb173ce634b8870733c9c443bea4d2c5d0e625b431094e12089a8f00d47b9d56ff934ada95b56db2b0caaa091bfd9f74715999c31f593af933aedb1d53e5888839cdd2f5f39ed355f3fc5e7b54bae44e6f981ce66c7344396dafe7b5523e2f3daa5d7228399051039c45cb9d39b113d499268a10f1610e4c3d3d171f2c2ef1ab439b69d26d0ff1ed86ab72479c2c3478739e50cdcb36121dff179522dd79d7316cd9ed541cc914451db78880e7c67ec6eb6b213d1033b78c5de8b5b019eeb78f3f813ad1728acf961778d4f9ea57545ad879ed50abd83526dc91e70b0f1c59fd53d6aa4d988191c7eff0f3146a436f2e295c529d268c79aa35ed20624a9e2a3c869b3063664405607a23bb4d1c59a73556cfe6689e4ab9e0881cfa68b3e2039ff21a6b839f800e70e73ca2073e9bf9113980433440f6d9fc783633aa7c2d7da5b734d4b2e7da9d0fc1aaaa8904fd59f4ac4344316ccf843316cc4aeab09111732c5fc46a3c0008bbe9ab17669cfcbf4e687877f3daa1172756afd8bb301cc0245e0ed8f8cf8ae5a654124566fc09f3daa799965f03acfd975c8a7dfed344e7eecf6a90e6715100e5455ecb6b99a5da5c3de444aeba6a69d401fa680c1fdf25a68896d887d373e1d0bae15e6635cdeafcb3de66c922607db7157b12ba6db7c95d07bc8b248da776bf54f594dcfcca77b5fdd6181a2ba999e663be6a715cdf331dbcd58d349511f3dce7b55858e681ef225f71ceb3d5d722337cc799b99fa22bbfc416be7b2d7ab7d2749554a44f69ef3daa69766ba7fdcfca6aab5eb5d49a2868879667c91253f817cf1f9d72a26779c7d67abae44f330d3cedfd75da5d9895d54dbe7a62d9ac5f3daa0f791614422e62cb59755440f6b262d985de651bfdcd55103dc1b4b2d2ecc66f984aea9037a6cd2e4aea8433298b66e5792baa337cc4b6f2e62d9a6df2575555440f7912ebf10c6fdbb800f56356db33dbb9ce6a2 := by decide +kernel
lemma t2 : OK 0x123c15a 0xf3bee7737edb5fc8edaf84596c87045f036be11bf1a4a3c24314ee77253babe0a2d78360b5d045f016bc25ea99634915855dcd9fc13c98befc803262ca363bcf3259f6a1b1dfb95353da3426b2d74d6e4e089ad015dcb5f47bee00cc1280d3b0b3ddeab3fefe09c56011ba775fbbe706880a03879fb13300ec01da9c51a910f9399380bf6bcfcfdb9b8dfd67e15b05cf96622d53bc9c5fb797c69fa5ceb1667d6f9d980113f2bfbfba88b17ee4a5298f503ac69ec9317e00bed7da13a67f3f73895fb7db4d56afac70b1c2793d49fc029090d5b9dc89bc9a26f0887045f009bc279340e04de13c9a141374848c3b98f66d1b4a5d1a0e40281c8eb28d2daf7c6e208b290f8db5e0cfa0ca008b41766398039b46d1374683900a05fbe0a5530d4aa547170d70064f8e0bb00a410c7d00a063b4585c05c03c10b5e7405f736ce5323ee4c0d585b43d1ada3b4809a43c9d25dff2673c04dedaf7c9821349f1a404db1d9edb9726046c843c21eee34b59bc8a8f0326eaa69cda8130361ee9daf9e2c3a73cf349acd51f4cf6dcbb3205683fc3a9bc811ec87d895353bcee115080f5c96670a76c31670baa1fe98cffe7ff144745a78997ab54167583ef2822eb379006e6c92617987a181cf1b9937ce26542cd67333e7959e5c1d5f999dc64d4de0a6f7053386609569230bee64dd7db1b9169018df18adf9caa714b37bab5dc1cefc3d193738901773a5210f7268e655ccf2e59573649064e484802398934441f89c09300dcc1bfaef186fdc631a0df7a30dfb8c61eae4f2ae6387bbcb931250e758272428f7313b9defdebbc5fb4117c17ee130e5beb17274b2e00375536c59cb1948638001fbe9e9ccb16b1873949f8d0766c30f76f2c2c708c1beb1947acac0063ac5113a7e74fe9328b0e40f45598655c002260f439d66e07cc39de4f2b19584f2646a58a448380b7274f2e5cec73b0982ee4de4aad7487805813ae7639d879724c17d47ae752059bece7d3cbb89d600a1723518dd8dd8dd4d4a637c4477259fbcd3dac95ac53cbc38b00103d6dfa7ef37b3873cc86c3bcaacfd9e38a38b00013bc84f0d623cb979632b0992f153c359105d8cf47923a651e8b2ff1be71be16bfe38ccfa4caf15c0dcda9e5dac61ce6cb43f0e7e4a2b9e5cb2ae733bdc98921b0abbd7392a6b7963fc031dfe352900af89b7cf906392a4daa9288bf492a6e4c411d0df870406274b65b19513390a3da3f2e7e0b530079303c50a7acbcd3871e863e9e84be1f5ffdc097edb9f671400bc7d03f09d3ad346f7ee4a002e7124b65446f11274b63a6714697a2a479f3e9ce6e7e94486ee6ce7984e740e74ff660ea9f6b28d9dc6305fa06593eff3f0f5c50386c3a0bb1c7cfaa77353e2a9c008df62869a5dcea237ec6849b63a2a2e9e77fd7efde33477dadf908b18233eed300047b26e8a70757d3d57dbb992b47f792463ca15ea96c904d68fd2fda425322b6f38eb3fa7a9c48fb1a7203e1d62d2e14da5c8aea697a738b9f4a6cc6b4dbf113401e4c09dc9f15926df273d1b1c27130254fe16c8aa7a58a424de6f1f87292d93ce76c65446f4214cb63a679363a2a2486d796bd2bfe5a6a13794ff0c795073e9bc8f07c00235afb900e2b715c049cc51ea6be2c8d3500786b1a4d043df8b32db55c4e45a3a354f934d5a336a1ad98a72c2d21149b21ecd93a296e8d666434cdda9d007664b65543958d49cab4dc09422a9a9537a41aab5aa783e3b691266ae6c7ab4999e7a09ea3f9555b36a2aa7f90224faa622f63d885413b63dcb9217fa66240263f7e942624f4a6a027d6e33b41539d53b9726646fd5358f41254f51a8859a8b02a679d63d5acc400aefc5799a4521ef53753dd58cff16c9d603ea9e1cb5f75e59a25fe9a845ef7837cc19f424c848ac77350f2ab48cddcf2e44b1b99bdef0772da34c04d1c051d0d0c2fec9a3d8e464dc66e4e6e536fba9635a6401e9cdd08ab0d49b30271400ee00ee009367997333796770070002cc4e738af3f26e20146912259b7afb9b51f27b324d1414bf1a6e8e7f4d40e72e718e8f08fa700c26a3b9004c7847933e32a4524d990afb69766fc7ebc9e51e025e0058f4d222527eaa4d738e5beb167d34d4c1f53a49749315b7377cb32db574ca89f6548d11267d2cffdacc04fa69ed307a88f296ce9910b3b7b3d35133477727945f7852881fa337802c81fa6258e002fdfd3ed3dd3ebc014bee79ec79b1aaa966c7703ef8f03e85e6859387553ca9ebfb9a62c59d36fab3833773cb939bb999e1670f2e530e6e401ca6dffd4eac3503ecea4b7e57999a5deaa337780038a12dcf9519ba117da7eea3f7b7e466ec4b1b31b38ae7839d16ffc9ace2ce22c70b1c22388151448e300b67fa66b3f34c9ebbe422100886a2 := by decide +kernel
lemma t3 : OK 0x12b4561da 0x7f3f9f77ec36a795fba3cd053d3512bb2f5398f3a2ba9caecd5ec5e3e7c022829989b3b5b4e4e60480cafd501bb33166518772538c79c40a7812baf8e7c5266cda3f246458bfe67ed371c0161d8726cd3ca6007162a23d58d3979fc318ced1ec5fdc1961d8726c4e530052b867b11b8219487f7153fa5704f1f4b7dd94ad1a80900865407d1dac3cf36ad5f4561f23b39d94fd8659458b6ebad39a6b157e07ac53ea067785360a686d0536a64cea88b004939214eaff7a106655fef7c8332c36784e9ca9182611ebcfd3abf4a8f2b17c828d2672efe00a8f2fc7f2695d2b06665068a56940fe2ba18432002e5b72a4c7035c687b9d79d7e26d053ae805fe00dde9ac68a5dfdce3a7c5174ce7f18a6b930dfa009de734697f538f1a751a30050e21e17a11fb01c3f0cc8d753daa4e19b5bb9873ab49c03e7339bd72010d2507f5b18848eeafcb43d1ada722ea8cdd50f64f389b92a69ea630e9ebcf21c3ee1f367071395fe3979752353f7cbac52df725bf896fbb293570fa73e9e989ff3342323fc522072be395ee0a2a13872bc395f821808794ef81e6ce2d5e0911fb089be7281d5f6fb3dcfe3ef0131e70979f1bc6a76b9920e10f0a2df887021962c3e3437d36f83f134c21c087000f6d58be4b6e8551eb6e9946cf56eb6f56ed56ed58c0cec5dcaf0a9cf2bc19c3b95ee4c7f57d99f9d20d42190864f3ab09f547967fa41b89f45cafa270110c437a05f000072623caf37bbaac69f20ebcc39b9966a7f88cd3d1bee15792453d6e5b9e472bc9d6318b6e34f67929e2180658e4516418bcf5a4a69ab2ad386abc5d3a4d386b632aa29312cb9f7ad5b69a9036664cdaa59b0ec736b35eb526951007867b5871ccc5d5d244cc429aac32d7ad7165b81e54ed856a999592861ca941928324606b8f09864dcb0e54a1d96b33c20ccd99a65520a8811ecc637cfd09bfe4b35105db10f4eb3005875ae46badef7ec028081b1aa00eb6d54807e66937b0eb1e4eb7be100a679372a965d729683d968d1ee600020f66c3dcfeb33fef2cd80faf2785000f401e8a8af989abcfc9b819ce317137b0e8adab8b2a4f949837e6622d7297166c37edc599f245faa90dd2f68a45a6abf7f53a54526147c9ac92a251512a7c87a6a51966af713498c9fb354edb10fc9b33213aa93bf32d554aaac4ad28436610caac9d543deaef70878aef8577b89843c2a267630f6577526355d3fa89c16aa6a5072d5d5396d564b92e08be6e507dd5f050fde0e3114172e1ef0fc9866079333cf51349ff2aa48ff7c119afce3d9a8941ff5e979d1e80b535253c5b16bea44f0fdc9333abf7c028f6a2408d679fe7fc5acc401e1b16f2cca390f51a6fcd169d5e3b9f0722fdda9bddcebcb37ec9fd4ec07d536be6af32a22727d29fc1fcdfa9aa65fa8bf16c583cb985332e57c555c65232b99a08b3e05d4a1a87caf666b472281962aa4a1972bdd55b6d578a44ef55851ec22937ed050dd138a1b803edb8794bdae17601d96673a47f0bbc8925b645980efaeba29169a9cda8894a8a4da8e9ce9599516c7c5928364f5bfd06abf380798abfaf26d74f4d4f063f84ee2187fa3ec6832f3bd60d56a58fc2b430d2c7e5b863064a333c0416309ef0e0c4af7a9266157fe8ef54b087421d65b833513aa9f3e84366025545efebce51f5c58a75988bd9c43c1471661360006db1479b328e43d469bf345a752888f65bc9ecc22dad63f0b6deb1e48e811599c56933f77c3d2a39516c706b6c64ce963c2cd79aae67de9bd3cfc63cafa8aaba09195cccf4f17755e57b33196f9f1552e57baaa555c5599e642fff04ef5444ecd6deedaac35dba06dbbaab1557007b34c7f112ffe2196f82185559edd1c2180016673969fa1b53e49301a34cd6610f08819f43ecd3e489d9e21dd322a76456e579087421d3114ca5556577e555a9ab81f81c3d886bcd9bf354eabbf0436a6a10f85f49314be40d353c052aaefaa8602bbe95df46566aae0878441ee2d8b599f42bce3c215e0357323f285da13577b2bbf28a1d5df00d2cd4f08607cfd3c21d56ed2232e195815d8843aaad540a5818808ad2586269ea58d4b77155609c59aab0000675bb7e29d09ddccc78c081ab7adca42477513be43dc520b4f66d26c0f0680337255aaefc27766aa3d58aa1e2874cea1e15e42ad81d77e5aefc09cd8738921e0d56aae4b7873ccb6c3b95e76fe2aae329286e665e6c8f4a1bccc060bd040cd0ca0a193ce50caa90e3b46b9cc56f3543f577813bd2bbc03de855e6e5570883dacd8b308665799b24883dc1b4b2d2cdcaf6922a2785d5478eb4f800643af327cad3ee0ab72ddedf915572ddc034daaacd76c39d56867f9145da55605da655488a633046ad50f338bb6f00432dfb176dd143cdb748aae66100886 := by decide +kernel
lemma t4 : OK 0x12b45e1da 0x8484b87dc3ee1fe77e1a5b5b705b7703b730b6f084e1fa6df5d1fa2953953aa10e0059c48e008853c6d853cb5992314a6a09766337d0223e6d39d7e93387c74cf0bc1fc73a1011f5d4465fd2316adb3df4d22a0f1736b83f10e0204458a59a6e208784050d338864219448c26016d51ec8747ece1339b79b7307224db606afd6faf8d0cd002fe0421e086105ad866afa12361f44b3c10d230087021b8043357dde221d69a46afc19366dc79a448e4748e233e21e087840e2c87cbe585f9d79f5168af9c9e58d22e535a8109a13ee7558cd80131ff9fff3f89b9585b3d6741617747cc9cb42832b05edeb9d0768b67a0efcc0c0f2564ceed4a98824dd4307f20ea2d168b62cc5f4dc3174c43f964e69440e40757a1a2b8b0a662e86adb1c0f929516c76777061bac2ef2009b57578bb5b40dd68fcd4d39b33bb85db828ac8130f75398fd0377d040dc2773510688228b45ca7d73ae652916e63039000dd8b04277350689d006e848df494d73a3c72c70328e3b18fc6726e9a458e0a4037c478356e7ee10ab7a20ab73c72744623b33a2e10ae699eb81841f0bab9a5fa17e83901ca23912910bcbf9f5b45ece9b8f766a270899a45ea562fb353efe4fbe53efb4fbe4c019fcd41ff9c5a0801ab2b9e68ade513834db01c5af03a7e97bc2be5962e5ef9c0f14fabecb5d99455db26e353ac5b4f8b4b95fa14845f117d803335e8782e33392b100e3f925f0f87c7cc926742bf769693f57b9763e3f722967962b3f69fd24f8e18e40266d0eecb6b9be67343b4386ac585c0f51cdcd8287e0754d214c67df6f7ffa9f7f09b099fe31c2663f7c2117c6993622b3cfdf442cfbe58c14f0e3ef8a99ea2a8399733dc6826d44f51531e151258022bf73163660f99c48f047d33ac675f0f62c63de1f1c41094ed4cc0a67ac793673ca61fbe99eb1fdcfdf29a3f7c9c1d0edae33b8031ed589059c528afd20bf99e942b73413291cf489e7a58878e6cfddfcc1b5f87fb3e334c66f6e9a6e3653347663c245f6a781c30fc67fd9ea6167a9d2fd73e94a07dd3f76e976e94a2ffbffe4162946ca089c856ecf5c140f70fcf4a4777ff319cfbf8000f39ab58b49c480b8a78a40fd8fb3aaaea6329195cd04c8259e61e404b3d2c731604a8b4245fc83ab5c341010edbf4baa5d83edfc323e20192e82d9b6f00da93353495c071588b00e3e56e9a58dbf4391cce6e8b450b6b6ffefc356deb0a0a568c0383fde87a46dadbe9a4b6f44e04212a228e81839892a419fef42e6fc5c0ca38ef8b4f8c723d6382b11c7386878e1b64e2a95839a8b008e511071260d91678ee3a44e5581a8436571f99b7e5319b3339e5a019ef01a6dade0796d37382cbb7637caf88613b19fcb44bfb0331b196c43ba4d2284186ab17cd5dbf5a4a4d6dbb7006ce984c9878760aa2d1559f9a4141a873a11ce8db5254c18f90649eb4ce45641e6ce247d1abf711713351c01ce8b29eed8ed1af4434bdbae3962a3f9b0e8f28aa96347845167714c1d32de4e6dcc7a9717cd6266cdae1c2e8ed0f6f26c23971f2b257575b09530495a398cac65074960dae725aa01358464495a040180026657194b9dfc624cdaaaaea68246573649008a122c7be404ac32a010e6270f93b853f3be77792483021c043de00449def2dad8c6389dc458a94e1083a81f0e64a07117279e330d0092ed87748bb3cbc81a3021b81c3f70f2fd0cdc8ec98167c039073f8c535e2c57e80d0791b20efac4e9d03b69e9842ce079a1a05990ddba53c2487c5ac85c64a76061ed4398022e63f5c2f0dd0831c09d6a9b921c59c6a45dc7e211e373243a5312c78d503e1addcc338a1d9daee8bf0e19a5b36c27b7f0f8bbfcb8b0329c33d178742dad0ce49f829bf9d05a11c4251edd2720d635eddce8282d5f98a9c3918ac55a78b71c878dc4eee6e67e13bd5b79c4822c5b04ce2b52929b87c35dba9ad4094c5dfda0892d5fba6ab41065832b83ed5275cd4d4475e61f4e6ab4e6799d50e65032e13b8f33d699c212b0488386508fd853c579ffc7555c2edcc0e61cbe9073d6335708c0683eb99334266820fa2863ca990639929e099bd421c419e7b9a2e0fd0870a0fc1f829c1fc07573ad529c1d18f842a7360308a7fa493908790ae119ae75a403efc677d769ab7a69500fbcfefb2fff1f1ce2278c58ef07d75b37cacdfce0fe13a0fee3eff35d40e72786388e55bcc232fd24734d0227361cbaf7deb1d4318f6285795863f19299ab3e73854cca317ee0e67c610fdf7c2c674c67f696073d77f998f71421647b1738e7cb2c6a1ca5c562d3f72cfd906cfa1cf1c8d9fdb18efc7ff6083dad1e5fb203d5fc679c4fe13c9fbbe3f98acfc296787383968f71053a99ca3e10cc11e230128fca3e78e30b3bee974e34cf1dd92e0a751d1e7ad9bf166f9737fa641533197ee4fc197ef8fe1154b3f83f4e8fb37f0a1c8058a98f7269b84068a7f7329086519ac2601fc7dec489c8877a887855053a7c07deead441f7cc99d503eedea24a0899d028bee2c7c23ce03474a7fc21d16087474f823e0d303e41ef6f4f6f4998fe6ff2f18c35048ed34a15c0430721374710f273aefcaedb37c9ce73c10daf9b9638f06122a03cfde00958241970ca119ae34db3f2ab821e103835fddee5acf2e9087a299ac49c2f0a0cbdd1d1cc6565bcb2b54290af20098b7f3ecce4a8cae32bbf3259356d429bb415d8b00895a5392b2c918256e4a66d6f4057867c534652fdfa9e714d5da596f0f70572cb7a432902bb30653b06570018e070570057260c942865fcc065c3281970ca18afa10a7e4e90212b0a07c88b1727454fe1715bd0a9f266e2b7a615da43ce81e845a4b71e6896ee824cd0bf11520b90566c3c933cbb74266f6ef6e4cc022c52ede9e1d99281ffbf2665b525934b469ab0f74e987c34d09bfe0b0b1ee2f87dd3d03dede22dcb7ac0f26c0061a59e8555294e4856535cdc047de3e4fbec512ec4a7257041c979fdf92edd12de88c720ad55344c9a1de44a72b7a1949df8ea2fe556a24a0ade9da9962258caec48962c83d9aabd96ec4dfe45a2854f6994b015da1c59c601efd453a719465232c672be65c32b1973f9d178b1efb470bca202c5f981e3d607de864710ca0650f1fb54ded6a0e33f97184ecaabb3aae14e5a899a5bd7cb6811c2865cc9c9402185319e23dfe5e15bd0cb9f2e21c552c65073cddf7f96ef9790e32994cbf925680658032c29a22fa78933a2b7ddbd5dbd5732b7a115bca6a271b1095f4d40196003f34d70b0329eb0e329195c65232ba71f8338feb3e3483aaaae4264cc3eff67a33369a0a9431efc131958cb8422392294b990c5bb9968b3379ff6c83293d18bcd81f5c546b7b6b4d6f0c34ceb3278b478e478f10593a6c1389934767f0432de9d9fd330cb7a2c3cd33c7b74a6776f76f4cdce67b7402c421dbfc9a34cb4d024c7a137cd84e288a3dba55ba197f56e8cd42f373d4f97e6d569d0d96f929a69633a079b66f946153c3e4e4a14334fb54dceca52ba3dea0b08b9b449fdb0a45f0c107823d81f76ede6b5bd0ac61ce79a149ab3ca45f4b786a02e4fa751ede9ade8a6b5bd093fe1943134d929e3e69b88dda995b4d8328169b05923a24ac0fcb824ff99d9ac4c29970be5c355719d299d7328284ad811ee4fc7b7429ae96a769a4163162cec93d76dd4524720ca010e62c86 := by decide +kernel
lemma t5 : OK 0x12b4d19a 0xb87c2425c3ee1f70f93b93b176f013bc38008bb8204ef0105ce4670fd12ba0f7fcbcbe852e02a1f123802292e0e4ee0cf99cc549a2a70ea87b2c8bb3c7c26eb059db3ba47667749d3080b301393f76cd8df0fa2cb5139659c4efb6faeebcd80269b1de89de9f13bbb44185d82ce0bb0848793bb9a4701cd90c521212aac1ee4edf9fa9c744d700aaec7a99017a05e8448e0089e35d55593a22840f6419d1423915597aaad5593baab06694c5df70839080c52ae55b872af21e14c556b038160712706e3d950c4ecf2af8adaf8d34e50cc91c81ad267132fc752183720dc997e54201087b909e3107ba472169e86b23c5120391c3247aab7f429be29306290b9cb387cc5123ac40aab556bab164382353dc940644b9b48c2601556f69012e642cf743bf1c048b50e49fb0120bd4872f423ed4c674d79090f4ee339e8e4ebbf1c3e2cf488070fd5a3cf19c29a9b53536c87c94d7990f0cd0e14444c120e17a109ab87d0a1b0fa1c3ea6a01e508e3e47fa8c8ff1413f687bfd531203e802e070fb87da9e83eaa62b8df635e5fa424b1a4d605e8381d914793cd7bfbf6d2ed7eeafdfda506afdb54e689a95dbabd0d8b5453f796262f6356a6001223055d802bb737db56d43c2bee1579a471bbfc457cb95ca5131581f663e812c0022ceea208e000e250f4c7445fa0bb00176ce721a2ed85db521b46d3d4cd586ef06fc53e5e4d9975c6ad4c0139d5b3ad0d70353d26d2e0e0a3d69d3ec45c4c9a0fb6739b9c9ae300b1e1887b9ce5f70609138c38b00553eddf7a60786a29ecd73e356d26ce31617e0b3f994d73871c024709dcc9843764c7f35a04fe08c6009dbf3f594f9dfe40b4452a2fb61269c076389b4f835df85e847ecfd40e1fff7c21eea5d49dffdf167487242fb8511e370d51f418e81afe543aa3eb3e15ffe4001a87c28e7fc8735713b27950e28f185997e43a921e01ee4e164f269dea687b9c98093e47847513b0dfe39c7b395e3ed0fdca50d3dd3d230b32f88a723038b34b7f1d5524ee5c5ac02a8ef624387d19f69682cedc984950bb74d3806b496615dee04c96b42c9a5bee4b7c1c4cf2d75593ca70f9e65d9fbf0ff1529de1f2fd1e2489635aef00f60e2772474c270b1c7809dd0c03c2bb242ec215df82ec23f67e7cba81cecfbb7cc981a40f74dfef9934577e13bb13bb5233ec6bf3e06221ec0063c9b063b467af37ecec99d9233c127669494e115df0e2c180f0f6f0e85188a435df41ee9a71e12fa0742854b2c2ed95df940f13b88953f23c23bc4008e7f743965ad1764504327c0bb8006d68be0f26577d37fbf14e9f8a481e62776577e5787fc3fe1f93693c3e542edad9f2a37a1e26a0bb6c2c258852bbdac61ce0a7c48754794964d7e0577e0bb0086ac86a := by decide +kernel
lemma t6 : OK 0x12bc15a 0x7edf6779e4f37eec58a48acdec2bfafb3f6e071bbb1bb953e1171bbb508c4643d35357fbc4dd85d85d85f9d79f0008f8f88074b9d50c2e98cf97cb3afbadc7bf3ae81180a2f5a8f0ec1a8f0084ff8e73ea75b3b51da725e5ca9e3daa457db736358debcb0981e5806e7d3c6fc6e88f8e374a82d4ef2b3b9de75a5cc5b4bd4c3b39d48ae750479d0ecba32aef29655cd3924c7e74201cc50df9fcdfb327a3272437d8be3100377bca0038b4b91be88de4d4f8061ae69b188781bb9526383bee9cd8d2b3d7b31046f4a2d8c9a5dc06ee553ed51cb63d8f63e27c36c7440d2f44ce84ff58ffa88a26d796bdfb6976f2d3509bdfb407ae472a0e7d368bf6b03c0006b5de00a9671701273148be45f22f917c8bc39cf1c39c7dc24203b11e788af969cd353c04f1d15e266ad67d265c753581bb1ef6c6d2e0afc36c75b1d1fb0661fbf83f951632aaac958c89cb63aa22377782bfb37b358e20c20008e7379984459e93aa9d7a4da99dcd92fc89a7a5a5d63af2d3534fb3fef2934bb23c34ba32c6ef29655ccc8e8bb69766f2f956358fcb5444b192c64d2eeaa7963c272a22367d63858dc00796954758cfd9b3858d9c162cc4e70fb5470886a2 := by decide +kernel
lemma t7 : OK 0x1a0da 0x1af7ec2feefdfbf77da6b5e9aafdb4d6bd536bfa4a4dcafdc3bed5af401ca899a89d5e6ae793cdfb7cb4e68a411d95dd3bd97f42baf80e576d0aeca9f08b95db55e59dd99ddabb398d4d406e62e26ec2ec2ec2f81fe7f5d731703177038f2c62ed58c2e90c4f97cc0bbe7a7d8b7a7e35b9545c29d39a2c502efb3d4c7e20212668624cded3f7c801a9d5fce39117d2a8acaf44e27311cf91a687efb303d5ad3c4cf34953e7b99ee368b513cf3ea2e13c559e960213ec5a6778744cf59c48ed3928b7448c5f0d8ba33ca3174ce97d205c8b474dd846dd9e937e73d489ce97fa5fdcc3de2dcc3174aa0cf5c1bab975e97fa5fdc833f54f30c5d2a9d9eb67a0e9c94c3f3d2cf4b01cc58c5ae26feeffbbfeef94987e4d9eefa4517e7f3d3ccf61e2bba2117f879b0cac32a43d6feb7a73cc29c2e94e7896195865545862e5af7edc58a69a84dec37c22e2937287bb14b35fbbf6e2cc4ceb8a545c2fe17f0bcdd2975754d246cac5f3da5d72a27243e7caefc1ec25a867a6a7c2cfad7ed0c926a47d162f274573c4ccfac3077b171cd8bb58bbb1ac3ab0eba3f06628787bbbedcbedf3d7568ce4a194ebb667a9561b37db9564d879f6f4545f6805fb1186757601406e06ed204923b204bedc8b619413fcf52c32aae2958600c575108bcaec00f9f02c06ab3d3d5db9223652d61e7b4bae55f6e18f000b17b179e7f162f419e97dbb9898f36181fb7ae6e0fb76627399ddad2cc6a2c8d7e3be09e4f305b988b915dd49b2bbd3e1172bbb57db44e28d48d57ef82f97ce0b7c5a86b0ee0bd677cd3a4da82b0580782f05e0b467591c0ee7126a726430bee7450a6149a2c2e05e1816d6c3568e2430bc1732c2e05c43e2e5c9181efd921e24d48a8f8e881702e05aa3bb21a491cbc1e554ee5d8a91f3c121985e0d599e1e248ce4f9e4fe1d929c14c2cad41b725a4bf9eb42592aa9c8df60964ca07b05e161eaa7c7278067f2078c409c56493a99e8354f1396a27b05e162a9ddf0e148044f8baa1fe928fa2d6cec16e260f87006e00dcd39200db2c39a4a72d64d6cf760bfc6d4f0705b48e61ee59585fc5ac921322929e5d827ec2ee4fa6fd66f2617727d341c3a0e936c264533af57749006e6617e4761700f91f8d4002c8c6e73d32a9c50309f617dcc1147be7f467cfec987c9b08b30bc9b4e8326be3d13229cf33c0e07312341fcfe75df7d7bd26839e87bb4654e8eecdd9ec9a32acf624c9a3a268cb9f68da81820833cf2aee548d36220fcd7bb35ee05772aba7cd7ba0c9b19ef5bcf2892582d782794637124b917942dcb82f992bb952bb88c186740be6c6a4167bacd7d13395de79fc25124dadaf9b64dc8a8b5ca74d292f14a0b0d8357ed79b53b54e913508bc45e22f11788bc45f1cee8f4f689900ec87cf9a3f07b5db5d0f4d4fa05f3cfb9f73d07028c5010ed4dae315e7acfa2b4f48c4f7fb81f19d0d9a934f294e823f2e3f7279067f2660bd5c53a5c0cfdcba013553bd54f8e4f00a90270e2d4b51c7f22b981360a42619fc099a7f1c4e5899f3c84df3eb444f127b2acf6fa912bbbd2cfd9ff2aa0cf70f7877ec9c83d921df72720f64307e4334749ee993dc9529a007a229283b3137a1ef5a24f6549eda9a89e6979b31f966200117d5e6611307e93aa2d7a4d999dcc053db14a88819f5cf35e9ee8b5d3540bc03067db73f9335f428f62f46c539258bb36583e1dfb67ffa841ec8ddcff44b0ad0efe6bec1f62e529845ae89d892320a5dd249edccd9ec41f9af7539ba7bc2b3316b7943f7bd1116b793da7bfd5445faf2990f11e5c9ecaaaf9a7bce7dad800f4401ea88a4aaef51a4ba85f8c09edc9edc007969f47f07ba7935c9ec1c005989ce4f69ed4990223516c7fe3e3b1fdfb42e5534609763f9082e2872ca9f35dd3215f2970480716279c83b5dc03cabf48b0f80700e01f89da003a640074cb0fc8b8a8663a2cd61fa4c00f9001f35dc1295fd774006d7b6bda9f6274a2739b5edafde7f44cd88c53e3e22af63f68417147d71cf0b5d3259f1ae0900e2051eebee23ebaa78bea640102238cd321f5e2fb8853acfdc96be2541c672d7c8d704837ef91e9171da7dfd16ba16ba641534aadeadf735256a636b9823ea984dacf67c4205af89005ae5afe3f6cd34a62738b5cb5e19f62ac4a82aee5985bfc41c6fb759fa936a4d42a6987e46e546e6b2f261fd5fba6226baf94b8f8d58aef3cf72d36ea39d3b913da13023e096ba9ab403d9c4d6e7eea72429a95eff99e4b7cf5de81d46b64d13ee47f1a009ed69b991c1c8dcf46abf672fc649fb1fc821453a01f32e6114ec5cdce6b0f80729c800e9801dc75dc00a510f286bd53c0f424350299fcb17d75f003e087e0948f9a68007a923e8d166ea778bed2de4f09c2479f7e0eaa47f07e80161f695c7000e917ed026b3b1ec0fd7704f7d4fa3c9203e7175f1291fe37ecb79ef7fd6f7fa5239da4fd6eb81b1267d00a0683dc50285fb038aebc1a57e5aee80156b16999c707eda6a39c6338f7e6ecfcaa11eee0ff000b0076ad26f3b3f8304decfa7a9ac3e5386e0074803401d33adf2762f94922ebe010000f88d588d5e3e326d87b9b0f12c3aab7ab7ab78361e87a19930726155bd45878d61e2733d87961e58785acfd878447968ffed2882826e998907c5d5f86c61bd6e33762301b853f87c6098384a37255268d39e471f02ec8dc9654d93b275da97e7067a59a4f669e646ff3d66317c22cf19b63d3162807e20ff7cce8d7e1b1c8e4cd301c953d6fe70235fbf09e524b56e9580196b4500c35f1c166741ca04dae67448b0be5b46826160dcb599cf2c009c4ff16b528683114088dc8a692c5448e09e2a8fa0c740a2d7898013e34b498520d3cc49b59d3ac41939384ffe68a9670bad4f421fe9f9cd46916733df3d200dcd924c2ec2eccfa4a82dff92134129d5f09071537829bc94de04984fb0bcdb060e7ff9d3733e7f64aa705bd82de0ea2d13b82dee0b7967aecf4a5de07b3362377533649008dea12408e62d8fec3f87cbf69b94027e90f9707f8d1a89ae4593b270f214ba60e3e22e162f100c1c99f53e0174fc787fd5aee6ee6fa4e1b1cdeb17fda29de80053319fe50d4340732ba1943a6079141a02de000733dc4ea7dce1a7b33e479d860c6c71a808ef245bca6dd3143db628d2cf733dc8b78206e7f9879ea9090f0571eb39377e5a68139d42f94b095f1cddf838871f3d20940b7a659bf50e47deea6f0250ea11eccf7114d0b7a0058761a9b6692439cacfd8785cae62e22ff9044d6389b882008e7a62f0600a005bd01a1ea6c69a8e7713b5b66fe87c1767a411982fa014ca9910b7a33600b7805bc0c4b5afd7ac29bc093b5830e071ccf711ecf73dcf7d1ee377e4e739b1d95c2de7cc11f438a28e04b953fb00132befb59af3c06df2991d025299305bf01c588c5ce9f00629e7ae713c4cc588d055dc9be3850cf07eda9b4894d5c76cacab7c77e1f14ab72d7577dcd2516bd3656bf67f1fc64c12818d83bcef3c0fcd7b829219a13a4b51428f934bddf6e7a7da906fdeebaeb9238388c3f830fe0a50aadd3d9e9921e08fa9a342f2120f39c81f6956d3ae7de73badfcafcaff0fd6f8074186a82561955174ec7ff4f525af1bf696dc9f76347ecd1fb61aceb7d5f3484c7ae74e91ae135f2e02014e92e243dc8dda736e00eab7d0f43647ab7607416843ce587894f9267941eb7f8c5865619558706c3484c3571dac3a2a8356f60f6ab0f2c3c49661cf8b0d024b0b10c5c4de0e1a62c5224c45afd4fc8d341bf7e2cdfa99991552becdd353b60c17cfa9c27e76c01b31c89d5a6b61806f37a9e2283d6a1bfe1db00966d25a6a5770799f2ad9f79feaa5e645fab03aeb9133bc13acf575c89cdcd9d67abae4511680023b331ae77e6b4b323d2d7c5d1a6a00e444a5a24c28ffab0d2a268f2d4906835e9f4517fe4d9b1e9a809e151d3143409a04d3820530602626a616949a363993062437cc499871fc2993b0eac3a2fff0666c71b7967a50d9809555891bf4eb33dc6b01400f401ea88a0bdd1fb31db81350024367b889171461f55fc024470ecd2290f7a9ba9ee877f57e6a68c1f8ee664559ee0d8b3133a9a07ebbb5521b55078a04e8526f85324742de486b0dbb9097dbb99a15f737fb7d0feccc16fbe7a0db9687f77db9557175dd1d2c2fe801ea88a458d000ee1b740063408dbef3705871a6a0166738e5bebea7e9a6a1cf8bcf6abf2457ed19d4c5ac0cf58716f9c7841aea0647e21a76ca9d3d805aa6de8ac5ffe161d305bc85e036edc1fe7dbb5353c46ce3933d618166fcd523be2e28baf005383f70dbe0166fb7c2293402fd9f3d773a6013cf661c711cf4e9800b3b309a4453d20ce9b9e574e3a44e2baf98e018eb3633b15d55a8f739ad00e918f2fce6f0e6f001d333046a7f389111403edf2df85879f943850e33dc4c446a2c4 := by decide +kernel
lemma t8 : OK 0x92311a 0x321fc961e8cb77692e92e92e92fb2d23448e28281921cc3e8eb7776af6af6af6aeeed7da62625f6a920081020408102b4d00a0186a428c197e8e8a7bb16b1a38dd063da7b726e044f698d49870e160ffef7456d7e69a89ddbdb79643598a4a57df87c2fa98cd7d84c019791a8bed91d97dafbc2e7fe898beda9f9fd13e5fdff1dd6ff0d92eed09e8a9f62e985f709490e6aff6cdc1bc1bc1bc1bc1bc1bf33098c06ac04811117102040883cbb0982d79c168e2f5ac00625d84977c9c4ba92ea4563240bb870e1c284db9a6bf8ef782e67583d841ca51ee62a04d1d1c38509c9ae6d4ab51d8269ee62776eeef548e019ddd34b4a1cd765c266a58e8230bee1005fc60334b4a1cd683847c620ee11863784217f41a4600bb8cfc485d84029d3e6333e7993b37959bca0c9c39e845c793647edaf126e685a08b099e3a6f8d37b321b0e0c67f8ff050bf4020e4af9e7e20044afb1028ea7084ac610de61f8a84c0319913e8d4ff7bbe86227e820463112cbfc5d8e7c589d3d6b913ebcea12005d4cf1758a40ba79ef7c9101f0e161fff1bca01c4c38f382b499d3721e5d62540c2eb23ec5a8f284b2f811cf1bf1be334a03808b8e946eb3eb4f13379f6b18ab1673124398081020408103b4eacda092a2648c637e1c38745b9f853698a592944c9a3a3acd8dfacf6bf654c6f4e7b5fba26678a2777d287b55f61219f7dd8e385f6117d607c5fb45f52329b9d73d325f8f072637e33cb7196c91a4f279cb6579487b8032d9504c9be28471d1c744cc6fc2234e9ebdf7424a7719acdae7c11f2ecb6596ca9ddc862356ef3594bcdbc9b641c67b4daf3015c4f8f1238e1251dddd53e71bbbc67d16c84c8cb6996d2029d8d3a8921d1ce1cfb33f4a7f26891e44b77f497e072df5d1b4ed3530745d26cc5662b6e6f46b371b49254401cf2e6e44f2222463ec03bd001d1322069e8e8e8bf91cf5a04f6b4e91ab4769fc07b5b3fb5099ee4da2f6353253dd8b304bfa4e7c828b44e9d914d722142bcff734d487257dfc7c0e32aa0e686f9f6bf8c749aed27d98f5e95479511689536892bafdecbb1e9774b8197ded7f38ca729fafb154807964767e7f34d29ab2d91bf96d0b8dcb68453b940ffb39214a1233fb5c7975e498a1e64e1dfc5268f38103eefc934a3a07d2c589b2de5b787e5b2aa737f87de78007733273b36f34d5af5afe2fcacded5af894ee503d008a481f27cba831d31ef8e80bee903e801e8a88a679f93438e32d910dbf9d981045f716244cbee1123f1758f16c5c01d232c522adec993f0e31a8e6ec81f8200ecce487351487e2643f21f18ffe9c6db1b98521cd21fa238dcee87bb2d29fc727e98832e25a11970885def08419c24a33f1c0dabd9012cfc5a4d8766cb67ba2a3c6cbd9601d9d883b3bd06cb00f1686200742cc716ecd20a7b9b50a804f913448c5805f789b2e365b6bdf78cf520abedd511891b2f65bed96c0bedd0db2e21fb2dd0e67339b12de8fabeafbf6e2fa8bea60fb227cf2264d8bee2fb89883ad0b7a850afa87b205c9c5163100eb1d63ac75e2b1d636f89c175361310eb1d63af158eb1b7c4fbdfba9b0989007dbd5b98a3d3064743a037b2cf78f907b3c64b3d5b3f762f67c8c5f47d03df7285f617d845f719e217d5f545f383ec793642983e997d4cc83d0f23921fe8703a77ac87d9cd6224408785f7117d85f4e989b5af50f095acf5f643f74f809ad085f6e2fa90bea46242fabeafabefda446e00653a863fc57e2cecc8530ffde7a332dd7a6671c94711370f548ac9dc89a401d803b35539a84fac7bd51cf8e31fc9ac31fd39f1c10ae691d9768f84660bedd0ca6b9bb3d9de6c5c5b571f23df8bee262766adfcf64758eb03e2e0c1d63ad0d8d8bab00a29da370d7435315091ac0f05d14f96ace9e9c9bcf7bf754520487d464da9360359d65e3ec6d3e6310aa3fc9b058e465337c7f89e97d8438d1ef001d2243f055d75d7a77c78a80baf966c367f8445d77b26175d003a400748e2e534b83f25355891228772f6b93741b8191526bb29f9e7fe22cf38ac1fd9ae05d7c00f8989bcfe0f43fc6b321f635834f82e8372059ce7f758e466e6f391d9b44bee003c2643e325f00ec31f8c7f8afc63f075414975d81ea7cbb12081d69edf8fac34d79126baf9963629af4ea9bdeff1d90401daaa4d831efe29c64baf4cdcf175d9e88c00ece6a735487dc31b636f2de624190d20a190d314621082bfedb3c6698966d45c9f8c57b658632ad8ca0c19fa4b3f1619e70960103e0e04f04886281e91edc3db3b76d73d4a87870dba887b6589141f1708a95f1e84e14c4516dae18cf26c5862f1538b189046c036288a6239b6d44633c9b1626ffc0a2b42578603a1a1dbc57db962463a4222266fe229882245727f8c5a368da7c55a319e9663e3cf701f98a1c8b715e3cf1522a1581cf5a302f319ec04923c239eedbc1af5042467a99ea424433611111679eb67b9904c521fcb72184e14c41b6842308dede33c22940ecc665b5c7c2c6330e35991747ba7b7176f08719c6a4f31edbe34b0f131d1e12007239687fe34c41ca8b8e6adea7500c5707fc44eea878d59c58e81c7429fe67757946366d185f6fdac34da1dd4e994ef3e2e357f38eed3531a830f16e9f357ec011988ec59d529c1312834e3b38abee025dc7897a9b39a803dac708c2c7d79e467166d0f51ee0bcda1c1b56874837f3544083c06cb84d96f0d3f08cf533d48291cd3b9ef5384b27f59ea467a90cf7e2d03dbddb4dccf61f1d0238bc4d978ee34c73012d49638d366737a0c0d96801d33121c5b8b4239017f30219c58d3adb62ce2dd50e61c8e646adc90e4369c67807ab72bc07b7898839a6793c52c298cebaf9ae86947ef52ecc494b032da102c5c66e737648d9bd3f422745c02500e6fe2e967737c07b65419247ac60db1b756843901eacf6046715ede5b7b7c6b9bd6783903db2cca0c6de13e10c6eeb14373ddb7e90843d6a31eda3db487c7cccf54890c46433d432dbe34280ab4a8fef141c3c3e434873d4f5b37f8a41001804c448d1a0da5f1e3a58f6f01ede6149aead7cf7e9f9e9612becde520433d27067a5982ee888b03ccf0ad9c004e542eb8bcf60fdb59ee3820924208bea720336810bc7270248e7aa4f05d4cf53281e15867b966b9310724cf2a74f526793824df361d0444adf7ce1d05d17929a07ecb8b7b433f31cde64b7acf96d056f167f97184e082574ffcb28cf1283631cdd6d7370731ae257cf3467c8017e1a29d1629fe06da74b1a08a7649da7b87a01a03c7cf5a27478d386c87ab414d910e9a534ca0d1f6fcb687380a73d3d72d8707cb82dcc412c607cb7815bdd6391854ff48c8b3304782b7c382f3a6f8d37c115bf12c60a9e9bd2cdec499eb8b3c708e605187867a4199e96671445d1f3f199d3a243c44fc168857044495bbdd43a484808879eb0ad8335b87850bf76f456f688c67a6f8787427038b793995bd9c1a6f2871668e99e9e3e8166bb024ac611e92711cf7273d3a7db7a848408cf50adeecf5212355fe0b979949333a3be3747cf5a33dc0339a2965dbe353df3016141177c9e7ad4f4313f4883cae99b8bacf4994dccf59e88ccf59cc4e698fd0b9f75d607c9e664a4501aa6c7e8b1508091bb71d0d127de878cf30ade33445d6204da629511d39cce471e4a98939c57d38ad446de2be2705d94c113929ca00469cc6de33c2aecb71799c49893c00af67dcd247be87c25585915c51c1b5f265eea8ca8708d851f5c76435b5d9b5ea2bd9db5ea3209ce72332651f8f644e9bb30f6e10e3b17f161a42faf6e41e051edc25878836deda1b1521e43dbf0747b739886c9a38f29fccb6d96db0d5fb4cc48e57cad0ce5c9e6045534d33cb798d29cf44b32db14bed447a711925d4ef6d0ca3f232de5bb2796db2db516bf4f6cb2dca3e9b0c43db2cc29cb6f6d20a631490e337b7196c92c37b6b8f99921b33f8340721edc48712fd37893db847b636ec30308e2d61a458691098cf39a7b656195717f25c4fac34544e8e7a57b6abae44bcdeb1766cf6a9cdf3224d1f1cd100b1575c8b69bd62ecd9ed558e63e44077d75a3afa9a9cd889158459b51ff5514a8845b5e2c601d47ce5fc60664422d4f8f8f81221e7a1bc4448ed4ed64d35053e61a3c081da6d4f8e9dabca1243be05e2203baef333d5546e618a868f47dbc223efb77a12217de938c890d338f79165bccbe6bee5bcd14cab58d7b796f3246abc48a4511a7b3b9aaa47e2a4db7aa6e6ab8a895aebae41cfb53f4e648a4d133dea7c918289539e4cb0911d990a1093cb1e69a90a19d6c5818dd8ac6ee8f36939b13e499a7bdc76697de93d9f24df6d5121bb711db775dba333b67602fb3b73300be8f8d2ddd07231c5fe3c9e785dbb9990f2b1b7caf2d0ac1b7d34ee15d5794a80967e67ac22ea3b33ca427b2762e0cdcaec6c61b3d082ebb7683976ed4d54cf59edb863ddbe1216282d4ff3c4bf460f3f66637f50eedcc3fb33088936bb7230feeaae47ce7f8e7c5dbe15bd99ec22617e4540fc53b5db925bc5db913662fabee4a238b716bed10e7feedd169d61aa68f7b1b94b14b31e6edca529f66fb4991e1ee6e52cdf6d3732a229295d7696c34d561b8b2b79358bbd55f922fdf9ccca7585f964e4abf76f868e8d76f088a274ed04d175db70db70bb774446a3dce6a2c := by decide +kernel
lemma t9 : OK 0x92b11a 0x232c75cf38cb1d752fa97b4d8d100fb777b73539aacdb3a32ecd90b21642c8590b2174ebcd62d415880c4e61d766e0df06f837c1be0dfc5ecd3636251448cb1d7ace35a6ab362ec9becb6a0fbe93ed0da2f697ad7a00e4d2ed17a677b1f7c4d9b158db4a7a6c93cb81e2ab77b23b36a1d2e5f745145ded31c1ce6a270d5d70e25c4b89712e25c4b897d2f99f30510510339955b7a3adc39572ae55cab9572ae55cab9572adc3c5652f61aecc6f451e2c632a0da4062406240ac87010207a9e734f6d3512142850a8a3ac5ce818ae6a242850a1514758b9d315cd440e194ceba4d81ed731494b86f694e15c7c46a957d3928c932ae72d92c6e2493a7051494a73d80889e3f27c4e911c0a8f947e28948eb1d62cf010d9b61b38078628f1b32fc997ba265f132fc997c653a8921d21da9ef623a9ed307d6573e739294e1b86f2fd3e4a89c804ef924eed440e086e9322fbba99e9f537fbf1ace7a715b9361e615846e3abefa4c01f3845642776a277fd86c5573cb73d293418fecf139f8804efb9465c7997c62336a1cb39c371607c7619e9b1d2a52640d3d0f4aea76b18277677e2772dcd6356439a82b66dc37d77d77d77d77d7e294e1e7291a90b204444444408147be490b3c2c4c5166dab42b82c74b2de594ec52316438ba0c5d175c5a13e526e4182ea312142850ceacf7cf4aa5ccdcfd9e89cf3d2672fdfb1f748b67ace62a0c42850a19d5d9fecf41e6cea7bbc4ce0e566c72bcdcce6db59afdcb0b265bd9cc540e1b86e18db27770c0a9b0f423b09df0189c3a69695a7117b5cf6bda0e89712f5d536101444a94d90d622b429ad6b31ad0576c3b2752070677331a38ec38e976c3a969d8b4f7c1173ce0606789738e8c6d57dc9dea3560fb61d8b4ebcf2169cf1bbab6b3b68a8e7f2da169dca3f9bc5ba5aaed8c720334b49fddf5e99e493217b71edc451c770e3303d48f5268c67f697b3947e8c7533a67d9c2d67acfc7c7f0a98a60ee3d734709f5c7defae74fd1c004fee15ca7ff2ca219994a3e5c39ccc5667ba438ec9149566b3e43727a393e9d4736243a2ba7d1a747959bf058e4011017d853fdc9c3b340e1d902f8fbcd0ac9c1f2ca045833078be59458c627e767e3854ecfdc31e41a2df6fe8cfd8593858c67828a6933a8929629ae2c8df67a4a5c0ec4fb6be9f9679431b5dabd05f8b13f15bd0adffab1437bbf8b830c7cb2cf1267a59e9e384e7eff2d9c52c1f2f08a5899e478fcb8f96cd8af0987cb6f979f2dbe5e7cb8f96ef96df2f21da5fe8ae545a29176dfbb7fc76df42db7d300a55515c1d4f16b8e9bb1def96f856ef766765bdc4f17e5c0db4fbf79ca33f427c8b059a73e1cdcef37eee4c045b47865bdb10f2c79c297b8e61b5c91ac74b7849421985f8c8a1c7df8da98c1a9a2e610b3a63167c47f7fbbb08b76b0ae0a81cf180bf104a442245f8763385704eafbbebf6d63b3a005f85d4beec5c2c917ca903731b92cab7441ecf17423de99c63d3f1f086d94fb3e65334f1ccc7c1c027838efd04c4afb170e1a51ad192b116b3a4f6726b1053d69c21c86dd24894a43383496f5058d428bcc622bcfdf4d2e56907234d8226618f482522fa5bd7cb3c72b7a388f1ca1e86c4f3449a093cf970d63162ce62c87338b881020791f4ef38b478ea89b210a142f908f72411d55af6cab2b9d5132142867efacca899c3e9e9c8770ded297b7b5242a95653d9dcd210129f1a5eff87073f7643e65f0e0ac29ecf4d89643dc1d38ad0d836b0c614e7c99e7c697bfe31c450674e04350ecce1a6327374f8ba7c4cbe31c94d90ec8f62ecaae7b86cc0e5afb36bc562739ce4273047a720574d33f6648f6e0dbc6721c634f1591fc783fc707fae0feee0ff0eb12090ca9999d39e8538a3458ad759caea840bdfb2df5443ce32de80d86cd182432c2c8e121963e5c36ca90e07ff53f3da59dab19e18a09307d04f16999d9e58606d9664c64d8d3a8b21d121af756f9e9a6ae35eb17662b4c2ba077ca06e2913d982222b4f487a6a736daf493287f50ed3eeba688b55a1be3c926d0d43f26cc7ad571531d943c2327984ccfe214544239479413a7c7ea4375128a8a1ac11bac581d19ddaab45f85e6692f67b8299bdbcf6bedf29d5f91c929c2fcdf6f4ebcb02ebe1c20085a470a35cc92b8994545450d61e750e1b6ed4d4a2a2e4509cb98ac4fb809ea35621c8b3451626c91f686b34fdc79be5c162549cf8278e900fba1f7454436f8d67387d2e0fd2e6bb7ca1f14e08c0ee661170c21f4e70fb2f6bb3a8b33e2088d3d389c43dce00aac5618f956f1307fbd8bb0290a49dfb3ecd1f3513bb289148e7facabb7fe1d1c3a277713bd37fbe86bb2df8ac49e5bc1b2de0ec970f34c7a371c11ab225bb3e729aa430a7c87856ef2478734090f08a519c0beee9735db58f29c066c453979621f7d63dcbafd6a87e0e50fc139ee50fe59f702eb8896f87962517c0ffc607edbe88cf1e7025bbbf24cd21c8636ec9d0486d4a1f139e78286e66c57939b91274d96fff7f2df53850adb2de98454c670ae215b3e5d8f1025b93e5d47a863eb3024b7c2a22969696d7086d90db22487ca60414d721a496f1b6e44d8ccfe0a4a4a58ae6277627766691b721a43b621463714364b7850d989d90e6a2c := by decide +kernel
lemma t10 : OK 0x9a0da 0x3a2f775bd497bbadec4bd25ed363440ceee08dcd4e6a0ac0b8baee85405c05c05c05c05c05c05c4ae2dab95b90292018b1ccc6f6f42b4efd3bf0cfb9264a2c89775bd08ec58c69a82a11a43d223cab45f9eaeb9658b3db73d9e864937375e59f668bb189cd4581e8fbdce1e8fa52f8f762d6340d4e6aff7058ba1effa82d05a0b41682d05a0b17505a13a4c82d6815900c48e66378fbfefebff5ffaffd7b1be3da646447b4a24336243d1f791cc69abfd8f6f8fd4a3ca87201919a9ed2b0a94ecbcc8399dcf918a3dfa3839c8d4521f096ee87a0edc5dc5dc5dc5f65d87f2c3e94140d88e66f47d07676f3b79dbcede0ed7da62625f6ab1008102040817e6d9ff1f9a6d34028d5849032f91911978c7f8007751704723dee6ac07723f6d136bcb6314a7b1e7f28acf97553ab0fa341831ed3dd9370227b46834cd7dc462e49a961f5a7446b5eb5a4fad6667d515a9ed7fe801f11c0f6fee6c8a4735057fd0760ecf5cf5d0c869150f6ca8322c4717102040a1974b3d4d147cc05b121885d9191fc744f095e40f0cf4b395b98b20c18306d9f6cf18780fcd60f6947b98a81a48df967936a434bdbab728328e2bdbc47c7f3dc471027cf5cecf481f99ee7a04f7fdce0cf71251fcf711b1e248a101db19b72b207b67ad9eb398b11ccc6f9191935ede41ca2c83060f43e1a544c0ef721384c6f439e2b6d72ba9e7071edd14d135334ae874c471715a7e4d35473b53aeb939be6073fccf69f6411f179ed57e482733f22119b234ce3de4522df7add709158b37ecc919191bcb783d35488a3c89d568bc45b5324f74922a1df31c74e2b13bf327b037f598f2abcb0311ea9acded94ce49a61ff6f84584a7c4898b8baebae78e9164db3ef4d5c4f9254c47b7ccfd9ce6a2c4 := by decide +kernel
lemma t11 : OK 0x812311a 0x392ea5f4b89789782e318e596032e09001af35f6b07786b82e318e9f42f582403cf3cf1c39160923379f0e1c2d1b4706b3347576b46d553c0f9fed8fdb5351268e8e17c9c79386aecf6579f69815b54d49f636a4c6a2b7f013fef4515fd51038a93c1a85b1c22403531b93666d7dec6e0b8c63903020c1201e79e647cad848c617a3a3870b0bc2c1f1b66550902e0fea8eb605c8c7e634aa29d01c9070b43e1e7c1afe4669540d0f1b5c68d02435ed0b97624ca676b5cbb103931b2d98a7025409858e685e4f23fa9185b0bce7a41c4c0a7312611070670ec2834b48e6a9d31d8751431a5a47354e98ec51431dcefee761101dc02df1c8c1e173270c572151a4018ff137382498b15cec211a0cf0c9c0a9d1f2473b9214d93c9f0f307ad4887d2395d3ca9dce9e6a129dcbb1203c228c030bb1d0747799d211dc48371d0659fa42b61c5b9d80ad79dc3ca131240358d8bcf3deec5de5eee969d3d544c9146fc3870e8b73f0a6d514aed4a264d1d192b3de04d8a29c93309cd9b851bf69a11bd69a713093e7f632a4b700ea67c1a88adfc38e6bf8351b63844800e7747d1bff43f26893f2264bfee7152fc11c89d3a3e10f379cd8e363844360d2b68e2b6909034f474499ffb87bb6c74c3f7e27468da9ab4599f8e8d4ba96f7e41c552ea5c17ce2084ec6a9a93660d09458379d07e9064098428307f54a17f0464a728bf454d45359cd6a12c3ada812c505a1f7987389336f3ed529959b9346554525179e3a5b4b6f5e592dd6c74cc96ff7e7f53a69b0bbdaabf12210778c1446a2d1d13ce14c982932731229a0912ffd1c89d044d538894b47b9d1e11a3a2fcfc19b8fd8314494379fc33e7954761379df34d30fdb6c6d4d4acf949d3cf20c48e120d2cf94a29362547a8fd1c589bf2456f7e698392d96c65448e452ff6380e70e7c97e1cee043c7c4b70e028120d4426d534b644e21ec3d87b93409af2ecd8e11019c03e1e9a14a47dad366e45ff7896d22d9925b802cc5b1c0240351297fd36dda9632fd0fc1c7d313a58cb98a38c221b47be44ff6164f596b2f19d1e722cb0597fcfe625e41815f8c8067374dcd7daef598a38c245abbd738f83f74473681e7d4a7b719e079e39bee0faaf21181531fbcbf1f7f73ccc24fccfee39ea914f51bbcf7a0f835311cdbc7af613e39904261ed8e275f28b1894e9f728f8c4e950bcfb1bcc5b1d32f3ee5ea9d7cca6a737b3d9fdfecc731a31c7ddfef1313b20cf71845a7ea7c1fbaa7954d11b9fc6448bc3c329a0dd9ecfea2e733ffaf12f5d627654bf913030e9f769a52113fdc5ca037f0a5fc8db1474eb874d21d3c6053d449a17eff5ddbffd75964ff5d663462cfffdc17d5a3644a77eb92febcfd71faf12cdcc5d1e8fda3bf5d6c698d1a13d07b0f7a2fe07b2aa92607d3d8120efd7898831bd042083a084e87f7cf2b0d6033934208793c89477275eca0da781da1f878e4143f43fa718ccdcceb94b151d764ebd66553e62c8ee090cd0fe2cda4727e4dc60f03f607ed212179da41c6a5c4363a627d4d0779de6bfdb7ebccab72599ef3a8fdb38e641fb6a1b74639e524b6d4ebc687ed9b1c403503569afec9b20ff5fc6ca6219b20df1a214ddb00221b929c1f141024b7f884dc66353e200dde16138531045eb5c31822e04f0e5a614fc890f9f403db2891ce95930336f145a762df00ee48e8e576ca43dd01e29598a221b11d96672652352964ea44b3094bfd9bb46138531235432288062c9fa2811220e1c8e5a1ff8d3107322e46ba440dd9070826ec83838a529f1c628d3de873199a2b2c7248f999e4e17981375498b2d528c5e618b8448b1764e018723991fd83f7420cb10728681c4d877db848463144f35a3199a376f4998b2cc467a4e82612d1e1341ca2f50616cade9ecacb315fa0fda7d399596640b816c2cb54c8016c2c59a03985c8e161d916b4ab2d7c86d0693547007391385dad21b749b839fb881392995b2bb1664d1ccae1315fd0f758b2b1699c2ff8b8580be16bccb385d154d5db0aec1204f60483995e26241c7bc108c179476a7bab41c220e33fe7f092338cc2580cfd1e10404dc8fe7fcf825b63515ee0457bb5ee08afe87838b52adcc412c9175f7f2a0788bd7132781cd6f0f1c8c43cec8c43e846139d83ce61af7d0929592398b23728c9f918b2cce17c2f54f85ba385b80c5c2f36cb9de4ff243dc62e1399504e035be024930bd96ba3d1e1851ade0cad212309fb418306b52cb17962f31b38cfbce9340c71adec62f320a0a1434508e7639d888362d95b6609a696d2a570d6f63171180c40d636270e1304584898fc49c4b34fc552baa7dc0e8f033d2188fd8bcc8b0e9ce67238f254c4512274adb5fe51eb19a33ef63e664988fdf1d4ae111e9f8831aa6926766f98a3cce821d8e714b1c62324a69eeda191c8467eed96614d9bddb482984524b696e0b4d8cfd38d884fb6b89e54576e69fc000739ba5ed8b4e3556af52baab122b1ccd34f1eb1d10e5bdbae44f2abf6e57aab273af3afe2d9b95eaa2f3986289a6da3fa9fc43e4d7f06645c0f8acfc93166cd60fc3a7aabce61e3da3f4dc747bbd9f84b07bdbaef333d5579cc7bba27c3fc3ba2145ea2f0e7517a8bf4dbb61900e721267fac890933bb48bf5b4ddb2c69bb78ce8f54c53792ccbe6d2c6c8d5789143ae8ffcd307adab411ccd4c90929e0d148aedbe66a2754c56ddbecd7eb222b799fed6a995dd3d24a45f8d9a75fcc6b7293cd5371335bb5babddd76f1aede622214262dede8af6e0d1c6fc6ff8fc6e111f8f5e8fe778313e49890b87f94d1114fdbe48bf1db19d3507b317e8fc41b67f2fb3203c6352bc57a75d4ad2399f1c9ef6f8509f2df22199e556bd8f316e66a744da7b76838f6ed4d44cd5998bfe7f2de30a6330b53f2f1cc96269c886c8fb37bdea9a743f64787b7c6b7b36dbc22fb52dd47f36fd9edc99edc88c6333467d439896d1d2fc94d52122d1dce1aae2d43fed244b653484a88fdcebe1aaa57848969f33b2f6f12d4cccce21b5bf4c8b453ae7b78609227b7844d1e37feb7080cddc4e886cdbba6ddcf6e1111a8f006a2c := by decide +kernel
lemma t12 : OK 0x812b11a 0xf4bed73cfbcfd2fb58f38f38f38f38c6bcecbcf48e4735403533ac2c85c85c85c85c85c85c85e088c08c3b11d88e80437d1bfb599b03781bc0de06f18c8df446f24723a8a034d517a8bc39db9ffad8d6e9a208517a67fb0e97dac63c87b143d3519b2176933654d28cf26977b975a14ec0e51635179f4a6b056af989cc31f53fadc720e718c63ad781db4d3f609b1d335d394e53fe07ad3529c8e91fb6a18c863e379d503470c7b1f9ae2ad8e88b1f43c383510c631888c70e3f60d0318c618e318398201a895db77a584b84b84b84b84b84bd4818718475123b20155dabed6aaeaaeaaeaaeaaeaaf52061c611cc48ec80b17cf9e79e9d69db553b435a9dd53ba6557fba6188a930e79a9db51235428a8a1428609ebb6a917faee9a359d41f3787da89cd4a2a28508c60cfb0c7504c636a36670f4f98fdb5139a89d9494d03b94d0427750f7787c2075f062929327a8eea64f20838e3c6f77ec804763c4e382389dddbf9c276d488e14e57690bdc9ebbf35df8d64d81e6a1c79cbf399353f3894da61b8adbffed45b9c0ff303f0d77e403badf93b327b3c14e1ec1ee628d4ce27745f907d4d76a739c7b979f474ea6ef784b81fc03b0ddee2ec6307b34e3e60978a3e45a0773aedb27d7ddcf1f7cd00f74733e62aa27640f7184dcd613bdcd07f9445af6f333ba908a54ec8d4c270ad77e51bf0f107479bf79459db3bbb691e2755b3a22cebfb4ca8a95fc38b238c035640356fafe99b2777af7af7af7af7af7afccfadc75b0abf711d48e2c8079e79e79e87b86a2385451675ac42bb67ece17854f7d18c2670c5590962c83616c2d85d8be7585e0726b016a616805ce93b2185a3128a8a142a0ffce4cff6421c29614a8728ee1bb5c6386390d76c9b97cf1b2588099933d12c1a706790fdcb13f9ff9ff3ae681cf283bfafa82be365a65c60576008a2bb30656da398710a8b98f8189764b019ecac59f42cfa9a82ccad3239f65075c9f7db0829cc58a2a2850ab37d850c2e15c042e42fa6e4d6a70e799ae3c7938e2c349accf0c6c3663360210706664e11269f3d851f26d1e5a011598f326327217947d33340c7f9d47c70e93580959d1547cd2a7c0f03a15986a66f0de37864ba7e3786566039c9891883098cd8829cc44ec9df5bb27e4bbc7113ba69692a7953ed1fa771629ee0722dd51fc106ec4d3cb3c918ae17008e66969697e7a53c12725ac83f4c00333ce664e68710f3f044b39fb84e604380473efc78457c49fbb4509bb45e1fbbd10af80e057c6c57207701c057c67162ac9667ee4b2a7b1f8c7e3bb317ae4b164967e7b5929e0d49699a329b85acf9fbb495159e0cfc331a9da816cc9c2a02acfa82af7ec7c15e030c3815cb299937172deb2df250a95bbdff20e296057c2296a6791c2eaf70572702bc02b902bc02bb02b802b937e415d815e015da006decb9e2fc83043a8b56a539f476b7b75ad2e22cc87cad579f4d3ac522ca7ba41eb0f6283fa3f0fa3b58576c4261afe3b78e4e5cc58f60bb615db0089e47adc37d1e1a82def9f8ed85fec8fd14929e98458fc471e58f3858f7b47e47e5faa7e6153de79fda7803e3f47f21df9f1ddc2e0ab725b98c82ff229151d117c17fc88bd608bd13d489450715be6819a04f77e170aef77880e1618e7d9e21046833f035a28f3f5986f99393a8b720a4a84e9d8896c2c57e8a52528529d953633159a50d3fdb18f4f5672f7cb1695870d65be28d6f4c2c6d6309ac5e6fec7e271adeba49a25b099c63ea470b1ed6f405782e5bd06417180b41545b54eaa9902bb438b38c031640358d8bcf3d4ef5de54eeb09ebb3544d90850a17cebbdc96bba22ddb2acae7544c850a142ecfecd116a899c4efa7a719f8cf5c7d9d931d8f138e08ea4e7ecc8ddec8f70878421be70439110e02d1f44f300c3835687610c8432a1b591ec21d15db0d6ec8f810e04380a2c80d34dd2f50d22d355fb5abe66a9b12e17bc8aebb5ca1ee57add724db78d45fb3145aeb4348b4d4eefad4a59b39c6b4469513e7d1ad3b436b1f4610e843a622d2b9cc1dbb3db922d31dbb391f394eda9a9f717a9f95148d2351ec4ecb08784da188680e21c333c21a03d3086556368ec544fa29c43810c8b32d8c8517d8bfd7848320eeda132c820d30d68b17eb18773e62626564cda48bfdffbff7069115c3dbcb390bd6976daedfeab0c8aedb5353945448baeec5a6ae6bb75e1f0bb74d522531a6656cacc5dd26358eb27889ab6bb6a6a51267f88b853494e5ac5a0d0d0e44f345af5c277eb697a8b7680468e66af4feaf53127b19d3af84005f3ae4ebb788efd862c562ec5cf397be38c6009399a72cad95a1bb49c630d6e4ebb6543695dbb16f7e10cc5c17353e4610e9c21d332b9cfe31dc90beb1b0b3e4a73dbb57ebc38449939c58420ddbcc6a251d7684c479e15db275db22c5343145448a31818d7f73087421d3643f6ba0770f3947dc45947e949c6b08cd3ab38636a6a51917511b4c1e8cea2e3dd1dc280137c70188ebc8ee1abcf8dd38b5186c31649b258736180adac67c4dfc8613e51e1134508ec245907e13e1ce62c47a2883ae3e6bccdd128f80c0c7ddccc89f99983e0211ddafd1dcc5cf71e64cd04f21e944d991719ab3e1ef421939d596ed421be10e1eed50ae421d365b821547d91986318fa9fe7e3a3096c799d3a70ee6c44eba399c431d0c74545d6fada8a8fe39139a3adfb3635c63ad823007b51527f95262a4ff01ca6c5ac0c4ed39f6715e15e4d3d601de30aebcf83b5df8d2d94958ae56e3d90ef38d1f80ea7875e682f98886219898b466a70874d96e0c4efad88704e7300ec395b92cb7eb621ca3c1d81fe5607f8de4d872d445c574217dda14f54cf03dfa61a15fa5f555eef4ad29a99c18f230aee74135e7dcbcfbdba65bc335db81fb153ac0775b7b91f2de01d81fe33e71c5a9a843f27887846efd77a179c21e03843c2297d96fecec1d20c26a142687ade15c5e374e061ade840af0d96fdcc15d8b01c53920f057c6229c526c53aeb6cebb818d03779b396be4df8ed0a0fa2a83f8ae84a7d3c8e6a7c75b8f7747a791def7314c234b5749b397414693581e9fe6e9c838ae735a01c844331866c0e0576c3cb1e70b41f85bb2dc1f1334e443fc7be7748365b83213dcfa3d342bbc21fbde819d96e534c28ddfd6d1d2eb78c218870560d77a2389370878c4e10f043a2a2b87feb87b08702193c96e47f6313db97ddde8761665bfe901e787220a49da1a21c2016037fa6696b7267d6d043c89290870059884380c806a2c := by decide +kernel
lemma t13 : OK 0x81a0da 0xa8beddb576edabae7ae7ae7ae7ae7ae7a2ce689c490e6a6a7f585dbafeff3ff3ff3ff3ff3ff3ff3ff3ff3ff394e12dc953a921d490e62c6a37dab7f4f5e7af3d7d13b2bc448bb79aef28b145f62f79ca595d1530bb17faca86994d3495165bb6af5df43dbf5a6a7f4722cf2a2ddbc51621b59bedb0eedf8bad443a026c162d19b3d8d6ed94943b57eb6c09d52c59586d576caede35db76f0a8b5d914b31a8b2a5e6bde7a979adb9db9db9db9f79da34c8c868d1a91aa4de0b61752e4dc0b81702e05c0b81702e05c0b816c2f85f0810a604526db1d9c589149a53ab21d590e62406a37e6b936faf7d7bebdf5f46f68d32321a34a243374da979ada368d29d9b35bdc0f0cd1b346d4d526da6a5c1c2d1d4ba9762f85ea5f83dc499152ea5d8be1746685fc093229b21d7cea4dc0be0e199699152690d90e75f3acd7f6a536c7487313a7980bfb1fc8be64d26e79ac3c3af9b133479af090bef5c8268c9a32a68e4a4d1d34744d1b470f71c7f0b90d1a8be41ee517c83dd25c86a68e99a3a629ae7d96517fdb5af0e517913ad7c749722a9b99346d4d1934639092cd6c86c3a3d29a4347444d44d1b46d1b46d1e8e421a4e712346d1f4c9b0c4008d456ed4bd57eabf55faafd57917450a28a312d5e6b877db7edbf6dfb6f877bd74c4c57aeab11e79e79e79e5a68f9c9a68d45891bcf23236cca5fb793d513c6ac83060b46d1d03d99a3aed5a36acb781e3fdb346d4d450ee34f0eed0f8bf6990efd8fc5fbc46b598a7b2a4ed45c93521adafd788ffd709b9dcfebcda746839dfaf11adde7527ffdef3a53c1826a26fd75fae9b79d95be657135092a63f41749335a7026b39389d8273fdb543b94d4953a8ff69106bfda643b94be31967d554944703e55fa50487ebcfd788d5880d4fec9b877877af7d7bd0b5ba4545db220c8b12c6c5e79e04797488a81aa6243130b830609336b71b0a45592323060fe3617858385ed72b1205e1d13ca563d84f28dbfec0a4f0547b97607214182e4f906a1e04c29b2160283e4d49a648ee4f281c53ca03a4551eca8f6b97602a48fc714ee2049f8e449bc9d85c683a33c19bd90bf1a63a053989a4ad967936a434ddb22e1065036ddbc4e87657961e258b12b2b6b1785048b14ff954feca9fd153f82a7f6071c732bc48c57b5a34f0eb165e4e92299c2e5ac896b05e02bcf85a262f36e174e82cd6a1ccaf20c53b995e104858bc469b0ffc9a1f38017c25da52c8f9ea69048a910d6e14b58bc2fcdf9c5018b101a8df232326ddbc839459060c1e87c34a89a1df72138546f439e2b6d32ba9e7072edd14d131334ae874c48e7f67fb345ac7b31d1f8cffb5debc9376b448f21cb60df5da4c563baf5ab35db5579cbca6219b224ce4a4436feba2b35b8d25aafd992323fbfd8dbfb5874cd0f7ae4a91a2d76da9aa4785e0f0bc8d8be17d26840921cd239234e20e6db177696261a6670d6f54ff20e094affaa6e7125ebe8791c4d18f37b63b8cde572e08c404c838987b671e4ccdf066f464be666f462cd64499851e44ea4529d95f63a5db6831576cabf5feb8274fd709fae0a51a3abf74576c8d799a47f24335135bb5bc8c89932273215a56ddbbb762d1d4830d61d328e5db76dbf5e532b65784ffa51995b13a448b38272edb5355dbb1738e576ea459aedd8761d9366665776c75a6b16554f9fd7faec3f71a96472233a7eb9c74891c2966bb784553e39c4e8529894f22976f2c3c4c406a2c4 := by decide +kernel
lemma t14 : OK 0x8909a 0xf0bc45e6699b2afbf7c258abbf387790ed1a9a80d84b03656fd7bff8a43130abf1bcade68684acf75f75e459a46a8273451a8b131245eaeaab57555f8bfc5fe2ff17f8bc8d9cd13881cd4d502eceabafcefcefcefcefcefcefcefcefcefcf84a70a7292901d480e2c8b36cd557be8ebfb1da49a895d5574eea1ed5f7a6adf69da2baed72a427e76e76ec8ecda1bbdeaa899e445c651826c8a2c957dfbfdcf3cf92c35bf3f769eee1a921ab05b3a82e82e82e82e82f46c8a606039235df43786b637c6ff769eee28920698d3396fae9ee45a6a60da5832b34a5318a65de552fcada15b86a2f768cfdda127bb51f7705090d452afbf7dcd734dde7bb37b5d3127da1377853868b24a45830ffdd76dd7ac487e634df9b633f3066fceb29a9aa6ffe69cd3c16cecba18fa6a3c2440b92ba03978b6fd912ecbbe2fe1e22115f2bbddd21128bf8b95cb31898e9cd39a72b656d0c448a26e6ab72441cee2fcade6473c7395bcc1a6e8f44d0d11c5fc73c739e5239f1029d110a1a2f4d3e71a8f385124595a5a1e87e2d9b7355b9227c7cc3b7f874886a2c48 := by decide +kernel
lemma r0 : Rejects 2 3 (initial 2 3) := (fork 0 (fork 1 (fork 2 (fork 3 (fork 4 (leaf t1) (leaf t2)) (fork 4 (fork 5 (fork 6 (leaf t3) (leaf t4)) (leaf t5)) (leaf t6))) (leaf t7)) (fork 2 (fork 3 (leaf t8) (leaf t9)) (leaf t10))) (fork 1 (fork 2 (fork 3 (leaf t11) (leaf t12)) (leaf t13)) (leaf t14)))
end Dimer.Order23

namespace Dimer

theorem eleven : Eleven := by
  intro a b t φ hs cap
  have ha := hs.1
  have hb := hs.2.1
  have cases : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Order00.r0 grid_valid grid_sym hs cap (meets_initial grid_sym hs)
  · exact Order01.r0 grid_valid grid_sym hs cap (meets_initial grid_sym hs)
  · exact Order02.r0 grid_valid grid_sym hs cap (meets_initial grid_sym hs)
  · exact Order03.r0 grid_valid grid_sym hs cap (meets_initial grid_sym hs)
  · exact Order04.r0 grid_valid grid_sym hs cap (meets_initial grid_sym hs)
  · exact Order11.r0 grid_valid grid_sym hs cap (meets_initial grid_sym hs)
  · exact Order12.r0 grid_valid grid_sym hs cap (meets_initial grid_sym hs)
  · exact Order13.r0 grid_valid grid_sym hs cap (meets_initial grid_sym hs)
  · exact Order22.r0 grid_valid grid_sym hs cap (meets_initial grid_sym hs)
  · exact Order23.r0 grid_valid grid_sym hs cap (meets_initial grid_sym hs)
end Dimer

theorem OMA.solution : OMA.R_touching_close_packed_atoms_share_four_neighbours_R1.H4 :=
  Dimer.geometry (Dimer.reduce (Dimer.shell_extremes Dimer.eleven) Dimer.seven)
