-- Credit: @longvvy
import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2

/-
# A sharp local inverse theorem for plane interpolation

Suppose that one point of a finite plane set cannot be separated from
the others in degree less than m. If the sample has size at most
`(m+2)^2 / 4`, there are integers `1 ≤ d ≤ e ≤ (m+2)/2` such that

* the sample has at least `e(m+2-e)` points, and
* an irreducible curve of degree d through the specified point contains
  at least `d(m+2-e)` sample points.

This is over any field. Start with a minimal obstruction to separation.
Two disjoint subsets can each determine all polynomial values, at two
complementary degrees. On an irreducible component, a vanishing equation
of small degree independent of the component equation would give too
few points by Bézout. Cutting out the other components reduces the
tested degree and the degree of a least equation by the same amount.
-/

namespace Green68Interpolation

open Finset MvPolynomial Module
open OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2
open scoped Classical

abbrev Plane (K : Type*) := Fin 2 → K
abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 2) K

variable {K : Type*} [Field K]

def Vanishes (A : Finset (Plane K)) (P : Poly K) : Prop := ∀ x ∈ A, eval x P = 0

def Hard (A : Finset (Plane K)) (a : Plane K) (m : ℕ) : Prop :=
  ∀ P : Poly K, P.totalDegree < m →
    (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0

def Determines (A B : Finset (Plane K)) (u : ℕ) : Prop :=
  ∀ P : Poly K, P.totalDegree < u → Vanishes B P → Vanishes A P

def Least (A : Finset (Plane K)) (F : Poly K) : Prop :=
  F ≠ 0 ∧ Vanishes A F ∧ ∀ P : Poly K, P ≠ 0 → Vanishes A P → F.totalDegree ≤ P.totalDegree

variable {A S T : Finset (Plane K)} {a : Plane K} {m u v : ℕ}

/-- In a minimal obstruction every point is hard. -/
lemma minimal_obstruction (ha : a ∈ A) (hard : Hard A a m) :
    ∃ S ⊆ A, a ∈ S ∧ ∀ b ∈ S, Hard S b m := by
  obtain ⟨S, sub, h⟩ := exists_minimal_le_of_wellFoundedLT
    (fun S ↦ a ∈ S ∧ Hard S a m) A ⟨ha, hard⟩
  obtain ⟨has, hs⟩ := h.1
  refine ⟨S, sub, has, ?_⟩
  intro b hb
  by_cases eq : b = a
  · exact eq.symm ▸ hs
  have easy := h.not_prop_of_lt (erase_ssubset hb)
  simp only [mem_erase, has, and_true, Hard] at easy
  push Not at easy
  obtain ⟨Q, hq, hqz, hqa⟩ := easy (Ne.symm eq)
  intro P hp hpz
  by_contra hpb
  let R := eval b P • Q - eval b Q • P
  have hr : R.totalDegree < m :=
    (totalDegree_sub _ _).trans_lt (max_lt ((totalDegree_smul_le _ _).trans_lt hq)
      ((totalDegree_smul_le _ _).trans_lt hp))
  have zero := hs R hr (by
    intro x hx hxa
    by_cases h : x = b
    · simp [R, smul_eval, h, mul_comm]
    · simp [R, smul_eval, hpz x hx h, hqz x ⟨h, hx⟩ hxa])
  simp [R, smul_eval, hpz a has (Ne.symm eq), hpb, hqa] at zero

/-- A minimal determining set leaves a determining complement at the other degree. -/
lemma disjoint_samples (hard : ∀ x ∈ S, Hard S x m) (sum : u + v ≤ m + 1) :
    ∃ T ⊆ S, Determines S T u ∧ Determines S (S \ T) v := by
  obtain ⟨T, sub, h⟩ := exists_minimal_le_of_wellFoundedLT
    (fun T ↦ Determines S T u) S (fun _ _ h ↦ h)
  refine ⟨T, sub, h.1, ?_⟩
  intro P hp hz x hx
  by_cases hxt : x ∈ T
  · have fail := h.not_prop_of_lt (erase_ssubset hxt)
    unfold Determines at fail
    push Not at fail
    obtain ⟨Q, hq, hqz, hqn⟩ := fail
    have ne : eval x Q ≠ 0 := by
      have := h.1 Q hq
      unfold Vanishes at *
      grind
    have hv := hard x hx (P * Q) ((totalDegree_mul _ _).trans_lt (by omega)) (by
      intro y hy hyx
      rw [eval_mul, mul_eq_zero]
      unfold Vanishes at hz hqz
      grind)
    simpa [ne] using hv
  · exact hz x (mem_sdiff.mpr ⟨hx, hxt⟩)

/-- Below degree u every equation on the set is a multiple of F. -/
def Principal (S : Finset (Plane K)) (F : Poly K) (u : ℕ) : Prop :=
  ∀ P : Poly K, P.totalDegree < u → Vanishes S P → F ∣ P

/-- Bound the rank by subtracting the dimension of multiples of F.
Allow any d up to the degree of F, so this also handles the full-rank case. -/
lemma sample_size {F : Poly K} (hn : F ≠ 0) (det : Determines S T u)
    (div : Principal S F u) {d : ℕ} (le : d ≤ F.totalDegree) :
    d * (2*u+1) ≤ 2 * #T + d*d := by
  rcases u with _ | n
  · simp
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) d]
  let V (j : ℕ) := restrictTotalDegree (Fin 2) K j
  let E : V n →ₗ[K] (T → K) := LinearMap.pi fun z ↦
    (aeval (z : Fin 2 → K)).toLinearMap.comp (V n).subtype
  have fac (P : LinearMap.ker E) : F ∣ P.1.1 := by
    have hd := Nat.lt_succ_of_le ((mem_restrictTotalDegree ..).mp P.1.2)
    exact div _ hd (det _ hd fun x hx ↦ congrFun (LinearMap.mem_ker.mp P.2) ⟨x, hx⟩)
  have rank := LinearMap.finrank_range_add_finrank_ker E
  have upper := Submodule.finrank_le (LinearMap.range E)
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at upper
  have dim := plane_dimension K n
  dsimp only [V] at rank
  by_cases small : n < d
  · have hk : LinearMap.ker E = ⊥ := by
      refine eq_bot_iff.mpr fun P hp ↦ show P = 0 from Subtype.ext ?_
      by_contra ne
      exact (small.trans_le le).not_ge ((totalDegree_le_of_dvd_of_isDomain (fac ⟨P,hp⟩) ne).trans
        ((mem_restrictTotalDegree ..).mp P.2))
    rw [hk, finrank_bot] at rank
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ d from small)
    nlinarith only [upper, rank, dim, Nat.zero_le j, Nat.zero_le (j*j)]
  let π := (V n).subtype.comp (LinearMap.ker E).subtype
  let J := (LinearMap.mulLeft K F).comp (V (n-d)).subtype
  have sub : LinearMap.range π ≤ LinearMap.range J := by
    rintro _ ⟨P, rfl⟩
    obtain ⟨H, hH⟩ := fac P
    refine ⟨⟨H, (mem_restrictTotalDegree ..).mpr ?_⟩, hH.symm⟩
    by_cases h : H = 0
    · simp [h]
    have hd := (mem_restrictTotalDegree ..).mp P.1.2
    rw [hH, totalDegree_mul_of_isDomain hn h] at hd
    omega
  have inj : Function.Injective π := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have bound := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le J)
  rw [LinearMap.finrank_range_of_inj inj] at bound
  dsimp only [V] at bound
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
  rw [Nat.add_sub_cancel_left] at bound
  nlinarith only [rank, upper, bound, plane_dimension K j, dim]

/-- The smaller root of the quadratic bound is the relevant one. -/
lemma least_degree {F : Poly K} (h : Least S F) (hard : ∀ x ∈ S, Hard S x m)
    (pos : 0 < m) (small : 4*#S ≤ (m+2)^2) :
    2 * F.totalDegree ≤ m + 2 := by
  by_contra! big
  let u := (m+2)/2 + 1
  let v := m+1-u
  have sum : u+v = m+1 := by omega
  obtain ⟨T, sub, hu, hv⟩ := disjoint_samples (u := u) (v := v) hard sum.le
  have lower {T : Finset (Plane K)} {w : ℕ} (det : Determines S T w)
      (hw : w ≤ F.totalDegree) : w*(w+1) ≤ 2*#T := by
    have := sample_size h.1 det (fun P hp hz ↦ by
      by_cases ne : P = 0
      · simp [ne]
      exact (hp.not_ge (hw.trans (h.2.2 P ne hz))).elim) hw
    nlinarith
  have a := lower hu (by omega)
  have b := lower hv (by omega)
  have size := card_sdiff_add_card_eq_card sub
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show v+2 ≤ u by omega)
  rw [show m+2=u+v+1 by omega, hj] at small
  rw [hj] at a
  nlinarith

/-- Add the two dimension estimates when all the equations up to the relevant
degrees are multiples of the same polynomial. -/
lemma double_count {F : Poly K} (hn : F ≠ 0) (hard : ∀ x ∈ S, Hard S x m)
    (hsum : u + v ≤ m + 1)
    (le : u ≤ v) (hv : Principal S F v) :
    F.totalDegree * (u+v+1) ≤ #S + F.totalDegree * F.totalDegree := by
  obtain ⟨T, sub, du, dv⟩ := disjoint_samples hard hsum
  have a := sample_size hn du (fun P hp ↦ hv P (hp.trans_le le)) le_rfl
  have b := sample_size hn dv hv le_rfl
  have hc := card_sdiff_add_card_eq_card sub
  nlinarith

lemma degree_pos {P : Poly K} (hne : P ≠ 0) (hu : ¬ IsUnit P) : 0 < P.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro h
  rw [totalDegree_eq_zero_iff_eq_C.mp h] at hne hu
  exact hu ((isUnit_iff_ne_zero.mpr fun z ↦ hne (by rw [z, map_zero])).map C)

/-- The first nonmultiple of degree at most half the tested order would
force more common zeros than Bézout allows. -/
lemma prime_bound {F : Poly K} (hm : Least S F) (hir : Irreducible F)
    (hard : ∀ x ∈ S, Hard S x m) :
    F.totalDegree * (m+2) ≤ #S + F.totalDegree * F.totalDegree := by
  have all (P : Poly K) (hz : Vanishes S P) (hq : 2*P.totalDegree ≤ m+1) : F ∣ P := by
    induction P using (measure (totalDegree (σ := Fin 2) (R := K))).wf.induction with
    | h P ih =>
      by_contra ndvd
      have le := hm.2.2 P (by rintro rfl; simp at ndvd) hz
      have smaller : Principal S F P.totalDegree :=
        fun Q hQ hv ↦ ih Q hQ hv (by omega)
      have := double_count hm.1 hard (show P.totalDegree+P.totalDegree ≤ m+1 by omega) le_rfl smaller
      have := plane_bezout F P hir.prime ndvd S hm.2.1 hz
      have := degree_pos hm.1 hir.not_isUnit
      nlinarith [Nat.mul_le_mul_left F.totalDegree le]
  have eq : (m+1)/2 + (m+2)/2 = m+1 := by omega
  simpa only [eq] using double_count hm.1 hard eq.le (by omega)
    (fun P hp hz ↦ all P hz (by omega))

/-- Points left after removing the zeros of the cofactor. -/
noncomputable def away (S : Finset (Plane K)) (H : Poly K) := S.filter fun x ↦ eval x H ≠ 0

/-- Multiplying a test by H recovers a test on the original set. -/
lemma restrict_factor {G H : Poly K} (least : Least S (G * H))
    (hard : ∀ x ∈ S, Hard S x m) :
    Least (away S H) G ∧ ∀ x ∈ away S H, Hard (away S H) x (m - H.totalDegree) := by
  have ng := left_ne_zero_of_mul least.1
  have nh := right_ne_zero_of_mul least.1
  refine ⟨⟨ng, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨hs, ne⟩ := mem_filter.mp hx
    simpa [ne] using least.2.1 x hs
  · intro P hp hz
    have van : Vanishes S (P*H) := by
      simp only [Vanishes, away, mem_filter, eval_mul, mul_eq_zero] at hz ⊢
      grind
    have h := least.2.2 _ (mul_ne_zero hp nh) van
    rwa [totalDegree_mul_of_isDomain ng nh, totalDegree_mul_of_isDomain hp nh,
      add_le_add_iff_right] at h
  · intro x hx P hp hz
    obtain ⟨hs, ne⟩ := mem_filter.mp hx
    have h := hard x hs (P*H) ((totalDegree_mul _ _).trans_lt (by omega)) (by
      simp only [away, mem_filter, eval_mul, mul_eq_zero] at hz ⊢
      grind)
    simpa [ne] using h

/-- The marked point need only lie on the equation. It can disappear from
the sample when it is a common zero of two factors. -/
def Captures (S : Finset (Plane K)) (a : Plane K) (e L : ℕ) : Prop :=
  ∃ H : Poly K, Irreducible H ∧ eval a H = 0 ∧ 0 < H.totalDegree ∧
    H.totalDegree ≤ e ∧ H.totalDegree * L ≤ (S.filter fun x ↦ eval x H = 0).card

/-- Factor induction. Zeros shared by the two factors are excluded from
both counts, but are still eligible as the specified point. -/
theorem component_bound {E L : ℕ} {F : Poly K}
    (least : Least S F) (eq : F.totalDegree + L ≤ m + 2) (hard : ∀ x ∈ S, Hard S x m)
    (sub : S ⊆ A) (le : F.totalDegree ≤ E) :
    F.totalDegree * L ≤ #S ∧ (eval a F = 0 → Captures A a E L) := by
  induction F using WfDvdMonoid.induction_on_irreducible generalizing S m with
  | zero => exact (least.1 rfl).elim
  | unit F h =>
    exact ⟨by simp [(MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h).2],
      fun hz ↦ ((h.map (eval a)).ne_zero hz).elim⟩
  | mul H G nh hir ih =>
    rw [totalDegree_mul_of_isDomain hir.ne_zero nh] at eq le ⊢
    obtain ⟨lg, hg⟩ := restrict_factor least hard
    obtain ⟨lh, hh⟩ := restrict_factor (show Least S (H*G) by rwa [mul_comm]) hard
    have bg : G.totalDegree * L ≤ #(away S H) := by
      have lower := prime_bound lg hir hg
      nlinarith [Nat.mul_le_mul_left G.totalDegree
        (show G.totalDegree + L ≤ m - H.totalDegree + 2 by omega)]
    have bsub : away S H ⊆ S := filter_subset _ _
    have csub : away S G ⊆ S := filter_subset _ _
    obtain ⟨bh, ch⟩ := ih lh (by omega) hh (csub.trans sub) (by omega)
    constructor
    · have incl : away S H ⊆ S \ away S G := by
        intro x hx
        exact mem_sdiff.mpr ⟨bsub hx, fun hy ↦ (mem_filter.mp hy).2 (lg.2.1 x hx)⟩
      rw [add_mul]
      exact (Nat.add_le_add (bg.trans (card_le_card incl)) bh).trans_eq
        (card_sdiff_add_card_eq_card csub)
    · intro hz
      rw [eval_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · exact ⟨G, hir, hz, degree_pos hir.ne_zero hir.not_isUnit, by omega, bg.trans
          (card_le_card fun x hx ↦ mem_filter.mpr ⟨sub (bsub hx), lg.2.1 x hx⟩)⟩
      exact ch hz

end Green68Interpolation

open Green68Interpolation Finset MvPolynomial

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2.H2 := by
  classical
  intro K _ A a ha m pos small hard
  obtain ⟨S, sub, hs, all⟩ := minimal_obstruction ha hard
  obtain ⟨F, h⟩ := exists_minimalFor_of_wellFoundedLT
    (fun P : MvPolynomial (Fin 2) K ↦ P ≠ 0 ∧ Vanishes S P) totalDegree (by
      refine ⟨∏ z ∈ S, (X 0 - C (z 0)), prod_ne_zero_iff.mpr fun z _ h ↦ ?_, ?_⟩
      · have := congrArg totalDegree (sub_eq_zero.mp h)
        simp at this
      · intro z hz
        rw [eval_prod]
        exact prod_eq_zero hz (by simp))
  have least : Least S F := ⟨h.1.1, h.1.2, fun _ hp hz ↦ h.le ⟨hp, hz⟩⟩
  have size := card_le_card sub
  have bound := least_degree least all pos (by omega)
  have hp := degree_pos least.1 (fun h ↦ (h.map (eval a)).ne_zero (least.2.1 a hs))
  let L := m+2-F.totalDegree
  have eq : m+2 = F.totalDegree + L := by omega
  obtain ⟨lower, cap⟩ := component_bound (a := a) least eq.ge all sub le_rfl
  obtain ⟨H, hir, hz, hd, hle, many⟩ := cap (least.2.1 a hs)
  exact ⟨_, L, hp, by omega, eq, lower.trans size, H, hir, hz, hd, hle, _, filter_subset _ _,
    mem_filter.mpr ⟨ha, hz⟩, many, fun _ h ↦ (mem_filter.mp h).2⟩
