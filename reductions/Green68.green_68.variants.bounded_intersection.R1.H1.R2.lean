import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1

/-
# From a moment relation and individual curves to extraction

This splits the bounded-intersection extraction step introduced in upstream PR #167954.

* H1 asks for one nonzero relation among evaluation functionals on a large set.
  The degree tested is a positive fraction of the size, depending on the density
  as well as on the line bound. No bound on the support is required.
* H2 is a local inverse theorem for interpolation over an arbitrary field.
  A point that is hard to separate lies on an irreducible curve rich in
  sample points, with the bound attained on rectangular grids.
* H3 is finite. Many rational zeros on an irreducible curve force
  geometric irreducibility and give many points on which a common
  partial derivative does not vanish.
* H4 asks about subsets already on a graph of simple roots of one
  geometrically integral equation at each fixed degree above a cut-off
  depending only on the line bound. The equation may vary with the prime.

For H2 and H3 we include the common plane dimension and intersection lemmas.
The finite step gives an initial degree that can depend on the density.
Only finitely many degrees must then be excluded for that density.
-/

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2

open Green68 MvPolynomial

/-- A dependence among evaluations up to degree `|A| / t`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ t : ℕ, 0 < t ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A → ε * p ≤ (A.card : ℝ) →
        ∃ w : (Fin 2 → ZMod p) → ZMod p, (∃ a ∈ A, w a ≠ 0) ∧
          ∀ F : MvPolynomial (Fin 2) (ZMod p), F.totalDegree * t ≤ A.card →
            ∑ x ∈ A, w x * eval x F = 0

/-- Local inverse interpolation on a finite set with a specified hard point. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (A : Finset (Fin 2 → K)) (a : Fin 2 → K), a ∈ A →
    ∀ m : ℕ, 0 < m → 4 * A.card ≤ (m+2)^2 →
      (∀ P : MvPolynomial (Fin 2) K, P.totalDegree < m →
        (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0) →
      ∃ e L : ℕ, 0 < e ∧ e ≤ L ∧ m+2 = e+L ∧ e*L ≤ A.card ∧
        ∃ F : MvPolynomial (Fin 2) K, Irreducible F ∧ eval a F = 0 ∧
          0 < F.totalDegree ∧ F.totalDegree ≤ e ∧
          ∃ B ⊆ A, a ∈ B ∧ F.totalDegree * L ≤ B.card ∧ ∀ b ∈ B, eval b F = 0

/-- A finite normal form over a prime field, with a bound on the exceptional points. -/
def H3 : Prop :=
  ∀ (D p : ℕ) [Fact p.Prime], 2 ≤ D → D < p →
    ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
      ∀ A : Finset (Fin 2 → ZMod p), (∀ x ∈ A, eval x F = 0) → D * D < A.card →
        (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
          Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) ∧
        ∃ i : Fin 2, ∃ T ⊆ A, A.card ≤ T.card + D * (D - 1) ∧
          ∀ x ∈ T, eval x (pderiv i F) ≠ 0

/-- Sparsity on a smooth graph portion of one geometrically integral curve of fixed degree. -/
def H4 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ D : ℕ, d < D → ∀ δ : ℝ, 0 < δ →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
        (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
          Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) →
        ∀ i j : Fin 2, i ≠ j → ∀ S : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k S →
          Set.InjOn (fun x : Fin 2 → ZMod p ↦ x j) (S : Set (Fin 2 → ZMod p)) →
          (∀ x ∈ S, eval x F = 0) → (∀ x ∈ S, eval x (pderiv i F) ≠ 0) →
          (S.card : ℝ) < δ * p

section
open Finset Module MvPolynomial
open scoped Classical

/- ## Two algebraic facts used by both finite arguments -/

lemma sum2 (s : Fin 2 →₀ ℕ) : (s.sum fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private lemma tri_sum (n : ℕ) : 2 * ∑ i ∈ range (n + 1), (i + 1) = (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

private lemma pairs_card (n : ℕ) :
    2 * ((range (n + 1) ×ˢ range (n + 1)).filter fun q : ℕ × ℕ => q.1 + q.2 ≤ n).card
      = (n + 1) * (n + 2) := by
  rw [card_filter, sum_product]
  have inner (i : ℕ) (hi : i ∈ range (n + 1)) :
      (∑ j ∈ range (n + 1), if i + j ≤ n then 1 else 0) = n - i + 1 := by
    rw [← card_filter]
    have : (range (n + 1)).filter (fun j => i + j ≤ n) = range (n - i + 1) := by
      ext j
      simp only [mem_filter, mem_range]
      have := mem_range.mp hi
      omega
    rw [this, card_range]
  rw [sum_congr rfl inner, ← tri_sum n]
  congr 1
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  omega

lemma plane_dimension (K : Type*) [Field K] (n : ℕ) :
    2 * finrank K (restrictTotalDegree (Fin 2) K n) = (n + 1) * (n + 2) := by
  have h1 : finrank K (restrictTotalDegree (Fin 2) K n) = Nat.card {s : Fin 2 →₀ ℕ // (s.sum fun _ e => e) ≤ n} :=
    Module.finrank_eq_nat_card_basis
      (basisRestrictSupport K {s : Fin 2 →₀ ℕ | (s.sum fun _ e => e) ≤ n})
  let T := (range (n + 1) ×ˢ range (n + 1)).filter fun q : ℕ × ℕ => q.1 + q.2 ≤ n
  have memT (q : ℕ × ℕ) : q ∈ T ↔ q.1 + q.2 ≤ n := by
    simp only [T, mem_filter, mem_product, mem_range]
    omega
  let e : {s : Fin 2 →₀ ℕ // (s.sum fun _ e => e) ≤ n} ≃ T :=
    { toFun := fun s => ⟨(s.1 0, s.1 1), (memT _).mpr (by rw [← sum2]; exact s.2)⟩
      invFun := fun q => ⟨Finsupp.equivFunOnFinite.symm ![q.1.1, q.1.2], by
        rw [sum2]
        simpa using (memT q.1).mp q.2⟩
      left_inv := by
        intro s
        apply Subtype.ext
        ext i
        fin_cases i <;> simp
      right_inv := by
        intro q
        apply Subtype.ext
        simp }
  rw [h1, Nat.card_congr e, Nat.card_eq_finsetCard]
  exact pairs_card n

variable {K : Type*} [Field K]

/-- A linear factor per point suffices on the final remainder. -/
private lemma linear_factors (B : Finset (Fin 2 → K)) (a : Fin 2 → K) (ha : a ∉ B) :
    ∃ F : MvPolynomial (Fin 2) K,
      F.totalDegree ≤ B.card ∧ eval a F ≠ 0 ∧ ∀ b ∈ B, eval b F = 0 := by
  have diff : ∀ b ∈ B, ∃ i, a i ≠ b i := by
    intro b hb
    by_contra! h
    exact ha ((funext h).symm ▸ hb)
  choose! i hi using diff
  let L : (Fin 2 → K) → MvPolynomial (Fin 2) K := fun b ↦ X (i b) - C (b (i b))
  refine ⟨∏ b ∈ B, L b, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ b ∈ B, (L b).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _b ∈ B, 1 := sum_le_sum fun b _ ↦
        (totalDegree_sub_C_le _ _).trans (by simp)
      _ = B.card := by simp
  · rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun b hb ↦ ?_
    simp only [L, eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hi b hb)
  · intro b hb
    rw [eval_prod]
    exact prod_eq_zero hb (by simp [L])

/-- Plane Bézout by linear algebra. Evaluation is onto in sufficiently large degree.
The kernel contains the sums of multiples of the two equations. A relation
between those multiples is determined by its second component, a multiple of F. -/
theorem plane_bezout (F P : MvPolynomial (Fin 2) K) (hF : Prime F) (hP : ¬ F ∣ P)
    (Z : Finset (Fin 2 → K)) (zF : ∀ z ∈ Z, eval z F = 0) (zP : ∀ z ∈ Z, eval z P = 0) :
    Z.card ≤ F.totalDegree * P.totalDegree := by
  obtain ⟨d, hd⟩ : ∃ d, F.totalDegree = d := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, P.totalDegree = D := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Z.card = c := ⟨_, rfl⟩
  rw [hd, hD, hc]
  let V (n : ℕ) := restrictTotalDegree (Fin 2) K n
  let E : V (c+d+D) →ₗ[K] (Z → K) := LinearMap.pi fun z =>
    (MvPolynomial.aeval (z : Fin 2 → K)).toLinearMap.comp (V (c+d+D)).subtype
  have surj : Function.Surjective E := by
    intro f
    have sep (z : Z) := linear_factors (Z.erase z.1) z.1 (notMem_erase _ _)
    choose S deg unit vanish using sep
    let G := ∑ z : Z, (f z / eval z.val (S z)) • S z
    have hG : G ∈ V (c+d+D) := by
      refine Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ _ ?_
      apply (mem_restrictTotalDegree _ _ _).mpr
      exact ((deg z).trans card_erase_le).trans (by omega)
    refine ⟨⟨G, hG⟩, ?_⟩
    funext w
    change eval w.1 G = f w
    simp only [G, map_sum, smul_eq_C_mul, eval_mul, eval_C]
    rw [sum_eq_single w]
    · exact div_mul_cancel₀ _ (unit w)
    · intro z _ hzw
      have hwz : w.val ≠ z.val := fun h ↦ hzw (Subtype.ext h.symm)
      exact mul_eq_zero_of_right _ (vanish z w.1 (mem_erase.mpr ⟨hwz, w.2⟩))
    · exact fun h ↦ (h (mem_univ w)).elim
  let B : V (c+D) × V (c+d) →ₗ[K] MvPolynomial (Fin 2) K :=
    ((LinearMap.mulLeft K F).comp (V (c+D)).subtype).coprod
      ((LinearMap.mulLeft K P).comp (V (c+d)).subtype)
  have mem (x : V (c+D) × V (c+d)) : B x ∈ V (c+d+D) := by
    apply (mem_restrictTotalDegree _ _ _).mpr
    have h₁ := (mem_restrictTotalDegree _ _ _).mp x.1.2
    have h₂ := (mem_restrictTotalDegree _ _ _).mp x.2.2
    change (F * x.1.1 + P * x.2.1).totalDegree ≤ c+d+D
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by omega)
    · exact (totalDegree_mul _ _).trans (by omega)
  let Φ := LinearMap.codRestrict (V (c+d+D)) B mem
  have sub : LinearMap.range Φ ≤ LinearMap.ker E := by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext z
    change eval z.1 (F * x.1.1 + P * x.2.1) = 0
    rw [eval_add, eval_mul, eval_mul, zF z.1 z.2, zP z.1 z.2, zero_mul, zero_mul, add_zero]
  let π : LinearMap.ker Φ →ₗ[K] MvPolynomial (Fin 2) K :=
    (V (c+d)).subtype.comp ((LinearMap.snd K (V (c+D)) (V (c+d))).comp
      (LinearMap.ker Φ).subtype)
  have zero (x : LinearMap.ker Φ) : F * x.1.1.1 + P * x.1.2.1 = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
  have inj : Function.Injective π := by
    intro x y he
    change x.1.2.1 = y.1.2.1 at he
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (mul_left_cancel₀ hF.ne_zero ?_)) (Subtype.ext he)
    have eq := (zero x).trans (zero y).symm
    rw [he] at eq
    exact add_right_cancel eq
  let J := (LinearMap.mulLeft K F).comp (V c).subtype
  have contained : LinearMap.range π ≤ LinearMap.range J := by
    rintro _ ⟨x, rfl⟩
    have dvd : F ∣ P * x.1.2.1 := by
      refine ⟨-x.1.1.1, ?_⟩
      rw [mul_neg, eq_neg_iff_add_eq_zero, add_comm]
      exact zero x
    obtain ⟨H, hH⟩ := (hF.dvd_or_dvd dvd).resolve_left hP
    have deg : H.totalDegree ≤ c := by
      by_cases h0 : H = 0
      · simp [h0]
      have hb := (mem_restrictTotalDegree _ _ _).mp x.1.2.2
      rw [hH, totalDegree_mul_of_isDomain hF.ne_zero h0] at hb
      omega
    exact ⟨⟨H, (mem_restrictTotalDegree _ _ _).mpr deg⟩, hH.symm⟩
  have kb : finrank K (LinearMap.ker Φ) ≤ finrank K (V c) := by
    rw [← LinearMap.finrank_range_of_inj inj]
    exact (Submodule.finrank_mono contained).trans (LinearMap.finrank_range_le J)
  have rn₁ := LinearMap.finrank_range_add_finrank_ker Φ
  have rn₂ := LinearMap.finrank_range_add_finrank_ker E
  have mono := Submodule.finrank_mono sub
  rw [Module.finrank_prod] at rn₁
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, hc] at rn₂
  have f₁ := plane_dimension K (c+d+D)
  have f₂ := plane_dimension K (c+D)
  have f₃ := plane_dimension K (c+d)
  have f₄ := plane_dimension K c
  have key : (c+d+D+1) * (c+d+D+2) + (c+1) * (c+2)
      = (c+D+1) * (c+D+2) + (c+d+1) * (c+d+2) + 2 * (d * D) := by ring
  dsimp only [V] at kb rn₁ rn₂ mono
  omega

end

section
open Finset
open scoped Classical
variable {K : Type*} [Field K]

/-- An irreducible nonlinear equation cannot contain a full line as a component. -/
lemma fibre_bound (F : MvPolynomial (Fin 2) K) (hir : Irreducible F) (hd : 2 ≤ F.totalDegree)
    (A : Finset (Fin 2 → K)) (hz : ∀ x ∈ A, eval x F = 0) (j : Fin 2) (b : K) :
    (A.filter fun x ↦ x j = b).card ≤ F.totalDegree := by
  have hn : (X j - C b : MvPolynomial (Fin 2) K) ≠ 0 := by
    intro h
    have hh := congrArg totalDegree (sub_eq_zero.mp h)
    simp at hh
  have hdeg : (X j - C b : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
    (totalDegree_sub_C_le _ _).trans (by simp)
  have ndvd : ¬ F ∣ X j - C b := by
    intro h
    have := (totalDegree_le_of_dvd_of_isDomain h hn).trans hdeg
    omega
  have h := plane_bezout F (X j - C b) (UniqueFactorizationMonoid.irreducible_iff_prime.mp hir)
    ndvd (A.filter fun x ↦ x j = b) (fun x hx ↦ hz x (mem_filter.mp hx).1)
    (fun x hx ↦ by simp [(mem_filter.mp hx).2])
  exact h.trans ((Nat.mul_le_mul_left _ hdeg).trans_eq (Nat.mul_one _))

/-- Thin the regular portion to a graph in the other coordinate. -/
lemma choose_graph (F : MvPolynomial (Fin 2) K) (hir : Irreducible F)
    (hd : 2 ≤ F.totalDegree) (T : Finset (Fin 2 → K)) (hz : ∀ x ∈ T, eval x F = 0)
    (j : Fin 2) :
    ∃ S ⊆ T, T.card ≤ F.totalDegree * S.card ∧
      Set.InjOn (fun x : Fin 2 → K ↦ x j) (S : Set (Fin 2 → K)) := by
  let π (x : Fin 2 → K) := x j
  have surj : Set.SurjOn π (↑T) (↑(T.image π)) := fun _ hb ↦ mem_image.mp hb
  obtain ⟨S, sub, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ surj
  have bound : T.card ≤ F.totalDegree * (T.image π).card :=
    card_le_mul_card_image T _ fun b _ ↦ fibre_bound F hir hd T hz j b
  rw [← himg, card_image_of_injOn hinj] at bound
  exact ⟨S, fun _ hx ↦ sub hx, bound, hinj⟩

end

/-- For a fixed degree the loss in H3 is absorbed into the prime threshold. -/
lemma single_curve (normal : H3) (graph : H4) (k : ℕ) :
    ∃ d : ℕ, ∀ D : ℕ, d < D → ∀ δ : ℝ, 0 < δ →
      ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
        ∀ B : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k B →
          ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
            (∀ b ∈ B, eval b F = 0) → (B.card : ℝ) < δ * p := by
  obtain ⟨d, hd⟩ := graph k
  refine ⟨max 1 d, ?_⟩
  intro D hD δ hδ
  have hD' : 2 ≤ D := (le_max_left 1 d).trans_lt hD
  have hdpos : 0 < D := by omega
  have pos : 0 < (2 : ℝ) * D := by positivity
  obtain ⟨p₁, hp₁⟩ := hd D ((le_max_right 1 d).trans_lt hD) (δ / (2 * D)) (div_pos hδ pos)
  obtain ⟨p₂, hp₂⟩ := exists_nat_gt (((2 * (D * D) : ℕ) : ℝ) / δ)
  refine ⟨max (D + 1) (max p₁ p₂), ?_⟩
  intro p _ hp B hB F hir he hz
  by_contra! many
  have hp' := (le_max_right _ _).trans hp
  have hpD : D < p := (le_max_left _ _).trans hp
  have h₂ : (p₂ : ℝ) ≤ p := by exact_mod_cast (le_max_right _ _).trans hp'
  have hlt := (div_lt_iff₀ hδ).mp (hp₂.trans_le h₂)
  rw [mul_comm (p : ℝ)] at hlt
  have large : 2 * (D * D) < B.card := by exact_mod_cast hlt.trans_le many
  obtain ⟨absIrred, i, T, hT, hsize, regular⟩ :=
    normal D p hD' hpD F hir he B hz (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨S, hST, sizeS, inj⟩ :=
    choose_graph F hir (by omega) T (fun x hx ↦ hz x (hT hx)) j
  have sub := hST.trans hT
  rw [he] at sizeS
  have hs : MeetsLinesInAtMost k S := fun T ht ↦ hB T (ht.trans sub)
  have hsparse := hp₁ p ((le_max_left _ _).trans hp') F hir he absIrred i j hj.symm S hs inj
    (fun x hx ↦ hz x (sub hx)) (fun x hx ↦ regular x (hST hx))
  have bound : B.card ≤ 2 * D * S.card := by
    have := Nat.mul_le_mul_left D (Nat.sub_le D 1)
    rw [mul_assoc]
    omega
  apply hsparse.not_ge
  rw [div_mul_eq_mul_div, div_le_iff₀ pos, mul_comm (S.card : ℝ)]
  exact many.trans (by exact_mod_cast bound)

/-- A single prime threshold suffices for a bounded range of degrees. -/
lemma bounded_range {k d : ℕ} {δ : ℝ}
    (h : ∀ D : ℕ, d < D → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ B : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k B →
        ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
          (∀ b ∈ B, eval b F = 0) → (B.card : ℝ) < δ * p)
    (N : ℕ) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ B : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k B →
        ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree ≤ N →
          (∀ b ∈ B, eval b F = 0) → δ * p ≤ (B.card : ℝ) → F.totalDegree ≤ d := by
  induction N with
  | zero =>
    exact ⟨0, fun _ _ _ _ _ _ _ hF _ _ ↦ hF.trans (Nat.zero_le d)⟩
  | succ N ih =>
    by_cases hd : d < N + 1
    · obtain ⟨p₁, hp₁⟩ := ih
      obtain ⟨p₂, hp₂⟩ := h (N + 1) hd
      refine ⟨max p₁ p₂, ?_⟩
      intro p _ hp B hB F hir hF hz hb
      rcases hF.eq_or_lt with he | hl
      · exact ((hp₂ p ((le_max_right _ _).trans hp) B hB F hir he hz).not_ge hb).elim
      · exact hp₁ p ((le_max_left _ _).trans hp) B hB F hir (Nat.le_of_lt_succ hl) hz hb
    · exact ⟨0, fun _ _ _ _ _ _ _ hF _ _ ↦ hF.trans (le_of_not_gt hd)⟩

/-- In sufficiently large samples, testing through degree floor(n/t) gives degree
at most t and at least n/(t+1) points. -/
lemma parameter_bound {n t m e L : ℕ} (ht : 0 < t)
    (hm : 4*t+t*t < m) (hi : n < t*m)
    (le : e ≤ L) (eq : m+2 = e+L) (size : e*L ≤ n) :
    e ≤ t ∧ n ≤ (t+1)*L := by
  have cut : e ≤ t := by
    by_contra! h
    have h₁ : t+1 ≤ L := h.trans_le le
    have lower : (t+1)*(e+L) ≤ e*L+(t+1)*(t+1) := by
      obtain ⟨i, hᵢ⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ e from h)
      obtain ⟨j, hⱼ⟩ := Nat.exists_eq_add_of_le h₁
      rw [hᵢ, hⱼ]
      nlinarith
    rw [← eq] at lower
    nlinarith
  refine ⟨cut, ?_⟩
  have grow := Nat.mul_le_mul_left t (show m ≤ t+L by omega)
  nlinarith

lemma inverse_at_scale (inverse : H2) (K : Type) [Field K] (t : ℕ) (ht : 0 < t)
    (A : Finset (Fin 2 → K)) (big : (4*t+t*t)*t ≤ A.card) (a : Fin 2 → K)
    (ha : a ∈ A) (hard : ∀ P : MvPolynomial (Fin 2) K, P.totalDegree * t ≤ A.card →
      (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0) :
    ∃ F : MvPolynomial (Fin 2) K, Irreducible F ∧ F.totalDegree ≤ t ∧
      ∃ B ⊆ A, A.card ≤ (t+1)*B.card ∧ ∀ b ∈ B, eval b F = 0 := by
  let m := A.card / t + 1
  have hm : 4*t+t*t < m := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ht).mpr big)
  have hi : A.card < t*m := Nat.lt_mul_div_succ _ ht
  have small : 4*A.card ≤ (m+2)^2 := by
    have h := Nat.mul_le_mul_right m (show 4*t ≤ m by omega)
    nlinarith
  obtain ⟨e, L, _, le, eq, size, F, hir, _, hp, hd, B, sub, _, many, hz⟩ :=
    inverse K A a ha m (by omega) small
      (fun P h ↦ hard P ((Nat.le_div_iff_mul_le ht).mp (Nat.le_of_lt_succ h)))
  have par := parameter_bound ht hm hi le eq size
  have hl : L ≤ B.card := (Nat.le_mul_of_pos_left L hp).trans many
  exact ⟨F, hir, hd.trans par.1, B, sub, par.2.trans (Nat.mul_le_mul_left _ hl), hz⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green68_green_68_variants_bounded_intersection_R1.H1 := by
  intro relation inverse normal graph k
  obtain ⟨d, hd⟩ := single_curve normal graph k
  refine ⟨d, ?_⟩
  intro ε hε
  obtain ⟨t, ht, p₁, hp₁⟩ := relation k ε hε
  let m := t + 1
  have hm : (0 : ℝ) < m := by unfold m; positivity
  let δ := ε / (m : ℝ)
  have hδ : 0 < δ := div_pos hε hm
  obtain ⟨p₂, hp₂⟩ := bounded_range (k := k) (d := d) (δ := δ)
    (fun D hD ↦ hd D hD δ hδ) t
  obtain ⟨p₃, hp₃⟩ := exists_nat_gt ((((4*t+t*t)*t : ℕ) : ℝ) / ε)
  refine ⟨δ, hδ, max (max p₁ p₂) p₃, ?_⟩
  intro p _ hprime A hA ha
  have hp := (le_max_left _ _).trans hprime
  have h₃ : (p₃ : ℝ) ≤ p := by exact_mod_cast (le_max_right _ _).trans hprime
  have big : (4*t+t*t)*t ≤ A.card := by
    have hlt := (div_lt_iff₀ hε).mp (hp₃.trans_le h₃)
    rw [mul_comm (p : ℝ)] at hlt
    exact_mod_cast (hlt.trans_le ha).le
  obtain ⟨w, ⟨a, hmem, hne⟩, hw⟩ := hp₁ p ((le_max_left _ _).trans hp) A hA ha
  have hard : ∀ P : MvPolynomial (Fin 2) (ZMod p), P.totalDegree * t ≤ A.card →
      (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0 := by
    intro P hP hz
    have he := hw P hP
    rw [Finset.sum_eq_single_of_mem a hmem (fun b hb hba ↦ by rw [hz b hb hba, mul_zero])] at he
    exact (mul_eq_zero.mp he).resolve_left hne
  obtain ⟨F, hir, hdeg, B, hBA, hsize, hz⟩ :=
    inverse_at_scale inverse (ZMod p) t ht A big a hmem hard
  have hb : δ * p ≤ (B.card : ℝ) := by
    have h : (A.card : ℝ) ≤ (m : ℝ) * (B.card : ℝ) := by
      change A.card ≤ m * B.card at hsize
      exact_mod_cast hsize
    rw [show δ = ε / (m : ℝ) from rfl, div_mul_eq_mul_div, div_le_iff₀ hm, mul_comm (B.card : ℝ)]
    exact ha.trans h
  have hB : MeetsLinesInAtMost k B := fun s hs ↦ hA s (hs.trans hBA)
  have bound := hp₂ p ((le_max_right _ _).trans hp) B hB F hir hdeg hz hb
  exact ⟨F, hir, bound, B, hBA, hb, hz⟩

end OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2
