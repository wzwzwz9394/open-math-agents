import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H2_R2_H1_R1

/-
# Proof of H1 (Geometric irreducibility and smooth points from many rational zeros)

Given an irreducible bivariate polynomial `F` of degree `D` (`2 ≤ D < p`) over `ZMod p`
with more than `D²` rational zeros in `A`, we prove:
1. `F` stays irreducible over every field extension `L` of `ZMod p`, by projecting any
   proper factor `P` over `L` down to `ZMod p` via a `ZMod p`-linear functional `L →ₗ[ZMod p] ZMod p`
   and applying `plane_bezout`.
2. Some partial derivative `pderiv i F` is nonzero of degree at most `D - 1` (using `D < p`),
   so by `plane_bezout` it vanishes on at most `D * (D - 1)` points of `A`.
-/

namespace OMA.R_Green68_green_68_R2_H2_R1_H1_Proof

open MvPolynomial Finset Module
open scoped Classical

private lemma sum2 (s : Fin 2 →₀ ℕ) : (s.sum fun _ e => e) = s 0 + s 1 := by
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

private lemma plane_dimension (K : Type*) [Field K] (n : ℕ) :
    2 * finrank K (restrictTotalDegree (Fin 2) K n) = (n + 1) * (n + 2) := by
  have h1 : finrank K (restrictTotalDegree (Fin 2) K n) =
      Nat.card {s : Fin 2 →₀ ℕ // (s.sum fun _ e => e) ≤ n} :=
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

private lemma linear_factors {K : Type*} [Field K] (B : Finset (Fin 2 → K)) (a : Fin 2 → K)
    (ha : a ∉ B) :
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

private theorem plane_bezout {K : Type*} [Field K] (F P : MvPolynomial (Fin 2) K)
    (hF : Prime F) (hP : ¬ F ∣ P)
    (Z : Finset (Fin 2 → K)) (zF : ∀ z ∈ Z, eval z F = 0) (zP : ∀ z ∈ Z, eval z P = 0) :
    Z.card ≤ F.totalDegree * P.totalDegree := by
  obtain ⟨d, hd⟩ : ∃ d, F.totalDegree = d := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, P.totalDegree = D := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Z.card = c := ⟨_, rfl⟩
  rw [hd, hD, hc]
  let V (n : ℕ) := restrictTotalDegree (Fin 2) K n
  let E : V (c + d + D) →ₗ[K] (Z → K) := LinearMap.pi fun z =>
    (MvPolynomial.aeval (z : Fin 2 → K)).toLinearMap.comp (V (c + d + D)).subtype
  have surj : Function.Surjective E := by
    intro f
    have sep (z : Z) := linear_factors (Z.erase z.1) z.1 (notMem_erase _ _)
    choose S deg unit vanish using sep
    let G := ∑ z : Z, (f z / eval z.val (S z)) • S z
    have hG : G ∈ V (c + d + D) := by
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
  let B : V (c + D) × V (c + d) →ₗ[K] MvPolynomial (Fin 2) K :=
    ((LinearMap.mulLeft K F).comp (V (c + D)).subtype).coprod
      ((LinearMap.mulLeft K P).comp (V (c + d)).subtype)
  have mem (x : V (c + D) × V (c + d)) : B x ∈ V (c + d + D) := by
    apply (mem_restrictTotalDegree _ _ _).mpr
    have h₁ := (mem_restrictTotalDegree _ _ _).mp x.1.2
    have h₂ := (mem_restrictTotalDegree _ _ _).mp x.2.2
    change (F * x.1.1 + P * x.2.1).totalDegree ≤ c + d + D
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by omega)
    · exact (totalDegree_mul _ _).trans (by omega)
  let Φ := LinearMap.codRestrict (V (c + d + D)) B mem
  have sub : LinearMap.range Φ ≤ LinearMap.ker E := by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext z
    change eval z.1 (F * x.1.1 + P * x.2.1) = 0
    rw [eval_add, eval_mul, eval_mul, zF z.1 z.2, zP z.1 z.2, zero_mul, zero_mul, add_zero]
  let π : LinearMap.ker Φ →ₗ[K] MvPolynomial (Fin 2) K :=
    (V (c + d)).subtype.comp ((LinearMap.snd K (V (c + D)) (V (c + d))).comp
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
  have f₁ := plane_dimension K (c + d + D)
  have f₂ := plane_dimension K (c + D)
  have f₃ := plane_dimension K (c + d)
  have f₄ := plane_dimension K c
  have key : (c + d + D + 1) * (c + d + D + 2) + (c + 1) * (c + 2)
      = (c + D + 1) * (c + D + 2) + (c + d + 1) * (c + d + 2) + 2 * (d * D) := by ring
  dsimp only [V] at kb rn₁ rn₂ mono
  omega

private lemma totalDegree_map_of_injective {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (P : MvPolynomial (Fin 2) K) :
    (MvPolynomial.map f P).totalDegree = P.totalDegree := by
  have hsupp : (MvPolynomial.map f P).support = P.support := by
    ext m
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, map_eq_zero_iff f f.injective]
  simp [MvPolynomial.totalDegree, hsupp]

private lemma eval_map_comp {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : Fin 2 → R) (P : MvPolynomial (Fin 2) R) :
    eval (f ∘ x) (MvPolynomial.map f P) = f (eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma isUnit_iff_totalDegree_eq_zero {K : Type*} [Field K]
    {P : MvPolynomial (Fin 2) K} :
    IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 := by
  constructor
  · intro hU
    refine ⟨hU.ne_zero, ?_⟩
    obtain ⟨Q, hQ⟩ := hU.exists_right_inv
    have hQ0 : Q ≠ 0 := by intro h; simp [h] at hQ
    have h1 : (P * Q).totalDegree = 0 := by rw [hQ, MvPolynomial.totalDegree_one]
    rw [totalDegree_mul_of_isDomain hU.ne_zero hQ0] at h1
    omega
  · rintro ⟨hP0, hdeg⟩
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg
    have hc0 : MvPolynomial.coeff 0 P ≠ 0 := by
      intro h
      rw [h, map_zero] at hdeg
      exact hP0 hdeg
    rw [hdeg]
    exact (IsUnit.mk0 _ hc0).map MvPolynomial.C

private lemma exists_linear_functional_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {c : L} (hc : c ≠ 0) :
    ∃ ψ : L →ₗ[K] K, ψ c ≠ 0 := by
  let f : K →ₗ[K] L :=
    { toFun := fun a => a • c
      map_add' := fun a b => add_smul a b c
      map_smul' := fun a b => by simp [smul_smul] }
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr fun a b hab => by
    have hsub : (a - b) • c = 0 := by
      change a • c = b • c at hab
      rw [sub_smul, hab, sub_self]
    rw [Algebra.smul_def] at hsub
    have h0 : algebraMap K L (a - b) = 0 := (mul_eq_zero.mp hsub).resolve_right hc
    exact sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap K L).injective).mp h0)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective f hker
  refine ⟨ψ, ?_⟩
  have h1 : ψ (f 1) = 1 := LinearMap.congr_fun hψ 1
  have hf1 : f 1 = c := one_smul K c
  rw [hf1] at h1
  rw [h1]
  exact one_ne_zero

private lemma card_filter_eval_le_of_lt_deg {p D : ℕ} [Fact p.Prime]
    {L : Type} [Field L] [Algebra (ZMod p) L]
    {F : MvPolynomial (Fin 2) (ZMod p)} (hF_irr : Irreducible F) (hF_deg : F.totalDegree = D)
    {A : Finset (Fin 2 → ZMod p)} (hA_zero : ∀ x ∈ A, eval x F = 0)
    {P : MvPolynomial (Fin 2) L} (hP0 : P ≠ 0) (hP_deg : P.totalDegree < D) :
    (A.filter fun x => eval (algebraMap (ZMod p) L ∘ x) P = 0).card ≤ D * P.totalDegree := by
  let φ := algebraMap (ZMod p) L
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hP0
  have hcs : MvPolynomial.coeff s P ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  obtain ⟨ψ, hψs⟩ := exists_linear_functional_ne_zero (K := ZMod p) hcs
  let P₀ : MvPolynomial (Fin 2) (ZMod p) :=
    ∑ m ∈ P.support, MvPolynomial.monomial m (ψ (MvPolynomial.coeff m P))
  have hP₀_coeff : ∀ m, MvPolynomial.coeff m P₀ = ψ (MvPolynomial.coeff m P) := by
    intro m
    simp only [P₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro hnm; exact (hnm hm).elim
    · have h0 : MvPolynomial.coeff m P = 0 := MvPolynomial.notMem_support_iff.mp hm
      rw [h0, map_zero, Finset.sum_eq_zero]
      intro b hb
      have : b ≠ m := fun he => hm (he ▸ hb)
      simp [this]
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    have := hP₀_coeff s
    rw [h0, MvPolynomial.coeff_zero] at this
    exact hψs this.symm
  have hP₀_supp : P₀.support ⊆ P.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [hP₀_coeff] at hm
    intro h0
    rw [h0, map_zero] at hm
    exact hm rfl
  have hP₀_deg : P₀.totalDegree ≤ P.totalDegree := Finset.sup_mono hP₀_supp
  have hP₀_ndvd : ¬ F ∣ P₀ := by
    intro hdvd
    have hle := totalDegree_le_of_dvd_of_isDomain hdvd hP₀_ne
    omega
  have heval : ∀ x : Fin 2 → ZMod p, eval x P₀ = ψ (eval (φ ∘ x) P) := by
    intro x
    have hPas : eval (φ ∘ x) P =
        eval (φ ∘ x) (∑ m ∈ P.support, MvPolynomial.monomial m (MvPolynomial.coeff m P)) := by
      rw [← P.as_sum]
    rw [hPas]
    simp only [P₀, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hprod : φ (m.prod fun i e => x i ^ e) = m.prod fun i e => (φ ∘ x) i ^ e := by
      simp only [Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    rw [mul_comm, ← smul_eq_mul, ← ψ.map_smul, Algebra.smul_def, hprod, mul_comm]
  have hbez := plane_bezout F P₀ (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr)
    hP₀_ndvd (A.filter fun x => eval (φ ∘ x) P = 0)
    (fun x hx => hA_zero x (Finset.mem_filter.mp hx).1)
    (fun x hx => by rw [heval x, (Finset.mem_filter.mp hx).2, map_zero])
  rw [hF_deg] at hbez
  exact hbez.trans (Nat.mul_le_mul_left D hP₀_deg)

private lemma geom_irreducible {D p : ℕ} [Fact p.Prime] (hD : 2 ≤ D)
    {F : MvPolynomial (Fin 2) (ZMod p)} (hF_irr : Irreducible F) (hF_deg : F.totalDegree = D)
    {A : Finset (Fin 2 → ZMod p)} (hA_zero : ∀ x ∈ A, eval x F = 0) (hA_card : D * D < A.card)
    (L : Type) [Field L] [Algebra (ZMod p) L] :
    Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F) := by
  let φ := algebraMap (ZMod p) L
  let FL := MvPolynomial.map φ F
  have hFL_deg : FL.totalDegree = D := by
    rw [totalDegree_map_of_injective, hF_deg]
  have hFL_ne : FL ≠ 0 := by
    intro h0
    have : FL.totalDegree = 0 := by rw [h0, MvPolynomial.totalDegree_zero]
    omega
  refine ⟨?_, ?_⟩
  · intro hU
    have h0 : FL.totalDegree = 0 := (isUnit_iff_totalDegree_eq_zero.mp hU).2
    omega
  · intro G H hGH
    by_contra hnot
    obtain ⟨hGnU, hHnU⟩ := not_or.mp hnot
    have hG0 : G ≠ 0 := by intro h; rw [h, zero_mul] at hGH; exact hFL_ne hGH
    have hH0 : H ≠ 0 := by intro h; rw [h, mul_zero] at hGH; exact hFL_ne hGH
    have hG_pos : 0 < G.totalDegree := by
      by_contra h0
      exact hGnU (isUnit_iff_totalDegree_eq_zero.mpr ⟨hG0, by omega⟩)
    have hH_pos : 0 < H.totalDegree := by
      by_contra h0
      exact hHnU (isUnit_iff_totalDegree_eq_zero.mpr ⟨hH0, by omega⟩)
    have hdeg_sum : G.totalDegree + H.totalDegree = D := by
      rw [← totalDegree_mul_of_isDomain hG0 hH0, ← hGH, hFL_deg]
    have hG_lt : G.totalDegree < D := by omega
    have hH_lt : H.totalDegree < D := by omega
    let A₁ := A.filter fun x => eval (φ ∘ x) G = 0
    let A₂ := A.filter fun x => eval (φ ∘ x) H = 0
    have hA_sub : A ⊆ A₁ ∪ A₂ := by
      intro x hx
      have h0 : eval (φ ∘ x) (G * H) = 0 := by
        rw [← hGH, eval_map_comp, hA_zero x hx, map_zero]
      rw [eval_mul, mul_eq_zero] at h0
      rcases h0 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h2⟩)
    have hcard_le : A.card ≤ A₁.card + A₂.card :=
      (Finset.card_le_card hA_sub).trans (Finset.card_union_le A₁ A₂)
    have h1 : A₁.card ≤ D * G.totalDegree :=
      card_filter_eval_le_of_lt_deg hF_irr hF_deg hA_zero hG0 hG_lt
    have h2 : A₂.card ≤ D * H.totalDegree :=
      card_filter_eval_le_of_lt_deg hF_irr hF_deg hA_zero hH0 hH_lt
    have hsum_bound : D * G.totalDegree + D * H.totalDegree = D * D := by
      rw [← Nat.mul_add, hdeg_sum]
    omega

private lemma exists_smooth_subset {D p : ℕ} [Fact p.Prime] (hD : 2 ≤ D) (hDp : D < p)
    {F : MvPolynomial (Fin 2) (ZMod p)} (hF_irr : Irreducible F) (hF_deg : F.totalDegree = D)
    {A : Finset (Fin 2 → ZMod p)} (hA_zero : ∀ x ∈ A, eval x F = 0) :
    ∃ i : Fin 2, ∃ T ⊆ A, A.card ≤ T.card + D * (D - 1) ∧
      ∀ x ∈ T, eval x (pderiv i F) ≠ 0 := by
  have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF_irr.ne_zero
  obtain ⟨s, hs_mem, hs_max⟩ :=
    Finset.exists_mem_eq_sup F.support hne (fun m => m.sum fun _ e => e)
  have hs_sum : s 0 + s 1 = D := by
    rw [← sum2, ← hs_max]
    exact hF_deg
  have hi_ex : ∃ i : Fin 2, 0 < s i ∧ s i < p := by
    by_cases h0 : 0 < s 0
    · exact ⟨0, h0, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  obtain ⟨i, hsi_pos, hsi_lt⟩ := hi_ex
  let G := pderiv i F
  have hG_ne : G ≠ 0 := by
    intro h0
    let s' : Fin 2 →₀ ℕ := s - Finsupp.single i 1
    have hs'_add : s' + Finsupp.single i 1 = s := by
      ext j
      simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hj : i = j
      · subst hj; simp; omega
      · simp [hj]
    have hs'_i : s' i + 1 = s i := by
      have := DFunLike.congr_fun hs'_add i
      simpa using this
    have hcoeff : MvPolynomial.coeff s' G = MvPolynomial.coeff s F * (s i : ZMod p) := by
      rw [MvPolynomial.coeff_pderiv, hs'_add, ← hs'_i, Nat.cast_add, Nat.cast_one]
    rw [h0, MvPolynomial.coeff_zero] at hcoeff
    have hcs_ne : MvPolynomial.coeff s F ≠ 0 := MvPolynomial.mem_support_iff.mp hs_mem
    have hsi_ne : (s i : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hsi_pos hsi_lt
    exact mul_ne_zero hcs_ne hsi_ne hcoeff.symm
  have hG_deg : G.totalDegree ≤ D - 1 := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm
    have hcm : MvPolynomial.coeff m G ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hcm
    have hcm' : MvPolynomial.coeff (m + Finsupp.single i 1) F ≠ 0 := left_ne_zero_of_mul hcm
    have hmem' : m + Finsupp.single i 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hcm'
    have hle : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ D := by
      rw [← hF_deg]
      exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ => t.sum fun _ e => e) hmem'
    have hsum_add : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
      rw [sum2, sum2]
      fin_cases i <;> simp <;> omega
    omega
  have hndvd : ¬ F ∣ G := by
    intro hdvd
    have hle := totalDegree_le_of_dvd_of_isDomain hdvd hG_ne
    omega
  let T := A.filter fun x => eval x G ≠ 0
  let Z := A.filter fun x => eval x G = 0
  have hbez : Z.card ≤ D * (D - 1) := by
    have h := plane_bezout F G (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr)
      hndvd Z (fun x hx => hA_zero x (Finset.mem_filter.mp hx).1)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [hF_deg] at h
    exact h.trans (Nat.mul_le_mul_left D hG_deg)
  have hdisj : Disjoint T Z := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
  have hunion : T ∪ Z = A := by
    ext x
    simp only [T, Z, Finset.mem_union, Finset.mem_filter]
    tauto
  have hsplit : T.card + Z.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨i, T, Finset.filter_subset _ _, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
  omega

private lemma h1_proof :
    OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R2_H1_R1.H1 := by
  intro D p _ hD hDp F hF_irr hF_deg A hA_zero hA_card
  exact ⟨geom_irreducible hD hF_irr hF_deg hA_zero hA_card,
    exists_smooth_subset hD hDp hF_irr hF_deg hA_zero⟩

end OMA.R_Green68_green_68_R2_H2_R1_H1_Proof

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R2_H1_R1.H1 :=
  OMA.R_Green68_green_68_R2_H2_R1_H1_Proof.h1_proof
