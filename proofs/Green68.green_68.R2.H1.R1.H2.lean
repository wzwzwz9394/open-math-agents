import OMAReductions.R_Green68_green_68_R2_H1_R1

-- Step Green68.green_68.variants.bounded_intersection.R1.H1.R2.H2: hypothesis H2 of reduction Green68.green_68.variants.bounded_intersection.R1.H1.R2
-- Credit: @seionwon

/-
# Proof of H2 (Local inverse interpolation over arbitrary fields)

We prove `OMA.R_Green68_green_68_R2_H1_R1.H2` via
the Hilbert function difference `Δh` of a finite point set `A ⊆ K²`, Davis's
lemma on plateaus `Δh(n) = Δh(n + 1) = d` (proved via linear syzygies of
`(X₀, X₁)^r`, base change to `FractionRing (Polynomial K)`, and descent of
common divisors), `plane_dimension`, `plane_bezout`, and strong induction on `m`.
-/

namespace OMA.Green68R1H1R2H2Proof

open MvPolynomial Finset Module
open scoped Classical

noncomputable section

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

private lemma linear_factors_bezout {K : Type*} [Field K] (B : Finset (Fin 2 → K)) (a : Fin 2 → K) (ha : a ∉ B) :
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

private theorem plane_bezout {K : Type*} [Field K] (F P : MvPolynomial (Fin 2) K) (hF : Prime F) (hP : ¬ F ∣ P)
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
    have sep (z : Z) := linear_factors_bezout (Z.erase z.1) z.1 (notMem_erase _ _)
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

section BasicFin2

variable {K : Type*} [Field K]

private def exp2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
private lemma exp2_zero (a b : ℕ) : exp2 a b 0 = a := by simp [exp2]

@[simp]
private lemma exp2_one (a b : ℕ) : exp2 a b 1 = b := by simp [exp2]

private lemma eq_exp2 (m : Fin 2 →₀ ℕ) : m = exp2 (m 0) (m 1) := by
  ext i; fin_cases i <;> simp [exp2]

private lemma finsupp_sum_fin2 (m : Fin 2 →₀ ℕ) : m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma finsupp_degree_fin2 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_apply]
  exact finsupp_sum_fin2 m

private lemma finsupp_weight_one_fin2 (m : Fin 2 →₀ ℕ) : (Finsupp.weight 1) m = m 0 + m 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  simp

private lemma totalDegree_le_iff_fin2 {P : MvPolynomial (Fin 2) K} {d : ℕ} :
    P.totalDegree ≤ d ↔ ∀ m ∈ P.support, m 0 + m 1 ≤ d := by
  simp only [MvPolynomial.totalDegree, Finset.sup_le_iff, finsupp_sum_fin2]

private lemma le_totalDegree_fin2 {P : MvPolynomial (Fin 2) K} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree :=
  totalDegree_le_iff_fin2.mp le_rfl m hm

private lemma totalDegree_map_le {L : Type*} [Field L] (f : K →+* L)
    (P : MvPolynomial (Fin 2) K) : (P.map f).totalDegree ≤ P.totalDegree := by
  rw [totalDegree_le_iff_fin2]
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
  exact le_totalDegree_fin2 (MvPolynomial.mem_support_iff.mpr fun h => hm (by rw [h, map_zero]))

private lemma isUnit_iff_totalDegree_eq_zero {P : MvPolynomial (Fin 2) K} :
    IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 := by
  constructor
  · intro hU
    refine ⟨hU.ne_zero, ?_⟩
    obtain ⟨Q, hQ⟩ := hU.exists_right_inv
    have hQ0 : Q ≠ 0 := by intro h; simp [h] at hQ
    have h1 : (P * Q).totalDegree = 0 := by rw [hQ, MvPolynomial.totalDegree_one]
    rw [MvPolynomial.totalDegree_mul_of_isDomain hU.ne_zero hQ0] at h1
    omega
  · rintro ⟨hP0, hdeg⟩
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg
    have hc0 : MvPolynomial.coeff 0 P ≠ 0 := by
      intro h; rw [h, map_zero] at hdeg; exact hP0 hdeg
    rw [hdeg]
    exact (IsUnit.mk0 _ hc0).map MvPolynomial.C

private lemma totalDegree_pos_of_irreducible {P : MvPolynomial (Fin 2) K} (hP : Irreducible P) :
    0 < P.totalDegree := by
  by_contra h
  exact hP.not_isUnit (isUnit_iff_totalDegree_eq_zero.mpr ⟨hP.ne_zero, by omega⟩)

private lemma exists_irreducible_factors {P : MvPolynomial (Fin 2) K} (hP0 : P ≠ 0) :
    ∃ (u : MvPolynomial (Fin 2) K) (L : List (MvPolynomial (Fin 2) K)),
      IsUnit u ∧ u * L.prod = P ∧ (∀ F ∈ L, Irreducible F) ∧
      (L.map MvPolynomial.totalDegree).sum = P.totalDegree := by
  generalize hd : P.totalDegree = d
  induction d using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases hU : IsUnit P
    · refine ⟨P, [], hU, by simp, by simp, ?_⟩
      simp only [List.map_nil, List.sum_nil]
      rw [← hd, (isUnit_iff_totalDegree_eq_zero.mp hU).2]
    · by_cases hirr : Irreducible P
      · exact ⟨1, [P], isUnit_one, by simp, by simp [hirr], by simp [hd]⟩
      · have hfac : ∃ A B, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          rw [irreducible_iff] at hirr
          push Not at hirr
          exact hirr hU
        obtain ⟨A, B, rfl, hAnu, hBnu⟩ := hfac
        have hA0 : A ≠ 0 := left_ne_zero_of_mul hP0
        have hB0 : B ≠ 0 := right_ne_zero_of_mul hP0
        have hApos : 0 < A.totalDegree := by
          by_contra h
          exact hAnu (isUnit_iff_totalDegree_eq_zero.mpr ⟨hA0, by omega⟩)
        have hBpos : 0 < B.totalDegree := by
          by_contra h
          exact hBnu (isUnit_iff_totalDegree_eq_zero.mpr ⟨hB0, by omega⟩)
        have hsum : A.totalDegree + B.totalDegree = d := by
          rw [← MvPolynomial.totalDegree_mul_of_isDomain hA0 hB0, hd]
        obtain ⟨uA, LA, huA, hLA_prod, hLA_irr, hLA_deg⟩ :=
          ih A.totalDegree (by omega) hA0 rfl
        obtain ⟨uB, LB, huB, hLB_prod, hLB_irr, hLB_deg⟩ :=
          ih B.totalDegree (by omega) hB0 rfl
        refine ⟨uA * uB, LA ++ LB, huA.mul huB, ?_, ?_, ?_⟩
        · rw [List.prod_append]
          calc
            uA * uB * (LA.prod * LB.prod) = (uA * LA.prod) * (uB * LB.prod) := by ring
            _ = A * B := by rw [hLA_prod, hLB_prod]
        · intro Q hQ
          rcases List.mem_append.mp hQ with h | h
          · exact hLA_irr Q h
          · exact hLB_irr Q h
        · rw [List.map_append, List.sum_append, hLA_deg, hLB_deg, hsum]

private lemma prime_dvd_list_prod {F : MvPolynomial (Fin 2) K} (hF : Prime F) :
    ∀ {L : List (MvPolynomial (Fin 2) K)}, F ∣ L.prod → ∃ G ∈ L, F ∣ G := by
  intro L
  induction L with
  | nil =>
    intro h
    exact (hF.not_isUnit (isUnit_of_dvd_one h)).elim
  | cons G L ih =>
    intro h
    rw [List.prod_cons] at h
    rcases hF.dvd_or_dvd h with hG | hL
    · exact ⟨G, List.mem_cons_self .., hG⟩
    · obtain ⟨H, hHmem, hFH⟩ := ih hL
      exact ⟨H, List.mem_cons_of_mem _ hHmem, hFH⟩

private lemma card_filter_prod_le {A : Finset (Fin 2 → K)}
    (L : List (MvPolynomial (Fin 2) K)) :
    (A.filter fun x => eval x L.prod = 0).card ≤
      (L.map fun F => (A.filter fun x => eval x F = 0).card).sum := by
  induction L with
  | nil => simp
  | cons F L ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, map_mul, mul_eq_zero]
    have hsub : (A.filter fun x => eval x F = 0 ∨ eval x L.prod = 0) ⊆
        (A.filter fun x => eval x F = 0) ∪ (A.filter fun x => eval x L.prod = 0) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hx.2 with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨hx.1, h⟩
    calc
      (A.filter fun x => eval x F = 0 ∨ eval x L.prod = 0).card
        ≤ ((A.filter fun x => eval x F = 0) ∪ (A.filter fun x => eval x L.prod = 0)).card :=
          Finset.card_le_card hsub
      _ ≤ (A.filter fun x => eval x F = 0).card + (A.filter fun x => eval x L.prod = 0).card :=
          Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left ih _

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma eval_ne_zero_of_isUnit {u : MvPolynomial (Fin 2) K} (hu : IsUnit u)
    (x : Fin 2 → K) : eval x u ≠ 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  intro h0
  have h1 := congrArg (eval x) hv
  rw [map_mul, h0, zero_mul, map_one] at h1
  exact zero_ne_one h1

private lemma bezout_coprime {P Q : MvPolynomial (Fin 2) K} (hP0 : P ≠ 0)
    (hcop : ∀ F, Irreducible F → F ∣ P → ¬ F ∣ Q)
    (Z : Finset (Fin 2 → K))
    (zP : ∀ z ∈ Z, eval z P = 0) (zQ : ∀ z ∈ Z, eval z Q = 0) :
    Z.card ≤ P.totalDegree * Q.totalDegree := by
  obtain ⟨u, L, hu, hprod, hirr, hdeg⟩ := exists_irreducible_factors hP0
  have hZeq : Z = Z.filter (fun z => eval z L.prod = 0) := by
    ext z
    simp only [Finset.mem_filter]
    refine ⟨fun hz => ⟨hz, ?_⟩, fun h => h.1⟩
    have h0 := zP z hz
    rw [← hprod, map_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (eval_ne_zero_of_isUnit hu z)
  have hsum_le : ∀ (L' : List (MvPolynomial (Fin 2) K)),
      (∀ F ∈ L', Irreducible F ∧ ¬ F ∣ Q) →
      (L'.map fun F => (Z.filter fun z => eval z F = 0).card).sum ≤
        (L'.map MvPolynomial.totalDegree).sum * Q.totalDegree := by
    intro L' hL'
    induction L' with
    | nil => simp
    | cons F L' ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      have hF := hL' F (List.mem_cons_self ..)
      have hb : (Z.filter fun z => eval z F = 0).card ≤ F.totalDegree * Q.totalDegree :=
        plane_bezout F Q (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF.1) hF.2
          (Z.filter fun z => eval z F = 0)
          (fun z hz => (Finset.mem_filter.mp hz).2)
          (fun z hz => zQ z (Finset.mem_filter.mp hz).1)
      exact Nat.add_le_add hb (ih fun G hG => hL' G (List.mem_cons_of_mem _ hG))
  calc
    Z.card = (Z.filter fun z => eval z L.prod = 0).card := by rw [← hZeq]
    _ ≤ (L.map fun F => (Z.filter fun z => eval z F = 0).card).sum := card_filter_prod_le L
    _ ≤ (L.map MvPolynomial.totalDegree).sum * Q.totalDegree := by
      refine hsum_le L fun F hF => ⟨hirr F hF, hcop F (hirr F hF) ?_⟩
      rw [← hprod]
      exact dvd_mul_of_dvd_right (List.dvd_prod hF) u
    _ = P.totalDegree * Q.totalDegree := by rw [hdeg]

private lemma dvd_of_coprime_dvd_mul {P Q V : MvPolynomial (Fin 2) K} (hP0 : P ≠ 0)
    (hcop : ∀ F, Irreducible F → F ∣ P → ¬ F ∣ Q) (hdvd : P ∣ V * Q) : P ∣ V := by
  obtain ⟨u, L, hu, hprod, hirr, _⟩ := exists_irreducible_factors hP0
  rw [← hprod] at hcop hdvd ⊢
  have hdvdL : L.prod ∣ V * Q := (dvd_mul_left L.prod u).trans hdvd
  have haux : ∀ (L' : List (MvPolynomial (Fin 2) K)) (W : MvPolynomial (Fin 2) K),
      (∀ F ∈ L', Irreducible F ∧ ¬ F ∣ Q) → L'.prod ∣ W * Q → L'.prod ∣ W := by
    intro L'
    induction L' with
    | nil => intro W _ _; exact one_dvd W
    | cons F L' ih =>
      intro W hL' hdiv
      rw [List.prod_cons] at hdiv ⊢
      have hF := hL' F (List.mem_cons_self ..)
      have hFp : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF.1
      have hFWQ : F ∣ W * Q := (dvd_mul_right F L'.prod).trans hdiv
      have hFW : F ∣ W := (hFp.dvd_or_dvd hFWQ).resolve_right hF.2
      obtain ⟨W', rfl⟩ := hFW
      have hdiv' : L'.prod ∣ W' * Q := by
        obtain ⟨T, hT⟩ := hdiv
        refine ⟨T, ?_⟩
        apply mul_left_cancel₀ hF.1.ne_zero
        calc
          F * (W' * Q) = F * W' * Q := by ring
          _ = F * L'.prod * T := hT
          _ = F * (L'.prod * T) := by ring
      obtain ⟨T', hT'⟩ := ih W' (fun G hG => hL' G (List.mem_cons_of_mem _ hG)) hdiv'
      exact ⟨T', by rw [hT']; ring⟩
  have hLV : L.prod ∣ V := haux L V (fun F hF => ⟨hirr F hF, hcop F (hirr F hF)
    (dvd_mul_of_dvd_right (List.dvd_prod hF) u)⟩) hdvdL
  exact hu.mul_left_dvd.mpr hLV

private lemma exists_max_common_divisor (P₁ P₂ : MvPolynomial (Fin 2) K)
    (hP₁ : P₁ ≠ 0) :
    ∃ G Q₁ Q₂ : MvPolynomial (Fin 2) K,
      P₁ = G * Q₁ ∧ P₂ = G * Q₂ ∧ ∀ F, Irreducible F → F ∣ Q₁ → ¬ F ∣ Q₂ := by
  let HasDeg (k : ℕ) : Prop := ∃ G : MvPolynomial (Fin 2) K, G ∣ P₁ ∧ G ∣ P₂ ∧ G.totalDegree = k
  have h0 : HasDeg 0 := ⟨1, one_dvd P₁, one_dvd P₂, MvPolynomial.totalDegree_one⟩
  let m := Nat.findGreatest HasDeg P₁.totalDegree
  have hm : HasDeg m := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨G, hG1, hG2, hGdeg⟩ := hm
  obtain ⟨Q₁, hQ₁⟩ := hG1
  obtain ⟨Q₂, hQ₂⟩ := hG2
  refine ⟨G, Q₁, Q₂, hQ₁, hQ₂, ?_⟩
  intro F hF hFQ₁ hFQ₂
  have hG0 : G ≠ 0 := by intro h; rw [h, zero_mul] at hQ₁; exact hP₁ hQ₁
  have hGF1 : G * F ∣ P₁ := by
    obtain ⟨R₁, rfl⟩ := hFQ₁
    exact ⟨R₁, by rw [hQ₁]; ring⟩
  have hGF2 : G * F ∣ P₂ := by
    obtain ⟨R₂, rfl⟩ := hFQ₂
    exact ⟨R₂, by rw [hQ₂]; ring⟩
  have hGFdeg : (G * F).totalDegree = m + F.totalDegree := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain hG0 hF.ne_zero, hGdeg]
  have hGFle : (G * F).totalDegree ≤ P₁.totalDegree :=
    MvPolynomial.totalDegree_le_of_dvd_of_isDomain hGF1 hP₁
  have hmax : m + F.totalDegree ≤ m :=
    Nat.le_findGreatest (hGFdeg ▸ hGFle) ⟨G * F, hGF1, hGF2, hGFdeg⟩
  have hFpos := totalDegree_pos_of_irreducible hF
  omega

private lemma linear_factors (B : Finset (Fin 2 → K)) (a : Fin 2 → K) (ha : a ∉ B) :
    ∃ F : MvPolynomial (Fin 2) K,
      F.totalDegree ≤ B.card ∧ eval a F ≠ 0 ∧ ∀ b ∈ B, eval b F = 0 := by
  have diff : ∀ b ∈ B, ∃ i, a i ≠ b i := by
    intro b hb
    by_contra! h
    exact ha ((funext h).symm ▸ hb)
  choose! i hi using diff
  let L : (Fin 2 → K) → MvPolynomial (Fin 2) K := fun b => X (i b) - C (b (i b))
  refine ⟨∏ b ∈ B, L b, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ b ∈ B, (L b).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _b ∈ B, 1 := sum_le_sum fun b _ =>
        (totalDegree_sub_C_le _ _).trans (by simp)
      _ = B.card := by simp
  · rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun b hb => ?_
    simp only [L, eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hi b hb)
  · intro b hb
    rw [eval_prod]
    exact prod_eq_zero hb (by simp [L])

private lemma eval_map_comp {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : Fin 2 → R) (P : MvPolynomial (Fin 2) R) :
    eval (f ∘ x) (P.map f) = f (eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma finrank_map_of_inj {R M N : Type*} [DivisionRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Injective f) (W : Submodule R M) :
    finrank R (W.map f) = finrank R W := by
  have hrange : W.map f = LinearMap.range (f.comp W.subtype) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
      Submodule.coe_subtype, Subtype.exists]
    tauto
  rw [hrange]
  exact LinearMap.finrank_range_of_inj (hf.comp Subtype.val_injective)

private lemma finrank_map_subtype_eq {R M : Type*} [DivisionRing R]
    [AddCommGroup M] [Module R M] (p : Submodule R M) (q : Submodule R p) :
    finrank R (q.map p.subtype) = finrank R q :=
  finrank_map_of_inj (f := p.subtype) Subtype.val_injective q

private lemma totalDegree_list_prod_eq {L : List (MvPolynomial (Fin 2) K)}
    (hL : ∀ F ∈ L, F ≠ 0) :
    L.prod.totalDegree = (L.map MvPolynomial.totalDegree).sum := by
  induction L with
  | nil => simp
  | cons F L ih =>
    have hF0 : F ≠ 0 := hL F (List.mem_cons_self ..)
    have hL0 : L.prod ≠ 0 := List.prod_ne_zero (fun h => hL 0 (List.mem_cons_of_mem _ h) rfl)
    rw [List.prod_cons, List.map_cons, List.sum_cons,
      MvPolynomial.totalDegree_mul_of_isDomain hF0 hL0,
      ih (fun G hG => hL G (List.mem_cons_of_mem _ hG))]

private lemma sum_zipWith_map_mul_left {R : Type*} [CommRing R] (c : R) :
    ∀ (U L : List R),
      (List.zipWith (· * ·) (U.map (c * ·)) L).sum = c * (List.zipWith (· * ·) U L).sum := by
  intro U
  induction U with
  | nil => intro L; simp
  | cons u U ih =>
    intro L
    cases L with
    | nil => simp
    | cons q L =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, mul_add, mul_assoc]
      rw [ih L]

private lemma exists_mem_eval_zero_of_prod_zero {x : Fin 2 → K} :
    ∀ {L : List (MvPolynomial (Fin 2) K)}, eval x L.prod = 0 → ∃ F ∈ L, eval x F = 0 := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons F L ih =>
    intro h
    rw [List.prod_cons, eval_mul, mul_eq_zero] at h
    rcases h with hF | hL
    · exact ⟨F, List.mem_cons_self .., hF⟩
    · obtain ⟨Q, hQ, hQx⟩ := ih hL
      exact ⟨Q, List.mem_cons_of_mem _ hQ, hQx⟩

private lemma eval_prod_ne_zero_of_forall {x : Fin 2 → K} :
    ∀ {L : List (MvPolynomial (Fin 2) K)}, (∀ F ∈ L, eval x F ≠ 0) → eval x L.prod ≠ 0 := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons F L ih =>
    intro h
    rw [List.prod_cons, eval_mul]
    exact mul_ne_zero (h F (List.mem_cons_self ..)) (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

private lemma sum_map_filter_split {α : Type*} (f : α → ℕ) (p : α → Bool) :
    ∀ L : List α,
      ((L.filter p).map f).sum + ((L.filter (fun x => !p x)).map f).sum = (L.map f).sum := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      omega

private lemma sum_map_mul_right {α : Type*} (f : α → ℕ) (c : ℕ) :
    ∀ L : List α, (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih => simp [add_mul, ih]

private lemma sum_map_le_sum_map {α : Type*} {f g : α → ℕ} :
    ∀ {L : List α}, (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons x L ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma sum_map_lt_sum_map {α : Type*} {f g : α → ℕ} :
    ∀ {L : List α}, L ≠ [] → (∀ x ∈ L, f x < g x) → (L.map f).sum < (L.map g).sum := by
  intro L
  induction L with
  | nil => intro h; exact (h rfl).elim
  | cons x L ih =>
    intro _ h
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    cases L with
    | nil => simpa using hx
    | cons y L' =>
      have hrest := ih (List.cons_ne_nil _ _) (fun z hz => h z (List.mem_cons_of_mem _ hz))
      omega

private lemma forall_eq_of_le_of_sum_ge {α : Type*} {f g : α → ℕ} :
    ∀ {L : List α}, (∀ x ∈ L, f x ≤ g x) → (L.map g).sum ≤ (L.map f).sum →
      ∀ x ∈ L, f x = g x := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    intro hle hge y hy
    simp only [List.map_cons, List.sum_cons] at hge
    have hx := hle x (List.mem_cons_self ..)
    have hL := sum_map_le_sum_map (L := L) (fun z hz => hle z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.mp hy with rfl | hyL
    · omega
    · exact ih (fun z hz => hle z (List.mem_cons_of_mem _ hz)) (by omega) y hyL

end BasicFin2

section HomogeneousAlgebra

variable (K : Type*) [Field K]

private abbrev V (n : ℕ) : Submodule K (MvPolynomial (Fin 2) K) :=
  restrictTotalDegree (Fin 2) K n

private abbrev Hhom (n : ℕ) : Submodule K (MvPolynomial (Fin 2) K) :=
  homogeneousSubmodule (Fin 2) K n

private abbrev lead (n : ℕ) : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  homogeneousComponent n

private lemma mem_V_iff {n : ℕ} {P : MvPolynomial (Fin 2) K} :
    P ∈ V K n ↔ P.totalDegree ≤ n :=
  mem_restrictTotalDegree (Fin 2) n P

private lemma V_mono {m n : ℕ} (h : m ≤ n) : V K m ≤ V K n := by
  intro P hP
  exact (mem_V_iff K).mpr (((mem_V_iff K).mp hP).trans h)

private lemma Hhom_le_V (n : ℕ) : Hhom K n ≤ V K n := by
  intro P hP
  rw [mem_V_iff, totalDegree_le_iff_fin2]
  intro m hm
  have hdeg : (Finsupp.weight 1) m = n := hP (MvPolynomial.mem_support_iff.mp hm)
  rw [finsupp_weight_one_fin2] at hdeg
  omega

private instance finiteDimensional_V (n : ℕ) : FiniteDimensional K (V K n) := by
  let S : Finset (MvPolynomial (Fin 2) K) :=
    ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun q => q.1 + q.2 ≤ n).image
      fun q => MvPolynomial.monomial (exp2 q.1 q.2) (1 : K)
  have hle : V K n ≤ Submodule.span K (S : Set (MvPolynomial (Fin 2) K)) := by
    intro P hP
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdeg : m 0 + m 1 ≤ n :=
      (le_totalDegree_fin2 hm).trans ((mem_V_iff K).mp hP)
    have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m P) =
        MvPolynomial.coeff m P • MvPolynomial.monomial (exp2 (m 0) (m 1)) (1 : K) := by
      rw [← eq_exp2 m, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m 0, m 1),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hdeg⟩, rfl⟩)
  have : FiniteDimensional K (Submodule.span K (S : Set (MvPolynomial (Fin 2) K))) :=
    FiniteDimensional.span_of_finite K S.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

private instance finiteDimensional_Hhom (n : ℕ) : FiniteDimensional K (Hhom K n) :=
  Submodule.finiteDimensional_of_le (Hhom_le_V K n)

private lemma finrank_V_succ (n : ℕ) :
    finrank K (V K (n + 1)) = finrank K (V K n) + (n + 2) := by
  dsimp only [V]
  have h1 := plane_dimension K n
  have h2 := plane_dimension K (n + 1)
  have hpoly : (n + 1 + 1) * (n + 1 + 2) = (n + 1) * (n + 2) + 2 * (n + 2) := by ring
  omega

private lemma finrank_V_zero : finrank K (V K 0) = 1 := by
  dsimp only [V]
  have h := plane_dimension K 0
  omega

private lemma lead_mem_Hhom (n : ℕ) (P : MvPolynomial (Fin 2) K) :
    lead K n P ∈ Hhom K n :=
  MvPolynomial.homogeneousComponent_isHomogeneous n P

private lemma lead_eq_self_of_mem_Hhom {n : ℕ} {P : MvPolynomial (Fin 2) K}
    (hP : P ∈ Hhom K n) : lead K n P = P := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · by_contra hne
    have hw := hP (Ne.symm hne)
    rw [finsupp_weight_one_fin2] at hw
    rw [finsupp_degree_fin2] at h
    exact h hw

private lemma lead_eq_zero_iff_mem_V {n : ℕ} {P : MvPolynomial (Fin 2) K}
    (hP : P ∈ V K (n + 1)) : lead K (n + 1) P = 0 ↔ P ∈ V K n := by
  constructor
  · intro h0
    rw [mem_V_iff, totalDegree_le_iff_fin2]
    intro m hm
    have hle : m 0 + m 1 ≤ n + 1 := (le_totalDegree_fin2 hm).trans ((mem_V_iff K).mp hP)
    have hne : m 0 + m 1 ≠ n + 1 := by
      intro heq
      have hc := congrArg (MvPolynomial.coeff m) h0
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by rw [finsupp_degree_fin2]; exact heq),
        MvPolynomial.coeff_zero] at hc
      exact (MvPolynomial.mem_support_iff.mp hm) hc
    omega
  · intro hPn
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with h
    · by_contra hne
      have hle := (le_totalDegree_fin2 (MvPolynomial.mem_support_iff.mpr hne)).trans
        ((mem_V_iff K).mp hPn)
      rw [finsupp_degree_fin2] at h
      omega
    · rfl

private lemma lead_zero_eq_self {P : MvPolynomial (Fin 2) K} (hP : P ∈ V K 0) :
    lead K 0 P = P := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · by_contra hne
    have hle := (le_totalDegree_fin2 (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))).trans
      ((mem_V_iff K).mp hP)
    rw [finsupp_degree_fin2] at h
    omega

private lemma lead_mul_of_mem_V {a b : ℕ} {P Q : MvPolynomial (Fin 2) K}
    (hP : P ∈ V K a) (hQ : Q ∈ V K b) :
    lead K (a + b) (P * Q) = lead K a P * lead K b Q := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul]
  split_ifs with hμ
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_eq : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx_sum : (x.1 0 + x.1 1) + (x.2 0 + x.2 1) = a + b := by
      rw [finsupp_degree_fin2] at hμ
      have h0 : x.1 0 + x.2 0 = μ 0 := by rw [← hx_eq, Finsupp.add_apply]
      have h1 : x.1 1 + x.2 1 = μ 1 := by rw [← hx_eq, Finsupp.add_apply]
      omega
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases hc1 : MvPolynomial.coeff x.1 P = 0
    · simp [hc1]
    · by_cases hc2 : MvPolynomial.coeff x.2 Q = 0
      · simp [hc2]
      · have hd1 : x.1 0 + x.1 1 ≤ a :=
          (le_totalDegree_fin2 (MvPolynomial.mem_support_iff.mpr hc1)).trans ((mem_V_iff K).mp hP)
        have hd2 : x.2 0 + x.2 1 ≤ b :=
          (le_totalDegree_fin2 (MvPolynomial.mem_support_iff.mpr hc2)).trans ((mem_V_iff K).mp hQ)
        rw [if_pos (by rw [finsupp_degree_fin2]; omega),
          if_pos (by rw [finsupp_degree_fin2]; omega)]
  · symm
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx_eq : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      apply hμ
      rw [finsupp_degree_fin2] at h1 h2 ⊢
      have h0 : x.1 0 + x.2 0 = μ 0 := by rw [← hx_eq, Finsupp.add_apply]
      have h1' : x.1 1 + x.2 1 = μ 1 := by rw [← hx_eq, Finsupp.add_apply]
      omega
    · simp
    · simp
    · simp

private lemma finrank_Hhom (n : ℕ) : finrank K (Hhom K n) = n + 1 := by
  cases n with
  | zero =>
    have heq : Hhom K 0 = V K 0 := by
      apply le_antisymm (Hhom_le_V K 0)
      intro P hP
      rw [← lead_zero_eq_self K hP]
      exact lead_mem_Hhom K 0 P
    rw [heq, finrank_V_zero]
  | succ n =>
    let f : V K (n + 1) →ₗ[K] MvPolynomial (Fin 2) K :=
      (lead K (n + 1)).comp (V K (n + 1)).subtype
    have hker : LinearMap.ker f = (V K n).comap (V K (n + 1)).subtype := by
      ext ⟨P, hP⟩
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mem_comap, f]
      exact lead_eq_zero_iff_mem_V K hP
    have hrange : LinearMap.range f = Hhom K (n + 1) := by
      apply le_antisymm
      · rintro _ ⟨⟨P, _⟩, rfl⟩
        exact lead_mem_Hhom K (n + 1) P
      · intro P hP
        exact ⟨⟨P, Hhom_le_V K (n + 1) hP⟩, lead_eq_self_of_mem_Hhom K hP⟩
    have hker_rank : finrank K (LinearMap.ker f) = finrank K (V K n) := by
      rw [hker]
      have hmap : ((V K n).comap (V K (n + 1)).subtype).map (V K (n + 1)).subtype = V K n := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype,
          inf_eq_right.mpr (V_mono K (Nat.le_succ n))]
      conv_rhs => rw [← hmap]
      exact (finrank_map_subtype_eq (V K (n + 1)) _).symm
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker_rank, finrank_V_succ] at hrn
    omega

private lemma mul_X_mem_Hhom {n : ℕ} {P : MvPolynomial (Fin 2) K}
    (hP : P ∈ Hhom K n) (i : Fin 2) : X i * P ∈ Hhom K (n + 1) := by
  have hXi : (X i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K i
  simpa [add_comm] using hXi.mul hP

private lemma coeff_X_mul_add_single {P : MvPolynomial (Fin 2) K} (i : Fin 2) (m : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff (m + Finsupp.single i 1) (X i * P) = MvPolynomial.coeff m P := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul', if_pos le_add_self,
    add_tsub_cancel_right, one_mul]

private lemma exists_div_X {P : MvPolynomial (Fin 2) K} (i : Fin 2)
    (h : ∀ m ∈ P.support, 1 ≤ m i) :
    ∃ Q : MvPolynomial (Fin 2) K,
      P = X i * Q ∧ (∀ n, P ∈ Hhom K (n + 1) → Q ∈ Hhom K n) := by
  let Q : MvPolynomial (Fin 2) K :=
    ∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single i 1) (MvPolynomial.coeff m P)
  have hPQ : X i * Q = P := by
    rw [Finset.mul_sum]
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hexp : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
      apply Finsupp.ext; intro j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; have := h m hm; simp only [ite_true]; omega
      · simp [hji]
    rw [hexp]
  refine ⟨Q, hPQ.symm, ?_⟩
  intro n hPn m hm
  have hQcoeff : MvPolynomial.coeff m Q = MvPolynomial.coeff (m + Finsupp.single i 1) P := by
    have h1 := congrArg (MvPolynomial.coeff (m + Finsupp.single i 1)) hPQ
    rw [coeff_X_mul_add_single] at h1
    exact h1
  rw [hQcoeff] at hm
  have hdeg := hPn hm
  rw [finsupp_weight_one_fin2] at hdeg ⊢
  fin_cases i <;> (simp at hdeg; omega)

private lemma coeff_X_mul_eq {P : MvPolynomial (Fin 2) K} (i : Fin 2) (m : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff m (X i * P) =
      if 1 ≤ m i then MvPolynomial.coeff (m - Finsupp.single i 1) P else 0 := by
  by_cases hi : 1 ≤ m i
  · rw [if_pos hi]
    have hm : m = m - Finsupp.single i 1 + Finsupp.single i 1 := by
      apply Finsupp.ext; intro j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; simp only [ite_true]; omega
      · simp [hji]
    conv_lhs => rw [hm]
    rw [coeff_X_mul_add_single]
  · rw [if_neg hi, MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
    rw [if_neg]
    intro hle
    have := hle i
    simp at this
    omega

private lemma support_X_mul {P : MvPolynomial (Fin 2) K} (i : Fin 2) :
    (X i * P).support = P.support.image (fun m => m + Finsupp.single i 1) := by
  ext m
  simp only [MvPolynomial.mem_support_iff, Finset.mem_image, coeff_X_mul_eq]
  constructor
  · intro h
    split_ifs at h with hi
    · refine ⟨m - Finsupp.single i 1, h, ?_⟩
      apply Finsupp.ext; intro j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; simp only [ite_true]; omega
      · simp [hji]
    · exact (h rfl).elim
  · rintro ⟨m', hm', rfl⟩
    have hi : 1 ≤ (m' + Finsupp.single i 1 : Fin 2 →₀ ℕ) i := by simp
    rw [if_pos hi]
    have hsub : m' + Finsupp.single i 1 - Finsupp.single i 1 = m' := by
      apply Finsupp.ext; intro j; simp
    rwa [hsub]

private abbrev XY (W : Submodule K (MvPolynomial (Fin 2) K)) :
    Submodule K (MvPolynomial (Fin 2) K) :=
  W.map (LinearMap.mulLeft K (X 0)) ⊔ W.map (LinearMap.mulLeft K (X 1))

private lemma XY_Hhom (n : ℕ) : XY K (Hhom K n) = Hhom K (n + 1) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨P, hP, rfl⟩; exact mul_X_mem_Hhom K hP 0
    · rintro _ ⟨P, hP, rfl⟩; exact mul_X_mem_Hhom K hP 1
  · intro P hP
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdeg : m 0 + m 1 = n + 1 := by
      rw [← finsupp_weight_one_fin2]
      exact hP (MvPolynomial.mem_support_iff.mp hm)
    by_cases h0 : 1 ≤ m 0
    · refine Submodule.mem_sup_left ?_
      refine ⟨MvPolynomial.monomial (m - Finsupp.single 0 1) (MvPolynomial.coeff m P), ?_, ?_⟩
      · apply MvPolynomial.isHomogeneous_monomial
        rw [finsupp_degree_fin2]
        simp; omega
      · change X 0 * MvPolynomial.monomial (m - Finsupp.single 0 1) (MvPolynomial.coeff m P) = _
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        have hexp : Finsupp.single 0 1 + (m - Finsupp.single 0 1) = m := by
          apply Finsupp.ext; intro j; fin_cases j
          · simp; omega
          · simp
        rw [hexp]
    · refine Submodule.mem_sup_right ?_
      refine ⟨MvPolynomial.monomial (m - Finsupp.single 1 1) (MvPolynomial.coeff m P), ?_, ?_⟩
      · apply MvPolynomial.isHomogeneous_monomial
        rw [finsupp_degree_fin2]
        simp; omega
      · change X 1 * MvPolynomial.monomial (m - Finsupp.single 1 1) (MvPolynomial.coeff m P) = _
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        have hexp : Finsupp.single 1 1 + (m - Finsupp.single 1 1) = m := by
          apply Finsupp.ext; intro j; fin_cases j
          · simp
          · simp; omega
        rw [hexp]

private lemma XY_le_Hhom {n : ℕ} {W : Submodule K (MvPolynomial (Fin 2) K)} (hW : W ≤ Hhom K n) :
    XY K W ≤ Hhom K (n + 1) := by
  refine sup_le ?_ ?_
  · rintro _ ⟨P, hP, rfl⟩; exact mul_X_mem_Hhom K (hW hP) 0
  · rintro _ ⟨P, hP, rfl⟩; exact mul_X_mem_Hhom K (hW hP) 1

private lemma finrank_map_mulLeft {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0)
    (W : Submodule K (MvPolynomial (Fin 2) K)) :
    finrank K (W.map (LinearMap.mulLeft K P)) = finrank K W :=
  finrank_map_of_inj (fun _ _ hab => mul_left_cancel₀ hP hab) W

/-- Lemma A (Bivariate shift growth): for any nonzero subspace `W ≤ Hhom K n`,
`dim(X₀ W + X₁ W) ≥ dim W + 1`. -/
private lemma finrank_XY_gt {n : ℕ} {W : Submodule K (MvPolynomial (Fin 2) K)}
    (hW : W ≤ Hhom K n) (hpos : 1 ≤ finrank K W) :
    finrank K W + 1 ≤ finrank K (XY K W) := by
  have : FiniteDimensional K W := Submodule.finiteDimensional_of_le (hW.trans (Hhom_le_V K n))
  have : FiniteDimensional K (XY K W) :=
    Submodule.finiteDimensional_of_le ((XY_le_Hhom K hW).trans (Hhom_le_V K (n + 1)))
  have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hle : finrank K W ≤ finrank K (XY K W) := by
    rw [← finrank_map_mulLeft K hX0 W]
    exact Submodule.finrank_mono le_sup_left
  by_contra hlt
  have heq : finrank K (W.map (LinearMap.mulLeft K (X 0))) = finrank K (XY K W) := by
    rw [finrank_map_mulLeft K hX0 W]; omega
  have hsub : W.map (LinearMap.mulLeft K (X 0)) = XY K W :=
    Submodule.eq_of_le_of_finrank_eq le_sup_left heq
  have hX1_le : W.map (LinearMap.mulLeft K (X 1)) ≤ W.map (LinearMap.mulLeft K (X 0)) := by
    rw [hsub]; exact le_sup_right
  have hne_W : ∃ f ∈ W, f ≠ 0 := by
    by_contra! h0
    have hbot : W = ⊥ := by
      ext f; simp only [Submodule.mem_bot]
      exact ⟨fun hf => h0 f hf, fun hf => hf.symm ▸ W.zero_mem⟩
    rw [hbot, finrank_bot] at hpos
    omega
  let HasMinX0 (k : ℕ) : Prop :=
    ∃ f ∈ W, f ≠ 0 ∧ ∃ m ∈ f.support, m 0 = k
  have hex : ∃ k, HasMinX0 k := by
    obtain ⟨f, hfW, hf0⟩ := hne_W
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hf0
    exact ⟨m 0, f, hfW, hf0, m, hm, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨f, hfW, hf0, m₀, hm₀, hm₀_eq⟩ := Nat.find_spec hex
  have hX1f : X 1 * f ∈ W.map (LinearMap.mulLeft K (X 0)) := hX1_le ⟨f, hfW, rfl⟩
  obtain ⟨g, hgW, hgf⟩ := hX1f
  change X 0 * g = X 1 * f at hgf
  have hg0 : g ≠ 0 := by
    intro h; rw [h, mul_zero] at hgf
    exact mul_ne_zero (MvPolynomial.X_ne_zero 1) hf0 hgf.symm
  have hm1_in : m₀ + Finsupp.single 1 1 ∈ (X 0 * g).support := by
    rw [hgf, support_X_mul]
    exact Finset.mem_image.mpr ⟨m₀, hm₀, rfl⟩
  rw [support_X_mul] at hm1_in
  obtain ⟨m₁, hm₁, hm₁_eq⟩ := Finset.mem_image.mp hm1_in
  have hk_lt : m₁ 0 < k₀ := by
    have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) hm₁_eq
    simp at h0
    omega
  exact Nat.find_min hex hk_lt ⟨g, hgW, hg0, m₁, hm₁, rfl⟩

/-- Lemma B (Bivariate Macaulay / Davis): if `W ≤ Hhom K n` has `dim W = r ≥ 1` and
`dim(X₀ W + X₁ W) = r + 1`, then `W = g · Hhom K (r - 1)` for some nonzero `g ∈ Hhom K (n + 1 - r)`. -/
private lemma exists_factor_of_finrank_XY_eq :
    ∀ r : ℕ, 1 ≤ r → ∀ (n : ℕ) (W : Submodule K (MvPolynomial (Fin 2) K)),
      W ≤ Hhom K n → finrank K W = r → finrank K (XY K W) = r + 1 →
      ∃ g ∈ Hhom K (n + 1 - r), g ≠ 0 ∧
        W = (Hhom K (r - 1)).map (LinearMap.mulLeft K g) := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    intro n W hW hdim hXY
    have : FiniteDimensional K W := Submodule.finiteDimensional_of_le (hW.trans (Hhom_le_V K n))
    have : FiniteDimensional K (XY K W) :=
      Submodule.finiteDimensional_of_le ((XY_le_Hhom K hW).trans (Hhom_le_V K (n + 1)))
    have hr_le : r + 1 ≤ n + 1 := by
      have := Submodule.finrank_mono hW
      rw [hdim, finrank_Hhom] at this
      exact this
    by_cases hr0 : r = 0
    · subst hr0
      have hne : ∃ g ∈ W, g ≠ 0 := by
        by_contra! h0
        have hbot : W = ⊥ := by
          ext x; simp only [Submodule.mem_bot]
          exact ⟨fun hx => h0 x hx, fun hx => hx.symm ▸ W.zero_mem⟩
        rw [hbot, finrank_bot] at hdim; omega
      obtain ⟨g, hgW, hg0⟩ := hne
      refine ⟨g, hW hgW, hg0, ?_⟩
      have hsub : (Hhom K 0).map (LinearMap.mulLeft K g) ≤ W := by
        rintro _ ⟨c, hc, rfl⟩
        have hcV : c ∈ V K 0 := Hhom_le_V K 0 hc
        have hcC : c = C (MvPolynomial.coeff 0 c) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero ((mem_V_iff K).mp hcV))
        change g * c ∈ W
        rw [hcC, mul_comm, ← MvPolynomial.smul_eq_C_mul]
        exact W.smul_mem _ hgW
      have hrank : finrank K ((Hhom K 0).map (LinearMap.mulLeft K g)) = finrank K W := by
        rw [finrank_map_mulLeft K hg0, finrank_Hhom, hdim]
      exact (Submodule.eq_of_le_of_finrank_eq hsub hrank).symm
    · have hr1 : 1 ≤ r := by omega
      have hn1 : 1 ≤ n := by omega
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn1
      let W' : Submodule K (MvPolynomial (Fin 2) K) :=
        { carrier := { h | h ∈ Hhom K n' ∧ X 0 * h ∈ W ∧ X 1 * h ∈ W }
          add_mem' := fun {a b} ha hb => ⟨(Hhom K n').add_mem ha.1 hb.1,
            by rw [mul_add]; exact W.add_mem ha.2.1 hb.2.1,
            by rw [mul_add]; exact W.add_mem ha.2.2 hb.2.2⟩
          zero_mem' := ⟨(Hhom K n').zero_mem, by simp, by simp⟩
          smul_mem' := fun c {a} ha => ⟨(Hhom K n').smul_mem c ha.1,
            by rw [mul_smul_comm]; exact W.smul_mem c ha.2.1,
            by rw [mul_smul_comm]; exact W.smul_mem c ha.2.2⟩ }
      have hW'_le : W' ≤ Hhom K n' := fun h hh => hh.1
      have : FiniteDimensional K W' :=
        Submodule.finiteDimensional_of_le (hW'_le.trans (Hhom_le_V K n'))
      have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 0
      have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 1
      let M0 := W.map (LinearMap.mulLeft K (X 0))
      let M1 := W.map (LinearMap.mulLeft K (X 1))
      have : FiniteDimensional K M0 := Submodule.finiteDimensional_of_le (le_sup_left : M0 ≤ XY K W)
      have : FiniteDimensional K M1 := Submodule.finiteDimensional_of_le (le_sup_right : M1 ≤ XY K W)
      have hmap_eq : W'.map (LinearMap.mulLeft K (X 0 * X 1)) = M0 ⊓ M1 := by
        apply le_antisymm
        · rintro _ ⟨h, hh, rfl⟩
          refine ⟨⟨X 1 * h, hh.2.2, ?_⟩, ⟨X 0 * h, hh.2.1, ?_⟩⟩
          · change X 0 * (X 1 * h) = X 0 * X 1 * h; ring
          · change X 1 * (X 0 * h) = X 0 * X 1 * h; ring
        · rintro u ⟨⟨w₀, hw₀, hu₀⟩, ⟨w₁, hw₁, hu₁⟩⟩
          change X 0 * w₀ = u at hu₀
          change X 1 * w₁ = u at hu₁
          have hdiv : ∀ m ∈ w₀.support, 1 ≤ m 1 := by
            intro m hm
            have hm' : m + Finsupp.single 0 1 ∈ (X 1 * w₁).support := by
              rw [hu₁, ← hu₀, support_X_mul]
              exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
            rw [support_X_mul] at hm'
            obtain ⟨m', _, hm'_eq⟩ := Finset.mem_image.mp hm'
            have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) hm'_eq
            simp at h1
            omega
          obtain ⟨h, hw₀_eq, hh_hom⟩ := exists_div_X K 1 hdiv
          have hX0h : X 0 * h = w₁ := by
            apply mul_left_cancel₀ hX1
            calc
              X 1 * (X 0 * h) = X 0 * (X 1 * h) := by ring
              _ = X 0 * w₀ := by rw [hw₀_eq]
              _ = X 1 * w₁ := hu₀.trans hu₁.symm
          refine ⟨h, ⟨hh_hom n' (hW hw₀), hX0h.symm ▸ hw₁, hw₀_eq.symm ▸ hw₀⟩, ?_⟩
          change X 0 * X 1 * h = u
          rw [mul_assoc, ← hw₀_eq, hu₀]
      have hdim_W' : finrank K W' = r := by
        have hinf := Submodule.finrank_sup_add_finrank_inf_eq M0 M1
        have hX01 : (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 :=
          mul_ne_zero hX0 hX1
        rw [← hmap_eq, finrank_map_mulLeft K hX01 W'] at hinf
        change finrank K (XY K W) + finrank K W' = finrank K M0 + finrank K M1 at hinf
        rw [hXY, finrank_map_mulLeft K hX0 W, finrank_map_mulLeft K hX1 W, hdim] at hinf
        omega
      have hXY'_le : XY K W' ≤ W := by
        refine sup_le ?_ ?_
        · rintro _ ⟨h, hh, rfl⟩; exact hh.2.1
        · rintro _ ⟨h, hh, rfl⟩; exact hh.2.2
      have hXY'_ge : r + 1 ≤ finrank K (XY K W') := by
        rw [← hdim_W']
        exact finrank_XY_gt K hW'_le (by omega)
      have hXY'_le_dim : finrank K (XY K W') ≤ r + 1 := by
        rw [← hdim]
        exact Submodule.finrank_mono hXY'_le
      have hXY'_dim : finrank K (XY K W') = r + 1 := le_antisymm hXY'_le_dim hXY'_ge
      have hXY'_eq : XY K W' = W :=
        Submodule.eq_of_le_of_finrank_eq hXY'_le (hXY'_dim.trans hdim.symm)
      obtain ⟨g, hg_hom, hg0, hW'_eq⟩ := ih hr1 n' W' hW'_le hdim_W' hXY'_dim
      have hdeg_eq : n' + 1 - r = n' + 1 + 1 - (r + 1) := by omega
      refine ⟨g, hdeg_eq ▸ hg_hom, hg0, ?_⟩
      rw [← hXY'_eq, hW'_eq]
      have hmul_XY : XY K ((Hhom K (r - 1)).map (LinearMap.mulLeft K g)) =
          (XY K (Hhom K (r - 1))).map (LinearMap.mulLeft K g) := by
        ext p
        simp only [XY, Submodule.mem_sup, Submodule.mem_map, LinearMap.mulLeft_apply]
        constructor
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
          refine ⟨X 0 * a + X 1 * b, ⟨X 0 * a, ⟨a, ha, rfl⟩, X 1 * b, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
          ring
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
          refine ⟨X 0 * (g * a), ⟨g * a, ⟨a, ha, rfl⟩, rfl⟩,
            X 1 * (g * b), ⟨g * b, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
          ring
      rw [hmul_XY, XY_Hhom K (r - 1)]
      have hr_eq : r - 1 + 1 = r + 1 - 1 := by omega
      rw [hr_eq]

/-- Linear syzygy lemma for `(X₀^r, X₀^{r-1} X₁, ..., X₁^r)`. -/
private lemma syzygy_power_ideal :
    ∀ (r k : ℕ) (A : Fin (r + 1) → MvPolynomial (Fin 2) K),
      (∀ i, A i ∈ Hhom K (k + 1)) →
      (∑ i : Fin (r + 1), A i * (X 0 ^ (r - i.1) * X 1 ^ i.1)) = 0 →
      ∃ C : Fin r → MvPolynomial (Fin 2) K,
        (∀ j, C j ∈ Hhom K k) ∧
        ∀ (F : Fin (r + 1) → MvPolynomial (Fin 2) K),
          (∑ i : Fin (r + 1), A i * F i) =
            ∑ j : Fin r, C j * (X 1 * F j.castSucc - X 0 * F j.succ) := by
  intro r
  induction r with
  | zero =>
    intro k A _ hsum
    rw [Fin.sum_univ_one] at hsum
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one] at hsum
    refine ⟨Fin.elim0, fun j => j.elim0, fun F => ?_⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_zero, hsum, zero_mul]
  | succ r ih =>
    intro k A hA hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub] at hsum
    have hpull : (∑ i : Fin (r + 1), A i.succ * (X 0 ^ (r - i.1) * X 1 ^ (i.1 + 1))) =
        X 1 * ∑ i : Fin (r + 1), A i.succ * (X 0 ^ (r - i.1) * X 1 ^ i.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]; ring
    rw [hpull] at hsum
    set S := ∑ i : Fin (r + 1), A i.succ * (X 0 ^ (r - i.1) * X 1 ^ i.1)
    have hdiv : ∀ m ∈ (A 0).support, 1 ≤ m 1 := by
      intro m hm
      have hterm : A 0 * X 0 ^ (r + 1) = X 1 * (-S) := by
        rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hsum
      have hm_in : m + Finsupp.single 0 (r + 1) ∈ (A 0 * X 0 ^ (r + 1)).support := by
        rw [MvPolynomial.mem_support_iff]
        have hXpow : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (r + 1) =
            MvPolynomial.monomial (Finsupp.single 0 (r + 1)) 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
            smul_eq_mul, mul_one]
        rw [hXpow, mul_comm, MvPolynomial.coeff_monomial_mul', if_pos le_add_self,
          add_tsub_cancel_right, one_mul]
        exact MvPolynomial.mem_support_iff.mp hm
      rw [hterm, support_X_mul] at hm_in
      obtain ⟨m', _, hm'_eq⟩ := Finset.mem_image.mp hm_in
      have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) hm'_eq
      simp at h1
      omega
    obtain ⟨C₀, hA0, hC₀_hom⟩ := exists_div_X K 1 hdiv
    have hC₀ : C₀ ∈ Hhom K k := hC₀_hom k (hA 0)
    have hcancel : X 0 * C₀ * X 0 ^ r + S = 0 := by
      apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := K) (1 : Fin 2))
      rw [mul_zero, mul_add]
      have h1 : X 1 * (X 0 * C₀ * X 0 ^ r) = A 0 * X 0 ^ (r + 1) := by
        rw [hA0, pow_succ']; ring
      rw [h1]
      exact hsum
    let A' : Fin (r + 1) → MvPolynomial (Fin 2) K :=
      Fin.cases (A 1 + X 0 * C₀) (fun i => A i.succ.succ)
    have hA'_hom : ∀ i, A' i ∈ Hhom K (k + 1) := by
      intro i
      refine Fin.cases ?_ ?_ i
      · exact (Hhom K (k + 1)).add_mem (hA 1) (mul_X_mem_Hhom K hC₀ 0)
      · intro j; exact hA j.succ.succ
    have hA'_sum : (∑ i : Fin (r + 1), A' i * (X 0 ^ (r - i.1) * X 1 ^ i.1)) = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [A', Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one]
      have hS' : S = A 1 * X 0 ^ r +
          ∑ i : Fin r, A i.succ.succ * (X 0 ^ (r - i.succ.1) * X 1 ^ i.succ.1) := by
        dsimp only [S]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one]
        rfl
      have : (A 1 + X 0 * C₀) * X 0 ^ r +
          ∑ i : Fin r, A i.succ.succ * (X 0 ^ (r - i.succ.1) * X 1 ^ i.succ.1) =
          X 0 * C₀ * X 0 ^ r + S := by
        rw [hS']; ring
      rw [this, hcancel]
    obtain ⟨C', hC'_hom, hC'_id⟩ := ih k A' hA'_hom hA'_sum
    refine ⟨Fin.cons C₀ C', ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · simpa using hC₀
      · intro i; simpa using hC'_hom i
    · intro F
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hF' := hC'_id (fun i => F i.succ)
      rw [Fin.sum_univ_succ] at hF'
      simp only [A', Fin.cases_zero, Fin.cases_succ] at hF'
      have h10 : (Fin.succ (0 : Fin (r + 1)) : Fin (r + 1 + 1)) = 1 := rfl
      rw [h10] at hF'
      have hL : A 0 * F 0 + (A 1 * F 1 + ∑ i : Fin r, A i.succ.succ * F i.succ.succ) =
          C₀ * (X 1 * F 0 - X 0 * F 1) +
            ((A 1 + X 0 * C₀) * F 1 + ∑ i : Fin r, A i.succ.succ * F i.succ.succ) := by
        rw [hA0]; ring
      rw [Fin.sum_univ_succ]
      change A 0 * F 0 + (A 1 * F 1 + ∑ i : Fin r, A i.succ.succ * F i.succ.succ) =
        C₀ * (X 1 * F 0 - X 0 * F 1) +
          ∑ i : Fin r, C' i * (X 1 * F i.castSucc.succ - X 0 * F i.succ.succ)
      rw [hL, hF']

end HomogeneousAlgebra

section HilbertFunction

variable {K : Type*} [Field K]

private def Iset (A : Finset (Fin 2 → K)) (n : ℕ) : Submodule K (MvPolynomial (Fin 2) K) where
  carrier := { P | P ∈ V K n ∧ ∀ b ∈ A, eval b P = 0 }
  add_mem' := fun {p q} hp hq =>
    ⟨(V K n).add_mem hp.1 hq.1, fun b hb => by rw [map_add, hp.2 b hb, hq.2 b hb, add_zero]⟩
  zero_mem' := ⟨(V K n).zero_mem, fun _ _ => map_zero _⟩
  smul_mem' := fun c {p} hp =>
    ⟨(V K n).smul_mem c hp.1, fun b hb => by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, hp.2 b hb, mul_zero]⟩

private lemma mem_Iset_iff {A : Finset (Fin 2 → K)} {n : ℕ} {P : MvPolynomial (Fin 2) K} :
    P ∈ Iset A n ↔ P.totalDegree ≤ n ∧ ∀ b ∈ A, eval b P = 0 := by
  change (P ∈ V K n ∧ ∀ b ∈ A, eval b P = 0) ↔ _
  rw [mem_V_iff]

private lemma Iset_le_V (A : Finset (Fin 2 → K)) (n : ℕ) : Iset A n ≤ V K n :=
  fun _ h => h.1

private lemma Iset_mono (A : Finset (Fin 2 → K)) {m n : ℕ} (h : m ≤ n) :
    Iset A m ≤ Iset A n :=
  fun _ hP => ⟨V_mono K h hP.1, hP.2⟩

private instance finiteDimensional_Iset (A : Finset (Fin 2 → K)) (n : ℕ) :
    FiniteDimensional K (Iset A n) :=
  Submodule.finiteDimensional_of_le (Iset_le_V A n)

private def Jset (A : Finset (Fin 2 → K)) (n : ℕ) : Submodule K (MvPolynomial (Fin 2) K) :=
  (Iset A n).map (lead K n)

private lemma Jset_le_Hhom (A : Finset (Fin 2 → K)) (n : ℕ) : Jset A n ≤ Hhom K n := by
  rintro _ ⟨P, _, rfl⟩
  exact lead_mem_Hhom K n P

private instance finiteDimensional_Jset (A : Finset (Fin 2 → K)) (n : ℕ) :
    FiniteDimensional K (Jset A n) :=
  Submodule.finiteDimensional_of_le ((Jset_le_Hhom A n).trans (Hhom_le_V K n))

private def evalMap (A : Finset (Fin 2 → K)) (n : ℕ) : V K n →ₗ[K] (A → K) :=
  LinearMap.pi fun x => (MvPolynomial.aeval (x.1 : Fin 2 → K)).toLinearMap.comp (V K n).subtype

private lemma ker_evalMap_finrank (A : Finset (Fin 2 → K)) (n : ℕ) :
    finrank K (LinearMap.ker (evalMap A n)) = finrank K (Iset A n) := by
  have hmap : (LinearMap.ker (evalMap A n)).map (V K n).subtype = Iset A n := by
    ext P
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨Q, hQ⟩, hker, rfl⟩
      refine ⟨hQ, fun b hb => ?_⟩
      exact congrFun hker ⟨b, hb⟩
    · intro hP
      refine ⟨⟨P, hP.1⟩, ?_, rfl⟩
      funext ⟨b, hb⟩
      exact hP.2 b hb
  rw [← hmap]
  exact (finrank_map_subtype_eq _ _).symm

private def hilb (A : Finset (Fin 2 → K)) (n : ℕ) : ℕ :=
  finrank K (LinearMap.range (evalMap A n))

private lemma hilb_add_finrank_Iset (A : Finset (Fin 2 → K)) (n : ℕ) :
    hilb A n + finrank K (Iset A n) = finrank K (V K n) := by
  unfold hilb
  rw [← ker_evalMap_finrank]
  exact LinearMap.finrank_range_add_finrank_ker (evalMap A n)

private lemma hilb_le_card (A : Finset (Fin 2 → K)) (n : ℕ) : hilb A n ≤ A.card := by
  have h := Submodule.finrank_le (LinearMap.range (evalMap A n))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  exact h

private lemma hilb_eq_card_iff_surj (A : Finset (Fin 2 → K)) (n : ℕ) :
    hilb A n = A.card ↔ Function.Surjective (evalMap A n) := by
  constructor
  · intro h
    have htop : LinearMap.range (evalMap A n) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      exact h
    exact LinearMap.range_eq_top.mp htop
  · intro h
    unfold hilb
    rw [LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe]

private lemma hilb_eq_card_of_ge (A : Finset (Fin 2 → K)) {n : ℕ} (hn : A.card ≤ n) :
    hilb A n = A.card := by
  rw [hilb_eq_card_iff_surj]
  intro f
  have sep (z : A) := linear_factors (A.erase z.1) z.1 (Finset.notMem_erase _ _)
  choose S deg unit vanish using sep
  let G := ∑ z : A, (f z / eval z.1 (S z)) • S z
  have hG : G ∈ V K n := by
    refine Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ ?_
    rw [mem_V_iff]
    exact ((deg z).trans Finset.card_erase_le).trans hn
  refine ⟨⟨G, hG⟩, ?_⟩
  funext w
  change eval w.1 G = f w
  simp only [G, map_sum, MvPolynomial.smul_eq_C_mul, eval_mul, eval_C]
  rw [Finset.sum_eq_single w]
  · exact div_mul_cancel₀ _ (unit w)
  · intro z _ hzw
    have hwz : w.1 ≠ z.1 := fun h => hzw (Subtype.ext h.symm)
    exact mul_eq_zero_of_right _ (vanish z w.1 (Finset.mem_erase.mpr ⟨hwz, w.2⟩))
  · exact fun h => (h (Finset.mem_univ w)).elim

private lemma finrank_Iset_succ (A : Finset (Fin 2 → K)) (n : ℕ) :
    finrank K (Iset A (n + 1)) = finrank K (Iset A n) + finrank K (Jset A (n + 1)) := by
  let f : Iset A (n + 1) →ₗ[K] MvPolynomial (Fin 2) K :=
    (lead K (n + 1)).comp (Iset A (n + 1)).subtype
  have hrange : LinearMap.range f = Jset A (n + 1) := by
    ext p
    simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Jset, Submodule.mem_map, Subtype.exists, f]
    tauto
  have hker : (LinearMap.ker f).map (Iset A (n + 1)).subtype = Iset A n := by
    ext P
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Subtype.exists, f]
    constructor
    · rintro ⟨Q, hQ, h0, rfl⟩
      exact ⟨(lead_eq_zero_iff_mem_V K hQ.1).mp h0, hQ.2⟩
    · intro hP
      have hP1 : P ∈ Iset A (n + 1) := Iset_mono A (Nat.le_succ n) hP
      exact ⟨P, hP1, (lead_eq_zero_iff_mem_V K hP1.1).mpr hP.1, rfl⟩
  have hker_rank : finrank K (LinearMap.ker f) = finrank K (Iset A n) := by
    rw [← hker]
    exact (finrank_map_subtype_eq _ _).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_rank] at hrn
  omega

private lemma finrank_Jset_zero (A : Finset (Fin 2 → K)) :
    finrank K (Jset A 0) = finrank K (Iset A 0) := by
  have heq : Jset A 0 = Iset A 0 := by
    ext P
    simp only [Jset, Submodule.mem_map]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rwa [lead_zero_eq_self K hQ.1]
    · intro hP
      exact ⟨P, hP, lead_zero_eq_self K hP.1⟩
  rw [heq]

private lemma hilb_le_succ (A : Finset (Fin 2 → K)) (n : ℕ) :
    hilb A n ≤ hilb A (n + 1) := by
  have h1 := hilb_add_finrank_Iset A n
  have h2 := hilb_add_finrank_Iset A (n + 1)
  have h3 := finrank_Iset_succ A n
  have h4 := finrank_V_succ K n
  have h5 : finrank K (Jset A (n + 1)) ≤ n + 2 := by
    have := Submodule.finrank_mono (Jset_le_Hhom A (n + 1))
    rwa [finrank_Hhom] at this
  omega

private lemma hilb_mono (A : Finset (Fin 2 → K)) {m n : ℕ} (h : m ≤ n) :
    hilb A m ≤ hilb A n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hilb_le_succ A _)

private def dhilb (A : Finset (Fin 2 → K)) : ℕ → ℕ
  | 0 => hilb A 0
  | n + 1 => hilb A (n + 1) - hilb A n

private lemma dhilb_add_finrank_Jset (A : Finset (Fin 2 → K)) (n : ℕ) :
    dhilb A n + finrank K (Jset A n) = n + 1 := by
  cases n with
  | zero =>
    dsimp only [dhilb]
    rw [finrank_Jset_zero]
    have h1 := hilb_add_finrank_Iset A 0
    rw [finrank_V_zero] at h1
    omega
  | succ n =>
    dsimp only [dhilb]
    have h1 := hilb_add_finrank_Iset A n
    have h2 := hilb_add_finrank_Iset A (n + 1)
    have h3 := finrank_Iset_succ A n
    have h4 := finrank_V_succ K n
    have h5 := hilb_le_succ A n
    omega

private lemma sum_dhilb (A : Finset (Fin 2 → K)) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), dhilb A j = hilb A n := by
  induction n with
  | zero => simp [dhilb]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    dsimp only [dhilb]
    have := hilb_le_succ A n
    omega

private lemma dhilb_zero_of_nonempty {A : Finset (Fin 2 → K)} (hA : A.Nonempty) :
    dhilb A 0 = 1 := by
  obtain ⟨a, ha⟩ := hA
  have hI0 : Iset A 0 = ⊥ := by
    ext P
    simp only [Submodule.mem_bot, mem_Iset_iff]
    constructor
    · rintro ⟨hdeg, hvan⟩
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
      have ha0 := hvan a ha
      rw [hC, eval_C] at ha0
      rw [hC, ha0, map_zero]
    · rintro rfl; simp
  have h1 := dhilb_add_finrank_Jset A 0
  rw [finrank_Jset_zero, hI0, finrank_bot] at h1
  omega

private lemma XY_Jset_le (A : Finset (Fin 2 → K)) (n : ℕ) :
    XY K (Jset A n) ≤ Jset A (n + 1) := by
  refine sup_le ?_ ?_
  · rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    refine ⟨X 0 * P, ?_, ?_⟩
    · change X 0 * P ∈ Iset A (n + 1)
      rw [mem_Iset_iff]
      refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by
        have := (mem_V_iff K).mp hP.1; simp; omega),
        fun b hb => by rw [eval_mul, hP.2 b hb, mul_zero]⟩
    · have hX0V : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∈ V K 1 := by
        rw [mem_V_iff]; simp
      have h := lead_mul_of_mem_V K hX0V hP.1
      rw [add_comm 1 n] at h
      rw [h, lead_eq_self_of_mem_Hhom K (MvPolynomial.isHomogeneous_X K 0)]
      rfl
  · rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    refine ⟨X 1 * P, ?_, ?_⟩
    · change X 1 * P ∈ Iset A (n + 1)
      rw [mem_Iset_iff]
      refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by
        have := (mem_V_iff K).mp hP.1; simp; omega),
        fun b hb => by rw [eval_mul, hP.2 b hb, mul_zero]⟩
    · have hX1V : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ∈ V K 1 := by
        rw [mem_V_iff]; simp
      have h := lead_mul_of_mem_V K hX1V hP.1
      rw [add_comm 1 n] at h
      rw [h, lead_eq_self_of_mem_Hhom K (MvPolynomial.isHomogeneous_X K 1)]
      rfl

private lemma dhilb_antitone_step (A : Finset (Fin 2 → K)) {n : ℕ}
    (h : dhilb A n < n + 1) : dhilb A (n + 1) ≤ dhilb A n := by
  have h1 := dhilb_add_finrank_Jset A n
  have h2 := dhilb_add_finrank_Jset A (n + 1)
  have hpos : 1 ≤ finrank K (Jset A n) := by omega
  have hgt := finrank_XY_gt K (Jset_le_Hhom A n) hpos
  have hle : finrank K (XY K (Jset A n)) ≤ finrank K (Jset A (n + 1)) :=
    Submodule.finrank_mono (XY_Jset_le A n)
  omega

private lemma dhilb_zero_implies_hilb_eq_card (A : Finset (Fin 2 → K)) {n : ℕ}
    (h0 : dhilb A (n + 1) = 0) : hilb A n = A.card := by
  have hall : ∀ k, dhilb A (n + 1 + k) = 0 := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hstep := dhilb_antitone_step A (n := n + 1 + k) (by omega)
      have hidx : n + 1 + (k + 1) = n + 1 + k + 1 := by omega
      rw [hidx]; omega
  have hconst : ∀ k, hilb A (n + k) = hilb A n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : dhilb A (n + k + 1) = 0 := by
        have := hall k
        rwa [show n + 1 + k = n + k + 1 by omega] at this
      dsimp only [dhilb] at h1
      have hle := hilb_le_succ A (n + k)
      have hidx : n + (k + 1) = n + k + 1 := by omega
      rw [hidx]; omega
  have hbig := hilb_eq_card_of_ge A (n := n + A.card) (by omega)
  rw [hconst A.card] at hbig
  exact hbig

private lemma dhilb_pos_of_hard {A : Finset (Fin 2 → K)} {a : Fin 2 → K} (ha : a ∈ A)
    {m : ℕ} (hm : 0 < m)
    (hard : ∀ P : MvPolynomial (Fin 2) K, P.totalDegree < m →
      (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0) :
    hilb A (m - 1) < A.card ∧ ∀ k ≤ m, 1 ≤ dhilb A k := by
  have hlt : hilb A (m - 1) < A.card := by
    by_contra! hge
    have heq : hilb A (m - 1) = A.card := le_antisymm (hilb_le_card A (m - 1)) hge
    have hsurj := (hilb_eq_card_iff_surj A (m - 1)).mp heq
    obtain ⟨⟨P, hP⟩, hPeval⟩ := hsurj (fun x : A => if x.1 = a then (1 : K) else 0)
    have hPa : eval a P = 1 := by
      have := congrFun hPeval ⟨a, ha⟩
      simpa [evalMap] using this
    have hPb : ∀ b ∈ A, b ≠ a → eval b P = 0 := by
      intro b hb hba
      have := congrFun hPeval ⟨b, hb⟩
      simpa [evalMap, hba] using this
    have h0 := hard P (Nat.lt_of_le_of_lt ((mem_V_iff K).mp hP) (by omega)) hPb
    rw [hPa] at h0
    exact one_ne_zero h0
  refine ⟨hlt, ?_⟩
  intro k hk
  cases k with
  | zero =>
    rw [dhilb_zero_of_nonempty ⟨a, ha⟩]
  | succ r =>
    by_contra! h0
    have hrz : dhilb A (r + 1) = 0 := by omega
    have hcard := dhilb_zero_implies_hilb_eq_card A hrz
    have hmono := hilb_mono A (show r ≤ m - 1 by omega)
    omega

end HilbertFunction

section DavisLemma

private lemma exists_not_mem_finset_submodules {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (S : Finset (Submodule K V)) (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ S, v ∉ W := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert W S hWS ih =>
    obtain ⟨v, hv⟩ := ih fun U hU => hS U (Finset.mem_insert_of_mem hU)
    by_cases hvW : v ∈ W
    · have hWtop : W ≠ ⊤ := hS W (Finset.mem_insert_self W S)
      have hex_w : ∃ w : V, w ∉ W := by
        by_contra! hall
        exact hWtop (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨w, hw⟩ := hex_w
      let badVal (U : Submodule K V) : Finset K :=
        if h : ∃ c : K, v + c • w ∈ U then {Classical.choose h} else ∅
      let bad : Finset K := insert 0 (S.biUnion badVal)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      have hc0 : c ≠ 0 := fun h => hc (Finset.mem_insert.mpr (Or.inl h))
      refine ⟨v + c • w, ?_⟩
      intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hUS
      · intro hmem
        have hcw : c • w ∈ U := by
          have := U.sub_mem hmem hvW
          simpa using this
        have hw' : w ∈ U := by
          have := U.smul_mem c⁻¹ hcw
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
        exact hw hw'
      · intro hmem
        have hexU : ∃ c' : K, v + c' • w ∈ U := ⟨c, hmem⟩
        set c₁ := Classical.choose hexU
        have hc₁ : v + c₁ • w ∈ U := Classical.choose_spec hexU
        by_cases hcc₁ : c = c₁
        · apply hc
          refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨U, hUS, ?_⟩)
          simp only [badVal, dif_pos hexU, Finset.mem_singleton]
          exact hcc₁
        · have hsub : (c - c₁) • w ∈ U := by
            have := U.sub_mem hmem hc₁
            simpa [sub_smul] using this
          have hwU : w ∈ U := by
            have := U.smul_mem (c - c₁)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcc₁), one_smul] at this
          have hvU : v ∈ U := by
            have := U.sub_mem hmem (U.smul_mem c hwU)
            simpa using this
          exact hv U hUS hvU
    · refine ⟨v, ?_⟩
      intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hUS
      · exact hvW
      · exact hv U hUS

private def davisM {K : Type*} [Field K] (A : Finset (Fin 2 → K)) (n k : ℕ) :
    Submodule K (MvPolynomial (Fin 2) K) :=
  Submodule.span K { R | ∃ P ∈ V K k, ∃ Q ∈ Iset A n, R = P * Q }

private lemma davisM_le_V {K : Type*} [Field K] (A : Finset (Fin 2 → K)) (n k : ℕ) :
    davisM A n k ≤ V K (n + k) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨P, hP, Q, hQ, rfl⟩
  change P * Q ∈ V K (n + k)
  rw [mem_V_iff]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    have := (mem_V_iff K).mp hP; have := (mem_V_iff K).mp hQ.1; omega)

private lemma davisM_mono {K : Type*} [Field K] (A : Finset (Fin 2 → K)) (n k : ℕ) :
    davisM A n k ≤ davisM A n (k + 1) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨P, hP, Q, hQ, rfl⟩
  exact ⟨P, V_mono K (Nat.le_succ k) hP, Q, hQ, rfl⟩

private lemma davisM_mul_mem {K : Type*} [Field K] (A : Finset (Fin 2 → K)) (n k : ℕ)
    {P Q : MvPolynomial (Fin 2) K} (hP : P ∈ V K k) (hQ : Q ∈ Iset A n) :
    P * Q ∈ davisM A n k :=
  Submodule.subset_span ⟨P, hP, Q, hQ, rfl⟩

private lemma davisM_inf_V {K : Type*} [Field K] (A : Finset (Fin 2 → K)) {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) {g : MvPolynomial (Fin 2) K} (hg0 : g ≠ 0)
    (hJn_eq : Jset A n = (Hhom K (n - d)).map (LinearMap.mulLeft K g)) :
    ∀ k : ℕ, davisM A n (k + 1) ⊓ V K (n + k) = davisM A n k := by
  set r := n - d
  have hlift : ∀ i : Fin (r + 1), ∃ F ∈ Iset A n,
      lead K n F = g * (X 0 ^ (r - i.1) * X 1 ^ i.1) := by
    intro i
    have hmon_hom : (X 0 ^ (r - i.1) * X 1 ^ i.1 : MvPolynomial (Fin 2) K) ∈ Hhom K r := by
      have h1 : (X (0 : Fin 2) ^ (r - i.1) : MvPolynomial (Fin 2) K).IsHomogeneous (r - i.1) := by
        simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow (r - i.1)
      have h2 : (X (1 : Fin 2) ^ i.1 : MvPolynomial (Fin 2) K).IsHomogeneous i.1 := by
        simpa using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).pow i.1
      have h3 := h1.mul h2
      have hsum : r - i.1 + i.1 = r := by omega
      rwa [hsum] at h3
    have hmem : g * (X 0 ^ (r - i.1) * X 1 ^ i.1) ∈ Jset A n := by
      rw [hJn_eq]; exact ⟨X 0 ^ (r - i.1) * X 1 ^ i.1, hmon_hom, rfl⟩
    exact hmem
  choose F hF_mem hF_lead using hlift
  have hH_mem : ∀ j : Fin r, X 1 * F j.castSucc - X 0 * F j.succ ∈ Iset A n := by
    intro j
    have hIn1 : X 1 * F j.castSucc - X 0 * F j.succ ∈ Iset A (n + 1) := by
      rw [mem_Iset_iff]
      refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_), fun b hb => ?_⟩
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          have := (mem_V_iff K).mp (hF_mem j.castSucc).1; simp; omega)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          have := (mem_V_iff K).mp (hF_mem j.succ).1; simp; omega)
      · simp [(hF_mem j.castSucc).2 b hb, (hF_mem j.succ).2 b hb]
    have hlead0 : lead K (n + 1) (X 1 * F j.castSucc - X 0 * F j.succ) = 0 := by
      rw [map_sub]
      have hX0V : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∈ V K 1 := by rw [mem_V_iff]; simp
      have hX1V : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ∈ V K 1 := by rw [mem_V_iff]; simp
      have h1 := lead_mul_of_mem_V K hX1V (hF_mem j.castSucc).1
      have h2 := lead_mul_of_mem_V K hX0V (hF_mem j.succ).1
      rw [add_comm 1 n] at h1 h2
      rw [h1, h2, lead_eq_self_of_mem_Hhom K (MvPolynomial.isHomogeneous_X K 1),
        lead_eq_self_of_mem_Hhom K (MvPolynomial.isHomogeneous_X K 0),
        hF_lead j.castSucc, hF_lead j.succ]
      have hj : r - j.1 = (r - (j.1 + 1)) + 1 := by omega
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [hj, pow_succ, pow_succ]
      ring
    exact ⟨(lead_eq_zero_iff_mem_V K hIn1.1).mp hlead0, hIn1.2⟩
  obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hIset_decomp : ∀ Q ∈ Iset A n, ∃ (c : Fin (r + 1) → K) (Q₀ : MvPolynomial (Fin 2) K),
      Q = (∑ i : Fin (r + 1), c i • F i) + Q₀ ∧ Q₀ ∈ Iset A n' := by
    intro Q hQ
    have hleadQ : lead K n Q ∈ (Hhom K r).map (LinearMap.mulLeft K g) := by
      rw [← hJn_eq]; exact ⟨Q, hQ, rfl⟩
    obtain ⟨U, hU_hom, hU_eq⟩ := hleadQ
    let c : Fin (r + 1) → K := fun i => MvPolynomial.coeff (exp2 (r - i.1) i.1) U
    have hU_sum : U = ∑ i : Fin (r + 1), c i • (X 0 ^ (r - i.1) * X 1 ^ i.1) := by
      ext m
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ i : Fin (r + 1),
          MvPolynomial.coeff m (c i • (X 0 ^ (r - i.1) * X 1 ^ i.1)) =
            if m = exp2 (r - i.1) i.1 then c i else 0 := by
        intro i
        have hmon : (X (0 : Fin 2) ^ (r - i.1) * X (1 : Fin 2) ^ i.1 : MvPolynomial (Fin 2) K) =
            MvPolynomial.monomial (exp2 (r - i.1) i.1) 1 := by
          rw [exp2, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow,
            MvPolynomial.monomial_pow, MvPolynomial.monomial_mul]
          simp
        rw [hmon, MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial]
        by_cases h : exp2 (r - i.1) i.1 = m
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
      simp_rw [hterm]
      by_cases hm : m ∈ U.support
      · have hdegm : m 0 + m 1 = r := by
          rw [← finsupp_weight_one_fin2]
          exact hU_hom (MvPolynomial.mem_support_iff.mp hm)
        let i₀ : Fin (r + 1) := ⟨m 1, by omega⟩
        rw [Finset.sum_eq_single i₀]
        · have hm_eq : m = exp2 (r - i₀.1) i₀.1 := by
            rw [eq_exp2 m]; congr 1; dsimp [i₀]; omega
          rw [if_pos hm_eq]
          simp [c, ← hm_eq]
        · intro i _ hi
          rw [if_neg]
          intro heq
          apply hi
          apply Fin.ext
          have := congrArg (fun s : Fin 2 →₀ ℕ => s 1) heq
          simpa [i₀] using this.symm
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with h
        · subst h; exact MvPolynomial.notMem_support_iff.mp hm
        · rfl
    let Q₀ := Q - ∑ i : Fin (r + 1), c i • F i
    have hQ₀_In : Q₀ ∈ Iset A n :=
      (Iset A n).sub_mem hQ (Submodule.sum_mem _ fun i _ => (Iset A n).smul_mem _ (hF_mem i))
    have hQ₀_lead : lead K n Q₀ = 0 := by
      dsimp only [Q₀]
      rw [map_sub, map_sum]
      simp_rw [map_smul, hF_lead]
      rw [← hU_eq, hU_sum]
      change g * (∑ i : Fin (r + 1), c i • (X 0 ^ (r - i.1) * X 1 ^ i.1)) -
        ∑ i : Fin (r + 1), c i • (g * (X 0 ^ (r - i.1) * X 1 ^ i.1)) = 0
      rw [Finset.mul_sum]
      simp_rw [mul_smul_comm]
      exact sub_self _
    refine ⟨c, Q₀, by simp [Q₀], ?_⟩
    rw [hn'] at hQ₀_In hQ₀_lead
    exact ⟨(lead_eq_zero_iff_mem_V K hQ₀_In.1).mp hQ₀_lead, hQ₀_In.2⟩
  have hM_decomp : ∀ k (R : MvPolynomial (Fin 2) K), R ∈ davisM A n (k + 1) →
      ∃ (A_coef : Fin (r + 1) → MvPolynomial (Fin 2) K) (B : MvPolynomial (Fin 2) K),
        (∀ i, A_coef i ∈ Hhom K (k + 1)) ∧ B ∈ davisM A n k ∧
        R = (∑ i : Fin (r + 1), A_coef i * F i) + B := by
    intro k R hR
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hR
    · rintro _ ⟨P, hP, Q, hQ, rfl⟩
      let P_top := lead K (k + 1) P
      let P_lo := P - P_top
      have hP_top : P_top ∈ Hhom K (k + 1) := lead_mem_Hhom K (k + 1) P
      have hP_lo : P_lo ∈ V K k := by
        apply (lead_eq_zero_iff_mem_V K ((V K (k + 1)).sub_mem hP (Hhom_le_V K (k + 1) hP_top))).mp
        simp [P_top, lead_eq_self_of_mem_Hhom K hP_top]
      obtain ⟨c, Q₀, hQ_eq, hQ₀_In'⟩ := hIset_decomp Q hQ
      have hPtop_split : P_top ∈ XY K (Hhom K k) := by rw [XY_Hhom K k]; exact hP_top
      rw [Submodule.mem_sup] at hPtop_split
      obtain ⟨_, ⟨U₀, hU₀, rfl⟩, _, ⟨U₁, hU₁, rfl⟩, hPtop_eq⟩ := hPtop_split
      have hX0Q₀ : X 0 * Q₀ ∈ Iset A n := by
        rw [hn', mem_Iset_iff]
        refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by
          have := (mem_V_iff K).mp hQ₀_In'.1; simp; omega),
          fun b hb => by rw [eval_mul, hQ₀_In'.2 b hb, mul_zero]⟩
      have hX1Q₀ : X 1 * Q₀ ∈ Iset A n := by
        rw [hn', mem_Iset_iff]
        refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by
          have := (mem_V_iff K).mp hQ₀_In'.1; simp; omega),
          fun b hb => by rw [eval_mul, hQ₀_In'.2 b hb, mul_zero]⟩
      have hPtopQ₀ : P_top * Q₀ ∈ davisM A n k := by
        have hsplit : P_top * Q₀ = U₀ * (X 0 * Q₀) + U₁ * (X 1 * Q₀) := by
          rw [← hPtop_eq]; change (X 0 * U₀ + X 1 * U₁) * Q₀ = _; ring
        rw [hsplit]
        exact (davisM A n k).add_mem (davisM_mul_mem A n k (Hhom_le_V K k hU₀) hX0Q₀)
          (davisM_mul_mem A n k (Hhom_le_V K k hU₁) hX1Q₀)
      refine ⟨fun i => c i • P_top, P_top * Q₀ + P_lo * Q,
        fun i => (Hhom K (k + 1)).smul_mem (c i) hP_top,
        (davisM A n k).add_mem hPtopQ₀ (davisM_mul_mem A n k hP_lo hQ), ?_⟩
      have hPsplit : P = P_top + P_lo := by simp [P_lo]
      calc
        P * Q = P_top * Q + P_lo * Q := by rw [hPsplit, add_mul]
        _ = P_top * ((∑ i : Fin (r + 1), c i • F i) + Q₀) + P_lo * Q := by rw [hQ_eq]
        _ = (∑ i : Fin (r + 1), (c i • P_top) * F i) + (P_top * Q₀ + P_lo * Q) := by
          rw [mul_add, Finset.mul_sum]
          simp_rw [mul_smul_comm, smul_mul_assoc]
          ring
    · exact ⟨0, 0, fun _ => (Hhom K (k + 1)).zero_mem, (davisM A n k).zero_mem, by simp⟩
    · intro x y _ _ ⟨A₁, B₁, hA₁, hB₁, hx⟩ ⟨A₂, B₂, hA₂, hB₂, hy⟩
      refine ⟨fun i => A₁ i + A₂ i, B₁ + B₂,
        fun i => (Hhom K (k + 1)).add_mem (hA₁ i) (hA₂ i), (davisM A n k).add_mem hB₁ hB₂, ?_⟩
      rw [hx, hy]
      simp_rw [add_mul, Finset.sum_add_distrib]
      abel
    · intro s x _ ⟨A₁, B₁, hA₁, hB₁, hx⟩
      refine ⟨fun i => s • A₁ i, s • B₁,
        fun i => (Hhom K (k + 1)).smul_mem s (hA₁ i), (davisM A n k).smul_mem s hB₁, ?_⟩
      rw [hx, smul_add, Finset.smul_sum]
      simp_rw [smul_mul_assoc]
  intro k
  apply le_antisymm
  · rintro R ⟨hRM, hRV⟩
    obtain ⟨A_coef, B, hA_hom, hBM, hReq⟩ := hM_decomp k R hRM
    have hleadR : lead K (n + (k + 1)) R = 0 :=
      (lead_eq_zero_iff_mem_V K (V_mono K (Nat.le_succ (n + k)) hRV)).mpr hRV
    have hleadB : lead K (n + (k + 1)) B = 0 :=
      (lead_eq_zero_iff_mem_V K (V_mono K (Nat.le_succ (n + k)) (davisM_le_V A n k hBM))).mpr
        (davisM_le_V A n k hBM)
    have hlead_sum : g * (∑ i : Fin (r + 1), A_coef i * (X 0 ^ (r - i.1) * X 1 ^ i.1)) = 0 := by
      have h := congrArg (lead K (n + (k + 1))) hReq
      rw [hleadR, map_add, hleadB, add_zero, map_sum] at h
      rw [Finset.mul_sum]
      symm
      convert h using 2 with i
      have hlm := lead_mul_of_mem_V K (Hhom_le_V K (k + 1) (hA_hom i)) (hF_mem i).1
      rw [add_comm (k + 1) n] at hlm
      rw [hlm, lead_eq_self_of_mem_Hhom K (hA_hom i), hF_lead i]
      ring
    have hsyz : (∑ i : Fin (r + 1), A_coef i * (X 0 ^ (r - i.1) * X 1 ^ i.1)) = 0 :=
      (mul_eq_zero.mp hlead_sum).resolve_left hg0
    obtain ⟨C, hC_hom, hC_id⟩ := syzygy_power_ideal K r k A_coef hA_hom hsyz
    rw [hReq, hC_id F]
    refine (davisM A n k).add_mem (Submodule.sum_mem _ fun j _ => ?_) hBM
    exact davisM_mul_mem A n k (Hhom_le_V K k (hC_hom j)) (hH_mem j)
  · exact le_inf (davisM_mono A n k) (davisM_le_V A n k)

private lemma davisM_map_lead {K : Type*} [Field K] (A : Finset (Fin 2 → K)) {n d : ℕ}
    (hdn : d ≤ n) {g : MvPolynomial (Fin 2) K}
    (hJn_eq : Jset A n = (Hhom K (n - d)).map (LinearMap.mulLeft K g)) :
    ∀ k : ℕ, (davisM A n k).map (lead K (n + k)) =
      (Hhom K (n + k - d)).map (LinearMap.mulLeft K g) := by
  set r := n - d
  intro k
  apply le_antisymm
  · rintro _ ⟨R, hR, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hR
    · rintro _ ⟨P, hP, Q, hQ, rfl⟩
      have hlm := lead_mul_of_mem_V K hP hQ.1
      rw [add_comm k n] at hlm
      rw [hlm]
      have hleadQ : lead K n Q ∈ (Hhom K r).map (LinearMap.mulLeft K g) := by
        rw [← hJn_eq]; exact ⟨Q, hQ, rfl⟩
      obtain ⟨U, hU, hUQ⟩ := hleadQ
      refine ⟨lead K k P * U, ?_, ?_⟩
      · have h := (lead_mem_Hhom K k P).mul hU
        have hsum : k + r = n + k - d := by omega
        rwa [hsum] at h
      · change g * (lead K k P * U) = lead K k P * lead K n Q
        rw [← hUQ]; change g * (lead K k P * U) = lead K k P * (g * U); ring
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · rintro _ ⟨U, hU, rfl⟩
    have hU_in : U ∈ Hhom K (k + r) := by
      have : n + k - d = k + r := by omega
      rwa [← this]
    have haux : ∀ k' (W : MvPolynomial (Fin 2) K), W ∈ Hhom K (k' + r) →
        g * W ∈ (davisM A n k').map (lead K (n + k')) := by
      intro k'
      induction k' with
      | zero =>
        intro W hW
        rw [zero_add] at hW
        have hmem : g * W ∈ Jset A n := by rw [hJn_eq]; exact ⟨W, hW, rfl⟩
        obtain ⟨Q, hQ, hQlead⟩ := hmem
        refine ⟨Q, ?_, ?_⟩
        · simpa using davisM_mul_mem A n 0 (P := 1) (by rw [mem_V_iff]; simp) hQ
        · simpa using hQlead
      | succ k' ih =>
        intro W hW
        have hW' : W ∈ Hhom K ((k' + r) + 1) := by
          have : k' + 1 + r = k' + r + 1 := by omega
          rwa [← this]
        rw [← XY_Hhom K (k' + r), Submodule.mem_sup] at hW'
        obtain ⟨_, ⟨W₀, hW₀, rfl⟩, _, ⟨W₁, hW₁, rfl⟩, rfl⟩ := hW'
        obtain ⟨R₀, hR₀M, hR₀lead⟩ := ih W₀ hW₀
        obtain ⟨R₁, hR₁M, hR₁lead⟩ := ih W₁ hW₁
        have hmulX : ∀ (i : Fin 2) (R : MvPolynomial (Fin 2) K),
            R ∈ davisM A n k' → X i * R ∈ davisM A n (k' + 1) := by
          intro i R hRM
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hRM
          · rintro _ ⟨P, hP, Q, hQ, rfl⟩
            have hXP : X i * P ∈ V K (k' + 1) := by
              rw [mem_V_iff]
              exact (MvPolynomial.totalDegree_mul _ _).trans (by
                have := (mem_V_iff K).mp hP; simp; omega)
            simpa [mul_assoc] using davisM_mul_mem A n (k' + 1) hXP hQ
          · simp
          · intro x y _ _ hx hy; rw [mul_add]; exact (davisM A n (k' + 1)).add_mem hx hy
          · intro c x _ hx; rw [mul_smul_comm]; exact (davisM A n (k' + 1)).smul_mem c hx
        refine ⟨X 0 * R₀ + X 1 * R₁,
          (davisM A n (k' + 1)).add_mem (hmulX 0 R₀ hR₀M) (hmulX 1 R₁ hR₁M), ?_⟩
        rw [map_add]
        have hX0V : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∈ V K 1 := by rw [mem_V_iff]; simp
        have hX1V : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ∈ V K 1 := by rw [mem_V_iff]; simp
        have h0 := lead_mul_of_mem_V K hX0V (davisM_le_V A n k' hR₀M)
        have h1 := lead_mul_of_mem_V K hX1V (davisM_le_V A n k' hR₁M)
        have hidx : 1 + (n + k') = n + (k' + 1) := by omega
        rw [hidx] at h0 h1
        rw [h0, h1, lead_eq_self_of_mem_Hhom K (MvPolynomial.isHomogeneous_X K 0),
          lead_eq_self_of_mem_Hhom K (MvPolynomial.isHomogeneous_X K 1), hR₀lead, hR₁lead]
        change X 0 * (g * W₀) + X 1 * (g * W₁) = g * (X 0 * W₀ + X 1 * W₁)
        ring
    exact haux k U hU_in

private lemma davisM_codim_growth {K : Type*} [Field K]
    (A : Finset (Fin 2 → K)) {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hn : dhilb A n = d) (hn1 : dhilb A (n + 1) = d) :
    ∀ k : ℕ, finrank K (V K (n + k)) - finrank K (davisM A n k) =
      (finrank K (V K n) - finrank K (davisM A n 0)) + d * k := by
  have hJn_dim : finrank K (Jset A n) = n + 1 - d := by
    have := dhilb_add_finrank_Jset A n; omega
  have hJn1_dim : finrank K (Jset A (n + 1)) = n + 2 - d := by
    have := dhilb_add_finrank_Jset A (n + 1); omega
  have hXY_ge : n + 2 - d ≤ finrank K (XY K (Jset A n)) := by
    have := finrank_XY_gt K (Jset_le_Hhom A n) (by omega); omega
  have hXY_le : finrank K (XY K (Jset A n)) ≤ n + 2 - d := by
    rw [← hJn1_dim]; exact Submodule.finrank_mono (XY_Jset_le A n)
  have hXY_dim : finrank K (XY K (Jset A n)) = (n + 1 - d) + 1 := by omega
  obtain ⟨g, _, hg0, hJn_eq⟩ :=
    exists_factor_of_finrank_XY_eq K (n + 1 - d) (by omega) n (Jset A n)
      (Jset_le_Hhom A n) hJn_dim hXY_dim
  have hr_eq : n + 1 - d - 1 = n - d := by omega
  rw [hr_eq] at hJn_eq
  have hM_inf := davisM_inf_V A hd1 hdn hg0 hJn_eq
  have hM_lead := davisM_map_lead A hdn hJn_eq
  have hM_fd : ∀ k, FiniteDimensional K (davisM A n k) :=
    fun k => Submodule.finiteDimensional_of_le (davisM_le_V A n k)
  have hM_step : ∀ k, finrank K (davisM A n (k + 1)) = finrank K (davisM A n k) + (n + k + 2 - d) := by
    intro k
    have := hM_fd (k + 1)
    let f : davisM A n (k + 1) →ₗ[K] MvPolynomial (Fin 2) K :=
      (lead K (n + (k + 1))).comp (davisM A n (k + 1)).subtype
    have hrange : LinearMap.range f = (davisM A n (k + 1)).map (lead K (n + (k + 1))) := by
      ext p
      simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mem_map, Subtype.exists, f]
      tauto
    have hker : (LinearMap.ker f).map (davisM A n (k + 1)).subtype = davisM A n k := by
      rw [← hM_inf k]
      ext R
      simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists, Submodule.mem_inf, f]
      constructor
      · rintro ⟨Q, hQM, h0, rfl⟩
        exact ⟨hQM, (lead_eq_zero_iff_mem_V K (davisM_le_V A n (k + 1) hQM)).mp h0⟩
      · rintro ⟨hRM, hRV⟩
        exact ⟨R, hRM, (lead_eq_zero_iff_mem_V K (davisM_le_V A n (k + 1) hRM)).mpr hRV, rfl⟩
    have hker_rank : finrank K (LinearMap.ker f) = finrank K (davisM A n k) := by
      rw [← hker]; exact (finrank_map_subtype_eq _ _).symm
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker_rank, hM_lead (k + 1), finrank_map_mulLeft K hg0, finrank_Hhom] at hrn
    omega
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have := hM_fd 0
    have := hM_fd k
    have := hM_fd (k + 1)
    have hV := finrank_V_succ K (n + k)
    have hM := hM_step k
    have hle0 : finrank K (davisM A n 0) ≤ finrank K (V K n) :=
      Submodule.finrank_mono (davisM_le_V A n 0)
    have hlek : finrank K (davisM A n k) ≤ finrank K (V K (n + k)) :=
      Submodule.finrank_mono (davisM_le_V A n k)
    have hlek1 : finrank K (davisM A n (k + 1)) ≤ finrank K (V K (n + (k + 1))) :=
      Submodule.finrank_mono (davisM_le_V A n (k + 1))
    have hidx : n + (k + 1) = n + k + 1 := by omega
    rw [hidx] at hlek1 ⊢
    have hdk : d * (k + 1) = d * k + d := by ring
    omega

/-- Over an infinite field `K`, a plateau `dhilb A n = dhilb A (n + 1) = d` with `1 ≤ d ≤ n`
forces `Iset A n` to have a non-unit common divisor. -/
private lemma davis_infinite_step {K : Type*} [Field K] [Infinite K]
    (A : Finset (Fin 2 → K)) {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hn : dhilb A n = d) (hn1 : dhilb A (n + 1) = d) :
    ∃ F : MvPolynomial (Fin 2) K, ¬ IsUnit F ∧ ∀ P ∈ Iset A n, F ∣ P := by
  by_contra! hgcd
  have hJn_dim : finrank K (Jset A n) = n + 1 - d := by
    have := dhilb_add_finrank_Jset A n; omega
  have hcodim := davisM_codim_growth A hd1 hdn hn hn1
  obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  let Iprev : Submodule K (Iset A n) := (Iset A n').comap (Iset A n).subtype
  have hIprev_ne_top : Iprev ≠ ⊤ := by
    intro htop
    have hle : Iset A n ≤ Iset A n' := fun P hP => by
      have : (⟨P, hP⟩ : Iset A n) ∈ Iprev := htop ▸ Submodule.mem_top
      exact this
    have hfin := finrank_Iset_succ A n'
    rw [← hn'] at hfin
    have hmono := Submodule.finrank_mono hle
    omega
  have hexP : ∃ P : Iset A n, P ∉ Iprev := by
    by_contra! hall
    exact hIprev_ne_top (eq_top_iff.mpr fun x _ => hall x)
  obtain ⟨⟨P, hP_In⟩, hP_notprev⟩ := hexP
  have hP_deg : P.totalDegree = n := by
    have hle : P.totalDegree ≤ n := (mem_V_iff K).mp hP_In.1
    have hgt : ¬ P.totalDegree ≤ n' := fun hle' =>
      hP_notprev ⟨(mem_V_iff K).mpr hle', hP_In.2⟩
    omega
  have hP0 : P ≠ 0 := by intro h; rw [h, MvPolynomial.totalDegree_zero] at hP_deg; omega
  obtain ⟨uP, LP, huP, hLP_prod, hLP_irr, _⟩ := exists_irreducible_factors hP0
  let divSub (F : MvPolynomial (Fin 2) K) : Submodule K (Iset A n) :=
    { carrier := { Q | F ∣ Q.1 }
      add_mem' := fun ha hb => dvd_add ha hb
      zero_mem' := dvd_zero F
      smul_mem' := fun c _ ha => by
        change F ∣ c • _
        rw [MvPolynomial.smul_eq_C_mul]
        exact dvd_mul_of_dvd_right ha _ }
  let badSubs : Finset (Submodule K (Iset A n)) := insert Iprev (LP.toFinset.image divSub)
  have hbad_proper : ∀ W ∈ badSubs, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_insert.mp hW with rfl | hWimg
    · exact hIprev_ne_top
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hWimg
      intro htop
      have hFir := hLP_irr F (List.mem_toFinset.mp hF)
      obtain ⟨R, hRIn, hndvd⟩ := hgcd F hFir.not_isUnit
      have : (⟨R, hRIn⟩ : Iset A n) ∈ divSub F := htop ▸ Submodule.mem_top
      exact hndvd this
  obtain ⟨⟨Q, hQ_In⟩, hQ_good⟩ := exists_not_mem_finset_submodules badSubs hbad_proper
  have hPQ_cop : ∀ F, Irreducible F → F ∣ P → ¬ F ∣ Q := by
    intro F hFir hFP hFQ
    have hFp : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFir
    rw [← hLP_prod] at hFP
    have hFL : F ∣ LP.prod := (hFp.dvd_or_dvd hFP).resolve_left fun hFu =>
      hFir.not_isUnit (isUnit_of_dvd_unit hFu huP)
    obtain ⟨G, hGmem, hFG⟩ := prime_dvd_list_prod hFp hFL
    have hGir : Irreducible G := hLP_irr G hGmem
    have hGF : G ∣ F := by
      obtain ⟨t, ht⟩ := hFG
      have ht_unit : IsUnit t := (hGir.isUnit_or_isUnit ht).resolve_left hFir.not_isUnit
      obtain ⟨t', ht'⟩ := ht_unit.exists_right_inv
      exact ⟨t', by rw [ht, mul_assoc, ht', mul_one]⟩
    have hGQ : G ∣ Q := hGF.trans hFQ
    exact hQ_good (divSub G)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨G, List.mem_toFinset.mpr hGmem, rfl⟩)) hGQ
  let k := n * n + n + 1
  have hMk_fd : FiniteDimensional K (davisM A n k) :=
    Submodule.finiteDimensional_of_le (davisM_le_V A n k)
  let Ψ : V K k × V K k →ₗ[K] V K (n + k) :=
    LinearMap.codRestrict (V K (n + k))
      (((LinearMap.mulLeft K P).comp (V K k).subtype).coprod
        ((LinearMap.mulLeft K Q).comp (V K k).subtype))
      (fun x => by
        rw [mem_V_iff]
        change (P * x.1.1 + Q * x.2.1).totalDegree ≤ n + k
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by
            have := (mem_V_iff K).mp x.1.2; omega)
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by
            have := (mem_V_iff K).mp x.2.2; have := (mem_V_iff K).mp hQ_In.1; omega))
  have hrange_le : (LinearMap.range Ψ).map (V K (n + k)).subtype ≤ davisM A n k := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    change P * x.1.1 + Q * x.2.1 ∈ davisM A n k
    rw [mul_comm P, mul_comm Q]
    exact (davisM A n k).add_mem (davisM_mul_mem A n k x.1.2 hP_In)
      (davisM_mul_mem A n k x.2.2 hQ_In)
  have hrange_dim : finrank K (LinearMap.range Ψ) ≤ finrank K (davisM A n k) := by
    rw [← finrank_map_subtype_eq (V K (n + k)) (LinearMap.range Ψ)]
    exact Submodule.finrank_mono hrange_le
  let π : LinearMap.ker Ψ →ₗ[K] MvPolynomial (Fin 2) K :=
    (V K k).subtype.comp ((LinearMap.snd K (V K k) (V K k)).comp (LinearMap.ker Ψ).subtype)
  have hker_zero : ∀ x : LinearMap.ker Ψ, P * x.1.1.1 + Q * x.1.2.1 = 0 :=
    fun x => congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
  have hπ_inj : Function.Injective π := by
    intro x y he
    change x.1.2.1 = y.1.2.1 at he
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (mul_left_cancel₀ hP0 ?_)) (Subtype.ext he)
    have eq := (hker_zero x).trans (hker_zero y).symm
    rw [he] at eq
    exact add_right_cancel eq
  let J := (LinearMap.mulLeft K P).comp (V K (k - n)).subtype
  have hπ_le : LinearMap.range π ≤ LinearMap.range J := by
    rintro _ ⟨x, rfl⟩
    have hdvd : P ∣ x.1.2.1 * Q := by
      refine ⟨-x.1.1.1, ?_⟩
      have hz := hker_zero x
      linear_combination hz
    obtain ⟨H, hH⟩ := dvd_of_coprime_dvd_mul hP0 hPQ_cop hdvd
    have hHdeg : H.totalDegree ≤ k - n := by
      by_cases hH0 : H = 0
      · simp [hH0]
      · have hb := (mem_V_iff K).mp x.1.2.2
        rw [hH, MvPolynomial.totalDegree_mul_of_isDomain hP0 hH0, hP_deg] at hb
        omega
    exact ⟨⟨H, (mem_V_iff K).mpr hHdeg⟩, hH.symm⟩
  have hker_dim : finrank K (LinearMap.ker Ψ) ≤ finrank K (V K (k - n)) := by
    rw [← LinearMap.finrank_range_of_inj hπ_inj]
    exact (Submodule.finrank_mono hπ_le).trans (LinearMap.finrank_range_le J)
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [Module.finrank_prod] at hrn
  have f1 := plane_dimension K (n + k)
  have f2 := plane_dimension K k
  have f3 := plane_dimension K (k - n)
  have hkey : (n + k + 1) * (n + k + 2) + (k - n + 1) * (k - n + 2) =
      2 * ((k + 1) * (k + 2)) + 2 * (n * n) := by
    set q := k - n
    have hkn : k = n + q := by omega
    rw [hkn]
    ring
  have hcodim_k := hcodim k
  have hle_M : finrank K (davisM A n k) ≤ finrank K (V K (n + k)) :=
    Submodule.finrank_mono (davisM_le_V A n k)
  have hdk_big : n * n < d * k := by
    have : 1 * k ≤ d * k := Nat.mul_le_mul_right k hd1
    dsimp only [k] at this ⊢
    omega
  dsimp only [V] at f1 f2 f3 hrn hker_dim hrange_dim hcodim_k hle_M
  omega

-- Base change & descent from `FractionRing (Polynomial K)` back to `K`

private def toPoly (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))

@[simp]
private lemma toPoly_X_zero (K : Type*) [Field K] :
    toPoly K (MvPolynomial.X 0) = Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
      ((MvPolynomial.finSuccEquiv K 1) (MvPolynomial.X 0)) = Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

@[simp]
private lemma toPoly_X_one (K : Type*) [Field K] :
    toPoly K (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
      ((MvPolynomial.finSuccEquiv K 1) (MvPolynomial.X 1)) = Polynomial.C Polynomial.X
  rw [h1, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  ext n
  change ((MvPolynomial.uniqueAlgEquiv K (Fin 1)) (MvPolynomial.X 0)).coeff n =
    Polynomial.X.coeff n
  rw [MvPolynomial.coeff_uniqueAlgEquiv, Polynomial.coeff_X]
  change MvPolynomial.coeff (Finsupp.single (0 : Fin 1) n) (MvPolynomial.X (0 : Fin 1)) = _
  rw [MvPolynomial.coeff_X]
  by_cases hn : n = 1
  · subst hn; simp
  · rw [if_neg (Ne.symm hn), if_neg]
    intro heq
    have := DFunLike.congr_fun heq (0 : Fin 1)
    simp at this
    exact hn this.symm

private lemma toPoly_coeff_coeff (K : Type*) [Field K] (P : MvPolynomial (Fin 2) K) (i j : ℕ) :
    ((toPoly K P).coeff i).coeff j = MvPolynomial.coeff (exp2 i j) P := by
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
      ((MvPolynomial.finSuccEquiv K 1) P)).coeff i).coeff j = _
  rw [Polynomial.coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv K (Fin 1))
      (((MvPolynomial.finSuccEquiv K 1) P).coeff i)).coeff j = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.finSuccEquiv_coeff_coeff]
  congr 1
  apply Finsupp.ext; intro t
  fin_cases t
  · simp [exp2]
  · change (Finsupp.cons i (Finsupp.single (0 : Fin 1) j)) (0 : Fin 1).succ = exp2 i j 1
    rw [Finsupp.cons_succ]; simp [exp2]

private lemma list_gcd_linear_comb {F : Type*} [Field F] (L : List (Polynomial F)) :
    ∃ (g : Polynomial F) (U : List (Polynomial F)),
      U.length = L.length ∧ (∀ f ∈ L, g ∣ f) ∧
      (List.zipWith (· * ·) U L).sum = g := by
  induction L with
  | nil => exact ⟨0, [], rfl, by simp, by simp⟩
  | cons f L ih =>
    obtain ⟨g', U', hlen, hdvd', hsum'⟩ := ih
    let g := EuclideanDomain.gcd f g'
    let a := EuclideanDomain.gcdA f g'
    let b := EuclideanDomain.gcdB f g'
    refine ⟨g, a :: U'.map (b * ·), by simp [hlen], ?_, ?_⟩
    · intro h hh
      rcases List.mem_cons.mp hh with rfl | hh'
      · exact EuclideanDomain.gcd_dvd_left h g'
      · exact (EuclideanDomain.gcd_dvd_right f g').trans (hdvd' h hh')
    · rw [List.zipWith_cons_cons, List.sum_cons, sum_zipWith_map_mul_left, hsum']
      have hab := EuclideanDomain.gcd_eq_gcd_ab f g'
      dsimp only [g, a, b]
      linear_combination -hab

private lemma exists_clear_denom_poly {K : Type*} [Field K]
    (p : Polynomial (FractionRing (Polynomial K))) :
    ∃ (D : Polynomial K) (p' : Polynomial (Polynomial K)),
      D ≠ 0 ∧ p'.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))) =
        Polynomial.C (algebraMap (Polynomial K) (FractionRing (Polynomial K)) D) * p := by
  let φ := algebraMap (Polynomial K) (FractionRing (Polynomial K))
  have hrep : ∀ i : ℕ, ∃ (num : Polynomial K) (den : nonZeroDivisors (Polynomial K)),
      IsLocalization.mk' (FractionRing (Polynomial K)) num den = p.coeff i := fun i => by
    obtain ⟨⟨num, den⟩, h⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) (p.coeff i)
    exact ⟨num, den, h⟩
  choose num den hden using hrep
  let D : Polynomial K := ∏ i ∈ p.support, (den i : Polynomial K)
  have hD0 : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
  have hcoeff_lift : ∀ i : ℕ, ∃ r : Polynomial K, φ r = φ D * p.coeff i := by
    intro i
    by_cases hi : i ∈ p.support
    · let D' : Polynomial K := ∏ j ∈ p.support.erase i, (den j : Polynomial K)
      refine ⟨D' * num i, ?_⟩
      have hD_eq : D = D' * (den i : Polynomial K) := by
        dsimp only [D, D']
        rw [← Finset.mul_prod_erase p.support (fun j => (den j : Polynomial K)) hi, mul_comm]
      rw [hD_eq, map_mul, map_mul, ← hden i, mul_assoc]
      congr 1
      exact (IsLocalization.mk'_spec' (FractionRing (Polynomial K)) (num i) (den i)).symm
    · refine ⟨0, ?_⟩
      rw [Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero]
  choose r hr using hcoeff_lift
  refine ⟨D, ∑ i ∈ p.support, Polynomial.monomial i (r i), hD0, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single i (fun j _ hji => if_neg hji) (fun h => (h hi).elim),
      if_pos rfl, hr i]
  · rw [Finset.sum_eq_zero (fun j hj => if_neg (fun (h : j = i) => hi (h ▸ hj))),
      map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]

private lemma exists_primitive_of_fraction_poly {K : Type*} [Field K]
    (g : Polynomial (FractionRing (Polynomial K))) (hg0 : g ≠ 0) :
    ∃ (g_prim : Polynomial (Polynomial K)) (c : FractionRing (Polynomial K)),
      g_prim.IsPrimitive ∧ c ≠ 0 ∧
      g_prim.natDegree = g.natDegree ∧
      g_prim.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))) = Polynomial.C c * g := by
  let φ := algebraMap (Polynomial K) (FractionRing (Polynomial K))
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (Polynomial K) _
  obtain ⟨D, g', hD0, hg'_map⟩ := exists_clear_denom_poly g
  have hφD0 : φ D ≠ 0 := by intro h; exact hD0 (hφ_inj (h.trans (map_zero φ).symm))
  have hg'0 : g' ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hg'_map
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hφD0) hg0 hg'_map.symm
  have hg'_deg : g'.natDegree = g.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hφ_inj, hg'_map,
      Polynomial.natDegree_C_mul hφD0]
  let HasDiv (k : ℕ) : Prop :=
    ∃ d : Polynomial K, Polynomial.C d ∣ g' ∧ d.natDegree = k
  have h0 : HasDiv 0 := ⟨1, by simp, Polynomial.natDegree_one⟩
  have hlc0 : g'.coeff g'.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg'0
  let m := Nat.findGreatest HasDiv (g'.coeff g'.natDegree).natDegree
  have hm : HasDiv m := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨d, ⟨g_prim, hg'_eq⟩, hd_deg⟩ := hm
  have hd0 : d ≠ 0 := by intro h; rw [h, map_zero, zero_mul] at hg'_eq; exact hg'0 hg'_eq
  have hg_prim0 : g_prim ≠ 0 := by intro h; rw [h, mul_zero] at hg'_eq; exact hg'0 hg'_eq
  have hprim : g_prim.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro s ⟨q, hq⟩
    have hs0 : s ≠ 0 := by intro h; rw [h, map_zero, zero_mul] at hq; exact hg_prim0 hq
    by_contra hnu
    have hs_pos : 1 ≤ s.natDegree := by
      by_contra h
      have hs_deg0 : s.natDegree = 0 := by omega
      have hsC := Polynomial.eq_C_of_natDegree_eq_zero hs_deg0
      have hc0 : s.coeff 0 ≠ 0 := by intro h0; rw [h0, map_zero] at hsC; exact hs0 hsC
      exact hnu (hsC ▸ Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc0))
    have hds_dvd : Polynomial.C (d * s) ∣ g' := ⟨q, by rw [hg'_eq, hq, map_mul, mul_assoc]⟩
    have hds_deg : (d * s).natDegree = m + s.natDegree := by
      rw [Polynomial.natDegree_mul hd0 hs0, hd_deg]
    have hds_le : (d * s).natDegree ≤ (g'.coeff g'.natDegree).natDegree := by
      obtain ⟨w, hw⟩ := hds_dvd
      have hcoef : d * s ∣ g'.coeff g'.natDegree := by
        refine ⟨w.coeff g'.natDegree, ?_⟩
        have h1 := congrArg (fun p => p.coeff g'.natDegree) hw
        rwa [Polynomial.coeff_C_mul] at h1
      exact Polynomial.natDegree_le_of_dvd hcoef hlc0
    have hmax : m + s.natDegree ≤ m :=
      Nat.le_findGreatest (hds_deg ▸ hds_le) ⟨d * s, hds_dvd, hds_deg⟩
    omega
  have hφd0 : φ d ≠ 0 := by intro h; exact hd0 (hφ_inj (h.trans (map_zero φ).symm))
  have hg_prim_deg : g_prim.natDegree = g.natDegree := by
    rw [← hg'_deg, hg'_eq, Polynomial.natDegree_C_mul hd0]
  refine ⟨g_prim, (φ d)⁻¹ * φ D, hprim, mul_ne_zero (inv_ne_zero hφd0) hφD0, hg_prim_deg, ?_⟩
  have hmap_eq : Polynomial.C (φ d) * g_prim.map φ = Polynomial.C (φ D) * g := by
    rw [← hg'_map, hg'_eq, Polynomial.map_mul, Polynomial.map_C]
  calc
    g_prim.map φ = Polynomial.C (φ d)⁻¹ * (Polynomial.C (φ d) * g_prim.map φ) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hφd0, map_one, one_mul]
    _ = Polynomial.C (φ d)⁻¹ * (Polynomial.C (φ D) * g) := by rw [hmap_eq]
    _ = Polynomial.C ((φ d)⁻¹ * φ D) * g := by rw [← mul_assoc, ← map_mul]

private lemma exists_x0_zero_comb_of_no_common_divisor {K : Type*} [Field K]
    (L : List (MvPolynomial (Fin 2) K))
    (hne : ∃ P ∈ L, P ≠ 0)
    (hno : ∀ F : MvPolynomial (Fin 2) K, ¬ IsUnit F → ∃ P ∈ L, ¬ F ∣ P) :
    ∃ (U : List (MvPolynomial (Fin 2) K)) (R : MvPolynomial (Fin 2) K),
      U.length = L.length ∧ R ≠ 0 ∧ (∀ m ∈ R.support, m 0 = 0) ∧
      (List.zipWith (· * ·) U L).sum = R := by
  let φ := algebraMap (Polynomial K) (FractionRing (Polynomial K))
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (Polynomial K) _
  let toFrac : MvPolynomial (Fin 2) K →+* Polynomial (FractionRing (Polynomial K)) :=
    (Polynomial.mapRingHom φ).comp (toPoly K).toRingHom
  let Lf := L.map toFrac
  obtain ⟨g, Uf, hUlen, hgdvd, hsum⟩ := list_gcd_linear_comb Lf
  have hg0 : g ≠ 0 := by
    obtain ⟨P, hPL, hP0⟩ := hne
    have hP_f : toFrac P ≠ 0 := by
      intro h0
      have h1 : (toPoly K P).map φ = 0 := h0
      have h2 : toPoly K P = 0 :=
        Polynomial.map_injective φ hφ_inj (h1.trans (Polynomial.map_zero φ).symm)
      exact hP0 ((toPoly K).injective (h2.trans (map_zero (toPoly K)).symm))
    have hgd := hgdvd (toFrac P) (List.mem_map_of_mem hPL)
    intro hg_z; rw [hg_z, zero_dvd_iff] at hgd; exact hP_f hgd
  have hg_deg0 : g.natDegree = 0 := by
    by_contra hpos
    obtain ⟨g_prim, c, hprim, hc0, hdeg_eq, hmap_eq⟩ := exists_primitive_of_fraction_poly g hg0
    let F : MvPolynomial (Fin 2) K := (toPoly K).symm g_prim
    have hF_nu : ¬ IsUnit F := by
      intro hU
      have hFdeg0 : F.totalDegree = 0 := (isUnit_iff_totalDegree_eq_zero.mp hU).2
      have hlc : g_prim.coeff g_prim.natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h; rw [h, Polynomial.map_zero] at hmap_eq
          exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) hg0 hmap_eq.symm)
      have hlc_nz : ∃ j, (g_prim.coeff g_prim.natDegree).coeff j ≠ 0 := by
        by_contra! hall
        exact hlc (Polynomial.ext fun j => by simpa using hall j)
      obtain ⟨j, hj⟩ := hlc_nz
      have hcoeff : MvPolynomial.coeff (exp2 g_prim.natDegree j) F ≠ 0 := by
        rw [← toPoly_coeff_coeff K F g_prim.natDegree j]
        simpa [F] using hj
      have hle := le_totalDegree_fin2 (MvPolynomial.mem_support_iff.mpr hcoeff)
      simp only [exp2_zero, exp2_one] at hle
      omega
    obtain ⟨P, hPL, hndvd⟩ := hno F hF_nu
    have hgd : g ∣ (toPoly K P).map φ := hgdvd (toFrac P) (List.mem_map_of_mem hPL)
    have hgp_dvd_f : g_prim.map φ ∣ (toPoly K P).map φ := by
      rw [hmap_eq]
      exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 c hc0)).mul_left_dvd.mpr hgd
    have hgp_dvd : g_prim ∣ toPoly K P :=
      (hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (Polynomial K))).mpr hgp_dvd_f
    have hFP : F ∣ P := by
      obtain ⟨q, hq⟩ := hgp_dvd
      refine ⟨(toPoly K).symm q, ?_⟩
      apply (toPoly K).injective
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
      exact hq
    exact hndvd hFP
  set c0 := g.coeff 0
  have hgC : g = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hg_deg0
  have hc0_ne : c0 ≠ 0 := by intro h; rw [h, map_zero] at hgC; exact hg0 hgC
  let Uf' := Uf.map (Polynomial.C c0⁻¹ * ·)
  have hsum1 : (List.zipWith (· * ·) Uf' Lf).sum = 1 := by
    rw [sum_zipWith_map_mul_left, hsum, hgC, ← map_mul, inv_mul_cancel₀ hc0_ne, map_one]
  have hclear_list : ∀ (M : List (Polynomial (FractionRing (Polynomial K)))),
      ∃ (D : Polynomial K) (M' : List (Polynomial (Polynomial K))),
        D ≠ 0 ∧ M'.length = M.length ∧
        M'.map (Polynomial.mapRingHom φ) = M.map (Polynomial.C (φ D) * ·) := by
    intro M
    induction M with
    | nil => exact ⟨1, [], one_ne_zero, rfl, rfl⟩
    | cons p M ih =>
      obtain ⟨D₂, M', hD₂0, hlen', hmap'⟩ := ih
      obtain ⟨D₁, p', hD₁0, hp'_map⟩ := exists_clear_denom_poly p
      refine ⟨D₁ * D₂, (Polynomial.C D₂ * p') :: M'.map (Polynomial.C D₁ * ·),
        mul_ne_zero hD₁0 hD₂0, by simp [hlen'], ?_⟩
      simp only [List.map_cons, List.map_map]
      congr 1
      · change (Polynomial.C D₂ * p').map φ = Polynomial.C (φ (D₁ * D₂)) * p
        rw [Polynomial.map_mul, Polynomial.map_C, hp'_map, map_mul, map_mul]
        ring
      · have hcomm : (Polynomial.mapRingHom φ ∘ (Polynomial.C D₁ * ·)) =
            (Polynomial.C (φ D₁) * ·) ∘ Polynomial.mapRingHom φ := by
          funext q
          change (Polynomial.C D₁ * q).map φ = Polynomial.C (φ D₁) * q.map φ
          rw [Polynomial.map_mul, Polynomial.map_C]
        rw [hcomm, ← List.map_map, hmap', List.map_map]
        refine List.map_congr_left fun q _ => ?_
        dsimp only [Function.comp_apply]
        rw [map_mul, map_mul]; ring
  obtain ⟨D, Up, hD0, hUplen, hUp_map⟩ := hclear_list Uf'
  let U : List (MvPolynomial (Fin 2) K) := Up.map (toPoly K).symm
  let R : MvPolynomial (Fin 2) K := (toPoly K).symm (Polynomial.C D)
  have hU_len_L : U.length = L.length := by
    simp only [U, List.length_map, hUplen, Uf', hUlen, Lf, List.length_map]
  have hR0 : R ≠ 0 := by
    intro h
    have := congrArg (toPoly K) h
    rw [AlgEquiv.apply_symm_apply, map_zero, Polynomial.C_eq_zero] at this
    exact hD0 this
  have hR_x0 : ∀ m ∈ R.support, m 0 = 0 := by
    intro m hm
    have hcoeff : MvPolynomial.coeff m R ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [eq_exp2 m, ← toPoly_coeff_coeff K R (m 0) (m 1)] at hcoeff
    simp only [R, AlgEquiv.apply_symm_apply] at hcoeff
    by_contra hm0
    rw [Polynomial.coeff_C, if_neg hm0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff rfl
  have hsum_poly : (List.zipWith (· * ·) Up (L.map (toPoly K))).sum = Polynomial.C D := by
    apply Polynomial.map_injective φ hφ_inj
    have hmap_sum : ∀ (A : List (Polynomial (Polynomial K))) (B : List (Polynomial (Polynomial K))),
        (List.zipWith (· * ·) A B).sum.map φ =
          (List.zipWith (· * ·) (A.map (Polynomial.mapRingHom φ)) (B.map (Polynomial.mapRingHom φ))).sum := by
      intro A
      induction A with
      | nil => intro B; simp
      | cons a A ih =>
        intro B
        cases B with
        | nil => simp
        | cons b B =>
          simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, Polynomial.map_add,
            Polynomial.map_mul]
          rw [ih B]
          rfl
    rw [hmap_sum, hUp_map]
    have hL_map : (L.map (toPoly K)).map (Polynomial.mapRingHom φ) = Lf := by
      rw [List.map_map]; rfl
    rw [hL_map, sum_zipWith_map_mul_left, hsum1, mul_one, Polynomial.map_C]
  refine ⟨U, R, hU_len_L, hR0, hR_x0, ?_⟩
  apply (toPoly K).injective
  have hzip_toPoly : ∀ (A : List (Polynomial (Polynomial K))) (B : List (MvPolynomial (Fin 2) K)),
      toPoly K (List.zipWith (· * ·) (A.map (toPoly K).symm) B).sum =
        (List.zipWith (· * ·) A (B.map (toPoly K))).sum := by
    intro A
    induction A with
    | nil => intro B; simp
    | cons a A ih =>
      intro B
      cases B with
      | nil => simp
      | cons b B =>
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, map_add, map_mul,
          AlgEquiv.apply_symm_apply]
        rw [ih B]
  rw [hzip_toPoly, hsum_poly]
  simp [R]

private lemma x0_zero_of_dvd_x0_zero {L : Type*} [Field L] {H R : MvPolynomial (Fin 2) L}
    (hR0 : R ≠ 0) (hRx0 : ∀ m ∈ R.support, m 0 = 0) (hdvd : H ∣ R) :
    ∀ m ∈ H.support, m 0 = 0 := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hH0 : H ≠ 0 := fun h => hR0 (by rw [hQ, h, zero_mul])
  have hQ0 : Q ≠ 0 := fun h => hR0 (by rw [hQ, h, mul_zero])
  by_contra! hex
  have hH_deg0 : 0 < (toPoly L H).natDegree := by
    obtain ⟨m, hm, hm0⟩ := hex
    have hc : ((toPoly L H).coeff (m 0)).coeff (m 1) ≠ 0 := by
      rw [toPoly_coeff_coeff, ← eq_exp2 m]
      exact MvPolynomial.mem_support_iff.mp hm
    have hne_c : (toPoly L H).coeff (m 0) ≠ 0 := fun h => hc (by rw [h, Polynomial.coeff_zero])
    have hle := Polynomial.le_natDegree_of_ne_zero hne_c
    omega
  have hHQ_deg : (toPoly L (H * Q)).natDegree = (toPoly L H).natDegree + (toPoly L Q).natDegree := by
    rw [map_mul]
    exact Polynomial.natDegree_mul
      (fun h => hH0 ((toPoly L).injective (h.trans (map_zero _).symm)))
      (fun h => hQ0 ((toPoly L).injective (h.trans (map_zero _).symm)))
  have hR_deg : (toPoly L R).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    ext j
    rw [toPoly_coeff_coeff, Polynomial.coeff_zero]
    by_contra hne_r
    have := hRx0 (exp2 i j) (MvPolynomial.mem_support_iff.mpr hne_r)
    simp at this
    omega
  rw [← hQ] at hHQ_deg
  omega

private lemma descent_common_divisor {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (S : List (MvPolynomial (Fin 2) K))
    (hne : ∃ P ∈ S, P ≠ 0)
    (hno : ∀ F : MvPolynomial (Fin 2) K, ¬ IsUnit F → ∃ P ∈ S, ¬ F ∣ P)
    {H : MvPolynomial (Fin 2) L} (hH : ∀ P ∈ S, H ∣ P.map ι) :
    IsUnit H := by
  have haux_x0 : ∀ (S₀ : List (MvPolynomial (Fin 2) K)) (H₀ : MvPolynomial (Fin 2) L),
      (∃ P ∈ S₀, P ≠ 0) →
      (∀ F : MvPolynomial (Fin 2) K, ¬ IsUnit F → ∃ P ∈ S₀, ¬ F ∣ P) →
      (∀ P ∈ S₀, H₀ ∣ P.map ι) → ∀ m ∈ H₀.support, m 0 = 0 := by
    intro S₀ H₀ hne₀ hno₀ hH₀
    obtain ⟨U, R, _, hR0, hRx0, hsum⟩ := exists_x0_zero_comb_of_no_common_divisor S₀ hne₀ hno₀
    have hHR : H₀ ∣ R.map ι := by
      have hmap_sum : ∀ (A B : List (MvPolynomial (Fin 2) K)),
          (∀ P ∈ B, H₀ ∣ P.map ι) →
          H₀ ∣ ((List.zipWith (· * ·) A B).sum).map ι := by
        intro A
        induction A with
        | nil => intro B _; simp
        | cons a A ih =>
          intro B hB
          cases B with
          | nil => simp
          | cons b B =>
            simp only [List.zipWith_cons_cons, List.sum_cons, map_add, map_mul]
            exact dvd_add (dvd_mul_of_dvd_right (hB b (List.mem_cons_self ..)) _)
              (ih B fun P hP => hB P (List.mem_cons_of_mem _ hP))
      rw [← hsum]
      exact hmap_sum U S₀ hH₀
    have hRmap0 : R.map ι ≠ 0 := fun h0 =>
      hR0 (MvPolynomial.map_injective ι ι.injective (h0.trans (map_zero _).symm))
    have hRmap_x0 : ∀ m ∈ (R.map ι).support, m 0 = 0 := by
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
      exact hRx0 m (MvPolynomial.mem_support_iff.mpr fun h => hm (by rw [h, map_zero]))
    exact x0_zero_of_dvd_x0_zero hRmap0 hRmap_x0 hHR
  have hH_x0 : ∀ m ∈ H.support, m 0 = 0 := haux_x0 S H hne hno hH
  let swK := MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  let swL := MvPolynomial.renameEquiv L (Equiv.swap (0 : Fin 2) 1)
  have hsw_map : ∀ P : MvPolynomial (Fin 2) K, (swK P).map ι = swL (P.map ι) :=
    fun P => MvPolynomial.map_rename ι (Equiv.swap (0 : Fin 2) 1) P
  let S' := S.map swK
  have hne' : ∃ P ∈ S', P ≠ 0 := by
    obtain ⟨P, hPS, hP0⟩ := hne
    exact ⟨swK P, List.mem_map_of_mem hPS, fun h => hP0 (swK.injective (h.trans (map_zero _).symm))⟩
  have hno' : ∀ F : MvPolynomial (Fin 2) K, ¬ IsUnit F → ∃ P ∈ S', ¬ F ∣ P := by
    intro F hFnu
    have hF'nu : ¬ IsUnit (swK.symm F) := fun hU =>
      hFnu (by simpa using hU.map swK.toRingHom)
    obtain ⟨P, hPS, hndvd⟩ := hno (swK.symm F) hF'nu
    refine ⟨swK P, List.mem_map_of_mem hPS, fun hdvd => hndvd ?_⟩
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨swK.symm q, by simpa using congrArg swK.symm hq⟩
  have hH' : ∀ P ∈ S', swL H ∣ P.map ι := by
    intro P hP
    obtain ⟨Q, hQS, rfl⟩ := List.mem_map.mp hP
    rw [hsw_map]
    obtain ⟨q, hq⟩ := hH Q hQS
    exact ⟨swL q, by rw [hq, map_mul]⟩
  have hswH_x0 : ∀ m ∈ (swL H).support, m 0 = 0 := haux_x0 S' (swL H) hne' hno' hH'
  have hH_x1 : ∀ m ∈ H.support, m 1 = 0 := by
    intro m hm
    have hmap_dom : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (exp2 (m 0) (m 1)) =
        exp2 (m 1) (m 0) := by
      simp only [exp2, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact add_comm _ _
    have hcoeff : MvPolynomial.coeff (exp2 (m 1) (m 0)) (swL H) = MvPolynomial.coeff m H := by
      conv_rhs => rw [eq_exp2 m]
      rw [← hmap_dom]
      exact MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
        (Equiv.swap (0 : Fin 2) 1).injective H (exp2 (m 0) (m 1))
    have hmem_sw : exp2 (m 1) (m 0) ∈ (swL H).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact MvPolynomial.mem_support_iff.mp hm
    simpa using hswH_x0 _ hmem_sw
  have hH0 : H ≠ 0 := by
    obtain ⟨P, hPS, hP0⟩ := hne
    intro h0
    have hd := hH P hPS
    rw [h0, zero_dvd_iff] at hd
    exact hP0 (MvPolynomial.map_injective ι ι.injective (hd.trans (map_zero _).symm))
  rw [isUnit_iff_totalDegree_eq_zero]
  refine ⟨hH0, Nat.eq_zero_of_le_zero (totalDegree_le_iff_fin2.mpr fun m hm => ?_)⟩
  rw [hH_x0 m hm, hH_x1 m hm]

/-- Base change preserves `finrank` of `Iset A m` (and hence `hilb` and `dhilb`). -/
private lemma finrank_Iset_base_change {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : Finset (Fin 2 → K)) (AL : Finset (Fin 2 → L))
    (hAL : ∀ y, y ∈ AL ↔ ∃ x ∈ A, algebraMap K L ∘ x = y) (m : ℕ) :
    finrank L (Iset AL m) = finrank K (Iset A m) := by
  let ι := algebraMap K L
  let bI := Module.finBasis K (Iset A m)
  let r := finrank K (Iset A m)
  let v : Fin r → Iset AL m := fun i =>
    ⟨(bI i).1.map ι, by
      rw [mem_Iset_iff]
      refine ⟨(totalDegree_map_le ι _).trans ((mem_V_iff K).mp (bI i).2.1), ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (hAL y).mp hy
      rw [eval_map_comp, (bI i).2.2 x hx, map_zero]⟩
  let bL := Module.Basis.ofVectorSpace K L
  have hlin : LinearIndependent L v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : (∑ i : Fin r, c i • ((bI i).1.map ι)) = 0 := by
      have := congrArg Subtype.val hc
      simpa [v] using this
    intro i₀
    apply bL.repr.injective
    ext α
    rw [map_zero, Finsupp.zero_apply]
    have hcoeff_zero : ∀ μ : Fin 2 →₀ ℕ,
        ∑ i : Fin r, bL.repr (c i) α * MvPolynomial.coeff μ (bI i).1 = 0 := by
      intro μ
      have hμ := congrArg (MvPolynomial.coeff μ) hval
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hμ
      simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_map, smul_eq_mul] at hμ
      have hrepr := congrArg (fun x => bL.repr x α) hμ
      rw [map_zero, Finsupp.zero_apply, map_sum] at hrepr
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at hrepr
      rw [← hrepr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm (c i), ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hsum_zero : (∑ i : Fin r, bL.repr (c i) α • bI i) = 0 := by
      apply Subtype.ext
      ext μ
      rw [Submodule.coe_sum, MvPolynomial.coeff_sum, Submodule.coe_zero, MvPolynomial.coeff_zero]
      simpa [MvPolynomial.coeff_smul, smul_eq_mul] using hcoeff_zero μ
    exact (Fintype.linearIndependent_iff.mp bI.linearIndependent) _ hsum_zero i₀
  have hspan : Submodule.span L (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨P, hP⟩ _
    let suppA : Finset (Module.Basis.ofVectorSpaceIndex K L) :=
      P.support.biUnion fun μ => (bL.repr (MvPolynomial.coeff μ P)).support
    let Pcomp (α : Module.Basis.ofVectorSpaceIndex K L) : MvPolynomial (Fin 2) K :=
      ∑ μ ∈ P.support, MvPolynomial.monomial μ (bL.repr (MvPolynomial.coeff μ P) α)
    have hP_eq : P = ∑ α ∈ suppA, bL α • (Pcomp α).map ι := by
      ext μ
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_map, smul_eq_mul]
      by_cases hμ : μ ∈ P.support
      · have hcomp_μ : ∀ α, MvPolynomial.coeff μ (Pcomp α) = bL.repr (MvPolynomial.coeff μ P) α := by
          intro α
          simp only [Pcomp, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single μ (fun ν _ hν => if_neg hν) (fun h => (h hμ).elim), if_pos rfl]
        simp_rw [hcomp_μ]
        have hsub : (bL.repr (MvPolynomial.coeff μ P)).support ⊆ suppA :=
          Finset.subset_biUnion_of_mem (fun ν => (bL.repr (MvPolynomial.coeff ν P)).support) hμ
        calc
          MvPolynomial.coeff μ P =
              ∑ α ∈ (bL.repr (MvPolynomial.coeff μ P)).support,
                bL.repr (MvPolynomial.coeff μ P) α • bL α := by
            have hlin_repr := bL.linearCombination_repr (MvPolynomial.coeff μ P)
            rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin_repr
            exact hlin_repr.symm
          _ = ∑ α ∈ suppA, bL.repr (MvPolynomial.coeff μ P) α • bL α :=
            Finset.sum_subset hsub fun α _ hα => by
              rw [Finsupp.notMem_support_iff.mp hα, zero_smul]
          _ = ∑ α ∈ suppA, bL α * ι (bL.repr (MvPolynomial.coeff μ P) α) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Algebra.smul_def, mul_comm]
      · rw [MvPolynomial.notMem_support_iff.mp hμ]
        symm
        refine Finset.sum_eq_zero fun α _ => ?_
        have h0 : MvPolynomial.coeff μ (Pcomp α) = 0 := by
          simp only [Pcomp, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          exact Finset.sum_eq_zero fun ν hν => if_neg (fun (h : ν = μ) => hμ (h ▸ hν))
        rw [h0, map_zero, mul_zero]
    have hPcomp_mem : ∀ α ∈ suppA, Pcomp α ∈ Iset A m := by
      intro α hα
      rw [mem_Iset_iff]
      refine ⟨totalDegree_le_iff_fin2.mpr fun μ hμ => ?_, ?_⟩
      · have hμP : μ ∈ P.support := by
          by_contra hnot
          have h0 : MvPolynomial.coeff μ (Pcomp α) = 0 := by
            simp only [Pcomp, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            exact Finset.sum_eq_zero fun ν hν => if_neg (fun (h : ν = μ) => hnot (h ▸ hν))
          exact MvPolynomial.mem_support_iff.mp hμ h0
        exact (le_totalDegree_fin2 hμP).trans ((mem_V_iff L).mp hP.1)
      · intro x hx
        have hev0 : eval (ι ∘ x) P = 0 := hP.2 (ι ∘ x) ((hAL (ι ∘ x)).mpr ⟨x, hx, rfl⟩)
        rw [hP_eq, map_sum] at hev0
        simp only [MvPolynomial.smul_eq_C_mul, eval_mul, eval_C, eval_map_comp] at hev0
        have hsum_lin : (∑ β ∈ suppA, eval x (Pcomp β) • bL β) = 0 := by
          convert hev0 using 2 with β
          rw [Algebra.smul_def, mul_comm]
        have hrepr0 := congrArg (fun z => bL.repr z α) hsum_lin
        rw [map_zero, Finsupp.zero_apply, map_sum] at hrepr0
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.smul_apply,
          smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at hrepr0
        rw [Finset.sum_eq_single α (fun β _ hβα => by simp [hβα]) (fun h => (h hα).elim)] at hrepr0
        simpa using hrepr0
    have hmem_span : (⟨P, hP⟩ : Iset AL m) =
        ∑ α ∈ suppA.attach,
          bL α.1 • (∑ i : Fin r, ι (bI.repr ⟨Pcomp α.1, hPcomp_mem α.1 α.2⟩ i) • v i) := by
      apply Subtype.ext
      change P = _
      rw [Submodule.coe_sum, hP_eq, ← Finset.sum_attach suppA (fun α => bL α • (Pcomp α).map ι)]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Submodule.coe_smul, Submodule.coe_sum]
      congr 1
      have hdecomp : Pcomp α.1 =
          ∑ i : Fin r, bI.repr ⟨Pcomp α.1, hPcomp_mem α.1 α.2⟩ i • (bI i).1 := by
        have hsr := congrArg Subtype.val (bI.sum_repr ⟨Pcomp α.1, hPcomp_mem α.1 α.2⟩).symm
        rwa [Submodule.coe_sum] at hsr
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, Submodule.coe_smul]
      dsimp only [v]
      rw [MvPolynomial.smul_eq_C_mul]
    rw [hmem_span]
    exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let bIL : Module.Basis (Fin r) L (Iset AL m) := Module.Basis.mk hlin (le_of_eq hspan.symm)
  rw [Module.finrank_eq_card_basis bIL, Fintype.card_fin]

/-- Over an arbitrary field `K`, a plateau `dhilb A n = dhilb A (n + 1) = d` with `1 ≤ d ≤ n`
forces `Iset A n` to have a non-unit common divisor. -/
private lemma davis_step {K : Type*} [Field K]
    (A : Finset (Fin 2 → K)) {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hn : dhilb A n = d) (hn1 : dhilb A (n + 1) = d) :
    ∃ F : MvPolynomial (Fin 2) K, ¬ IsUnit F ∧ ∀ P ∈ Iset A n, F ∣ P := by
  let L := FractionRing (Polynomial K)
  have hL_inf : Infinite L := by
    refine Infinite.of_injective
      (fun k : ℕ => algebraMap (Polynomial K) L (Polynomial.X ^ k)) ?_
    intro a b hab
    have h1 : (Polynomial.X : Polynomial K) ^ a = Polynomial.X ^ b :=
      IsFractionRing.injective (Polynomial K) L hab
    have h2 := congrArg Polynomial.natDegree h1
    simpa using h2
  let AL := A.image fun x => algebraMap K L ∘ x
  have hhilb_eq : ∀ m, hilb AL m = hilb A m := by
    intro m
    have h1 := hilb_add_finrank_Iset AL m
    have h2 := hilb_add_finrank_Iset A m
    have hI : finrank L (Iset AL m) = finrank K (Iset A m) :=
      finrank_Iset_base_change (L := L) A AL (fun y => Finset.mem_image) m
    have hV1 := plane_dimension L m
    have hV2 := plane_dimension K m
    dsimp only [V] at h1 h2
    omega
  have hdhilb_eq : ∀ m, dhilb AL m = dhilb A m := by
    intro m; cases m with
    | zero => exact hhilb_eq 0
    | succ m => dsimp only [dhilb]; rw [hhilb_eq (m + 1), hhilb_eq m]
  obtain ⟨H, hHnu, hHdvd⟩ :=
    davis_infinite_step (K := L) AL hd1 hdn (by rw [hdhilb_eq]; exact hn)
      (by rw [hdhilb_eq]; exact hn1)
  by_contra! hno
  let bI := Module.finBasis K (Iset A n)
  let S : List (MvPolynomial (Fin 2) K) := List.ofFn (fun i => (bI i).1)
  have hIn_pos : 1 ≤ finrank K (Iset A n) := by
    have h1 := dhilb_add_finrank_Jset A n
    have h2 : finrank K (Jset A n) ≤ finrank K (Iset A n) := by
      have : Jset A n = LinearMap.range ((lead K n).comp (Iset A n).subtype) := by
        ext p; simp [Jset, Subtype.exists]
      rw [this]
      exact LinearMap.finrank_range_le _
    omega
  have hneS : ∃ P ∈ S, P ≠ 0 := by
    let i₀ : Fin (finrank K (Iset A n)) := ⟨0, by omega⟩
    refine ⟨(bI i₀).1, List.mem_ofFn.mpr ⟨i₀, rfl⟩, ?_⟩
    intro h0
    exact bI.ne_zero i₀ (Subtype.ext h0)
  have hnoS : ∀ F : MvPolynomial (Fin 2) K, ¬ IsUnit F → ∃ P ∈ S, ¬ F ∣ P := by
    intro F hFnu
    by_contra! hall
    obtain ⟨Q, hQIn, hndvd⟩ := hno F hFnu
    have hQeq : (⟨Q, hQIn⟩ : Iset A n) = ∑ i, bI.repr ⟨Q, hQIn⟩ i • bI i :=
      (bI.sum_repr ⟨Q, hQIn⟩).symm
    have hQval : Q = ∑ i, bI.repr ⟨Q, hQIn⟩ i • (bI i).1 := by
      have := congrArg Subtype.val hQeq
      rwa [Submodule.coe_sum] at this
    apply hndvd
    rw [hQval]
    refine Finset.dvd_sum fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (hall (bI i).1 (List.mem_ofFn.mpr ⟨i, rfl⟩)) _
  have hH_S : ∀ P ∈ S, H ∣ P.map (algebraMap K L) := by
    intro P hP
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
    refine hHdvd ((bI i).1.map (algebraMap K L)) ?_
    rw [mem_Iset_iff]
    refine ⟨(totalDegree_map_le _ _).trans ((mem_V_iff K).mp (bI i).2.1), ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [eval_map_comp, (bI i).2.2 x hx, map_zero]
  exact hHnu (descent_common_divisor (algebraMap K L) S hneS hnoS hH_S)

/-- Davis's Lemma over an arbitrary field `K`:
if `1 ≤ d ≤ n` and `dhilb A n = dhilb A (n + 1) = d`, then there exists a nonzero polynomial
`G` of exact total degree `d` dividing every polynomial in `Iset A (n + 1)`. -/
private lemma davis_lemma {K : Type*} [Field K] :
    ∀ d : ℕ, 1 ≤ d → ∀ (A : Finset (Fin 2 → K)) (n : ℕ),
      d ≤ n → dhilb A n = d → dhilb A (n + 1) = d →
      ∃ G : MvPolynomial (Fin 2) K, G ≠ 0 ∧ G.totalDegree = d ∧
        ∀ P ∈ Iset A (n + 1), G ∣ P := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd1 A n hdn hn hn1
    obtain ⟨F, hFnu, hFdvd_n⟩ := davis_step A hd1 hdn hn hn1
    have hIn_ne : ∃ P ∈ Iset A n, P ≠ 0 := by
      have h1 := dhilb_add_finrank_Jset A n
      have h2 : finrank K (Jset A n) ≤ finrank K (Iset A n) := by
        have : Jset A n = LinearMap.range ((lead K n).comp (Iset A n).subtype) := by
          ext p; simp [Jset, Subtype.exists]
        rw [this]; exact LinearMap.finrank_range_le _
      by_contra! hall
      have hbot : Iset A n = ⊥ := by
        ext P; simp only [Submodule.mem_bot]
        exact ⟨fun hP => hall P hP, fun h0 => h0.symm ▸ (Iset A n).zero_mem⟩
      rw [hbot, finrank_bot] at h2; omega
    have hF0 : F ≠ 0 := by
      obtain ⟨P, hP, hP0⟩ := hIn_ne
      intro h0; have := hFdvd_n P hP; rw [h0, zero_dvd_iff] at this; exact hP0 this
    set c := F.totalDegree
    have hc1 : 1 ≤ c := by
      by_contra h
      exact hFnu (isUnit_iff_totalDegree_eq_zero.mpr ⟨hF0, by omega⟩)
    have hJn_dim : finrank K (Jset A n) = n + 1 - d := by
      have := dhilb_add_finrank_Jset A n; omega
    have hJn1_dim : finrank K (Jset A (n + 1)) = n + 2 - d := by
      have := dhilb_add_finrank_Jset A (n + 1); omega
    have hXY_eq : XY K (Jset A n) = Jset A (n + 1) := by
      have hge := finrank_XY_gt K (Jset_le_Hhom A n) (by omega)
      have hle : finrank K (XY K (Jset A n)) ≤ finrank K (Jset A (n + 1)) :=
        Submodule.finrank_mono (XY_Jset_le A n)
      exact Submodule.eq_of_le_of_finrank_eq (XY_Jset_le A n) (by omega)
    have hFdvd_n1 : ∀ P ∈ Iset A (n + 1), F ∣ P := by
      intro P hP
      have hleadP : lead K (n + 1) P ∈ XY K (Jset A n) := by
        rw [hXY_eq]; exact ⟨P, hP, rfl⟩
      rw [Submodule.mem_sup] at hleadP
      obtain ⟨_, ⟨_, ⟨P₀, hP₀, rfl⟩, rfl⟩, _, ⟨_, ⟨P₁, hP₁, rfl⟩, rfl⟩, hPeq⟩ := hleadP
      let R := P - (X 0 * P₀ + X 1 * P₁)
      have hR_In1 : R ∈ Iset A (n + 1) := by
        rw [mem_Iset_iff]
        refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le ((mem_V_iff K).mp hP.1)
          ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_))), fun b hb => ?_⟩
        · have h0 := MvPolynomial.totalDegree_mul (X (0 : Fin 2) : MvPolynomial (Fin 2) K) P₀
          have h1 : (X (0 : Fin 2) : MvPolynomial (Fin 2) K).totalDegree = 1 :=
            MvPolynomial.totalDegree_X 0
          have h2 := (mem_V_iff K).mp hP₀.1
          omega
        · have h0 := MvPolynomial.totalDegree_mul (X (1 : Fin 2) : MvPolynomial (Fin 2) K) P₁
          have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) K).totalDegree = 1 :=
            MvPolynomial.totalDegree_X 1
          have h2 := (mem_V_iff K).mp hP₁.1
          omega
        · simp [R, hP.2 b hb, hP₀.2 b hb, hP₁.2 b hb]
      have hR_lead : lead K (n + 1) R = 0 := by
        dsimp only [R]
        rw [map_sub, map_add]
        have hX0V : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∈ V K 1 := by rw [mem_V_iff]; simp
        have hX1V : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ∈ V K 1 := by rw [mem_V_iff]; simp
        have h0 := lead_mul_of_mem_V K hX0V hP₀.1
        have h1 := lead_mul_of_mem_V K hX1V hP₁.1
        rw [add_comm 1 n] at h0 h1
        rw [h0, h1, lead_eq_self_of_mem_Hhom K (MvPolynomial.isHomogeneous_X K 0),
          lead_eq_self_of_mem_Hhom K (MvPolynomial.isHomogeneous_X K 1)]
        change lead K (n + 1) P - ((LinearMap.mulLeft K (X 0)) (lead K n P₀) +
          (LinearMap.mulLeft K (X 1)) (lead K n P₁)) = 0
        rw [hPeq, sub_self]
      have hR_In : R ∈ Iset A n := ⟨(lead_eq_zero_iff_mem_V K hR_In1.1).mp hR_lead, hR_In1.2⟩
      have hP_split : P = R + (X 0 * P₀ + X 1 * P₁) := by simp [R]
      rw [hP_split]
      exact dvd_add (hFdvd_n R hR_In)
        (dvd_add (dvd_mul_of_dvd_right (hFdvd_n P₀ hP₀) _)
          (dvd_mul_of_dvd_right (hFdvd_n P₁ hP₁) _))
    have hc_le_n : c ≤ n := by
      obtain ⟨P, hP, hP0⟩ := hIn_ne
      exact (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (hFdvd_n P hP) hP0).trans
        ((mem_V_iff K).mp hP.1)
    let A' := A.filter fun b => eval b F ≠ 0
    have hI_iso : ∀ k, c ≤ k → k ≤ n + 1 →
        (Iset A' (k - c)).map (LinearMap.mulLeft K F) = Iset A k := by
      intro k hck hkn
      apply le_antisymm
      · rintro _ ⟨Q, hQ, rfl⟩
        change F * Q ∈ Iset A k
        rw [mem_Iset_iff]
        refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by
          have := (mem_V_iff K).mp hQ.1; omega), fun b hb => ?_⟩
        rw [eval_mul]
        by_cases hFb : eval b F = 0
        · rw [hFb, zero_mul]
        · rw [hQ.2 b (Finset.mem_filter.mpr ⟨hb, hFb⟩), mul_zero]
      · intro P hP
        have hFP : F ∣ P := hFdvd_n1 P (Iset_mono A hkn hP)
        obtain ⟨Q, rfl⟩ := hFP
        refine ⟨Q, ?_, rfl⟩
        change Q ∈ Iset A' (k - c)
        rw [mem_Iset_iff]
        refine ⟨?_, fun b hb => ?_⟩
        · by_cases hQ0 : Q = 0
          · simp [hQ0]
          · have hdeg := (mem_V_iff K).mp hP.1
            rw [MvPolynomial.totalDegree_mul_of_isDomain hF0 hQ0] at hdeg
            omega
        · have hb' := Finset.mem_filter.mp hb
          have h0 := hP.2 b hb'.1
          rw [eval_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_left hb'.2
    have hleadF0 : lead K c F ≠ 0 := by
      intro h0
      have hle : F.totalDegree ≤ c - 1 := by
        obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le' hc1
        have hFV : F ∈ V K (c' + 1) := by rw [mem_V_iff]; omega
        rw [hc'] at h0
        have := (lead_eq_zero_iff_mem_V K hFV).mp h0
        have := (mem_V_iff K).mp this
        omega
      omega
    have hJ_iso : ∀ k, c ≤ k → k ≤ n + 1 →
        (Jset A' (k - c)).map (LinearMap.mulLeft K (lead K c F)) = Jset A k := by
      intro k hck hkn
      have hFV : F ∈ V K c := (mem_V_iff K).mpr le_rfl
      have hsum : c + (k - c) = k := by omega
      ext p
      simp only [Jset, Submodule.mem_map, LinearMap.mulLeft_apply]
      constructor
      · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
        refine ⟨F * Q, ?_, ?_⟩
        · rw [← hI_iso k hck hkn]; exact ⟨Q, hQ, rfl⟩
        · have := lead_mul_of_mem_V K hFV hQ.1
          rwa [hsum] at this
      · rintro ⟨P, hP, rfl⟩
        rw [← hI_iso k hck hkn] at hP
        obtain ⟨Q, hQ, rfl⟩ := hP
        refine ⟨lead K (k - c) Q, ⟨Q, hQ, rfl⟩, ?_⟩
        have hmul := lead_mul_of_mem_V K hFV hQ.1
        rw [hsum] at hmul
        exact hmul.symm
    have hJ'_n : finrank K (Jset A' (n - c)) = n + 1 - d := by
      rw [← finrank_map_mulLeft K hleadF0, hJ_iso n hc_le_n (Nat.le_succ n), hJn_dim]
    have hJ'_n1 : finrank K (Jset A' (n + 1 - c)) = n + 2 - d := by
      rw [← finrank_map_mulLeft K hleadF0, hJ_iso (n + 1) (by omega) le_rfl, hJn1_dim]
    have hc_le_d : c ≤ d := by
      have h1 := dhilb_add_finrank_Jset A' (n - c)
      omega
    by_cases hcd : c = d
    · exact ⟨F, hF0, hcd, hFdvd_n1⟩
    · have hdc1 : 1 ≤ d - c := by omega
      have hdn' : d - c ≤ n - c := by omega
      have hn' : dhilb A' (n - c) = d - c := by
        have h1 := dhilb_add_finrank_Jset A' (n - c); omega
      have hn1' : dhilb A' (n - c + 1) = d - c := by
        have hidx : n - c + 1 = n + 1 - c := by omega
        have h1 := dhilb_add_finrank_Jset A' (n + 1 - c)
        rw [hidx]; omega
      obtain ⟨G', hG'0, hG'deg, hG'dvd⟩ :=
        ih (d - c) (by omega) hdc1 A' (n - c) hdn' hn' hn1'
      refine ⟨F * G', mul_ne_zero hF0 hG'0, ?_, ?_⟩
      · rw [MvPolynomial.totalDegree_mul_of_isDomain hF0 hG'0, hG'deg]; omega
      · intro P hP
        rw [← hI_iso (n + 1) (by omega) le_rfl] at hP
        obtain ⟨Q, hQ, rfl⟩ := hP
        have hQ' : Q ∈ Iset A' (n - c + 1) := by
          have hidx : n + 1 - c = n - c + 1 := by omega
          rwa [← hidx]
        obtain ⟨R, hR⟩ := hG'dvd Q hQ'
        exact ⟨R, by change F * Q = F * G' * R; rw [hR, mul_assoc]⟩

end DavisLemma

section MainProof

private abbrev H2Goal (K : Type) [Field K] (A : Finset (Fin 2 → K)) (a : Fin 2 → K) (m : ℕ) : Prop :=
  ∃ e L : ℕ, 0 < e ∧ e ≤ L ∧ m + 2 = e + L ∧ e * L ≤ A.card ∧
    ∃ F : MvPolynomial (Fin 2) K, Irreducible F ∧ eval a F = 0 ∧
      0 < F.totalDegree ∧ F.totalDegree ≤ e ∧
      ∃ B ⊆ A, a ∈ B ∧ F.totalDegree * L ≤ B.card ∧ ∀ b ∈ B, eval b F = 0

private lemma sum_min_triangle (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), min (j + 1) (m + 1 - j) = ((m + 2) / 2) * ((m + 3) / 2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp
    | 1 => simp [Finset.sum_range_succ]
    | m + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel_left, zero_add]
      have hleft : min 1 (m + 2 + 1 - 0) = 1 := by omega
      have hright : min (m + 2 + 1) 1 = 1 := by omega
      rw [hleft, hright]
      have hmid : (∑ j ∈ Finset.range (m + 1), min (j + 1 + 1) (m + 2 + 1 - (j + 1))) =
          (∑ j ∈ Finset.range (m + 1), min (j + 1) (m + 1 - j)) + (m + 1) := by
        calc
          ∑ j ∈ Finset.range (m + 1), min (j + 1 + 1) (m + 2 + 1 - (j + 1))
            = ∑ j ∈ Finset.range (m + 1), (min (j + 1) (m + 1 - j) + 1) :=
              Finset.sum_congr rfl fun j hj => by have := Finset.mem_range.mp hj; omega
          _ = (∑ j ∈ Finset.range (m + 1), min (j + 1) (m + 1 - j)) +
                ∑ _j ∈ Finset.range (m + 1), 1 := Finset.sum_add_distrib
          _ = (∑ j ∈ Finset.range (m + 1), min (j + 1) (m + 1 - j)) + (m + 1) := by simp
      rw [hmid, ih m (by omega)]
      have hdiv1 : (m + 2 + 2) / 2 = (m + 2) / 2 + 1 := by omega
      have hdiv2 : (m + 2 + 3) / 2 = (m + 3) / 2 + 1 := by omega
      have hsum_div : (m + 2) / 2 + (m + 3) / 2 = m + 2 := by omega
      rw [hdiv1, hdiv2]
      nlinarith

private lemma four_mul_le_sq_add (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

private lemma case1_card_bound {m d d₂ a'' : ℕ} (h2d : 2 * d ≤ m) (hd₂ : d₂ ≤ d)
    (h1 : 4 * (a'' + d₂ * (m + 2 - d)) ≤ (m + 2) ^ 2) :
    4 * a'' ≤ (m - d₂ + 2) ^ 2 := by
  have hsub : ((m - d₂ : ℕ) : ℤ) = (m : ℤ) - d₂ := by omega
  have hL : ((m + 2 - d : ℕ) : ℤ) = (m : ℤ) + 2 - d := by omega
  zify at h1 h2d hd₂ ⊢
  rw [hsub]
  rw [hL] at h1
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ d₂ by omega) (show (0 : ℤ) ≤ (m : ℤ) - 2 * d by omega)]

private lemma case1_e_le_L {m d d₂ e' L' a'' a_card : ℕ}
    (h2d : 2 * d ≤ m) (hd₂ : d₂ ≤ d) (he'_le : e' ≤ L')
    (hm'_eq : m - d₂ + 2 = e' + L') (heL'_le : e' * L' ≤ a'')
    (h2 : a'' + d₂ * (m + 2 - d) < a_card) (hcard : 4 * a_card ≤ (m + 2) ^ 2) :
    e' + d₂ ≤ L' := by
  by_contra! hgt
  have hm' : ((m - d₂ : ℕ) : ℤ) = (m : ℤ) - d₂ := by omega
  have hL : ((m + 2 - d : ℕ) : ℤ) = (m : ℤ) + 2 - d := by omega
  zify at h2d hd₂ he'_le hm'_eq heL'_le h2 hcard hgt
  rw [hm'] at hm'_eq
  rw [hL] at h2
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ d₂ by omega) (show (0 : ℤ) ≤ (m : ℤ) - 2 * d by omega),
    mul_nonneg (show (0 : ℤ) ≤ (e' : ℤ) + d₂ - L' by omega)
      (show (0 : ℤ) ≤ (d₂ : ℤ) + L' - e' by omega)]

private lemma prod_ge_of_inner {a b c d : ℕ} (hab : a + b = c + d) (hcd : c ≤ d) (hac : a ≤ c) :
    a * b ≤ c * d := by
  zify at hab hcd hac ⊢
  nlinarith

private lemma prod_lt_of_strict_inner {a b c d : ℕ} (hab : a + b = c + d) (hcd : c ≤ d) (hac : a < c) :
    a * b < c * d := by
  zify at hab hcd hac ⊢
  nlinarith

private lemma h2_case1 {m : ℕ} (hm : 0 < m)
    (ih : ∀ m' < m, 0 < m' →
      ∀ (K : Type) [Field K] (A : Finset (Fin 2 → K)) (a : Fin 2 → K), a ∈ A →
        4 * A.card ≤ (m' + 2) ^ 2 →
        (∀ P : MvPolynomial (Fin 2) K, P.totalDegree < m' →
          (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0) →
        H2Goal K A a m')
    {K : Type} [Field K] {A : Finset (Fin 2 → K)} {a : Fin 2 → K} (ha : a ∈ A)
    (hcard : 4 * A.card ≤ (m + 2) ^ 2)
    (hard : ∀ P : MvPolynomial (Fin 2) K, P.totalDegree < m →
      (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0)
    (hdh_pos : ∀ k ≤ m, 1 ≤ dhilb A k)
    (hcase : ∃ k ≤ m, dhilb A k < min (k + 1) (m + 1 - k)) :
    H2Goal K A a m := by
  obtain ⟨k₀, hk₀_le, hk₀_lt⟩ := hcase
  have hk₀_lt_m : k₀ < m := by
    by_contra h
    have hkm : k₀ = m := by omega
    rw [hkm] at hk₀_lt
    have := hdh_pos m le_rfl
    omega
  let S := (Finset.range m).filter fun j => k₀ ≤ j ∧ dhilb A j + j ≤ m
  have hk₀_mem : k₀ ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hk₀_lt_m, le_rfl, by omega⟩
  let n := S.max' ⟨k₀, hk₀_mem⟩
  have hn_mem : n ∈ S := Finset.max'_mem S ⟨k₀, hk₀_mem⟩
  have hn_lt_m : n < m := Finset.mem_range.mp (Finset.mem_filter.mp hn_mem).1
  have hk₀_le_n : k₀ ≤ n := (Finset.mem_filter.mp hn_mem).2.1
  have hn_sum : dhilb A n + n ≤ m := (Finset.mem_filter.mp hn_mem).2.2
  have hdh_antitone : ∀ j, k₀ ≤ j → dhilb A j ≤ dhilb A k₀ := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hkj ihj =>
      have hstep := dhilb_antitone_step A (n := j) (by omega)
      omega
  have hn1_ge : m + 1 ≤ dhilb A (n + 1) + (n + 1) := by
    by_cases hnm : n + 1 = m
    · rw [hnm]; have := hdh_pos m le_rfl; omega
    · by_contra! hlt
      have hmem : n + 1 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, by omega⟩
      have hle := Finset.le_max' S (n + 1) hmem
      omega
  have hn_step : dhilb A (n + 1) ≤ dhilb A n :=
    dhilb_antitone_step A (n := n) (by have := hdh_antitone n hk₀_le_n; omega)
  set d := dhilb A n
  have hd_eq : d = m - n := by omega
  have hdn1 : dhilb A (n + 1) = d := by omega
  have hd1 : 1 ≤ d := hdh_pos n (by omega)
  have hdn : d ≤ n := by have := hdh_antitone n hk₀_le_n; omega
  have htail : ∀ j, n + 1 ≤ j → j ≤ m → m + 1 - j ≤ dhilb A j := by
    intro j hj1 hjm
    by_cases hjm' : j = m
    · rw [hjm']; have := hdh_pos m le_rfl; omega
    · by_contra! hlt
      have hmem : j ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, by omega⟩
      have hle := Finset.le_max' S j hmem
      omega
  obtain ⟨G, hG0, hGdeg, hGdvd⟩ := davis_lemma d hd1 A n hdn rfl hdn1
  let A' := A.filter fun b => eval b G ≠ 0
  let BG := A.filter fun b => eval b G = 0
  have hI_iso : ∀ k, d ≤ k → k ≤ n + 1 →
      (Iset A' (k - d)).map (LinearMap.mulLeft K G) = Iset A k := by
    intro k hdk hkn
    apply le_antisymm
    · rintro _ ⟨Q, hQ, rfl⟩
      change G * Q ∈ Iset A k
      rw [mem_Iset_iff]
      refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by
        have := (mem_V_iff K).mp hQ.1; omega), fun b hb => ?_⟩
      rw [eval_mul]
      by_cases hGb : eval b G = 0
      · rw [hGb, zero_mul]
      · rw [hQ.2 b (Finset.mem_filter.mpr ⟨hb, hGb⟩), mul_zero]
    · intro P hP
      obtain ⟨Q, rfl⟩ := hGdvd P (Iset_mono A hkn hP)
      refine ⟨Q, ?_, rfl⟩
      change Q ∈ Iset A' (k - d)
      rw [mem_Iset_iff]
      refine ⟨?_, fun b hb => ?_⟩
      · by_cases hQ0 : Q = 0
        · simp [hQ0]
        · have hdeg := (mem_V_iff K).mp hP.1
          rw [MvPolynomial.totalDegree_mul_of_isDomain hG0 hQ0, hGdeg] at hdeg
          omega
      · have hb' := Finset.mem_filter.mp hb
        have h0 := hP.2 b hb'.1
        rw [eval_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left hb'.2
  have hI'_n : finrank K (Iset A' (n - d)) = finrank K (Iset A n) := by
    rw [← finrank_map_mulLeft K hG0, hI_iso n hdn (Nat.le_succ n)]
  have hI'_n1 : finrank K (Iset A' (n - d + 1)) = finrank K (Iset A (n + 1)) := by
    have hidx : n - d + 1 = n + 1 - d := by omega
    rw [hidx, ← finrank_map_mulLeft K hG0, hI_iso (n + 1) (by omega) le_rfl]
  have hdh'_zero : dhilb A' (n - d + 1) = 0 := by
    dsimp only [dhilb]
    have h1 := hilb_add_finrank_Iset A' (n - d)
    have h2 := hilb_add_finrank_Iset A' (n - d + 1)
    have h3 := hilb_add_finrank_Iset A n
    have h4 := hilb_add_finrank_Iset A (n + 1)
    have hV' := finrank_V_succ K (n - d)
    have hV := finrank_V_succ K n
    have hdhn1 : hilb A (n + 1) - hilb A n = d := hdn1
    have hmono := hilb_le_succ A n
    have hmono' := hilb_le_succ A' (n - d)
    omega
  have hhilb'_card : hilb A' (n - d) = A'.card :=
    dhilb_zero_implies_hilb_eq_card A' hdh'_zero
  have haG : eval a G = 0 := by
    by_contra haG_ne
    have haA' : a ∈ A' := Finset.mem_filter.mpr ⟨ha, haG_ne⟩
    have hsurj := (hilb_eq_card_iff_surj A' (n - d)).mp hhilb'_card
    obtain ⟨⟨P, hP⟩, hPeval⟩ := hsurj (fun x : A' => if x.1 = a then (1 : K) else 0)
    have hPa : eval a P = 1 := by
      have := congrFun hPeval ⟨a, haA'⟩; simpa [evalMap] using this
    have hGP_deg : (G * P).totalDegree < m := by
      have h1 := MvPolynomial.totalDegree_mul G P
      have h2 := (mem_V_iff K).mp hP
      omega
    have hGP_van : ∀ b ∈ A, b ≠ a → eval b (G * P) = 0 := by
      intro b hb hba
      rw [eval_mul]
      by_cases hGb : eval b G = 0
      · rw [hGb, zero_mul]
      · have hbA' : b ∈ A' := Finset.mem_filter.mpr ⟨hb, hGb⟩
        have hPb : eval b P = 0 := by
          have := congrFun hPeval ⟨b, hbA'⟩; simpa [evalMap, hba] using this
        rw [hPb, mul_zero]
    have h0 := hard (G * P) hGP_deg hGP_van
    rw [eval_mul, hPa, mul_one] at h0
    exact haG_ne h0
  set L₀ := m + 2 - d
  have hL₀_eq : L₀ = n + 2 := by omega
  have hBG_add : BG.card + A'.card = A.card := card_filter_add_not A (fun b => eval b G = 0)
  have htail_sum : d * (d + 1) ≤ 2 * (hilb A m - hilb A n) := by
    have hdiff : hilb A m - hilb A n = ∑ j ∈ Finset.Ico (n + 1) (m + 1), dhilb A j := by
      rw [← sum_dhilb A m, ← sum_dhilb A n]
      have hsplit : Finset.range (m + 1) = Finset.range (n + 1) ∪ Finset.Ico (n + 1) (m + 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) (m + 1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, add_tsub_cancel_left]
    rw [hdiff]
    have hlb : ∑ j ∈ Finset.Ico (n + 1) (m + 1), (m + 1 - j) ≤
        ∑ j ∈ Finset.Ico (n + 1) (m + 1), dhilb A j :=
      Finset.sum_le_sum fun j hj => by
        have := Finset.mem_Ico.mp hj
        exact htail j this.1 (by omega)
    have htri : 2 * ∑ j ∈ Finset.Ico (n + 1) (m + 1), (m + 1 - j) = d * (d + 1) := by
      have hbij : ∑ j ∈ Finset.Ico (n + 1) (m + 1), (m + 1 - j) =
          ∑ i ∈ Finset.range d, (i + 1) := by
        refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro i hi; rw [Finset.mem_range] at hi
          exact ⟨m - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj; omega
      rw [hbij]
      clear hbij hlb hdiff
      induction d with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, mul_add, ihk]; ring
    omega
  have hBG_card : d * L₀ ≤ BG.card := by
    have h1 := hilb_add_finrank_Iset A n
    have h2 := hilb_add_finrank_Iset A' (n - d)
    have hV1 := plane_dimension K n
    have hV2 := plane_dimension K (n - d)
    have hle_m : hilb A m ≤ A.card := hilb_le_card A m
    have hle_nm : hilb A n ≤ hilb A m := hilb_mono A (by omega)
    set q := n - d
    have hnd : n = d + q := by omega
    have hV_id : (n + 1) * (n + 2) = (q + 1) * (q + 2) + d * (2 * q + d + 3) := by
      rw [hnd]; ring
    have hsum_id : d * (2 * q + d + 3) + d * (d + 1) = 2 * (d * L₀) := by
      rw [hL₀_eq, hnd]; ring
    dsimp only [V] at h1 h2
    omega
  have hdL₀_le_A : d * L₀ ≤ A.card := hBG_card.trans (Finset.card_le_card (Finset.filter_subset _ _))
  obtain ⟨uG, LG, huG, hLG_prod, hLG_irr, hLG_deg⟩ := exists_irreducible_factors hG0
  by_cases hgood : ∃ F ∈ LG, eval a F = 0 ∧ F.totalDegree * L₀ ≤ (A.filter fun b => eval b F = 0).card
  · obtain ⟨F, hFLG, hFa, hFcard⟩ := hgood
    have hFir := hLG_irr F hFLG
    have hFdeg_le : F.totalDegree ≤ d := by
      rw [← hGdeg, ← hLG_deg]
      exact List.le_sum_of_mem (List.mem_map_of_mem hFLG)
    exact ⟨d, L₀, hd1, by omega, by omega, hdL₀_le_A, F, hFir, hFa,
      totalDegree_pos_of_irreducible hFir, hFdeg_le, A.filter fun b => eval b F = 0,
      Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨ha, hFa⟩, hFcard,
      fun b hb => (Finset.mem_filter.mp hb).2⟩
  · push Not at hgood
    let p : MvPolynomial (Fin 2) K → Bool := fun F => decide (eval a F = 0)
    let L₁ := LG.filter p
    let L₂ := LG.filter fun F => !p F
    let G₁ := L₁.prod
    let G₂ := L₂.prod
    have hL₁_irr : ∀ F ∈ L₁, Irreducible F := fun F hF => hLG_irr F (List.mem_filter.mp hF).1
    have hL₂_irr : ∀ F ∈ L₂, Irreducible F := fun F hF => hLG_irr F (List.mem_filter.mp hF).1
    have hG₁_deg : G₁.totalDegree = (L₁.map MvPolynomial.totalDegree).sum :=
      totalDegree_list_prod_eq fun F hF => (hL₁_irr F hF).ne_zero
    have hG₂_deg : G₂.totalDegree = (L₂.map MvPolynomial.totalDegree).sum :=
      totalDegree_list_prod_eq fun F hF => (hL₂_irr F hF).ne_zero
    have hdeg_split : G₁.totalDegree + G₂.totalDegree = d := by
      rw [hG₁_deg, hG₂_deg, sum_map_filter_split MvPolynomial.totalDegree p LG, hLG_deg, hGdeg]
    have hL₁_ne : L₁ ≠ [] := by
      intro hemp
      have ha_prod : eval a LG.prod = 0 := by
        rw [← hLG_prod, eval_mul] at haG
        exact (mul_eq_zero.mp haG).resolve_left (eval_ne_zero_of_isUnit huG a)
      obtain ⟨F, hFLG, hFa⟩ := exists_mem_eval_zero_of_prod_zero ha_prod
      have : F ∈ L₁ := List.mem_filter.mpr ⟨hFLG, decide_eq_true hFa⟩
      rw [hemp] at this; simp at this
    have hG₁_card_lt : (A.filter fun b => eval b G₁ = 0).card < G₁.totalDegree * L₀ := by
      calc
        (A.filter fun b => eval b G₁ = 0).card
          ≤ (L₁.map fun F => (A.filter fun b => eval b F = 0).card).sum := card_filter_prod_le L₁
        _ < (L₁.map fun F => F.totalDegree * L₀).sum :=
            sum_map_lt_sum_map hL₁_ne fun F hF => by
              have hf := List.mem_filter.mp hF
              exact hgood F hf.1 (of_decide_eq_true hf.2)
        _ = G₁.totalDegree * L₀ := by rw [sum_map_mul_right, hG₁_deg]
    have hBG_sub : BG ⊆ (A.filter fun b => eval b G₁ = 0) ∪ (A.filter fun b => eval b G₂ = 0) := by
      intro b hb
      obtain ⟨hbA, hbG⟩ := Finset.mem_filter.mp hb
      rw [← hLG_prod, eval_mul] at hbG
      have hbL : eval b LG.prod = 0 := (mul_eq_zero.mp hbG).resolve_left (eval_ne_zero_of_isUnit huG b)
      obtain ⟨F, hFLG, hFb⟩ := exists_mem_eval_zero_of_prod_zero hbL
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hFa : eval a F = 0
      · left
        refine ⟨hbA, ?_⟩
        obtain ⟨q, hq⟩ := List.dvd_prod (List.mem_filter.mpr ⟨hFLG, decide_eq_true hFa⟩ : F ∈ L₁)
        change eval b L₁.prod = 0; rw [hq, eval_mul, hFb, zero_mul]
      · right
        refine ⟨hbA, ?_⟩
        have hF2 : F ∈ L₂ := List.mem_filter.mpr ⟨hFLG, by simp [p, hFa]⟩
        obtain ⟨q, hq⟩ := List.dvd_prod hF2
        change eval b L₂.prod = 0; rw [hq, eval_mul, hFb, zero_mul]
    set d₁ := G₁.totalDegree
    set d₂ := G₂.totalDegree
    have hG₂_card_gt : d₂ * L₀ < (A.filter fun b => eval b G₂ = 0).card := by
      have hun := (Finset.card_le_card hBG_sub).trans (Finset.card_union_le _ _)
      have hmul : d * L₀ = d₁ * L₀ + d₂ * L₀ := by rw [← hdeg_split, add_mul]
      omega
    have hd₂_pos : 1 ≤ d₂ := by
      by_contra h
      have hd₂0 : d₂ = 0 := by omega
      have hL₂_emp : L₂ = [] := by
        cases hL2 : L₂ with
        | nil => rfl
        | cons F M =>
          have hFpos := totalDegree_pos_of_irreducible (hL₂_irr F (hL2 ▸ List.mem_cons_self ..))
          rw [hL2, List.map_cons, List.sum_cons] at hG₂_deg
          omega
      have : (A.filter fun b => eval b G₂ = 0).card = 0 := by simp [G₂, hL₂_emp]
      omega
    have hd₁_pos : 1 ≤ d₁ := by
      cases hL1 : L₁ with
      | nil => exact (hL₁_ne hL1).elim
      | cons F M =>
        have hFpos := totalDegree_pos_of_irreducible (hL₁_irr F (hL1 ▸ List.mem_cons_self ..))
        rw [hL1, List.map_cons, List.sum_cons] at hG₁_deg
        omega
    let A'' := A.filter fun b => eval b G₂ ≠ 0
    have hA''_add : (A.filter fun b => eval b G₂ = 0).card + A''.card = A.card :=
      card_filter_add_not A (fun b => eval b G₂ = 0)
    have hA''_lt : A''.card + d₂ * L₀ < A.card := by omega
    have haG₂ : eval a G₂ ≠ 0 :=
      eval_prod_ne_zero_of_forall fun F hF => by
        have hf := (List.mem_filter.mp hF).2
        simpa [p] using hf
    have haA'' : a ∈ A'' := Finset.mem_filter.mpr ⟨ha, haG₂⟩
    set m' := m - d₂
    have hm'_pos : 0 < m' := by omega
    have hm'_lt : m' < m := by omega
    have hcard'' : 4 * A''.card ≤ (m' + 2) ^ 2 :=
      case1_card_bound (d := d) (d₂ := d₂) (by omega) (by omega) (by
        change 4 * (A''.card + d₂ * L₀) ≤ (m + 2) ^ 2
        omega)
    have hard'' : ∀ P : MvPolynomial (Fin 2) K, P.totalDegree < m' →
        (∀ b ∈ A'', b ≠ a → eval b P = 0) → eval a P = 0 := by
      intro P hPdeg hPvan
      have hPG_deg : (P * G₂).totalDegree < m :=
        Nat.lt_of_le_of_lt (MvPolynomial.totalDegree_mul P G₂) (by omega)
      have hPG_van : ∀ b ∈ A, b ≠ a → eval b (P * G₂) = 0 := by
        intro b hb hba
        rw [eval_mul]
        by_cases hG₂b : eval b G₂ = 0
        · rw [hG₂b, mul_zero]
        · rw [hPvan b (Finset.mem_filter.mpr ⟨hb, hG₂b⟩) hba, zero_mul]
      have h0 := hard (P * G₂) hPG_deg hPG_van
      rw [eval_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_right haG₂
    obtain ⟨e', L', he'_pos, he'_le, hm'_eq, heL'_le, F, hFir, hFa, hFpos, hFdeg, B', hB'sub, haB', hB'card, hB'van⟩ :=
      ih m' hm'_lt hm'_pos K A'' a haA'' hcard'' hard''
    have hB'A : B' ⊆ A := hB'sub.trans (Finset.filter_subset _ _)
    by_cases hL'_gt : L₀ < L'
    · refine ⟨d, L₀, hd1, by omega, by omega, hdL₀_le_A, F, hFir, hFa, hFpos, by omega,
        B', hB'A, haB', ?_, hB'van⟩
      exact (Nat.mul_le_mul_left F.totalDegree (le_of_lt hL'_gt)).trans hB'card
    · push Not at hL'_gt
      have he_le_L : e' + d₂ ≤ L' :=
        case1_e_le_L (by omega) (by omega) he'_le hm'_eq heL'_le hA''_lt hcard
      have heL_le : (e' + d₂) * L' ≤ A.card := by
        have h1 : d₂ * L' ≤ d₂ * L₀ := Nat.mul_le_mul_left d₂ hL'_gt
        rw [add_mul]
        omega
      exact ⟨e' + d₂, L', by omega, he_le_L, by omega, heL_le, F, hFir, hFa, hFpos,
        by omega, B', hB'A, haB', hB'card, hB'van⟩

private lemma h2_case2_pair {K : Type} [Field K] {A : Finset (Fin 2 → K)} {m : ℕ} (hm : 0 < m)
    (hA_eq : A.card = ((m + 2) / 2) * ((m + 3) / 2))
    (hhilb_m_eq : hilb A m = ((m + 2) / 2) * ((m + 3) / 2))
    (hdh_eq : ∀ j ≤ m, dhilb A j = min (j + 1) (m + 1 - j)) :
    ∃ P₁ P₂ : MvPolynomial (Fin 2) K,
      P₁ ∈ Iset A ((m + 2) / 2) ∧ P₂ ∈ Iset A ((m + 3) / 2) ∧
      P₁ ≠ 0 ∧ P₁.totalDegree = (m + 2) / 2 ∧ ¬ P₁ ∣ P₂ := by
  set k₁ := (m + 2) / 2
  set k₂ := (m + 3) / 2
  have hk_sum : k₁ + k₂ = m + 2 := by omega
  have hk_le : k₁ ≤ k₂ := by omega
  have hk_diff : k₂ ≤ k₁ + 1 := by omega
  have hk₁_pos : 1 ≤ k₁ := by omega
  have hI_prev_zero : finrank K (Iset A (k₁ - 1)) = 0 := by
    have h1 := hilb_add_finrank_Iset A (k₁ - 1)
    have hV := plane_dimension K (k₁ - 1)
    have hh : hilb A (k₁ - 1) = ∑ j ∈ Finset.range k₁, (j + 1) := by
      rw [← sum_dhilb A (k₁ - 1), show k₁ - 1 + 1 = k₁ by omega]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk := Finset.mem_range.mp hj
      rw [hdh_eq j (by omega)]
      omega
    have htri : 2 * ∑ j ∈ Finset.range k₁, (j + 1) = k₁ * (k₁ + 1) := by
      clear hh h1 hV
      induction k₁ with
      | zero => simp
      | succ s ihs => rw [Finset.sum_range_succ, mul_add, ihs]; ring
    have hidx : (k₁ - 1 + 1) * (k₁ - 1 + 2) = k₁ * (k₁ + 1) := by
      have h1' : k₁ - 1 + 1 = k₁ := by omega
      have h2' : k₁ - 1 + 2 = k₁ + 1 := by omega
      rw [h1', h2']
    dsimp only [V] at h1
    omega
  have hI_prev_bot : Iset A (k₁ - 1) = ⊥ :=
    (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot, hI_prev_zero])).symm
  by_cases heq_k : k₁ = k₂
  · have hfin : finrank K (Iset A k₁) = 2 := by
      have h1 := finrank_Iset_succ A (k₁ - 1)
      have h2 := dhilb_add_finrank_Jset A k₁
      rw [show k₁ - 1 + 1 = k₁ by omega] at h1
      have hdh_k1 : dhilb A k₁ = k₁ - 1 := by rw [hdh_eq k₁ (by omega)]; omega
      omega
    let b := Module.finBasis K (Iset A k₁)
    let i0 : Fin (finrank K (Iset A k₁)) := ⟨0, by omega⟩
    let i1 : Fin (finrank K (Iset A k₁)) := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    let P₁ := (b i0).1
    let P₂ := (b i1).1
    have hP₁_In : P₁ ∈ Iset A k₁ := (b i0).2
    have hP₂_In : P₂ ∈ Iset A k₂ := heq_k ▸ (b i1).2
    have hP₁0 : P₁ ≠ 0 := fun h0 => b.ne_zero i0 (Subtype.ext h0)
    have hP₁_deg : P₁.totalDegree = k₁ := by
      have hle := (mem_V_iff K).mp hP₁_In.1
      by_contra hlt
      have hmem : P₁ ∈ Iset A (k₁ - 1) := ⟨(mem_V_iff K).mpr (by omega), hP₁_In.2⟩
      rw [hI_prev_bot, Submodule.mem_bot] at hmem
      exact hP₁0 hmem
    refine ⟨P₁, P₂, hP₁_In, hP₂_In, hP₁0, hP₁_deg, ?_⟩
    rintro ⟨R, hR⟩
    have hR_deg0 : R.totalDegree = 0 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hP₂le : P₂.totalDegree ≤ k₁ := (mem_V_iff K).mp (heq_k ▸ hP₂_In).1
        rw [hR, MvPolynomial.totalDegree_mul_of_isDomain hP₁0 hR0, hP₁_deg] at hP₂le
        omega
    have hRC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hR_deg0
    let c := MvPolynomial.coeff 0 R
    have hP₂_eq : b i1 = c • b i0 := by
      apply Subtype.ext
      change P₂ = c • P₁
      rw [hR, hRC, mul_comm, MvPolynomial.smul_eq_C_mul]
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun i => if i = i1 then (1 : K) else if i = i0 then -c else 0)
    have hsum0 : (∑ i : Fin (finrank K (Iset A k₁)),
        (if i = i1 then (1 : K) else if i = i0 then -c else 0) • b i) = 0 := by
      have hfin2 : (Finset.univ : Finset (Fin (finrank K (Iset A k₁)))) = {i0, i1} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hi := i.2
        rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      rw [hfin2, Finset.sum_pair h01]
      simp only [h01, ↓reduceIte, hP₂_eq, one_smul]
      rw [← add_smul, neg_add_cancel, zero_smul]
    have h10 := hlin hsum0 i1
    simp at h10
  · have hk₂_eq : k₂ = k₁ + 1 := by omega
    have hfin1 : finrank K (Iset A k₁) = 1 := by
      have h1 := finrank_Iset_succ A (k₁ - 1)
      have h2 := dhilb_add_finrank_Jset A k₁
      rw [show k₁ - 1 + 1 = k₁ by omega] at h1
      have hdh_k1 : dhilb A k₁ = k₁ := by rw [hdh_eq k₁ (by omega)]; omega
      omega
    have hfin2 : finrank K (Iset A k₂) = 4 := by
      have h1 := finrank_Iset_succ A k₁
      have h2 := dhilb_add_finrank_Jset A k₂
      rw [← hk₂_eq] at h1
      have hdh_k2 : dhilb A k₂ = k₁ - 1 := by
        by_cases hk₂m : k₂ ≤ m
        · rw [hdh_eq k₂ hk₂m]; omega
        · have hm1 : m = 1 := by omega
          have hk1 : k₁ = 1 := by omega
          have hk2 : k₂ = 2 := by omega
          have hA2 : A.card = 2 := by rw [hA_eq, hk1, hk2]
          have hh2 : hilb A 2 = 2 := by rw [← hA2]; exact hilb_eq_card_of_ge A (by omega)
          have hh1 : hilb A 1 = 2 := by rw [← hm1, hhilb_m_eq, hk1, hk2]
          have hdh2 : dhilb A 2 = 0 := by
            change hilb A 2 - hilb A 1 = 0
            rw [hh2, hh1]
          rw [hk2, hdh2]; omega
      omega
    let b := Module.finBasis K (Iset A k₁)
    let i0 : Fin (finrank K (Iset A k₁)) := ⟨0, by omega⟩
    let P₁ := (b i0).1
    have hP₁_In : P₁ ∈ Iset A k₁ := (b i0).2
    have hP₁0 : P₁ ≠ 0 := fun h0 => b.ne_zero i0 (Subtype.ext h0)
    have hP₁_deg : P₁.totalDegree = k₁ := by
      have hle := (mem_V_iff K).mp hP₁_In.1
      by_contra hlt
      have hmem : P₁ ∈ Iset A (k₁ - 1) := ⟨(mem_V_iff K).mpr (by omega), hP₁_In.2⟩
      rw [hI_prev_bot, Submodule.mem_bot] at hmem
      exact hP₁0 hmem
    let multP₁ : Submodule K (MvPolynomial (Fin 2) K) :=
      (V K 1).map (LinearMap.mulLeft K P₁)
    have hmult_le : multP₁ ≤ Iset A k₂ := by
      rintro _ ⟨R, hR, rfl⟩
      change P₁ * R ∈ Iset A k₂
      rw [mem_Iset_iff]
      refine ⟨(MvPolynomial.totalDegree_mul P₁ R).trans (by
        have := (mem_V_iff K).mp hR; omega),
        fun b hb => by rw [eval_mul, hP₁_In.2 b hb, zero_mul]⟩
    have hmult_rank : finrank K multP₁ = 3 := by
      rw [finrank_map_mulLeft K hP₁0]
      have hV1 := plane_dimension K 1
      dsimp only [V] at *
      omega
    have hnot_eq : multP₁ ≠ Iset A k₂ := by
      intro heq; rw [heq, hfin2] at hmult_rank; omega
    have hex_P₂ : ∃ P₂ ∈ Iset A k₂, P₂ ∉ multP₁ := by
      by_contra! hall
      exact hnot_eq (le_antisymm hmult_le hall)
    obtain ⟨P₂, hP₂_In, hP₂_not⟩ := hex_P₂
    refine ⟨P₁, P₂, hP₁_In, hP₂_In, hP₁0, hP₁_deg, ?_⟩
    rintro ⟨R, rfl⟩
    apply hP₂_not
    refine ⟨R, ?_, rfl⟩
    change R ∈ V K 1
    rw [mem_V_iff]
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hdeg := (mem_V_iff K).mp hP₂_In.1
      rw [MvPolynomial.totalDegree_mul_of_isDomain hP₁0 hR0, hP₁_deg] at hdeg
      omega

private lemma h2_case2 {m : ℕ} (hm : 0 < m)
    (ih : ∀ m' < m, 0 < m' →
      ∀ (K : Type) [Field K] (A : Finset (Fin 2 → K)) (a : Fin 2 → K), a ∈ A →
        4 * A.card ≤ (m' + 2) ^ 2 →
        (∀ P : MvPolynomial (Fin 2) K, P.totalDegree < m' →
          (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0) →
        H2Goal K A a m')
    {K : Type} [Field K] {A : Finset (Fin 2 → K)} {a : Fin 2 → K} (ha : a ∈ A)
    (hcard : 4 * A.card ≤ (m + 2) ^ 2)
    (hard : ∀ P : MvPolynomial (Fin 2) K, P.totalDegree < m →
      (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0)
    (hcase : ∀ k ≤ m, min (k + 1) (m + 1 - k) ≤ dhilb A k) :
    H2Goal K A a m := by
  set k₁ := (m + 2) / 2
  set k₂ := (m + 3) / 2
  have hk_sum : k₁ + k₂ = m + 2 := by omega
  have hk_le : k₁ ≤ k₂ := by omega
  have hk₁_pos : 1 ≤ k₁ := by omega
  have hcard_le_k : A.card ≤ k₁ * k₂ := by
    have : 4 * (k₁ * k₂) + 1 ≥ (m + 2) ^ 2 := by
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · have : k₁ = t + 1 := by omega
        have : k₂ = t + 1 := by omega
        nlinarith
      · have : k₁ = t + 1 := by omega
        have : k₂ = t + 2 := by omega
        nlinarith
    omega
  have hsum_le : k₁ * k₂ ≤ hilb A m := by
    rw [← sum_min_triangle m, ← sum_dhilb A m]
    exact Finset.sum_le_sum fun j hj => hcase j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hA_eq : A.card = k₁ * k₂ := le_antisymm hcard_le_k (hsum_le.trans (hilb_le_card A m))
  have hhilb_m_eq : hilb A m = k₁ * k₂ := le_antisymm ((hilb_le_card A m).trans hcard_le_k) hsum_le
  have hdh_eq : ∀ j ≤ m, dhilb A j = min (j + 1) (m + 1 - j) := by
    intro j hjm
    by_contra hne
    have hlt : min (j + 1) (m + 1 - j) < dhilb A j :=
      lt_of_le_of_ne (hcase j hjm) (Ne.symm hne)
    have hstrict : ∑ i ∈ Finset.range (m + 1), min (i + 1) (m + 1 - i) <
        ∑ i ∈ Finset.range (m + 1), dhilb A i :=
      Finset.sum_lt_sum (fun i hi => hcase i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
        ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjm), hlt⟩
    rw [sum_min_triangle m, sum_dhilb A m, hhilb_m_eq] at hstrict
    exact lt_irrefl _ hstrict
  obtain ⟨P₁, P₂, hP₁_In, hP₂_In, hP₁0, hP₁_deg, hndvd⟩ :=
    h2_case2_pair hm hA_eq hhilb_m_eq hdh_eq
  change P₁ ∈ Iset A k₁ at hP₁_In
  change P₂ ∈ Iset A k₂ at hP₂_In
  change P₁.totalDegree = k₁ at hP₁_deg
  obtain ⟨G, Q₁, Q₂, hP₁_eq, hP₂_eq, hQ_cop⟩ := exists_max_common_divisor P₁ P₂ hP₁0
  have hG0 : G ≠ 0 := fun h => hP₁0 (by rw [hP₁_eq, h, zero_mul])
  have hQ₁0 : Q₁ ≠ 0 := fun h => hP₁0 (by rw [hP₁_eq, h, mul_zero])
  have hQ₁_nu : ¬ IsUnit Q₁ := by
    intro hU
    apply hndvd
    obtain ⟨R, hR⟩ := hU.exists_right_inv
    exact ⟨R * Q₂, by rw [hP₂_eq, hP₁_eq]; calc G * Q₂ = G * (Q₁ * R) * Q₂ := by rw [hR, mul_one]
      _ = G * Q₁ * (R * Q₂) := by ring⟩
  have hQ₁_pos : 1 ≤ Q₁.totalDegree := by
    by_contra h
    exact hQ₁_nu (isUnit_iff_totalDegree_eq_zero.mpr ⟨hQ₁0, by omega⟩)
  set d := G.totalDegree
  have hd_lt_k₁ : d < k₁ := by
    have hsum : d + Q₁.totalDegree = k₁ := by
      rw [← hP₁_deg, hP₁_eq, MvPolynomial.totalDegree_mul_of_isDomain hG0 hQ₁0]
    omega
  have hQ₁_deg : Q₁.totalDegree = k₁ - d := by
    have hsum : d + Q₁.totalDegree = k₁ := by
      rw [← hP₁_deg, hP₁_eq, MvPolynomial.totalDegree_mul_of_isDomain hG0 hQ₁0]
    omega
  have hQ₂_deg : Q₂.totalDegree ≤ k₂ - d := by
    by_cases hQ₂0 : Q₂ = 0
    · simp [hQ₂0]
    · have hle := (mem_V_iff K).mp hP₂_In.1
      rw [hP₂_eq, MvPolynomial.totalDegree_mul_of_isDomain hG0 hQ₂0] at hle
      omega
  by_cases hd0 : d = 0
  · have hG_unit : IsUnit G := isUnit_iff_totalDegree_eq_zero.mpr ⟨hG0, hd0⟩
    have hP_cop : ∀ F, Irreducible F → F ∣ P₁ → ¬ F ∣ P₂ := by
      intro F hFir hFP₁ hFP₂
      have hFQ₁ : F ∣ Q₁ := by
        rw [hP₁_eq] at hFP₁
        exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hFir).dvd_or_dvd hFP₁
          |>.resolve_left fun hFG => hFir.not_isUnit (isUnit_of_dvd_unit hFG hG_unit)
      have hFQ₂ : F ∣ Q₂ := by
        rw [hP₂_eq] at hFP₂
        exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hFir).dvd_or_dvd hFP₂
          |>.resolve_left fun hFG => hFir.not_isUnit (isUnit_of_dvd_unit hFG hG_unit)
      exact hQ_cop F hFir hFQ₁ hFQ₂
    obtain ⟨u, LP, hu, hLP_prod, hLP_irr, hLP_deg⟩ := exists_irreducible_factors hP₁0
    have hP₁a : eval a LP.prod = 0 := by
      have h0 := hP₁_In.2 a ha
      rw [← hLP_prod, eval_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (eval_ne_zero_of_isUnit hu a)
    have hA_cov : A.card ≤ (LP.map fun F => (A.filter fun b => eval b F = 0).card).sum := by
      have hAeq : A = A.filter fun b => eval b LP.prod = 0 := by
        ext b; simp only [Finset.mem_filter]
        refine ⟨fun hb => ⟨hb, ?_⟩, fun h => h.1⟩
        have h0 := hP₁_In.2 b hb
        rw [← hLP_prod, eval_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left (eval_ne_zero_of_isUnit hu b)
      conv_lhs => rw [hAeq]
      exact card_filter_prod_le LP
    have hterm_le : ∀ F ∈ LP, (A.filter fun b => eval b F = 0).card ≤ F.totalDegree * k₂ := by
      intro F hF
      have hFir := hLP_irr F hF
      have hFP₁ : F ∣ P₁ := by rw [← hLP_prod]; exact dvd_mul_of_dvd_right (List.dvd_prod hF) u
      have hnd : ¬ F ∣ P₂ := hP_cop F hFir hFP₁
      have hb := plane_bezout F P₂ (UniqueFactorizationMonoid.irreducible_iff_prime.mp hFir) hnd
        (A.filter fun b => eval b F = 0) (fun z hz => (Finset.mem_filter.mp hz).2)
        (fun z hz => hP₂_In.2 z (Finset.mem_filter.mp hz).1)
      exact hb.trans (Nat.mul_le_mul_left F.totalDegree ((mem_V_iff K).mp hP₂_In.1))
    have hsum_eq : (LP.map fun F => F.totalDegree * k₂).sum = A.card := by
      rw [sum_map_mul_right, hLP_deg, hP₁_deg, hA_eq]
    have hall_eq : ∀ F ∈ LP, (A.filter fun b => eval b F = 0).card = F.totalDegree * k₂ :=
      forall_eq_of_le_of_sum_ge hterm_le (by omega)
    obtain ⟨F, hFLP, hFa⟩ := exists_mem_eval_zero_of_prod_zero hP₁a
    have hFir := hLP_irr F hFLP
    have hFdeg_le : F.totalDegree ≤ k₁ := by
      rw [← hP₁_deg, ← hLP_deg]
      exact List.le_sum_of_mem (List.mem_map_of_mem hFLP)
    exact ⟨k₁, k₂, hk₁_pos, hk_le, hk_sum.symm, hA_eq.ge, F, hFir, hFa,
      totalDegree_pos_of_irreducible hFir, hFdeg_le, A.filter fun b => eval b F = 0,
      Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨ha, hFa⟩, (hall_eq F hFLP).ge,
      fun b hb => (Finset.mem_filter.mp hb).2⟩
  · have hd1 : 1 ≤ d := by omega
    let A' := A.filter fun b => eval b G ≠ 0
    have hA'_card : A'.card ≤ (k₁ - d) * (k₂ - d) := by
      have hb := bezout_coprime hQ₁0 hQ_cop A'
        (fun z hz => by
          have hz' := Finset.mem_filter.mp hz
          have h0 := hP₁_In.2 z hz'.1
          rw [hP₁_eq, eval_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_left hz'.2)
        (fun z hz => by
          have hz' := Finset.mem_filter.mp hz
          have h0 := hP₂_In.2 z hz'.1
          rw [hP₂_eq, eval_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_left hz'.2)
      rw [hQ₁_deg] at hb
      exact hb.trans (Nat.mul_le_mul_left (k₁ - d) hQ₂_deg)
    obtain ⟨uG, LG, huG, hLG_prod, hLG_irr, hLG_deg⟩ := exists_irreducible_factors hG0
    by_cases hgood : ∃ F ∈ LG, eval a F = 0 ∧ F.totalDegree * k₂ ≤ (A.filter fun b => eval b F = 0).card
    · obtain ⟨F, hFLG, hFa, hFcard⟩ := hgood
      have hFir := hLG_irr F hFLG
      have hFdeg_le : F.totalDegree ≤ k₁ := by
        have : F.totalDegree ≤ d := by
          dsimp only [d]; rw [← hLG_deg]; exact List.le_sum_of_mem (List.mem_map_of_mem hFLG)
        omega
      exact ⟨k₁, k₂, hk₁_pos, hk_le, hk_sum.symm, hA_eq.ge, F, hFir, hFa,
        totalDegree_pos_of_irreducible hFir, hFdeg_le, A.filter fun b => eval b F = 0,
        Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨ha, hFa⟩, hFcard,
        fun b hb => (Finset.mem_filter.mp hb).2⟩
    · push Not at hgood
      let p : MvPolynomial (Fin 2) K → Bool := fun F => decide (eval a F = 0)
      let L₁ := LG.filter p
      let L₂ := LG.filter fun F => !p F
      let G₁ := L₁.prod
      let G₂ := L₂.prod
      have hL₁_irr : ∀ F ∈ L₁, Irreducible F := fun F hF => hLG_irr F (List.mem_filter.mp hF).1
      have hL₂_irr : ∀ F ∈ L₂, Irreducible F := fun F hF => hLG_irr F (List.mem_filter.mp hF).1
      have hG₁_deg : G₁.totalDegree = (L₁.map MvPolynomial.totalDegree).sum :=
        totalDegree_list_prod_eq fun F hF => (hL₁_irr F hF).ne_zero
      have hG₂_deg : G₂.totalDegree = (L₂.map MvPolynomial.totalDegree).sum :=
        totalDegree_list_prod_eq fun F hF => (hL₂_irr F hF).ne_zero
      have hdeg_split : G₁.totalDegree + G₂.totalDegree = d := by
        dsimp only [d]
        rw [hG₁_deg, hG₂_deg, sum_map_filter_split MvPolynomial.totalDegree p LG, hLG_deg]
      set d₁ := G₁.totalDegree
      set d₂ := G₂.totalDegree
      have hG₁_card_le : (A.filter fun b => eval b G₁ = 0).card ≤ d₁ * k₂ := by
        calc
          (A.filter fun b => eval b G₁ = 0).card
            ≤ (L₁.map fun F => (A.filter fun b => eval b F = 0).card).sum := card_filter_prod_le L₁
          _ ≤ (L₁.map fun F => F.totalDegree * k₂).sum :=
              sum_map_le_sum_map fun F hF => by
                have hf := List.mem_filter.mp hF
                exact le_of_lt (hgood F hf.1 (of_decide_eq_true hf.2))
          _ = d₁ * k₂ := by rw [sum_map_mul_right, ← hG₁_deg]
      let A'' := A.filter fun b => eval b G₂ ≠ 0
      have hA''_sub : A'' ⊆ (A.filter fun b => eval b G₁ = 0) ∪ A' := by
        intro b hb
        obtain ⟨hbA, hbG₂⟩ := Finset.mem_filter.mp hb
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hbG : eval b G = 0
        · left
          refine ⟨hbA, ?_⟩
          rw [← hLG_prod, eval_mul] at hbG
          have hbL : eval b LG.prod = 0 :=
            (mul_eq_zero.mp hbG).resolve_left (eval_ne_zero_of_isUnit huG b)
          obtain ⟨F, hFLG, hFb⟩ := exists_mem_eval_zero_of_prod_zero hbL
          have hFa : eval a F = 0 := by
            by_contra hFa_ne
            have hF2 : F ∈ L₂ := List.mem_filter.mpr ⟨hFLG, by simp [p, hFa_ne]⟩
            obtain ⟨q, hq⟩ := List.dvd_prod hF2
            apply hbG₂
            change eval b L₂.prod = 0; rw [hq, eval_mul, hFb, zero_mul]
          obtain ⟨q, hq⟩ := List.dvd_prod (List.mem_filter.mpr ⟨hFLG, decide_eq_true hFa⟩ : F ∈ L₁)
          change eval b L₁.prod = 0; rw [hq, eval_mul, hFb, zero_mul]
        · right; exact ⟨hbA, hbG⟩
      have hA''_lt : A''.card < (k₁ - d₂) * k₂ := by
        have h1 := (Finset.card_le_card hA''_sub).trans (Finset.card_union_le _ _)
        have h2 : A''.card ≤ d₁ * k₂ + (k₁ - d) * (k₂ - d) := by omega
        set q₁ := k₁ - d
        set q₂ := k₂ - d
        have hq₁ : k₁ = d + q₁ := by omega
        have hq₂ : k₂ = d + q₂ := by omega
        have hq₃ : k₁ - d₂ = d₁ + q₁ := by omega
        have h3 : d₁ * k₂ + q₁ * q₂ + d * q₁ = (k₁ - d₂) * k₂ := by
          rw [hq₃, hq₂]; ring
        have hpos : 0 < d * q₁ := Nat.mul_pos hd1 (by omega)
        omega
      have hd₂_pos : 1 ≤ d₂ := by
        by_contra h
        have hd₂0 : d₂ = 0 := by omega
        have hL₂_emp : L₂ = [] := by
          cases hL2 : L₂ with
          | nil => rfl
          | cons F M =>
            have hFpos := totalDegree_pos_of_irreducible (hL₂_irr F (hL2 ▸ List.mem_cons_self ..))
            rw [hL2, List.map_cons, List.sum_cons] at hG₂_deg
            omega
        have hA''_eq : A'' = A := by ext b; simp [A'', G₂, hL₂_emp]
        rw [hA''_eq, hA_eq, hd₂0, Nat.sub_zero] at hA''_lt
        exact lt_irrefl _ hA''_lt
      have haG₂ : eval a G₂ ≠ 0 :=
        eval_prod_ne_zero_of_forall fun F hF => by
          have hf := (List.mem_filter.mp hF).2
          simpa [p] using hf
      have haA'' : a ∈ A'' := Finset.mem_filter.mpr ⟨ha, haG₂⟩
      set m' := m - d₂
      have hm'_pos : 0 < m' := by omega
      have hm'_lt : m' < m := by omega
      have hcard'' : 4 * A''.card ≤ (m' + 2) ^ 2 := by
        have hsum' : (k₁ - d₂) + k₂ = m' + 2 := by omega
        have ham := four_mul_le_sq_add (k₁ - d₂) k₂
        rw [hsum'] at ham
        omega
      have hard'' : ∀ P : MvPolynomial (Fin 2) K, P.totalDegree < m' →
          (∀ b ∈ A'', b ≠ a → eval b P = 0) → eval a P = 0 := by
        intro P hPdeg hPvan
        have hPG_deg : (P * G₂).totalDegree < m :=
          Nat.lt_of_le_of_lt (MvPolynomial.totalDegree_mul P G₂) (by omega)
        have hPG_van : ∀ b ∈ A, b ≠ a → eval b (P * G₂) = 0 := by
          intro b hb hba
          rw [eval_mul]
          by_cases hG₂b : eval b G₂ = 0
          · rw [hG₂b, mul_zero]
          · rw [hPvan b (Finset.mem_filter.mpr ⟨hb, hG₂b⟩) hba, zero_mul]
        have h0 := hard (P * G₂) hPG_deg hPG_van
        rw [eval_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_right haG₂
      obtain ⟨e', L', he'_pos, he'_le, hm'_eq, heL'_le, F, hFir, hFa, hFpos, hFdeg, B', hB'sub, haB', hB'card, hB'van⟩ :=
        ih m' hm'_lt hm'_pos K A'' a haA'' hcard'' hard''
      have hB'A : B' ⊆ A := hB'sub.trans (Finset.filter_subset _ _)
      have he'_lt : e' < k₁ - d₂ := by
        by_contra! hge
        have hprod := prod_ge_of_inner (show (k₁ - d₂) + k₂ = e' + L' by omega) he'_le hge
        omega
      have he_lt_k₁ : e' + d₂ < k₁ := by omega
      have he_le_L : e' + d₂ ≤ L' := by omega
      have heL_le : (e' + d₂) * L' ≤ A.card := by
        rw [hA_eq]
        exact le_of_lt (prod_lt_of_strict_inner (by omega) hk_le he_lt_k₁)
      exact ⟨e' + d₂, L', by omega, he_le_L, by omega, heL_le, F, hFir, hFa, hFpos,
        by omega, B', hB'A, haB', hB'card, hB'van⟩

private lemma h2_strong :
    ∀ m : ℕ, 0 < m →
      ∀ (K : Type) [Field K] (A : Finset (Fin 2 → K)) (a : Fin 2 → K), a ∈ A →
        4 * A.card ≤ (m + 2) ^ 2 →
        (∀ P : MvPolynomial (Fin 2) K, P.totalDegree < m →
          (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0) →
        H2Goal K A a m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm K _ A a ha hcard hard
    obtain ⟨_, hdh_pos⟩ := dhilb_pos_of_hard ha hm hard
    by_cases hcase : ∃ k ≤ m, dhilb A k < min (k + 1) (m + 1 - k)
    · exact h2_case1 hm ih ha hcard hard hdh_pos hcase
    · push Not at hcase
      exact h2_case2 hm ih ha hcard hard hcase

end MainProof

end

end OMA.Green68R1H1R2H2Proof

theorem OMA.solution : OMA.R_Green68_green_68_R2_H1_R1.H2 := by
  intro K _ A a ha m hm hcard hard
  exact OMA.Green68R1H1R2H2Proof.h2_strong m hm K A a ha hcard hard
