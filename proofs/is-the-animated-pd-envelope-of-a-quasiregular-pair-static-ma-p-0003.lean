import OMAStatements.S_is_the_animated_pd_envelope_of_a_quasiregular_pair_static_ma_p_0003

open CategoryTheory Opposite
open scoped Simplicial
open OMA.S_is_the_animated_pd_envelope_of_a_quasiregular_pair_static_ma_p_0003

namespace PDComparison

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

private lemma toTrivial {J : Ideal S} (γ : DividedPowers J)
    (v : S →+* T) (hv : J ≤ RingHom.ker v) :
    DividedPowers.IsDPMorphism γ (dividedPowersBot T) v := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr hv, ?_⟩
  intro n hn x hx
  rw [show v x = 0 from hv hx, DividedPowers.dpow_eval_zero _ hn]
  exact (show v (γ.dpow n x) = 0 from hv (γ.dpow_mem hn hx)).symm

private lemma quotient_bijective (q : R →+* T) (r : S →+* U)
    (f : R →+* S) (g : T →+* U) (sq : g.comp q = r.comp f)
    (hq : Function.Surjective q) (hr : Function.Surjective r)
    (h : IsPDEnvelope (RingHom.ker q) (RingHom.ker r) f) :
    Function.Bijective g := by
  obtain ⟨_, γ, H⟩ := h
  obtain ⟨v, ⟨hv, hvf⟩, _⟩ := H T ⊥ (dividedPowersBot T) q
    (Ideal.map_le_iff_le_comap.mpr le_rfl)
  have hker : RingHom.ker r ≤ RingHom.ker v := Ideal.map_le_iff_le_comap.mp hv.ideal_comp
  have left (x : T) : ∃ s, r s = g x ∧ v s = x := by
    obtain ⟨a, rfl⟩ := hq x
    exact ⟨f a, DFunLike.congr_fun sq.symm a, DFunLike.congr_fun hvf a⟩
  have right : g.comp v = r := by
    have hcomp : (g.comp v).comp f = r.comp f := by
      rw [RingHom.comp_assoc, hvf, sq]
    have hg : RingHom.ker r ≤ RingHom.ker (g.comp v) := by
      intro a ha
      change g (v a) = 0
      rw [show v a = 0 from hker ha, map_zero]
    exact (H U ⊥ (dividedPowersBot U) (r.comp f)
      (Ideal.map_le_iff_le_comap.mpr (by
        intro a ha
        change (r.comp f) a = 0
        rw [← sq, RingHom.comp_apply, show q a = 0 from ha, map_zero]))).unique
      ⟨toTrivial γ _ hg, hcomp⟩ ⟨toTrivial γ _ le_rfl, rfl⟩
  constructor
  · intro x y hxy
    obtain ⟨a, hra, hva⟩ := left x
    obtain ⟨b, hrb, hvb⟩ := left y
    have hsub : a - b ∈ RingHom.ker r := by
      rw [RingHom.mem_ker, map_sub, hra, hrb, hxy, sub_self]
    have e : v (a - b) = 0 := hker hsub
    rwa [map_sub, hva, hvb, sub_eq_zero] at e
  · intro u
    obtain ⟨b, rfl⟩ := hr u
    exact ⟨v b, DFunLike.congr_fun right b⟩

-- 有理代数上所有阶乘都可逆，故到这种目标的环同态自动保持除幂。
private lemma unique_rational_lift {I : Ideal R} {J : Ideal S} {f : R →+* S}
    (h : IsPDEnvelope I J f) [Algebra ℚ T] (u : R →+* T) :
    ∃! v : S →+* T, v.comp f = u := by
  classical
  obtain ⟨_, γ, H⟩ := h
  let δ : DividedPowers (⊤ : Ideal T) := DividedPowers.RatAlgebra.dividedPowers ⊤
  obtain ⟨v, ⟨_, hv⟩, hu⟩ := H T ⊤ δ u le_top
  refine ⟨v, hv, fun w hw => hu w ⟨⟨le_top, ?_⟩, hw⟩⟩
  intro n x hx
  apply (IsUnit.natCast_factorial_of_algebra ℚ n (A := T)).mul_left_cancel
  rw [δ.factorial_mul_dpow_eq_pow (show w x ∈ (⊤ : Ideal T) from trivial),
    ← map_natCast w, ← map_mul, γ.factorial_mul_dpow_eq_pow hx, map_pow]

private noncomputable def denoms (A : Type) [CommRing A] : Submonoid A :=
  (Submonoid.pos ℤ).map (algebraMap ℤ A)

private abbrev RatLoc (A : Type) [CommRing A] := Localization (denoms A)

private lemma denom_nat (d : denoms R) : ∃ m : ℕ, 0 < m ∧ (d : R) = (m : R) := by
  obtain ⟨z, hz, hd⟩ := Submonoid.mem_map.mp d.property
  change 0 < z at hz
  refine ⟨z.toNat, by omega, ?_⟩
  rw [← hd, eq_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hz.le]

private noncomputable abbrev ratStructure (A : Type) [CommRing A] : Algebra ℚ (RatLoc A) := by
  have hu (z : Submonoid.pos ℤ) : IsUnit ((algebraMap ℤ (RatLoc A)) z) := by
    let d : denoms A := ⟨algebraMap ℤ A z, Submonoid.mem_map.mpr ⟨z, z.property, rfl⟩⟩
    have h := IsLocalization.map_units (RatLoc A) d
    change IsUnit (algebraMap A (RatLoc A) (algebraMap ℤ A (z : ℤ))) at h
    simpa only [eq_intCast, map_intCast] using h
  exact (IsLocalization.lift (S := ℚ) hu).toAlgebra

private lemma clear_eq {a b : R}
    (h : algebraMap R (RatLoc R) a = algebraMap R (RatLoc R) b) :
    ∃ m : ℕ, 0 < m ∧ (m : R) * a = (m : R) * b := by
  obtain ⟨d, hd⟩ := IsLocalization.exists_of_eq (M := denoms R) h
  obtain ⟨m, hm, e⟩ := denom_nat d
  exact ⟨m, hm, by rwa [e] at hd⟩

-- 泛性质给出有理化后的逆映射。分别清除核与余核中的分母。
private lemma rational_comparison {I : Ideal R} {J : Ideal S} {f : R →+* S}
    (h : IsPDEnvelope I J f) :
    (∀ x : R, f x = 0 → ∃ k : ℕ, 0 < k ∧ (k : R) * x = 0) ∧
    (∀ y : S, ∃ m : ℕ, 0 < m ∧ ∃ x : R, f x = (m : S) * y) := by
  let := ratStructure R
  let := ratStructure S
  let a := algebraMap R (RatLoc R)
  let b := algebraMap S (RatLoc S)
  obtain ⟨v, hv, _⟩ := unique_rational_lift h a
  constructor
  · intro x hx
    have e : a x = a 0 := by
      rw [← hv, RingHom.comp_apply, RingHom.comp_apply, hx, map_zero f]
    obtain ⟨k, hk, he⟩ := clear_eq e
    exact ⟨k, hk, by rwa [mul_zero] at he⟩
  · intro y
    have hu (d : denoms R) : IsUnit ((b.comp f) d) := by
      obtain ⟨m, hm, hd⟩ := denom_nat d
      rw [hd, map_natCast]
      have hm' : IsUnit (m : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hm.ne')
      simpa only [map_natCast] using hm'.map (algebraMap ℚ (RatLoc S))
    let w : RatLoc R →+* RatLoc S := IsLocalization.lift hu
    have hw (x : R) : w (a x) = b (f x) := IsLocalization.lift_eq hu x
    have ew : w.comp v = b := by
      apply (unique_rational_lift h (b.comp f)).unique _ rfl
      rw [RingHom.comp_assoc, hv]
      exact RingHom.ext hw
    obtain ⟨⟨x, d⟩, hd⟩ := IsLocalization.surj (denoms R) (v y)
    obtain ⟨m, hm, he⟩ := denom_nat d
    change v y * a d = a x at hd
    rw [he, map_natCast] at hd
    have eq : b (f x) = b ((m : S) * y) := by
      rw [← hw, ← hd, map_mul, map_natCast, ← RingHom.comp_apply, ew,
        map_mul, map_natCast, mul_comm]
    obtain ⟨k, hk, ek⟩ := clear_eq eq
    refine ⟨k * m, Nat.mul_pos hk hm, (k : R) * x, ?_⟩
    rw [map_mul, map_natCast, ek, Nat.cast_mul, mul_assoc]

variable {X Y : SimplicialObject CommRingCat.{0}}

private lemma natural_face (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    (f.app (op ⦋n⦌)).hom ((X.δ i).hom x) =
      (Y.δ i).hom ((f.app (op ⦋n + 1⦌)).hom x) :=
  congrArg (fun t : X _⦋n + 1⦌ ⟶ Y _⦋n⦌ => t.hom x)
    (SimplicialObject.δ_naturality f i)

private lemma map_boundary (f : X ⟶ Y) {n : ℕ} {x : X _⦋n⦌}
    (hx : IsMooreBoundary X n x) :
    IsMooreBoundary Y n ((f.app (op ⦋n⦌)).hom x) := by
  obtain ⟨z, hz, h⟩ := hx
  refine ⟨(f.app (op ⦋n + 1⦌)).hom z, ?_, fun i => ?_⟩
  · rw [← natural_face, hz]
  · rw [← natural_face, h, map_zero]

private lemma static_of_bijective (f : X ⟶ Y)
    (hf : ∀ n : ℕ, Function.Bijective (f.app (op ⦋n⦌)).hom)
    (hX : IsStatic X) : IsStatic Y := by
  intro n y hy
  obtain ⟨x, rfl⟩ := (hf (n + 1)).surjective y
  apply map_boundary f
  apply hX n x
  intro i
  apply (hf n).injective
  rw [natural_face, hy, map_zero]

-- 先提升一个正整数倍，再用有限多个面的消去因子之积把提升修正为圈。
private lemma torsion_cycles (f : X ⟶ Y) (hX : IsStatic X)
    (h : ∀ n : ℕ,
      (∀ x : X _⦋n⦌, (f.app (op ⦋n⦌)).hom x = 0 →
        ∃ k : ℕ, 0 < k ∧ (k : X _⦋n⦌) * x = 0) ∧
      (∀ y : Y _⦋n⦌, ∃ m : ℕ, 0 < m ∧ ∃ x : X _⦋n⦌,
        (f.app (op ⦋n⦌)).hom x = (m : Y _⦋n⦌) * y))
    (n : ℕ) (y : Y _⦋n + 1⦌) (hy : ∀ i : Fin (n + 2), (Y.δ i).hom y = 0) :
    ∃ m : ℕ, 0 < m ∧ IsMooreBoundary Y (n + 1) ((m : Y _⦋n + 1⦌) * y) := by
  obtain ⟨m, hm, x, hx⟩ := (h (n + 1)).2 y
  have faces (i : Fin (n + 2)) : ∃ k : ℕ, 0 < k ∧ (k : X _⦋n⦌) * (X.δ i).hom x = 0 := by
    apply (h n).1
    rw [natural_face, hx, map_mul, hy, mul_zero]
  choose k hk he using faces
  let K := ∏ i, k i
  have hK : 0 < K := Finset.prod_pos (fun i _ => hk i)
  have cyc (i : Fin (n + 2)) : (X.δ i).hom ((K : X _⦋n + 1⦌) * x) = 0 := by
    obtain ⟨d, hd⟩ : k i ∣ K := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
    rw [map_mul, map_natCast, hd, Nat.cast_mul, mul_comm (k i : X _⦋n⦌),
      mul_assoc, he, mul_zero]
  refine ⟨K * m, Nat.mul_pos hK hm, ?_⟩
  have hb := map_boundary f (hX n _ cyc)
  rw [map_mul, map_natCast, hx, ← mul_assoc, ← Nat.cast_mul] at hb
  exact hb

-- π₀ 中的可逆性给出一个一维单形，两个端点分别为 1 - m*b 和 0。
private lemma inverse_mod_boundary (m : ℕ) (hm : IsUnit (m : PiZero X)) :
    ∃ b : X _⦋0⦌, IsMooreBoundary X 0 (1 - (m : X _⦋0⦌) * b) := by
  let I := (RingHom.ker (X.δ (1 : Fin 2)).hom).map (X.δ (0 : Fin 2)).hom
  obtain ⟨u, hu⟩ := hm.exists_right_inv
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := I) u
  have hmem : 1 - (m : X _⦋0⦌) * b ∈ I := by
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    rw [map_sub, map_mul, map_one, map_natCast, hb, hu, sub_self]
  have surj : Function.Surjective (X.δ (0 : Fin 2)).hom := by
    intro x
    exact ⟨(X.σ (0 : Fin 1)).hom x,
      congrArg (fun t : X _⦋0⦌ ⟶ X _⦋0⦌ => t.hom x)
        (X.δ_comp_σ_self (i := (0 : Fin 1)))⟩
  obtain ⟨a, ha, e⟩ := (Ideal.mem_map_iff_of_surjective _ surj).mp hmem
  refine ⟨b, a, e, ?_⟩
  intro i
  have : i = 0 := by omega
  subst i
  exact ha

-- 圈的第 i 个退化只有相邻两面可能非零。
private lemma other_faces {n : ℕ} (y : Y _⦋n + 1⦌)
    (hy : ∀ i : Fin (n + 2), (Y.δ i).hom y = 0)
    (i : Fin (n + 2)) (j : Fin (n + 3)) (h₁ : j ≠ i.castSucc) (h₂ : j ≠ i.succ) :
    (Y.δ j).hom ((Y.σ i).hom y) = 0 := by
  by_cases hj : j < i.castSucc
  · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hj)
    have hki := Fin.castSucc_lt_castSucc_iff.mp hj
    obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hki)
    have e : (Y.δ k.castSucc).hom ((Y.σ l.succ).hom y) =
        (Y.σ l).hom ((Y.δ k).hom y) :=
      congrArg (fun t : Y _⦋n + 1⦌ ⟶ Y _⦋n + 1⦌ => t.hom y)
        (Y.δ_comp_σ_of_le (Fin.le_castSucc_iff.mpr hki))
    rw [e, hy, map_zero]
  · have hj' : i.succ < j := lt_of_le_of_ne
      (Fin.castSucc_lt_iff_succ_le.mp (lt_of_le_of_ne (le_of_not_gt hj) h₁.symm)) h₂.symm
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hj')
    have hik := Fin.succ_lt_succ_iff.mp hj'
    obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hik)
    have e : (Y.δ k.succ).hom ((Y.σ l.castSucc).hom y) =
        (Y.σ l).hom ((Y.δ k).hom y) :=
      congrArg (fun t : Y _⦋n + 1⦌ ⟶ Y _⦋n + 1⦌ => t.hom y)
        (Y.δ_comp_σ_of_gt hik)
    rw [e, hy, map_zero]

open SimplexCategory in
private lemma edge_faces {n : ℕ} (a : Y _⦋1⦌) (i : Fin (n + 2)) :
    (Y.δ i.castSucc).hom ((Y.map (toMk₁ i.castSucc.succ).op).hom a) =
      (Y.map (toMk₁ i.castSucc).op).hom a ∧
    (Y.δ i.succ).hom ((Y.map (toMk₁ i.castSucc.succ).op).hom a) =
      (Y.map (toMk₁ i.succ).op).hom a := by
  have pull (j : Fin (n + 3)) (k : Fin (n + 3))
      (e : SimplexCategory.δ j ≫ toMk₁ i.castSucc.succ = toMk₁ k) :
      (Y.δ j).hom ((Y.map (toMk₁ i.castSucc.succ).op).hom a) =
        (Y.map (toMk₁ k).op).hom a := by
    have eq : Y.map (toMk₁ i.castSucc.succ).op ≫ Y.δ j = Y.map (toMk₁ k).op := by
      rw [SimplicialObject.δ_def, ← Y.map_comp, ← op_comp, e]
    exact congrArg (fun t : Y _⦋1⦌ ⟶ Y _⦋n + 1⦌ => t.hom a) eq
  constructor
  · apply pull
    rw [δ_comp_toMk₁_of_lt _ _ (Fin.castSucc_lt_succ (i := i.castSucc)), Fin.pred_succ]
  · apply pull
    rw [show i.castSucc.succ = i.succ.castSucc from rfl,
      δ_comp_toMk₁_of_le _ _ le_rfl, Fin.castPred_castSucc]

open SimplexCategory in
private lemma edge_endpoints (n : ℕ) (a : Y _⦋1⦌) :
    (Y.map (toMk₁ (0 : Fin (n + 3))).op).hom a =
      (Y.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op).hom ((Y.δ (0 : Fin 2)).hom a) ∧
    (Y.map (toMk₁ (Fin.last (n + 2))).op).hom a =
      (Y.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op).hom ((Y.δ (1 : Fin 2)).hom a) := by
  have pull (i : Fin (n + 3)) (j : Fin 2)
      (e : toMk₁ i = SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ j) :
      (Y.map (toMk₁ i).op).hom a =
        (Y.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op).hom ((Y.δ j).hom a) := by
    rw [e, op_comp, Y.map_comp]
    rfl
  constructor
  · apply pull
    refine ConcreteCategory.hom_ext _ _ (fun k => ?_)
    change (if (k : Fin (n + 2)).castSucc < 0 then (0 : Fin 2) else 1) = 1
    exact if_neg (not_lt.mpr (Fin.zero_le _))
  · apply pull
    refine ConcreteCategory.hom_ext _ _ (fun k => ?_)
    change (if (k : Fin (n + 2)).castSucc < Fin.last (n + 2) then (0 : Fin 2) else 1) = 0
    exact if_pos (Fin.castSucc_lt_last k)

-- 沿 Δ[1] 的各个切分倒序拼接棱柱。每步减去上一步给出的单形，
-- 恰好消掉相邻的公共面，最后仅第零面留下。
open SimplexCategory in
private lemma boundary_action {n : ℕ} (y : Y _⦋n + 1⦌)
    (hy : ∀ i : Fin (n + 2), (Y.δ i).hom y = 0) {x : Y _⦋0⦌}
    (hx : IsMooreBoundary Y 0 x) :
    IsMooreBoundary Y (n + 1)
      ((Y.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op).hom x * y) := by
  obtain ⟨a, ha, ha'⟩ := hx
  have ha₁ : (Y.δ (1 : Fin 2)).hom a = 0 := ha' 0
  have prism : ∀ i : Fin (n + 3), ∃ z : Y _⦋n + 2⦌,
      (Y.δ i).hom z = (Y.map (toMk₁ i).op).hom a * y ∧
      ∀ j : Fin (n + 3), j ≠ i → (Y.δ j).hom z = 0 := by
    refine Fin.reverseInduction ?_ ?_
    · refine ⟨0, ?_, fun j _ => map_zero _⟩
      rw [map_zero, (edge_endpoints n a).2, ha₁, map_zero, zero_mul]
    · intro i ih
      obtain ⟨z, hz, hz'⟩ := ih
      have hs : (Y.δ i.castSucc).hom ((Y.σ i).hom y) = y :=
        congrArg (fun t : Y _⦋n + 1⦌ ⟶ Y _⦋n + 1⦌ => t.hom y) (Y.δ_comp_σ_self (i := i))
      have ht : (Y.δ i.succ).hom ((Y.σ i).hom y) = y :=
        congrArg (fun t : Y _⦋n + 1⦌ ⟶ Y _⦋n + 1⦌ => t.hom y) (Y.δ_comp_σ_succ (i := i))
      refine ⟨(Y.map (toMk₁ i.castSucc.succ).op).hom a * (Y.σ i).hom y - z, ?_, ?_⟩
      · rw [map_sub, map_mul, (edge_faces a i).1, hs,
          hz' _ Fin.castSucc_lt_succ.ne, sub_zero]
      · intro j hj
        rw [map_sub, map_mul]
        by_cases h : j = i.succ
        · subst j
          rw [(edge_faces a i).2, ht, hz, sub_self]
        · rw [other_faces y hy i j hj h, mul_zero, hz' j h, sub_self]
  obtain ⟨z, hz, hz'⟩ := prism 0
  rw [(edge_endpoints n a).1, ha] at hz
  exact ⟨z, hz, fun i => hz' i.succ i.succ_ne_zero⟩

-- 若 m 在源的 π₀ 中可逆，则在目标的正次同伦群上乘以 m 是单射。
private lemma cancel_on_cycles (f : X ⟶ Y) {m n : ℕ} (hm : IsUnit (m : PiZero X))
    (y : Y _⦋n + 1⦌) (hy : ∀ i : Fin (n + 2), (Y.δ i).hom y = 0)
    (hmy : IsMooreBoundary Y (n + 1) ((m : Y _⦋n + 1⦌) * y)) :
    IsMooreBoundary Y (n + 1) y := by
  obtain ⟨b, hb⟩ := inverse_mod_boundary m hm
  have h := boundary_action y hy (map_boundary f hb)
  rw [map_sub, map_one, map_mul, map_natCast, map_sub, map_one, map_mul, map_natCast] at h
  obtain ⟨w, hw, hw'⟩ := h
  obtain ⟨z, hz, hz'⟩ := hmy
  let c := (Y.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op).hom ((f.app (op ⦋0⦌)).hom b)
  have hc : (Y.δ (0 : Fin (n + 3))).hom ((Y.σ (0 : Fin (n + 2))).hom c) = c :=
    congrArg (fun t : Y _⦋n + 1⦌ ⟶ Y _⦋n + 1⦌ => t.hom c)
      (Y.δ_comp_σ_self (i := (0 : Fin (n + 2))))
  refine ⟨w + (Y.σ (0 : Fin (n + 2))).hom c * z, ?_, ?_⟩
  · rw [map_add, map_mul, hc, hw, hz]
    change (1 - (m : Y _⦋n + 1⦌) * c) * y + c * (m * y) = y
    ring
  · intro i
    rw [map_add, map_mul, hw', hz', mul_zero, add_zero]

end PDComparison

open PDComparison

theorem OMA.solution :
    type_of% @OMA.S_is_the_animated_pd_envelope_of_a_quasiregular_pair_static_ma_p_0003.main := by
  intro X Z Y W q r f g sq hq hr hpd hX hZ
  have hg (n : ℕ) : Function.Bijective (g.app (op ⦋n⦌)).hom := by
    apply quotient_bijective _ _ _ _ _ (hq n) (hr n) (hpd n)
    exact congrArg (fun t : X ⟶ W => (t.app (op ⦋n⦌)).hom) sq
  have tors := torsion_cycles f hX (fun n => rational_comparison (hpd n))
  refine ⟨hg, static_of_bijective g hg hZ, tors, ?_⟩
  rintro ⟨inst⟩ n y hy
  obtain ⟨m, hm, hb⟩ := tors n y hy
  have hu : IsUnit (m : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hm.ne')
  have hx : IsUnit (m : PiZero X) := by
    simpa only [map_natCast] using hu.map (algebraMap ℚ (PiZero X))
  exact cancel_on_cycles f hx y hy hb
