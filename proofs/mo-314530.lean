import OMAStatements.S_mo_314530

namespace OMA.P_mo_314530

open OMA.S_mo_314530 Matrix Matrix.SpecialLinearGroup Polynomial

section Units

variable {k : Type} [Field k] {n : ℕ} {H : Subgroup (SpecialLinearGroup (Fin n) k)}

lemma along_line {u : k → H} (hu : IsLine H u) (h : H) {f : H → k} (hf : f ∈ regular H) :
    ∃ p : Polynomial k, ∀ t, f (h * u t) = p.eval t := by
  obtain ⟨-, P, hP⟩ := hu
  unfold regular at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hf
    exact ⟨∑ l, C ((h.1 : Matrix (Fin n) (Fin n) k) i l) * P l j, fun t => by
      simp [eval_finsetSum, hP, Matrix.mul_apply]⟩
  | algebraMap r => exact ⟨C r, fun t => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, fun t => by simp [hp, hq]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p * q, fun t => by simp [hp, hq]⟩

lemma unit_const [Infinite k] (hH : GeneratedByLines H) (f : regular H) (hf : IsUnit f) :
    ∃ c : k, ∀ h, f.1 h = c := by
  obtain ⟨g, hg⟩ := hf.exists_right_inv
  have hall : ∀ x h : H, f.1 (h * x) = f.1 h := fun x => by
    have hx := Eq.ge hH (Subgroup.mem_top x)
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨u, hu, t, rfl⟩ := hx
      intro h
      obtain ⟨p, hp⟩ := along_line hu h f.2
      obtain ⟨q, hq⟩ := along_line hu h g.2
      obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.1 (IsUnit.of_mul_eq_one (a := p) q
        (Polynomial.funext fun s => by
          rw [eval_mul, ← hp, ← hq, eval_one]
          exact congrFun (congrArg Subtype.val hg) _))
      simp only [eval_C] at hp
      rw [hp, ← hp 0, hu.1, mul_one]
    | one => simp
    | mul x y _ _ hx hy => simp [← mul_assoc, hx, hy]
    | inv x _ hx => exact fun h => by simpa using (hx (h * x⁻¹)).symm
  exact ⟨f.1 1, fun h => by simpa using hall h 1⟩

lemma no_group_ring [Infinite k] (hH : GeneratedByLines H) (hne : H ≠ ⊥) (Γ : Type) [Group Γ] :
    IsEmpty (MonoidAlgebra k Γ ≃ₐ[k] regular H) := by
  refine ⟨fun e => hne ((Subgroup.eq_bot_iff_forall _).2 fun x hx =>
    Subtype.ext (Matrix.ext fun i j => ?_))⟩
  have : ∀ f, e f ∈ (⊥ : Subalgebra k (regular H)) := fun f => by
    induction f using MonoidAlgebra.induction_on with
    | of γ =>
      obtain ⟨c, hc⟩ := unit_const hH _ (((Group.isUnit γ).map (MonoidAlgebra.of k Γ)).map e)
      exact Algebra.mem_bot.2 ⟨c, Subtype.ext (funext hc).symm⟩
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | smul r f hf => rw [map_smul]; exact Subalgebra.smul_mem _ hf r
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (this (e.symm ⟨_, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩))
  rw [e.apply_symm_apply] at hc
  have hc' := congrArg Subtype.val hc
  exact (congrFun hc' ⟨x, hx⟩).symm.trans (congrFun hc' 1)

end Units

section SL

variable {k : Type} [Field k] {n : ℕ}

lemma diag_decomp {i j : Fin n} (hij : i ≠ j) (c : k) (hc : c ≠ 0) :
    diag2n hij c hc = transvection hij (c - 1) * (transvection hij.symm 1 *
      (transvection hij (c⁻¹ - 1) * transvection hij.symm (-c))) := by
  rw [← mul_one (diag2n hij c hc), ← mul_one (transvection hij.symm (-c))]
  ext a b
  rcases eq_or_ne a i with rfl | hai <;> [skip; rcases eq_or_ne a j with rfl | haj] <;>
    simp [↓Matrix.SpecialLinearGroup.coe_mul, SpecialLinearGroup.transvection, diag2n_coe, *, hij.symm,
      -mul_one, -Matrix.mul_one] <;>
    field_simp <;> ring

lemma tr_mem {i j : Fin n} (hij : i ≠ j) (a : k) :
    (⟨transvection hij a, trivial⟩ : (⊤ : Subgroup (SpecialLinearGroup (Fin n) k))) ∈
      Subgroup.closure {h | ∃ u, IsLine ⊤ u ∧ h ∈ Set.range u} :=
  Subgroup.subset_closure ⟨fun t => ⟨transvection hij t, trivial⟩,
    ⟨Subtype.ext (transvection_coeff_zero hij),
      fun a b => C ((1 : Matrix (Fin n) (Fin n) k) a b) + C (single i j 1 a b) * X,
      fun t a b => by simp [transvection_coe, single_apply, apply_ite (eval t)]⟩, a, rfl⟩

lemma sl_lines (hn : 2 ≤ n) : GeneratedByLines (⊤ : Subgroup (SpecialLinearGroup (Fin n) k)) := by
  have := Fin.nontrivial_iff_two_le.2 hn
  refine (Subgroup.eq_top_iff' _).2 fun ⟨M, _⟩ => ?_
  induction M using diagonal_transvection_induction' with
  | @hdiag i j hij c hc =>
    simp only [diag_decomp hij c hc]
    exact mul_mem (tr_mem hij (c - 1)) (mul_mem (tr_mem hij.symm 1)
      (mul_mem (tr_mem hij (c⁻¹ - 1)) (tr_mem hij.symm (-c))))
  | htransvec i j hij a => exact tr_mem hij a
  | hmul A B hA hB => exact mul_mem (hA trivial) (hB trivial)

lemma sl_ne (hn : 2 ≤ n) : (⊤ : Subgroup (SpecialLinearGroup (Fin n) k)) ≠ ⊥ := fun h => by
  obtain ⟨i, j, hij⟩ := (Fin.nontrivial_iff_two_le.2 hn).1
  exact one_ne_zero ((transvection_mem_center_iff hij (1 : k)).1
    (Subgroup.mem_bot.1 (h ▸ trivial : transvection hij (1 : k) ∈ ⊥) ▸ one_mem _))

end SL

section Torus

variable (k : Type) [Field k] (n : ℕ)

/-- The character of the torus with the given exponents. -/
def chr : Multiplicative (Fin n → ℤ) →* ((Fin n → kˣ) →* k) where
  toFun a := (Units.coeHom k).comp
    { toFun := fun t => ∏ i, t i ^ a.toAdd i
      map_one' := by simp
      map_mul' := fun s t => by simp [mul_zpow, Finset.prod_mul_distrib] }
  map_one' := by ext t; simp
  map_mul' a b := MonoidHom.ext fun t => by simp [zpow_add₀, Finset.prod_mul_distrib]

lemma chr_apply (a : Multiplicative (Fin n → ℤ)) (t : Fin n → kˣ) :
    chr k n a t = ((∏ i, t i ^ a.toAdd i : kˣ) : k) := rfl

lemma exists_zpow_ne [Infinite k] {m : ℤ} (hm : m ≠ 0) : ∃ x : kˣ, x ^ m ≠ 1 := by
  by_contra! h
  have := Polynomial.funext (p := X ^ (m.natAbs + 1)) (q := (X : Polynomial k)) fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have := Units.ext_iff.1 (pow_natAbs_eq_one.2 (h (Units.mk0 x hx)))
      simp at this
      simp [pow_succ, this]
  simpa [hm] using congrArg natDegree this

lemma chr_inj [Infinite k] : Function.Injective (chr k n) := by
  refine (injective_iff_map_eq_one _).2 fun a ha => Multiplicative.toAdd.injective (funext fun i => ?_)
  by_contra hi
  obtain ⟨x, hx⟩ := exists_zpow_ne k hi
  exact hx (Units.ext (by simpa [chr_apply, Pi.mulSingle_apply] using DFunLike.congr_fun ha (Pi.mulSingle i x)))

/-- Characters as functions. -/
def chrFun : Multiplicative (Fin n → ℤ) →* ((Fin n → kˣ) → k) := (MonoidHom.coeFn _ k).comp (chr k n)

lemma lift_inj [Infinite k] : Function.Injective (MonoidAlgebra.lift k ((Fin n → kˣ) → k) _ (chrFun k n)) :=
  (injective_iff_map_eq_zero _).2 fun x hx => MonoidAlgebra.coeff_eq_zero.1 (linearIndependent_iff.1
    ((linearIndependent_monoidHom _ k).comp _ (chr_inj k n)) x.coeff (by
      rw [Finsupp.linearCombination_apply]
      rwa [MonoidAlgebra.lift_apply] at hx))

lemma lift_range : (MonoidAlgebra.lift k ((Fin n → kˣ) → k) _ (chrFun k n)).range = regularTorus k n := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    show MonoidAlgebra.lift k ((Fin n → kˣ) → k) _ (chrFun k n) x ∈ regularTorus k n
    induction x using MonoidAlgebra.induction_on with
    | of a =>
      rw [MonoidAlgebra.lift_of, show chrFun k n a = ∏ i, fun t => ((t i ^ a.toAdd i : kˣ) : k) by
        ext; simp [chrFun, chr_apply]]
      refine Subalgebra.prod_mem _ fun i _ => ?_
      induction a.toAdd i with
      | zero => simp only [zpow_zero, Units.val_one]; exact one_mem _
      | succ e h =>
        simp only [_root_.zpow_add_one, Units.val_mul]
        exact mul_mem h (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))
      | pred e h =>
        simp only [_root_.zpow_sub_one, Units.val_mul]
        exact mul_mem h (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx r
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
      [refine ⟨MonoidAlgebra.of k _ (Multiplicative.ofAdd (Pi.single i 1)), ?_⟩;
       refine ⟨MonoidAlgebra.of k _ (Multiplicative.ofAdd (Pi.single i (-1))), ?_⟩] <;>
      ext <;> simp [chrFun, chr_apply, Pi.single_apply]

lemma torus_iso [Infinite k] : Nonempty (regularTorus k n ≃ₐ[k] MonoidAlgebra k (Multiplicative (Fin n → ℤ))) :=
  ⟨((AlgEquiv.ofInjective _ (lift_inj k n)).trans (Subalgebra.equivOfEq _ _ (lift_range k n))).symm⟩

end Torus

end OMA.P_mo_314530

open OMA.S_mo_314530 OMA.P_mo_314530 in
theorem OMA.solution : type_of% @OMA.S_mo_314530.main := by
  intro k _ _
  exact ⟨fun n => torus_iso k n, fun n H hH => ⟨unit_const hH, no_group_ring hH⟩,
    fun n hn => ⟨sl_lines hn, sl_ne hn⟩⟩
