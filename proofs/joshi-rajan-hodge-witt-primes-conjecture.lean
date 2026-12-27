import OMAStatements.S_joshi_rajan_hodge_witt_primes_conjecture

open NumberField WeierstrassCurve Finset
open OMA.S_joshi_rajan_hodge_witt_primes_conjecture

namespace HodgeWittProducts

/- 若 p = 12s + 1，则 (p^f - 1)/12 的每个 p 进制数字都是 s。
   Lucas 定理将两个所需二项式系数的非零性归约到一位数字。 -/
private lemma choose_step {p a b n k : ℕ} (hp : p.Prime)
    (ha : a < p) (hb : b ≤ a) (h : ¬p ∣ n.choose k) :
    ¬p ∣ (a + p * n).choose (b + p * k) := by
  have : Fact p.Prime := ⟨hp⟩
  have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := a + p * n) (k := b + p * k)
  have hb' := hb.trans_lt ha
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb',
    Nat.add_mul_div_left _ _ hp.pos, Nat.add_mul_div_left _ _ hp.pos,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb', zero_add, zero_add] at e
  rw [e.dvd_iff (dvd_refl p), hp.dvd_mul]
  exact not_or_intro (hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt ha hb)) h

private lemma choose_digits {p : ℕ} (hp : p.Prime) (hmod : p % 12 = 1) (f : ℕ) :
    ∃ u : ℕ, p ^ f = 12 * u + 1 ∧
      (¬p ∣ (6 * u).choose (3 * u)) ∧ (¬p ∣ (6 * u).choose (4 * u)) := by
  induction f with
  | zero => exact ⟨0, by simp, by simpa using hp.not_dvd_one, by simpa using hp.not_dvd_one⟩
  | succ f ih =>
    obtain ⟨u, hu, h3, h4⟩ := ih
    let s := p / 12
    have hs : p = 12 * s + 1 := by unfold s; omega
    refine ⟨s + p * u, ?_, ?_, ?_⟩
    · rw [pow_succ, hu]
      nlinarith only [hs]
    · rw [mul_add, mul_add, mul_left_comm 6 p, mul_left_comm 3 p]
      exact choose_step hp (by omega) (by omega) h3
    · rw [mul_add, mul_add, mul_left_comm 6 p, mul_left_comm 4 p]
      exact choose_step hp (by omega) (by omega) h4

section FiniteField
variable {F : Type} [Field F] [Fintype F]

/-- 在次数小于 2(q-1) 时，只有 q-1 次幂对全域求和有贡献。 -/
private lemma power_sum (m : ℕ) (hm : m < 2 * (Fintype.card F - 1)) :
    (∑ x : F, x ^ m) = if m = Fintype.card F - 1 then -1 else 0 := by
  classical
  by_cases h : m < Fintype.card F - 1
  · rw [FiniteField.sum_pow_lt_card_sub_one F m h, if_neg h.ne]
  have hm0 : m ≠ 0 := by omega
  have hd : Fintype.card F - 1 ∣ m ↔ m = Fintype.card F - 1 := by
    constructor
    · rintro ⟨d, hd⟩
      rcases d with _ | _ | d
      · simp at hd; contradiction
      · simpa using hd
      · rw [Nat.mul_add, Nat.mul_succ] at hd
        omega
    · rintro rfl
      exact dvd_refl _
  let e : Fˣ ↪ F := ⟨Units.val, Units.val_injective⟩
  have he : univ.map e = univ \ {(0 : F)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, e] using! isUnit_iff_ne_zero
  calc
    _ = ∑ x ∈ univ \ {(0 : F)}, x ^ m := by
      rw [← sum_sdiff ({0} : Finset F).subset_univ, sum_singleton, zero_pow hm0, add_zero]
    _ = ∑ x : Fˣ, (x : F) ^ m := by rw [← he, sum_map]; rfl
    _ = _ := by simp only [FiniteField.sum_pow_units F m, hd]

/-- 对短方程的两个特殊族，在二项式展开中筛出唯一的 q-1 次项。 -/
private lemma cubic_sum {u m k : ℕ} (hq : Fintype.card F = 12 * u + 1)
    (hk : (m = 0 ∧ k = 4 * u) ∨ (m = 1 ∧ k = 3 * u)) (a : F) :
    (∑ x : F, (x ^ 3 + a * x ^ m) ^ (Fintype.card F / 2)) =
      -1 * a ^ (6 * u - k) * ((6 * u).choose k : F) := by
  have hu : 0 < u := by have := Fintype.one_lt_card (α := F); omega
  have hn : Fintype.card F / 2 = 6 * u := by omega
  have hterm (i : ℕ) (hi : i ∈ range (6 * u + 1)) :
      (∑ x : F, (x ^ 3) ^ i * (a * x ^ m) ^ (6 * u - i) * ((6 * u).choose i : F)) =
        (if i = k then (-1 : F) else 0) * a ^ (6 * u - i) * ((6 * u).choose i : F) := by
    rw [mem_range] at hi
    have hlt : 3 * i + m * (6 * u - i) < 2 * (Fintype.card F - 1) := by
      rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have heq : 3 * i + m * (6 * u - i) = Fintype.card F - 1 ↔ i = k := by
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [← sum_mul]
    have hpow (x : F) :
        (x ^ 3) ^ i * (a * x ^ m) ^ (6 * u - i) =
          x ^ (3 * i + m * (6 * u - i)) * a ^ (6 * u - i) := by
      rw [mul_pow, pow_add, pow_mul, pow_mul]
      ring
    simp_rw [hpow]
    rw [← sum_mul, power_sum _ hlt, if_congr heq rfl rfl]
  rw [hn]
  simp_rw [add_pow]
  rw [sum_comm, sum_congr rfl hterm, sum_eq_single_of_mem k]
  · simp
  · rw [mem_range]; omega
  · intro j _ hj
    simp [hj]

/-- 把真实的有理点计数化为逐纤维的二次特征和。 -/
private lemma trace_formula (E : WeierstrassCurve F) [E.IsElliptic]
    (hchar : ringChar F ≠ 2) (g : F → F)
    (he : ∀ x y, E.toAffine.Equation x y ↔ y ^ 2 = g x) :
    (frobeniusTrace E : F) = -∑ x : F, g x ^ (Fintype.card F / 2) := by
  classical
  have ec : Nat.card E.toAffine.Point = (∑ x : F, Nat.card {y : F // y ^ 2 = g x}) + 1 := by
    let e : E.toAffine.Point ≃ Option (Σ x : F, {y : F // y ^ 2 = g x}) :=
      E.toAffine.pointEquiv.trans (Equiv.optionCongr
        ((Equiv.subtypeEquivProp (show (fun xy : F × F => E.toAffine.Equation xy.1 xy.2) =
          (fun xy : F × F => xy.2 ^ 2 = g xy.1) by funext xy; exact propext (he _ _))).trans
          (Equiv.subtypeProdEquivSigmaSubtype (fun x y : F => y ^ 2 = g x))))
    rw [Nat.card_congr e, Finite.card_option, Nat.card_sigma]
  have hf (x : F) : (Nat.card {y : F // y ^ 2 = g x} : F) =
      g x ^ (Fintype.card F / 2) + 1 := by
    have hs := quadraticChar_card_sqrts hchar (g x)
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at hs
    change (Nat.card {y : F // y ^ 2 = g x} : ℤ) = _ at hs
    rw [← Int.cast_natCast, hs, Int.cast_add, Int.cast_one,
      quadraticChar_eq_pow_of_char_ne_two' hchar]
  simp only [frobeniusTrace, ec, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast,
    Nat.cast_add, Nat.cast_one, Nat.cast_sum, Int.cast_sum, hf, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  rw [Nat.card_eq_fintype_card]
  ring

omit [Fintype F] in
/-- 短 Weierstrass 标准形所用的换元 (u = 1) 保持点数。 -/
private lemma trace_change (E : WeierstrassCurve F) [E.IsElliptic]
    (C : VariableChange F) (hu : C.u = 1) :
    frobeniusTrace (C • E) = frobeniusTrace E := by
  let e : F × F ≃ F × F := {
    toFun := fun z => (z.1 + C.r, z.2 + C.s * z.1 + C.t)
    invFun := fun z => (z.1 - C.r, z.2 - C.t - C.s * (z.1 - C.r))
    left_inv := by rintro ⟨x, y⟩; simp
    right_inv := by rintro ⟨x, y⟩; simp }
  have he : ∀ z : F × F, (C • E).toAffine.Equation z.1 z.2 ↔
      E.toAffine.Equation (e z).1 (e z).2 := by
    rintro ⟨x, y⟩
    change (C • E).toAffine.Equation x y ↔ E.toAffine.Equation (x + C.r) (y + C.s * x + C.t)
    rw [Affine.equation_iff', Affine.equation_iff']
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, hu, inv_one, Units.val_one, one_pow, one_mul]
    ring_nf
  let ee : {z : F × F // (C • E).toAffine.Equation z.1 z.2} ≃
      {z : F × F // E.toAffine.Equation z.1 z.2} := Equiv.subtypeEquiv e he
  have hcard := Nat.card_congr ((C • E).toAffine.pointEquiv.trans
    (ee.optionCongr.trans E.toAffine.pointEquiv.symm))
  unfold frobeniusTrace
  rw [hcard]

private lemma short_trace {p : ℕ} [CharP F p] (hp : p.Prime) (hmod : p % 12 = 1)
    (E : WeierstrassCurve F) [E.IsElliptic] [E.IsShortNF]
    (hE : E.a₄ = 0 ∨ E.a₆ = 0) : (frobeniusTrace E : F) ≠ 0 := by
  have hchar : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
  obtain ⟨f, _, hf⟩ := FiniteField.card F p
  obtain ⟨u, hu, h3, h4⟩ := choose_digits hp hmod f
  have hq := hf.trans hu
  have hΔ := E.isUnit_Δ.ne_zero
  rw [Δ_of_isShortNF] at hΔ
  rcases hE with ha | hb
  · have hb : E.a₆ ≠ 0 := by
      intro h
      simp [ha, h] at hΔ
    rw [trace_formula E hchar (fun x => x ^ 3 + E.a₆ * x ^ 0) (by
      intro x y; simp [Affine.equation_iff, ha])]
    rw [cubic_sum hq (k := 4 * u) (.inl ⟨rfl, rfl⟩), neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ hb))
      ((CharP.cast_eq_zero_iff F p _).not.mpr h4)
  · have ha : E.a₄ ≠ 0 := by
      intro h
      simp [hb, h] at hΔ
    rw [trace_formula E hchar (fun x => x ^ 3 + E.a₄ * x ^ 1) (by
      intro x y; simp [Affine.equation_iff, hb])]
    rw [cubic_sum hq (k := 3 * u) (.inr ⟨rfl, rfl⟩), neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ ha))
      ((CharP.cast_eq_zero_iff F p _).not.mpr h3)

/-- 剩余特征为 1 mod 12 时，j = 0 或 1728 的因子均为普通约化。 -/
private lemma special_trace {p : ℕ} [CharP F p] (hp : p.Prime) (hmod : p % 12 = 1)
    (E : WeierstrassCurve F) [E.IsElliptic] (hE : E.c₄ = 0 ∨ E.c₆ = 0) :
    ¬ (p : ℤ) ∣ frobeniusTrace E := by
  have h2 : (2 : F) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two (p := p) (by omega)
  have h3 : (3 : F) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_three (p := p) (by omega)
  let := invertibleOfNonzero h2
  let := invertibleOfNonzero h3
  let C := E.toShortNF
  have hu : C.u = 1 := by simp [C, toShortNF, toCharNeTwoNF, VariableChange.mul_def]
  rw [← CharP.intCast_eq_zero_iff F p, ← trace_change E C hu]
  apply short_trace hp hmod
  rcases hE with h | h
  · left
    have hz : (C • E).c₄ = 0 := by rw [variableChange_c₄, h, mul_zero]
    rw [c₄_of_isShortNF, mul_eq_zero] at hz
    exact hz.resolve_left (by
      rw [show (-48 : F) = -(2 ^ 4 * 3) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) h3))
  · right
    have hz : (C • E).c₆ = 0 := by rw [variableChange_c₆, h, mul_zero]
    rw [c₆_of_isShortNF, mul_eq_zero] at hz
    exact hz.resolve_left (by
      rw [show (-864 : F) = -(2 ^ 5 * 3 ^ 3) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)))

end FiniteField
section NumberField

variable {K : Type} [Field K] [NumberField K]

/-- 取 p 上方的一个极大理想，并辨认其剩余特征。 -/
private lemma above_prime (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ ringChar (𝓞 K ⧸ P) = p := by
  obtain ⟨P, hm, he, _⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp (⊥ : Ideal (𝓞 K)) (by simp)
  refine ⟨P, hm, CharP.ringChar_of_prime_eq_zero hp ?_⟩
  have h : (p : ℤ) ∈ P.under ℤ := by rw [he]; exact Ideal.subset_span (by simp)
  rw [Ideal.mem_under, map_natCast] at h
  simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr h)

/-- 取特征大于判别式主理想的范数，即可同时避开有限多条曲线的坏素理想。 -/
private lemma good_reduction (P : Ideal (𝓞 K)) [P.IsMaximal]
    (E : WeierstrassCurve (𝓞 K)) (hΔ : E.Δ ≠ 0)
    (hlt : (Ideal.span {E.Δ}).absNorm < ringChar (𝓞 K ⧸ P)) :
    (E.map (Ideal.Quotient.mk P)).IsElliptic := by
  let _ := Ideal.Quotient.field P
  let I := Ideal.span {E.Δ}
  have hpos : 0 < I.absNorm :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hΔ))
  rw [isElliptic_iff, map_Δ, isUnit_iff_ne_zero, Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have hle : I ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr h
  have hz : (I.absNorm : 𝓞 K ⧸ P) = 0 := by
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr (hle I.absNorm_mem))
  exact Nat.not_dvd_of_pos_of_lt hpos hlt (ringChar.dvd hz)

end NumberField
end HodgeWittProducts

open HodgeWittProducts

theorem OMA.solution : type_of% @OMA.S_joshi_rajan_hodge_witt_primes_conjecture.main := by
  intro K _ _ n E hΔ hexc
  -- 只需证明这些素理想的剩余特征无上界。
  apply Set.Infinite.of_image (fun P : Ideal (𝓞 K) => ringChar (𝓞 K ⧸ P))
  rw [Set.infinite_iff_exists_gt]
  intro N
  let D := fun i => (Ideal.span {(E i).Δ}).absNorm
  obtain ⟨p, hp, hgt, hc⟩ := Nat.exists_prime_gt_modEq_one (k := 12)
    (max N (univ.sup D)) (by decide)
  obtain ⟨P, hm, hP⟩ := above_prime K hp
  have hg : ∀ i, ((E i).map (Ideal.Quotient.mk P)).IsElliptic := by
    intro i
    apply good_reduction P (E i) (hΔ i)
    rw [hP]
    exact (Finset.le_sup (f := D) (mem_univ i)).trans_lt (max_lt_iff.mp hgt).2
  refine ⟨p, ⟨P, ⟨hm, hg, hexc.anti ?_⟩, hP⟩, (max_lt_iff.mp hgt).1⟩
  intro i hi
  change (ringChar (𝓞 K ⧸ P) : ℤ) ∣ frobeniusTrace ((E i).map (Ideal.Quotient.mk P)) at hi
  rw [hP] at hi
  let _ := Ideal.Quotient.field P
  let _ := Fintype.ofFinite (𝓞 K ⧸ P)
  have : CharP (𝓞 K ⧸ P) p := ringChar.eq_iff.mp hP
  have := hg i
  have hn := special_trace hp (show p % 12 = 1 from hc) ((E i).map (Ideal.Quotient.mk P))
  constructor
  · intro h
    exact hn (.inl (by rw [map_c₄, h, map_zero])) hi
  · intro h
    exact hn (.inr (by rw [map_c₆, h, map_zero])) hi
