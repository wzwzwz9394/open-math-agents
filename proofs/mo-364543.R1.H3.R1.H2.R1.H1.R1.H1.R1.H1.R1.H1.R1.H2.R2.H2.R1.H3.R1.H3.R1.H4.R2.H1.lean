import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R2

-- Step mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1.H4.R2.H1: hypothesis H1 of reduction mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1.H4.R2
-- Credit: @huurou
-- H1 := ∀ (γ : List E) (c : E → ℝ) (e : E),     let S := γ.toFinset     IsGeneric γ → e ∈ S → 0 < c e →     ∑ y ∈ S, c y = 0 →     (∀ L : E →ₗ[ℝ] ℝ, ∑ y ∈ S, c y * L y = 0) →     ∃ T ⊆ S, T.card = 5 ∧ e ∈ T ∧ ∃ a : E → ℝ,       c e ≤ S.card * a e ∧       (∀ y ∈ T, 0 < a y * c y ∧ |a y| ≤ |c y|) ∧       ∑ y ∈ T, a y = 0 ∧       ∀ z ∈ S, ∑ y ∈ T, a y * ‖y-z‖^2 = ∑ y ∈ T, a y * ‖y-e‖^2

open Finset
open scoped BigOperators

namespace OMA.AffineCircuit364543

section Weights

variable {α V : Type*} [AddCommGroup V] [Module ℝ V]

-- 正の比の最小値まで移動すると、係数を非負に保ったまま少なくとも一つが零になる。
private lemma first_zero (S : Finset α) (w d : α → ℝ)
    (hw : ∀ x ∈ S, 0 < w x) (hd : ∃ x ∈ S, 0 < d x) :
    ∃ t : ℝ, 0 < t ∧ (∀ x ∈ S, 0 ≤ w x - t * d x) ∧
      ∃ x ∈ S, w x - t * d x = 0 := by
  classical
  let P := S.filter (fun x => 0 < d x)
  let Q := P.image (fun x => w x / d x)
  have hQ : Q.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := hd
    exact ⟨_, mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hx'⟩, rfl⟩⟩
  let t := Q.min' hQ
  obtain ⟨x, hx, hxt⟩ := mem_image.mp (min'_mem Q hQ)
  have hxS : x ∈ S := (mem_filter.mp hx).1
  have hxpos : 0 < d x := (mem_filter.mp hx).2
  change w x / d x = t at hxt
  have ht : 0 < t := hxt ▸ div_pos (hw x hxS) hxpos
  refine ⟨t, ht, ?_, x, hxS, ?_⟩
  · intro y hy
    by_cases hypos : 0 < d y
    · have h : t ≤ w y / d y :=
        min'_le Q _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hypos⟩, rfl⟩)
      exact sub_nonneg.mpr ((le_div_iff₀ hypos).mp h)
    · have h := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hypos)
      linarith [hw y hy]
  · rw [← hxt, div_mul_cancel₀ _ hxpos.ne', sub_self]

private lemma support_sum (S : Finset α) (v : α → V) (w : α → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) :
    ∑ x ∈ S.filter (fun x => 0 < w x), w x • v x = ∑ x ∈ S, w x • v x := by
  apply sum_subset (filter_subset _ _)
  intro x hx hxn
  have hz : w x = 0 :=
    le_antisymm (le_of_not_gt fun hp => hxn (mem_filter.mpr ⟨hx, hp⟩)) (hw x hx)
  rw [hz, zero_smul]

-- 指定点を除いたベクトルの線形従属を使い、その点の係数を固定する。
private lemma positive_direction [Module.Finite ℝ V] (S : Finset α) (v : α → V) (e : α)
    (he : e ∈ S) (hbig : Module.finrank ℝ V + 1 < S.card) :
    ∃ d : α → ℝ, d e = 0 ∧ (∑ x ∈ S, d x • v x) = 0 ∧ ∃ x ∈ S, 0 < d x := by
  classical
  let A := S.erase e
  have hcard : Module.finrank ℝ V < A.card := by
    rw [show A.card = S.card - 1 from card_erase_of_mem he]
    omega
  have hli : ¬ LinearIndependent ℝ (fun x : A => v x.val) := by
    intro h
    have hh : A.card ≤ Module.finrank ℝ V := by simpa using h.fintype_card_le_finrank
    omega
  obtain ⟨b, hb, p, hp⟩ := Fintype.not_linearIndependent_iff.mp hli
  let k : ℝ := if 0 < b p then 1 else -1
  let d (x : α) : ℝ := if hx : x ∈ A then k * b ⟨x, hx⟩ else 0
  have hA : ∑ x ∈ A, d x • v x = 0 := by
    rw [← sum_coe_sort]
    have hd' (x : A) : d x.val = k * b x := dif_pos x.prop
    simp only [hd', mul_smul, ← smul_sum]
    simpa only [smul_zero] using congrArg (fun z : V => k • z) hb
  refine ⟨d, by simp [d, A], ?_, p.val, mem_of_mem_erase p.prop, ?_⟩
  · rw [← hA]
    symm
    apply sum_subset (erase_subset _ _)
    intro x hx hxA
    rw [show d x = 0 from dif_neg hxA, zero_smul]
  · rw [show d p.val = k * b p from dif_pos p.prop]
    by_cases h : 0 < b p
    · simp [k, h]
    · have hneg : b p < 0 := lt_of_le_of_ne (le_of_not_gt h) hp
      simp [k, h, hneg]

private lemma reduce_support [Module.Finite ℝ V] (v : α → V) (e : α) (S : Finset α)
    (he : e ∈ S) (w : α → ℝ) (hw : ∀ x ∈ S, 0 < w x)
    (hb : ∑ x ∈ S, w x • v x = 0) :
    ∃ T ⊆ S, T.card ≤ Module.finrank ℝ V + 1 ∧ e ∈ T ∧ ∃ b : α → ℝ,
      (∀ x ∈ T, 0 < b x) ∧ ∑ x ∈ T, b x • v x = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases hsmall : S.card ≤ Module.finrank ℝ V + 1
    · exact ⟨S, Subset.rfl, hsmall, he, w, hw, hb⟩
    obtain ⟨d, hde, hd, hp⟩ := positive_direction S v e he (lt_of_not_ge hsmall)
    obtain ⟨t, _, hn, x, hx, hz⟩ := first_zero S w d hw hp
    let r (y : α) := w y - t * d y
    let R := S.filter fun y => 0 < r y
    have hR : R ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).2
      ⟨x, hx, fun hxR => (ne_of_gt (show 0 < r x from (mem_filter.mp hxR).2)) hz⟩
    have hre : e ∈ R := mem_filter.mpr ⟨he, by simpa [r, hde] using hw e he⟩
    have hbal : ∑ y ∈ R, r y • v y = 0 := by
      rw [support_sum S v r hn]
      simp only [r, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hb, hd, smul_zero,
        sub_zero]
    obtain ⟨T, hTR, hT, heT, b, hbp, hbs⟩ :=
      ih R hR hre r (fun y hy => (mem_filter.mp hy).2) hbal
    exact ⟨T, hTR.trans hR.subset, hT, heT, b, hbp, hbs⟩

-- 一つの係数が零になるまで引き、指定点の係数が小さすぎる場合は残りに帰納法を適用する。
private lemma bounded_support [Module.Finite ℝ V] (v : α → V) (e : α) (S : Finset α)
    (he : e ∈ S) (w : α → ℝ) (hw : ∀ x ∈ S, 0 < w x)
    (hb : ∑ x ∈ S, w x • v x = 0) :
    ∃ T ⊆ S, T.card ≤ Module.finrank ℝ V + 1 ∧ e ∈ T ∧ ∃ b : α → ℝ,
      w e ≤ (S.card : ℝ) * b e ∧ (∀ x ∈ T, 0 < b x ∧ b x ≤ w x) ∧
      ∑ x ∈ T, b x • v x = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    obtain ⟨U, hUS, hU, heU, c, hc, hcb⟩ := reduce_support v e S he w hw hb
    let d (x : α) := if x ∈ U then c x else 0
    have hd (x : α) (hx : x ∈ U) : d x = c x := if_pos hx
    have hdU : ∑ x ∈ U, d x • v x = 0 := by
      rw [← hcb]
      exact sum_congr rfl (fun x hx => by rw [hd x hx])
    have hdS : ∑ x ∈ S, d x • v x = 0 := by
      rw [← hdU]
      symm
      apply sum_subset hUS
      intro x _ hx
      rw [show d x = 0 from if_neg hx, zero_smul]
    obtain ⟨t, ht, hn, p, hp, hz⟩ :=
      first_zero S w d hw ⟨e, he, by simpa only [hd e heU] using hc e heU⟩
    let a (x : α) := t * d x
    have ha (x : α) (hx : x ∈ S) : a x ≤ w x := sub_nonneg.mp (hn x hx)
    have han (x : α) : 0 ≤ a x := by
      apply mul_nonneg ht.le
      by_cases hx : x ∈ U
      · rw [hd x hx]
        exact (hc x hx).le
      · simp [d, hx]
    by_cases hlarge : w e ≤ (S.card : ℝ) * a e
    · refine ⟨U, hUS, hU, heU, a, hlarge, ?_, ?_⟩
      · exact fun x hx => ⟨mul_pos ht (by simpa only [hd x hx] using hc x hx), ha x (hUS hx)⟩
      · simp only [a, mul_smul, ← smul_sum, hdU, smul_zero]
    let r (x : α) := w x - a x
    let R := S.filter fun x => 0 < r x
    have hR : R ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).2
      ⟨p, hp, fun hpR => (ne_of_gt (show 0 < r p from (mem_filter.mp hpR).2)) hz⟩
    have hcard : (R.card : ℝ) + 1 ≤ (S.card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (card_lt_card hR)
    have hone : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨e, he⟩
    have hae : a e ≤ (S.card : ℝ) * a e := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hone (han e)
    have hre : e ∈ R := mem_filter.mpr ⟨he, sub_pos.mpr (hae.trans_lt (lt_of_not_ge hlarge))⟩
    have hbal : ∑ x ∈ R, r x • v x = 0 := by
      rw [support_sum S v r hn]
      simp only [r, a, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hb, hdS,
        smul_zero, sub_zero]
    obtain ⟨T, hTR, hT, heT, b, hbe, hbp, hbs⟩ :=
      ih R hR hre r (fun x hx => (mem_filter.mp hx).2) hbal
    have hab : a e ≤ b e := by
      by_contra! hba
      have hmul := mul_le_mul_of_nonneg_left hba.le (Nat.cast_nonneg (R.card))
      have hbound := mul_le_mul_of_nonneg_right hcard (han e)
      nlinarith [show r e = w e - a e from rfl]
    have hbound := mul_le_mul_of_nonneg_right hcard (hbp e heT).1.le
    refine ⟨T, hTR.trans hR.subset, hT, heT, b, ?_, ?_, hbs⟩
    · nlinarith [show r e = w e - a e from rfl]
    · intro x hx
      exact ⟨(hbp x hx).1, (hbp x hx).2.trans (sub_le_self _ (han x))⟩

end Weights

open OMA.S_mo_364543

-- 一般位置では、4点以下の集合に非自明なアフィン従属はない。
private lemma support_card_lower (γ : List E) (hg : IsGeneric γ) (T : Finset E)
    (hT : T ⊆ γ.toFinset) (e : E) (he : e ∈ T) (a : E → ℝ) (ha : a e ≠ 0)
    (h0 : ∑ x ∈ T, a x = 0) (h1 : ∑ x ∈ T, a x • x = 0) : 5 ≤ T.card := by
  classical
  have hmem (x : E) (hx : x ∈ T) : x ∈ γ := List.mem_toFinset.mp (hT hx)
  have hn : ¬ AffineIndependent ℝ ((↑) : T → E) := by
    intro hi
    exact ha (hi.eq_zero_of_sum_eq_zero_subtype h0 h1 e he)
  have hr : Set.range ((↑) : T → E) = (T : Set E) := by
    ext x
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.prop, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hdim (n : ℕ) (hc : T.card = n + 2) :
      Module.finrank ℝ (vectorSpan ℝ (T : Set E)) ≤ n := by
    rw [← hr]
    exact (finrank_vectorSpan_le_iff_not_affineIndependent ℝ ((↑) : T → E)
      (by simpa using hc)).mpr hn
  by_contra! hs
  have hpos : 0 < T.card := card_pos.mpr ⟨e, he⟩
  interval_cases hc : T.card
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hc
    have heq : e = x := by simpa using he
    subst e; exact ha (by simpa using h0)
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hc
    have hz : a x + a y = 0 := by simpa [hxy] using h0
    have hh : a x • x + a y • y = 0 := by simpa [hxy] using h1
    have heq : a y = -a x := by linarith
    have hd : a x • (x - y) = 0 := by
      rw [smul_sub]
      simpa only [heq, neg_smul, sub_eq_add_neg] using hh
    have hx0 : a x = 0 := (smul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hxy)
    have hy0 : a y = 0 := by rw [heq, hx0, neg_zero]
    rcases (show e = x ∨ e = y from by simpa using he) with rfl | rfl
    · exact ha hx0
    · exact ha hy0
  · have hcol := collinear_iff_finrank_le_one.mpr (hdim 1 rfl)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hc
    exact hg.2.1 x (hmem x (by simp)) y (hmem y (by simp)) z (hmem z (by simp))
      hxy hxz hyz (by simpa only [coe_insert, coe_singleton] using hcol)
  · have hcop := coplanar_iff_finrank_le_two.mpr (hdim 2 rfl)
    obtain ⟨x, y, z, u, hxy, hxz, hxu, hyz, hyu, hzu, rfl⟩ := card_eq_four.mp hc
    exact hg.2.2 x (hmem x (by simp)) y (hmem y (by simp)) z (hmem z (by simp))
      u (hmem u (by simp)) hxy hxz hxu hyz hyu hzu
      (by simpa only [coe_insert, coe_singleton] using hcop)

private lemma potential (T : Finset E) (a : E → ℝ)
    (h₀ : ∑ y ∈ T, a y = 0) (h₁ : ∑ y ∈ T, a y • y = 0) (z : E) :
    ∑ y ∈ T, a y * ‖y - z‖ ^ 2 = ∑ y ∈ T, a y * ‖y‖ ^ 2 := by
  let L := (innerSL ℝ z).toLinearMap
  have hL : ∑ y ∈ T, a y * @inner ℝ E _ z y = 0 := by
    change ∑ y ∈ T, a y * L y = 0
    have hl := congrArg L h₁
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using hl
  simp_rw [norm_sub_sq_real, real_inner_comm z, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib]
  rw [← sum_mul, h₀, zero_mul, add_zero]
  simp_rw [mul_left_comm _ (2 : ℝ), ← mul_sum, hL, mul_zero, sub_zero]

private lemma extract (γ : List E) (c : E → ℝ) (e : E)
    (hg : IsGeneric γ) (he : e ∈ γ.toFinset) (hepos : 0 < c e)
    (hsum : ∑ x ∈ γ.toFinset, c x = 0)
    (hlin : ∀ L : E →ₗ[ℝ] ℝ, ∑ x ∈ γ.toFinset, c x * L x = 0) :
    ∃ T ⊆ γ.toFinset, T.card = 5 ∧ e ∈ T ∧ ∃ a : E → ℝ,
      c e ≤ (γ.toFinset.card : ℝ) * a e ∧
      (∀ x ∈ T, 0 < a x * c x ∧ |a x| ≤ |c x|) ∧
      ∑ x ∈ T, a x = 0 ∧
      ∀ z ∈ γ.toFinset, ∑ x ∈ T, a x * ‖x - z‖ ^ 2 =
        ∑ x ∈ T, a x * ‖x - e‖ ^ 2 := by
  classical
  let S := γ.toFinset
  let P := S.filter fun x => c x ≠ 0
  let s (x : E) : ℝ := if 0 ≤ c x then 1 else -1
  let v (x : E) : ℝ × E := s x • ((1 : ℝ), x)
  have hsign (x : E) : |c x| * s x = c x := by
    by_cases hx : 0 ≤ c x
    · simp [s, hx, abs_of_nonneg hx]
    · simp [s, hx, abs_of_nonpos (le_of_not_ge hx)]
  have hsign' (x : E) : s x * c x = |c x| := by
    by_cases hx : 0 ≤ c x
    · simp [s, hx, abs_of_nonneg hx]
    · simp [s, hx, abs_of_nonpos (le_of_not_ge hx)]
  have habs (x : E) : |s x| = 1 := by unfold s; split_ifs <;> norm_num
  have hvec : ∑ x ∈ S, c x • x = 0 := by
    let u : E := ∑ x ∈ S, c x • x
    let L := (innerSL ℝ u).toLinearMap
    have hL : L u = 0 := by
      dsimp only [u]
      simpa only [map_sum, map_smul, smul_eq_mul] using hlin L
    exact inner_self_eq_zero.mp (show @inner ℝ E _ u u = 0 from hL)
  have hvS : ∑ x ∈ S, c x • ((1 : ℝ), x) = (0 : ℝ × E) := by
    apply Prod.ext
    · change (LinearMap.fst ℝ ℝ E) (∑ x ∈ S, c x • ((1 : ℝ), x)) = 0
      simpa only [map_sum, map_smul, LinearMap.fst_apply, smul_eq_mul, mul_one] using hsum
    · change (LinearMap.snd ℝ ℝ E) (∑ x ∈ S, c x • ((1 : ℝ), x)) = 0
      simpa only [map_sum, map_smul, LinearMap.snd_apply] using hvec
  have hvP : ∑ x ∈ P, |c x| • v x = 0 := by
    calc
      ∑ x ∈ P, |c x| • v x = ∑ x ∈ P, c x • ((1 : ℝ), x) := by
        simp only [v, smul_smul, hsign]
      _ = ∑ x ∈ S, c x • ((1 : ℝ), x) := by
        apply sum_subset (filter_subset _ _)
        intro x hx hxP
        have hc : c x = 0 := by by_contra hc; exact hxP (mem_filter.mpr ⟨hx, hc⟩)
        rw [hc, zero_smul]
      _ = 0 := hvS
  have heP : e ∈ P := mem_filter.mpr ⟨he, hepos.ne'⟩
  obtain ⟨T, hTP, hT, heT, b, hbe, hbp, hbs⟩ := bounded_support v e P heP (fun x => |c x|)
    (fun x hx => abs_pos.mpr ((mem_filter.mp hx).2)) hvP
  let a (x : E) := b x * s x
  have ha : a e = b e := by simp [a, s, hepos.le]
  have hbnd (x : E) (hx : x ∈ T) : 0 < a x * c x ∧ |a x| ≤ |c x| := by
    have hc : c x ≠ 0 := (mem_filter.mp (hTP hx)).2
    have hb' := hbp x hx
    constructor
    · change 0 < (b x * s x) * c x
      rw [mul_assoc, hsign']
      exact mul_pos hb'.1 (abs_pos.mpr hc)
    · simpa [a, abs_mul, habs, abs_of_pos hb'.1] using hb'.2
  have hmoment : ∑ x ∈ T, a x • ((1 : ℝ), x) = (0 : ℝ × E) := by
    simpa only [v, a, smul_smul] using hbs
  have h₀ : ∑ x ∈ T, a x = 0 := by
    have h := congrArg (LinearMap.fst ℝ ℝ E) hmoment
    simpa only [map_sum, map_smul, LinearMap.fst_apply, map_zero, smul_eq_mul, mul_one] using h
  have h₁ : ∑ x ∈ T, a x • x = 0 := by
    have h := congrArg (LinearMap.snd ℝ ℝ E) hmoment
    simpa only [map_sum, map_smul, LinearMap.snd_apply, map_zero] using h
  have hTS : T ⊆ S := hTP.trans (filter_subset _ _)
  have hle : T.card ≤ 5 := by
    simpa only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] using hT
  have hge : 5 ≤ T.card :=
    support_card_lower γ hg T hTS e heT a (by rw [ha]; exact (hbp e heT).1.ne') h₀ h₁
  refine ⟨T, hTS, le_antisymm hle hge, heT, a, ?_, hbnd, h₀, ?_⟩
  · rw [abs_of_pos hepos] at hbe
    rw [ha]
    exact hbe.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card (filter_subset (fun x => c x ≠ 0) S))
      (hbp e heT).1.le)
  · intro z _
    exact (potential T a h₀ h₁ z).trans (potential T a h₀ h₁ e).symm

end OMA.AffineCircuit364543

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R2.H1 := by
  intro γ c e
  dsimp only
  exact OMA.AffineCircuit364543.extract γ c e
