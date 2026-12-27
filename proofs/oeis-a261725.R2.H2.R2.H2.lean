import OMAReductions.R_oeis_a261725_R2_H2_R2
import Mathlib

open Finset
open scoped Classical

namespace OeisA261725H2

private def digit (x i : ℕ) : ℕ := x / 10 ^ i % 10

private def supp {d : ℕ} (t : Fin d → Fin 10) : Finset (Fin d) :=
  Finset.univ.filter fun i => t i ≠ 0

private def Shatters (d : ℕ) (V : Finset ℕ) (t : Fin d → Fin 10) : Prop :=
  ∀ J ⊆ supp t, ∃ x ∈ V, ∀ i ∈ supp t, ((t i).1 ≤ digit x i.1 ↔ i ∈ J)

private noncomputable def shatteredSet (d : ℕ) (V : Finset ℕ) : Finset (Fin d → Fin 10) :=
  Finset.univ.filter (Shatters d V)

private lemma digit_mod_pow {d x i : ℕ} (hi : i < d) :
    digit (x % 10 ^ d) i = digit x i := by
  unfold digit
  have hdvd : 10 ^ i * 10 ∣ 10 ^ d := by
    rw [← pow_succ]
    exact pow_dvd_pow 10 hi
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mul_right_div_self]

private lemma digit_top {d x : ℕ} (hx : x < 10 ^ (d + 1)) :
    digit x d = x / 10 ^ d := by
  unfold digit
  have hlt : x / 10 ^ d < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [pow_succ'] using hx
  exact Nat.mod_eq_of_lt hlt

private lemma card_le_shatteredSet :
    ∀ (d : ℕ) (V : Finset ℕ), (∀ x ∈ V, x < 10 ^ d) →
      V.card ≤ (shatteredSet d V).card := by
  intro d
  induction d with
  | zero =>
    intro V hV
    by_cases hne : V.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hsub : V ⊆ {0} := by
        intro x hx
        have := hV x hx
        simp only [pow_zero] at this
        simp [show x = 0 by omega]
      have hVle : V.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      have hmem : (Fin.elim0 : Fin 0 → Fin 10) ∈ shatteredSet 0 V := by
        simp only [shatteredSet, mem_filter, mem_univ, true_and, Shatters]
        intro J _
        exact ⟨x₀, hx₀, fun i => Fin.elim0 i⟩
      have hpos : 1 ≤ (shatteredSet 0 V).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  | succ d ih =>
    intro V hV
    let slice : Fin 10 → Finset ℕ := fun c =>
      (V.filter fun x => x / 10 ^ d = c.1).image (fun x => x % 10 ^ d)
    have hslice_lt : ∀ c : Fin 10, ∀ y ∈ slice c, y < 10 ^ d := by
      intro c y hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact Nat.mod_lt x (by positivity)
    have hslice_card : ∀ c : Fin 10,
        (V.filter fun x => x / 10 ^ d = c.1).card = (slice c).card := by
      intro c
      symm
      apply Finset.card_image_of_injOn
      intro x hx y hy hmod
      dsimp only at hmod
      have hxc := (mem_filter.mp hx).2
      have hyc := (mem_filter.mp hy).2
      have hx' := Nat.div_add_mod x (10 ^ d)
      have hy' := Nat.div_add_mod y (10 ^ d)
      rw [hxc] at hx'
      rw [hyc, ← hmod] at hy'
      omega
    have hV_sum : V.card = ∑ c : Fin 10, (slice c).card := by
      have hpart : V.card = ∑ c : Fin 10, (V.filter fun x => x / 10 ^ d = c.1).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [mem_biUnion, mem_univ, mem_filter, true_and]
          constructor
          · intro hx
            have hlt : x / 10 ^ d < 10 := by
              rw [Nat.div_lt_iff_lt_mul (by positivity)]
              simpa [pow_succ'] using hV x hx
            exact ⟨⟨x / 10 ^ d, hlt⟩, hx, rfl⟩
          · rintro ⟨_, hx, _⟩
            exact hx
        · intro c₁ _ c₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          have h1 := (mem_filter.mp hx₁).2
          have h2 := (mem_filter.mp hx₂).2
          exact hne (Fin.ext (h1.symm.trans h2))
      rw [hpart]
      exact Finset.sum_congr rfl fun c _ => hslice_card c
    have hIH : V.card ≤ ∑ c : Fin 10, (shatteredSet d (slice c)).card := by
      rw [hV_sum]
      exact Finset.sum_le_sum fun c _ => ih (slice c) (hslice_lt c)
    have hLHS : ∑ c : Fin 10, (shatteredSet d (slice c)).card =
        ∑ t : Fin d → Fin 10,
          ((Finset.univ : Finset (Fin 10)).filter fun c => Shatters d (slice c) t).card := by
      simp only [shatteredSet, Finset.card_filter]
      exact Finset.sum_comm
    have hRHS : (shatteredSet (d + 1) V).card =
        ∑ t : Fin d → Fin 10,
          ((Finset.univ : Finset (Fin 10)).filter fun a =>
            Shatters (d + 1) V (Fin.snoc t a)).card := by
      let e : (Fin d → Fin 10) × Fin 10 ≃ (Fin (d + 1) → Fin 10) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (Fin.init f, f (Fin.last d))
          left_inv := fun ⟨t, a⟩ => by
            ext i
            · simp [Fin.init]
            · simp
          right_inv := fun f => by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j; simp [Fin.init] }
      have hcard : (shatteredSet (d + 1) V).card =
          ((Finset.univ : Finset ((Fin d → Fin 10) × Fin 10)).filter
            fun p => Shatters (d + 1) V (e p)).card := by
        unfold shatteredSet
        refine Finset.card_bij (fun f _ => e.symm f) ?_ ?_ ?_
        · intro f hf
          simp only [mem_filter, mem_univ, true_and] at hf ⊢
          simpa [e.apply_symm_apply] using hf
        · intro f₁ _ f₂ _ h
          exact e.symm.injective h
        · intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp
          exact ⟨e p, by simp [hp], e.symm_apply_apply p⟩
      rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_filter]
      rfl
    have hterm : ∀ t : Fin d → Fin 10,
        ((Finset.univ : Finset (Fin 10)).filter fun c => Shatters d (slice c) t).card ≤
        ((Finset.univ : Finset (Fin 10)).filter fun a =>
          Shatters (d + 1) V (Fin.snoc t a)).card := by
      intro t
      let Ct : Finset (Fin 10) := Finset.univ.filter fun c => Shatters d (slice c) t
      let At : Finset (Fin 10) := Finset.univ.filter fun a => Shatters (d + 1) V (Fin.snoc t a)
      change Ct.card ≤ At.card
      by_cases hne : Ct.Nonempty
      · let c₀ := Ct.min' hne
        have hc₀_mem : c₀ ∈ Ct := Finset.min'_mem Ct hne
        have hc₀_sh : Shatters d (slice c₀) t := (mem_filter.mp hc₀_mem).2
        let φ : Fin 10 → Fin 10 := fun c => if c = c₀ then 0 else c
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro c hc
          have hc' : c ∈ Ct := Finset.mem_coe.mp hc
          have hc_sh : Shatters d (slice c) t := (mem_filter.mp hc').2
          have hle : c₀ ≤ c := Finset.min'_le Ct c hc'
          simp only [Finset.mem_coe, At, mem_filter, mem_univ, true_and, φ]
          by_cases hcc : c = c₀
          · rw [if_pos hcc]
            intro J hJ
            let J' : Finset (Fin d) := (supp t).filter fun j => j.castSucc ∈ J
            have hJ' : J' ⊆ supp t := Finset.filter_subset _ _
            obtain ⟨y, hy_slice, hy_match⟩ := hc₀_sh J' hJ'
            obtain ⟨x, hx_filt, rfl⟩ := mem_image.mp hy_slice
            have hxV : x ∈ V := (mem_filter.mp hx_filt).1
            refine ⟨x, hxV, fun i hi => ?_⟩
            refine Fin.lastCases ?_ ?_ i hi
            · intro hlast
              simp [supp] at hlast
            · intro j hj
              have hjt : j ∈ supp t := by simpa [supp] using hj
              have hdig : digit x j.1 = digit (x % 10 ^ d) j.1 :=
                (digit_mod_pow j.2).symm
              simp only [Fin.snoc_castSucc, Fin.val_castSucc, hdig]
              rw [hy_match j hjt]
              simp [J', hjt]
          · rw [if_neg hcc]
            have hlt : c₀ < c := lt_of_le_of_ne hle (Ne.symm hcc)
            have hc_pos : 0 < c.1 := Nat.lt_of_le_of_lt (Nat.zero_le c₀.1) hlt
            intro J hJ
            let J' : Finset (Fin d) := (supp t).filter fun j => j.castSucc ∈ J
            have hJ' : J' ⊆ supp t := Finset.filter_subset _ _
            by_cases hlast : Fin.last d ∈ J
            · obtain ⟨y, hy_slice, hy_match⟩ := hc_sh J' hJ'
              obtain ⟨x, hx_filt, rfl⟩ := mem_image.mp hy_slice
              have hxV : x ∈ V := (mem_filter.mp hx_filt).1
              have hxdiv : x / 10 ^ d = c.1 := (mem_filter.mp hx_filt).2
              refine ⟨x, hxV, fun i hi => ?_⟩
              refine Fin.lastCases ?_ ?_ i hi
              · intro _
                simp only [Fin.snoc_last, Fin.val_last, digit_top (hV x hxV), hxdiv,
                  le_refl, hlast]
              · intro j hj
                have hjt : j ∈ supp t := by simpa [supp] using hj
                have hdig : digit x j.1 = digit (x % 10 ^ d) j.1 :=
                  (digit_mod_pow j.2).symm
                simp only [Fin.snoc_castSucc, Fin.val_castSucc, hdig]
                rw [hy_match j hjt]
                simp [J', hjt]
            · obtain ⟨y, hy_slice, hy_match⟩ := hc₀_sh J' hJ'
              obtain ⟨x, hx_filt, rfl⟩ := mem_image.mp hy_slice
              have hxV : x ∈ V := (mem_filter.mp hx_filt).1
              have hxdiv : x / 10 ^ d = c₀.1 := (mem_filter.mp hx_filt).2
              refine ⟨x, hxV, fun i hi => ?_⟩
              refine Fin.lastCases ?_ ?_ i hi
              · intro _
                simp only [Fin.snoc_last, Fin.val_last, digit_top (hV x hxV), hxdiv, hlast,
                  iff_false, not_le]
                exact hlt
              · intro j hj
                have hjt : j ∈ supp t := by simpa [supp] using hj
                have hdig : digit x j.1 = digit (x % 10 ^ d) j.1 :=
                  (digit_mod_pow j.2).symm
                simp only [Fin.snoc_castSucc, Fin.val_castSucc, hdig]
                rw [hy_match j hjt]
                simp [J', hjt]
        · intro c₁ hc₁ c₂ hc₂ heq
          have h1 : c₀ ≤ c₁ := Finset.min'_le Ct c₁ hc₁
          have h2 : c₀ ≤ c₂ := Finset.min'_le Ct c₂ hc₂
          simp only [φ] at heq
          split_ifs at heq with ha hb hb
          · exact ha.trans hb.symm
          · exfalso
            have hlt : c₀ < c₂ := lt_of_le_of_ne h2 (Ne.symm hb)
            have : (0 : ℕ) = c₂.1 := congrArg Fin.val heq
            omega
          · exfalso
            have hlt : c₀ < c₁ := lt_of_le_of_ne h1 (Ne.symm ha)
            have : c₁.1 = (0 : ℕ) := congrArg Fin.val heq
            omega
          · exact heq
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    exact hIH.trans (by rw [hLHS, hRHS]; exact Finset.sum_le_sum fun t _ => hterm t)

private lemma sum_pow_zero_count (d r : ℕ) :
    ∑ t : Fin d → Fin 10, r ^ (d - (supp t).card) = (r + 9) ^ d := by
  have hterm : ∀ t : Fin d → Fin 10,
      r ^ (d - (supp t).card) = ∏ i : Fin d, (if t i = 0 then r else 1) := by
    intro t
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have hcomp : ((Finset.univ : Finset (Fin d)).filter fun i => t i = 0).card +
        (supp t).card = d := by
      unfold supp
      simpa [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
          (p := fun i => t i = 0)
    omega
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (a : Fin 10) => if a = 0 then r else 1)]
  have hinner : (∑ a : Fin 10, if a = 0 then r else 1) = r + 9 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have h0 : ((Finset.univ : Finset (Fin 10)).filter fun a => a = 0).card = 1 := by decide
    have h1 : ((Finset.univ : Finset (Fin 10)).filter fun a => ¬ a = 0).card = 9 := by decide
    rw [h0, h1]
    simp
  simp [hinner]

private lemma exp_three_fifths_le_two : Real.exp (3 / 5 : ℝ) ≤ 2 := by
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h5 : (Real.exp (3 / 5 : ℝ)) ^ 5 ≤ (2 : ℝ) ^ 5 := by
    rw [← Real.exp_nat_mul]
    have h3 : (5 : ℕ) * (3 / 5 : ℝ) = 3 := by norm_num
    rw [h3, show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hpow : (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_nonneg 1) he1.le 3
    linarith [hpow]
  by_contra hlt
  push Not at hlt
  have hgt : (2 : ℝ) ^ 5 < (Real.exp (3 / 5 : ℝ)) ^ 5 := by
    exact pow_lt_pow_left₀ hlt (by norm_num) (by decide : 5 ≠ 0)
  linarith

private lemma pigeonhole_threshold {d : ℕ} (t : Fin d → Fin 10) :
    ∃ q ∈ Finset.Icc 1 9, (supp t).card ≤ 9 * ((supp t).filter fun i => (t i).1 = q).card := by
  have hsum : ∑ q ∈ Finset.Icc 1 9, ((supp t).filter fun i => (t i).1 = q).card = (supp t).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [mem_biUnion, mem_Icc, mem_filter]
      constructor
      · rintro ⟨_, _, hi, _⟩; exact hi
      · intro hi
        have hne : t i ≠ 0 := (mem_filter.mp hi).2
        have hv : 0 < (t i).1 := Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0)
        exact ⟨(t i).1, ⟨hv, by omega⟩, hi, rfl⟩
    · intro q₁ _ q₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((mem_filter.mp hi₁).2.symm.trans (mem_filter.mp hi₂).2)
  by_contra! hlt
  have hsum_lt : ∑ q ∈ Finset.Icc 1 9, 9 * ((supp t).filter fun i => (t i).1 = q).card <
      ∑ _q ∈ Finset.Icc 1 9, (supp t).card :=
    Finset.sum_lt_sum_of_nonempty ⟨1, by decide⟩ fun q hq => hlt q hq
  rw [← Finset.mul_sum, hsum, Finset.sum_const, show (Finset.Icc 1 9).card = 9 by decide,
    smul_eq_mul] at hsum_lt
  omega

end OeisA261725H2

theorem OMA.solution : OMA.R_oeis_a261725_R2_H2_R2.H2 := by
  intro A M
  by_cases hAM : A = 0 ∨ M = 0
  · refine ⟨1, 1, Nat.one_pos, fun d hd V _ hpow => ?_⟩
    exfalso
    rcases hAM with rfl | rfl
    · simp only [pow_zero] at hpow
      have : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd)
      omega
    · have hApos : A ≠ 0 := by
        intro h0; subst h0; simp only [pow_zero] at hpow
        have : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd)
        omega
      simp only [zero_mul, zero_pow hApos] at hpow
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
  push Not at hAM
  obtain ⟨hA0, hM0⟩ := hAM
  have hA1 : 1 ≤ A := Nat.pos_of_ne_zero hA0
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
  let r : ℕ := 36 * A
  let C₁ : ℕ := 4 * A * r
  let C : ℕ := 9 * C₁
  let D : ℕ := (A + 1).factorial * 10 ^ (A + 1) * (4 * M) ^ A + 1
  have hr_pos : 0 < r := by dsimp only [r]; omega
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁, r]; positivity
  refine ⟨C, D, by dsimp only [C]; omega, fun d hd V hV hpow => ?_⟩
  have hd1 : 1 ≤ d := by dsimp only [D] at hd; omega
  let k : ℕ := d / C₁
  have hk_le : k ≤ d := Nat.div_le_self d C₁
  have hex : ∃ t ∈ OeisA261725H2.shatteredSet d V, k < (OeisA261725H2.supp t).card := by
    by_contra! hall
    have hV_le : V.card ≤ (OeisA261725H2.shatteredSet d V).card :=
      OeisA261725H2.card_le_shatteredSet d V hV
    have hpack : (OeisA261725H2.shatteredSet d V).card * r ^ (d - k) ≤ (r + 9) ^ d := by
      calc (OeisA261725H2.shatteredSet d V).card * r ^ (d - k)
          = ∑ _t ∈ OeisA261725H2.shatteredSet d V, r ^ (d - k) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ OeisA261725H2.shatteredSet d V, r ^ (d - (OeisA261725H2.supp t).card) := by
              refine Finset.sum_le_sum fun t ht => ?_
              exact Nat.pow_le_pow_right hr_pos (Nat.sub_le_sub_left (hall t ht) d)
        _ ≤ ∑ t : Fin d → Fin 10, r ^ (d - (OeisA261725H2.supp t).card) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = (r + 9) ^ d := OeisA261725H2.sum_pow_zero_count d r
    have hV_pack : V.card * r ^ (d - k) ≤ (r + 9) ^ d :=
      (Nat.mul_le_mul_right _ hV_le).trans hpack
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have hV_real : (V.card : ℝ) ≤ ((r + 9 : ℝ) / (r : ℝ)) ^ d * (r : ℝ) ^ k := by
      have hcast : (V.card : ℝ) * (r : ℝ) ^ (d - k) ≤ (r + 9 : ℝ) ^ d := by exact_mod_cast hV_pack
      have hdiv : (V.card : ℝ) ≤ (r + 9 : ℝ) ^ d / (r : ℝ) ^ (d - k) :=
        (le_div_iff₀ (pow_pos hrR _)).mpr hcast
      refine hdiv.trans_eq ?_
      rw [div_pow, div_mul_eq_mul_div, ← pow_sub_mul_pow (r : ℝ) hk_le]
      field_simp [hrR.ne']
    have h1le : (1 : ℝ) ≤ ((r + 9 : ℝ) / (r : ℝ)) ^ d * (r : ℝ) ^ k := by
      have hbase1 : (1 : ℝ) ≤ (r + 9 : ℝ) / (r : ℝ) := by
        rw [one_le_div hrR]; linarith
      have hbase2 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hbase1) (one_le_pow₀ hbase2)
    have hV1 : ((V.card + 1 : ℕ) : ℝ) ≤ 2 * (((r + 9 : ℝ) / (r : ℝ)) ^ d * (r : ℝ) ^ k) := by
      push_cast; linarith
    have hpart1 : (((r + 9 : ℝ) / (r : ℝ)) ^ d) ^ A ≤ Real.exp ((d : ℝ) / 4) := by
      have hstep : (r + 9 : ℝ) / (r : ℝ) ≤ Real.exp (9 / (r : ℝ)) := by
        have : (r + 9 : ℝ) / (r : ℝ) = 9 / (r : ℝ) + 1 := by field_simp [hrR.ne']; ring
        rw [this]
        exact Real.add_one_le_exp (9 / (r : ℝ))
      calc (((r + 9 : ℝ) / (r : ℝ)) ^ d) ^ A
          = ((r + 9 : ℝ) / (r : ℝ)) ^ (d * A) := by rw [← pow_mul]
        _ ≤ (Real.exp (9 / (r : ℝ))) ^ (d * A) := pow_le_pow_left₀ (by positivity) hstep _
        _ = Real.exp (((d * A : ℕ) : ℝ) * (9 / (r : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((d : ℝ) / 4) := by
            congr 1
            have hr_eq : (r : ℝ) = 36 * (A : ℝ) := by dsimp only [r]; push_cast; ring
            rw [Nat.cast_mul, hr_eq]
            have hAR : (A : ℝ) ≠ 0 := by exact_mod_cast hA0
            field_simp [hAR]
            ring
    have hpart2 : ((r : ℝ) ^ k) ^ A ≤ Real.exp ((d : ℝ) / 4) := by
      have hlog : Real.log (r : ℝ) ≤ (r : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hrR]
      have hkC : (k : ℝ) * (C₁ : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self d C₁
      have hexp_le : ((k * A : ℕ) : ℝ) * Real.log (r : ℝ) ≤ (d : ℝ) / 4 := by
        have hC₁_eq : (C₁ : ℝ) = 4 * (A : ℝ) * (r : ℝ) := by
          dsimp only [C₁]; push_cast; ring
        have h1 : ((k * A : ℕ) : ℝ) * Real.log (r : ℝ) ≤ (k : ℝ) * (A : ℝ) * (r : ℝ) := by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left hlog (by positivity)
        rw [hC₁_eq] at hkC
        linarith
      calc ((r : ℝ) ^ k) ^ A
          = (r : ℝ) ^ (k * A) := by rw [← pow_mul]
        _ = (Real.exp (Real.log (r : ℝ))) ^ (k * A) := by rw [Real.exp_log hrR]
        _ = Real.exp (((k * A : ℕ) : ℝ) * Real.log (r : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((d : ℝ) / 4) := Real.exp_le_exp.mpr hexp_le
    have hVpow : ((V.card + 1 : ℕ) : ℝ) ^ A ≤ (2 : ℝ) ^ A * Real.exp ((d : ℝ) / 2) := by
      calc ((V.card + 1 : ℕ) : ℝ) ^ A
          ≤ (2 * (((r + 9 : ℝ) / (r : ℝ)) ^ d * (r : ℝ) ^ k)) ^ A :=
            pow_le_pow_left₀ (by positivity) hV1 A
        _ = (2 : ℝ) ^ A * ((((r + 9 : ℝ) / (r : ℝ)) ^ d) ^ A * ((r : ℝ) ^ k) ^ A) := by
            rw [mul_pow, mul_pow]
        _ ≤ (2 : ℝ) ^ A * (Real.exp ((d : ℝ) / 4) * Real.exp ((d : ℝ) / 4)) := by
            gcongr
        _ = (2 : ℝ) ^ A * Real.exp ((d : ℝ) / 2) := by
            rw [← Real.exp_add]
            congr 2
            ring
    have h2d_le : (2 : ℝ) ^ d ≤ ((M * (d + 1) : ℕ) : ℝ) ^ A * ((V.card + 1 : ℕ) : ℝ) ^ A := by
      have hcast : (2 : ℝ) ^ d ≤ ((M * (d + 1) * (V.card + 1) : ℕ) : ℝ) ^ A := by
        exact_mod_cast hpow
      simpa [Nat.cast_mul, mul_pow] using hcast
    have hd_succ : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      linarith
    have hM_bound : ((M * (d + 1) : ℕ) : ℝ) ^ A * (2 : ℝ) ^ A ≤
        ((4 * M : ℕ) : ℝ) ^ A * (d : ℝ) ^ A := by
      have h1 : ((M * (d + 1) : ℕ) : ℝ) * 2 ≤ ((4 * M : ℕ) : ℝ) * (d : ℝ) := by
        push_cast
        have hMnn : (0 : ℝ) ≤ (M : ℝ) := by positivity
        nlinarith [hd_succ, hMnn]
      calc ((M * (d + 1) : ℕ) : ℝ) ^ A * (2 : ℝ) ^ A
          = (((M * (d + 1) : ℕ) : ℝ) * 2) ^ A := (mul_pow _ _ _).symm
        _ ≤ (((4 * M : ℕ) : ℝ) * (d : ℝ)) ^ A := pow_le_pow_left₀ (by positivity) h1 A
        _ = ((4 * M : ℕ) : ℝ) ^ A * (d : ℝ) ^ A := mul_pow _ _ _
    have hcomb : (2 : ℝ) ^ d ≤ ((4 * M : ℕ) : ℝ) ^ A * (d : ℝ) ^ A * Real.exp ((d : ℝ) / 2) := by
      calc (2 : ℝ) ^ d
          ≤ ((M * (d + 1) : ℕ) : ℝ) ^ A * ((V.card + 1 : ℕ) : ℝ) ^ A := h2d_le
        _ ≤ ((M * (d + 1) : ℕ) : ℝ) ^ A * ((2 : ℝ) ^ A * Real.exp ((d : ℝ) / 2)) := by
            gcongr
        _ = (((M * (d + 1) : ℕ) : ℝ) ^ A * (2 : ℝ) ^ A) * Real.exp ((d : ℝ) / 2) := by ring
        _ ≤ ((4 * M : ℕ) : ℝ) ^ A * (d : ℝ) ^ A * Real.exp ((d : ℝ) / 2) := by
            gcongr
    have hexp_le_2d : Real.exp ((d : ℝ) / 10) * Real.exp ((d : ℝ) / 2) ≤ (2 : ℝ) ^ d := by
      rw [← Real.exp_add, show (d : ℝ) / 10 + (d : ℝ) / 2 = (d : ℝ) * (3 / 5 : ℝ) by ring,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) OeisA261725H2.exp_three_fifths_le_two d
    have hexp_d10 : Real.exp ((d : ℝ) / 10) ≤ ((4 * M : ℕ) : ℝ) ^ A * (d : ℝ) ^ A := by
      have hle := hexp_le_2d.trans hcomb
      exact le_of_mul_le_mul_right hle (Real.exp_pos _)
    have hfac := Real.pow_div_factorial_le_exp (x := (d : ℝ) / 10) (by positivity) (A + 1)
    have hfinal := hfac.trans hexp_d10
    have hfac_pos : (0 : ℝ) < ((A + 1).factorial : ℝ) := by positivity
    have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (A + 1) := by positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hmul : (d : ℝ) ^ (A + 1) ≤
        ((A + 1).factorial : ℝ) * (10 : ℝ) ^ (A + 1) * ((4 * M : ℕ) : ℝ) ^ A * (d : ℝ) ^ A := by
      rw [div_pow, div_div, div_le_iff₀ (mul_pos h10_pos hfac_pos)] at hfinal
      linarith [hfinal]
    have hd_le_bound : (d : ℝ) ≤
        ((A + 1).factorial : ℝ) * (10 : ℝ) ^ (A + 1) * ((4 * M : ℕ) : ℝ) ^ A := by
      rw [pow_succ'] at hmul
      exact le_of_mul_le_mul_right hmul (pow_pos hd_pos A)
    have hd_lt : ((A + 1).factorial : ℝ) * (10 : ℝ) ^ (A + 1) * ((4 * M : ℕ) : ℝ) ^ A < (d : ℝ) := by
      have : (A + 1).factorial * 10 ^ (A + 1) * (4 * M) ^ A < d := by dsimp only [D] at hd; omega
      exact_mod_cast this
    linarith
  obtain ⟨t, ht_mem, ht_card⟩ := hex
  have ht_sh : OeisA261725H2.Shatters d V t := (mem_filter.mp ht_mem).2
  obtain ⟨q, hq, hpig⟩ := OeisA261725H2.pigeonhole_threshold t
  let Ifin : Finset (Fin d) := (OeisA261725H2.supp t).filter fun i => (t i).1 = q
  let I : Finset ℕ := Ifin.image Fin.val
  have hI_sub : I ⊆ Finset.range d := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr i.2
  have hI_card : I.card = Ifin.card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have hd_le_CI : d ≤ C * I.card := by
    have hdk : d < C₁ * (k + 1) := by
      have := Nat.lt_div_mul_add (a := d) hC₁_pos
      dsimp only [k]
      nlinarith
    have hle1 : d ≤ C₁ * (OeisA261725H2.supp t).card := by
      have : k + 1 ≤ (OeisA261725H2.supp t).card := ht_card
      have := Nat.mul_le_mul_left C₁ this
      omega
    have hle2 : C₁ * (OeisA261725H2.supp t).card ≤ C₁ * (9 * Ifin.card) :=
      Nat.mul_le_mul_left C₁ hpig
    rw [hI_card]
    dsimp only [C]
    linarith
  refine ⟨q, hq, I, hI_sub, hd_le_CI, fun J hJ => ?_⟩
  let Jfin : Finset (Fin d) := Ifin.filter fun i => i.1 ∈ J
  have hJfin_sub : Jfin ⊆ OeisA261725H2.supp t :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  obtain ⟨x, hxV, hx_match⟩ := ht_sh Jfin hJfin_sub
  refine ⟨x, hxV, fun n hn => ?_⟩
  obtain ⟨i, hi_Ifin, rfl⟩ := mem_image.mp hn
  have hi_supp : i ∈ OeisA261725H2.supp t := (mem_filter.mp hi_Ifin).1
  have hti : (t i).1 = q := (mem_filter.mp hi_Ifin).2
  have hm := hx_match i hi_supp
  rw [hti] at hm
  simpa [OeisA261725H2.digit, Jfin, hi_Ifin] using hm
