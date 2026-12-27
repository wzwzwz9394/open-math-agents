import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Belyi (1979) in polynomial form over the integers: given 49 distinct natural
-- numbers, iteratively compose X with affine maps and Belyi polynomials
-- c * X^m * (1 - X)^n to send all marked points and finite critical values
-- into {0, 1}, clear denominators to obtain F and d, and take S to be a
-- squarefree integer carrier of F * (F - C d).
-- Credit: @yhay81

open scoped BigOperators Polynomial

namespace OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1

open Polynomial

private abbrev QAlg := AlgebraicClosure ℚ

private noncomputable def ι : ℚ →+* QAlg := algebraMap ℚ QAlg

private lemma ι_injective : Function.Injective ι := RingHom.injective ι

private def IsBelyiOn (f : ℚ[X]) (B T : Finset ℚ) : Prop :=
  1 ≤ f.natDegree ∧
  (0 : ℚ) ∈ T ∧
  (1 : ℚ) ∈ T ∧
  (∀ b ∈ B, f.eval b ∈ T) ∧
  (∀ α : QAlg,
    (f.map ι).derivative.eval α = 0 →
    ∃ t ∈ T, ι t = (f.map ι).eval α)

private lemma IsBelyiOn.comp {f g : ℚ[X]} {B T T' : Finset ℚ}
    (hf : IsBelyiOn f B T)
    (hgdeg : 1 ≤ g.natDegree)
    (h0' : (0 : ℚ) ∈ T')
    (h1' : (1 : ℚ) ∈ T')
    (hmap : ∀ t ∈ T, g.eval t ∈ T')
    (hcrit : ∀ β : QAlg,
      (g.map ι).derivative.eval β = 0 →
      ∃ t ∈ T', ι t = (g.map ι).eval β) :
    IsBelyiOn (g.comp f) B T' := by
  refine ⟨?_, h0', h1', ?_, ?_⟩
  · rw [Polynomial.natDegree_comp]
    exact Nat.mul_le_mul hgdeg hf.1
  · intro b hb
    rw [Polynomial.eval_comp]
    exact hmap _ (hf.2.2.2.1 b hb)
  · intro α hα
    rw [Polynomial.map_comp, Polynomial.derivative_comp, Polynomial.eval_mul, mul_eq_zero] at hα
    rw [Polynomial.map_comp, Polynomial.eval_comp]
    rcases hα with hαf | hαg
    · obtain ⟨t, htT, htα⟩ := hf.2.2.2.2 α hαf
      refine ⟨g.eval t, hmap t htT, ?_⟩
      rw [← htα, Polynomial.eval_map_apply]
    · rw [Polynomial.eval_comp] at hαg
      exact hcrit _ hαg

private lemma IsBelyiOn.affine {f : ℚ[X]} {B T : Finset ℚ}
    (hf : IsBelyiOn f B T) {a b : ℚ} (ha : a ≠ 0)
    (h0' : (0 : ℚ) ∈ T.image (fun x => a * x + b))
    (h1' : (1 : ℚ) ∈ T.image (fun x => a * x + b)) :
    IsBelyiOn ((C a * X + C b).comp f) B (T.image (fun x => a * x + b)) := by
  have hgdeg : 1 ≤ (C a * X + C b).natDegree := by
    have h1 : (C a * X).natDegree = 1 := Polynomial.natDegree_C_mul_X a ha
    have h2 : (C b).natDegree < (C a * X).natDegree := by simp [h1]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
  refine hf.comp hgdeg h0' h1' ?_ ?_
  · intro t ht
    exact Finset.mem_image.mpr ⟨t, ht, by simp⟩
  · intro β hβ
    have hder : ((C a * X + C b).map ι).derivative = C (ι a) := by
      simp [Polynomial.map_add, Polynomial.map_mul]
    rw [hder, Polynomial.eval_C] at hβ
    exact absurd ((map_eq_zero_iff ι ι_injective).mp hβ) ha

private lemma belyi_bump {f : ℚ[X]} {B T : Finset ℚ}
    (hf : IsBelyiOn f B T) {t : ℚ} (ht : t ∈ T) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ (f' : ℚ[X]) (T' : Finset ℚ), IsBelyiOn f' B T' ∧ T'.card < T.card := by
  have hnum_pos : 0 < t.num := Rat.num_pos.mpr ht0
  have hden_pos : 0 < t.den := t.den_pos
  have hnum_lt_den : t.num < (t.den : ℤ) := by
    have hrat : (t.num : ℚ) / (t.den : ℚ) < 1 := by
      simpa [Rat.num_div_den] using ht1
    have hdenQ : (0 : ℚ) < (t.den : ℚ) := Nat.cast_pos.mpr hden_pos
    have hnumQ : (t.num : ℚ) < (t.den : ℚ) := (div_lt_one hdenQ).mp hrat
    exact_mod_cast hnumQ
  set m : ℕ := t.num.toNat
  set n : ℕ := t.den - m
  have hm_cast : (m : ℤ) = t.num := Int.toNat_of_nonneg hnum_pos.le
  have hm_pos : 1 ≤ m := by omega
  have hm_lt : m < t.den := by omega
  have hn_pos : 1 ≤ n := by omega
  have hmn : m + n = t.den := by omega
  have hmQ_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  have hnQ_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hmnQ_pos : (0 : ℚ) < ((m + n : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have ht_eq : t = (m : ℚ) / ((m + n : ℕ) : ℚ) := by
    have hrat : (t.num : ℚ) / (t.den : ℚ) = t := Rat.num_div_den t
    rw [← hrat, ← hm_cast, hmn]
    push_cast
    rfl
  have h1t_eq : 1 - t = (n : ℚ) / ((m + n : ℕ) : ℚ) := by
    rw [ht_eq]
    have hne : ((m + n : ℕ) : ℚ) ≠ 0 := hmnQ_pos.ne'
    field_simp [hne]
    push_cast
    ring
  set c : ℚ := (((m + n : ℕ) : ℚ) ^ (m + n)) / ((m : ℚ) ^ m * (n : ℚ) ^ n)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero (pow_ne_zero _ hmnQ_pos.ne')
      (mul_ne_zero (pow_ne_zero _ hmQ_pos.ne') (pow_ne_zero _ hnQ_pos.ne'))
  set g : ℚ[X] := C c * X ^ m * (1 - X) ^ n
  have hg0 : g.eval 0 = 0 := by
    simp [g, zero_pow (show m ≠ 0 by omega)]
  have hg1 : g.eval 1 = 0 := by
    simp [g, zero_pow (show n ≠ 0 by omega)]
  have hgt : g.eval t = 1 := by
    simp only [g, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, ht_eq]
    dsimp [c]
    have hm_ne : (m : ℚ) ≠ 0 := hmQ_pos.ne'
    have hn_ne : (n : ℚ) ≠ 0 := hnQ_pos.ne'
    have hmn_ne : ((m + n : ℕ) : ℚ) ≠ 0 := hmnQ_pos.ne'
    rw [show (1 - (m : ℚ) / ((m + n : ℕ) : ℚ)) = (n : ℚ) / ((m + n : ℕ) : ℚ) by
      simpa [ht_eq] using h1t_eq]
    rw [div_pow, div_pow, pow_add]
    field_simp [hm_ne, hn_ne, hmn_ne]
  have h1X_deg : (1 - X : ℚ[X]).natDegree = 1 := by
    have hsub : (1 - X : ℚ[X]) = -X + C 1 := by simp [sub_eq_add_neg, add_comm]
    rw [hsub, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp),
      Polynomial.natDegree_neg, Polynomial.natDegree_X]
  have h1X_ne : (1 - X : ℚ[X]) ≠ 0 := by
    intro h
    have := congrArg Polynomial.natDegree h
    simp [h1X_deg] at this
  have hgdeg : 1 ≤ g.natDegree := by
    have hdeg_eq : g.natDegree = m + n := by
      dsimp [g]
      rw [Polynomial.natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc_ne) (pow_ne_zero m X_ne_zero))
            (pow_ne_zero n h1X_ne),
          Polynomial.natDegree_C_mul hc_ne,
          Polynomial.natDegree_X_pow,
          Polynomial.natDegree_pow,
          h1X_deg, mul_one]
    omega
  set T' : Finset ℚ := insert 1 ((T.erase t).image g.eval)
  have h0T : (0 : ℚ) ∈ T := hf.2.1
  have h1T : (1 : ℚ) ∈ T := hf.2.2.1
  have ht_ne0 : t ≠ 0 := ht0.ne'
  have ht_ne1 : t ≠ 1 := ht1.ne
  have h0_erase : (0 : ℚ) ∈ T.erase t := Finset.mem_erase.mpr ⟨ht_ne0.symm, h0T⟩
  have h1_erase : (1 : ℚ) ∈ T.erase t := Finset.mem_erase.mpr ⟨ht_ne1.symm, h1T⟩
  have h0T' : (0 : ℚ) ∈ T' :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, h0_erase, hg0⟩)
  have h1T' : (1 : ℚ) ∈ T' := Finset.mem_insert_self 1 _
  have hmap : ∀ x ∈ T, g.eval x ∈ T' := by
    intro x hx
    by_cases hxt : x = t
    · rw [hxt, hgt]
      exact h1T'
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxt, hx⟩, rfl⟩)
  have hder_g : g.derivative =
      C c * X ^ (m - 1) * (1 - X) ^ (n - 1) * (C (m : ℚ) - C ((m + n : ℕ) : ℚ) * X) := by
    have hXm : (X ^ m : ℚ[X]) = X ^ (m - 1) * X := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have h1Xn : ((1 - X : ℚ[X]) ^ n) = (1 - X) ^ (n - 1) * (1 - X) := by
      rw [← pow_succ, Nat.sub_add_cancel hn_pos]
    have hderiv_1X : (1 - X : ℚ[X]).derivative = -1 := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X]
    dsimp [g]
    rw [mul_assoc, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
        Polynomial.derivative_X_pow, Polynomial.derivative_pow, hderiv_1X, hXm, h1Xn]
    push_cast
    rw [Polynomial.C_add]
    ring
  have hcrit : ∀ β : QAlg,
      (g.map ι).derivative.eval β = 0 →
      ∃ x ∈ T', ι x = (g.map ι).eval β := by
    intro β hβ
    rw [Polynomial.derivative_map, hder_g] at hβ
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X, eval_mul, eval_pow, eval_sub, eval_one,
      eval_C, eval_X, mul_eq_zero] at hβ
    have hcι : ι c ≠ 0 := fun h => hc_ne ((map_eq_zero_iff ι ι_injective).mp h)
    have hbranch : β = 0 ∨ β = 1 ∨ β = ι t := by
      rcases hβ with ((hc0 | hβ0) | hβ1) | hβlin
      · exact absurd hc0 hcι
      · left
        exact eq_zero_of_pow_eq_zero hβ0
      · right; left
        have := eq_zero_of_pow_eq_zero hβ1
        exact (sub_eq_zero.mp this).symm
      · right; right
        have hmnι : ι ((m + n : ℕ) : ℚ) ≠ 0 :=
          fun h => hmnQ_pos.ne' ((map_eq_zero_iff ι ι_injective).mp h)
        have heq : ι ((m + n : ℕ) : ℚ) * β = ι (m : ℚ) := (sub_eq_zero.mp hβlin).symm
        rw [ht_eq, map_div₀]
        exact (eq_div_iff hmnι).mpr (by simpa [mul_comm] using heq)
    rcases hbranch with rfl | rfl | rfl
    · refine ⟨0, h0T', ?_⟩
      have : (g.map ι).eval (ι 0) = ι (g.eval 0) := Polynomial.eval_map_apply ι 0
      simp [hg0]
    · refine ⟨0, h0T', ?_⟩
      have : (g.map ι).eval (ι 1) = ι (g.eval 1) := Polynomial.eval_map_apply ι 1
      simp [hg1]
    · refine ⟨1, h1T', ?_⟩
      have : (g.map ι).eval (ι t) = ι (g.eval t) := Polynomial.eval_map_apply ι t
      simpa [hgt] using this.symm
  have hcard : T'.card < T.card := by
    have himg_eq : (T.erase t).image g.eval = ((T.erase t).erase 1).image g.eval := by
      apply Finset.Subset.antisymm
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        by_cases hx1 : x = 1
        · rw [hx1, hg1]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨by norm_num, h0_erase⟩, hg0⟩
        · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx1, hx⟩, rfl⟩
      · exact Finset.image_subset_image (Finset.erase_subset 1 _)
    have hcard_img : ((T.erase t).image g.eval).card ≤ ((T.erase t).erase 1).card := by
      rw [himg_eq]
      exact Finset.card_image_le
    have hcard_e1 : ((T.erase t).erase 1).card = (T.erase t).card - 1 :=
      Finset.card_erase_of_mem h1_erase
    have hcard_et : (T.erase t).card = T.card - 1 :=
      Finset.card_erase_of_mem ht
    have hge3 : 3 ≤ T.card := by
      have htriple : ({0, 1, t} : Finset ℚ) ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hct : ({0, 1, t} : Finset ℚ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ht_ne1.symm]
        · simp [ht_ne0.symm]
      calc 3 = ({0, 1, t} : Finset ℚ).card := hct.symm
        _ ≤ T.card := Finset.card_le_card htriple
    calc T'.card ≤ ((T.erase t).image g.eval).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((T.erase t).erase 1).card + 1 := Nat.add_le_add_right hcard_img 1
      _ = (T.card - 1) - 1 + 1 := by rw [hcard_e1, hcard_et]
      _ < T.card := by omega
  exact ⟨g.comp f, T', hf.comp hgdeg h0T' h1T' hmap hcrit, hcard⟩

private lemma belyi_reduce_to_01 (B : Finset ℚ) :
    ∀ n : ℕ, ∀ (f : ℚ[X]) (T : Finset ℚ),
      T.card ≤ n → IsBelyiOn f B T →
      ∃ f' : ℚ[X], IsBelyiOn f' B {0, 1} := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f T hTn hf
    by_cases hsub : ∀ x ∈ T, x = 0 ∨ x = 1
    · refine ⟨f, hf.1, by simp, by simp, ?_, ?_⟩
      · intro b hb
        rcases hsub _ (hf.2.2.2.1 b hb) with h | h <;> simp [h]
      · intro α hα
        obtain ⟨x, hxT, hxα⟩ := hf.2.2.2.2 α hα
        refine ⟨x, ?_, hxα⟩
        rcases hsub x hxT with rfl | rfl <;> simp
    · push Not at hsub
      obtain ⟨t, htT, ht0, ht1⟩ := hsub
      have hmove : ∃ (f1 : ℚ[X]) (T1 : Finset ℚ) (t1 : ℚ),
          IsBelyiOn f1 B T1 ∧ T1.card = T.card ∧ t1 ∈ T1 ∧ 0 < t1 ∧ t1 < 1 := by
        rcases lt_or_gt_of_ne ht0 with htneg | htpos
        · let T1 : Finset ℚ := T.image (fun x => (-1) * x + 1)
          have h0_1 : (0 : ℚ) ∈ T1 :=
            Finset.mem_image.mpr ⟨1, hf.2.2.1, by norm_num⟩
          have h1_1 : (1 : ℚ) ∈ T1 :=
            Finset.mem_image.mpr ⟨0, hf.2.1, by norm_num⟩
          have hf1 : IsBelyiOn ((C (-1 : ℚ) * X + C 1).comp f) B T1 :=
            hf.affine (by norm_num) h0_1 h1_1
          have hcard1 : T1.card = T.card :=
            Finset.card_image_of_injective T (by intro x y h; linarith)
          set s : ℚ := 1 - t
          have hs_gt1 : 1 < s := by dsimp [s]; linarith
          have hs_mem : s ∈ T1 :=
            Finset.mem_image.mpr ⟨t, htT, by dsimp [s]; ring⟩
          have hs_pos : 0 < s := by linarith
          have hs_ne : s ≠ 0 := hs_pos.ne'
          let T2 : Finset ℚ := T1.image (fun x => s⁻¹ * x + 0)
          have h0_2 : (0 : ℚ) ∈ T2 :=
            Finset.mem_image.mpr ⟨0, h0_1, by simp⟩
          have h1_2 : (1 : ℚ) ∈ T2 :=
            Finset.mem_image.mpr ⟨s, hs_mem, by field_simp [hs_ne]; ring⟩
          have hf2 : IsBelyiOn ((C s⁻¹ * X + C 0).comp ((C (-1 : ℚ) * X + C 1).comp f)) B T2 :=
            hf1.affine (inv_ne_zero hs_ne) h0_2 h1_2
          have hcard2 : T2.card = T1.card :=
            Finset.card_image_of_injective T1 (by
              intro x y h
              have h' : s⁻¹ * x = s⁻¹ * y := by linarith
              exact mul_left_cancel₀ (inv_ne_zero hs_ne) h')
          have ht2_mem : s⁻¹ ∈ T2 :=
            Finset.mem_image.mpr ⟨1, h1_1, by ring⟩
          have ht2_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
          have ht2_lt1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs_gt1
          exact ⟨_, T2, s⁻¹, hf2, hcard2.trans hcard1, ht2_mem, ht2_pos, ht2_lt1⟩
        · rcases lt_or_gt_of_ne ht1 with htlt1 | htgt1
          · exact ⟨f, T, t, hf, rfl, htT, htpos, htlt1⟩
          · have ht_ne : t ≠ 0 := htpos.ne'
            let T2 : Finset ℚ := T.image (fun x => t⁻¹ * x + 0)
            have h0_2 : (0 : ℚ) ∈ T2 :=
              Finset.mem_image.mpr ⟨0, hf.2.1, by simp⟩
            have h1_2 : (1 : ℚ) ∈ T2 :=
              Finset.mem_image.mpr ⟨t, htT, by field_simp [ht_ne]; ring⟩
            have hf2 : IsBelyiOn ((C t⁻¹ * X + C 0).comp f) B T2 :=
              hf.affine (inv_ne_zero ht_ne) h0_2 h1_2
            have hcard2 : T2.card = T.card :=
              Finset.card_image_of_injective T (by
                intro x y h
                have h' : t⁻¹ * x = t⁻¹ * y := by linarith
                exact mul_left_cancel₀ (inv_ne_zero ht_ne) h')
            have ht2_mem : t⁻¹ ∈ T2 :=
              Finset.mem_image.mpr ⟨1, hf.2.2.1, by ring⟩
            have ht2_pos : 0 < t⁻¹ := inv_pos.mpr htpos
            have ht2_lt1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ htgt1
            exact ⟨_, T2, t⁻¹, hf2, hcard2, ht2_mem, ht2_pos, ht2_lt1⟩
      obtain ⟨f1, T1, t1, hf1, hcard1, ht1_mem, ht1_pos, ht1_lt1⟩ := hmove
      obtain ⟨f2, T2, hf2, hcard2⟩ := belyi_bump hf1 ht1_mem ht1_pos ht1_lt1
      have hlt : T2.card < n := by omega
      exact ih T2.card hlt f2 T2 le_rfl hf2

private lemma exists_belyi_poly (B : Finset ℚ) :
    ∃ f : ℚ[X], IsBelyiOn f B {0, 1} := by
  let T0 : Finset ℚ := insert 0 (insert 1 B)
  have hf0 : IsBelyiOn X B T0 := by
    refine ⟨by simp, by simp [T0], by simp [T0], ?_, ?_⟩
    · intro b hb
      simp [T0, hb]
    · intro α hα
      simp [Polynomial.map_X, Polynomial.derivative_X] at hα
  exact belyi_reduce_to_01 B T0.card X T0 le_rfl hf0

private lemma clear_denom (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (c : ℤ), 0 < c ∧ P.map (Int.castRingHom ℚ) = C (c : ℚ) * p := by
  classical
  set c : ℤ := ∏ i ∈ p.support, ((p.coeff i).den : ℤ)
  have hc_pos : 0 < c := Finset.prod_pos fun i _ => Int.natCast_pos.mpr (p.coeff i).den_pos
  let P : ℤ[X] := ∑ i ∈ p.support, Polynomial.monomial i ((c / ((p.coeff i).den : ℤ)) * (p.coeff i).num)
  refine ⟨P, c, hc_pos, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  change ((P.coeff k : ℤ) : ℚ) = (c : ℚ) * p.coeff k
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      have hdvd : ((p.coeff k).den : ℤ) ∣ c := Finset.dvd_prod_of_mem _ hk
      have hden_ne : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).den_pos.ne'
      have hmulZ : (c / ((p.coeff k).den : ℤ)) * ((p.coeff k).den : ℤ) = c := Int.ediv_mul_cancel hdvd
      have hmulQ : ((c / ((p.coeff k).den : ℤ) : ℤ) : ℚ) * ((p.coeff k).den : ℚ) = (c : ℚ) := by
        exact_mod_cast hmulZ
      have hq : ((p.coeff k).num : ℚ) / ((p.coeff k).den : ℚ) = p.coeff k := Rat.num_div_den (p.coeff k)
      push_cast
      conv_rhs => rw [← hq, ← hmulQ]
      field_simp [hden_ne]
    · intro i _ hik
      simp [hik]
    · intro hnot
      exact absurd hk hnot
  · have hzero : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hzero, mul_zero, Finset.sum_eq_zero]
    · simp
    · intro i hi
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      simp [hik]

private lemma derivative_rootMultiplicity_add_one_le {p : QAlg[X]} (hp : p ≠ 0)
    {α : QAlg} (hα : p.eval α = 0) :
    p.derivative.rootMultiplicity α + 1 ≤ p.rootMultiplicity α := by
  set m : ℕ := p.rootMultiplicity α
  have hm_pos : 1 ≤ m := by
    have := (Polynomial.rootMultiplicity_pos hp).mpr hα
    omega
  have hdvd : (X - C α) ^ m ∣ p := Polynomial.pow_rootMultiplicity_dvd p α
  obtain ⟨q, hq⟩ := hdvd
  have hq_eval : q.eval α ≠ 0 := by
    intro hq0
    have hdvd_q : (X - C α) ∣ q := Polynomial.dvd_iff_isRoot.mpr hq0
    have hdvd_succ : (X - C α) ^ (m + 1) ∣ p := by
      rw [hq, pow_succ]
      exact mul_dvd_mul_left _ hdvd_q
    have hnot : ¬ (X - C α) ^ (m + 1) ∣ p :=
      Polynomial.pow_rootMultiplicity_not_dvd hp α
    exact hnot hdvd_succ
  have hder_eq : p.derivative =
      (X - C α) ^ (m - 1) * (C (m : QAlg) * q + (X - C α) * q.derivative) := by
    have hpow : (X - C α) ^ m = (X - C α) ^ (m - 1) * (X - C α) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hlin : (X - C α).derivative = 1 := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, hlin, mul_one, hpow]
    ring
  set r : QAlg[X] := C (m : QAlg) * q + (X - C α) * q.derivative
  have hr_eval : r.eval α ≠ 0 := by
    simp only [r, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hq_eval
  have hr_ne : r ≠ 0 := fun h => hr_eval (by simp [h])
  have hrm_r : r.rootMultiplicity α = 0 :=
    Polynomial.rootMultiplicity_eq_zero hr_eval
  have hpow_ne : ((X - C α) ^ (m - 1) : QAlg[X]) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α)
  have hder_rm : p.derivative.rootMultiplicity α = m - 1 := by
    rw [hder_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne hr_ne),
        Polynomial.rootMultiplicity_X_sub_C_pow, hrm_r, add_zero]
  omega

private lemma belyi_roots_bound {f : ℚ[X]} (hf : IsBelyiOn f ∅ {0, 1}) :
    ∀ [DecidableEq QAlg],
      ((f.map ι).roots.toFinset ∪ ((f.map ι) - 1).roots.toFinset).card ≤ f.natDegree + 1 := by
  intro _
  set fK : QAlg[X] := f.map ι
  have hfK_deg : fK.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective ι_injective f
  have hfK_deg_pos : 1 ≤ fK.natDegree := by rw [hfK_deg]; exact hf.1
  have hfK_ne : fK ≠ 0 := by
    intro h
    have := congrArg Polynomial.natDegree h
    simp at this
    omega
  have hfK1_deg : (fK - 1).natDegree = fK.natDegree := by
    have hlt : (-1 : QAlg[X]).natDegree < fK.natDegree := by simp; omega
    have hsub : fK - 1 = fK + (-1) := sub_eq_add_neg _ _
    rw [hsub, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
  have hfK1_ne : fK - 1 ≠ 0 := by
    intro h
    have := congrArg Polynomial.natDegree h
    simp [hfK1_deg] at this
    omega
  have hlc_ne : fK.derivative.coeff (fK.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hfK_deg_pos]
    have hcast : ((fK.natDegree - 1 : ℕ) : QAlg) + 1 = (fK.natDegree : QAlg) := by
      exact_mod_cast Nat.sub_add_cancel hfK_deg_pos
    rw [hcast]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hfK_ne) (Nat.cast_ne_zero.mpr (by omega))
  have hfK'_deg : fK.derivative.natDegree = fK.natDegree - 1 := by
    apply le_antisymm
    · exact Polynomial.natDegree_derivative_le fK
    · exact Polynomial.le_natDegree_of_ne_zero hlc_ne
  have hfK'_ne : fK.derivative ≠ 0 := fun h => hlc_ne (by simp [h])
  set R0 : Finset QAlg := fK.roots.toFinset
  set R1 : Finset QAlg := (fK - 1).roots.toFinset
  have hdisj : Disjoint R0 R1 := by
    rw [Finset.disjoint_left]
    intro α h0 h1
    have he0 : fK.eval α = 0 := (Polynomial.mem_roots hfK_ne).mp (Multiset.mem_toFinset.mp h0)
    have he1 : (fK - 1).eval α = 0 := (Polynomial.mem_roots hfK1_ne).mp (Multiset.mem_toFinset.mp h1)
    simp [he0] at he1
  have hsum_deg : ∀ p : QAlg[X], p ≠ 0 →
      ∑ α ∈ p.roots.toFinset, p.rootMultiplicity α = p.natDegree := by
    intro p hp
    have h1 : ∑ α ∈ p.roots.toFinset, p.rootMultiplicity α =
        ∑ α ∈ p.roots.toFinset, p.roots.count α :=
      Finset.sum_congr rfl fun α _ => (Polynomial.count_roots p).symm
    rw [h1, Multiset.toFinset_sum_count_eq]
    have hsplit : p.Splits := IsAlgClosed.splits p
    exact (hsplit.natDegree_eq_card_roots).symm
  have hcrit_sub : fK.derivative.roots.toFinset ⊆ R0 ∪ R1 := by
    intro α hα
    have he : fK.derivative.eval α = 0 :=
      (Polynomial.mem_roots hfK'_ne).mp (Multiset.mem_toFinset.mp hα)
    obtain ⟨x, hx, hxα⟩ := hf.2.2.2.2 α he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · apply Finset.mem_union_left
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfK_ne, Polynomial.IsRoot.def]
      simpa using hxα.symm
    · apply Finset.mem_union_right
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfK1_ne, Polynomial.IsRoot.def]
      rw [Polynomial.eval_sub, Polynomial.eval_one]
      have hx1 : fK.eval α = 1 := by simpa [fK] using hxα.symm
      rw [hx1, sub_self]
  have hsum_der : ∑ α ∈ R0 ∪ R1, fK.derivative.rootMultiplicity α = fK.derivative.natDegree := by
    rw [← hsum_deg fK.derivative hfK'_ne]
    symm
    apply Finset.sum_subset hcrit_sub
    intro α _ hnot
    have hne0 : fK.derivative.eval α ≠ 0 := by
      intro h0
      exact hnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfK'_ne).mpr h0))
    exact Polynomial.rootMultiplicity_eq_zero hne0
  have hle0 : ∑ α ∈ R0, (fK.derivative.rootMultiplicity α + 1) ≤
      ∑ α ∈ R0, fK.rootMultiplicity α := by
    apply Finset.sum_le_sum
    intro α hα
    exact derivative_rootMultiplicity_add_one_le hfK_ne
      ((Polynomial.mem_roots hfK_ne).mp (Multiset.mem_toFinset.mp hα))
  have hle1 : ∑ α ∈ R1, (fK.derivative.rootMultiplicity α + 1) ≤
      ∑ α ∈ R1, (fK - 1).rootMultiplicity α := by
    apply Finset.sum_le_sum
    intro α hα
    have hder_eq : (fK - 1).derivative = fK.derivative := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_one]
    rw [← hder_eq]
    exact derivative_rootMultiplicity_add_one_le hfK1_ne
      ((Polynomial.mem_roots hfK1_ne).mp (Multiset.mem_toFinset.mp hα))
  have hineq : (R0 ∪ R1).card + fK.derivative.natDegree ≤ fK.natDegree + (fK - 1).natDegree := by
    have hlhs : (R0 ∪ R1).card + fK.derivative.natDegree =
        (∑ α ∈ R0, (fK.derivative.rootMultiplicity α + 1)) +
        (∑ α ∈ R1, (fK.derivative.rootMultiplicity α + 1)) := by
      rw [← hsum_der, Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj,
          Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      ring
    rw [hlhs, ← hsum_deg fK hfK_ne, ← hsum_deg (fK - 1) hfK1_ne]
    exact Nat.add_le_add hle0 hle1
  omega

private lemma multiset_prod_dvd_pow {α : Type*} [CommMonoidWithZero α] [DecidableEq α]
    (M : Multiset α) (s : α) (h : ∀ p ∈ M, p ∣ s) :
    M.prod ∣ s ^ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (h a (Multiset.mem_cons_self a M))
      (ih fun p hp => h p (Multiset.mem_cons_of_mem hp))

private lemma separable_prod_of_pairwise_coprime {R : Type*} [CommRing R] {ι' : Type*}
    (s : Finset ι') (f : ι' → R[X])
    (hsep : ∀ i ∈ s, (f i).Separable)
    (hcop : Set.Pairwise (s : Set ι') fun i j => IsCoprime (f i) (f j)) :
    (∏ i ∈ s, f i).Separable := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Polynomial.separable_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hsep_a : (f a).Separable := hsep a (Finset.mem_insert_self a s)
    have hsep_s : (∏ i ∈ s, f i).Separable :=
      ih (fun i hi => hsep i (Finset.mem_insert_of_mem hi))
         (hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx))
    have hcop_as : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right fun i hi =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
    exact hsep_a.mul hsep_s hcop_as

end OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro z _hz
  let B : Finset ℚ := Finset.univ.image (fun i : Fin 49 => (z i : ℚ))
  obtain ⟨f, hf⟩ := OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.exists_belyi_poly B
  obtain ⟨F, d, hd_pos, hFmap⟩ := OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.clear_denom f
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hdQ_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
  have hFdeg : F.natDegree = f.natDegree := by
    have h1 : (F.map (Int.castRingHom ℚ)).natDegree = F.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
    rw [← h1, hFmap, Polynomial.natDegree_C_mul hdQ_ne]
  have hf_ne : f ≠ 0 := by
    intro h
    have := congrArg Polynomial.natDegree h
    simp at this
    have := hf.1
    omega
  have hF_ne : F ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hFmap
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hdQ_ne) hf_ne hFmap.symm
  have hFd_ne : F - Polynomial.C d ≠ 0 := by
    intro h
    have hmap : (F - Polynomial.C d).map (Int.castRingHom ℚ) = 0 := by rw [h, Polynomial.map_zero]
    rw [Polynomial.map_sub, hFmap, Polynomial.map_C, Int.coe_castRingHom] at hmap
    have hdeg1 : (Polynomial.C (d : ℚ) * f).natDegree = f.natDegree :=
      Polynomial.natDegree_C_mul hdQ_ne
    have hdeg2 : (Polynomial.C (d : ℚ)).natDegree < (Polynomial.C (d : ℚ) * f).natDegree := by
      rw [Polynomial.natDegree_C, hdeg1]
      exact hf.1
    have hdeg : (Polynomial.C (d : ℚ) * f - Polynomial.C (d : ℚ)).natDegree = f.natDegree := by
      have : Polynomial.C (d : ℚ) * f - Polynomial.C (d : ℚ) =
          Polynomial.C (d : ℚ) * f + (-Polynomial.C (d : ℚ)) := sub_eq_add_neg _ _
      rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hdeg2), hdeg1]
    have h0 := congrArg Polynomial.natDegree hmap
    rw [hdeg, Polynomial.natDegree_zero] at h0
    have := hf.1
    omega
  set G : ℤ[X] := F * (F - Polynomial.C d)
  have hG_ne : G ≠ 0 := mul_ne_zero hF_ne hFd_ne
  set gQ : ℚ[X] := G.map (Int.castRingHom ℚ)
  have hgQ_ne : gQ ≠ 0 := by
    intro h
    exact hG_ne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h))
  set N : Multiset ℚ[X] := UniqueFactorizationMonoid.normalizedFactors gQ
  set sQ : ℚ[X] := ∏ p ∈ N.toFinset, p
  have hsQ_ne : sQ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
  have hsQ_dvd_gQ : sQ ∣ gQ := by
    have hle : N.toFinset.val.map id ≤ N := by simpa using Multiset.dedup_le N
    have h1 : sQ ∣ N.prod := by
      have hs : sQ = (N.toFinset.val.map id).prod := by simp [sQ, Finset.prod_eq_multiset_prod]
      rw [hs]
      exact Multiset.prod_dvd_prod_of_le hle
    exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hgQ_ne).dvd
  set k : ℕ := N.card + 1
  have hgQ_dvd_sQk : gQ ∣ sQ ^ k := by
    have h1 : N.prod ∣ sQ ^ N.card :=
      OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.multiset_prod_dvd_pow
        N sQ (fun p hp => Finset.dvd_prod_of_mem _ (Multiset.mem_toFinset.mpr hp))
    have h2 : sQ ^ N.card ∣ sQ ^ k := pow_dvd_pow sQ (Nat.le_succ _)
    exact (UniqueFactorizationMonoid.prod_normalizedFactors hgQ_ne).symm.dvd.trans (h1.trans h2)
  have hsQ_sep : sQ.Separable := by
    apply OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.separable_prod_of_pairwise_coprime
    · intro p hp
      exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor p
        (Multiset.mem_toFinset.mp hp)).separable
    · intro p hp q hq hpq
      have hirr_p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p
        (Multiset.mem_toFinset.mp hp)
      have hirr_q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q
        (Multiset.mem_toFinset.mp hq)
      have hnp := UniqueFactorizationMonoid.normalize_normalized_factor p
        (Multiset.mem_toFinset.mp hp)
      have hnq := UniqueFactorizationMonoid.normalize_normalized_factor q
        (Multiset.mem_toFinset.mp hq)
      set g := EuclideanDomain.gcd p q
      obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left p q
      obtain ⟨v, hv⟩ := EuclideanDomain.gcd_dvd_right p q
      rcases hirr_p.isUnit_or_isUnit hu with hgu | huu
      · obtain ⟨w, hw⟩ := hgu
        refine ⟨↑w⁻¹ * EuclideanDomain.gcdA p q, ↑w⁻¹ * EuclideanDomain.gcdB p q, ?_⟩
        have hbez : p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q = g :=
          (EuclideanDomain.gcd_eq_gcd_ab p q).symm
        calc ↑w⁻¹ * EuclideanDomain.gcdA p q * p + ↑w⁻¹ * EuclideanDomain.gcdB p q * q
            = ↑w⁻¹ * (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) := by ring
          _ = ↑w⁻¹ * (w : ℚ[X]) := by rw [hbez]; dsimp [g]; rw [← hw]
          _ = 1 := w.inv_mul
      · rcases hirr_q.isUnit_or_isUnit hv with hgu | hvu
        · exact absurd hgu (by
            have hpa : Associated g p := ⟨huu.unit, by rw [hu]; rfl⟩
            exact fun h => hirr_p.not_isUnit (hpa.isUnit_iff.mp h))
        · have hpa : Associated g p := ⟨huu.unit, by rw [hu]; rfl⟩
          have hqa : Associated g q := ⟨hvu.unit, by rw [hv]; rfl⟩
          exact absurd (Associated.eq_of_normalized (hpa.symm.trans hqa) hnp hnq) hpq
  have hsQ_deg_le : sQ.natDegree ≤ F.natDegree + 1 := by
    let ι := OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.ι
    let ι_inj := OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.ι_injective
    have hsK_sep : (sQ.map ι).Separable := hsQ_sep.map
    have hsK_nodup : (sQ.map ι).roots.Nodup := Polynomial.nodup_roots hsK_sep
    have hsK_deg : (sQ.map ι).natDegree = (sQ.map ι).roots.card :=
      (IsAlgClosed.splits (sQ.map ι)).natDegree_eq_card_roots
    have hsub_roots : (sQ.map ι).roots.toFinset ⊆
        (f.map ι).roots.toFinset ∪ ((f.map ι) - 1).roots.toFinset := by
      intro α hα
      have hsK_ne : sQ.map ι ≠ 0 := by
        intro h
        exact hsQ_ne (Polynomial.map_injective ι ι_inj (by simpa using h))
      have heval_s : (sQ.map ι).eval α = 0 :=
        (Polynomial.mem_roots hsK_ne).mp (Multiset.mem_toFinset.mp hα)
      have hdvdK : sQ.map ι ∣ gQ.map ι := Polynomial.map_dvd ι hsQ_dvd_gQ
      have heval_g : (gQ.map ι).eval α = 0 := by
        obtain ⟨u, hu⟩ := hdvdK
        rw [hu, Polynomial.eval_mul, heval_s, zero_mul]
      have hg_eq : gQ.map ι =
          Polynomial.C (ι (d : ℚ)) * Polynomial.C (ι (d : ℚ)) * (f.map ι) * ((f.map ι) - 1) := by
        dsimp [gQ, G]
        rw [Polynomial.map_mul, Polynomial.map_sub, hFmap, Polynomial.map_C]
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Int.coe_castRingHom]
        ring
      rw [hg_eq] at heval_g
      simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at heval_g
      have hdι_ne : ι (d : ℚ) ≠ 0 := fun h => hdQ_ne ((map_eq_zero_iff ι ι_inj).mp h)
      have hfK_ne : f.map ι ≠ 0 := by
        intro h
        exact hf_ne (Polynomial.map_injective ι ι_inj (by simpa using h))
      have hfK1_ne : f.map ι - 1 ≠ 0 := by
        intro h
        have hsub : f.map ι = 1 := sub_eq_zero.mp h
        have hdeg := congrArg Polynomial.natDegree hsub
        rw [Polynomial.natDegree_map_eq_of_injective ι_inj, Polynomial.natDegree_one] at hdeg
        have := hf.1
        omega
      rcases heval_g with ((hd0 | hd0) | hf0) | hf1
      · exact absurd hd0 hdι_ne
      · exact absurd hd0 hdι_ne
      · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfK_ne).mpr hf0))
      · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfK1_ne).mpr hf1))
    have hf_empty : OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.IsBelyiOn f ∅ {0, 1} :=
      ⟨hf.1, hf.2.1, hf.2.2.1, fun _ h => absurd h (Finset.notMem_empty _), hf.2.2.2.2⟩
    have hbound := OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.belyi_roots_bound hf_empty
    calc sQ.natDegree = (sQ.map ι).natDegree := (Polynomial.natDegree_map_eq_of_injective ι_inj sQ).symm
      _ = (sQ.map ι).roots.card := hsK_deg
      _ = (sQ.map ι).roots.toFinset.card := (Multiset.toFinset_card_of_nodup hsK_nodup).symm
      _ ≤ ((f.map ι).roots.toFinset ∪ ((f.map ι) - 1).roots.toFinset).card := Finset.card_le_card hsub_roots
      _ ≤ f.natDegree + 1 := hbound
      _ = F.natDegree + 1 := by rw [hFdeg]
  obtain ⟨hQ, hhQ⟩ := hgQ_dvd_sQk
  obtain ⟨S1, c1, hc1_pos, hS1map⟩ := OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.clear_denom sQ
  obtain ⟨H, c2, hc2_pos, hHmap⟩ := OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.clear_denom hQ
  set S : ℤ[X] := Polynomial.C c2 * S1
  have hSmap : S.map (Int.castRingHom ℚ) = Polynomial.C ((c2 * c1 : ℤ) : ℚ) * sQ := by
    dsimp [S]
    rw [Polynomial.map_mul, Polynomial.map_C, hS1map, ← mul_assoc, ← Polynomial.C_mul]
    simp [Int.cast_mul]
  have hc12_ne : ((c2 * c1 : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero hc2_pos.ne' hc1_pos.ne')
  have hS_ne : S ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hSmap
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc12_ne) hsQ_ne hSmap.symm
  have hSdeg : S.natDegree ≤ F.natDegree + 1 := by
    have h1 : (S.map (Int.castRingHom ℚ)).natDegree = S.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective S
    rw [← h1, hSmap, Polynomial.natDegree_C_mul hc12_ne]
    exact hsQ_deg_le
  have hS_roots : ∀ i, (Polynomial.X - Polynomial.C ((z i : ℕ) : ℤ)) ∣ S := by
    intro i
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have hzi_mem : ((z i : ℕ) : ℚ) ∈ B := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hfeval := hf.2.2.2.1 _ hzi_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfeval
    have hgeval : gQ.eval ((z i : ℕ) : ℚ) = 0 := by
      dsimp [gQ, G]
      rw [Polynomial.map_mul, Polynomial.map_sub, hFmap, Polynomial.map_C]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]
      rcases hfeval with h0 | h1
      · simp [h0]
      · simp [h1]
    have hsk0 : (sQ.eval ((z i : ℕ) : ℚ)) ^ k = 0 := by
      have := congrArg (Polynomial.eval ((z i : ℕ) : ℚ)) hhQ
      simpa [hgeval] using this
    have hs0 : sQ.eval ((z i : ℕ) : ℚ) = 0 := eq_zero_of_pow_eq_zero hsk0
    have hcast : ((S.eval ((z i : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
      have hev : (S.map (Int.castRingHom ℚ)).eval ((z i : ℕ) : ℚ) =
          ((S.eval ((z i : ℕ) : ℤ) : ℤ) : ℚ) := by
        simp
      rw [← hev, hSmap, Polynomial.eval_mul, Polynomial.eval_C, hs0, mul_zero]
    exact_mod_cast hcast
  have hdvd : G ∣ S ^ k := by
    refine ⟨Polynomial.C (c2 ^ (k - 1) * c1 ^ k) * H, ?_⟩
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_pow, hSmap, mul_pow, ← Polynomial.C_pow, hhQ]
    rw [Polynomial.map_mul (p := G)]
    change Polynomial.C (((c2 * c1 : ℤ) : ℚ) ^ k) * (gQ * hQ) =
      gQ * Polynomial.map (Int.castRingHom ℚ) (Polynomial.C (c2 ^ (k - 1) * c1 ^ k) * H)
    rw [Polynomial.map_mul, Polynomial.map_C, hHmap]
    simp only [Int.coe_castRingHom]
    have hc_eq : ((c2 * c1 : ℤ) : ℚ) ^ k =
        ((c2 ^ (k - 1) * c1 ^ k : ℤ) : ℚ) * (c2 : ℚ) := by
      push_cast
      rw [mul_pow]
      have hk : c2 ^ k = c2 ^ (k - 1) * c2 := by
        dsimp [k]
        exact pow_succ c2 N.card
      have hkQ : (c2 : ℚ) ^ k = (c2 : ℚ) ^ (k - 1) * (c2 : ℚ) := by exact_mod_cast hk
      rw [hkQ]
      ring
    rw [hc_eq, Polynomial.C_mul]
    ring
  exact ⟨F, S, d, k, hd_ne, hS_ne, hSdeg, hS_roots, hdvd⟩
