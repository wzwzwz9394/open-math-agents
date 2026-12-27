import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @benfavre

/-! A finite residue sieve and integral bound for the positive discriminant locus. -/

-- Credit: @bigdegenenergy

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped BigOperators Topology

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H1

noncomputable section

private abbrev Primes (Y : ℕ) := {p // p ∈ Nat.primesBelow Y}

private def primeProduct (Y : ℕ) : ℕ := ∏ p ∈ Nat.primesBelow Y, p

private lemma primeProduct_pos (Y : ℕ) : 0 < primeProduct Y := by
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesBelow hp).pos

private abbrev Residue (p : ℕ) :=
  {r : ZMod (p ^ 4) × ZMod (p ^ 6) // r ≠ (0, 0)}

private lemma residue_card (p : ℕ) (hp : p.Prime) :
    Nat.card (Residue p) = p ^ 10 - 1 := by
  classical
  let : NeZero (p ^ 4) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ 6) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_subtype_eq, ← pow_add]

private lemma residue_count (Y : ℕ) :
    ((Nat.card (∀ p : Primes Y, Residue p.1) : ℕ) : ℝ) =
      (primeProduct Y : ℝ) ^ 10 * ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := by
  classical
  let (p : Primes Y) : NeZero (p.1 ^ 4) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primesBelow p.2).ne_zero⟩
  let (p : Primes Y) : NeZero (p.1 ^ 6) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primesBelow p.2).ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod, primeProduct, Nat.cast_prod,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_attach (s := Nat.primesBelow Y), Finset.attach_eq_univ]
  apply Finset.prod_congr rfl
  intro p _
  rw [← Nat.card_eq_fintype_card, residue_card p.1 (Nat.prime_of_mem_primesBelow p.2),
    Nat.cast_sub (Nat.one_le_pow _ _ (Nat.prime_of_mem_primesBelow p.2).pos)]
  push_cast
  have h : (p.1 : ℝ) ^ (10 : ℕ) ≠ 0 := by
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesBelow p.2).ne_zero)
  rw [mul_sub, mul_one, mul_inv_cancel₀ h]

private lemma quotient_residue_inj (Y k a b : ℕ)
    (hq : a / primeProduct Y ^ k = b / primeProduct Y ^ k)
    (hr : ∀ p : Primes Y, (a : ZMod (p.1 ^ k)) = (b : ZMod (p.1 ^ k))) : a = b := by
  have hm : a ≡ b [MOD primeProduct Y ^ k] := by
    apply Nat.modEq_iff_dvd.mpr
    rw [primeProduct, ← Finset.prod_pow, Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq' hpq
      change IsCoprime ((p ^ k : ℕ) : ℤ) ((q ^ k : ℕ) : ℤ)
      rw [Nat.isCoprime_iff_coprime]
      exact (((Nat.coprime_primes (Nat.prime_of_mem_primesBelow hp)
        (Nat.prime_of_mem_primesBelow hq')).mpr hpq).pow_left _).pow_right _
    · intro p hp
      exact Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp (hr ⟨p, hp⟩))
  calc
    a = a % primeProduct Y ^ k + primeProduct Y ^ k * (a / primeProduct Y ^ k) :=
      (Nat.mod_add_div _ _).symm
    _ = b := by rw [show a % primeProduct Y ^ k = b % primeProduct Y ^ k from hm, hq,
      Nat.mod_add_div]

private def slope : ℝ := Real.sqrt (4 / 27)

private def horizontal (d H : ℕ) : ℝ :=
  (H : ℝ) ^ (1 / 3 : ℝ) / ((4 : ℝ) ^ (1 / 3 : ℝ) * (d : ℝ) ^ 4)

private def rows (X : ℝ) := ⌊X⌋₊ + 1

private def columns (i : ℕ) := ⌊slope * (1 + (i : ℝ)) ^ (3 / 2 : ℝ)⌋₊ + 1

private lemma coarse_row (d H a : ℕ) (hd : 0 < d) (ha : 4 * a ^ 3 ≤ H) :
    a / d ^ 4 < rows (horizontal d H) := by
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  have ha' : (4 : ℝ) * (a : ℝ) ^ 3 ≤ H := by exact_mod_cast ha
  have hroot := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 4 * (a : ℝ) ^ 3)
    ha' (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ a) 3] at hroot
  norm_num at hroot
  rw [horizontal, le_div_iff₀ (by positivity)]
  have hq : ((a / d ^ 4 : ℕ) : ℝ) * (d : ℝ) ^ 4 ≤ a := by
    exact_mod_cast Nat.div_mul_le_self a (d ^ 4)
  calc
    _ = (4 : ℝ) ^ (1 / 3 : ℝ) * (((a / d ^ 4 : ℕ) : ℝ) * (d : ℝ) ^ 4) := by ring
    _ ≤ (4 : ℝ) ^ (1 / 3 : ℝ) * a := by gcongr
    _ ≤ _ := hroot

private lemma coarse_column (d a b : ℕ) (hd : 0 < d) (hab : 27 * b ^ 2 ≤ 4 * a ^ 3) :
    b / d ^ 6 < columns (a / d ^ 4) := by
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : a < d ^ 4 * (a / d ^ 4 + 1) := by
    calc
      a = a % d ^ 4 + d ^ 4 * (a / d ^ 4) := (Nat.mod_add_div _ _).symm
      _ < d ^ 4 + d ^ 4 * (a / d ^ 4) :=
        Nat.add_lt_add_right (Nat.mod_lt _ (pow_pos hd _)) _
      _ = _ := by ring
  have ha' : (a : ℝ) ≤ (d : ℝ) ^ 4 * (1 + ((a / d ^ 4 : ℕ) : ℝ)) := by
    rw [add_comm]
    exact_mod_cast ha.le
  have hb' : ((b / d ^ 6 : ℕ) : ℝ) * (d : ℝ) ^ 6 ≤ b := by
    exact_mod_cast Nat.div_mul_le_self b (d ^ 6)
  have hscale : (27 : ℝ) * (b : ℝ) ^ 2 ≤ 4 * (a : ℝ) ^ 3 := by exact_mod_cast hab
  have hpow : ((1 + ((a / d ^ 4 : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) =
      (1 + ((a / d ^ 4 : ℕ) : ℝ)) ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hs : slope ^ 2 = 4 / 27 := Real.sq_sqrt (by norm_num)
  have hcompare : (27 : ℝ) * (((b / d ^ 6 : ℕ) : ℝ) * (d : ℝ) ^ 6) ^ 2 ≤
      4 * ((d : ℝ) ^ 4 * (1 + ((a / d ^ 4 : ℕ) : ℝ))) ^ 3 := by
    calc
      _ ≤ 27 * (b : ℝ) ^ 2 := by gcongr
      _ ≤ 4 * (a : ℝ) ^ 3 := hscale
      _ ≤ _ := by gcongr
  simp only [mul_pow, ← pow_mul] at hcompare
  norm_num at hcompare
  have hcancel : (27 : ℝ) * ((b / d ^ 6 : ℕ) : ℝ) ^ 2 ≤
      4 * (1 + ((a / d ^ 4 : ℕ) : ℝ)) ^ 3 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hd' 12)).mp
    nlinarith only [hcompare]
  have hsq : ((b / d ^ 6 : ℕ) : ℝ) ^ 2 ≤
      (slope * (1 + ((a / d ^ 4 : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, hs, hpow]
    linarith
  exact (sq_le_sq₀ (by positivity) (by dsimp [slope]; positivity)).mp hsq

private lemma grid_bound (X : ℝ) (hX : 0 ≤ X) :
    (∑ i ∈ Finset.range (rows X), (columns i : ℝ)) ≤
      slope * (2 / 5 : ℝ) * (X + 2) ^ (5 / 2 : ℝ) + (X + 1) := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ (3 / 2 : ℝ))
      (Set.Icc 1 (1 + (rows X : ℝ))) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow (by linarith [ha.1]) hab (by norm_num)
  have hsum := hmono.sum_le_integral
  rw [integral_rpow (Or.inl (by norm_num))] at hsum
  norm_num at hsum
  have hrow : (rows X : ℝ) ≤ X + 1 := by
    simpa [rows] using add_le_add_right (Nat.floor_le hX) (1 : ℝ)
  have hpow : (1 + (rows X : ℝ)) ^ (5 / 2 : ℝ) ≤ (X + 2) ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hs : 0 ≤ slope := Real.sqrt_nonneg _
  calc
    _ ≤ ∑ i ∈ Finset.range (rows X), (slope * (1 + (i : ℝ)) ^ (3 / 2 : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [columns] using add_le_add_right
        (Nat.floor_le (show 0 ≤ slope * (1 + (i : ℝ)) ^ (3 / 2 : ℝ) by positivity)) (1 : ℝ)
    _ = slope * (∑ i ∈ Finset.range (rows X), (1 + (i : ℝ)) ^ (3 / 2 : ℝ)) +
        (rows X : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsum hs,
      mul_le_mul_of_nonneg_left hpow (show 0 ≤ slope * (2 / 5 : ℝ) by positivity)]


private def locus (H : ℕ) : Set RatEllipticCurve :=
  {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}

private lemma a_negative {H : ℕ} (E : locus H) : E.1.A < 0 := by
  by_contra! h
  have hd := E.2.2.2.2
  have hA : 0 ≤ E.1.A ^ 3 := pow_nonneg h _
  nlinarith [sq_nonneg E.1.B]

private lemma abs_discr {H : ℕ} (E : locus H) :
    27 * E.1.B.natAbs ^ 2 ≤ 4 * E.1.A.natAbs ^ 3 := by
  have hd := E.2.2.2.2
  apply (Nat.cast_le (α := ℤ)).mp
  push_cast
  rw [sq_abs, abs_of_neg (a_negative E)]
  nlinarith

private noncomputable def curveResidues {H : ℕ} (E : locus H) (Y : ℕ) :
    ∀ p : Primes Y, Residue p.1 := fun p =>
  ⟨((E.1.A.natAbs : ZMod (p.1 ^ 4)), (E.1.B.natAbs : ZMod (p.1 ^ 6))), by
    intro h
    have hA := (ZMod.natCast_eq_zero_iff _ _).mp (congrArg Prod.fst h)
    have hB := (ZMod.natCast_eq_zero_iff _ _).mp (congrArg Prod.snd h)
    apply E.1.reduced p.1 (Nat.prime_of_mem_primesBelow p.2)
    exact ⟨by exact_mod_cast Int.natCast_dvd.mpr hA, by exact_mod_cast Int.natCast_dvd.mpr hB⟩⟩

private abbrev Grid (X : ℝ) := Σ i : Fin (rows X), Fin (columns i.1)

private noncomputable def curveGrid {H : ℕ} (E : locus H) (Y : ℕ) :
    Grid (horizontal (primeProduct Y) H) :=
  ⟨⟨E.1.A.natAbs / primeProduct Y ^ 4, coarse_row _ _ _ (primeProduct_pos Y)
    ((le_max_left _ _).trans E.2.1)⟩,
    ⟨E.1.B.natAbs / primeProduct Y ^ 6, coarse_column _ _ _ (primeProduct_pos Y) (abs_discr E)⟩⟩

private noncomputable def encode (H Y : ℕ) :
    locus H → Bool × Grid (horizontal (primeProduct Y) H) × (∀ p : Primes Y, Residue p.1) :=
  fun E => (decide (0 ≤ E.1.B), curveGrid E Y, curveResidues E Y)

private lemma encode_inj (H Y : ℕ) : Function.Injective (encode H Y) := by
  intro E F h
  have hg : curveGrid E Y = curveGrid F Y := congrArg (fun x => x.2.1) h
  have ha := congrArg (fun x : Grid (horizontal (primeProduct Y) H) => x.1.val) hg
  have hb := congrArg (fun x : Grid (horizontal (primeProduct Y) H) => x.2.val) hg
  have hr : curveResidues E Y = curveResidues F Y := congrArg (fun x => x.2.2) h
  have ha' : E.1.A.natAbs = F.1.A.natAbs := quotient_residue_inj Y 4 _ _ ha fun p =>
    congrArg (fun f : ∀ p : Primes Y, Residue p.1 => (f p).val.1) hr
  have hb' : E.1.B.natAbs = F.1.B.natAbs := quotient_residue_inj Y 6 _ _ hb fun p =>
    congrArg (fun f : ∀ p : Primes Y, Residue p.1 => (f p).val.2) hr
  have hs : decide (0 ≤ E.1.B) = decide (0 ≤ F.1.B) := congrArg Prod.fst h
  have hA : E.1.A = F.1.A := by
    have hh := congrArg (fun n : ℕ => (n : ℤ)) ha'
    simpa [Int.natCast_natAbs, abs_of_neg (a_negative E), abs_of_neg (a_negative F)] using hh
  have hB : E.1.B = F.1.B := by
    have hh := congrArg (fun n : ℕ => (n : ℤ)) hb'
    simp only [Int.natCast_natAbs] at hh
    by_cases hE : 0 ≤ E.1.B
    · have hF : 0 ≤ F.1.B := by simpa [hE] using hs.symm
      simpa [abs_of_nonneg hE, abs_of_nonneg hF] using hh
    · have hF : F.1.B < 0 := by simpa [hE] using hs.symm
      simpa [abs_of_neg (lt_of_not_ge hE), abs_of_neg hF] using hh
  apply Subtype.ext
  revert hA hB
  generalize E.1 = e
  generalize F.1 = f
  cases e
  cases f
  intro hA hB
  simp_all

private lemma locus_bound (H Y : ℕ) :
    (locus H).ncard ≤ 2 *
      (∑ i ∈ Finset.range (rows (horizontal (primeProduct Y) H)), columns i) *
      Nat.card (∀ p : Primes Y, Residue p.1) := by
  let X := horizontal (primeProduct Y) H
  let (p : Primes Y) : NeZero (p.1 ^ 4) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primesBelow p.2).ne_zero⟩
  let (p : Primes Y) : NeZero (p.1 ^ 6) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primesBelow p.2).ne_zero⟩
  classical
  have hg : Nat.card (Grid X) = ∑ i ∈ Finset.range (rows X), columns i := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
    simp
  change (locus H).ncard ≤ 2 * (∑ i ∈ Finset.range (rows X), columns i) * _
  have h : Nat.card (locus H) ≤ Nat.card (Bool × Grid X × (∀ p : Primes Y, Residue p.1)) :=
    Nat.card_le_card_of_injective (encode H Y) (encode_inj H Y)
  simpa only [Nat.card_coe_set_eq, Nat.card_prod, hg, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_assoc] using h

private lemma horizontal_tendsto (d : ℕ) (hd : 0 < d) :
    Tendsto (horizontal d) atTop atTop := by
  let c : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ) * (d : ℝ) ^ 4
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun H : ℕ => (H : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp tendsto_natCast_atTop_atTop
  change Tendsto (fun H : ℕ => (H : ℝ) ^ (1 / 3 : ℝ) / c) atTop atTop
  simpa only [div_eq_mul_inv, mul_comm] using ht.const_mul_atTop (inv_pos.mpr hc)


private def leading : ℝ := slope * (2 / 5 : ℝ)

private lemma leading_pos : 0 < leading := by
  unfold leading slope
  positivity

private lemma grid_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      leading * (X + 2) ^ (5 / 2 : ℝ) + (X + 1) ≤
        (1 + ε) * leading * X ^ (5 / 2 : ℝ) := by
  let f : ℝ → ℝ := fun t => leading * (1 + 2 * t) ^ (5 / 2 : ℝ) +
    t ^ (3 / 2 : ℝ) + t ^ (5 / 2 : ℝ)
  have hcont : Continuous f := by unfold f; fun_prop (disch := norm_num)
  have hlim : Tendsto (fun x : ℝ => f x⁻¹) atTop (𝓝 leading) := by
    have h0 : f 0 = leading := by norm_num [f, Real.zero_rpow]
    rw [← h0]
    exact (hcont.continuousAt (x := 0)).tendsto.comp tendsto_inv_atTop_zero
  have hlt : leading < (1 + ε) * leading := by nlinarith [leading_pos]
  filter_upwards [hlim.eventually (Iio_mem_nhds hlt), eventually_ge_atTop (1 : ℝ)] with X hX h1
  have hp : 0 < X := by linarith
  have hx : X ≠ 0 := hp.ne'
  have hshift : (1 + 2 * X⁻¹) * X = X + 2 := by field_simp
  have hterm : X⁻¹ ^ (3 / 2 : ℝ) * X ^ (5 / 2 : ℝ) = X := by
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hp]
    norm_num
  have hconst : X⁻¹ ^ (5 / 2 : ℝ) * X ^ (5 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hp]
    norm_num
  have hnormal : f X⁻¹ * X ^ (5 / 2 : ℝ) =
      leading * (X + 2) ^ (5 / 2 : ℝ) + (X + 1) := by
    unfold f
    rw [← hshift, Real.mul_rpow (by positivity) hp.le]
    linear_combination hterm + hconst
  rw [← hnormal]
  exact mul_le_mul_of_nonneg_right (Set.mem_Iio.mp hX).le (by positivity)

private lemma volume_identity (d H : ℕ) (hd : 0 < d) :
    2 * leading * (d : ℝ) ^ 10 * (horizontal d H) ^ (5 / 2 : ℝ) =
      (1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) *
        (H : ℝ) ^ (5 / 6 : ℝ) := by
  have hs : slope = 2 * (3 : ℝ) ^ (-3 / 2 : ℝ) := by
    unfold slope
    rw [Real.sqrt_eq_rpow, Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 27),
      show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num) 3,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num) 2]
    norm_num
  have hfour : ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ (5 / 2 : ℝ) = (2 : ℝ) ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num) 2]
    norm_num
  unfold horizontal leading
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ H), hfour,
    ← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ d) 4, hs]
  have hd0 : (d : ℝ) ^ (10 : ℕ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (5 / 3 : ℝ) ≠ 0 := by positivity
  have he : (2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (5 / 3 : ℝ) = 8 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hcoef : (8 : ℝ) / (2 : ℝ) ^ (5 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) :=
    (div_eq_iff h2).mpr he.symm
  norm_num only [Nat.cast_ofNat]
  calc
    _ = (1 / 5 : ℝ) * (8 / (2 : ℝ) ^ (5 / 3 : ℝ)) *
        (3 : ℝ) ^ (-3 / 2 : ℝ) * (H : ℝ) ^ (5 / 6 : ℝ) := by
      field_simp <;> norm_num <;> ac_rfl
    _ = _ := by rw [hcoef]; ring


private theorem count_locus (Y : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      ((locus H).ncard : ℝ) ≤
        (1 + ε) * (1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) *
          ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) * (H : ℝ) ^ (5 / 6 : ℝ) := by
  let d := primeProduct Y
  have hd : 0 < d := primeProduct_pos Y
  filter_upwards [(horizontal_tendsto d hd).eventually (grid_eventually ε hε)] with H hH
  let X := horizontal d H
  have hX : 0 ≤ X := by unfold X horizontal; positivity
  let C : ℝ := (Nat.card (∀ p : Primes Y, Residue p.1) : ℕ)
  have hC : 0 ≤ C := by unfold C; positivity
  have hcount : ((locus H).ncard : ℝ) ≤
      2 * (∑ i ∈ Finset.range (rows X), (columns i : ℝ)) * C := by
    unfold C X d
    exact_mod_cast locus_bound H Y
  calc
    _ ≤ 2 * (leading * (X + 2) ^ (5 / 2 : ℝ) + (X + 1)) * C := by
      exact hcount.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (grid_bound X hX) (by norm_num)) hC)
    _ ≤ 2 * ((1 + ε) * leading * X ^ (5 / 2 : ℝ)) * C := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num)) hC
    _ = _ := by
      rw [show C = (d : ℝ) ^ 10 *
        ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) from residue_count Y]
      calc
        _ = (1 + ε) * (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) *
          (2 * leading * (d : ℝ) ^ 10 * X ^ (5 / 2 : ℝ)) := by ring
        _ = _ := by rw [volume_identity d H hd]; ring

end

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H1

open OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H1 in
theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1.H1 := by
  exact count_locus
