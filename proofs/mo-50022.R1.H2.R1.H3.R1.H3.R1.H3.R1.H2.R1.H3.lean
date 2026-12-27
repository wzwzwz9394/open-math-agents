import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib
 
-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial

namespace OMA.PrefixCertificate

private noncomputable def p (a : List ℤ) (w : ℂ) : ℂ :=
  (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) w

private def q (t : List ℕ) (w : ℂ) : ℂ :=
  1 - (t.map (fun i => w ^ i)).sum

private theorem cont_p (a : List ℤ) : Continuous (p a) := by
  exact (polynomialOfCoefficients a).continuous_eval₂ (Int.castRingHom ℂ)

private theorem cont_q (t : List ℕ) : Continuous (q t) := by
  unfold q
  apply continuous_const.sub
  induction t with
  | nil => exact continuous_const
  | cons i t ih => exact (continuous_id.pow i).add ih

private theorem near_root (a : List ℤ) (w : ℂ) (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1)
    (h : ‖p a w‖ < ε ^ a.length) : ∃ z : ℂ, p a z = 0 ∧ ‖w - z‖ < ε := by
  let g := polynomialOfCoefficients a
  let f := g.map (Int.castRingHom ℂ)
  have ev (z : ℂ) : f.eval z = p a z := eval_map _ _
  by_cases hf : f = 0
  · refine ⟨w, ?_, by simpa using he⟩
    rw [← ev, hf, eval_zero]
  by_contra! hn
  have hs := IsAlgClosed.splits f
  have hprod := Multiset.prod_map_le_prod_map₀ (s := f.roots) (fun _ => ε)
    (fun z => ‖w - z‖) (fun _ _ => he.le)
    (fun z hz => hn z (ev z ▸ (mem_roots hf).mp hz))
  simp only [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots] at hprod
  have hdeg : f.natDegree ≤ a.length := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_map, OMA.R_mo_50022_R1_H2_R1.coeff_list, List.getD_eq_default _ _ hn.le]
    simp
  have hgl : g.leadingCoeff ≠ 0 := by
    intro hl
    exact hf (by simp [f, leadingCoeff_eq_zero.mp hl])
  have hlead : 1 ≤ ‖f.leadingCoeff‖ := by
    rw [show f.leadingCoeff = (g.leadingCoeff : ℂ) by
      exact leadingCoeff_map_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℂ)) g, Complex.norm_intCast,
      ← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |g.leadingCoeff| by
      have hp := abs_pos.mpr hgl
      omega)
  rw [← ev, hs.eval_eq_prod_roots w, norm_mul] at h
  have hnprod : ‖(f.roots.map (fun x => w - x)).prod‖ =
      (f.roots.map (fun x => ‖w - x‖)).prod := by
    change (NormedField.toMulRingNorm ℂ) (f.roots.map (fun x => w - x)).prod =
      (f.roots.map (fun x => (NormedField.toMulRingNorm ℂ) (w - x))).prod
    exact (f.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun x : ℂ => w - x)).symm
  rw [hnprod] at h
  exact (not_lt_of_ge ((pow_le_pow_of_le_one he.le he1 hdeg).trans
    (hprod.trans (le_mul_of_one_le_left (by
      rw [← hnprod]
      positivity) hlead)))) h

private theorem norm_pow_sub_le {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ‖u ^ n - v ^ n‖ ≤ n * ‖u - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show u ^ n * u - v ^ n * v =
      (u ^ n - v ^ n) * u + v ^ n * (u - v) by ring]
    calc
      _ ≤ ‖(u ^ n - v ^ n) * u‖ + ‖v ^ n * (u - v)‖ := norm_add_le _ _
      _ = ‖u ^ n - v ^ n‖ * ‖u‖ + ‖v‖ ^ n * ‖u - v‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ (n : ℝ) * ‖u - v‖ + 1 * ‖u - v‖ := by
        exact add_le_add
          ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans (by simpa using ih))
          (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hv) (norm_nonneg _))
      _ = _ := by push_cast; ring

private theorem q_diff (t : List ℕ) {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖q t u - q t v‖ ≤ t.sum * ‖u - v‖ := by
  induction t with
  | nil => simp [q]
  | cons i t ih =>
    have he : q (i :: t) u - q (i :: t) v =
        (q t u - q t v) - (u ^ i - v ^ i) := by simp [q]; ring
    rw [he]
    calc
      _ ≤ ‖q t u - q t v‖ + ‖u ^ i - v ^ i‖ := norm_sub_le _ _
      _ ≤ (t.sum : ℝ) * ‖u - v‖ + (i : ℝ) * ‖u - v‖ :=
        add_le_add ih (norm_pow_sub_le hu hv i)
      _ = _ := by simp only [List.sum_cons, Nat.cast_add]; ring

private def center (x y : ℚ) : ℂ := ⟨x, y⟩

private theorem dense_center : DenseRange (fun xy : ℚ × ℚ => center xy.1 xy.2) := by
  have hd : DenseRange (fun r : ℚ => (r : ℝ)) :=
    dense_of_exists_between fun _ _ h => Set.exists_range_iff.2 (exists_rat_btwn h)
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp (hd.prodMap hd)
    Complex.equivRealProdCLM.symm.continuous

private def cert (a : List ℤ) (k : ℕ) (t : List ℕ) (x y δ b T : ℚ) : Prop :=
  let w := center x y
  0 < δ ∧ 0 < b ∧ T < 1 ∧
    ‖w‖ + (δ : ℝ) < (T : ℝ) ∧
    ‖p a w‖ < (δ : ℝ) ^ a.length ∧
    (b : ℝ) + (t.sum : ℝ) * (δ : ℝ) < ‖q t w‖ ∧
    (T : ℝ) ^ (k + 1) < (b : ℝ) * (1 - (T : ℝ))

private theorem norm_cert_sound {a : List ℤ} {k : ℕ} {t : List ℕ} {w : ℂ} {δ b T : ℝ}
    (h : 0 < δ ∧ 0 < b ∧ T < 1 ∧ ‖w‖ + δ < T ∧
      ‖p a w‖ < δ ^ a.length ∧ b + t.sum * δ < ‖q t w‖ ∧
      T ^ (k + 1) < b * (1 - T)) :
    ∃ z : ℂ, p a z = 0 ∧ ‖z‖ < 1 ∧ ‖z‖ ^ (k + 1) < ‖q t z‖ * (1 - ‖z‖) := by
  rcases h with ⟨hd, hb, ht, hn, hp, hq, hf⟩
  have hd' := hd
  have hb' := hb
  have ht' := ht
  have hnn := norm_nonneg (w)
  obtain ⟨z, hz, hzdist⟩ := near_root a (w) δ hd' (by linarith) hp
  have hdif' : ‖z - w‖ < (δ : ℝ) := by rwa [norm_sub_rev]
  have hzT : ‖z‖ < (T : ℝ) := by
    have hle := norm_add_le (z - w) (w)
    rw [sub_add_cancel] at hle
    linarith
  have hdif := q_diff t (u := w) (v := z) (by linarith) (hzT.trans ht').le
  have hle := norm_add_le (q t (w) - q t z) (q t z)
  rw [sub_add_cancel] at hle
  have hbq : (b : ℝ) < ‖q t z‖ := by
    have hm := mul_le_mul_of_nonneg_left hzdist.le (Nat.cast_nonneg (α := ℝ) t.sum)
    linarith
  refine ⟨z, hz, hzT.trans ht', ?_⟩
  calc
    _ ≤ (T : ℝ) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hzT.le _
    _ < (b : ℝ) * (1 - (T : ℝ)) := hf
    _ ≤ _ := mul_le_mul hbq.le (by linarith) (by linarith) (norm_nonneg _)

private theorem cert_complete {a : List ℤ} {k : ℕ} {t : List ℕ} {z : ℂ}
    (hz : p a z = 0) (ht : ‖z‖ < 1)
    (hf : ‖z‖ ^ (k + 1) < ‖q t z‖ * (1 - ‖z‖)) :
    ∃ x y δ b T : ℚ, cert a k t x y δ b T := by
  have hr : 0 < 1 - ‖z‖ := sub_pos.mpr ht
  obtain ⟨b, hb, hbq⟩ := exists_rat_btwn ((div_lt_iff₀ hr).2 hf)
  have hb' : (0 : ℝ) < b := (by positivity : 0 ≤ ‖z‖ ^ (k + 1) / (1 - ‖z‖)).trans_lt hb
  have hs : IsOpen {s : ℝ | s < 1 ∧ s ^ (k + 1) < (b : ℝ) * (1 - s)} :=
    (isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt (continuous_id.pow _) (continuous_const.mul (continuous_const.sub continuous_id)))
  have hzs : ‖z‖ ∈ {s : ℝ | s < 1 ∧ s ^ (k + 1) < (b : ℝ) * (1 - s)} :=
    ⟨ht, (div_lt_iff₀ hr).1 hb⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hs _ hzs
  obtain ⟨T, hT, hTη⟩ := exists_rat_btwn (show ‖z‖ < ‖z‖ + η by linarith)
  have hTT := hball (show (T : ℝ) ∈ Metric.ball ‖z‖ η by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hT)]
    linarith)
  rcases hTT with ⟨hT1, hTb⟩
  let δmax := min ((T : ℝ) - ‖z‖) ((‖q t z‖ - (b : ℝ)) / (t.sum + 1))
  have hδmax : 0 < δmax := lt_min (sub_pos.mpr hT) (div_pos (sub_pos.mpr hbq) (by positivity))
  obtain ⟨δ, hδ, hδmax'⟩ := exists_rat_btwn hδmax
  have hδ₁ : ‖z‖ + (δ : ℝ) < T := by
    have hh := hδmax'.trans_le (min_le_left _ _)
    linarith
  have hδ₂ : (b : ℝ) + (t.sum : ℝ) * (δ : ℝ) < ‖q t z‖ := by
    have hh := hδmax'.trans_le (min_le_right _ _)
    have hm := (lt_div_iff₀ (by positivity : 0 < (t.sum : ℝ) + 1)).1 hh
    nlinarith
  let s : Set ℂ := {w | ‖w‖ + (δ : ℝ) < (T : ℝ)} ∩
    {w | ‖p a w‖ < (δ : ℝ) ^ a.length} ∩
    {w | (b : ℝ) + (t.sum : ℝ) * (δ : ℝ) < ‖q t w‖}
  have hopen : IsOpen s := ((isOpen_lt (continuous_norm.add continuous_const) continuous_const).inter
    (isOpen_lt (cont_p a).norm continuous_const)).inter (isOpen_lt continuous_const (cont_q t).norm)
  have hzs : z ∈ s := ⟨⟨hδ₁, by simp [hz, pow_pos hδ]⟩, hδ₂⟩
  obtain ⟨⟨x, y⟩, hx⟩ := dense_center.exists_mem_open hopen ⟨z, hzs⟩
  rcases hx with ⟨⟨hxn, hxp⟩, hxq⟩
  exact ⟨x, y, δ, b, T, by exact_mod_cast hδ, by exact_mod_cast hb',
    by exact_mod_cast hT1, hxn, hxp, hxq, hTb⟩
open Encodable Primrec OMA.R_mo_50022_R1_H2_R1

private abbrev Frac := ℤ × ℕ
private abbrev Gauss := Frac × Frac

private noncomputable def val (a : Frac) : ℝ := (a.1 : ℝ) / ((a.2 + 1 : ℕ) : ℝ)
private def rep (a : ℚ) : Frac := (a.num, a.den - 1)

private theorem val_rep (r : ℚ) : val (rep r) = (r : ℝ) := by
  rw [Rat.cast_def]
  have h : r.den - 1 + 1 = r.den := by have := r.den_pos; omega
  simp [val, rep, h]

private def fracInt (z : ℤ) : Frac := (z, 0)
private def fracAdd (a b : Frac) : Frac :=
  (a.1 * Int.ofNat (b.2 + 1) + b.1 * Int.ofNat (a.2 + 1), (a.2 + 1) * (b.2 + 1) - 1)
private def fracMul (a b : Frac) : Frac :=
  (a.1 * b.1, (a.2 + 1) * (b.2 + 1) - 1)
private def fracNeg (a : Frac) : Frac := (-1 * a.1, a.2)
private def fracSub (a b : Frac) : Frac := fracAdd a (fracNeg b)
private def fracPow (a : Frac) (n : ℕ) : Frac :=
  n.rec (fracInt 1) (fun _ acc => fracMul acc a)

private theorem denom (a b : ℕ) : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))

private theorem val_int (z : ℤ) : val (fracInt z) = (z : ℝ) := by simp [val, fracInt]

private theorem val_add (a b : Frac) : val (fracAdd a b) = val a + val b := by
  simp only [val, fracAdd, denom, Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
  field_simp

private theorem val_mul (a b : Frac) : val (fracMul a b) = val a * val b := by
  simp only [val, fracMul, denom, Int.cast_mul, Nat.cast_mul]
  ring

private theorem val_neg (a : Frac) : val (fracNeg a) = -val a := by simp [val, fracNeg, neg_div]

private theorem val_sub (a b : Frac) : val (fracSub a b) = val a - val b := by
  simp [fracSub, val_add, val_neg, sub_eq_add_neg]

private theorem val_pow (a : Frac) (n : ℕ) : val (fracPow a n) = val a ^ n := by
  induction n with
  | zero => simp [fracPow, val_int]
  | succ n ih => change val (fracMul (fracPow a n) a) = _; rw [val_mul, ih, pow_succ]

private theorem encode_nat (n : ℕ) : encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  change Equiv.natSumNatEquivNat (Sum.inl n) = _
  simp

private theorem encode_neg (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  change Equiv.natSumNatEquivNat (Sum.inr n) = _
  simp

private theorem pc_nat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp ((nat_mul.comp (Primrec.const 2) Primrec.id).of_eq
    (fun n => (encode_nat n).symm))

private theorem pc_neg : PrimrecPred (fun i : ℤ => i < 0) := by
  refine (Primrec.eq.comp (nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1)).of_eq ?_
  intro i
  cases i with
  | ofNat n => rw [encode_nat]; change (2 * n) % 2 = 1 ↔ (n : ℤ) < 0; omega
  | negSucc n => rw [encode_neg]; omega

private theorem pc_int : Primrec fracInt := Primrec.id.pair (Primrec.const 0)
private theorem pc_denom : Primrec₂ (fun a b : Frac => (a.2 + 1) * (b.2 + 1) - 1) :=
  Primrec.pred.comp (nat_mul.comp (Primrec.succ.comp (snd.comp fst)) (Primrec.succ.comp (snd.comp snd)))

private theorem pc_add : Primrec₂ fracAdd := by
  have ha := pc_nat.comp (Primrec.succ.comp (snd : Primrec (Prod.snd : Frac → ℕ)))
  exact (primrec_int_add.comp
    (primrec_int_mul.comp (fst.comp fst) (ha.comp snd))
    (primrec_int_mul.comp (fst.comp snd) (ha.comp fst))).pair pc_denom

private theorem pc_mul : Primrec₂ fracMul :=
  (primrec_int_mul.comp (fst.comp fst) (fst.comp snd)).pair pc_denom

private theorem pc_fneg : Primrec fracNeg :=
  (primrec_int_mul.comp (Primrec.const (-1)) fst).pair snd

private theorem pc_sub : Primrec₂ fracSub := pc_add.comp fst (pc_fneg.comp snd)

private theorem pc_pow : Primrec₂ fracPow := by
  have hstep : Primrec₂ (fun (a : Frac) (s : ℕ × Frac) => fracMul s.2 a) :=
    (pc_mul.comp (snd.comp snd) fst).to₂
  exact Primrec.nat_rec (Primrec.const (fracInt 1)) hstep

private theorem pc_lt : PrimrecRel (fun a b : Frac => val a < val b) := by
  have h := pc_neg.comp (fst.comp pc_sub)
  refine h.of_eq fun ⟨a, b⟩ => ?_
  calc
    (fracSub a b).1 < 0 ↔ val (fracSub a b) < 0 := by
      rw [val, div_lt_iff₀ (by positivity)]
      simp
    _ ↔ val a < val b := by rw [val_sub, sub_neg]

private noncomputable def zval (a : Gauss) : ℂ := ⟨val a.1, val a.2⟩
private def zint (i : ℤ) : Gauss := (fracInt i, fracInt 0)
private def zadd (a b : Gauss) : Gauss := (fracAdd a.1 b.1, fracAdd a.2 b.2)
private def zmul (a b : Gauss) : Gauss :=
  (fracSub (fracMul a.1 b.1) (fracMul a.2 b.2), fracAdd (fracMul a.1 b.2) (fracMul a.2 b.1))
private def zsub (a b : Gauss) : Gauss := (fracSub a.1 b.1, fracSub a.2 b.2)
private def zpow (z : Gauss) (n : ℕ) : Gauss := n.rec (zint 1) (fun _ acc => zmul acc z)
private def zsq (z : Gauss) : Frac := fracAdd (fracMul z.1 z.1) (fracMul z.2 z.2)

private theorem zval_int (i : ℤ) : zval (zint i) = i := by
  apply Complex.ext <;> simp [zval, zint, val_int]
private theorem zval_add (a b : Gauss) : zval (zadd a b) = zval a + zval b := by
  apply Complex.ext <;> simp [zval, zadd, val_add]
private theorem zval_mul (a b : Gauss) : zval (zmul a b) = zval a * zval b := by
  apply Complex.ext <;> simp [zval, zmul, val_mul, val_sub, val_add, Complex.mul_re, Complex.mul_im]
private theorem zval_sub (a b : Gauss) : zval (zsub a b) = zval a - zval b := by
  apply Complex.ext <;> simp [zval, zsub, val_sub]
private theorem zval_pow (z : Gauss) (n : ℕ) : zval (zpow z n) = zval z ^ n := by
  induction n with
  | zero => simp [zpow, zval_int]
  | succ n ih => change zval (zmul (zpow z n) z) = _; rw [zval_mul, ih, pow_succ]
private theorem val_zsq (z : Gauss) : val (zsq z) = ‖zval z‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [zsq, zval, val_add, val_mul, Complex.normSq_apply]

private theorem pc_zint : Primrec zint := pc_int.pair (Primrec.const (fracInt 0))
private theorem pc_zadd : Primrec₂ zadd :=
  (pc_add.comp (fst.comp fst) (fst.comp snd)).pair (pc_add.comp (snd.comp fst) (snd.comp snd))
private theorem pc_zsub : Primrec₂ zsub :=
  (pc_sub.comp (fst.comp fst) (fst.comp snd)).pair (pc_sub.comp (snd.comp fst) (snd.comp snd))
private theorem pc_zmul : Primrec₂ zmul := by
  have hrr : Primrec (fun d : Gauss × Gauss => fracMul d.1.1 d.2.1) := pc_mul.comp (fst.comp fst) (fst.comp snd)
  have hii : Primrec (fun d : Gauss × Gauss => fracMul d.1.2 d.2.2) := pc_mul.comp (snd.comp fst) (snd.comp snd)
  have hri : Primrec (fun d : Gauss × Gauss => fracMul d.1.1 d.2.2) := pc_mul.comp (fst.comp fst) (snd.comp snd)
  have hir : Primrec (fun d : Gauss × Gauss => fracMul d.1.2 d.2.1) := pc_mul.comp (snd.comp fst) (fst.comp snd)
  exact (pc_sub.comp hrr hii).pair (pc_add.comp hri hir)
private theorem pc_zpow : Primrec₂ zpow := by
  have hstep : Primrec₂ (fun (a : Gauss) (s : ℕ × Gauss) => zmul s.2 a) :=
    (pc_zmul.comp (snd.comp snd) fst).to₂
  exact Primrec.nat_rec (Primrec.const (zint 1)) hstep
private theorem pc_zsq : Primrec zsq :=
  pc_add.comp (pc_mul.comp fst fst) (pc_mul.comp snd snd)

private def evalP (a : List ℤ) (z : Gauss) : Gauss :=
  a.foldr (fun i acc => zadd (zint i) (zmul z acc)) (zint 0)

private def evalQ (t : List ℕ) (z : Gauss) : Gauss :=
  zsub (zint 1) (t.foldr (fun i acc => zadd (zpow z i) acc) (zint 0))

private theorem pc_evalP : Primrec₂ evalP :=
  (list_foldr fst (Primrec.const (zint 0))
    (pc_zadd.comp (pc_zint.comp (fst.comp snd))
      (pc_zmul.comp (snd.comp fst) (snd.comp snd))).to₂).to₂

private theorem pc_evalQ : Primrec₂ evalQ :=
  pc_zsub.comp (Primrec.const (zint 1))
    (list_foldr fst (Primrec.const (zint 0))
      (pc_zadd.comp (pc_zpow.comp (snd.comp fst) (fst.comp snd)) (snd.comp snd)).to₂)

private theorem zval_evalP (a : List ℤ) (z : Gauss) : zval (evalP a z) = p a (zval z) := by
  induction a with
  | nil => simp [evalP, zval_int, p, polynomialOfCoefficients]
  | cons i a ih =>
    change zval (zadd (zint i) (zmul z (evalP a z))) =
      (C i + X * polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) (zval z)
    rw [zval_add, zval_int, zval_mul, ih]
    rw [eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
    rfl

private theorem zval_evalQ (t : List ℕ) (z : Gauss) : zval (evalQ t z) = q t (zval z) := by
  have h (t : List ℕ) : zval (t.foldr (fun i acc => zadd (zpow z i) acc) (zint 0)) =
      (t.map (fun i => zval z ^ i)).sum := by
    induction t with
    | nil => simpa using zval_int 0
    | cons i t ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, zval_add, zval_pow, ih]
  rw [evalQ, zval_sub, zval_int, h, q]
  norm_num
private abbrev Input := (List ℤ × ℕ) × List ℕ
private abbrev Data := Gauss × Frac × Frac × Frac

private def valid (x : Input) (c : Data) : Prop :=
  let T := c.2.2.2
  let b := c.2.2.1
  let δ := c.2.1
  let w := c.1
  let tm := fracSub T δ
  let bp := fracAdd b (fracMul (fracInt (Int.ofNat x.2.sum)) δ)
  0 < val δ ∧ 0 < val b ∧ val T < 1 ∧
    0 < val tm ∧ val (zsq w) < val (fracPow tm 2) ∧
    val (zsq (evalP x.1.1 w)) < val (fracPow δ (2 * x.1.1.length)) ∧
    val (fracPow bp 2) < val (zsq (evalQ x.2 w)) ∧
    val (fracPow T (x.1.2 + 1)) < val (fracMul b (fracSub (fracInt 1) T))

private theorem pc_valid : PrimrecRel valid := by
  let D := Input × Data
  have ha : Primrec (fun d : D => d.1.1.1) := fst.comp (fst.comp fst)
  have hk : Primrec (fun d : D => d.1.1.2) := snd.comp (fst.comp fst)
  have ht : Primrec (fun d : D => d.1.2) := snd.comp fst
  have hw : Primrec (fun d : D => d.2.1) := fst.comp snd
  have hd : Primrec (fun d : D => d.2.2.1) := fst.comp (snd.comp snd)
  have hb : Primrec (fun d : D => d.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hT : Primrec (fun d : D => d.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have htm := pc_sub.comp hT hd
  have hbp := pc_add.comp hb (pc_mul.comp (pc_int.comp
    (pc_nat.comp ((primrec_list_sum nat_add).comp ht))) hd)
  have h0 := (pc_lt.comp (Primrec.const (fracInt 0)) hd).and
    ((pc_lt.comp (Primrec.const (fracInt 0)) hb).and (pc_lt.comp hT (Primrec.const (fracInt 1))))
  have h1 := pc_lt.comp (Primrec.const (fracInt 0)) htm
  have h2 := pc_lt.comp (pc_zsq.comp hw) (pc_pow.comp htm (Primrec.const 2))
  have h3 := pc_lt.comp (pc_zsq.comp (pc_evalP.comp ha hw))
    (pc_pow.comp hd (nat_mul.comp (Primrec.const 2) (list_length.comp ha)))
  have h4 := pc_lt.comp (pc_pow.comp hbp (Primrec.const 2)) (pc_zsq.comp (pc_evalQ.comp ht hw))
  have h5 := pc_lt.comp (pc_pow.comp hT (Primrec.succ.comp hk))
    (pc_mul.comp hb (pc_sub.comp (Primrec.const (fracInt 1)) hT))
  refine (h0.and (h1.and (h2.and (h3.and (h4.and h5))))).of_eq ?_
  intro x
  simp only [valid, val_int, Int.cast_zero, Int.cast_one, and_assoc]

private theorem valid_iff_norm (x : Input) (c : Data) :
    valid x c ↔
      let T := val c.2.2.2
      let b := val c.2.2.1
      let δ := val c.2.1
      let w := zval c.1
      0 < δ ∧ 0 < b ∧ T < 1 ∧ ‖w‖ + δ < T ∧
        ‖p x.1.1 w‖ < δ ^ x.1.1.length ∧
        b + x.2.sum * δ < ‖q x.2 w‖ ∧ T ^ (x.1.2 + 1) < b * (1 - T) := by
  simp only [valid, val_add, val_sub, val_mul, val_pow, val_int, Int.cast_one, Int.ofNat_eq_natCast, Int.cast_natCast,
    val_zsq, zval_evalP, zval_evalQ, mul_comm 2 x.1.1.length, pow_mul]
  constructor
  · rintro ⟨hd, hb, ht, hm, hw, hp, hq, hf⟩
    have hwm := (sq_lt_sq₀ (norm_nonneg _) hm.le).1 hw
    have hpm := (sq_lt_sq₀ (norm_nonneg _) (pow_nonneg hd.le _)).1 hp
    have hqm := (sq_lt_sq₀ (add_nonneg hb.le (mul_nonneg (Nat.cast_nonneg _) hd.le)) (norm_nonneg _)).1 hq
    exact ⟨hd, hb, ht, by linarith, hpm, hqm, hf⟩
  · rintro ⟨hd, hb, ht, hw, hp, hq, hf⟩
    have hm : 0 < val c.2.2.2 - val c.2.1 := by
      have := norm_nonneg (zval c.1)
      linarith
    exact ⟨hd, hb, ht, hm, (sq_lt_sq₀ (norm_nonneg _) hm.le).2 (by linarith),
      (sq_lt_sq₀ (norm_nonneg _) (pow_nonneg hd.le _)).2 hp,
      (sq_lt_sq₀ (add_nonneg hb.le (mul_nonneg (Nat.cast_nonneg _) hd.le)) (norm_nonneg _)).2 hq, hf⟩

private theorem re_exists_primrec {α β : Type} [Primcodable α] [Primcodable β]
    {r : α → β → Prop} (hr : PrimrecRel r) : REPred (fun x => ∃ c, r x c) := by
  obtain ⟨inst, hd⟩ := hr
  let search (x : α) (n : ℕ) : Bool :=
    Option.casesOn (decode (α := β) n) false (fun c => @decide (r x c) (inst (x, c)))
  have htest : Primrec₂ (fun (xn : α × ℕ) (c : β) =>
      @decide (r xn.1 c) (inst (xn.1, c))) :=
    (hd.comp ((fst.comp fst).pair snd)).to₂
  have hs : Primrec₂ search :=
    option_casesOn (Primrec.decode.comp snd) (Primrec.const false) htest
  have hsearch : Partrec (fun x => Nat.rfind fun i => Part.some (search x i)) :=
    Partrec.rfind hs.to_comp.partrec.to₂
  refine hsearch.dom_re.of_eq fun x => ?_
  constructor
  · intro hdom
    obtain ⟨n, hn, _⟩ := Nat.rfind_dom.mp hdom
    have h := Part.mem_some_iff.mp hn
    change true = search x n at h
    cases he : decode (α := β) n with
    | none =>
      unfold search at h
      rw [he] at h
      contradiction
    | some c =>
      unfold search at h
      rw [he] at h
      exact ⟨c, @of_decide_eq_true _ (inst (x, c)) h.symm⟩
  · rintro ⟨c, hc⟩
    apply Nat.rfind_dom.mpr
    refine ⟨encode c, ?_, fun {_} _ => Part.some_dom _⟩
    apply Part.mem_some_iff.mpr
    change true = search x (encode c)
    unfold search
    rw [encodek]
    exact (@decide_eq_true _ (inst (x, c)) hc).symm

private theorem re_valid : REPred (fun x : Input => ∃ c, valid x c) :=
  re_exists_primrec pc_valid

private theorem valid_sound (x : Input) (c : Data) (hc : valid x c) :
    ∃ z : ℂ, p x.1.1 z = 0 ∧ ‖z‖ < 1 ∧
      ‖z‖ ^ (x.1.2 + 1) < ‖q x.2 z‖ * (1 - ‖z‖) := by
  have hc' := (valid_iff_norm x c).1 hc
  exact norm_cert_sound hc'

private theorem valid_complete (x : Input) {z : ℂ} (hz : p x.1.1 z = 0)
    (hn : ‖z‖ < 1) (hf : ‖z‖ ^ (x.1.2 + 1) < ‖q x.2 z‖ * (1 - ‖z‖)) :
    ∃ c, valid x c := by
  obtain ⟨u, v, δ, b, T, hδ, hb, hT, hw, hp, hq, ht⟩ := cert_complete hz hn hf
  refine ⟨((rep u, rep v), rep δ, rep b, rep T), (valid_iff_norm _ _).2 ?_⟩
  have he : zval (rep u, rep v) = center u v := by
    apply Complex.ext <;> simp [zval, center, val_rep]
  simp only [he, val_rep]
  exact ⟨by exact_mod_cast hδ, by exact_mod_cast hb, by exact_mod_cast hT, hw, hp, hq, ht⟩

end OMA.PrefixCertificate
open OMA.PrefixCertificate in
theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  change REPred (fun x : Input =>
    ∃ z : ℂ, p x.1.1 z = 0 ∧ ‖z‖ < 1 ∧
      ‖z‖ ^ (x.1.2 + 1) < ‖q x.2 z‖ * (1 - ‖z‖))
  refine re_valid.of_eq fun x => ?_
  constructor
  · rintro ⟨c, hc⟩
    exact valid_sound x c hc
  · rintro ⟨z, hz, hn, hf⟩
    exact valid_complete x hz hn hf
