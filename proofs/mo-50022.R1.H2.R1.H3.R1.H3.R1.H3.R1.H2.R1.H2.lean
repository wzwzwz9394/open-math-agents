import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial

namespace OMA.PositiveCertificate

private noncomputable def p (a : List ℤ) (w : ℂ) : ℂ :=
  (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) w

private theorem cont_p (a : List ℤ) : Continuous (p a) := by
  exact (polynomialOfCoefficients a).continuous_eval₂ (Int.castRingHom ℂ)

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

private def center (x y : ℚ) : ℂ := ⟨x, y⟩

private theorem dense_center : DenseRange (fun xy : ℚ × ℚ => center xy.1 xy.2) := by
  have hd : DenseRange (fun r : ℚ => (r : ℝ)) :=
    dense_of_exists_between fun _ _ h => Set.exists_range_iff.2 (exists_rat_btwn h)
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp (hd.prodMap hd)
    Complex.equivRealProdCLM.symm.continuous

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
private def zsq (z : Gauss) : Frac := fracAdd (fracMul z.1 z.1) (fracMul z.2 z.2)

private theorem zval_int (i : ℤ) : zval (zint i) = i := by
  apply Complex.ext <;> simp [zval, zint, val_int]
private theorem zval_add (a b : Gauss) : zval (zadd a b) = zval a + zval b := by
  apply Complex.ext <;> simp [zval, zadd, val_add]
private theorem zval_mul (a b : Gauss) : zval (zmul a b) = zval a * zval b := by
  apply Complex.ext <;> simp [zval, zmul, val_mul, val_sub, val_add, Complex.mul_re, Complex.mul_im]
private theorem val_zsq (z : Gauss) : val (zsq z) = ‖zval z‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [zsq, zval, val_add, val_mul, Complex.normSq_apply]

private theorem pc_zint : Primrec zint := pc_int.pair (Primrec.const (fracInt 0))
private theorem pc_zadd : Primrec₂ zadd :=
  (pc_add.comp (fst.comp fst) (fst.comp snd)).pair (pc_add.comp (snd.comp fst) (snd.comp snd))
private theorem pc_zmul : Primrec₂ zmul := by
  have hrr : Primrec (fun d : Gauss × Gauss => fracMul d.1.1 d.2.1) := pc_mul.comp (fst.comp fst) (fst.comp snd)
  have hii : Primrec (fun d : Gauss × Gauss => fracMul d.1.2 d.2.2) := pc_mul.comp (snd.comp fst) (snd.comp snd)
  have hri : Primrec (fun d : Gauss × Gauss => fracMul d.1.1 d.2.2) := pc_mul.comp (fst.comp fst) (snd.comp snd)
  have hir : Primrec (fun d : Gauss × Gauss => fracMul d.1.2 d.2.1) := pc_mul.comp (snd.comp fst) (fst.comp snd)
  exact (pc_sub.comp hrr hii).pair (pc_add.comp hri hir)
private theorem pc_zsq : Primrec zsq :=
  pc_add.comp (pc_mul.comp fst fst) (pc_mul.comp snd snd)

private def evalP (a : List ℤ) (z : Gauss) : Gauss :=
  a.foldr (fun i acc => zadd (zint i) (zmul z acc)) (zint 0)

private theorem pc_evalP : Primrec₂ evalP :=
  (list_foldr fst (Primrec.const (zint 0))
    (pc_zadd.comp (pc_zint.comp (fst.comp snd))
      (pc_zmul.comp (snd.comp fst) (snd.comp snd))).to₂).to₂

private theorem zval_evalP (a : List ℤ) (z : Gauss) : zval (evalP a z) = p a (zval z) := by
  induction a with
  | nil => simp [evalP, zval_int, p, polynomialOfCoefficients]
  | cons i a ih =>
    change zval (zadd (zint i) (zmul z (evalP a z))) =
      (C i + X * polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) (zval z)
    rw [zval_add, zval_int, zval_mul, ih]
    rw [eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
    rfl

private noncomputable def ratPoly (a : List ℤ) : Polynomial ℚ :=
  (polynomialOfCoefficients a).map (Int.castRingHom ℚ)

private def realRoot (a : List ℤ) (r : ℝ) : Prop :=
  (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℝ) r = 0

private theorem ratPoly_aeval (a : List ℤ) (r : ℝ) :
    aeval r (ratPoly a) = (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℝ) r := by
  rw [ratPoly, aeval_def, ← eval_map, Polynomial.map_map, eval_map]
  congr 1

private theorem sign_bracket {F : Polynomial ℝ} {r T : ℝ} (hTr : T < r)
    (hFr : F.eval r = 0) (hFd : F.derivative.eval r ≠ 0) :
    ∃ l u : ℚ, T < l ∧ (l : ℝ) < u ∧ F.eval (l : ℝ) * F.eval (u : ℝ) < 0 := by
  obtain ⟨G, hG⟩ := dvd_iff_isRoot.mpr (show F.IsRoot r from hFr)
  have hGd : G.eval r ≠ 0 := by
    simpa [hG, derivative_mul, eval_mul, eval_sub] using hFd
  have hopen : IsOpen {x : ℝ | T < x ∧ 0 < G.eval x * G.eval r} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const (G.continuous.mul continuous_const))
  have hrmem : r ∈ {x : ℝ | T < x ∧ 0 < G.eval x * G.eval r} :=
    ⟨hTr, mul_self_pos.mpr hGd⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen r hrmem
  obtain ⟨l, h₁, h₂⟩ := exists_rat_btwn (show r - ε < r by linarith)
  obtain ⟨u, h₃, h₄⟩ := exists_rat_btwn (show r < r + ε by linarith)
  have hl := hball (show (l : ℝ) ∈ Metric.ball r ε by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr h₂)]
    linarith)
  have hu := hball (show (u : ℝ) ∈ Metric.ball r ε by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h₃)]
    linarith)
  rcases hl with ⟨hl, hls⟩
  rcases hu with ⟨_, hus⟩
  have hsame : 0 < G.eval (l : ℝ) * G.eval (u : ℝ) := by
    rcases lt_or_gt_of_ne hGd with h | h
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hls h.le) (neg_of_mul_pos_left hus h.le)
    · exact mul_pos (pos_of_mul_pos_left hls h.le) (pos_of_mul_pos_left hus h.le)
  refine ⟨l, u, hl, h₂.trans h₃, ?_⟩
  rw [hG]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [show ((l : ℝ) - r) * G.eval (l : ℝ) * (((u : ℝ) - r) * G.eval (u : ℝ)) =
    (((l : ℝ) - r) * ((u : ℝ) - r)) * (G.eval (l : ℝ) * G.eval (u : ℝ)) by ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h₂) (sub_pos.mpr h₃)) hsame

private def signedFactor (a : List ℤ) (T : ℚ) (F G : Polynomial ℚ) (l u : ℚ) : Prop :=
  ratPoly a = F * G ∧ T < l ∧ l < u ∧ F.eval l * F.eval u < 0

private theorem eval_map_rat (F : Polynomial ℚ) (x : ℚ) :
    (F.map (algebraMap ℚ ℝ)).eval (x : ℝ) = ((F.eval x : ℚ) : ℝ) := by
  rw [show algebraMap ℚ ℝ = Rat.castHom ℝ from Subsingleton.elim _ _]
  exact eval_map_apply (Rat.castHom ℝ) x

private theorem factor_sound {a : List ℤ} {T l u : ℚ} {F G : Polynomial ℚ}
    (h : signedFactor a T F G l u) : ∃ r : ℝ, (T : ℝ) < r ∧ realRoot a r := by
  rcases h with ⟨hFG, hT, hlu, hs⟩
  let f := F.map (algebraMap ℚ ℝ)
  have hfl : f.eval (l : ℝ) = ((F.eval l : ℚ) : ℝ) := eval_map_rat F l
  have hfu : f.eval (u : ℝ) = ((F.eval u : ℚ) : ℝ) := eval_map_rat F u
  have hsign : f.eval (l : ℝ) * f.eval (u : ℝ) < 0 := by
    rw [hfl, hfu, ← Rat.cast_mul]
    exact_mod_cast hs
  have hlur : (l : ℝ) ≤ u := by exact_mod_cast hlu.le
  obtain ⟨r, hr, hfr⟩ : ∃ r ∈ Set.Icc (l : ℝ) u, f.eval r = 0 := by
    rcases (mul_neg_iff.mp hsign) with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · exact intermediate_value_Icc' hlur f.continuous.continuousOn ⟨hu.le, hl.le⟩
    · exact intermediate_value_Icc hlur f.continuous.continuousOn ⟨hl.le, hu.le⟩
  refine ⟨r, (Rat.cast_lt.mpr hT).trans_le hr.1, ?_⟩
  have hzero : aeval r F = 0 := by rw [aeval_def, ← eval_map]; exact hfr
  rw [realRoot, ← ratPoly_aeval, hFG, map_mul, hzero, zero_mul]

private theorem factor_complete {a : List ℤ} {T : ℚ} {r : ℝ} (hr : realRoot a r) (hT : T < r) :
    ∃ F G : Polynomial ℚ, ∃ l u : ℚ, signedFactor a T F G l u := by
  have hP : aeval r (ratPoly a) = 0 := (ratPoly_aeval a r).trans hr
  by_cases hp : ratPoly a = 0
  · refine ⟨X - C (T + 2), 0, T + 1, T + 3, ?_⟩
    simp only [signedFactor, hp, mul_zero, true_and, eval_sub, eval_X, eval_C]
    norm_num
  · let F := minpoly ℚ r
    have hi : IsIntegral ℚ r := IsAlgebraic.isIntegral ⟨ratPoly a, hp, hP⟩
    obtain ⟨G, hG⟩ := minpoly.dvd ℚ r hP
    let f := F.map (algebraMap ℚ ℝ)
    have hfr : f.eval r = 0 := by simpa only [f, eval_map, ← aeval_def] using minpoly.aeval ℚ r
    have hfd : f.derivative.eval r ≠ 0 := by
      change ((F.map (algebraMap ℚ ℝ)).derivative).eval r ≠ 0
      rw [derivative_map, eval_map, ← aeval_def]
      exact (minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ r)
    obtain ⟨l, u, hTl, hlu, hs⟩ := sign_bracket hT hfr hfd
    refine ⟨F, G, l, u, hG, Rat.cast_lt.mp hTl, Rat.cast_lt.mp hlu, ?_⟩
    have hfl : f.eval (l : ℝ) = ((F.eval l : ℚ) : ℝ) := eval_map_rat F l
    have hfu : f.eval (u : ℝ) = ((F.eval u : ℚ) : ℝ) := eval_map_rat F u
    rw [hfl, hfu, ← Rat.cast_mul] at hs
    exact_mod_cast hs
private def fracQ (c : Frac) : ℚ := (c.1 : ℚ) / ((c.2 + 1 : ℕ) : ℚ)

private theorem cast_fracQ (c : Frac) : (fracQ c : ℝ) = val c := by
  simp [fracQ, val]

private theorem fracQ_rep (r : ℚ) : fracQ (rep r) = r := by
  apply Rat.cast_injective (α := ℝ)
  rw [cast_fracQ, val_rep]

private noncomputable def coeffPoly (a : List Frac) : Polynomial ℚ :=
  a.foldr (fun c p => C (fracQ c) + X * p) 0

private theorem coeff_coeffPoly (a : List Frac) (i : ℕ) :
    (coeffPoly a).coeff i = fracQ (a.getD i (fracInt 0)) := by
  induction a generalizing i with
  | nil => simp [coeffPoly, fracQ, fracInt]
  | cons c a ih =>
    change (C (fracQ c) + X * coeffPoly a).coeff i = _
    cases i with
    | zero => simp
    | succ i => rw [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih, List.getD_cons_succ]

private theorem coeffPoly_surj (F : Polynomial ℚ) : ∃ cs : List Frac, coeffPoly cs = F := by
  refine ⟨List.ofFn (fun i : Fin (F.natDegree + 1) => rep (F.coeff i)), ?_⟩
  ext i
  rw [coeff_coeffPoly]
  by_cases hi : i < F.natDegree + 1
  · simp only [List.getD_eq_getElem, List.length_ofFn, hi, List.getElem_ofFn, fracQ_rep]
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi), fracQ, fracInt,
      coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private theorem degree_coeffPoly (a : List Frac) : (coeffPoly a).natDegree ≤ a.length := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_coeffPoly, List.getD_eq_default _ _ hi.le]
  simp [fracQ, fracInt]

private def evalFrac (a : List Frac) (v : Frac) : Frac :=
  a.foldr (fun c acc => fracAdd c (fracMul v acc)) (fracInt 0)

private theorem pc_evalFrac : Primrec₂ evalFrac :=
  (list_foldr fst (Primrec.const (fracInt 0))
    (pc_add.comp (fst.comp snd) (pc_mul.comp (snd.comp fst) (snd.comp snd))).to₂).to₂

private theorem val_evalFrac (a : List Frac) (v : Frac) :
    val (evalFrac a v) = (((coeffPoly a).eval (fracQ v) : ℚ) : ℝ) := by
  induction a with
  | nil => simp [evalFrac, coeffPoly, val_int]
  | cons c a ih =>
    change val (fracAdd c (fracMul v (evalFrac a v))) =
      (((C (fracQ c) + X * coeffPoly a).eval (fracQ v) : ℚ) : ℝ)
    rw [val_add, val_mul, ih, ← cast_fracQ c, ← cast_fracQ v]
    simp

private theorem coeffPoly_int (a : List ℤ) : coeffPoly (a.map fracInt) = ratPoly a := by
  induction a with
  | nil => simp [coeffPoly, ratPoly, polynomialOfCoefficients]
  | cons c a ih =>
    change C (fracQ (fracInt c)) + X * coeffPoly (a.map fracInt) =
      (C c + X * polynomialOfCoefficients a).map (Int.castRingHom ℚ)
    rw [ih]
    simp [ratPoly, fracQ, fracInt, Polynomial.map_mul]

private theorem pc_eq_frac : PrimrecRel (fun a b : Frac => val a = val b) :=
  (pc_lt.not.and (pc_lt.swap.not)).of_eq fun (a, b) => by simp [not_lt, le_antisymm_iff, and_comm, Function.swap]

private abbrev RealData := List Frac × List Frac × Frac × Frac

private def sample (a : List ℤ) (c : RealData) (i : ℕ) : Prop :=
  let v := fracInt (Int.ofNat i)
  val (evalFrac (a.map fracInt) v) =
    val (fracMul (evalFrac c.1 v) (evalFrac c.2.1 v))

private def sampleBound (a : List ℤ) (c : RealData) : ℕ :=
  max a.length (c.1.length + c.2.1.length) + 1

private theorem sample_iff (a : List ℤ) (c : RealData) :
    (∀ i < sampleBound a c, sample a c i) ↔ ratPoly a = coeffPoly c.1 * coeffPoly c.2.1 := by
  have hv (i : ℕ) : fracQ (fracInt (Int.ofNat i)) = (i : ℚ) := by simp [fracQ, fracInt, Int.ofNat_eq_natCast]
  have hs (i : ℕ) : sample a c i ↔ (ratPoly a).eval (i : ℚ) = (coeffPoly c.1 * coeffPoly c.2.1).eval (i : ℚ) := by
    simp only [sample, val_evalFrac, val_mul, coeffPoly_int, hv, eval_mul, ← Rat.cast_mul, Rat.cast_inj]
  constructor
  · intro h
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin (sampleBound a c) => (i.val : ℚ))
      (fun i j hij => Fin.ext (Nat.cast_injective hij)) (fun i => (hs i.val).mp (h i.val i.isLt))
    rw [Fintype.card_fin]
    apply Nat.lt_succ_of_le
    apply max_le_max
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [ratPoly, coeff_map, OMA.R_mo_50022_R1_H2_R1.coeff_list, List.getD_eq_default _ _ hi.le]
      simp
    · exact natDegree_mul_le_of_le (degree_coeffPoly _) (degree_coeffPoly _)
  · intro h i _
    exact (hs i).mpr (by rw [h])

private theorem pc_samples : PrimrecRel (fun a c => ∀ i < sampleBound a c, sample a c i) := by
  let X := List ℤ × RealData
  have ha : Primrec (fun x : X => x.1.map fracInt) :=
    list_map fst (pc_int.comp snd).to₂
  have hF : Primrec (fun x : X => x.2.1) := fst.comp snd
  have hG : Primrec (fun x : X => x.2.2.1) := fst.comp (snd.comp snd)
  have hn : Primrec₂ sampleBound :=
    Primrec.succ.comp (nat_max.comp (list_length.comp fst)
      (nat_add.comp (list_length.comp hF) (list_length.comp hG)))
  have htest : PrimrecRel (fun (i : ℕ) (x : X) => sample x.1 x.2 i) := by
    let hi : Primrec (fun d : ℕ × X => fracInt (Int.ofNat d.1)) := pc_int.comp (pc_nat.comp fst)
    exact pc_eq_frac.comp
      (pc_evalFrac.comp (ha.comp snd) hi)
      (pc_mul.comp (pc_evalFrac.comp (hF.comp snd) hi) (pc_evalFrac.comp (hG.comp snd) hi))
  exact (htest.forall_mem_list.comp (list_range.comp hn) Primrec.id).of_eq (by simp)

private def realValid (a : List ℤ) (T : Frac) (c : RealData) : Prop :=
  (∀ i < sampleBound a c, sample a c i) ∧
    val T < val c.2.2.1 ∧ val c.2.2.1 < val c.2.2.2 ∧
    val (fracMul (evalFrac c.1 c.2.2.1) (evalFrac c.1 c.2.2.2)) < 0

private theorem realValid_iff (a : List ℤ) (T : Frac) (c : RealData) :
    realValid a T c ↔ signedFactor a (fracQ T) (coeffPoly c.1) (coeffPoly c.2.1)
      (fracQ c.2.2.1) (fracQ c.2.2.2) := by
  simp only [realValid, signedFactor, sample_iff, val_mul, val_evalFrac, ← Rat.cast_mul]
  rw [← cast_fracQ T, ← cast_fracQ c.2.2.1, ← cast_fracQ c.2.2.2]
  norm_cast

private theorem pc_realValid : PrimrecRel (fun x : List ℤ × Frac => realValid x.1 x.2) := by
  let D := (List ℤ × Frac) × RealData
  have ha : Primrec (fun d : D => d.1.1) := fst.comp fst
  have hT : Primrec (fun d : D => d.1.2) := snd.comp fst
  have hc : Primrec (fun d : D => d.2) := snd
  have hF : Primrec (fun d : D => d.2.1) := fst.comp snd
  have hl : Primrec (fun d : D => d.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hu : Primrec (fun d : D => d.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have h := pc_samples.comp ha hc
  have h₁ := pc_lt.comp hT hl
  have h₂ := pc_lt.comp hl hu
  have h₃ := pc_lt.comp (pc_mul.comp (pc_evalFrac.comp hF hl) (pc_evalFrac.comp hF hu))
    (Primrec.const (fracInt 0))
  exact (h.and (h₁.and (h₂.and h₃))).of_eq (by simp [realValid, val_int])
private abbrev ComplexData := Gauss × Frac
private abbrev PosData := Frac × RealData × ComplexData

private def diskValid (a : List ℤ) (T : Frac) (c : ComplexData) : Prop :=
  let δ := c.2
  let tm := fracSub T δ
  0 < val δ ∧ val δ < 1 ∧ 0 < val tm ∧
    val (zsq c.1) < val (fracPow tm 2) ∧
    val (zsq (evalP a c.1)) < val (fracPow δ (2 * a.length))

private theorem pc_diskValid : PrimrecRel (fun x : List ℤ × Frac => diskValid x.1 x.2) := by
  let D := (List ℤ × Frac) × ComplexData
  have ha : Primrec (fun d : D => d.1.1) := fst.comp fst
  have hT : Primrec (fun d : D => d.1.2) := snd.comp fst
  have hw : Primrec (fun d : D => d.2.1) := fst.comp snd
  have hδ : Primrec (fun d : D => d.2.2) := snd.comp snd
  have htm := pc_sub.comp hT hδ
  have h₁ := pc_lt.comp (Primrec.const (fracInt 0)) hδ
  have h₂ := pc_lt.comp hδ (Primrec.const (fracInt 1))
  have h₃ := pc_lt.comp (Primrec.const (fracInt 0)) htm
  have h₄ := pc_lt.comp (pc_zsq.comp hw) (pc_pow.comp htm (Primrec.const 2))
  have h₅ := pc_lt.comp (pc_zsq.comp (pc_evalP.comp ha hw))
    (pc_pow.comp hδ (nat_mul.comp (Primrec.const 2) (list_length.comp ha)))
  exact (h₁.and (h₂.and (h₃.and (h₄.and h₅)))).of_eq (by simp [diskValid, val_int])

private theorem disk_sound {a : List ℤ} {T : Frac} {c : ComplexData} (hc : diskValid a T c) :
    ∃ z : ℂ, p a z = 0 ∧ ‖z‖ < val T := by
  simp only [diskValid, val_zsq, val_sub, val_pow, zval_evalP, mul_comm 2 a.length, pow_mul] at hc
  obtain ⟨hd, hd1, htm, hw, hp⟩ := hc
  have h := (sq_lt_sq₀ (norm_nonneg _) (pow_nonneg hd.le _)).1 hp
  obtain ⟨z, hz, hdist⟩ := near_root a (zval c.1) (val c.2) hd hd1.le h
  have hwm := (sq_lt_sq₀ (norm_nonneg _) htm.le).1 hw
  have hle := norm_sub_le (zval c.1) (zval c.1 - z)
  rw [sub_sub_cancel] at hle
  exact ⟨z, hz, by linarith⟩

private theorem disk_complete {a : List ℤ} {T : Frac} {z : ℂ}
    (hz : p a z = 0) (hn : ‖z‖ < val T) :
    ∃ c, diskValid a T c := by
  obtain ⟨δ, hδ, hm⟩ := exists_rat_btwn (lt_min (sub_pos.mpr hn) zero_lt_one)
  have hδt := hm.trans_le (min_le_left _ _)
  have hδ1 := hm.trans_le (min_le_right _ _)
  let S : Set ℂ := {w | ‖w‖ < val T - (δ : ℝ)} ∩ {w | ‖p a w‖ < (δ : ℝ) ^ a.length}
  have hopen : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (cont_p a).norm continuous_const)
  have hmem : z ∈ S := ⟨by dsimp [S]; linarith, by simp [hz, pow_pos hδ]⟩
  obtain ⟨⟨x, y⟩, hw, hp⟩ := dense_center.exists_mem_open hopen ⟨z, hmem⟩
  have he : zval (rep x, rep y) = center x y := by
    apply Complex.ext <;> simp [zval, center, val_rep]
  refine ⟨((rep x, rep y), rep δ), ?_⟩
  simp only [diskValid, val_zsq, val_sub, val_pow, zval_evalP, he, val_rep,
    mul_comm 2 a.length, pow_mul]
  change ‖center x y‖ < val T - (δ : ℝ) at hw
  change ‖p a (center x y)‖ < (δ : ℝ) ^ a.length at hp
  have ht : 0 < val T - (δ : ℝ) := (norm_nonneg _).trans_lt hw
  exact ⟨hδ, hδ1, ht, (sq_lt_sq₀ (norm_nonneg _) ht.le).2 hw,
    (sq_lt_sq₀ (norm_nonneg _) (pow_nonneg hδ.le _)).2 hp⟩

private def posValid (a : List ℤ) (c : PosData) : Prop :=
  0 < val c.1 ∧ realValid a c.1 c.2.1 ∧ (¬ val c.1 < 1 ∨ diskValid a c.1 c.2.2)

private theorem pc_posValid : PrimrecRel posValid := by
  let D := List ℤ × PosData
  have ha : Primrec (fun d : D => d.1) := fst
  have hT : Primrec (fun d : D => d.2.1) := fst.comp snd
  have hr : Primrec (fun d : D => d.2.2.1) := fst.comp (snd.comp snd)
  have hd : Primrec (fun d : D => d.2.2.2) := snd.comp (snd.comp snd)
  have h₁ := pc_lt.comp (Primrec.const (fracInt 0)) hT
  have h₂ := pc_realValid.comp (ha.pair hT) hr
  have h₃ := (pc_lt.comp hT (Primrec.const (fracInt 1))).not
  have h₄ := pc_diskValid.comp (ha.pair hT) hd
  exact (h₁.and (h₂.and (h₃.or h₄))).of_eq (by simp [posValid, val_int])

private def failure (a : List ℤ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ realRoot a r ∧ (1 < r ∨ ∃ z : ℂ, p a z = 0 ∧ ‖z‖ < r)

private theorem posValid_sound {a : List ℤ} {c : PosData} (h : posValid a c) : failure a := by
  obtain ⟨hT, hr, hc⟩ := h
  obtain ⟨r, hTr, hr⟩ := factor_sound ((realValid_iff a c.1 c.2.1).mp hr)
  rw [cast_fracQ] at hTr
  refine ⟨r, hT.trans hTr, hr, ?_⟩
  rcases hc with h | h
  · exact Or.inl ((le_of_not_gt h).trans_lt hTr)
  · obtain ⟨z, hz, hzr⟩ := disk_sound h
    exact Or.inr ⟨z, hz, hzr.trans hTr⟩

private theorem posValid_complete {a : List ℤ} (h : failure a) : ∃ c, posValid a c := by
  obtain ⟨r, hr0, hr, hr1 | ⟨z, hz, hzr⟩⟩ := h
  · obtain ⟨F, G, l, u, hf⟩ := factor_complete hr (T := 1) (by simpa using hr1)
    obtain ⟨f, hF⟩ := coeffPoly_surj F
    obtain ⟨g, hG⟩ := coeffPoly_surj G
    refine ⟨(rep 1, (f, g, rep l, rep u), default),
      by simp [val_rep], (realValid_iff _ _ _).mpr ?_, Or.inl (by simp [val_rep])⟩
    simpa only [fracQ_rep, hF, hG] using hf
  · obtain ⟨T, hT, hTr⟩ := exists_rat_btwn hzr
    obtain ⟨F, G, l, u, hf⟩ := factor_complete hr hTr
    obtain ⟨f, hF⟩ := coeffPoly_surj F
    obtain ⟨g, hG⟩ := coeffPoly_surj G
    obtain ⟨c, hc⟩ := disk_complete hz (T := rep T) (by simpa only [val_rep] using hT)
    refine ⟨(rep T, (f, g, rep l, rep u), c), ?_,
      (realValid_iff _ _ _).mpr ?_, Or.inr hc⟩
    · simpa only [val_rep] using (norm_nonneg z).trans_lt hT
    · simpa only [fracQ_rep, hF, hG] using hf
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

end OMA.PositiveCertificate

open OMA.PositiveCertificate in
theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  change REPred failure
  exact (re_exists_primrec pc_posValid).of_eq fun _ => ⟨
    fun ⟨_, h⟩ => posValid_sound h, posValid_complete⟩
