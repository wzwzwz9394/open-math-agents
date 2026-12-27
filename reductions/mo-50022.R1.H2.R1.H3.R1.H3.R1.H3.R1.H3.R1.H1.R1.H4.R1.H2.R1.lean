import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial Finset

namespace OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private def listLeading (a : List ℤ) : ℤ :=
  a.foldr (fun x lead => if lead = 0 then x else lead) 0

private def Eligible (a : List ℤ) : Prop :=
  (unitSign (a.getD 0 0) ∧ unitSign (listLeading a)) ∧
    a.sum ≠ 0 ∧ ¬ a.sum * listLeading a < 0

private def Interior (p : Polynomial ℤ) (z : ℂ) : Prop :=
  p.eval₂ (Int.castRingHom ℂ) z = 0 ∧ ‖z‖ < 1

private def Gate (a : List ℤ) : Prop :=
  let p := polynomialOfCoefficients a
  Eligible a ∧
  (∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧
    z ^ (2 * p.natDegree + 1).factorial ≠ 1) ∧
  (∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → 1 / 2 < ‖z‖ ∧ ‖z‖ < 2) ∧
  (∀ r : ℝ, 0 < r → p.eval₂ (Int.castRingHom ℝ) r = 0 →
    r ≤ 1 ∧ ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → r ≤ ‖z‖)

private def RealPowerFiber (p : Polynomial ℤ) (m : ℕ) (r : ℝ) : Prop :=
  0 < m ∧ m ≤ p.natDegree + 1 ∧ |r| < 1 ∧
    ∀ z : ℂ, Interior p z ↔ z ^ m = (r : ℂ)

private def Elementary (p : Polynomial ℤ) : Prop :=
  (∀ z : ℂ, ¬ Interior p z) ∨ ∃ (m : ℕ) (r : ℝ), RealPowerFiber p m r

private def MultipleInterior (p : Polynomial ℤ) : Prop :=
  ∃ z w : ℂ, Interior p z ∧ Interior p w ∧ z ≠ w

private def PrefixAt (p : Polynomial ℤ) (k : ℕ) : Prop :=
  ∃ t : Finset ℕ, t ⊆ Finset.range (k + 1) ∧ 0 ∉ t ∧
    ∀ z : ℂ, Interior p z →
      ‖1 - ∑ i ∈ t, z ^ i‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1)

private def InScope (a : List ℤ) : Prop :=
  let p := polynomialOfCoefficients a
  Gate a ∧ MultipleInterior p ∧ ¬ Elementary p

private def Check (ak : List ℤ × ℕ) : Prop :=
  InScope ak.1 ∧ PrefixAt (polynomialOfCoefficients ak.1) ak.2

private noncomputable def WordValue (z : ℂ) (w : List Bool) : ℂ :=
  w.foldr (fun b tail => (if b then 1 else 0) + z * tail) 0

private noncomputable def Residual (z : ℂ) (w : List Bool) : ℂ := 1 - z * WordValue z w

private def Good (p : Polynomial ℤ) (w : List Bool) : Prop :=
  ∀ z, Interior p z →
    ‖Residual z w‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (w.length + 1)

private def Loop (p : Polynomial ℤ) (u v : List Bool) : Prop :=
  ∀ z, Interior p z → Residual z (u ++ v) = z ^ v.length * Residual z u

private def Periodic (p : Polynomial ℤ) : Prop :=
  ∃ u v : List Bool, 0 < v.length ∧ Good p u ∧ Loop p u v

private def CycleCheck (arg : List ℤ × (List Bool × List Bool)) : Prop :=
  let p := polynomialOfCoefficients arg.1
  let (u, v) := arg.2
  InScope arg.1 ∧ 0 < v.length ∧ Good p u ∧ Loop p u v

private def Power (p : Polynomial ℤ) (m : ℕ) : Prop :=
  0 < m ∧ ∃ r : ℝ, 1 / 2 ≤ r ∧ r < 1 ∧ ∀ z, Interior p z → z ^ m = (r : ℂ)

private def CertificateCheck (arg : List ℤ × ((List Bool × List Bool) ⊕ ℕ)) : Prop :=
  match arg.2 with
  | Sum.inl uv => CycleCheck (arg.1, uv)
  | Sum.inr m => InScope arg.1 ∧ Power (polynomialOfCoefficients arg.1) m

private def Certified (a : List ℤ) : Prop := ∃ c, CertificateCheck (a, c)

private def Exceptional (a : List ℤ) : Prop :=
  InScope a ∧ ¬ Certified a ∧ ∀ k, PrefixAt (polynomialOfCoefficients a) k

private theorem word_append (z : ℂ) (u v : List Bool) :
    WordValue z (u ++ v) = WordValue z u + z ^ u.length * WordValue z v := by
  induction u with
  | nil => simp [WordValue]
  | cons b u ih =>
    simp only [List.cons_append, List.length_cons, pow_succ]
    change (if b then 1 else 0) + z * WordValue z (u ++ v) =
      ((if b then 1 else 0) + z * WordValue z u) + z ^ u.length * z * WordValue z v
    rw [ih]
    ring

private theorem residual_append (z : ℂ) (u v : List Bool) :
    Residual z (u ++ v) = Residual z u - z ^ (u.length + 1) * WordValue z v := by
  simp only [Residual, word_append, pow_succ]
  ring

private theorem word_sum (z : ℂ) (w : List Bool) :
    WordValue z w = ∑ i ∈ range w.length, if w.getD i false then z ^ i else 0 := by
  induction w with
  | nil => simp [WordValue]
  | cons b w ih =>
    change (if b then 1 else 0) + z * WordValue z w =
      ∑ i ∈ range (w.length + 1), if (b :: w).getD i false then z ^ i else 0
    rw [sum_range_succ', ih, Finset.mul_sum]
    simp only [List.getD_cons_zero, pow_zero, List.getD_cons_succ, add_comm,
      pow_succ, mul_ite, mul_zero, mul_comm]

private noncomputable def PrefixValue (d : ℕ → Bool) (z : ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ range (k + 1), if d i then z ^ i else 0

private def digits (w : List Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => w.getD i false

private theorem residual_digits (z : ℂ) (w : List Bool) :
    Residual z w = 1 - PrefixValue (digits w) z w.length := by
  rw [Residual, word_sum, PrefixValue, sum_range_succ', Finset.mul_sum]
  simp only [digits, Bool.false_eq_true, if_false, add_zero, pow_succ, mul_ite,
    mul_zero, mul_comm]

private theorem earlier (d : ℕ → Bool) {z : ℂ} (hz : ‖z‖ < 1) {k n : ℕ} (hkn : k ≤ n)
    (hn : ‖1 - PrefixValue d z n‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (n + 1)) :
    ‖1 - PrefixValue d z k‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1) := by
  have hsum : PrefixValue d z n - PrefixValue d z k =
      ∑ i ∈ Ico (k + 1) (n + 1), if d i then z ^ i else 0 := by
    unfold PrefixValue
    rw [Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hkn)]
  have hnorm : ‖PrefixValue d z n - PrefixValue d z k‖ ≤ ∑ i ∈ Ico (k + 1) (n + 1), ‖z‖ ^ i := by
    rw [hsum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    cases d i <;> simp [norm_pow, pow_nonneg (norm_nonneg _)]
  have htail := mul_le_mul_of_nonneg_right hnorm (sub_nonneg.mpr hz.le)
  rw [geom_sum_Ico_mul_neg _ (Nat.succ_le_succ hkn)] at htail
  change _ ≤ ‖z‖ ^ (k + 1) - ‖z‖ ^ (n + 1) at htail
  have h := norm_add_le (1 - PrefixValue d z n) (PrefixValue d z n - PrefixValue d z k)
  rw [sub_add_sub_cancel] at h
  have hmul := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz.le)
  rw [add_mul] at hmul
  linarith

private theorem good_prefix {p : Polynomial ℤ} {w : List Bool} {k : ℕ}
    (hw : Good p w) (hk : k ≤ w.length) : PrefixAt p k := by
  let t := (range (k + 1)).filter (fun i => digits w i = true)
  refine ⟨t, filter_subset _ _, by simp [t, digits], fun z hz => ?_⟩
  have hn := hw z hz
  rw [residual_digits] at hn
  have hs : ∑ i ∈ t, z ^ i = PrefixValue (digits w) z k := by
    simp [t, PrefixValue, sum_filter]
  rw [hs]
  exact earlier (digits w) hz.2 hk hn

private theorem extend_loop {p : Polynomial ℤ} {u v : List Bool} (h : Loop p u v) :
    Loop p (u ++ v) v := by
  intro z hz
  have he : z ^ ((u ++ v).length + 1) = z ^ v.length * z ^ (u.length + 1) := by
    rw [List.length_append, show u.length + v.length + 1 = v.length + (u.length + 1) by omega, pow_add]
  calc
    Residual z ((u ++ v) ++ v) =
        Residual z (u ++ v) - z ^ ((u ++ v).length + 1) * WordValue z v :=
      residual_append z (u ++ v) v
    _ = z ^ v.length * (Residual z u - z ^ (u.length + 1) * WordValue z v) := by
      rw [he, h z hz]
      ring
    _ = z ^ v.length * Residual z (u ++ v) := by rw [residual_append]

private theorem extend_good {p : Polynomial ℤ} {u v : List Bool}
    (hu : Good p u) (h : Loop p u v) : Good p (u ++ v) := by
  intro z hz
  have he : (u ++ v).length + 1 = v.length + (u.length + 1) := by
    simp only [List.length_append]
    omega
  rw [h z hz, he, norm_mul, norm_pow, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu z hz) (pow_nonneg (norm_nonneg z) _)

private theorem periodic_prefix {p : Polynomial ℤ} (h : Periodic p) : ∀ k, PrefixAt p k := by
  obtain ⟨u, v, hv, hu, hloop⟩ := h
  have lengths (k : ℕ) : ∃ w : List Bool, k ≤ w.length ∧ Good p w ∧ Loop p w v := by
    induction k with
    | zero => exact ⟨u, Nat.zero_le _, hu, hloop⟩
    | succ k ih =>
      obtain ⟨w, hk, hg, hl⟩ := ih
      refine ⟨w ++ v, ?_, extend_good hg hl, extend_loop hl⟩
      rw [List.length_append]
      omega
  intro k
  obtain ⟨w, hk, hg, _⟩ := lengths k
  exact good_prefix hg hk

private theorem prefix_down {p : Polynomial ℤ} {k n : ℕ} (hkn : k ≤ n)
    (hn : PrefixAt p n) : PrefixAt p k := by
  obtain ⟨u, hu, hu0, hb⟩ := hn
  let d : ℕ → Bool := fun i => decide (i ∈ u)
  let t := (range (k + 1)).filter (fun i => i ∈ u)
  have he (z : ℂ) : PrefixValue d z n = ∑ i ∈ u, z ^ i := by
    simp only [PrefixValue, d, decide_eq_true_eq, ← sum_filter]
    congr 1
    ext i
    simp only [mem_filter]
    exact ⟨And.right, fun hi => ⟨hu hi, hi⟩⟩
  refine ⟨t, filter_subset _ _, by simp [t, hu0], fun z hz => ?_⟩
  have h := earlier d hz.2 hkn (by rw [he]; exact hb z hz)
  simpa only [t, sum_filter, PrefixValue, d, decide_eq_true_eq] using h

private theorem scalar_prefix {r : ℝ} (hh : 1 / 2 ≤ r) (hr : r < 1) (n : ℕ) :
    ∃ t : Finset ℕ, t ⊆ range (n + 1) ∧ 0 ∉ t ∧
      |1 - ∑ i ∈ t, r ^ i| * (1 - r) ≤ r ^ (n + 1) := by
  have hr0 : 0 < r := by linarith
  have hden : 0 < 1 - r := sub_pos.mpr hr
  let u := r / (1 - r)
  have hu1 : 1 ≤ u := (le_div_iff₀ hden).2 (by linarith)
  have hfix : r * (u + 1) = u := by
    dsimp [u]
    field_simp
    ring
  have finite (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hxu : x ≤ u) :
      ∃ t : Finset ℕ, t ⊆ range (k + 1) ∧ 0 ∉ t ∧
        ∃ y, 0 ≤ y ∧ y ≤ u ∧ x = (∑ i ∈ t, r ^ i) + r ^ k * y := by
    induction k generalizing x with
    | zero => exact ⟨∅, empty_subset _, by simp, x, hx, hxu, by simp⟩
    | succ k ih =>
      let b : ℝ := if x < r then 0 else 1
      let q := x / r - b
      have hq : 0 ≤ q ∧ q ≤ u := by
        dsimp [q, b]
        split_ifs with h
        · rw [sub_zero]
          exact ⟨div_nonneg hx hr0.le, ((div_le_iff₀ hr0).2 (by linarith)).trans hu1⟩
        · constructor
          · exact sub_nonneg.mpr ((le_div_iff₀ hr0).2 (by linarith))
          · have h' : x / r ≤ u + 1 := (div_le_iff₀ hr0).2 (by rw [mul_comm, hfix]; exact hxu)
            linarith
      obtain ⟨t, ht, ht0, y, hy, hyu, hval⟩ := ih q hq.1 hq.2
      let w := t.map ⟨Nat.succ, Nat.succ_injective⟩
      have hw : w ⊆ range (k + 2) := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        have hj' := mem_range.mp (ht hj)
        exact mem_range.mpr (Nat.succ_lt_succ hj')
      have hw0 : 0 ∉ w := by simp [w]
      have hw1 : 1 ∉ w := by simpa [w, mem_map] using ht0
      have hsum : ∑ i ∈ w, r ^ i = r * ∑ i ∈ t, r ^ i := by
        simp only [w, sum_map, Function.Embedding.coeFn_mk, pow_succ', mul_sum]
      have hxq : x = r * (q + b) := by dsimp [q]; field_simp; ring
      by_cases hb : x < r
      · refine ⟨w, hw, hw0, y, hy, hyu, ?_⟩
        rw [hsum, hxq, hval, show b = 0 by simp [b, hb], pow_succ']
        ring
      · refine ⟨insert 1 w, insert_subset (by simp) hw, by simp [hw0], y, hy, hyu, ?_⟩
        rw [sum_insert hw1, hsum, hxq, hval, show b = 1 by simp [b, hb], pow_succ' r k, pow_one]
        ring
  obtain ⟨t, ht, ht0, y, hy, hyu, he⟩ := finite n 1 zero_le_one hu1
  refine ⟨t, ht, ht0, ?_⟩
  rw [show 1 - ∑ i ∈ t, r ^ i = r ^ n * y by linarith,
    abs_of_nonneg (mul_nonneg (pow_nonneg hr0.le _) hy), mul_assoc, pow_succ]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hden).mp hyu) (pow_nonneg hr0.le _)

private theorem power_prefix {p : Polynomial ℤ} {m : ℕ} (h : Power p m) :
    ∀ k, PrefixAt p k := by
  obtain ⟨hm, r, hh, hr, he⟩ := h
  intro k
  have hk : k ≤ m * k := by simpa using Nat.mul_le_mul_right k hm
  apply prefix_down hk
  obtain ⟨t, ht, ht0, hb⟩ := scalar_prefix hh hr k
  let f : ℕ ↪ ℕ := ⟨fun i => m * i, mul_right_injective₀ hm.ne'⟩
  refine ⟨t.map f, ?_, ?_, fun z hz => ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp (ht hj))
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left m hj'))
  · intro hi
    obtain ⟨j, hj, heq⟩ := mem_map.mp hi
    exact ht0 (f.injective (heq.trans (Nat.mul_zero m).symm) ▸ hj)
  have hsum : ∑ i ∈ t.map f, z ^ i = ((∑ i ∈ t, r ^ i : ℝ) : ℂ) := by
    rw [sum_map, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    change z ^ (m * i) = _
    rw [pow_mul, he z hz, Complex.ofReal_pow]
  rw [hsum, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hrz : ‖z‖ ^ m = r := by
    rw [← norm_pow, he z hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hrs : r ≤ ‖z‖ := by
    rw [← hrz, show m = (m - 1) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.2.le)
  have hrk : r ^ k = ‖z‖ ^ (m * k) := by rw [← hrz, pow_mul]
  apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hr)).mp
  calc
    _ = (|1 - ∑ i ∈ t, r ^ i| * (1 - r)) * (1 - ‖z‖) := by ring
    _ ≤ r ^ (k + 1) * (1 - ‖z‖) := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hz.2.le)
    _ ≤ ‖z‖ ^ (m * k + 1) * (1 - r) := by
      rw [pow_succ r, pow_succ ‖z‖, hrk, mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
      nlinarith

private theorem certified_prefix {a : List ℤ} (h : Certified a) : ∀ k, Check (a, k) := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | inl uv =>
    change CycleCheck (a, uv) at hc
    exact fun k => ⟨hc.1, periodic_prefix ⟨uv.1, uv.2, hc.2⟩ k⟩
  | inr m =>
    change InScope a ∧ Power (polynomialOfCoefficients a) m at hc
    exact fun k => ⟨hc.1, power_prefix hc.2 k⟩

private theorem certificate_re (hc : ComputablePred CertificateCheck) : REPred Certified := by
  classical
  let cert (n : ℕ) : (List Bool × List Bool) ⊕ ℕ := (Encodable.decode n).getD (Sum.inr 0)
  have hw : Computable cert := Computable.option_getD Computable.decode (Computable.const _)
  have ht : Computable (fun ak : List ℤ × ℕ => decide (CertificateCheck (ak.1, cert ak.2))) :=
    hc.decide.comp (Computable.fst.pair (hw.comp Computable.snd))
  let test (a : List ℤ) : ℕ →. Bool := fun n => Part.some (decide (CertificateCheck (a, cert n)))
  have hs : Partrec (fun a => Nat.rfind (test a)) := Partrec.rfind ht.partrec
  refine hs.dom_re.of_eq fun a => ?_
  constructor
  · intro h
    obtain ⟨n, hn, _⟩ := Nat.rfind_dom.mp h
    have hd : true = decide (CertificateCheck (a, cert n)) := Part.mem_some_iff.mp hn
    exact ⟨cert n, of_decide_eq_true hd.symm⟩
  · rintro ⟨c, hc'⟩
    apply Nat.rfind_dom.mpr
    have hcert : cert (Encodable.encode c) = c := by
      change (Encodable.decode (Encodable.encode c)).getD (Sum.inr 0) = c
      rw [Encodable.encodek]
      rfl
    refine ⟨Encodable.encode c, ?_, fun _ => Part.some_dom _⟩
    change true ∈ Part.some (decide (CertificateCheck (a, cert (Encodable.encode c))))
    simp [hcert, hc']

private theorem accepting_re
    (hp : REPred Certified)
    (he : REPred Exceptional) :
    REPred (fun a : List ℤ => ∀ k, Check (a, k)) := by
  unfold REPred at hp he
  obtain ⟨f, hf, hdom⟩ := Partrec.merge' hp he
  refine hf.dom_re.of_eq fun a => ?_
  rw [(hdom a).2]
  simp only [Part.assert, Part.some_dom, exists_prop, and_true]
  constructor
  · rintro (h | ⟨hs, _, h⟩)
    · exact certified_prefix h
    · exact fun k => ⟨hs, h k⟩
  · intro h
    by_cases hcert : Certified a
    · exact Or.inl hcert
    · exact Or.inr ⟨(h 0).1, hcert, fun k => (h k).2⟩

-- Both tests use only finite real algebraic conditions.
def H1 : Prop := ComputablePred (Sum.elim Check CertificateCheck)

-- This case consists of accepting inputs with neither finite certificate.
def H2 : Prop := REPred Exceptional

theorem main : H1 → H2 →
    OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  classical
  intro hfinite he
  obtain ⟨test, htest, hspec⟩ := ComputablePred.computable_iff.mp hfinite
  have hc : ComputablePred Check := ComputablePred.computable_iff.mpr
    ⟨fun x => test (Sum.inl x), htest.comp (Computable.sumInl.comp Computable.id), by
      funext x
      exact congrFun hspec (Sum.inl x)⟩
  have hd : ComputablePred CertificateCheck := ComputablePred.computable_iff.mpr
    ⟨fun x => test (Sum.inr x), htest.comp (Computable.sumInr.comp Computable.id), by
      funext x
      exact congrFun hspec (Sum.inr x)⟩
  have htest : Computable (fun ak : List ℤ × ℕ => decide (¬ Check ak)) := hc.not.decide
  let fail (a : List ℤ) := Nat.rfind (fun k => Part.some (decide (¬ Check (a, k))))
  have hfail : Partrec fail := Partrec.rfind htest.partrec
  have haccept := accepting_re (certificate_re hd) he
  unfold REPred at haccept
  have hzero := haccept.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨f, hf, hs⟩ := Partrec.merge' hfail hzero
  have total (a : List ℤ) : (f a).Dom := by
    apply (hs a).2.mpr
    by_cases ha : ∀ k, Check (a, k)
    · exact Or.inr ⟨ha, Part.some_dom _⟩
    · push Not at ha
      obtain ⟨k, hk⟩ := ha
      exact Or.inl (Nat.rfind_dom.mpr ⟨k, by simpa using hk, fun _ => Part.some_dom _⟩)
  refine ⟨fun a => (f a).get (total a), hf.of_eq_tot (fun a => ⟨total a, rfl⟩), ?_⟩
  intro a ha hb k
  rcases (hs a).1 _ ⟨total a, rfl⟩ with hn | hy
  · have hx := Nat.rfind_spec hn
    have hd : ¬ Check (a, (f a).get (total a)) := by simpa using hx
    exact (hd ⟨ha, hb⟩).elim
  · have hdom : ∃ _ : ∀ j, Check (a, j), (Part.some ()).Dom := hy.1
    obtain ⟨hall, _⟩ := hdom
    exact (hall k).2

end OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
