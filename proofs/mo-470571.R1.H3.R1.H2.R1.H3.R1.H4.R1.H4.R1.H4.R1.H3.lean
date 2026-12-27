import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3


open Polynomial
open scoped BigOperators

-- Credit: @bigdegenenergy

private def p (m : ℕ) : ℕ := (2 * m) ^ 4 + 1
private noncomputable def phi (k : ℕ) : ℤ := (cyclotomic (8 * k) ℤ).eval 2

private theorem exceptional_order (k r : ℕ) (hk : 0 < k) (hr : r.Prime)
    (hdvd : (r : ℤ) ∣ phi k) : ordCompl[r] (8 * k) ∣ r - 1 := by
  let : Fact r.Prime := ⟨hr⟩
  let d := ordCompl[r] (8 * k)
  let a := (8 * k).factorization r
  have hk8 : 8 * k ≠ 0 := by omega
  have he : r ^ a * d = 8 * k := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hdnd : ¬ r ∣ d := Nat.not_dvd_ordCompl hr hk8
  let : NeZero (d : ZMod r) := ⟨fun hz => hdnd ((ZMod.natCast_eq_zero_iff _ _).mp hz)⟩
  have hzPhi : (phi k : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have hzRoot : (cyclotomic (8 * k) (ZMod r)).IsRoot 2 := by
    rw [IsRoot.def]
    simpa [phi] using
      (cyclotomic.eval_apply (2 : ℤ) (8 * k) (Int.castRingHom (ZMod r))).trans hzPhi
  rw [← he] at hzRoot
  have hprim : IsPrimitiveRoot (2 : ZMod r) d :=
    isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hzRoot
  have hn : (2 : ZMod r) ≠ 0 := by
    intro hz
    have hh := hprim.pow_eq_one
    rw [hz, zero_pow (Nat.ordCompl_pos r hk8).ne'] at hh
    exact zero_ne_one hh
  change d ∣ r - 1
  rw [hprim.eq_orderOf]
  exact ZMod.orderOf_dvd_card_sub_one hn

private theorem phi_expand (k : ℕ) : phi k = (cyclotomic (2 * k) ℤ).eval 16 := by
  have h1 : expand ℤ 2 (cyclotomic (4 * k) ℤ) = cyclotomic (8 * k) ℤ := by
    have h := cyclotomic_expand_eq_cyclotomic Nat.prime_two
      (⟨2 * k, by ring⟩ : 2 ∣ 4 * k) ℤ
    simpa [show 4 * k * 2 = 8 * k by ring] using h
  have h2 : expand ℤ 2 (cyclotomic (2 * k) ℤ) = cyclotomic (4 * k) ℤ := by
    have h := cyclotomic_expand_eq_cyclotomic Nat.prime_two
      (⟨k, by ring⟩ : 2 ∣ 2 * k) ℤ
    simpa [show 2 * k * 2 = 4 * k by ring] using h
  unfold phi
  rw [← h1, expand_eval, ← h2, expand_eval]
  norm_num

private theorem phi_mod_sixteen (k : ℕ) (hk : 0 < k) : (phi k : ZMod 16) = 1 := by
  rw [phi_expand]
  have hcast : (cyclotomic (2 * k) (ZMod 16)).eval ((16 : ℤ) : ZMod 16) =
      Int.castRingHom (ZMod 16) ((cyclotomic (2 * k) ℤ).eval 16) :=
    cyclotomic.eval_apply (16 : ℤ) (2 * k) (Int.castRingHom (ZMod 16))
  change (Int.castRingHom (ZMod 16)) ((cyclotomic (2 * k) ℤ).eval 16) = 1
  rw [← hcast, show ((16 : ℤ) : ZMod 16) = 0 by decide +kernel,
    ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ (by omega)]

private theorem double_exceptional_order (k m r : ℕ) (hk : 0 < k) (ho : Odd k)
    (hr : r.Prime) (hrmin : 1000000 ≤ r) (he : phi k = (p m : ℤ) ^ 2 * r) :
    16 * ordCompl[r] k ∣ r - 1 := by
  let s := ordCompl[r] k
  have h8 : ordCompl[r] 8 = 8 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 8 hr).mpr (Or.inr fun h =>
      (show ¬ r ≤ 8 by omega) (Nat.le_of_dvd (by decide) h))
  have hod := exceptional_order k r hk hr (show (r : ℤ) ∣ phi k by rw [he]; exact dvd_mul_left _ _)
  rw [Nat.ordCompl_mul, h8] at hod
  have hPhi := phi_mod_sixteen k hk
  have hP : (p m : ZMod 16) = 1 := by
    unfold p
    push_cast
    rw [mul_pow, show (2 : ZMod 16) ^ 4 = 0 by decide +kernel, zero_mul, zero_add]
  rw [he] at hPhi
  push_cast at hPhi
  rw [hP, one_pow, one_mul] at hPhi
  have hr16 : 16 ∣ r - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hr.one_lt.le, Nat.cast_one, hPhi, sub_self]
  have hsOdd : Odd s := by
    refine Nat.not_even_iff_odd.mp fun h => (Nat.not_even_iff_odd.mpr ho) ?_
    exact even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp h) (Nat.ordCompl_dvd k r))
  have hcop : Nat.Coprime 16 s := by
    have h := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
      (Nat.not_even_iff_odd.mpr hsOdd) (even_iff_two_dvd.mpr hd)
    exact h.pow_left 4
  exact hcop.mul_dvd_of_dvd_of_dvd hr16 (dvd_trans (dvd_mul_left s 8) hod)

private theorem eval_cyclotomic_prime_power (n r a : ℕ) (hr : r.Prime) :
    (cyclotomic (n * r ^ (a + 1)) ℤ).eval 2 =
      (cyclotomic (n * r) ℤ).eval (2 ^ (r ^ a)) := by
  have h : expand ℤ (r ^ a) (cyclotomic (n * r) ℤ) = cyclotomic (n * r ^ (a + 1)) ℤ := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', expand_mul, ih]
      have hd : r ∣ n * r ^ (a + 1) := dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) n
      rw [cyclotomic_expand_eq_cyclotomic hr hd, mul_assoc, ← pow_succ]
  rw [← h, expand_eval]
def H1 : Prop :=
  ∀ s r x : ℕ, 0 < s → Odd s → r.Prime → 16 * s ∣ r - 1 → 2 ≤ x →
    ∃ (A B C : GaussianInt) (d : ℕ),
      B = A * C ∧
      C.norm = (cyclotomic (8 * (s * r)) ℤ).eval (x : ℤ) ∧
      (∃ z : ℤ, B ∣ (⟨z, 1⟩ : GaussianInt)) ∧
      0 < d ∧ d ≤ s ∧
      ‖(A : ℂ)‖ ≤ ((x : ℝ) ^ 2 + 1) ^ d ∧
      (((x : ℝ) ^ 2) ^ r - 1) ^ d ≤ ‖(B : ℂ)‖ ∧
      |(B : ℂ).im| ≤ d * ((((x : ℝ) ^ 2) ^ r + 1) ^ (d - 1))

def H2 : Prop :=
  ∀ (A B C : GaussianInt) (u r : ℕ), 2 ≤ u → 2 < r → (u ^ 2 + 1).Prime → r.Prime →
    B = A * C → C.norm = ((u ^ 2 + 1 : ℕ) : ℤ) ^ 2 * r →
    (∃ z : ℤ, B ∣ (⟨z, 1⟩ : GaussianInt)) →
    ∃ (T : GaussianInt) (e : ℤ),
      e ^ 2 = 1 ∧ B = T * (⟨u, e⟩ : GaussianInt) ^ 2 ∧ T.im ≠ 0 ∧
      T.norm = A.norm * r

def H3 : Prop :=
  ∀ (w r d u : ℕ) (A B T : GaussianInt) (e : ℤ),
    2 ≤ w → 1000000 ≤ r → 0 < d → 16 * d < r → 4 ≤ u →
    e ^ 2 = 1 → B = T * (⟨u, e⟩ : GaussianInt) ^ 2 →
    T.im ≠ 0 → T.norm = A.norm * r →
    ‖(A : ℂ)‖ ≤ ((w : ℝ) + 1) ^ d →
    ((w : ℝ) ^ r - 1) ^ d ≤ ‖(B : ℂ)‖ →
    |(B : ℂ).im| ≤ d * (((w : ℝ) ^ r + 1) ^ (d - 1)) → False

theorem main : H1 → H2 → H3 → OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 m k r q hr hrk _ hres
  obtain ⟨hm, _, hp, hko, hk, _, _, _, _, _, he, hmin, _, _, _, _, _, _⟩ := hres
  change (p m).Prime at hp
  change phi k = (p m : ℤ) ^ 2 * r at he
  have hrmin : 1000000 ≤ r := by exact_mod_cast hmin
  have hkpos : 0 < k := by omega
  let s := ordCompl[r] k
  have hspos : 0 < s := Nat.ordCompl_pos r hkpos.ne'
  have hsr : 16 * s ∣ r - 1 := double_exceptional_order k m r hkpos hko hr hrmin he
  have hsOdd : Odd s := by
    refine Nat.not_even_iff_odd.mp fun h => (Nat.not_even_iff_odd.mpr hko) ?_
    exact even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp h) (Nat.ordCompl_dvd k r))
  have hexp := hr.factorization_pos_of_dvd hkpos.ne' hrk
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hexp.ne'
  have hdecomp : k = s * r ^ (a + 1) := by
    have ht := Nat.ordProj_mul_ordCompl_eq_self k r
    change r ^ k.factorization r * s = k at ht
    rw [ha, mul_comm] at ht
    exact ht.symm
  let x : ℕ := 2 ^ (r ^ a)
  have hx : 2 ≤ x := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero a hr.ne_zero)))
  obtain ⟨A, B, C, d, hB, hC, hdiv, hd, hds, hA, hlow, him⟩ :=
    h1 s r x hspos hsOdd hr hsr hx
  have hidx : 8 * s * r ^ (a + 1) = 8 * k := by rw [hdecomp, mul_assoc]
  have hC' : C.norm = phi k := by
    rw [hC, ← Nat.mul_assoc]
    change (cyclotomic (8 * s * r) ℤ).eval ((x : ℕ) : ℤ) = _
    dsimp only [x]
    push_cast
    rw [← eval_cyclotomic_prime_power _ _ _ hr, hidx]
    rfl
  let u := (2 * m) ^ 2
  have hup : u ^ 2 + 1 = p m := by unfold u p; ring
  have hu : 4 ≤ u := by
    exact Nat.pow_le_pow_left (show 2 ≤ 2 * m by omega) 2
  obtain ⟨T, e, he2, hBT, hTim, hT⟩ := h2 A B C u r (by omega) (by omega) (by rwa [hup]) hr hB
    (by rw [hC', he, hup]) hdiv
  have hdr : 16 * d < r := by
    have := Nat.le_of_dvd (show 0 < r - 1 by omega) hsr
    omega
  have hw : 2 ≤ x ^ 2 := by
    have hb := Nat.pow_le_pow_left hx 2
    omega
  exact h3 (x ^ 2) r d u A B T e hw hrmin hd hdr hu he2 hBT hTim hT
    (by simpa only [Nat.cast_pow] using hA)
    (by simpa only [Nat.cast_pow] using hlow) (by simpa only [Nat.cast_pow] using him)



open Polynomial

private def iG : GaussianInt := ⟨0, 1⟩
private def point (x : ℕ) : GaussianInt := iG * (x : GaussianInt) ^ 2
private noncomputable def gaussEval (s x : ℕ) : GaussianInt :=
  (cyclotomic s GaussianInt).eval (point x)
private noncomputable def gaussNormalized (s x : ℕ) : GaussianInt :=
  star iG ^ s.totient * gaussEval s x

private theorem point_star (x : ℕ) : star (point x) = -point x := by
  unfold point
  rw [star_mul, star_pow, star_natCast, show star iG = -iG by decide +kernel]
  ring

private theorem point_pow_star (s x : ℕ) (ho : Odd s) :
    star (point x ^ s) = -(point x ^ s) := by
  rw [star_pow, point_star, ho.neg_pow]

private theorem point_norm (x : ℕ) : (point x).norm = (x : ℤ) ^ 4 := by
  unfold point
  rw [Zsqrtd.norm_mul, show iG.norm = 1 by decide +kernel, one_mul]
  change Zsqrtd.normMonoidHom (d := -1) ((x : GaussianInt) ^ 2) = _
  rw [map_pow]
  change (Zsqrtd.norm (x : GaussianInt)) ^ 2 = _
  rw [Zsqrtd.norm_natCast]
  ring

private theorem point_pow_sub_norm (s x : ℕ) (ho : Odd s) :
    (point x ^ s - 1).norm = (x : ℤ) ^ (4 * s) + 1 := by
  have hadd : (point x ^ s - 1).norm = (point x ^ s).norm + 1 := by
    apply (Int.cast_inj (α := GaussianInt)).mp
    push_cast
    rw [Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_eq_mul_conj, star_sub, star_one, point_pow_star _ _ ho]
    ring
  rw [hadd]
  change (Zsqrtd.normMonoidHom (d := -1)) (point x ^ s) + 1 = _
  rw [map_pow]
  change (point x).norm ^ s + 1 = _
  rw [point_norm, pow_mul]

private theorem gauss_norm_product (s x : ℕ) (hs : 0 < s) (ho : Odd s) :
    (∏ d ∈ s.divisors, (gaussEval d x).norm) = (x : ℤ) ^ (4 * s) + 1 := by
  have h := congrArg
    (fun f : GaussianInt[X] => (Zsqrtd.normMonoidHom (d := -1)) (f.eval (point x)))
    (prod_cyclotomic_eq_X_pow_sub_one hs GaussianInt)
  simp only [eval_prod, map_prod, eval_sub, eval_pow, eval_X, eval_one] at h
  simpa only [gaussEval,
    show ∀ z : GaussianInt, (Zsqrtd.normMonoidHom (d := -1)) z = z.norm from fun _ => rfl,
    point_pow_sub_norm s x ho] using h

private theorem eval_cyclotomic_eight (d x : ℕ) :
    (cyclotomic (8 * d) ℤ).eval (x : ℤ) = (cyclotomic (2 * d) ℤ).eval ((x : ℤ) ^ 4) := by
  have h1 := cyclotomic_expand_eq_cyclotomic Nat.prime_two
    (⟨2 * d, by ring⟩ : 2 ∣ 4 * d) ℤ
  have h2 := cyclotomic_expand_eq_cyclotomic Nat.prime_two
    (⟨d, by ring⟩ : 2 ∣ 2 * d) ℤ
  rw [show 4 * d * 2 = 8 * d by ring] at h1
  rw [show 2 * d * 2 = 4 * d by ring] at h2
  rw [← h1, expand_eval, ← h2, expand_eval, ← pow_mul]

private theorem prod_cyclotomic_two_mul_eval (k : ℕ) (hk : Odd k) (x : ℤ)
    (hx : 1 < x) :
    ∏ d ∈ k.divisors, (cyclotomic (2 * d) ℤ).eval (x : ℤ) = x ^ k + 1 := by
  have hkpos : 0 < k := by obtain ⟨j, rfl⟩ := hk; omega
  have hdiv_mul : (2 * k).divisors =
      k.divisors ∪ k.divisors.image (fun d => 2 * d) := by
    ext s
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hs, _⟩
      by_cases h2s : 2 ∣ s
      · right
        obtain ⟨d, rfl⟩ := h2s
        exact ⟨d, ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hs, by omega⟩, rfl⟩
      · left
        have hcop_s : Nat.Coprime s 2 := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          exact h2s
        exact ⟨hcop_s.dvd_of_dvd_mul_left hs, by omega⟩
    · rintro (⟨hdk, _⟩ | ⟨d, ⟨hdk, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hdk 2, by omega⟩
      · exact ⟨Nat.mul_dvd_mul_left 2 hdk, by omega⟩
  have hdisj : Disjoint k.divisors (k.divisors.image (fun d => 2 * d)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Nat.mem_divisors] at hs1
    rw [Finset.mem_image] at hs2
    obtain ⟨d, _, rfl⟩ := hs2
    exact (Nat.not_even_iff_odd.mpr hk)
      (even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right 2 d) hs1.1))
  have hprod_2k :
      ∏ s ∈ (2 * k).divisors, (cyclotomic s ℤ).eval (x : ℤ) = x ^ (2 * k) - 1 := by
    simpa [eval_prod] using congrArg (eval x)
      (prod_cyclotomic_eq_X_pow_sub_one (show 0 < 2 * k by omega) ℤ)
  have hprod_k :
      ∏ s ∈ k.divisors, (cyclotomic s ℤ).eval (x : ℤ) = x ^ k - 1 := by
    simpa [eval_prod] using congrArg (eval x) (prod_cyclotomic_eq_X_pow_sub_one hkpos ℤ)
  rw [hdiv_mul, Finset.prod_union hdisj, hprod_k,
    Finset.prod_image (fun a _ b _ hab => by omega)] at hprod_2k
  have hx1 : x ^ k - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hx hkpos.ne').ne'
  have hfac : x ^ (2 * k) - 1 = (x ^ k - 1) * (x ^ k + 1) := by
    rw [mul_comm 2 k, pow_mul]
    ring
  rw [hfac] at hprod_2k
  exact mul_left_cancel₀ hx1 hprod_2k

private theorem gauss_norm (s x : ℕ) (ho : Odd s) (hx : 2 ≤ x) :
    (gaussEval s x).norm = (cyclotomic (8 * s) ℤ).eval (x : ℤ) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have hs : 0 < s := by obtain ⟨j, rfl⟩ := ho; omega
    have hx4 : (1 : ℤ) < (x : ℤ) ^ 4 := one_lt_pow₀ (by exact_mod_cast (show 1 < x by omega)) (by decide)
    have hprod :
        (∏ d ∈ s.divisors, (cyclotomic (8 * d) ℤ).eval (x : ℤ)) = (x : ℤ) ^ (4 * s) + 1 := by
      simp_rw [eval_cyclotomic_eight]
      rw [prod_cyclotomic_two_mul_eval s ho _ hx4, pow_mul]
    have heq := (gauss_norm_product s x hs ho).trans hprod.symm
    rw [← Nat.insert_self_properDivisors hs.ne', Finset.prod_insert Nat.self_notMem_properDivisors,
      Finset.prod_insert Nat.self_notMem_properDivisors] at heq
    have hproper :
        (∏ d ∈ s.properDivisors, (gaussEval d x).norm) =
        ∏ d ∈ s.properDivisors, (cyclotomic (8 * d) ℤ).eval (x : ℤ) := by
      apply Finset.prod_congr rfl
      intro d hd
      obtain ⟨hds, hlt⟩ := Nat.mem_properDivisors.mp hd
      have hodd : Odd d := Nat.not_even_iff_odd.mp fun hev =>
        (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hds))
      exact ih d hlt hodd
    rw [hproper] at heq
    have hne : (∏ d ∈ s.properDivisors, (cyclotomic (8 * d) ℤ).eval (x : ℤ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro d hd
      exact (cyclotomic_pos' (8 * d) (show (1 : ℤ) < x by exact_mod_cast (show 1 < x by omega))).ne'
    exact mul_right_cancel₀ hne heq

private theorem gauss_eval_expand (s r x : ℕ) (hs : 0 < s) (hr : r.Prime)
    (hsr : 16 * s ∣ r - 1) :
    gaussNormalized s (x ^ r) = gaussNormalized s x * gaussEval (s * r) x := by
  have hnd : ¬ r ∣ s := by
    have hle := Nat.le_of_dvd (show 0 < r - 1 by have := hr.two_le; omega) hsr
    exact fun h => by have := Nat.le_of_dvd hs h; omega
  have hr4 : 4 ∣ r - 1 := dvd_trans (⟨4 * s, by ring⟩ : 4 ∣ 16 * s) hsr
  have hIr : iG ^ r = iG := by
    obtain ⟨j, hj⟩ := hr4
    rw [show r = 4 * j + 1 by have := hr.two_le; omega, pow_succ, pow_mul,
      show iG ^ 4 = 1 by decide +kernel, one_pow, one_mul]
  have hp : point x ^ r = point (x ^ r) := by
    simp only [point, mul_pow, hIr, Nat.cast_pow]
    rw [← pow_mul, ← pow_mul, mul_comm 2 r]
  have hw := congrArg (eval (point x)) (cyclotomic_expand_eq_cyclotomic_mul hr hnd GaussianInt)
  simp only [expand_eval, hp, eval_mul] at hw
  unfold gaussNormalized gaussEval
  rw [hw]
  ring

private theorem gauss_normalized_dvd (s x : ℕ) (_hs : 0 < s) (ho : Odd s) :
    ∃ z : ℤ, gaussNormalized s x ∣ (⟨z, 1⟩ : GaussianInt) := by
  have hdvd : gaussEval s x ∣ point x ^ s - 1 := by
    simpa only [gaussEval, eval_sub, eval_pow, eval_X, eval_one] using
      (eval_dvd (x := point x) (cyclotomic.dvd_X_pow_sub_one s GaussianInt))
  have hu : IsUnit (star iG ^ s.totient) := by
    apply IsUnit.pow
    apply (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) (star iG)).mp
    decide +kernel
  have hdvd' : gaussNormalized s x ∣ point x ^ s - 1 := by
    unfold gaussNormalized
    exact (hu.mul_left_dvd).mpr hdvd
  let V := point x ^ s
  have hre : V.re = 0 := by
    have h := congrArg (fun z : GaussianInt => z.re) (point_pow_star s x ho)
    change (star V).re = (-V).re at h
    simp only [Zsqrtd.re_star, Zsqrtd.re_neg] at h
    omega
  refine ⟨V.im, ?_⟩
  have he : (-iG) * (V - 1) = (⟨V.im, 1⟩ : GaussianInt) := by
    ext <;> simp [iG, Zsqrtd.re_mul, Zsqrtd.im_mul, hre, Zsqrtd.re_sub, Zsqrtd.im_sub]
  rw [← he]
  exact dvd_mul_of_dvd_right hdvd' _

private theorem norm_product_bounds (S : Finset ℂ) (f : ℂ → ℂ)
    (hf : ∀ z ∈ S, ‖f z‖ = 1) (v : ℝ) (hv : 1 ≤ v) :
    (v - 1) ^ S.card ≤ ‖∏ z ∈ S, ((v : ℂ) - f z)‖ ∧
    ‖∏ z ∈ S, ((v : ℂ) - f z)‖ ≤ (v + 1) ^ S.card := by
  have hz : ‖(v : ℂ)‖ = v := by simp [abs_of_nonneg (by linarith : 0 ≤ v)]
  rw [norm_prod, ← Finset.prod_const, ← Finset.prod_const]
  constructor
  · refine Finset.prod_le_prod (fun _ _ => by linarith) fun z hz' => ?_
    have h' := norm_add_le ((v : ℂ) - f z) (f z)
    rw [sub_add_cancel, hz, hf z hz'] at h'
    linarith
  · refine Finset.prod_le_prod (fun _ _ => by positivity) fun z hz' => ?_
    simpa only [hz, hf z hz'] using norm_sub_le (v : ℂ) (f z)

private theorem norm_product_error (S : Finset ℂ) (f : ℂ → ℂ)
    (hf : ∀ z ∈ S, ‖f z‖ = 1) (v : ℝ) (hv : 1 ≤ v) :
    ‖(∏ z ∈ S, ((v : ℂ) - f z)) - (v : ℂ) ^ S.card‖ ≤
      S.card * (v + 1) ^ (S.card - 1) := by
  classical
  have hvabs : ‖(v : ℂ)‖ = v := by simp [abs_of_nonneg (by linarith : 0 ≤ v)]
  induction S using Finset.induction_on with
  | empty => simp
  | insert z S hz ih =>
    have hS : ∀ u ∈ S, ‖f u‖ = 1 := fun u hu => hf u (Finset.mem_insert_of_mem hu)
    have hnorm := (norm_product_bounds S f hS v hv).2
    have herror := ih hS
    let Q : ℂ := ∏ u ∈ S, ((v : ℂ) - f u)
    change ‖Q - (v : ℂ) ^ S.card‖ ≤ S.card * (v + 1) ^ (S.card - 1) at herror
    change ‖Q‖ ≤ (v + 1) ^ S.card at hnorm
    rw [Finset.prod_insert hz, Finset.card_insert_of_notMem hz,
      Nat.add_sub_cancel, pow_succ']
    change ‖((v : ℂ) - f z) * Q - (v : ℂ) * (v : ℂ) ^ S.card‖ ≤ _
    have hEq : ((v : ℂ) - f z) * Q - (v : ℂ) * (v : ℂ) ^ S.card =
        (v : ℂ) * (Q - (v : ℂ) ^ S.card) - f z * Q := by ring
    rw [hEq]
    have htri := norm_sub_le ((v : ℂ) * (Q - (v : ℂ) ^ S.card)) (f z * Q)
    rw [norm_mul, norm_mul, hvabs, hf z (Finset.mem_insert_self z S), one_mul] at htri
    refine htri.trans ?_
    have hstep : v * ((S.card : ℝ) * (v + 1) ^ (S.card - 1)) ≤
        S.card * (v + 1) ^ S.card := by
      by_cases hzero : S.card = 0
      · simp [hzero]
      · calc
          v * ((S.card : ℝ) * (v + 1) ^ (S.card - 1))
              ≤ (v + 1) * ((S.card : ℝ) * (v + 1) ^ (S.card - 1)) := by
                gcongr <;> linarith
          _ = S.card * (v + 1) ^ S.card := by
            rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ S.card)]
    push_cast
    calc
      v * ‖Q - (v : ℂ) ^ S.card‖ + ‖Q‖
          ≤ v * ((S.card : ℝ) * (v + 1) ^ (S.card - 1)) + (v + 1) ^ S.card :=
            add_le_add (mul_le_mul_of_nonneg_left herror (by linarith)) hnorm
      _ ≤ (S.card : ℝ) * (v + 1) ^ S.card + (v + 1) ^ S.card := add_le_add_left hstep _
      _ = ((S.card : ℝ) + 1) * (v + 1) ^ S.card := by ring

private theorem normalized_roots (s x : ℕ) (hs : 0 < s) :
    (gaussNormalized s x : ℂ) =
      ∏ z ∈ primitiveRoots s ℂ, (((x : ℂ) ^ 2) - (-Complex.I) * z) := by
  have hi : GaussianInt.toComplex iG = Complex.I := by simp [iG, GaussianInt.toComplex_def]
  have his : GaussianInt.toComplex (star iG) = -Complex.I := by
    simp [hi, GaussianInt.toComplex_star]
  have h := (cyclotomic.eval_apply (point x) s GaussianInt.toComplex).symm
  unfold gaussNormalized gaussEval
  change GaussianInt.toComplex (_ * _) = _
  rw [map_mul, map_pow, his, h]
  have hpoint : GaussianInt.toComplex (point x) = Complex.I * (x : ℂ) ^ 2 := by
    simp [point, hi]
  rw [hpoint, cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp s hs.ne')]
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [← Complex.card_primitiveRoots, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  calc
    -Complex.I * (Complex.I * (x : ℂ) ^ 2 - z)
        = -(Complex.I ^ 2) * (x : ℂ) ^ 2 - (-Complex.I) * z := by ring
    _ = _ := by simp [Complex.I_sq]

private theorem gaussian_estimates (s x : ℕ) (hs : 0 < s) (hx : 2 ≤ x) :
    ((x : ℝ) ^ 2 - 1) ^ s.totient ≤ ‖(gaussNormalized s x : ℂ)‖ ∧
    ‖(gaussNormalized s x : ℂ)‖ ≤ ((x : ℝ) ^ 2 + 1) ^ s.totient ∧
    |(gaussNormalized s x : ℂ).im| ≤
      s.totient * (((x : ℝ) ^ 2 + 1) ^ (s.totient - 1)) := by
  let S := primitiveRoots s ℂ
  let f : ℂ → ℂ := fun z => -Complex.I * z
  let v : ℝ := (x : ℝ) ^ 2
  have hv : 1 ≤ v := by
    have h : (2 : ℝ) ≤ x := by exact_mod_cast hx
    dsimp only [v]
    nlinarith only [h, sq_nonneg ((x : ℝ) - 2)]
  have hf : ∀ z ∈ S, ‖f z‖ = 1 := by
    intro z hz
    have hroot := (mem_primitiveRoots hs).mp hz
    simp [f, hroot.norm'_eq_one hs.ne']
  have hcard : S.card = s.totient := Complex.card_primitiveRoots s
  have heval : (gaussNormalized s x : ℂ) = ∏ z ∈ S, ((v : ℂ) - f z) := by
    simpa [S, f, v] using normalized_roots s x hs
  have hb := norm_product_bounds S f hf v hv
  have he := norm_product_error S f hf v hv
  rw [← heval, hcard] at hb he
  refine ⟨hb.1, hb.2, ?_⟩
  have hIm := Complex.abs_im_le_norm ((gaussNormalized s x : ℂ) - (v : ℂ) ^ s.totient)
  rw [← Complex.ofReal_pow, Complex.sub_im, Complex.ofReal_im, sub_zero] at hIm
  rw [← Complex.ofReal_pow] at he
  exact hIm.trans he

private theorem gaussian_polynomial (s r x : ℕ) (hs : 0 < s) (ho : Odd s)
    (hr : r.Prime) (hsr : 16 * s ∣ r - 1) (hx : 2 ≤ x) :
    ∃ (A B C : GaussianInt) (d : ℕ),
      B = A * C ∧ C.norm = (cyclotomic (8 * (s * r)) ℤ).eval (x : ℤ) ∧
      (∃ z : ℤ, B ∣ (⟨z, 1⟩ : GaussianInt)) ∧
      0 < d ∧ d ≤ s ∧
      ‖(A : ℂ)‖ ≤ ((x : ℝ) ^ 2 + 1) ^ d ∧
      (((x : ℝ) ^ 2) ^ r - 1) ^ d ≤ ‖(B : ℂ)‖ ∧
      |(B : ℂ).im| ≤ d * ((((x : ℝ) ^ 2) ^ r + 1) ^ (d - 1)) := by
  have hsmall := gaussian_estimates s x hs hx
  have hxx : x ≤ x ^ r := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (show 0 < x by omega) (show 1 ≤ r from hr.one_lt.le))
  have hx' : 2 ≤ x ^ r := hx.trans hxx
  have hbig := gaussian_estimates s (x ^ r) hs hx'
  have hswitch : ((x : ℝ) ^ r) ^ 2 = ((x : ℝ) ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm r]
  refine ⟨gaussNormalized s x, gaussNormalized s (x ^ r), gaussEval (s * r) x, s.totient,
    gauss_eval_expand s r x hs hr hsr,
    gauss_norm (s * r) x (ho.mul (hr.odd_of_ne_two ?_)) hx,
    gauss_normalized_dvd s (x ^ r) hs ho, Nat.totient_pos.mpr hs, Nat.totient_le s, hsmall.2.1,
    ?_, ?_⟩
  · intro h
    rw [h] at hsr
    have := Nat.le_of_dvd (by decide : 0 < 2 - 1) hsr
    omega
  · simpa only [Nat.cast_pow, hswitch] using hbig.1
  · simpa only [Nat.cast_pow, hswitch] using hbig.2.2


private theorem prime_of_norm_prime (D : GaussianInt) (l : ℕ) (hl : l.Prime)
    (hD : D.norm = l) : Prime D := by
  apply irreducible_iff_prime.mp
  refine ⟨fun hunit => hl.ne_one ?_, fun a b hab => ?_⟩
  · have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) D).mpr hunit
    rw [hD] at h
    exact_mod_cast h
  · have hn : (l : ℤ) = a.norm * b.norm := by rw [← hD, hab, Zsqrtd.norm_mul]
    have hnat : l = a.norm.natAbs * b.norm.natAbs := by
      simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hn
    rcases (Nat.dvd_prime hl).mp (show a.norm.natAbs ∣ l by rw [hnat]; exact dvd_mul_right _ _)
      with ha | ha
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
    · rw [ha] at hnat
      have hb : b.norm.natAbs = 1 := by
        have hm : l * 1 = l * b.norm.natAbs := by simpa only [mul_one] using hnat
        exact (mul_left_cancel₀ hl.ne_zero hm).symm
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)

private theorem star_dvd_star {a b : GaussianInt} (h : a ∣ b) : star a ∣ star b :=
  map_dvd (starRingEnd GaussianInt) h

private theorem norm_dvd {a b : GaussianInt} (h : a ∣ b) : a.norm ∣ b.norm :=
  map_dvd Zsqrtd.normMonoidHom h

private theorem no_shared_factor (B D : GaussianInt) (l : ℕ) (hl : l.Prime)
    (hl2 : 2 < l) (hn : D.norm = l) (hdiv : ∃ z : ℤ, B ∣ (⟨z, 1⟩ : GaussianInt))
    (hb : D ∣ B) (hbs : D ∣ star B) : False := by
  obtain ⟨z, hz⟩ := hdiv
  have hpos := dvd_trans hb hz
  have hneg := dvd_trans hbs (star_dvd_star hz)
  have hsub := dvd_sub hpos hneg
  have he : (⟨z, 1⟩ : GaussianInt) - star (⟨z, 1⟩ : GaussianInt) = ⟨0, 2⟩ := by
    ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star] <;> ring
  rw [he] at hsub
  have h := norm_dvd hsub
  rw [hn] at h
  have h4 : l ∣ 4 := by
    have hg : (⟨0, 2⟩ : GaussianInt).norm = 4 := by decide +kernel
    rw [hg] at h
    exact_mod_cast h
  have h2 := hl.dvd_of_dvd_pow (show l ∣ 2 ^ 2 from h4)
  exact (not_le_of_gt hl2) (Nat.le_of_dvd (by decide) h2)

private theorem gaussian_factor (A B C : GaussianInt) (u r : ℕ)
    (hu : 2 ≤ u) (hr2 : 2 < r) (hp : (u ^ 2 + 1).Prime) (hr : r.Prime)
    (hB : B = A * C) (hC : C.norm = ((u ^ 2 + 1 : ℕ) : ℤ) ^ 2 * r)
    (hdiv : ∃ z : ℤ, B ∣ (⟨z, 1⟩ : GaussianInt)) :
    ∃ (T : GaussianInt) (e : ℤ),
      e ^ 2 = 1 ∧ B = T * (⟨u, e⟩ : GaussianInt) ^ 2 ∧ T.im ≠ 0 ∧
      T.norm = A.norm * r := by
  let P : GaussianInt := ⟨u, 1⟩
  have hPnorm : P.norm = ((u ^ 2 + 1 : ℕ) : ℤ) := by
    simp [P, Zsqrtd.norm, pow_two]
  have hPprime := prime_of_norm_prime P _ hp hPnorm
  have hPpow : P ^ 2 ∣ C * star C := by
    have hprod : C * star C = (P * star P) ^ 2 * (r : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj C, hC, ← hPnorm, Int.cast_mul, Int.cast_pow,
        Zsqrtd.norm_eq_mul_conj P]
      rfl
    rw [hprod, mul_pow, mul_assoc]
    exact dvd_mul_right (P ^ 2) _
  have hCB : C ∣ B := hB ▸ dvd_mul_left _ _
  have pick (e : ℤ) (he : e ^ 2 = 1) (hd : (⟨u, e⟩ : GaussianInt) ^ 2 ∣ C) :
      ∃ (T : GaussianInt) (e : ℤ),
        e ^ 2 = 1 ∧ B = T * (⟨u, e⟩ : GaussianInt) ^ 2 ∧ T.im ≠ 0 ∧
        T.norm = A.norm * r := by
    let Q : GaussianInt := ⟨u, e⟩
    obtain ⟨E, hE⟩ := hd
    have hQnorm : Q.norm = ((u ^ 2 + 1 : ℕ) : ℤ) := by
      simp [Q, Zsqrtd.norm, pow_two] at he ⊢
      omega
    have hEnorm : E.norm = r := by
      have hn := congrArg (Zsqrtd.normMonoidHom (d := -1)) hE
      change C.norm = (Q ^ 2 * E).norm at hn
      rw [hC, Zsqrtd.norm_mul, pow_two Q, Zsqrtd.norm_mul, ← pow_two Q.norm, hQnorm] at hn
      exact mul_left_cancel₀ (by positivity : (((u ^ 2 + 1 : ℕ) : ℤ) ^ 2) ≠ 0) hn.symm
    let T := A * E
    have hBT : B = T * Q ^ 2 := by
      rw [hB, hE]
      change A * (Q ^ 2 * E) = A * E * Q ^ 2
      ring
    have hTim : T.im ≠ 0 := by
      intro hzero
      have hreal : star T = T := by
        ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star, hzero]
      have hET : E ∣ T := dvd_mul_left _ _
      have hTB : T ∣ B := hBT ▸ dvd_mul_right _ _
      have hEB := hET.trans hTB
      have hEsT := star_dvd_star hET
      rw [hreal] at hEsT
      have hEsB := hEsT.trans hTB
      have hEsBs := star_dvd_star hEB
      exact no_shared_factor B (star E) r hr hr2 (by simpa [Zsqrtd.norm_conj] using hEnorm)
        hdiv hEsB hEsBs
    exact ⟨T, e, he, hBT, hTim, by simp [T, hEnorm]⟩
  by_cases hPC : P ∣ C
  · have hn : ¬ P ∣ star C := fun hPs =>
      no_shared_factor B P _ hp (by
        have := Nat.pow_le_pow_left hu 2
        omega) hPnorm hdiv (hPC.trans hCB) (hPs.trans (star_dvd_star hCB))
    exact pick 1 (by norm_num) (hPprime.pow_dvd_of_dvd_mul_right 2 hn hPpow)
  · have hs := star_dvd_star (hPprime.pow_dvd_of_dvd_mul_left 2 hPC hPpow)
    have hsp : star P = (⟨u, -1⟩ : GaussianInt) := by
      ext <;> simp [P, Zsqrtd.re_star, Zsqrtd.im_star]
    rw [star_pow, hsp, star_star] at hs
    exact pick (-1) (by norm_num) hs


private theorem exponential_budget (w r : ℕ) (hw : 2 ≤ w) (hr : 1000000 ≤ r) :
    (128 : ℝ) * (r : ℝ) ^ 3 ≤ (w : ℝ) ^ (r / 2) := by
  have step (b : ℕ) (hb : 30 ≤ b) : 128 * (2 * b + 1) ^ 3 ≤ 2 ^ b := by
    induction b, hb using Nat.le_induction with
    | base => decide +kernel
    | succ b hb ih =>
      have h := Nat.pow_le_pow_left (show 4 * (2 * (b + 1) + 1) ≤ 5 * (2 * b + 1) by omega) 3
      simp only [mul_pow] at h
      norm_num at h
      rw [show (2 : ℕ) ^ (b + 1) = 2 ^ b * 2 from pow_succ _ _]
      omega
  have hmax : r ≤ 2 * (r / 2) + 1 := by omega
  have hNat : 128 * r ^ 3 ≤ w ^ (r / 2) :=
    ((Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hmax 3)).trans
      (step _ (by omega))).trans (Nat.pow_le_pow_left hw _)
  exact_mod_cast hNat

private theorem gaussian_bound (w r d u : ℕ) (A B T : GaussianInt) (e : ℤ)
    (hw : 2 ≤ w) (hr : 1000000 ≤ r) (hd : 0 < d) (hdr : 16 * d < r)
    (hu : 4 ≤ u) (he : e ^ 2 = 1)
    (hBT : B = T * (⟨u, e⟩ : GaussianInt) ^ 2)
    (hTim : T.im ≠ 0) (hTnorm : T.norm = A.norm * r)
    (hA : ‖(A : ℂ)‖ ≤ ((w : ℝ) + 1) ^ d)
    (hB : ((w : ℝ) ^ r - 1) ^ d ≤ ‖(B : ℂ)‖)
    (hIm : |(B : ℂ).im| ≤ d * (((w : ℝ) ^ r + 1) ^ (d - 1))) : False := by
  let W : ℝ := w
  let Y : ℝ := W ^ r
  let U : ℝ := u
  let t : ℝ := ‖(T : ℂ)‖
  let P := U ^ 2 + 1
  have hW : 2 ≤ W := by
    change (2 : ℝ) ≤ (w : ℝ)
    exact_mod_cast hw
  have hU : 4 ≤ U := by
    change (4 : ℝ) ≤ (u : ℝ)
    exact_mod_cast hu
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have ht0 : 0 < t := by
    have hne : T ≠ 0 := fun h => hTim (by simp [h, Zsqrtd.im_zero])
    exact norm_pos_iff.mpr (by simpa using hne)
  have hP0 : 0 < P := by positivity
  have hY : 2 ≤ Y := by
    have hbase : W ^ 1 ≤ W ^ r := pow_le_pow_right₀ (by linarith) (by omega)
    simpa only [pow_one, Y] using hW.trans (by simpa only [pow_one] using hbase)
  have hbgt := exponential_budget w r hw hr
  have htSq : t ^ 2 = ‖(A : ℂ)‖ ^ 2 * (r : ℝ) := by
    simp only [t, Complex.sq_norm, ← GaussianInt.intCast_real_norm]
    exact_mod_cast hTnorm
  have htR : t ≤ (r : ℝ) * ‖(A : ℂ)‖ := by
    apply (sq_le_sq₀ ht0.le (by positivity)).mp
    rw [htSq, mul_pow, mul_comm (‖(A : ℂ)‖ ^ 2)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [hR, mul_nonneg (sub_nonneg.mpr hR) (show (0 : ℝ) ≤ r by positivity)]
  have htW : t ≤ (r : ℝ) * W ^ (2 * d) := by
    refine htR.trans (mul_le_mul_of_nonneg_left (hA.trans ?_) (by positivity))
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith only [hW, sq_nonneg (W - 2)]) d
  have hcomplex_norm : ‖(B : ℂ)‖ = t * P := by
    have heR : (e : ℝ) ^ 2 = 1 := by exact_mod_cast he
    rw [hBT]
    change ‖GaussianInt.toComplex (T * (⟨u, e⟩ : GaussianInt) ^ 2)‖ = _
    rw [map_mul, map_pow, norm_mul, norm_pow]
    congr 1
    rw [Complex.sq_norm, GaussianInt.toComplex_def₂, Complex.normSq_apply]
    change U * U + (e : ℝ) * e = P
    nlinarith only [heR]
  have hYpow : Y ^ d ≤ ‖(B : ℂ)‖ * (2 : ℝ) ^ d := by
    calc
      Y ^ d ≤ ((Y - 1) * 2) ^ d :=
        pow_le_pow_left₀ (by linarith) (by linarith) d
      _ = (Y - 1) ^ d * (2 : ℝ) ^ d := mul_pow _ _ _
      _ ≤ ‖(B : ℂ)‖ * (2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hB (by positivity)
  have hW1 : 1 ≤ W := by linarith
  have h2d : (2 : ℝ) ^ d ≤ W ^ d := pow_le_pow_left₀ (by norm_num) hW d
  have hdR : (d : ℝ) ≤ r := by exact_mod_cast (show d ≤ r by omega)
  have hdr8 : (8 : ℝ) * d * r ≤ 128 * (r : ℝ) ^ 3 := by
    have hh := mul_le_mul_of_nonneg_right hdR (by positivity : (0 : ℝ) ≤ r)
    have hrr := mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg (r : ℝ))
    nlinarith only [hh, hrr, sq_nonneg (r : ℝ)]
  have hImBudget : 8 * (d : ℝ) * t * (2 : ℝ) ^ d * (2 : ℝ) ^ d ≤ Y := by
    calc
      8 * (d : ℝ) * t * (2 : ℝ) ^ d * (2 : ℝ) ^ d
          ≤ 8 * (d : ℝ) * ((r : ℝ) * W ^ (2 * d)) * W ^ d * W ^ d := by
            gcongr
      _ = (8 * (d : ℝ) * r) * W ^ (4 * d) := by
        rw [show 4 * d = 2 * d + d + d by omega, pow_add, pow_add]
        ring
      _ ≤ W ^ (r / 2) * W ^ (4 * d) :=
        mul_le_mul_of_nonneg_right (hdr8.trans hbgt) (by positivity)
      _ ≤ Y := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hW1 (by omega)
  have hImBound : 8 * |(B : ℂ).im| ≤ P := by
    have hPre : 8 * |(B : ℂ).im| * t * (2 : ℝ) ^ d ≤ Y ^ d := by
      have hbd : (Y + 1) ^ (d - 1) ≤ (2 : ℝ) ^ d * Y ^ (d - 1) := by
        calc
          (Y + 1) ^ (d - 1) ≤ (2 * Y) ^ (d - 1) :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
          _ = (2 : ℝ) ^ (d - 1) * Y ^ (d - 1) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ d * Y ^ (d - 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1))
              (pow_nonneg (by linarith) _)
      calc
        8 * |(B : ℂ).im| * t * (2 : ℝ) ^ d
            ≤ 8 * ((d : ℝ) * (Y + 1) ^ (d - 1)) * t * (2 : ℝ) ^ d := by gcongr
        _ ≤ 8 * ((d : ℝ) * (2 ^ d * Y ^ (d - 1))) * t * 2 ^ d := by gcongr
        _ = (8 * (d : ℝ) * t * 2 ^ d * 2 ^ d) * Y ^ (d - 1) := by ring
        _ ≤ Y * Y ^ (d - 1) := mul_le_mul_of_nonneg_right hImBudget (by positivity)
        _ = Y ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
    have hh := hPre.trans hYpow
    rw [hcomplex_norm] at hh
    have hh' := le_of_mul_le_mul_right hh (by positivity : (0 : ℝ) < 2 ^ d)
    rw [mul_comm t P] at hh'
    exact le_of_mul_le_mul_right hh' ht0
  have hTCube : 128 * t ^ 3 ≤ ‖(B : ℂ)‖ := by
    have hPre : 128 * t ^ 3 * (2 : ℝ) ^ d ≤ Y ^ d := by
      calc
        128 * t ^ 3 * (2 : ℝ) ^ d ≤ 128 * ((r : ℝ) * W ^ (2 * d)) ^ 3 * W ^ d := by
          gcongr
        _ = (128 * (r : ℝ) ^ 3) * W ^ (7 * d) := by
          rw [mul_pow, ← pow_mul, show 7 * d = (2 * d) * 3 + d by omega, pow_add]
          ring
        _ ≤ W ^ (r / 2) * W ^ (7 * d) :=
          mul_le_mul_of_nonneg_right hbgt (by positivity)
        _ ≤ Y ^ d := by
          rw [← pow_add, ← pow_mul]
          refine pow_le_pow_right₀ hW1 ((show r / 2 + 7 * d ≤ r by omega).trans ?_)
          simpa only [mul_one] using Nat.mul_le_mul_left r (show 1 ≤ d by omega)
    exact le_of_mul_le_mul_right (hPre.trans hYpow) (by positivity)
  have hTSq : 128 * t ^ 2 ≤ P := by
    rw [hcomplex_norm] at hTCube
    apply le_of_mul_le_mul_right _ ht0
    calc
      (128 * t ^ 2) * t = 128 * t ^ 3 := by ring
      _ ≤ t * P := hTCube
      _ = P * t := mul_comm _ _
  have htU : 8 * t ≤ U := by
    apply (sq_le_sq₀ (by positivity) (by linarith)).mp
    nlinarith only [hTSq, show P = U ^ 2 + 1 from rfl, hU, sq_nonneg (U - 4)]
  have hTi : (1 : ℝ) ≤ |(T : ℂ).im| := by
    rw [← GaussianInt.intCast_im]
    have hpos : (0 : ℤ) < |T.im| := abs_pos.mpr hTim
    exact_mod_cast (show (1 : ℤ) ≤ |T.im| by omega)
  have hTr : |(T : ℂ).re| ≤ t := Complex.abs_re_le_norm _
  have heAbs : |(e : ℝ)| = 1 := by
    have heR : (e : ℝ) ^ 2 = 1 := by exact_mod_cast he
    have hh : |(e : ℝ)| ^ 2 = 1 := by simpa only [sq_abs] using heR
    nlinarith only [hh, abs_nonneg (e : ℝ)]
  have him : (B : ℂ).im =
      (T : ℂ).im * (U ^ 2 - 1) + (T : ℂ).re * (2 * U * (e : ℝ)) := by
    rw [hBT]
    change (GaussianInt.toComplex (T * (⟨u, e⟩ : GaussianInt) ^ 2)).im = _
    rw [map_mul, map_pow, pow_two]
    simp only [Complex.mul_im, Complex.mul_re, GaussianInt.re_toComplex,
      GaussianInt.im_toComplex, Int.cast_natCast]
    have heR : (e : ℝ) ^ 2 = 1 := by exact_mod_cast he
    change _ = _
    nlinarith only [show (T : ℂ).im * ((e : ℝ) ^ 2 - 1) = 0 by rw [heR, sub_self, mul_zero]]
  have hUi : 0 ≤ U ^ 2 - 1 := by nlinarith only [hU, sq_nonneg (U - 4)]
  have hImT : U ^ 2 - 1 ≤ |(B : ℂ).im| + t * (2 * U) := by
    have hh : (T : ℂ).im * (U ^ 2 - 1) =
        (B : ℂ).im - (T : ℂ).re * (2 * U * (e : ℝ)) := by linarith only [him]
    calc
      U ^ 2 - 1 ≤ |(T : ℂ).im| * (U ^ 2 - 1) := le_mul_of_one_le_left hUi hTi
      _ = |(T : ℂ).im * (U ^ 2 - 1)| := by rw [abs_mul, abs_of_nonneg hUi]
      _ ≤ |(B : ℂ).im| + |(T : ℂ).re * (2 * U * (e : ℝ))| := by
        rw [hh]
        exact abs_sub _ _
      _ ≤ |(B : ℂ).im| + t * (2 * U) := by
        have hU0 : 0 ≤ 2 * U := by linarith
        rw [abs_mul, abs_mul (2 * U), heAbs, mul_one, abs_of_nonneg hU0]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hTr hU0) _
  have hh := mul_le_mul_of_nonneg_right htU (show (0 : ℝ) ≤ 2 * U by linarith)
  nlinarith only [hImT, hImBound, hh, show P = U ^ 2 + 1 from rfl, hU, sq_nonneg (U - 4)]


end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3.main OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3.gaussian_polynomial
    OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3.gaussian_factor OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3.gaussian_bound
