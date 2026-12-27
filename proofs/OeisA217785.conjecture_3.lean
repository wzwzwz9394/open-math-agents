import FormalConjectures.OEIS.«217785»

/-
SPDX-License-Identifier: Apache-2.0
Adapted from @kamyururi's Lean formalization (Goldbach PR 11746), archived by
OurGoldbachProofs under the Apache License 2.0, reproduced below.
https://github.com/OurGoldbachProofs/zhi-wei-sun-conjectures/tree/b91c537bd7e024e829f2de4cfc4220640de391c1/Conjectures/Oeis
Original files: A217785Goal3/Shells.lean, A217785Goal3/Bounds.lean, A217785Goal3.lean.
Changes for OMA: combine the three modules, use the upstream polyS throughout
the polynomial argument, and target OeisA217785.conjecture_3 directly.
The conditional and product lemmas and Taylor computations are ported to
the pinned version of Mathlib.
The mathematical strategy is due to TheSil (https://github.com/TheSil/mse_3218248).
-/

/-
A217785, local argument. We compute the clipped valuation profile by
Gauss norms and recover exact inter-root shells by second differences.
An integrality obstruction for the two colors, supplemented by a derivative
bound in the binary exceptional case, controls the inter-color energy.
-/

noncomputable section
namespace ShortSeries
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def vp (x : PadicAlgCl p) : ℝ := -Real.log ‖x‖ / Real.log p

lemma logP (p : ℕ) [h : Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast h.out.one_lt)

lemma vp_mul {x y : PadicAlgCl p} (hx : x ≠ 0) (hy : y ≠ 0) :
    vp (x*y) = vp x + vp y := by
  rw [vp, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy), vp, vp]
  ring

lemma vp_pow (x : PadicAlgCl p) (n : ℕ) :
    vp (x^n) = n * vp x := by
  rw [vp, norm_pow, Real.log_pow, vp]
  ring

lemma vp_nonneg {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1) : 0 ≤ vp x :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hx)) (logP p).le

lemma vp_eq_zero {x : PadicAlgCl p} (hx : ‖x‖ = 1) : vp x = 0 := by
  simp [vp, hx]

lemma vp_lt {x y : PadicAlgCl p} (hy : y ≠ 0) (h : ‖y‖ < ‖x‖) : vp x < vp y :=
  (div_lt_div_iff_of_pos_right (logP p)).mpr
    (neg_lt_neg (Real.log_lt_log (norm_pos_iff.mpr hy) h))

lemma nat_norm_lt_one (n : ℕ) :
    ‖(n : PadicAlgCl p)‖ < 1 ↔ p ∣ n := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_natCast_lt_one_iff]

lemma vp_p (p : ℕ) [h : Fact p.Prime] : vp (p : PadicAlgCl p) = 1 := by
  rw [vp, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_p, Real.log_inv, neg_neg, div_self (logP p).ne']

lemma norm_sub (x y : PadicAlgCl p) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using PadicAlgCl.isNonarchimedean p x (-y)

lemma norm_sub_eq {x y : PadicAlgCl p} (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  refine le_antisymm ((norm_sub _ _).trans (max_le le_rfl h.le)) ?_
  have t := PadicAlgCl.isNonarchimedean p (x-y) y
  rw [sub_add_cancel] at t
  exact (le_max_iff.mp t).resolve_right h.not_ge

lemma norm_unity {ζ : PadicAlgCl p} {m : ℕ} (hm : m ≠ 0) (h : ζ ^ m = 1) : ‖ζ‖ = 1 :=
  (pow_left_inj₀ (norm_nonneg ζ) zero_le_one hm).mp (by rw [← norm_pow, h, norm_one, one_pow])

lemma norm_adjoin {ζ x : PadicAlgCl p} (hz : ‖ζ‖ = 1)
    (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p))) : ‖x‖ ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx, hz]
  | algebraMap r =>
    change ‖(r : PadicAlgCl p)‖ ≤ 1
    exact IsUltrametricDist.norm_intCast_le_one _ _
  | add x y hx hy ix iy =>
    exact (PadicAlgCl.isNonarchimedean p x y).trans (max_le ix iy)
  | mul x y hx hy ix iy =>
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ix (norm_nonneg y)).trans (by simpa using iy)

lemma frob_adjoin {ζ x : PadicAlgCl p} {k : ℕ} (hz : ζ ^ p ^ k = ζ)
    (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p))) :
    ∃ y ∈ Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p)), x ^ p ^ k - x = p*y := by
  let S := Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p))
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨0, S.zero_mem, ?_⟩
    rw [Set.mem_singleton_iff.mp hx, hz, sub_self, mul_zero]
  | algebraMap r =>
    have h : (p : ℤ) ∣ r ^ p ^ k - r := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_pow, ZMod.pow_card_pow, sub_self]
    obtain ⟨s,hs⟩ := h
    refine ⟨s, S.intCast_mem _, ?_⟩
    change _ = (p : PadicAlgCl p) * (algebraMap ℤ (PadicAlgCl p)) s
    simpa only [map_sub, map_pow, map_mul, map_natCast] using
      congrArg (algebraMap ℤ (PadicAlgCl p)) hs
  | add x y hx hy ix iy =>
    obtain ⟨a,ha,hax⟩ := ix
    obtain ⟨b,hb,hby⟩ := iy
    obtain ⟨r,hr⟩ := exists_add_pow_prime_pow_eq hp.out (⟨x,hx⟩ : S) (⟨y,hy⟩ : S) k
    have eq : (x+y)^p^k = x^p^k + y^p^k + p * x * y * (r : PadicAlgCl p) := by
      simpa using congrArg (fun z : S => (z : PadicAlgCl p)) hr
    refine ⟨a+b+x*y*(r : PadicAlgCl p),
      S.add_mem (S.add_mem ha hb) (S.mul_mem (S.mul_mem hx hy) r.property), ?_⟩
    rw [eq]
    linear_combination hax + hby
  | mul x y hx hy ix iy =>
    obtain ⟨a,ha,hax⟩ := ix
    obtain ⟨b,hb,hby⟩ := iy
    refine ⟨a*y^p^k + x*b, S.add_mem (S.mul_mem ha (S.pow_mem hy _)) (S.mul_mem hx hb), ?_⟩
    rw [mul_pow]
    linear_combination y^p^k*hax + x*hby

lemma vp_adjoin {ζ x : PadicAlgCl p} {m : ℕ}
    (hm : 0 < m) (hcp : p.Coprime m) (hz : ζ ^ m = 1)
    (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p))) (hn : x ≠ 0) :
    ∃ k : ℕ, vp x = k := by
  have hζ := norm_unity hm.ne' hz
  have hexp : 1 < p ^ m.totient :=
    one_lt_pow₀ hp.out.one_lt (Nat.totient_pos.mpr hm).ne'
  have hzm : ζ ^ p ^ m.totient = ζ := by
    obtain ⟨s,hs⟩ := (Nat.modEq_iff_dvd' hexp.le).mp (Nat.ModEq.pow_totient hcp).symm
    have : p ^ m.totient = m*s+1 := by omega
    rw [this, pow_succ, pow_mul, hz, one_pow, one_mul]
  obtain ⟨N,hN⟩ := exists_nat_gt (vp x)
  induction N generalizing x with
  | zero =>
    exact False.elim ((vp_nonneg (norm_adjoin hζ hx)).not_gt (by simpa using hN))
  | succ N ih =>
    rcases (norm_adjoin hζ hx).eq_or_lt with e|hlt
    · exact ⟨0, by simp [vp_eq_zero e]⟩
    obtain ⟨y,hy,he⟩ := frob_adjoin hzm hx
    have hq : ‖x^p^m.totient‖ < ‖x‖ := by
      rw [norm_pow]
      simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hn) hlt hexp
    have hxy : ‖(p : PadicAlgCl p)*y‖ = ‖x‖ := by
      rw [← he, norm_sub_rev, norm_sub_eq hq]
    have hn' : (p : PadicAlgCl p)*y ≠ 0 := norm_ne_zero_iff.mp (by
      rw [hxy]; exact norm_ne_zero_iff.mpr hn)
    have hy' := right_ne_zero_of_mul hn'
    have hxy' : vp x = 1 + vp y := by
      rw [← vp_p p, ← vp_mul (left_ne_zero_of_mul hn') hy']
      simp [vp, hxy]
    obtain ⟨i,hi⟩ := ih hy hy' (by push_cast at hN; linarith)
    exact ⟨i+1, by rw [hxy', hi]; push_cast; ring⟩

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

abbrev av (p : ℕ) [Fact p.Prime] := NormedField.toAbsoluteValue (PadicAlgCl p)

def scale (p : ℕ) (D : ℝ) := Real.exp (-Real.log p / D)

lemma scale_pos (p : ℕ) (D : ℝ) : 0 < scale p D := Real.exp_pos _

def lg (p : ℕ) (D x : ℝ) := -D * Real.log x / Real.log p

lemma lg_mul (p : ℕ) (D : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    lg p D (x*y) = lg p D x + lg p D y := by
  rw [lg, Real.log_mul hx hy, lg, lg]
  ring

lemma lg_norm (D : ℝ) (x : PadicAlgCl p) : lg p D ‖x‖ = D * vp x := by
  rw [lg, vp]
  ring

lemma lg_scale {D : ℝ} (hD : 0 < D) : lg p D (scale p D) = 1 := by
  rw [lg, scale, Real.log_exp]
  have hl := (logP p).ne'
  field_simp

lemma lg_anti {x y D : ℝ} (hD : 0 < D) (hx : 0 < x) (h : x ≤ y) :
    lg p D y ≤ lg p D x := by
  apply div_le_div_of_nonneg_right _ (logP p).le
  exact mul_le_mul_of_nonpos_left (Real.log_le_log hx h) (neg_nonpos.mpr hD.le)

lemma lg_max {x y D : ℝ} (hD : 0 < D) (hx : 0 < x) (hy : 0 < y) :
    lg p D (max x y) = min (lg p D x) (lg p D y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (lg_anti hD hx h)]
  · rw [max_eq_left h, min_eq_left (lg_anti hD hy h)]

def gv (D : ℝ) (P : (PadicAlgCl p)[X]) :=
  lg p D (gaussNorm (av p) (scale p D) P)

lemma gn_pos (D : ℝ) {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    0 < gaussNorm (av p) (scale p D) P :=
  lt_of_le_of_ne (gaussNorm_nonneg _ _ (scale_pos p D).le)
    (Ne.symm (mt (gaussNorm_eq_zero_iff (av p) P (fun x => (show ‖x‖ = 0 → x = 0 from norm_eq_zero.mp)) (scale_pos p D)).mp hP))

lemma gv_mul (D : ℝ) {P Q : (PadicAlgCl p)[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    gv D (P * Q) = gv D P + gv D Q := by
  unfold gv
  rw [gaussNorm_mul (v := av p) (PadicAlgCl.isNonarchimedean p) (scale_pos p D)]
  exact lg_mul _ _ (gn_pos D hP).ne' (gn_pos D hQ).ne'

lemma gv_one (p : ℕ) [Fact p.Prime] (D : ℝ) :
    gv D (1 : (PadicAlgCl p)[X]) = 0 := by
  unfold gv
  rw [← C_1 (R := PadicAlgCl p), gaussNorm_C, map_one]
  simp [lg]

lemma gn_linear (D : ℝ) (x : PadicAlgCl p) :
    gaussNorm (av p) (scale p D) (X + C x) = max (scale p D) ‖x‖ := by
  have h0 := le_gaussNorm (av p) (X + C x) (scale_pos p D).le 0
  have h1 := le_gaussNorm (av p) (X + C x) (scale_pos p D).le 1
  simp only [coeff_add, coeff_X, coeff_C, one_ne_zero, ↓reduceIte, add_zero,
    zero_add, map_one, pow_one, pow_zero, mul_one, one_mul] at h0 h1
  apply le_antisymm _ (max_le h1 h0)
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm (av p) (scale p D) (X + C x)
  rw [hi, coeff_add, coeff_X, coeff_C]
  by_cases h : 1 = i
  · subst i; simp
  by_cases h' : i = 0
  · subst i; simp
  simp only [h, h', ↓reduceIte, add_zero, map_zero, zero_mul]
  exact (scale_pos p D).le.trans (le_max_left _ _)

lemma gv_linear {D : ℝ} (hD : 0 < D) {x : PadicAlgCl p} (hx : x ≠ 0) :
    gv D (X + C x) = min 1 (D * vp x) := by
  rw [gv, gn_linear, lg_max hD (scale_pos p D) (norm_pos_iff.mpr hx), lg_scale hD, lg_norm]

lemma gv_term {D : ℝ} (hD : 0 < D) {x : PadicAlgCl p} (hx : x ≠ 0) (i : ℕ) :
    lg p D ((av p) x * (scale p D)^i) = D * vp x + i := by
  change lg p D (‖x‖ * (scale p D)^i) = _
  rw [lg_mul p D (norm_ne_zero_iff.mpr hx) (pow_ne_zero _ (scale_pos p D).ne')]
  change lg p D ‖x‖ + _ = _
  rw [lg_norm, show lg p D (scale p D ^ i) = (i : ℝ) from ?_]
  calc
    _ = (i : ℝ) * lg p D (scale p D) := by rw [lg, Real.log_pow, lg]; ring
    _ = _ := by rw [lg_scale hD, mul_one]

lemma gv_le {D : ℝ} (hD : 0 < D) {P : (PadicAlgCl p)[X]} {i : ℕ} (hi : P.coeff i ≠ 0) :
    gv D P ≤ D * vp (P.coeff i) + i := by
  rw [gv, ← gv_term hD hi]
  exact lg_anti hD (mul_pos (norm_pos_iff.mpr hi) (pow_pos (scale_pos p D) _))
    (le_gaussNorm _ _ (scale_pos p D).le _)

lemma gv_eq {D : ℝ} (hD : 0 < D) {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    ∃ i : ℕ, P.coeff i ≠ 0 ∧ gv D P = D * vp (P.coeff i) + i := by
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm (av p) (scale p D) P
  have hn : P.coeff i ≠ 0 := by
    intro he
    have := gn_pos D hP
    rw [hi, he, map_zero, zero_mul] at this
    exact lt_irrefl _ this
  exact ⟨i, hn, by rw [gv, hi, gv_term hD hn]⟩

def linProd {K : Type*} [CommRing K] (A : Finset K) : K[X] :=
  ∏ x ∈ A, (X - C x)

lemma linProd_monic {K : Type*} [CommRing K] (A : Finset K) : (linProd A).Monic :=
  monic_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)

def clipped (A : Finset (PadicAlgCl p)) (ζ : PadicAlgCl p) (D : ℝ) :=
  ∑ x ∈ A, min 1 (D * vp (x - ζ))

lemma tay_ne {K : Type*} [Field K] {P : K[X]} (z : K) (hP : P ≠ 0) :
    taylor z P ≠ 0 := by
  intro he
  exact hP ((taylor_injective z) (he.trans (map_zero _).symm))

lemma gv_prod {D : ℝ} (hD : 0 < D) (A : Finset (PadicAlgCl p)) {ζ : PadicAlgCl p}
    (hζ : ζ ∉ A) : gv D (taylor ζ (linProd A)) = clipped A ζ D := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [linProd, clipped, gv_one]
  | @insert a s ha ih =>
    have hs := fun h : ζ ∈ s => hζ (Finset.mem_insert_of_mem h)
    have hz : ζ - a ≠ 0 := sub_ne_zero.mpr (fun h => hζ (by rw [h]; simp))
    rw [show linProd (insert a s) = (X - C a) * linProd s from Finset.prod_insert ha,
      taylor_mul, gv_mul _ (tay_ne _ (monic_X_sub_C a).ne_zero)
        (tay_ne _ (linProd_monic s).ne_zero), ih hs, map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub, gv_linear hD hz]
    have hsame : vp (ζ - a) = vp (a - ζ) := by simp only [vp, norm_sub_rev ζ a]
    rw [hsame, clipped, clipped, Finset.sum_insert ha]

lemma translated_coeff (P : ℤ[X]) (ζ : PadicAlgCl p) (i : ℕ) :
    (taylor ζ (P.map (algebraMap ℤ (PadicAlgCl p)))).coeff i ∈
      Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p)) := by
  let S := Algebra.adjoin ℤ ({ζ} : Set (PadicAlgCl p))
  rw [taylor_coeff, hasseDeriv_map, eval_map_algebraMap]
  generalize hasseDeriv i P = Q
  induction Q using Polynomial.induction_on' with
  | add a b ia ib => rw [map_add]; exact S.add_mem ia ib
  | monomial j b =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
    exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem (Algebra.subset_adjoin (by simp)) _)

lemma clipped_integer {m : ℕ} (hm : 0 < m) (hcp : p.Coprime m) {ζ : PadicAlgCl p}
    (hz : ζ ^ m = 1) {A : Finset (PadicAlgCl p)} (hζ : ζ ∉ A)
    {P : ℤ[X]} (hP : P.map (algebraMap ℤ (PadicAlgCl p)) = linProd A) (D : ℕ) :
    ∃ n : ℕ, clipped A ζ D = n := by
  by_cases h0 : D = 0
  · exact ⟨0, by simp [clipped, h0]⟩
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  obtain ⟨i,hi,he⟩ := gv_eq hD (tay_ne ζ (linProd_monic A).ne_zero)
  have ht := translated_coeff P ζ i
  rw [hP] at ht
  obtain ⟨k,hk⟩ := vp_adjoin hm hcp hz ht hi
  exact ⟨D*k+i, by rw [← gv_prod hD A hζ, he, hk]; push_cast; rfl⟩
end ShortSeries
end

noncomputable section
namespace ShortSeries

variable {p n r m : ℕ}

structure Shape (p n r m : ℕ) : Prop where
  prime : p.Prime
  hr : 0 < r
  hm : 0 < m
  cop : p.Coprime m
  eq : n + 1 = p ^ r * m ∨ n = p ^ r * m

lemma Shape.bound (s : Shape p n r m) : p ^ r ≤ n + 1 := by
  have : p ^ r ≤ p ^ r * m := Nat.le_mul_of_pos_right _ s.hm
  rcases s.eq with he | he <;> omega

lemma Shape.pr (s : Shape p n r m) : 1 < p ^ r :=
  one_lt_pow₀ s.prime.one_lt s.hr.ne'

lemma Shape.low (s : Shape p n r m) {u : ℕ} (hu : u ≤ r) :
    (n + 1) % p ^ u ≤ 1 := by
  have hd : p ^ u ∣ p ^ r * m := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hu) _
  rcases s.eq with he | he
  · simp [he, Nat.mod_eq_zero_of_dvd hd]
  · rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
    exact Nat.mod_le _ _

lemma Shape.high (s : Shape p n r m) {u : ℕ} (hu : r < u) :
    p ^ r ≤ (n + 1) % p ^ u := by
  by_contra! h
  have he : (n+1) % p ^ u = (n+1) % p ^ r :=
    (Nat.mod_eq_of_lt h).symm.trans (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hu.le))
  have hz : ¬p ^ u ∣ p ^ r * m := by
    intro hd
    have hf := dvd_trans (Nat.pow_dvd_pow p hu) hd
    rw [pow_succ] at hf
    exact s.prime.coprime_iff_not_dvd.mp s.cop
      (Nat.dvd_of_mul_dvd_mul_left (pow_pos s.prime.pos _) hf)
  have hd := dvd_mul_right (p ^ r) m
  rcases s.eq with heq | heq
  · rw [heq, Nat.mod_eq_zero_of_dvd hd] at he
    exact hz (Nat.dvd_of_mod_eq_zero he)
  · rw [heq, Nat.add_mod _ 1 (p ^ r), Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt s.pr] at he
    have h1 := Nat.mod_add_div (p^r*m+1) (p^u)
    rw [he] at h1
    apply hz
    exact ⟨(p^r*m+1)/(p^u), by omega⟩

lemma carry_iff {N j q : ℕ} (hj : j ≤ N) (hq : 0 < q) :
    q ≤ j % q + (N-j) % q ↔ N % q < j % q := by
  have h1 := Nat.mod_lt j hq
  have h2 := Nat.mod_lt (N-j) hq
  have he : N % q = (j % q + (N-j) % q) % q := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hj]
  rw [he]
  by_cases hc : q ≤ j % q + (N-j) % q
  · rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (show j % q + (N-j) % q - q < q by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge hc)]
    omega

lemma Shape.choose_lower (s : Shape p n r m) {k j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n+1)
    (hu : j < p ^ (k+1)) : r - k ≤ ((n+1).choose j).factorization p := by
  let b := Nat.log p (n+1) + r + 1
  rw [Nat.factorization_choose (b := b) s.prime hjn (by unfold b; omega)]
  have he : r-k = (Finset.Ico (k+1) (r+1)).card := by rw [Nat.card_Ico]; omega
  rw [he]
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_Ico] at hi
  rw [Finset.mem_filter, Finset.mem_Ico, carry_iff hjn (pow_pos s.prime.pos _),
    Nat.mod_eq_of_lt (hu.trans_le (Nat.pow_le_pow_right s.prime.pos hi.1))]
  exact ⟨by unfold b; omega, (s.low (by omega : i ≤ r)).trans_lt hj⟩

lemma Shape.choose_upper (s : Shape p n r m) {k j : ℕ} (_hkr : k ≤ r)
    (hlo : p^k ∣ j) (hhi : j ≤ p^r) :
    ((n+1).choose j).factorization p ≤ r - k := by
  let b := Nat.log p (n+1) + 1
  have hjn := hhi.trans s.bound
  rw [Nat.factorization_choose (b := b) s.prime hjn (by unfold b; omega)]
  have he : r-k = (Finset.Ico (k+1) (r+1)).card := by rw [Nat.card_Ico]; omega
  rw [he]
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter, carry_iff hjn (pow_pos s.prime.pos _)] at hi
  rw [Finset.mem_Ico]
  have hki : k < i := by
    by_contra! h
    have e := Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow p h) hlo)
    exact Nat.not_lt_zero _ (hi.2.trans_eq e)
  have hir : i ≤ r := by
    by_contra! h
    exact (s.high h).not_gt (hi.2.trans_le ((Nat.mod_le j _).trans hhi))
  omega

lemma Shape.choose_eq (s : Shape p n r m) {k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    ((n+1).choose (p^k)).factorization p = r - k := by
  have hhi := Nat.pow_le_pow_right s.prime.pos hkr
  apply le_antisymm (s.choose_upper hkr dvd_rfl hhi)
  exact s.choose_lower (one_lt_pow₀ s.prime.one_lt (by omega)) (hhi.trans s.bound)
    (Nat.pow_lt_pow_right s.prime.one_lt (by omega))

variable [hp : Fact p.Prime]

lemma vp_nat_cop {m : ℕ} (h : p.Coprime m) : vp (m : PadicAlgCl p) = 0 := by
  apply vp_eq_zero
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_natCast_eq_one_iff]
  exact h

lemma vp_nat_product (r : ℕ) {m : ℕ} (hm : 0 < m) (hc : p.Coprime m) :
    vp ((p : PadicAlgCl p) ^ r * (m : PadicAlgCl p)) = r := by
  have h0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h1 : (m : PadicAlgCl p) ≠ 0 := by exact_mod_cast hm.ne'
  rw [vp_mul (pow_ne_zero _ h0) h1, vp_pow, vp_p, vp_nat_cop hc, mul_one, add_zero]

lemma vp_nat (n : ℕ) : vp (n : PadicAlgCl p) = n.factorization p := by
  by_cases hn : n = 0
  · simp [hn, vp]
  have h := vp_nat_product (n.factorization p) (Nat.ordCompl_pos p hn)
    (Nat.coprime_ordCompl hp.out hn)
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at h
  exact h

lemma vp_int (n : ℤ) : vp (n : PadicAlgCl p) = n.natAbs.factorization p := by
  rw [← vp_nat (p := p)]
  cases n with
  | ofNat k => simp
  | negSucc k =>
    simp [vp]
    rw [← neg_add, norm_neg, add_comm (1 : PadicAlgCl p)]

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Finset
def base (p δ : ℕ) (k : ℕ) := if k = 0 then δ else p ^ k

def width (p δ : ℕ) (k : ℕ) :=
  if k = 0 then p - δ else p ^ k * (p - 1)

lemma width_zero (p δ : ℕ) : width p δ 0 = p - δ := by simp [width]
lemma width_succ (p δ k : ℕ) : width p δ (k+1) = p ^ (k+1) * (p-1) := by simp [width]

variable {p δ r k : ℕ}

lemma base_next (hp : 2 ≤ p) (hδ : δ ≤ 2) (k : ℕ) :
    base p δ k + width p δ k = base p δ (k+1) := by
  cases k with
  | zero => simp [base, width]; omega
  | succ k =>
    rw [width_succ, show base p δ (k+1) = p^(k+1) by simp [base],
      show base p δ (k+1+1) = p^(k+1+1) by simp [base], pow_succ _ (k+1)]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have : p^(k+1) ≤ p^(k+1)*p := Nat.le_mul_of_pos_right _ (by omega)
    omega

lemma width_mono (hp : 2 ≤ p) (δ : ℕ) : Monotone (width p δ) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero =>
    rw [width_zero, width_succ, pow_one]
    exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  | succ i =>
    rw [width_succ, width_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

def budget (p δ r : ℕ) (D : ℝ) :=
  (δ : ℝ) + ∑ i ∈ range r, min D (width p δ i : ℝ)

lemma budget_succ (p δ r : ℕ) (D : ℝ) :
    budget p δ (r+1) D = budget p δ r D + min D (width p δ r : ℝ) := by
  rw [budget, budget, sum_range_succ, add_assoc]

lemma sum_width (hp : 2 ≤ p) (hδ : δ ≤ 2) (r : ℕ) :
    δ + ∑ i ∈ range r, width p δ i = base p δ r := by
  induction r with
  | zero => simp [base]
  | succ r ih => rw [sum_range_succ, ← add_assoc, ih, base_next hp hδ]

lemma budget_le (hp : 2 ≤ p) (hδ : δ ≤ 2) (D : ℝ) (hk : k ≤ r) :
    budget p δ r D ≤ (↑(r-k) : ℝ)*D + base p δ k := by
  induction r, hk using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, ← sum_width hp hδ, budget]
    push_cast
    gcongr
    exact min_le_right _ _
  | succ r h ih =>
    rw [budget_succ, Nat.succ_sub h, Nat.cast_succ]
    linarith [min_le_left D (width p δ r : ℝ)]

lemma budget_attain (hp : 2 ≤ p) (hδ : δ ≤ 2) (r : ℕ) (D : ℝ) :
    ∃ k ≤ r, budget p δ r D = (↑(r-k) : ℝ)*D + base p δ k := by
  induction r with
  | zero => exact ⟨0,le_rfl,by simp [base,budget]⟩
  | succ r ih =>
    rcases le_total D (width p δ r : ℝ) with h | h
    · obtain ⟨k,hk,he⟩ := ih
      refine ⟨k, by omega, ?_⟩
      rw [budget_succ, min_eq_left h, he, Nat.succ_sub hk, Nat.cast_succ]
      ring
    · refine ⟨r+1,le_rfl,?_⟩
      rw [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, ← sum_width hp hδ, budget]
      push_cast
      congr 1
      apply sum_congr rfl
      intro i hi
      exact min_eq_right ((Nat.cast_le.mpr (width_mono hp δ
        (Nat.le_of_lt_succ (mem_range.mp hi)))).trans h)

lemma budget_le_linear (hp : 2 ≤ p) (hδ : δ ≤ 2) (D : ℝ) (_hr : 0 < r) :
    budget p δ r D ≤ (r : ℝ) * D + δ := by
  simpa [base] using budget_le hp hδ D (Nat.zero_le r)

variable {n m : ℕ}

lemma Shape.budget_choose (s : Shape p n r m) (hδ : δ ≤ 2) {D : ℝ} (hD : 0 < D)
    {j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n+1) :
    budget p δ r D ≤ D * ((n+1).choose j).factorization p + j := by
  let k := min r (Nat.log p j)
  have hkr : k ≤ r := min_le_left _ _
  have hk1 : base p δ k ≤ j := by
    unfold base
    split
    · omega
    · exact Nat.pow_le_of_le_log (by omega) (min_le_right r (Nat.log p j))
  have hk2 : r-k ≤ ((n+1).choose j).factorization p := by
    rcases le_total r (Nat.log p j) with h | h
    · simp [k, min_eq_left h]
    · unfold k
      rw [min_eq_right h]
      exact s.choose_lower hj hjn (Nat.lt_pow_succ_log_self s.prime.one_lt j)
  apply (budget_le s.prime.two_le hδ D hkr).trans
  rw [mul_comm D]
  gcongr

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial

def tri (K : Type*) [CommRing K] (n : ℕ) : K[X] :=
  X^(n+1) - C ((n:K)+1)*X + C (n : K)

lemma tri_eval {K : Type*} [CommRing K] (n : ℕ) (x : K) :
    eval x (tri K n) = x^(n+1) - ((n:K)+1)*x + n := by simp [tri]

lemma tri_deriv {K : Type*} [CommRing K] (n : ℕ) (x : K) :
    eval x (derivative (tri K n)) = ((n:K)+1)*(x^n - 1) := by
  simp [tri]
  ring

lemma tri_coeff {K : Type*} [CommRing K] (n : ℕ) (ζ : K) {j : ℕ} (hj : 2 ≤ j) :
    (taylor ζ (tri K n)).coeff j = ζ^(n+1-j) * ((n+1).choose j : K) := by
  have hj0 : j ≠ 0 := by omega
  have hj1 : 1 ≠ j := by omega
  rw [tri, map_add, map_sub, taylor_X_pow, taylor_mul, taylor_X, taylor_C, taylor_C,
    coeff_add, coeff_sub, coeff_X_add_C_pow, coeff_C_mul]
  simp [coeff_X, coeff_C, hj0, hj1]

lemma tri_const {K : Type*} [CommRing K] (n : ℕ) (ζ : K) :
    (taylor ζ (tri K n)).coeff 0 = ζ^(n+1) - ((n:K)+1)*ζ + n := by
  rw [taylor_coeff, hasseDeriv_zero]
  exact tri_eval n ζ

lemma tri_linear {K : Type*} [CommRing K] (n : ℕ) (ζ : K) :
    (taylor ζ (tri K n)).coeff 1 = ((n:K)+1)*(ζ^n - 1) := by
  rw [taylor_coeff, hasseDeriv_one, tri_deriv]

variable {p n m r : ℕ} [hp : Fact p.Prime] {ζ : PadicAlgCl p}

lemma unity_expand (hζ : ‖ζ‖ = 1) (m : ℕ) :
    ∃ x : PadicAlgCl p, ‖x‖ ≤ 1 ∧
      ζ^m = 1 + (m:PadicAlgCl p)*(ζ-1) + (ζ-1)^2*x := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨x,hx,he⟩ := ih
    refine ⟨(m:PadicAlgCl p)+ζ*x, ?_, ?_⟩
    · apply (PadicAlgCl.isNonarchimedean p _ _).trans
      exact max_le (IsUltrametricDist.norm_natCast_le_one _ _) (by rw [norm_mul, hζ, one_mul]; exact hx)
    · rw [pow_succ, he, Nat.cast_succ]
      ring

lemma unity_separation (hm : 0 < m) (hc : p.Coprime m) (hz : ζ^m = 1) (hn : ζ ≠ 1) :
    ‖1-ζ‖ = 1 := by
  have hζ := norm_unity hm.ne' hz
  obtain ⟨x,hx,he⟩ := unity_expand hζ m
  have hh : (m:PadicAlgCl p) = (1-ζ)*x := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [hz] at he
    linear_combination -he
  have h1 : ‖(m:PadicAlgCl p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
      Padic.norm_natCast_eq_one_iff]
    exact hc
  rw [hh, norm_mul] at h1
  apply le_antisymm ((norm_sub _ _).trans (max_le (norm_one.le) hζ.le))
  exact h1.ge.trans (mul_le_of_le_one_right (norm_nonneg _) hx)

lemma Shape.zpow (_s : Shape p n r m) (hz : ζ^m = 1) : ζ ^ (p ^ r * m) = 1 := by
  rw [mul_comm, pow_mul, hz, one_pow]

lemma Shape.tri_c (s : Shape p n r m) (hz : ζ^m = 1) :
    (taylor ζ (tri (PadicAlgCl p) n)).coeff 0 =
      (p:PadicAlgCl p)^r * (m:PadicAlgCl p) * (1-ζ) := by
  rw [tri_const]
  have e := s.zpow hz
  rcases s.eq with he|he
  · have h : (n:PadicAlgCl p) + 1 = (p:PadicAlgCl p)^r * m := by exact_mod_cast he
    rw [he, e, ← h]
    ring
  · rw [pow_succ, he, e]
    push_cast
    ring

lemma Shape.tri_c_vp (s : Shape p n r m) (hz : ζ^m = 1) (hn : ζ ≠ 1) :
    (taylor ζ (tri (PadicAlgCl p) n)).coeff 0 ≠ 0 ∧
      vp ((taylor ζ (tri (PadicAlgCl p) n)).coeff 0) = r := by
  have hp0 : (p:PadicAlgCl p) ≠ 0 := by exact_mod_cast s.prime.ne_zero
  have hm0 : (m:PadicAlgCl p) ≠ 0 := by exact_mod_cast s.hm.ne'
  have h := mul_ne_zero (pow_ne_zero r hp0) hm0
  have h' := sub_ne_zero.mpr hn.symm
  rw [s.tri_c hz, vp_mul h h', vp_nat_product r s.hm s.cop,
    vp_eq_zero (unity_separation s.hm s.cop hz hn), add_zero]
  exact ⟨mul_ne_zero h h',rfl⟩

lemma Shape.tri_l_vp (s : Shape p n r m) (hz : ζ^m = 1)
    (hne : (taylor ζ (tri (PadicAlgCl p) n)).coeff 1 ≠ 0) :
    ζ ≠ 1 ∧ (r:ℝ) ≤ vp ((taylor ζ (tri (PadicAlgCl p) n)).coeff 1) := by
  rw [tri_linear] at hne ⊢
  have h1 := right_ne_zero_of_mul hne
  refine ⟨fun h => h1 (by rw [h, one_pow, sub_self]), ?_⟩
  rcases s.eq with he|he
  · rw [vp_mul (left_ne_zero_of_mul hne) h1,
      show (n:PadicAlgCl p) + 1 = (p:PadicAlgCl p)^r * (m:PadicAlgCl p) by exact_mod_cast he,
      vp_nat_product r s.hm s.cop]
    exact le_add_of_nonneg_right (vp_nonneg ((norm_sub _ _).trans
      (max_le (by rw [norm_pow, norm_unity s.hm.ne' hz, one_pow]) norm_one.le)))
  · exact False.elim (h1 (by rw [he,s.zpow hz,sub_self]))

lemma tri_h_vp (hz : ‖ζ‖ = 1) {j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n+1) :
    (taylor ζ (tri (PadicAlgCl p) n)).coeff j ≠ 0 ∧
    vp ((taylor ζ (tri (PadicAlgCl p) n)).coeff j) = ((n+1).choose j).factorization p := by
  have hz0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hj0 : (((n+1).choose j):PadicAlgCl p) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hjn
  have h := pow_ne_zero (n+1-j) hz0
  rw [tri_coeff n _ hj, vp_mul h hj0, vp_nat, vp_pow, vp_eq_zero hz, mul_zero, zero_add]
  exact ⟨mul_ne_zero h hj0,rfl⟩

def loss (ζ : PadicAlgCl p) : ℕ := by
  classical
  exact if ζ = 1 then 2 else 0

lemma loss_eq (hz : ζ = 1) : loss ζ = 2 := by
  classical
  simp [loss,hz]
lemma loss_ne (hz : ζ ≠ 1) : loss ζ = 0 := by
  classical
  simp [loss,hz]
lemma loss_le (ζ : PadicAlgCl p) : loss ζ ≤ 2 := by
  classical
  unfold loss; split <;> omega

lemma Shape.gv_tri (s : Shape p n r m) (hz : ζ ^ m = 1) {D : ℝ} (hD : 0 < D) :
    gv D (taylor ζ (tri (PadicAlgCl p) n)) = budget p (loss ζ) r D := by
  have hζ := norm_unity s.hm.ne' hz
  have hn2 : 2 ≤ n+1 := s.pr.trans_le s.bound
  obtain ⟨hn2',he2⟩ := tri_h_vp hζ (le_refl 2) hn2
  apply le_antisymm
  · obtain ⟨k,hk,he⟩ := budget_attain s.prime.two_le (loss_le ζ) r D
    rw [he]
    by_cases h0 : k = 0
    · rw [h0, Nat.sub_zero, show base p (loss ζ) 0 = loss ζ from if_pos rfl]
      by_cases h1 : ζ = 1
      · apply (gv_le hD hn2').trans
        rw [he2, loss_eq h1, mul_comm D]
        have hub := s.choose_upper (Nat.zero_le r) (show p^0 ∣ 2 by simp) s.pr
        rw [Nat.sub_zero] at hub
        gcongr
      · obtain ⟨hc,hv⟩ := s.tri_c_vp hz h1
        apply (gv_le hD hc).trans
        rw [hv, loss_ne h1, mul_comm]
    · have hpow : 2 ≤ p ^ k := one_lt_pow₀ s.prime.one_lt h0
      obtain ⟨hc,hv⟩ := tri_h_vp hζ hpow ((Nat.pow_le_pow_right s.prime.pos hk).trans s.bound)
      apply (gv_le hD hc).trans
      rw [hv, s.choose_eq (Nat.pos_of_ne_zero h0) hk, mul_comm, base, if_neg h0]
  · have hne : taylor ζ (tri (PadicAlgCl p) n) ≠ 0 := by
      intro h; exact hn2' (by rw [h, coeff_zero])
    obtain ⟨j,hj,he⟩ := gv_eq hD hne
    rw [he]
    have hb := budget_le_linear s.prime.two_le (loss_le ζ) D s.hr
    by_cases h0 : j = 0
    · subst j
      have h1 : ζ ≠ 1 := fun h => hj (by rw [s.tri_c hz, h, sub_self, mul_zero])
      rw [(s.tri_c_vp hz h1).2, mul_comm D]
      rw [loss_ne h1] at hb ⊢
      exact hb
    by_cases h1 : j = 1
    · subst j
      obtain ⟨h1,hv⟩ := s.tri_l_vp hz hj
      rw [loss_ne h1] at hb ⊢
      apply hb.trans
      rw [mul_comm D]
      exact add_le_add (mul_le_mul_of_nonneg_right hv hD.le) (by norm_num)
    have hj2 : 2 ≤ j := by omega
    have hjn : j ≤ n+1 := by
      by_contra! hh
      exact hj (by rw [tri_coeff n _ hj2, Nat.choose_eq_zero_of_lt hh, Nat.cast_zero, mul_zero])
    rw [(tri_h_vp hζ hj2 hjn).2]
    exact s.budget_choose (loss_le ζ) hD hj2 hjn

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Finset

section
variable {ι : Type*}

def transform (A : Finset ι) (b v : ι → ℝ) (D : ℝ) :=
  ∑ x ∈ A, min (b x) (D * v x)

def shell (A : Finset ι) (v : ι → ℝ) (D : ℝ) := A.filter fun x => D * v x = 1

lemma shell_mem {A : Finset ι} {v : ι → ℝ} {D : ℝ} {x : ι} :
    x ∈ shell A v D ↔ x ∈ A ∧ D * v x = 1 := mem_filter

lemma kink (b v D : ℝ) (hv : 0 ≤ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < c →
      2 * min b (D*v) - min b ((D-ε)*v) - min b ((D+ε)*v) =
        ε * if D*v = b then v else 0 := by
  rcases lt_trichotomy (D*v) b with h|h|h
  · refine ⟨(b-D*v)/(v+1), div_pos (by linarith) (by linarith), ?_⟩
    intro ε hε hle
    rw [lt_div_iff₀ (by linarith : 0 < v+1)] at hle
    rw [min_eq_right h.le, min_eq_right (by nlinarith), min_eq_right (by nlinarith),
      if_neg h.ne]
    ring
  · refine ⟨1, one_pos, ?_⟩
    intro ε hε _
    rw [min_eq_right h.le, min_eq_right (by nlinarith), min_eq_left (by nlinarith),
      if_pos h, ← h]
    ring
  · refine ⟨(D*v-b)/(v+1), div_pos (by linarith) (by linarith), ?_⟩
    intro ε hε hle
    rw [lt_div_iff₀ (by linarith : 0 < v+1)] at hle
    rw [min_eq_left h.le, min_eq_left (by nlinarith), min_eq_left (by nlinarith),
      if_neg h.ne']
    ring

lemma curve (A : Finset ι) (b v : ι → ℝ) (D : ℝ) (hv : ∀ x ∈ A, 0 ≤ v x) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < c →
      2 * transform A b v D - transform A b v (D-ε) - transform A b v (D+ε) =
        ε * ∑ x ∈ A, if D*v x = b x then v x else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp [transform]⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc,he⟩ := ih (fun x hx => hv x (mem_insert_of_mem hx))
    obtain ⟨d,hd,hf⟩ := kink (b a) (v a) D (hv a (mem_insert_self _ _))
    refine ⟨min c d, lt_min hc hd, ?_⟩
    intro ε hε heps
    specialize he ε hε (lt_min_iff.mp heps).1
    specialize hf ε hε (lt_min_iff.mp heps).2
    unfold transform at he ⊢
    rw [sum_insert ha, sum_insert ha, sum_insert ha, sum_insert ha]
    linear_combination he + hf

structure Spectrum (A : Finset ι) (v : ι → ℝ) (p δ r : ℕ) : Prop where
  nonneg : ∀ x ∈ A, 0 ≤ v x
  eq : ∀ D : ℝ, 0 < D →
    transform A (fun _ => 1) v D =
      transform (range r) (fun i => width p δ i) (fun _ => 1) D

variable {A B : Finset ι} {v : ι → ℝ} {p δ r : ℕ} {D : ℝ}

lemma Spectrum.mass (s : Spectrum A v p δ r) (hD : 0 < D) :
    ∑ x ∈ shell A v D, v x =
      ((range r).filter fun i => D = (width p δ i : ℝ)).card := by
  obtain ⟨c,hc,he⟩ := curve A (fun _ => 1) v D s.nonneg
  obtain ⟨d,hd,hf⟩ := curve (range r) (fun i => width p δ i) (fun _ => 1) D
    (fun _ _ => zero_le_one)
  obtain ⟨ε,hε,heps⟩ := exists_between (lt_min hD (lt_min hc hd))
  obtain ⟨h0,h1⟩ := lt_min_iff.mp heps
  specialize he ε hε (lt_min_iff.mp h1).1
  specialize hf ε hε (lt_min_iff.mp h1).2
  rw [s.eq D hD, s.eq (D-ε) (sub_pos.mpr h0), s.eq (D+ε) (by linarith)] at he
  have h := mul_left_cancel₀ hε.ne' (he.symm.trans hf)
  simp only [mul_one, ← sum_filter, sum_const, nsmul_eq_mul] at h
  simpa only [shell, mul_one] using h

lemma Spectrum.card (s : Spectrum A v p δ r) (hD : 0 < D) :
    ((shell A v D).card : ℝ) =
      D * ((range r).filter fun i => D = (width p δ i : ℝ)).card := by
  rw [← s.mass hD, Finset.mul_sum]
  have he : ∑ x ∈ shell A v D, D * v x = ∑ _x ∈ shell A v D, (1:ℝ) :=
    sum_congr rfl fun _ hx => (shell_mem.mp hx).2
  rw [he]
  simp

lemma Spectrum.capture (s : Spectrum A v p δ r) {x : ι} (hx : x ∈ A) (hv : 0 < v x) :
    ∃ i < r, (width p δ i : ℝ) * v x = 1 := by
  have hD : 0 < (v x)⁻¹ := inv_pos.mpr hv
  have hm : x ∈ shell A v (v x)⁻¹ := shell_mem.mpr ⟨hx,inv_mul_cancel₀ hv.ne'⟩
  have hpos : 0 < ((shell A v (v x)⁻¹).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,hm⟩)
  rw [s.card hD] at hpos
  have hpos' := pos_of_mul_pos_right hpos hD.le
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hpos')
  rw [mem_filter, mem_range] at hi
  exact ⟨i, hi.1, by rw [← hi.2, inv_mul_cancel₀ hv.ne']⟩

lemma Spectrum.threshold (s : Spectrum A v p δ r) {x : ι} (hx : x ∈ A) (j : ℕ)
    (h : (j:ℝ) * v x < 1) : (↑(j+1 : ℕ) : ℝ) * v x ≤ 1 := by
  rcases (s.nonneg x hx).eq_or_lt with hz|hp
  · rw [← hz, mul_zero]; exact zero_le_one
  obtain ⟨i,_,he⟩ := s.capture hx hp
  have hlt := lt_of_mul_lt_mul_right (h.trans_eq he.symm) hp.le
  have hlt' : j < width p δ i := by exact_mod_cast hlt
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt') hp.le).trans_eq he

def IntegralCuts (B : Finset ι) (v : ι → ℝ) : Prop :=
  ∀ j : ℕ, ∃ k : ℕ, transform B (fun _ => 1) v j = k

lemma Spectrum.increment (s : Spectrum A v p δ r) (hb : B ⊆ A) (j : ℕ) :
    transform B (fun _ => 1) v (↑(j+1:ℕ)) - transform B (fun _ => 1) v j =
      ∑ x ∈ B, if (j:ℝ) * v x < 1 then v x else 0 := by
  rw [transform, transform, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases h : (j:ℝ)*v x < 1
  · rw [min_eq_right (s.threshold (hb hx) j h), min_eq_right h.le, if_pos h, Nat.cast_succ]
    ring
  · have h' := le_of_not_gt h
    have hv := s.nonneg x (hb hx)
    have h1 : 1 ≤ (↑(j+1:ℕ):ℝ)*v x := h'.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ _)) hv)
    rw [min_eq_left h1, min_eq_left h', if_neg h, sub_self]

lemma Spectrum.shell_sum (s : Spectrum A v p δ r) (hb : B ⊆ A) (j : ℕ) :
    ∑ x ∈ shell B v (↑(j+1 : ℕ)), v x =
      (transform B (fun _ => 1) v (↑(j+1:ℕ)) - transform B (fun _ => 1) v j) -
      (transform B (fun _ => 1) v (↑(j+1+1:ℕ)) - transform B (fun _ => 1) v (↑(j+1:ℕ))) := by
  rw [s.increment hb, s.increment hb, ← sum_sub_distrib, shell, sum_filter]
  apply sum_congr rfl
  intro x hx
  have hv := s.nonneg x (hb hx)
  by_cases hj : (j:ℝ)*v x < 1
  · rw [if_pos hj]
    rcases (s.threshold (hb hx) j hj).eq_or_lt with he|he
    · rw [if_pos he, if_neg he.not_lt, sub_zero]
    · rw [if_neg he.ne, if_pos he, sub_self]
  · have h1 : 1 < (↑(j+1:ℕ):ℝ)*v x := by
      have hv' : 0 < v x := lt_of_le_of_ne hv (by intro e; simp [← e] at hj)
      rw [Nat.cast_succ]; nlinarith
    rw [if_neg hj, if_neg h1.ne', if_neg h1.not_gt, sub_zero]

lemma Spectrum.whole (s : Spectrum A v p δ r) (hb : B ⊆ A) (hI : IntegralCuts B v)
    {j : ℕ} (hj : 0 < j) : j ∣ (shell B v j).card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have h := s.shell_sum hb k
  obtain ⟨a,ha⟩ := hI k
  obtain ⟨b,hb'⟩ := hI (k+1)
  obtain ⟨c,hc⟩ := hI (k+1+1)
  rw [ha,hb',hc] at h
  have hn : 0 ≤ ∑ x ∈ shell B v (↑(k+1:ℕ)), v x :=
    sum_nonneg fun _ hx => s.nonneg _ (hb (shell_mem.mp hx).1)
  have hle : a+c ≤ b+b := by
    have hh : (a:ℝ)+c ≤ (b:ℝ)+b := by linarith
    exact_mod_cast hh
  have he : ∑ x ∈ shell B v (↑(k+1:ℕ)), v x = (↑(b+b-(a+c):ℕ) : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_add b b, Nat.cast_add a c]; linarith
  have hc' : ((shell B v (↑(k+1:ℕ))).card : ℝ) =
      (↑(k+1:ℕ):ℝ) * (↑(b+b-(a+c):ℕ):ℝ) := by
    rw [← he, mul_sum]
    have h' : ∑ x ∈ shell B v (↑(k+1:ℕ)), (↑(k+1:ℕ):ℝ) * v x =
        ∑ _x ∈ shell B v (↑(k+1:ℕ)), (1:ℝ) := sum_congr rfl fun _ hx => (shell_mem.mp hx).2
    rw [h']; simp
  refine ⟨b+b-(a+c), ?_⟩
  exact_mod_cast hc'
end
end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K]

structure SplitAt (n : ℕ) (A B : Finset K) : Prop where
  disj : Disjoint A B
  fact : tri K n = (X - C 1)^2 * (linProd A * linProd B)
  aone : (1 : K) ∉ A
  bone : (1 : K) ∉ B
  apoly : ∃ G : ℤ[X], G.map (algebraMap ℤ K) = linProd A
  bpoly : ∃ H : ℤ[X], H.map (algebraMap ℤ K) = linProd B

variable {n : ℕ} {A B : Finset K}

lemma SplitAt.swap (h : SplitAt n A B) : SplitAt n B A :=
  ⟨h.disj.symm, by rw [h.fact, mul_comm (linProd A)], h.bone, h.aone, h.bpoly, h.apoly⟩

lemma linProd_eval (s : Finset K) (x : K) :
    eval x (linProd s) = ∏ y ∈ s, (x - y) := by
  simp [linProd, eval_prod]

lemma linProd_zero {s : Finset K} {x : K} (hx : x ∈ s) : eval x (linProd s) = 0 := by
  rw [linProd_eval]
  exact prod_eq_zero hx (sub_self _)

lemma linProd_nz {s : Finset K} {x : K} (hx : x ∉ s) : eval x (linProd s) ≠ 0 := by
  rw [linProd_eval]
  exact prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (by rintro rfl; contradiction)

lemma SplitAt.root (h : SplitAt n A B) {x : K} (hx : x ∈ A) :
    x^(n+1) = ((n:K)+1)*x - n := by
  have e : eval x (tri K n) = 0 := by
    rw [h.fact, eval_mul, eval_mul, linProd_zero hx]; ring
  rw [tri_eval] at e
  linear_combination e

lemma SplitAt.root_nz [CharZero K] (h : SplitAt n A B) (hn : 0 < n)
    {x : K} (hx : x ∈ A) : x ≠ 0 := by
  intro he
  have e := h.root hx
  rw [he,zero_pow (by omega : n+1 ≠ 0), mul_zero, zero_sub, eq_neg_iff_add_eq_zero,
    zero_add, Nat.cast_eq_zero] at e
  omega

lemma SplitAt.deriv (h : SplitAt n A B) {x : K} (hx : x ∈ A) :
    x * eval x (derivative (tri K n)) = n*((n:K)+1)*(x-1) := by
  rw [tri_deriv]
  linear_combination ((n:K)+1) * h.root hx

lemma SplitAt.deriv_fact (h : SplitAt n A B) {x : K} (hx : x ∈ A) :
    eval x (derivative (tri K n)) =
      (x-1)^2 * (eval x (derivative (linProd A)) * eval x (linProd B)) := by
  rw [h.fact, derivative_mul, derivative_mul]
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, linProd_zero hx]
  ring

variable {p m r : ℕ} [hp : Fact p.Prime]
variable {A B : Finset (PadicAlgCl p)} {x ζ : PadicAlgCl p}

lemma SplitAt.norm_le (h : SplitAt n A B) (hn : 0 < n) (hx : x ∈ A) :
    ‖x‖ ≤ 1 := by
  by_contra! he
  have hlt : ‖x‖ < ‖x^(n+1)‖ := by
    rw [norm_pow]
    simpa only [pow_one] using pow_lt_pow_right₀ he (by omega : 1 < n+1)
  rw [h.root hx] at hlt
  have hm : ‖(n:PadicAlgCl p)+1‖ ≤ 1 := by
    rw [← Nat.cast_succ]; exact IsUltrametricDist.norm_natCast_le_one _ _
  exact hlt.not_ge ((norm_sub _ _).trans (max_le
    (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hm)
    ((IsUltrametricDist.norm_natCast_le_one _ _).trans he.le)))

lemma SplitAt.not_center (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    ζ ∉ A := by
  by_cases h1 : ζ = 1
  · rw [h1]; exact h.aone
  intro ha
  have hh := (s.tri_c_vp hz h1).1
  rw [tri_const] at hh
  apply hh
  rw [h.root ha]; ring

lemma gv_onefactor (ζ : PadicAlgCl p) (s : Shape p n r m) (hz : ζ^m = 1)
    {D : ℝ} (hD : 0 < D) :
    gv D (taylor ζ ((X - C 1)^2)) = loss ζ := by
  rw [pow_two, taylor_mul, gv_mul _ (tay_ne _ (monic_X_sub_C _).ne_zero)
    (tay_ne _ (monic_X_sub_C _).ne_zero)]
  by_cases h1 : ζ = 1
  · rw [loss_eq h1, h1, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
    have he : gv D (X : (PadicAlgCl p)[X]) = 1 := by
      have h := gn_linear D (0 : PadicAlgCl p)
      rw [map_zero, add_zero, norm_zero, max_eq_left (scale_pos p D).le] at h
      rw [gv, h, lg_scale hD]
    rw [he]; norm_num
  rw [map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub, gv_linear hD (sub_ne_zero.mpr h1),
    vp_eq_zero ((norm_sub_rev _ _).trans (unity_separation s.hm s.cop hz h1)), loss_ne h1]
  norm_num

lemma SplitAt.spec (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    Spectrum (A ∪ B) (fun x => vp (x-ζ)) p (loss ζ) r := by
  classical
  have hn : 0 < n := by have := s.bound; have := s.pr; omega
  constructor
  · intro x hx
    have hle : ‖x‖ ≤ 1 := (mem_union.mp hx).elim (h.norm_le hn) (h.swap.norm_le hn)
    exact vp_nonneg ((norm_sub _ _).trans (max_le hle (norm_unity s.hm.ne' hz).le))
  intro D hD
  have e := s.gv_tri hz hD
  rw [h.fact, taylor_mul, gv_mul _ (tay_ne _ (pow_ne_zero _ (monic_X_sub_C _).ne_zero))
    (tay_ne _ (mul_ne_zero (linProd_monic A).ne_zero (linProd_monic B).ne_zero)),
    gv_onefactor ζ s hz hD, taylor_mul,
    gv_mul _ (tay_ne _ (linProd_monic A).ne_zero) (tay_ne _ (linProd_monic B).ne_zero),
    gv_prod hD A (h.not_center s hz), gv_prod hD B (h.swap.not_center s hz), budget] at e
  rw [transform, transform, sum_union h.disj]
  change clipped A ζ D + clipped B ζ D = _
  rw [add_left_cancel e]
  simp only [mul_one, min_comm D]

lemma SplitAt.cuts (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    IntegralCuts A (fun x => vp (x-ζ)) := by
  obtain ⟨G,hG⟩ := h.apoly
  exact clipped_integer s.hm s.cop hz (h.not_center s hz) hG

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Finset
open scoped Classical

variable {ι : Type*}

def patch (A : Finset ι) (v : ι → ℝ) := A.filter fun x => 0 < v x

lemma patch_mem {A : Finset ι} {v : ι → ℝ} {x : ι} :
    x ∈ patch A v ↔ x ∈ A ∧ 0 < v x := mem_filter

lemma patch_sub (A : Finset ι) (v : ι → ℝ) : patch A v ⊆ A := filter_subset _ _

def charge (v : ι → ℝ) (A B : Finset ι) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, min (v x) (v y)

lemma charge_swap (v : ι → ℝ) (A B : Finset ι) : charge v A B = charge v B A := by
  rw [charge, charge, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => min_comm _ _

structure Stack (v : ι → ℝ) (p δ r : ℕ) (A B : Finset ι) : Prop where
  disj : Disjoint A B
  pos : ∀ x ∈ A ∪ B, 0 < v x
  spec : Spectrum (A ∪ B) v p δ r
  ca : IntegralCuts A v
  cb : IntegralCuts B v

variable {v : ι → ℝ} {p δ r : ℕ} {A B U : Finset ι}

lemma patch_transform (A : Finset ι) (v : ι → ℝ) (hn : ∀ x ∈ A, 0 ≤ v x) (D : ℝ) :
    transform (patch A v) (fun _ => 1) v D = transform A (fun _ => 1) v D := by
  apply sum_subset (patch_sub _ _)
  intro x hx hx'
  have hv := (hn x hx).eq_of_not_lt (fun h => hx' (patch_mem.mpr ⟨hx,h⟩))
  simp [← hv]

lemma Spectrum.stack (s : Spectrum (A ∪ B) v p δ r) (hd : Disjoint A B)
    (ca : IntegralCuts A v) (cb : IntegralCuts B v) :
    Stack v p δ r (patch A v) (patch B v) := by
  have hpatch : patch A v ∪ patch B v = patch (A ∪ B) v := by
    unfold patch; rw [filter_union]
  refine ⟨hd.mono (patch_sub _ _) (patch_sub _ _), ?_, ?_, ?_, ?_⟩
  · rw [hpatch]; exact fun _ hx => (patch_mem.mp hx).2
  · rw [hpatch]
    exact ⟨fun _ hx => (patch_mem.mp hx).2.le, fun D hD => by
      rw [patch_transform _ _ s.nonneg, s.eq D hD]⟩
  · intro j
    rw [patch_transform _ _ (fun _ hx => s.nonneg _ (mem_union_left _ hx))]
    exact ca j
  · intro j
    rw [patch_transform _ _ (fun _ hx => s.nonneg _ (mem_union_right _ hx))]
    exact cb j

lemma Stack.swap (s : Stack v p δ r A B) : Stack v p δ r B A :=
  ⟨s.disj.symm, by rw [union_comm]; exact s.pos, by rw [union_comm]; exact s.spec, s.cb, s.ca⟩

lemma transform_diff (hU : U ⊆ A) (D : ℝ) :
    transform (A \ U) (fun _ => 1) v D + transform U (fun _ => 1) v D =
      transform A (fun _ => 1) v D := sum_sdiff hU

lemma transform_shell {w : ℕ} (hs : U ⊆ shell A v w)
    (hc : U.card = w) {D : ℝ} (hD : 0 ≤ D) :
    transform U (fun _ => 1) v D = min (w:ℝ) D := by
  by_cases hw : w = 0
  · rw [hw] at hc
    rw [card_eq_zero.mp hc, hw, Nat.cast_zero, min_eq_left hD]
    simp [transform]
  have hw0 : 0 < (w:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw
  apply mul_left_cancel₀ hw0.ne'
  rw [transform, mul_sum]
  have he : ∑ x ∈ U, (w:ℝ) * min 1 (D * v x) = ∑ _x ∈ U, min (w:ℝ) D := by
    apply sum_congr rfl
    intro x hx
    rw [mul_min_of_nonneg _ _ hw0.le, mul_one, mul_left_comm, (shell_mem.mp (hs hx)).2, mul_one]
  rw [he, sum_const, nsmul_eq_mul, hc]

lemma Stack.peel (s : Stack v p δ (r+1) A B) (hs : U ⊆ shell A v (width p δ r))
    (hc : U.card = width p δ r) : Stack v p δ r (A \ U) B := by
  have hU : U ⊆ A := fun _ hx => (shell_mem.mp (hs hx)).1
  have hd : Disjoint (A \ U) B := s.disj.mono_left sdiff_subset
  have hsub : A \ U ∪ B ⊆ A ∪ B := union_subset_union sdiff_subset (Subset.refl _)
  refine ⟨hd, fun _ hx => s.pos _ (hsub hx),
    ⟨fun _ hx => s.spec.nonneg _ (hsub hx), ?_⟩, ?_, s.cb⟩
  · intro D hD
    have he := s.spec.eq D hD
    have he' := transform_diff (v := v) hU D
    rw [transform_shell hs hc hD.le] at he'
    unfold transform at he he' ⊢
    rw [sum_union s.disj, sum_range_succ, mul_one] at he
    rw [sum_union hd]
    linarith
  · intro j
    have he := transform_diff (v := v) hU j
    obtain ⟨k,hk⟩ := s.ca j
    rw [hk, transform_shell hs hc (Nat.cast_nonneg _), ← Nat.cast_min] at he
    have hnon : 0 ≤ transform (A \ U) (fun _ => 1) v j := by
      apply sum_nonneg
      intro x hx
      exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _)
        (s.spec.nonneg _ (mem_union_left _ (mem_sdiff.mp hx).1)))
    have hle : min (width p δ r) j ≤ k := Nat.cast_le.mp (by linarith :
      (↑(min (width p δ r) j) : ℝ) ≤ k)
    refine ⟨k-min (width p δ r) j, ?_⟩
    rw [Nat.cast_sub hle]
    linarith

lemma Stack.pick (s : Stack v p δ (r+1) A B) :
    (∃ U ⊆ shell A v (width p δ r), U.card = width p δ r) ∨
    (∃ U ⊆ shell B v (width p δ r), U.card = width p δ r) := by
  let w := width p δ r
  by_cases hw : w = 0
  · exact Or.inl ⟨∅, empty_subset _, hw.symm⟩
  have hpos := Nat.pos_of_ne_zero hw
  have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hpos
  have hcnt : 0 < ((range (r+1)).filter fun i => (w:ℝ) = (width p δ i:ℝ)).card :=
    card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self r),rfl⟩⟩
  have htotal : 0 < ((shell (A ∪ B) v w).card:ℝ) := by
    rw [s.spec.card hw']; exact mul_pos hw' (Nat.cast_pos.mpr hcnt)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp htotal)
  obtain ⟨hx,hv⟩ := shell_mem.mp hx
  rcases mem_union.mp hx with hx | hx
  · left
    have hd := s.spec.whole (subset_union_left (s₁ := A) (s₂ := B)) s.ca hpos
    exact exists_subset_card_eq (Nat.le_of_dvd
      (card_pos.mpr ⟨x,shell_mem.mpr ⟨hx,hv⟩⟩) hd)
  · right
    have hd := s.spec.whole (subset_union_right (s₁ := A) (s₂ := B)) s.cb hpos
    exact exists_subset_card_eq (Nat.le_of_dvd
      (card_pos.mpr ⟨x,shell_mem.mpr ⟨hx,hv⟩⟩) hd)

lemma charge_peel {w : ℕ} (hs : U ⊆ shell A v w) (hc : U.card = w) (B : Finset ι) :
    charge v A B ≤ charge v (A \ U) B + B.card := by
  have hU : U ⊆ A := fun _ hx => (shell_mem.mp (hs hx)).1
  unfold charge
  rw [← sum_sdiff hU]
  apply add_le_add le_rfl
  rw [sum_comm]
  calc
    _ ≤ ∑ _y ∈ B, (1:ℝ) := by
      apply sum_le_sum
      intro y _
      apply (sum_le_sum (s := U) (fun x _ => min_le_left (v x) (v y))).trans
      by_cases hw : w = 0
      · rw [card_eq_zero.mp (hc.trans hw)]; simp
      have hp : 0 < (w:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw
      apply le_of_mul_le_mul_left _ hp
      rw [mul_sum]
      have he : ∑ x ∈ U, (w:ℝ) * v x = ∑ _x ∈ U, (1:ℝ) :=
        sum_congr rfl fun _ hx => (shell_mem.mp (hs hx)).2
      rw [he]; simp [hc]
    _ = _ := by simp

def cap (p δ : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | r+2 => p^(r+1) - δ + cap p δ r

lemma cap_rec (p δ r : ℕ) :
    cap p δ (r+1) = base p δ r - δ + cap p δ (r-1) := by
  cases r <;> simp [base,cap]

structure Bound (v : ι → ℝ) (p δ r : ℕ) (A B : Finset ι) : Prop where
  size : A.card + B.card + δ = base p δ r
  full : charge v A B ≤ cap p δ r
  left : charge v A B ≤ (cap p δ (r-1):ℝ) + A.card
  right : charge v A B ≤ (cap p δ (r-1):ℝ) + B.card

lemma Bound.swap (b : Bound v p δ r A B) : Bound v p δ r B A := by
  refine ⟨by rw [add_comm B.card]; exact b.size, ?_, ?_, ?_⟩
  · rw [charge_swap]; exact b.full
  · rw [charge_swap]; exact b.right
  · rw [charge_swap]; exact b.left

lemma Bound.step (hp : 2 ≤ p) (hδ : δ ≤ 2) (hs : U ⊆ shell A v (width p δ r))
    (hc : U.card = width p δ r) (b : Bound v p δ r (A \ U) B) :
    Bound v p δ (r+1) A B := by
  have hU : U ⊆ A := fun _ hx => (shell_mem.mp (hs hx)).1
  have hsize : (A \ U).card + U.card = A.card :=
    (card_sdiff_of_subset hU).symm ▸ Nat.sub_add_cancel (card_le_card hU)
  have hdom : base p δ r ≤ δ + width p δ r := by
    cases r with
    | zero => simp [base]
    | succ r =>
      rw [width_succ, show base p δ (r+1) = p^(r+1) by simp [base]]
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < p-1)).trans (Nat.le_add_left _ _)
  have bs := b.size
  have hle : B.card ≤ A.card := by omega
  have he := charge_peel hs hc B
  have ht := he.trans (add_le_add b.full (le_refl _))
  constructor
  · rw [← base_next hp hδ]; omega
  · apply he.trans
    rw [cap_rec, Nat.cast_add, Nat.cast_sub (by omega : δ ≤ base p δ r)]
    have he' : ((A \ U).card:ℝ) + B.card + δ = base p δ r := by exact_mod_cast bs
    linarith [b.left]
  · rw [Nat.add_sub_cancel]; exact ht.trans (by gcongr)
  · rw [Nat.add_sub_cancel]; exact ht

lemma Stack.bound (hp : 2 ≤ p) (hδ : δ ≤ 2) (s : Stack v p δ r A B) :
    Bound v p δ r A B := by
  induction r generalizing A B with
  | zero =>
    have hnone : A ∪ B = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨i,hi,_⟩ := s.spec.capture hx (s.pos x hx)
      omega
    obtain ⟨rfl,rfl⟩ := union_eq_empty.mp hnone
    constructor <;> simp [base,cap,charge]
  | succ r ih =>
    rcases s.pick with ⟨U,hU,hc⟩ | ⟨U,hU,hc⟩
    · exact (ih (s.peel hU hc)).step hp hδ hU hc
    · exact ((ih (s.swap.peel hU hc)).step hp hδ hU hc).swap

lemma Stack.dvd_size (hp : 2 ≤ p) (hz : δ = 0) (s : Stack v p δ r A B) : p ∣ A.card := by
  subst δ
  induction r generalizing A B with
  | zero =>
    have h := (s.bound hp (by omega)).size
    simp [base] at h
    simp [h.1]
  | succ r ih =>
    rcases s.pick with ⟨U,hU,hc⟩ | ⟨U,hU,hc⟩
    · have hsub : U ⊆ A := fun _ hx => (shell_mem.mp (hU hx)).1
      have hsize : (A \ U).card + U.card = A.card := by
        rw [card_sdiff_of_subset hsub, Nat.sub_add_cancel (card_le_card hsub)]
      rw [← hsize]
      apply dvd_add (ih (s.peel hU hc))
      rw [hc]
      cases r with
      | zero => simp [width]
      | succ r => rw [width_succ]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    · exact ih (s.swap.peel hU hc).swap

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {p δ n r m : ℕ}

lemma repeated_width (hp : 2 ≤ p) {i j : ℕ} (hij : i < j)
    (he : width p δ i = width p δ j) : p = 2 ∧ δ = 0 ∧ width p δ i = 2 := by
  have hle := (width_mono hp δ hij).trans_eq he.symm
  cases i with
  | zero =>
    rw [width_zero, width_succ, pow_one] at hle
    have hp2 : p = 2 := by
      by_contra! hn
      have hh : p * 2 ≤ p * (p-1) := Nat.mul_le_mul_left _ (by omega)
      omega
    subst p
    rw [width_zero]
    omega
  | succ i =>
    rw [width_succ,width_succ] at hle
    exact False.elim ((Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp
      (Nat.lt_succ_self (i+1))) (by omega : 0 < p-1)).not_ge hle)

lemma Stack.collision {ι : Type*} {A B : Finset ι} {v : ι → ℝ} (s : Stack v p δ r A B)
    (hp : 2 ≤ p) {x y : ι} (hx : x ∈ A) (hy : y ∈ B) (he : v x = v y) :
    p = 2 ∧ δ = 0 ∧ 2 * v x = 1 := by
  obtain ⟨i,_,hi⟩ := s.spec.capture (mem_union_left B hx) (s.pos x (mem_union_left B hx))
  let w := width p δ i
  have h0 : w ≠ 0 := by intro h; change (w:ℝ) * v x = 1 at hi; simp [h] at hi
  have hw := Nat.pos_of_ne_zero h0
  have hA : w ≤ (shell A v w).card := by
    apply Nat.le_of_dvd (card_pos.mpr ⟨x,shell_mem.mpr ⟨hx,hi⟩⟩)
    exact s.spec.whole subset_union_left s.ca hw
  have hB : w ≤ (shell B v w).card := by
    apply Nat.le_of_dvd (card_pos.mpr ⟨y,shell_mem.mpr ⟨hy,by rw [← he]; exact hi⟩⟩)
    exact s.spec.whole subset_union_right s.cb hw
  have hs := s.spec.card (Nat.cast_pos.mpr hw : 0 < (w:ℝ))
  have hu : shell (A ∪ B) v w = shell A v w ∪ shell B v w := filter_union _ _ _
  rw [hu, card_union_of_disjoint
    (show Disjoint (shell A v w) (shell B v w) from s.disj.mono (filter_subset _ _) (filter_subset _ _))] at hs
  have hm : 1 < ((range r).filter fun i => (w:ℝ) = (width p δ i:ℝ)).card := by
    by_contra! h
    have hu' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg w : 0 ≤ (w:ℝ))
    push_cast at hs hu'
    have hA' : (w:ℝ) ≤ (shell A v w).card := by exact_mod_cast hA
    have hB' : (w:ℝ) ≤ (shell B v w).card := by exact_mod_cast hB
    have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
    linarith
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hm
  have ea := Nat.cast_injective (R := ℝ) (mem_filter.mp ha).2
  have eb := Nat.cast_injective (R := ℝ) (mem_filter.mp hb).2
  have hd : p = 2 ∧ δ = 0 ∧ w = 2 := by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [ea]; exact repeated_width hp h (ea.symm.trans eb)
    · rw [eb]; exact repeated_width hp h (eb.symm.trans ea)
  change (w:ℝ) * v x = 1 at hi
  rw [hd.2.2, Nat.cast_ofNat] at hi
  exact ⟨hd.1,hd.2.1,hi⟩

variable [hp : Fact p.Prime]

lemma vp_prod {ι : Type*} (A : Finset ι) (f : ι → PadicAlgCl p) (hn : ∀ x ∈ A, f x ≠ 0) :
    vp (∏ x ∈ A, f x) = ∑ x ∈ A, vp (f x) := by
  induction A using Finset.induction_on with
  | empty => simp [vp]
  | @insert x A hx ih =>
    have h1 := hn x (mem_insert_self _ _)
    have h2 := fun y hy => hn y (mem_insert_of_mem hy)
    rw [prod_insert hx, sum_insert hx, vp_mul h1 (prod_ne_zero_iff.mpr h2), ih h2]

lemma vp_le_norm {x y : PadicAlgCl p} (hy : y ≠ 0) (h : ‖y‖ ≤ ‖x‖) : vp x ≤ vp y := by
  rcases h.eq_or_lt with he|hl
  · simp [vp,he]
  exact (vp_lt hy hl).le

lemma vp_deriv_eval (P : (PadicAlgCl p)[X]) {z : PadicAlgCl p} (hz : z ≠ 0)
    (he : eval z (derivative P) ≠ 0) :
    ∃ j : ℕ, P.coeff (j+1) ≠ 0 ∧
      vp (P.coeff (j+1)) + (j+1).factorization p + (j:ℝ)*vp z ≤ vp (eval z (derivative P)) := by
  obtain ⟨j,_,hj⟩ := (PadicAlgCl.isNonarchimedean p).finset_image_add_of_nonempty
    (fun i => (derivative P).coeff i * z^i)
    (nonempty_range_add_one (n := (derivative P).natDegree))
  rw [← eval_eq_sum_range, coeff_derivative, ← Nat.cast_succ] at hj
  have hne := norm_pos_iff.mp ((norm_pos_iff.mpr he).trans_le hj)
  have h0 := left_ne_zero_of_mul hne
  have hc := left_ne_zero_of_mul h0
  refine ⟨j,hc,?_⟩
  have h := vp_le_norm he hj
  rw [vp_mul h0 (pow_ne_zero _ hz), vp_mul hc (right_ne_zero_of_mul h0), vp_pow, vp_nat] at h
  exact h

lemma deriv_even (hp2 : p = 2) {P : (PadicAlgCl p)[X]} {a : ℕ}
    (hg : gv 2 P = 2*(a:ℝ)) (hc : ∀ i : ℕ, P.coeff i ≠ 0 → ∃ k : ℕ, vp (P.coeff i) = k)
    {z : PadicAlgCl p} (hz : z ≠ 0) (hv : 2*vp z = 1) (he : eval z (derivative P) ≠ 0) :
    (a:ℝ) ≤ vp (eval z (derivative P)) := by
  obtain ⟨j,hj,hj'⟩ := vp_deriv_eval P hz he
  apply le_trans _ hj'
  obtain ⟨k,hk⟩ := hc _ hj
  have h := gv_le (by norm_num : (0:ℝ) < 2) hj
  rw [hg,hk] at h
  have h' : 2*a ≤ 2*k+(j+1) := by exact_mod_cast h
  have h'' : 2*a ≤ 2*k+2*(j+1).factorization p+j := by
    by_cases hd : p ∣ j+1
    · have : 0 < (j+1).factorization p := hp.out.factorization_pos_of_dvd (Nat.succ_ne_zero j) hd
      omega
    · rw [hp2] at hd; omega
  rw [hk]
  have h''' : 2*(a:ℝ) ≤ 2*k+2*((j+1).factorization p:ℝ)+j := by exact_mod_cast h''
  nlinarith

lemma SplitAt.deriv_unit (s : Shape p n r m) {A B : Finset (PadicAlgCl p)}
    (h : SplitAt n A B) {x : PadicAlgCl p} (hx : x ∈ A)
    (hx0 : ‖x‖ = 1) (hx1 : ‖x-1‖ = 1) :
    eval x (derivative (linProd A)) ≠ 0 ∧
    vp (eval x (derivative (linProd A))) + vp (eval x (linProd B)) = r := by
  have hn : 0 < n := by have := s.bound; have := s.pr; omega
  have hn0 : (n : PadicAlgCl p) ≠ 0 := by exact_mod_cast hn.ne'
  have hnp : (n : PadicAlgCl p) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_ne_zero n
  have hm : (x-1) ≠ 0 := norm_ne_zero_iff.mp (hx1.trans_ne one_ne_zero)
  have hpv : vp ((n:PadicAlgCl p)*((n:PadicAlgCl p)+1)) = r := by
    have hmul := vp_nat_product r s.hm s.cop
    rw [vp_mul hn0 hnp]
    rcases s.eq with he|he
    · have hd : p ∣ n+1 := he.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ s.hr.ne') _
      have hcop : p.Coprime n := hp.out.coprime_iff_not_dvd.mpr fun h' =>
        hp.out.not_dvd_one ((Nat.dvd_add_iff_right h').mpr hd)
      rw [vp_nat_cop hcop, zero_add, ← Nat.cast_succ, Nat.succ_eq_add_one, he, Nat.cast_mul, Nat.cast_pow, hmul]
    · have hd : p ∣ n := he.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ s.hr.ne') _
      have hcop : p.Coprime (n+1) := hp.out.coprime_iff_not_dvd.mpr fun h' =>
        hp.out.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h')
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, vp_nat_cop hcop, add_zero, he, Nat.cast_mul, Nat.cast_pow, hmul]
  have hh := h.deriv hx
  rw [h.deriv_fact hx] at hh
  have hnot := hh.trans_ne (mul_ne_zero (mul_ne_zero hn0 hnp) hm)
  have hno := right_ne_zero_of_mul hnot
  have hno' := right_ne_zero_of_mul hno
  refine ⟨left_ne_zero_of_mul hno', ?_⟩
  have he := congrArg vp hh
  rw [vp_mul (left_ne_zero_of_mul hnot) hno, vp_mul (pow_ne_zero _ hm) hno',
    vp_mul (left_ne_zero_of_mul hno') (right_ne_zero_of_mul hno'),
    vp_mul (mul_ne_zero hn0 hnp) hm, hpv, vp_pow, vp_eq_zero hx0, vp_eq_zero hx1] at he
  simpa using he

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {p n r m : ℕ} [hp : Fact p.Prime] {A B : Finset (PadicAlgCl p)}
  {x y ζ : PadicAlgCl p}

lemma vp_pos (h : x ≠ 0) : 0 < vp x ↔ ‖x‖ < 1 := by
  rw [vp, div_pos_iff_of_pos_right (logP p), neg_pos]
  nth_rw 1 [← Real.log_one]
  exact Real.log_lt_log_iff (norm_pos_iff.mpr h) one_pos

lemma vp_distinct (hx : x ≠ ζ) (hy : y ≠ ζ) (h : vp (x-ζ) ≠ vp (y-ζ)) :
    vp (x-y) = min (vp (x-ζ)) (vp (y-ζ)) := by
  rcases lt_trichotomy ‖x-ζ‖ ‖y-ζ‖ with h1 | h1 | h1
  · rw [min_eq_right (vp_lt (sub_ne_zero.mpr hx) h1).le]
    have he : ‖x-y‖ = ‖y-ζ‖ :=
      (norm_sub_rev _ _).trans ((congrArg (fun t => ‖t‖) (sub_sub_sub_cancel_right y x ζ).symm).trans
        (norm_sub_eq h1))
    simp [vp,he]
  · exact False.elim (h (by simp [vp,h1]))
  · rw [min_eq_left (vp_lt (sub_ne_zero.mpr hy) h1).le]
    have he : ‖x-y‖ = ‖x-ζ‖ :=
      (congrArg (fun t => ‖t‖) (sub_sub_sub_cancel_right x y ζ).symm).trans (norm_sub_eq h1)
    simp [vp,he]

lemma SplitAt.stack (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    Stack (fun x => vp (x-ζ)) p (loss ζ) r (patch A (fun x => vp (x-ζ)))
      (patch B (fun x => vp (x-ζ))) :=
  (h.spec s hz).stack h.disj (h.cuts s hz) (h.swap.cuts s hz)

lemma SplitAt.small_shell (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1)
    (h0 : loss ζ = 0) (hx : x ∈ A) : 2 * vp (x-ζ) ≤ 1 := by
  have hs := h.spec s hz
  have hx' := mem_union_left B hx
  rcases (hs.nonneg x hx').eq_or_lt with e|ht
  · change 0 = vp (x-ζ) at e; rw [← e]; norm_num
  obtain ⟨k,_,he⟩ := hs.capture hx' ht
  have h2 : 2 ≤ width p (loss ζ) k := by
    apply le_trans _ (width_mono s.prime.two_le _ (Nat.zero_le k))
    rw [h0, width_zero, Nat.sub_zero]; exact s.prime.two_le
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h2 : (2:ℝ) ≤ width p (loss ζ) k)
    ht.le).trans_eq he

lemma SplitAt.double_cut (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1)
    (h0 : loss ζ = 0) : clipped A ζ 2 = 2 * clipped A ζ 1 := by
  rw [clipped, clipped, mul_sum]
  apply sum_congr rfl
  intro x hx
  have ht := h.small_shell s hz h0 hx
  rw [min_eq_right ht, one_mul, min_eq_right (by linarith)]

lemma SplitAt.first_cut (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1)
    (h0 : loss ζ = 0) : clipped A ζ 1 + clipped B ζ 1 = r := by
  have he := (h.spec s hz).eq 1 one_pos
  rw [transform, sum_union h.disj, transform, h0] at he
  change clipped A ζ 1 + clipped B ζ 1 = _
  rw [clipped, clipped, he]
  have hsz : ∀ i : ℕ, (1:ℝ) ≤ width p 0 i := by
    intro i
    have hw := width_mono s.prime.two_le 0 (Nat.zero_le i)
    rw [width_zero, Nat.sub_zero] at hw
    exact_mod_cast s.prime.pos.trans_le hw
  simp only [min_eq_right (hsz _), sum_const, nsmul_eq_mul, mul_one, card_range]

lemma SplitAt.exceptional (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1)
    (hp2 : p = 2) (h0 : loss ζ = 0) (hx : x ∈ A) (hv : 2*vp (x-ζ) = 1) :
    vp (eval x (linProd B)) ≤ clipped B ζ 1 := by
  have h1 : ζ ≠ 1 := by intro he; rw [loss_eq he] at h0; omega
  have hn := h.not_center s hz
  have hne : x-ζ ≠ 0 := sub_ne_zero.mpr (by intro he; rw [he] at hx; contradiction)
  have hl : ‖ζ-x‖ < 1 := by
    rw [norm_sub_rev]; exact (vp_pos hne).mp (by linarith)
  have hζ := norm_unity s.hm.ne' hz
  have hζ' := unity_separation s.hm s.cop hz h1
  have hu : ‖x‖ = 1 := by
    have he := norm_sub_eq (show ‖ζ-x‖ < ‖ζ‖ by rwa [hζ])
    rwa [sub_sub_cancel,hζ] at he
  have hu' : ‖x-1‖ = 1 := by
    have he := norm_sub_eq (show ‖ζ-x‖ < ‖ζ-1‖ by rw [norm_sub_rev ζ 1, hζ']; exact hl)
    rwa [sub_sub_sub_cancel_left,norm_sub_rev ζ 1,hζ'] at he
  obtain ⟨hg,he⟩ := h.deriv_unit s hx hu hu'
  have ht : eval (x-ζ) (derivative (taylor ζ (linProd A))) = eval x (derivative (linProd A)) := by
    rw [taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero,
      one_mul, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
  obtain ⟨a,ha⟩ := h.cuts s hz 1
  change clipped A ζ (↑(1:ℕ)) = (a:ℝ) at ha
  rw [Nat.cast_one] at ha
  have hgv : gv 2 (taylor ζ (linProd A)) = 2*(a:ℝ) := by
    rw [gv_prod (by norm_num) A hn, h.double_cut s hz h0, ha]
  obtain ⟨G,hG⟩ := h.apoly
  have hc : ∀ i : ℕ, (taylor ζ (linProd A)).coeff i ≠ 0 →
      ∃ k : ℕ, vp ((taylor ζ (linProd A)).coeff i) = k := by
    intro i hi
    have hm := translated_coeff G ζ i
    erw [hG] at hm
    exact vp_adjoin s.hm s.cop hz hm hi
  have hd := deriv_even hp2 hgv hc hne hv (ht.trans_ne hg)
  rw [ht,← ha] at hd
  linarith [h.first_cut s hz h0]

lemma SplitAt.bound_row (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1)
    (hx : x ∈ patch A (fun x => vp (x-ζ))) :
    ∑ y ∈ B, vp (x-y) ≤ ∑ y ∈ B, min (vp (x-ζ)) (vp (y-ζ)) := by
  have hx' := patch_mem.mp hx
  by_cases hc : ∃ y ∈ patch B (fun x => vp (x-ζ)), vp (x-ζ) = vp (y-ζ)
  · obtain ⟨y,hy,he⟩ := hc
    obtain ⟨hp2,h0,hv⟩ := (h.stack s hz).collision s.prime.two_le hx hy he
    have hu := h.exceptional s hz hp2 h0 hx'.1 hv
    have hxy : ∀ y ∈ B, x-y ≠ 0 := fun y hy => sub_ne_zero.mpr
      (by rintro rfl; exact disjoint_left.mp h.disj hx'.1 hy)
    rw [linProd_eval, vp_prod B _ hxy] at hu
    apply hu.trans
    apply sum_le_sum
    intro y hy
    have ht := h.swap.small_shell s hz h0 hy
    change 2 * vp (x-ζ) = 1 at hv
    rw [one_mul, min_eq_right (by linarith : vp (y-ζ) ≤ vp (x-ζ))]
    exact min_le_right _ _
  apply sum_le_sum
  intro y hy
  have hne : vp (x-ζ) ≠ vp (y-ζ) := by
    intro he
    exact hc ⟨y, patch_mem.mpr ⟨hy, hx'.2.trans_eq he⟩, he⟩
  exact (vp_distinct (by intro e; subst x; exact h.not_center s hz hx'.1)
    (by intro e; subst y; exact h.swap.not_center s hz hy) hne).le

lemma SplitAt.bound_patch (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    ∑ x ∈ patch A (fun x => vp (x-ζ)), ∑ y ∈ B, vp (x-y) ≤ cap p (loss ζ) r := by
  apply (sum_le_sum fun _ hx => h.bound_row s hz hx).trans
  apply le_trans _ ((h.stack s hz).bound s.prime.two_le (loss_le ζ)).full
  apply sum_le_sum
  intro x hx
  apply le_of_eq; symm
  apply sum_subset (patch_sub _ _)
  intro y hy hn
  have hle := (h.spec s hz).nonneg y (mem_union_right A hy)
  have he := hle.eq_of_not_lt (fun hp => hn (patch_mem.mpr ⟨hy,hp⟩))
  exact (min_eq_right (he.ge.trans (patch_mem.mp hx).2.le)).trans he.symm

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {p n r m : ℕ} [hp : Fact p.Prime] {A B : Finset (PadicAlgCl p)}
  {x y ζ η : PadicAlgCl p}

def centers (p m : ℕ) [Fact p.Prime] := nthRootsFinset m (1:PadicAlgCl p)
def near (A : Finset (PadicAlgCl p)) (ζ : PadicAlgCl p) := patch A fun x => vp (x-ζ)
def cohort (A : Finset (PadicAlgCl p)) (m : ℕ) := (centers p m).biUnion (near A)

lemma center_mem (hm : 0 < m) : ζ ∈ centers p m ↔ ζ^m = 1 := mem_nthRootsFinset hm _

lemma center_card (p : ℕ) [Fact p.Prime] (hm : 0 < m) : (centers p m).card = m := by
  have hm0 : (m:PadicAlgCl p) ≠ 0 := by exact_mod_cast hm.ne'
  have hs := separable_X_pow_sub_C (1:PadicAlgCl p) hm0 one_ne_zero
  rw [centers, nthRootsFinset_def, nthRoots, Multiset.toFinset_card_of_nodup (nodup_roots hs)]
  change ((X^m - C (1:PadicAlgCl p)).roots.card) = _
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots.symm, natDegree_X_pow_sub_C]

lemma unity_distance (hm : 0 < m) (hc : p.Coprime m) (hz : ζ^m = 1) (he : η^m = 1)
    (hne : ζ ≠ η) : ‖ζ-η‖ = 1 := by
  have h0 : ζ ≠ 0 := norm_ne_zero_iff.mp ((norm_unity hm.ne' hz).trans_ne one_ne_zero)
  have hh := unity_separation hm hc
    (show (η/ζ)^m = 1 by rw [div_pow,he,hz,div_one])
    (fun h => hne ((div_eq_one_iff_eq h0).mp h).symm)
  rw [← div_self h0, ← sub_div, norm_div, norm_unity hm.ne' hz, div_one] at hh
  exact hh

lemma near_mem (h : x ∈ near A ζ) : x ∈ A ∧ ‖x-ζ‖ < 1 := by
  obtain ⟨ha,hv⟩ := patch_mem.mp h
  refine ⟨ha,?_⟩
  by_cases he : x-ζ = 0
  · simp [he]
  exact (vp_pos he).mp hv

lemma near_unit (hm : 0 < m) (hz : ζ^m = 1) (h : x ∈ near A ζ) : ‖x‖ = 1 := by
  have he := norm_unity hm.ne' hz
  have hh := norm_sub_eq (show ‖ζ-x‖ < ‖ζ‖ from
    (norm_sub_rev ζ x).trans_lt ((near_mem h).2.trans_eq he.symm))
  rwa [sub_sub_cancel, he] at hh

lemma near_disjoint (A : Finset (PadicAlgCl p)) (hm : 0 < m) (hc : p.Coprime m) :
    (↑(centers p m) : Set (PadicAlgCl p)).PairwiseDisjoint (near A) := by
  intro ζ hz η he hn
  apply disjoint_left.mpr
  intro x hx hy
  have h1 := (near_mem hx).2
  have h2 := (near_mem hy).2
  have hlt := (norm_sub (x-η) (x-ζ)).trans_lt (max_lt h2 h1)
  rw [sub_sub_sub_cancel_left, unity_distance hm hc ((center_mem hm).mp hz)
    ((center_mem hm).mp he) hn] at hlt
  exact lt_irrefl _ hlt

lemma cohort_sub (A : Finset (PadicAlgCl p)) (m : ℕ) : cohort A m ⊆ A :=
  biUnion_subset.mpr fun _ _ => patch_sub _ _

lemma cohort_unit (hm : 0 < m) (h : x ∈ cohort A m) : ‖x‖ = 1 := by
  obtain ⟨ζ,hz,hx⟩ := mem_biUnion.mp h
  exact near_unit hm ((center_mem hm).mp hz) hx

lemma center_loss (p : ℕ) [Fact p.Prime] (hm : 0 < m) :
    ∑ ζ ∈ centers p m, loss ζ = 2 := by
  have h1 : (1:PadicAlgCl p) ∈ centers p m := (center_mem hm).mpr (one_pow _)
  rw [sum_eq_single_of_mem _ h1 (fun _ _ h => loss_ne h), loss_eq rfl]

lemma SplitAt.cohort_size (h : SplitAt n A B) (s : Shape p n r m) :
    (cohort A m).card + (cohort B m).card + 2 = p^r*m := by
  have he : ∑ ζ ∈ centers p m, ((near A ζ).card + (near B ζ).card + loss ζ) =
      ∑ _ζ ∈ centers p m, p^r := by
    apply sum_congr rfl
    intro ζ hz
    have hb := ((h.stack s ((center_mem s.hm).mp hz)).bound s.prime.two_le (loss_le ζ)).size
    rw [base, if_neg s.hr.ne'] at hb
    exact hb
  rw [sum_add_distrib, sum_add_distrib, center_loss _ s.hm,
    ← card_biUnion (near_disjoint A s.hm s.cop), ← card_biUnion (near_disjoint B s.hm s.cop),
    sum_const, center_card _ s.hm, smul_eq_mul, mul_comm m] at he
  exact he

lemma normprod_eval_zero (A : Finset (PadicAlgCl p)) :
    ‖eval 0 (linProd A)‖ = ∏ x ∈ A, ‖x‖ := by
  simp [linProd_eval, norm_prod]

lemma SplitAt.prod_const (h : SplitAt n A B) :
    ‖(n:PadicAlgCl p)‖ = (∏ x ∈ A, ‖x‖)*(∏ y ∈ B, ‖y‖) := by
  have he := congrArg (eval (0:PadicAlgCl p)) h.fact
  rw [tri_eval, zero_pow (by omega : n+1 ≠ 0), mul_zero, sub_zero, zero_add,
    eval_mul, eval_pow, eval_sub, eval_X, eval_C, zero_sub, neg_sq, one_pow, one_mul, eval_mul] at he
  rw [he, norm_mul, normprod_eval_zero, normprod_eval_zero]

lemma SplitAt.leftover (h : SplitAt n A B) (s : Shape p n r m)
    (hsize : A.card+B.card+1 = n) (hx : x ∈ A) (hout : x ∉ cohort A m) :
    ‖x‖ < 1 ∧ cohort B m = B := by
  have hlt : (cohort A m).card < A.card :=
    card_lt_card ⟨cohort_sub A m, fun hh => hout (hh hx)⟩
  have hle := card_le_card (cohort_sub B m)
  have he := h.cohort_size s
  have hn : n = p^r*m := s.eq.resolve_left (by omega)
  have hb : cohort B m = B := eq_of_subset_of_card_le (cohort_sub B m) (by omega)
  have ha : insert x (cohort A m) = A := by
    apply eq_of_subset_of_card_le (insert_subset hx (cohort_sub A m))
    rw [card_insert_of_notMem hout]; omega
  refine ⟨?_,hb⟩
  have hnorm : ‖(n:PadicAlgCl p)‖ < 1 :=
    (nat_norm_lt_one n).mpr (by rw [hn]; exact dvd_mul_of_dvd_left (dvd_pow_self _ s.hr.ne') _)
  rw [h.prod_const, ← ha, ← hb, prod_insert hout,
    prod_eq_one (s := cohort A m) (fun _ hy => cohort_unit s.hm hy),
    prod_eq_one (s := cohort B m) (fun _ hy => cohort_unit s.hm hy), mul_one, mul_one] at hnorm
  exact hnorm

lemma SplitAt.sum_classes {M : Type*} [AddCommMonoid M] (h : SplitAt n A B)
    (s : Shape p n r m) (hsize : A.card+B.card+1 = n) (f : PadicAlgCl p → M)
    (hf : ∀ x ∈ A, ‖x‖ < 1 → cohort B m = B → f x = 0) :
    ∑ x ∈ A, f x = ∑ ζ ∈ centers p m, ∑ x ∈ near A ζ, f x := by
  rw [← sum_biUnion (near_disjoint A s.hm s.cop)]
  symm
  apply sum_subset (cohort_sub A m)
  intro x hx hout
  obtain ⟨h1,h2⟩ := h.leftover s hsize hx hout
  exact hf x hx h1 h2

lemma SplitAt.bound_all (h : SplitAt n A B) (s : Shape p n r m)
    (hsize : A.card+B.card+1 = n) :
    ∑ x ∈ A, ∑ y ∈ B, vp (x-y) ≤ ∑ ζ ∈ centers p m, (cap p (loss ζ) r : ℝ) := by
  rw [h.sum_classes s hsize (fun x => ∑ y ∈ B, vp (x-y)) ?_]
  · exact sum_le_sum fun _ hz => h.bound_patch s ((center_mem s.hm).mp hz)
  intro x _ hx hb
  apply sum_eq_zero
  intro y hy
  have ht := cohort_unit s.hm (show y ∈ cohort B m by rwa [hb])
  exact vp_eq_zero ((norm_sub_rev _ _).trans ((norm_sub_eq (hx.trans_eq ht.symm)).trans ht))

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {p n r m : ℕ} [hp : Fact p.Prime] {A B : Finset (PadicAlgCl p)}
  {x y ζ : PadicAlgCl p}

def moment {K : Type*} [Field K] (x : K) := x - x⁻¹

lemma sum_small {ι : Type*} (A : Finset ι) (f : ι → PadicAlgCl p)
    (h : ∀ x ∈ A, ‖f x‖ < 1) : ‖∑ x ∈ A, f x‖ < 1 := by
  rcases A.eq_empty_or_nonempty with h0|h0
  · simp [h0]
  obtain ⟨x,hx,he⟩ := (PadicAlgCl.isNonarchimedean p).finset_image_add_of_nonempty f h0
  exact he.trans_lt (h x hx)

lemma moment_norm_le (hx : ‖x‖ = 1) : ‖moment x‖ ≤ 1 :=
  (norm_sub _ _).trans (max_le hx.le (by rw [norm_inv, hx, inv_one]))

lemma moment_close (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x-y‖ < 1) :
    ‖moment x - moment y‖ < 1 := by
  have h0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have h1 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have he : x⁻¹ - y⁻¹ = (y-x)/(x*y) := by field_simp
  rw [moment, moment, sub_sub_sub_comm, he]
  apply (norm_sub _ _).trans_lt
  rw [norm_div, norm_mul, hx, hy, norm_sub_rev y x, mul_one, div_one, max_self]
  exact h

lemma SplitAt.near_small (h : SplitAt n A B) (s : Shape p n r m) (hz : ζ^m = 1) :
    ‖∑ x ∈ near A ζ, moment x‖ < 1 := by
  have h0 : ‖∑ x ∈ near A ζ, (moment x - moment ζ)‖ < 1 := by
    apply sum_small
    intro x hx
    exact moment_close (near_unit s.hm hz hx) (norm_unity s.hm.ne' hz) (near_mem hx).2
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h0
  have h1 : ‖((near A ζ).card:PadicAlgCl p) * moment ζ‖ < 1 := by
    by_cases hn : ζ = 1
    · simp [hn,moment]
    have hd : p ∣ (near A ζ).card := (h.stack s hz).dvd_size s.prime.two_le (loss_ne hn)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (moment_norm_le (norm_unity s.hm.ne' hz))).trans_lt
      ((nat_norm_lt_one _).mpr hd)
  have hh := (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt h0 h1)
  rwa [sub_add_cancel] at hh

lemma SplitAt.moment_small (h : SplitAt n A B) (s : Shape p n r m)
    (hsize : A.card + B.card + 1 = n) (hu : ∀ x ∈ A, ‖x‖ = 1) :
    ‖∑ x ∈ A, moment x‖ < 1 := by
  rw [h.sum_classes s hsize moment (fun x hx he _ => False.elim (he.ne (hu x hx)))]
  exact sum_small _ _ fun _ hz => h.near_small s ((center_mem s.hm).mp hz)

lemma SplitAt.all_units (h : SplitAt n A B) (hn : 0 < n) (hunit : ‖eval 0 (linProd A)‖ = 1) :
    ∀ x ∈ A, ‖x‖ = 1 := by
  intro x hx
  rw [normprod_eval_zero, ← mul_prod_erase _ _ hx] at hunit
  apply le_antisymm (h.norm_le hn hx)
  have hi : ∏ y ∈ A.erase x, ‖y‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ hy => h.norm_le hn (mem_of_mem_erase hy))
  exact hunit.ge.trans (mul_le_of_le_one_right (norm_nonneg _) hi)

lemma int_norm_lt_one (a : ℤ) :
    ‖(a : PadicAlgCl p)‖ < 1 ↔ p ∣ a.natAbs := by
  rw [← nat_norm_lt_one (p := p)]
  cases a with
  | ofNat k => simp
  | negSucc k =>
    simp
    rw [← neg_add,norm_neg,add_comm (1 : PadicAlgCl p)]

lemma SplitAt.moment_dvd (h : SplitAt n A B) (s : Shape p n r m)
    (hsize : A.card + B.card + 1 = n) {a J : ℤ} (ha : eval 0 (linProd A) = a)
    (hj : (J : PadicAlgCl p) = a * ∑ x ∈ A, moment x) (hpa : ¬p ∣ a.natAbs) :
    p ∣ J.natAbs := by
  have hu : ‖(a:PadicAlgCl p)‖ = 1 :=
    (IsUltrametricDist.norm_intCast_le_one _ _).eq_of_not_lt (mt (int_norm_lt_one _).mp hpa)
  have hn : 0 < n := by omega
  apply (int_norm_lt_one _).mp
  rw [hj, norm_mul, hu, one_mul]
  exact h.moment_small s hsize (h.all_units hn (by rw [ha,hu]))

end ShortSeries
end

/-
A217785, resultant and Archimedean argument. A factor of the reciprocal
polynomial determines an integral resultant. We compare its valuation sum
with a lower bound obtained by scaling a complex Vandermonde determinant
and applying the arithmetic-geometric mean inequality to its Gram matrix.
-/

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

def ct (G : ℤ[X]) := (eval 0 G).natAbs
def atOne (G : ℤ[X]) := (eval 1 G).natAbs
def idx (G : ℤ[X]) := eval 0 (derivative G) - eval 0 G * G.nextCoeff
def cross (G H : ℤ[X]) := (resultant G H).natAbs
def disc (G : ℤ[X]) := cross G (derivative G)

structure Factor (n : ℕ) (G H : ℤ[X]) : Prop where
  hn : 2 ≤ n
  mon : G.Monic
  mon' : H.Monic
  dg : 0 < G.natDegree
  dh : 0 < H.natDegree
  fact : tri ℤ n = (X - C 1)^2 * (G * H)

variable {n : ℕ} {G H : ℤ[X]}

lemma Factor.swap (h : Factor n G H) : Factor n H G :=
  ⟨h.hn,h.mon',h.mon,h.dh,h.dg,by rw [h.fact, mul_comm H G]⟩

lemma Factor.size (h : Factor n G H) : G.natDegree + H.natDegree + 1 = n := by
  have hn := h.hn
  have h1 : (C ((n:ℤ)+1)*X).natDegree < (X^(n+1) : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; omega)
  have he : (tri ℤ n).natDegree = n+1 := by
    rw [tri, natDegree_add_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt h1,
      natDegree_X_pow]
    rw [natDegree_C,natDegree_sub_eq_left_of_natDegree_lt h1,natDegree_X_pow]
    omega
  rw [h.fact, ((monic_X_sub_C _).pow _).natDegree_mul (h.mon.mul h.mon'),
    natDegree_pow, natDegree_X_sub_C, h.mon.natDegree_mul h.mon'] at he
  omega

lemma Factor.prod0 (h : Factor n G H) : eval 0 G * eval 0 H = n := by
  have he := congrArg (eval (0:ℤ)) h.fact
  simpa [tri_eval] using he.symm

lemma Factor.ct_mul (h : Factor n G H) : ct G * ct H = n := by
  rw [ct,ct,← Int.natAbs_mul,h.prod0,Int.natAbs_natCast]

lemma Factor.prod1 (h : Factor n G H) : eval 1 G * eval 1 H = ((n+1).choose 2 : ℤ) := by
  have he := tri_coeff n (1:ℤ) (le_refl 2)
  rw [h.fact, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right, one_pow, one_mul,
    show (2:ℕ) = 0+2 from rfl, coeff_X_pow_mul, taylor_coeff, hasseDeriv_zero] at he
  change eval 1 (G*H) = _ at he
  rwa [eval_mul] at he

lemma Factor.atOne_mul (h : Factor n G H) : atOne G * atOne H = (n+1).choose 2 := by
  rw [atOne,atOne,← Int.natAbs_mul,h.prod1,Int.natAbs_natCast]

lemma Factor.one_pos (h : Factor n G H) : 0 < atOne G := by
  have hn := h.hn
  have he := h.atOne_mul
  have hp := Nat.choose_pos (by omega : 2 ≤ n+1)
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0,zero_mul] at he; omega

lemma Factor.one_le (h : Factor n G H) : 2 * atOne G ≤ n*(n+1) := by
  have he := Nat.le_mul_of_pos_right (atOne G) h.swap.one_pos
  rw [h.atOne_mul, Nat.choose_two_right, Nat.add_sub_cancel] at he
  exact (Nat.mul_le_mul_left 2 he).trans ((Nat.mul_div_le _ _).trans_eq (Nat.mul_comm _ _))

lemma Factor.linear (h : Factor n G H) :
    eval 0 (derivative G)*eval 0 H + eval 0 G*eval 0 (derivative H) = (n:ℤ)-1 := by
  have he := tri_deriv n (0:ℤ)
  have hn : n ≠ 0 := (by have := h.hn; omega)
  rw [h.fact,derivative_mul,derivative_mul, derivative_pow] at he
  simp [hn] at he
  linear_combination he + 2 * h.prod0

lemma Factor.bezout (h : Factor n G H) :
    eval 0 G * (eval 0 (derivative H) + G.nextCoeff * eval 0 H - eval 0 H)
      + idx G * eval 0 H = -1 := by
  unfold idx
  linear_combination h.linear - h.prod0

lemma Factor.no_common (h : Factor n G H) {d : ℕ} (hd : d ∣ ct G)
    (hd' : d ∣ ct H ∨ d ∣ (idx G).natAbs) : d ∣ 1 := by
  have hd0 := Int.ofNat_dvd_left.mpr hd
  have hd1 : (d:ℤ) ∣ idx G * eval 0 H := by
    rcases hd' with h0|h0
    · exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr h0) _
    · exact dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr h0) _
  have he := dvd_add (dvd_mul_of_dvd_left hd0
    (eval 0 (derivative H) + G.nextCoeff * eval 0 H - eval 0 H)) hd1
  rw [h.bezout, dvd_neg, Int.ofNat_dvd_left] at he
  exact he

lemma Factor.cop (h : Factor n G H) : (ct G).Coprime (ct H) :=
  Nat.dvd_one.mp (h.no_common (Nat.gcd_dvd_left _ (ct H)) (Or.inl (Nat.gcd_dvd_right _ _)))

lemma Factor.idx_nz (h : Factor n G H) (ha : 2 ≤ ct G) : (idx G).natAbs ≠ 0 := by
  intro hz
  have he := Nat.dvd_one.mp (h.no_common (dvd_refl _) (Or.inr (by rw [hz]; exact dvd_zero _)))
  omega

def liftP (K : Type*) [Field K] (G : ℤ[X]) := G.map (algebraMap ℤ K)
def zr (K : Type*) [Field K] (G : ℤ[X]) := (liftP K G).roots.toFinset

variable {K : Type*} [Field K]

lemma lift_monic (K : Type*) [Field K] (hm : G.Monic) : (liftP K G).Monic := hm.map _
lemma lift_eval_zero (K : Type*) [Field K] (G : ℤ[X]) :
    eval 0 (liftP K G) = (↑(eval 0 G):K) := by rw [liftP,eval_zero_map]; rfl

lemma lift_eval_one (K : Type*) [Field K] (G : ℤ[X]) :
    eval 1 (liftP K G) = (↑(eval 1 G):K) := by
  rw [liftP,eval_map,← map_one (algebraMap ℤ K),eval₂_at_apply]; rfl

lemma Factor.lift_fact (h : Factor n G H) (K : Type*) [Field K] :
    tri K n = (X - C 1)^2 * (liftP K G * liftP K H) := by
  have hh := congrArg (Polynomial.map (algebraMap ℤ K)) h.fact
  simpa [liftP,tri,Polynomial.map_add,Polynomial.map_sub] using hh

lemma zr_mem {x : K} (hm : G.Monic) :
    x ∈ zr K G ↔ eval x (liftP K G) = 0 := by
  rw [zr,Multiset.mem_toFinset,mem_roots (lift_monic K hm).ne_zero]
  rfl

variable [CharZero K]

lemma Factor.not_one (h : Factor n G H) (K : Type*) [Field K] [CharZero K] : (1:K) ∉ zr K G := by
  rw [zr_mem h.mon,lift_eval_one,Int.cast_eq_zero]
  intro he
  have hp := h.one_pos
  simp [atOne,he] at hp

lemma Factor.root_deriv (h : Factor n G H) {x : K} (hx : x ∈ zr K G) :
    x * (x-1) * eval x (derivative (liftP K G)) * eval x (liftP K H) = (n:K)*((n:K)+1) := by
  have h1 : x ≠ 1 := fun he => h.not_one K (he ▸ hx)
  have he := (zr_mem h.mon).mp hx
  have he' : x^(n+1) - ((n:K)+1)*x + n = 0 := by
    rw [← tri_eval,h.lift_fact,eval_mul,eval_mul,he]; ring
  have hd := tri_deriv n x
  rw [h.lift_fact, derivative_mul, derivative_mul] at hd
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_add, he, zero_mul, mul_zero,
    zero_add] at hd
  apply mul_left_cancel₀ (sub_ne_zero.mpr h1)
  linear_combination x * hd + ((n:K)+1) * he'

lemma Factor.root_distinct (h : Factor n G H) {x : K} (hx : x ∈ zr K G) :
    eval x (derivative (liftP K G)) ≠ 0 ∧ eval x (liftP K H) ≠ 0 := by
  have hn : (n:K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := h.hn; omega)
  have hnp : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have he := (h.root_deriv hx).trans_ne (mul_ne_zero hn hnp)
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul he), right_ne_zero_of_mul he⟩

lemma Factor.disjoint (h : Factor n G H) (K : Type*) [Field K] [CharZero K] :
    Disjoint (zr K G) (zr K H) :=
  disjoint_left.mpr fun _ hx hy => (h.root_distinct hx).2 ((zr_mem h.mon').mp hy)

lemma Factor.nodup (h : Factor n G H) (K : Type*) [Field K] [CharZero K] :
    (liftP K G).roots.Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro x
  rw [count_roots]
  by_contra! hh
  have he := (one_lt_rootMultiplicity_iff_isRoot
    (lift_monic K h.mon).ne_zero).mp hh
  exact (h.root_distinct ((zr_mem h.mon).mpr he.1)).1 he.2

lemma Factor.val_roots (h : Factor n G H) (K : Type*) [Field K] [CharZero K] :
    (zr K G).val = (liftP K G).roots := by
  rw [zr,← Multiset.toFinset_eq (h.nodup K)]

lemma Factor.zr_card (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    (zr K G).card = G.natDegree := by
  rw [Finset.card_def,h.val_roots,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    liftP,h.mon.natDegree_map]

lemma Factor.split_lift (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    liftP K G = linProd (zr K G) := by
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (lift_monic K h.mon),← h.val_roots]
  rfl

lemma Factor.split (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    SplitAt n (zr K G) (zr K H) :=
  ⟨h.disjoint K, by rw [h.lift_fact,h.split_lift,h.swap.split_lift],
    h.not_one K,h.swap.not_one K,⟨G,h.split_lift K⟩,⟨H,h.swap.split_lift K⟩⟩

lemma Factor.zr_size (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    (zr K G).card+(zr K H).card+1 = n := by rw [h.zr_card,h.swap.zr_card,h.size]

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {n : ℕ} {G H : ℤ[X]}

lemma linProd_deriv_zero {K : Type*} [Field K] {A : Finset K} (hA : ∀ x ∈ A, x ≠ 0) :
    eval 0 (derivative (linProd A)) = -(eval 0 (linProd A)) * ∑ x ∈ A, x⁻¹ := by
  rw [linProd_eval, mul_sum]
  unfold linProd
  rw [derivative_prod_finset, eval_finsetSum]
  refine sum_congr rfl fun x hx => ?_
  rw [eval_mul, derivative_X_sub_C, eval_one, mul_one, eval_prod, ← mul_prod_erase _ _ hx]
  simp only [eval_sub, eval_X, eval_C, zero_sub]
  have hz := hA x hx
  field_simp

lemma Factor.idx_eq (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    (idx G:K) = (eval 0 (linProd (zr K G))) * ∑ x ∈ zr K G, moment x := by
  have hn : 0 < n := by have := h.hn; omega
  have hh := linProd_deriv_zero (fun x hx => (h.split K).root_nz hn hx)
  rw [← h.split_lift, lift_eval_zero, liftP, derivative_map, eval_zero_map] at hh
  change (↑(eval 0 (derivative G)):K) = -↑(eval 0 G) * _ at hh
  have he := (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic (lift_monic K h.mon)
  rw [← h.val_roots,liftP,nextCoeff_map (FaithfulSMul.algebraMap_injective ℤ K)] at he
  have hnext : (G.nextCoeff:K) = -∑ x ∈ zr K G, x := by
    simp only [Finset.sum,Multiset.map_id']; exact he
  rw [idx, Int.cast_sub, Int.cast_mul, hh, hnext, ← h.split_lift, lift_eval_zero]
  simp only [moment, sum_sub_distrib]
  ring

lemma Factor.res_eq (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (Q : ℤ[X]) :
    (↑(resultant G Q) : K) = ∏ x ∈ zr K G, eval x (liftP K Q) := by
  have he := resultant_eq_prod_eval (liftP K G) (liftP K Q) Q.natDegree natDegree_map_le
    (IsAlgClosed.splits _)
  rw [(lift_monic K h.mon).leadingCoeff, one_pow, one_mul, ← h.val_roots] at he
  unfold liftP at he
  rw [h.mon.natDegree_map, resultant_map_map] at he
  exact he

lemma Factor.exact_prod (h : Factor n G H) :
    eval 0 G * eval 1 G * resultant G (derivative G) * resultant G H =
      ((n:ℤ)*(n+1))^G.natDegree := by
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_natCast,Int.cast_one]
  rw [h.res_eq ℂ (derivative G),h.res_eq ℂ H,← lift_eval_zero,← lift_eval_one,
    h.split_lift,linProd_eval, linProd_eval,
    ← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  have he : ∀ x ∈ zr ℂ G, (0-x)*(1-x)*eval x (liftP ℂ (derivative G))*eval x (liftP ℂ H) =
      (n:ℂ)*(n+1) := by
    intro x hx
    rw [show (0-x)*(1-x) = x*(x-1) by ring]
    have hf := h.root_deriv hx
    rw [liftP, derivative_map] at hf
    exact hf
  rw [prod_congr rfl he, prod_const, h.zr_card]

lemma Factor.product (h : Factor n G H) :
    ct G * atOne G * disc G * cross G H = (n*(n+1))^G.natDegree := by
  have he := congrArg Int.natAbs h.exact_prod
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at he
  rw [show (n:ℤ)+1 = ↑(n+1:ℕ) by simp,Int.natAbs_natCast] at he
  exact he

lemma Factor.cross_pos (h : Factor n G H) : 0 < cross G H := by
  have hn := h.hn
  have he := h.product
  have hn' : 0 < (n*(n+1))^G.natDegree := by
    have : 0 < n := by omega
    positivity
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he; omega

lemma Factor.disc_pos (h : Factor n G H) : 0 < disc G := by
  have hn := h.hn
  have he := h.product
  have hn' : 0 < (n*(n+1))^G.natDegree := by
    have : 0 < n := by omega
    positivity
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero,zero_mul] at he; omega

lemma Factor.cross_dvd {p : ℕ} (h : Factor n G H) (hp : p.Prime) (hd : p ∣ cross G H) :
    p ∣ n*(n+1) := hp.dvd_of_dvd_pow (h.product ▸ dvd_mul_of_dvd_right hd _)

lemma Shape.of_dvd {p : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n*(n+1)) :
    ∃ m, Shape p n ((n*(n+1)).factorization p) m := by
  have hr := hp.factorization_pos_of_dvd (mul_pos hn (Nat.succ_pos _)).ne' hd
  rw [Nat.factorization_mul hn.ne' (Nat.succ_ne_zero n), Finsupp.add_apply] at hr ⊢
  rcases hp.dvd_mul.mp hd with h|h
  · have hn' : ¬p ∣ n+1 := fun h' => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr h')
    rw [Nat.factorization_eq_zero_of_not_dvd hn',add_zero] at hr ⊢
    exact ⟨_,hp,hr,Nat.ordCompl_pos p hn.ne', Nat.coprime_ordCompl hp hn.ne',
      Or.inr (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm⟩
  · have hn' : ¬p ∣ n := fun h' => hp.not_dvd_one ((Nat.dvd_add_iff_right h').mpr h)
    rw [Nat.factorization_eq_zero_of_not_dvd hn',zero_add] at hr ⊢
    exact ⟨_,hp,hr,Nat.ordCompl_pos p (Nat.succ_ne_zero n), Nat.coprime_ordCompl hp (Nat.succ_ne_zero n),
      Or.inl (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm⟩

lemma Factor.rad_dvd {p : ℕ} (h : Factor n G H) (hp : p.Prime)
    (hd : p ∣ ct H * (n+1)) : p ∣ (idx G).natAbs := by
  have hn : 0 < n := by have := h.hn; omega
  have he : p ∣ n*(n+1) := by
    rw [← h.ct_mul] at hd ⊢
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hd _
  have hn' : ¬p ∣ ct G := by
    intro ha
    rcases hp.dvd_mul.mp hd with hh|hh
    · exact hp.not_dvd_one (h.no_common ha (Or.inl hh))
    · have he' : p ∣ n := by rw [← h.ct_mul]; exact dvd_mul_of_dvd_left ha _
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right he').mpr hh)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,s⟩ := Shape.of_dvd hp hn he
  apply (h.split (PadicAlgCl p)).moment_dvd s (h.zr_size _) _ _ hn'
  · rw [← h.split_lift,lift_eval_zero]
  · rw [h.idx_eq (PadicAlgCl p),← h.split_lift,lift_eval_zero]

lemma Factor.res_vp {p : ℕ} [hp : Fact p.Prime] (h : Factor n G H) :
    ((cross G H).factorization p : ℝ) =
      ∑ x ∈ zr (PadicAlgCl p) G, ∑ y ∈ zr (PadicAlgCl p) H, vp (x-y) := by
  rw [cross,← vp_int (p := p),h.res_eq (PadicAlgCl p),
    vp_prod _ _ (fun _ hx => (h.root_distinct hx).2)]
  refine sum_congr rfl fun x hx => ?_
  rw [h.swap.split_lift,linProd_eval]
  exact vp_prod _ _ fun y hy => sub_ne_zero.mpr
    (by rintro rfl; exact disjoint_left.mp (h.disjoint _) hx hy)

lemma Factor.local_bound {p : ℕ} (h : Factor n G H) (hp : p.Prime) (hd : p ∣ n*(n+1)) :
    ((cross G H).factorization p : ℝ) + 2*(((n*(n+1)).factorization p / 2 : ℕ) : ℝ) ≤
      ((n+1) / p ^ ((n*(n+1)).factorization p) : ℕ) * (cap p 0 ((n*(n+1)).factorization p) : ℝ) := by
  have hn : 0 < n := by have := h.hn; omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,s⟩ := Shape.of_dvd hp hn hd
  let r := (n*(n+1)).factorization p
  have haux : ∀ (δ : ℕ), δ ≤ 2 → ∀ j : ℕ, cap p δ j + δ*(j/2) = cap p 0 j := by
    intro δ hδ j
    induction j using Nat.twoStepInduction with
    | zero => simp [cap]
    | one => simp [cap]
    | more j ih _ =>
      rw [cap,cap,show (j+2)/2 = j/2+1 by omega, Nat.mul_succ]
      have he : δ ≤ p^(j+1) := hδ.trans (one_lt_pow₀ hp.one_lt (by omega))
      omega
  have he := (h.split (PadicAlgCl p)).bound_all s (h.zr_size _)
  have hsum : ∑ ζ ∈ centers p m, (cap p (loss ζ) r + loss ζ * (r/2)) = m * cap p 0 r := by
    rw [sum_congr rfl (fun ζ _ => haux _ (loss_le ζ) r), sum_const, center_card _ s.hm, smul_eq_mul]
  rw [sum_add_distrib,← sum_mul,center_loss _ s.hm] at hsum
  have hmul : p^r*m ≤ n+1 := by
    have hk : n + 1 = p^r*m ∨ n = p^r*m := s.eq
    omega
  have hle : m ≤ (n+1)/p^r := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr
    (by rw [mul_comm];exact hmul)
  rw [h.res_vp (p := p)]
  apply (add_le_add he (le_refl _)).trans
  have hu := hsum.le.trans (Nat.mul_le_mul_right _ hle)
  exact_mod_cast hu

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset Real
open scoped Classical

variable {n : ℕ} {G H : ℤ[X]} {x : ℂ}

lemma Factor.root_outer (h : Factor n G H) (hx : x ∈ zr ℂ G) : 1 < ‖x‖ := by
  by_contra! hn
  have h1 : x ≠ 1 := fun e => h.not_one ℂ (e ▸ hx)
  have re1 : x.re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm x).trans hn) ?_
    intro he
    have hc := Complex.normSq_apply x
    rw [← Complex.sq_norm] at hc
    have hi : x.im = 0 := by nlinarith [norm_nonneg x]
    exact h1 (Complex.ext (by simpa using he) (by simpa using hi))
  have hs : ∑ k ∈ range (n+1), x^k = (n:ℂ)+1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h1)
    rw [geom_sum_mul,(h.split ℂ).root hx]
    ring
  have hu : ∑ k ∈ range (n+1), (x^k).re < ∑ _k ∈ range (n+1), (1:ℝ) := by
    refine sum_lt_sum (fun k _ => (Complex.re_le_norm _).trans ?_) ⟨1,?_,?_⟩
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn
    · exact mem_range.mpr (by have := h.hn; omega)
    · simpa using re1
  rw [← Complex.re_sum, hs] at hu
  simp at hu

lemma Factor.root_upper (h : Factor n G H) (hx : x ∈ zr ℂ G) :
    ‖x‖^n < 2*(n:ℝ)+1 := by
  have ht := h.root_outer hx
  have hm : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.hn; omega)
  have hh := norm_sub_le (((n:ℂ)+1)*x) n
  rw [← (h.split ℂ).root hx,norm_pow,pow_succ,norm_mul,← Nat.cast_succ,
    Complex.norm_natCast,Complex.norm_natCast,Nat.cast_succ] at hh
  apply lt_of_mul_lt_mul_right _ (norm_nonneg x)
  nlinarith

lemma norm_cast_int (a : ℤ) : ‖(a:ℂ)‖ = (a.natAbs:ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs,Int.cast_abs]

lemma Factor.ct_norm (h : Factor n G H) : (ct G : ℝ) = ∏ x ∈ zr ℂ G, ‖x‖ := by
  rw [ct,← norm_cast_int,← lift_eval_zero,h.split_lift,linProd_eval,norm_prod]
  simp

lemma Factor.log_ct (h : Factor n G H) : log (ct G) = ∑ x ∈ zr ℂ G, log ‖x‖ := by
  rw [h.ct_norm,Real.log_prod (fun _ hx => (zero_lt_one.trans (h.root_outer hx)).ne')]

lemma Factor.nonempty (h : Factor n G H) : (zr ℂ G).Nonempty :=
  card_pos.mp (by rw [h.zr_card]; exact h.dg)

lemma Factor.ct_two (h : Factor n G H) : 2 ≤ ct G := by
  have hlog : 0 < log (ct G) := by
    rw [h.log_ct]
    exact sum_pos (fun _ hx => Real.log_pos (h.root_outer hx)) h.nonempty
  by_contra! hn
  exact hlog.not_ge (Real.log_nonpos (by positivity) (Nat.cast_le_one.mpr (by omega)))

lemma Factor.six (h : Factor n G H) : 6 ≤ n := by
  have ha := h.ct_two
  have hb := h.swap.ct_two
  rw [← h.ct_mul]
  by_cases h3 : ct G = 2
  · have ht : ct H ≠ 2 := by
      intro he
      have hc := h.cop
      rw [h3,he] at hc; revert hc; decide
    rw [h3]; omega
  exact Nat.mul_le_mul (by omega : 3 ≤ ct G) hb

lemma Factor.log_root (h : Factor n G H) (hx : x ∈ zr ℂ G) :
    log ‖x‖ < log (2*(n:ℝ)+1) / (n:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.hn; omega)
  rw [lt_div_iff₀ hn,mul_comm,← Real.log_pow]
  exact Real.log_lt_log (pow_pos (zero_lt_one.trans (h.root_outer hx)) _) (h.root_upper hx)

lemma Factor.log_ct_lt (h : Factor n G H) :
    log (ct G) < G.natDegree * (log (2*(n:ℝ)+1) / (n:ℝ)) := by
  have hh := sum_lt_sum_of_nonempty h.nonempty (fun x hx => h.log_root hx)
  rw [sum_const,nsmul_eq_mul,h.zr_card,← h.log_ct] at hh
  exact hh

lemma real_moment_le (hx : 1 < ‖x‖) :
    |(moment x).re| ≤ (‖x‖+1) * log ‖x‖ := by
  have h0 := zero_lt_one.trans hx
  have he : (moment x).re = x.re * (1 - (‖x‖^2)⁻¹) := by
    rw [moment,Complex.sub_re,Complex.inv_re,Complex.normSq_eq_norm_sq,div_eq_mul_inv]
    ring
  have hp : 0 ≤ 1-(‖x‖^2)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (one_le_pow₀ hx.le))
  rw [he, abs_mul, abs_of_nonneg hp]
  apply (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm x) hp).trans
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [Real.log_inv] at hl
  calc
    _ = (‖x‖+1) * (1-‖x‖⁻¹) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma Factor.idx_lt (h : Factor n G H) {c : ℝ} (hc : ∀ x ∈ zr ℂ G, ‖x‖ < c) :
    ((idx G).natAbs:ℝ) < (c+1)*(ct G:ℝ)*log (ct G) := by
  have hu := h.idx_eq ℂ
  rw [← h.split_lift,lift_eval_zero] at hu
  have he : (↑(idx G):ℝ) = (↑(eval 0 G):ℝ) * ∑ x ∈ zr ℂ G, (moment x).re := by
    simpa only [Complex.intCast_re,Complex.mul_re,Complex.intCast_im,zero_mul,sub_zero,
      Complex.re_sum] using congrArg Complex.re hu
  have hi : |∑ x ∈ zr ℂ G, (moment x).re| < (c+1)*log (ct G) := by
    rw [h.log_ct,mul_sum]
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    apply sum_lt_sum_of_nonempty h.nonempty
    intro x hx
    exact (real_moment_le (h.root_outer hx)).trans_lt
      (mul_lt_mul_of_pos_right (add_lt_add_left (hc x hx) 1) (Real.log_pos (h.root_outer hx)))
  have ha : 0 < (ct G:ℝ) := Nat.cast_pos.mpr (by have := h.ct_two; omega)
  have h0 : ((idx G).natAbs:ℝ) = |(↑(idx G):ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
  have h1 : |(↑(eval 0 G):ℝ)| = (ct G:ℝ) := by rw [ct,← norm_cast_int,Complex.norm_intCast]
  rw [h0,he,abs_mul,h1,mul_comm (c+1),mul_assoc]
  exact mul_lt_mul_of_pos_left hi ha

lemma annulus_numeric {c : ℝ} {N : ℕ} (hN : N ≤ n) (hc : 1 < c)
    (hbase : 2*(N:ℝ)+1 < c^N) (hstep : 2 ≤ (c-1)*(2*(N:ℝ)+1)) :
    2*(n:ℝ)+1 < c^n := by
  induction n,hN using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    have hn' : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
    rw [pow_succ,Nat.cast_succ]
    nlinarith

lemma Factor.idx_crude (h : Factor n G H) :
    ((idx G).natAbs:ℝ) < (8/3)*(ct G:ℝ)*log (ct G) := by
  rw [show (8:ℝ)/3 = (5/3)+1 by norm_num]
  apply h.idx_lt
  intro x hx
  by_contra! ht
  have he := annulus_numeric (c := 5/3) h.six (by norm_num) (by norm_num) (by norm_num)
  exact ((h.root_upper hx).trans he).not_ge (pow_le_pow_left₀ (by norm_num) ht _)

lemma Factor.idx_sharp (h : Factor n G H) (hn : 1000 ≤ n) :
    ((idx G).natAbs:ℝ) < (21/10)*(ct G:ℝ)*log (ct G) := by
  rw [show (21:ℝ)/10 = (11/10)+1 by norm_num]
  apply h.idx_lt
  intro x hx
  by_contra! ht
  have he := annulus_numeric (c := 11/10) (show 100 ≤ n by omega)
    (by norm_num) (by norm_num) (by norm_num)
  exact ((h.root_upper hx).trans he).not_ge (pow_le_pow_left₀ (by norm_num) ht _)

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Finset Real Matrix
open scoped Classical ComplexOrder

lemma hadamard_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h : ∀ i : ι, ∑ j : ι, ‖M i j‖^2 ≤ 1) : ‖M.det‖^2 ≤ 1 := by
  have hh := Matrix.posSemidef_self_mul_conjTranspose M
  let e := hh.isHermitian.eigenvalues
  have he : ∀ i : ι, 0 ≤ e i := fun i => hh.eigenvalues_nonneg i
  have hdet : ‖M.det‖^2 = ∏ i, e i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def,
       ← Matrix.det_conjTranspose, ← det_mul, hh.isHermitian.det_eq_prod_eigenvalues]
    rfl
  have ht : ∑ i, e i = ∑ i, ∑ j, ‖M i j‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    change ∑ i, (hh.isHermitian.eigenvalues i : ℂ) = _
    erw [← hh.isHermitian.trace_eq_sum_eigenvalues, trace, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,Matrix.mul_apply, Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    rw [conjTranspose_apply, Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  rw [hdet]
  calc
    _ ≤ ∏ i, exp (e i - 1) := by
      apply Finset.prod_le_prod (fun i _ => he i)
      intro i _
      simpa using Real.add_one_le_exp (e i - 1)
    _ = exp (∑ i, (e i-1)) := (Real.exp_sum _ _).symm
    _ ≤ 1 := by
      rw [Real.exp_le_one_iff,sum_sub_distrib,ht,sub_nonpos]
      exact sum_le_sum fun i _ => h i

lemma hadamard {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (h : ∀ i : ι, ∑ j : ι, ‖M i j‖^2 ≤ w i) :
    ‖M.det‖^2 ≤ ∏ i, w i := by
  let u : ι → ℂ := fun i => (↑(Real.sqrt (w i)) : ℂ)⁻¹
  have hu : ∀ i, ‖u i‖^2 = (w i)⁻¹ := by
    intro i
    rw [show u i = (↑(Real.sqrt (w i)) : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (hw i).le]
  have hb : ∀ i, ∑ j, ‖(diagonal u * M) i j‖^2 ≤ 1 := by
    intro i
    simp only [diagonal_mul,norm_mul,mul_pow,hu,← Finset.mul_sum]
    exact (inv_mul_le_iff₀ (hw i)).mpr (by simpa using h i)
  have hd := hadamard_one _ hb
  rw [det_mul,det_diagonal,norm_mul,mul_pow,norm_prod,← prod_pow] at hd
  simp only [hu,prod_inv_distrib] at hd
  simpa using (inv_mul_le_iff₀ (prod_pos (fun i _ => hw i))).mp hd

lemma symmetric_exp_le {x y : ℝ} (h : |x| ≤ |y|) :
    exp x + exp (-x) ≤ exp y + exp (-y) := by
  have he : ∀ t : ℝ, exp t + exp (-t) = exp |t| + exp (-|t|) := by
    intro t
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht,neg_neg,add_comm]
  rw [he x,he y,Real.exp_neg,Real.exp_neg]
  have h1 : 1 ≤ exp |x| := Real.one_le_exp_iff.mpr (abs_nonneg _)
  have h2 := Real.exp_le_exp.mpr h
  have h3 : 1 ≤ exp |x| * exp |y| := one_le_mul_of_one_le_of_one_le h1 (h1.trans h2)
  have h4 := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
  have hx := Real.exp_pos |x|
  have hy := Real.exp_pos |y|
  field_simp
  linarith

def mid (d j : ℕ) : ℝ := j - ((d:ℝ)-1)/2

lemma mid_mirror {d j : ℕ} (hj : j < d) : mid d (d-1-j) = -mid d j := by
  rw [mid,mid,Nat.cast_sub (by omega : j ≤ d-1),Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  ring

lemma mid_sum (d : ℕ) : ∑ j : Fin d, mid d j = 0 := by
  rw [Fin.sum_univ_eq_sum_range (mid d) d]
  have he := sum_range_reflect (mid d) d
  have h1 : ∑ j ∈ range d, mid d (d-1-j) = -∑ j ∈ range d, mid d j := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun _ hj => mid_mirror (mem_range.mp hj)
  linarith

lemma centered_le (d : ℕ) {x t : ℝ} (h : |x| ≤ t) :
    ∑ j : Fin d, exp (mid d j * x) ≤ ∑ j : Fin d, exp (mid d j * t) := by
  let f (u : ℝ) (j : ℕ) := exp (mid d j * u)
  have he (u : ℝ) : ∑ j : Fin d, exp (mid d j * u) = ∑ j ∈ range d, f u j :=
    Fin.sum_univ_eq_sum_range (f u) d
  rw [he,he]
  have ht := (abs_nonneg _).trans h
  have hh : ∑ j ∈ range d, (f x j + f x (d-1-j)) ≤
      ∑ j ∈ range d, (f t j + f t (d-1-j)) := by
    apply sum_le_sum
    intro j hj
    unfold f
    rw [mid_mirror (mem_range.mp hj),neg_mul,neg_mul]
    apply symmetric_exp_le
    rw [abs_mul,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [sum_add_distrib,sum_add_distrib,sum_range_reflect,sum_range_reflect] at hh
  linarith

lemma centered_geom (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j : Fin d, exp (mid d j * t) ≤ exp ((d:ℝ)*t/2) / t := by
  let f : ℕ → ℝ := fun i => exp (((i:ℝ) - (d:ℝ)/2)*t)
  have he : (∑ j : Fin d, exp (mid d j * t)) * (exp (t/2) - exp (-(t/2))) = f d - f 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => exp (mid d j * t)),sum_mul,
      ← sum_range_sub f d]
    apply sum_congr rfl
    intro j _
    rw [mul_sub,← Real.exp_add,← Real.exp_add]
    unfold f mid
    push_cast
    congr 2 <;> ring
  have hs := Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ t/2)
  rw [Real.sinh_eq] at hs
  apply (le_div_iff₀ ht).mpr
  have hnon : 0 ≤ ∑ j : Fin d, exp (mid d j * t) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (by linarith : t ≤ exp (t/2) - exp (-(t/2))) hnon).trans
  rw [he,show f d = exp ((d:ℝ)*t/2) by unfold f; congr 1; ring]
  exact sub_le_self _ (Real.exp_pos _).le

lemma scaled_vandermonde (d : ℕ) (v : Fin d → ℂ) {t : ℝ} (ht : 0 < t)
    (hlo : ∀ i, 1 < ‖v i‖) (hhi : ∀ i, log ‖v i‖ ≤ t) :
    ‖(vandermonde v).det‖ ^ 2 ≤
      (∏ i, ‖v i‖)^(d-1) * (exp ((d:ℝ)*t/2) / t)^d := by
  let w (j : Fin d) : ℂ := ↑(exp (mid d j * (-t/2)))
  have hw : (diagonal w).det = 1 := by
    rw [det_diagonal]
    unfold w
    rw [← Complex.ofReal_prod, ← Real.exp_sum, ← sum_mul, mid_sum,zero_mul,
      Real.exp_zero,Complex.ofReal_one]
  have hnorm (i j : Fin d) : ‖(vandermonde v * diagonal w) i j‖^2 =
      ‖v i‖^(d-1) * exp (mid d j * (2*log ‖v i‖ - t)) := by
    have hv := zero_lt_one.trans (hlo i)
    rw [mul_diagonal, vandermonde_apply,norm_mul,norm_pow]
    unfold w
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      ← Real.exp_log hv, Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [mid,Nat.cast_sub (show 1 ≤ d by have := i.isLt; omega)]
    push_cast; ring
  have hrow : ∀ i, ∑ j, ‖(vandermonde v * diagonal w) i j‖^2 ≤
      ‖v i‖^(d-1)*(exp ((d:ℝ)*t/2) / t) := by
    intro i
    simp only [hnorm,← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh : |2*log ‖v i‖-t| ≤ t := by
      rw [abs_le]; constructor <;> linarith [Real.log_pos (hlo i),hhi i]
    exact (centered_le d hh).trans (centered_geom d ht)
  have hh := hadamard _ _ (fun i => by have := hlo i; positivity) hrow
  rw [det_mul,hw,mul_one,prod_mul_distrib,prod_pow,prod_const,card_univ,Fintype.card_fin] at hh
  exact hh

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset Real Matrix
open scoped Classical

variable {d n : ℕ} {G H : ℤ[X]}

lemma vdm_ordered (v : Fin d → ℂ) :
    ‖(vandermonde v).det‖^2 =
      ∏ i, ∏ j, if i ≠ j then ‖v i - v j‖ else 1 := by
  let u (i j : Fin d) := if i < j then ‖v j - v i‖ else (1:ℝ)
  have he : ‖(vandermonde v).det‖ = ∏ i, ∏ j, u i j := by
    rw [det_vandermonde, norm_prod]
    refine prod_congr rfl fun i _ => ?_
    have hi : Ioi i = univ.filter (fun j => i < j) := by ext; simp
    rw [norm_prod, hi,prod_filter]
  rw [he,pow_two]
  conv_lhs => rhs; rw [prod_comm]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  unfold u
  rcases lt_trichotomy i j with h|h|h
  · rw [if_pos h, if_neg h.not_gt, if_pos h.ne, mul_one,norm_sub_rev]
  · simp [h]
  · rw [if_pos h, if_neg h.not_gt, if_pos h.ne', one_mul]

lemma enum_prod {A : Finset ℂ} (e : Fin d ≃ A) (f : ℂ → ℝ) :
    ∏ i, f ↑(e i) = ∏ x ∈ A, f x := by
  rw [prod_subtype A (p := fun x => x ∈ A) (fun _ => Iff.rfl)]
  exact e.prod_comp (fun x => f x)

lemma Factor.disc_eq (h : Factor n G H) (e : Fin d ≃ zr ℂ G) :
    (disc G:ℝ) = ‖(vandermonde (fun i => (e i:ℂ))).det‖^2 := by
  rw [disc,cross,← norm_cast_int,h.res_eq ℂ,norm_prod,vdm_ordered,
      ← enum_prod e (fun x => ‖eval x (liftP ℂ (derivative G))‖)]
  apply prod_congr rfl
  intro i _
  have hx : (e i:ℂ) ∈ (liftP ℂ G).roots := Multiset.mem_toFinset.mp (e i).property
  have he := (IsAlgClosed.splits _).eval_root_derivative (lift_monic ℂ h.mon) hx
  rw [← h.val_roots,← erase_val] at he
  change eval (e i:ℂ) (derivative (liftP ℂ G)) =
    ∏ y ∈ (zr ℂ G).erase (e i:ℂ), ((e i:ℂ)-y) at he
  rw [liftP,derivative_map] at he
  rw [liftP,he,norm_prod,← filter_ne,prod_filter,
    ← enum_prod e (fun y => if (e i:ℂ) ≠ y then ‖(e i:ℂ) - y‖ else 1)]
  apply prod_congr rfl
  intro j _
  simp [e.injective.eq_iff]

def L (n : ℕ) := log (2*(n:ℝ)+1)
def cost (n R : ℕ) := (log R + log n + log ((n:ℝ)+1) - log 2) / n
def endpoint (t l u : ℝ) := u/l * (t + log l - 3*u/2)

lemma L_pos {n : ℕ} (hn : 0 < n) : 0 < L n := by
  have hh : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  exact Real.log_pos (by linarith : 1 < 2*(n:ℝ)+1)

lemma Factor.disc_upper (h : Factor n G H) :
    (disc G:ℝ) ≤ (ct G:ℝ)^(G.natDegree-1) *
      (exp ((G.natDegree:ℝ) * (L n / n) / 2) / (L n / n))^G.natDegree := by
  let e := (equivFinOfCardEq (h.zr_card ℂ)).symm
  have hn : 0 < n := by have := h.hn; omega
  have ht := div_pos (L_pos hn) (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  rw [h.disc_eq e, h.ct_norm, ← enum_prod e (fun x => ‖x‖)]
  exact scaled_vandermonde _ _ ht (fun i => h.root_outer (e i).property)
    (fun i => (h.log_root (e i).property).le)

lemma Factor.disc_log (h : Factor n G H) :
    log (disc G) ≤ ((G.natDegree:ℝ)-1) * log (ct G) + G.natDegree *
      ((G.natDegree:ℝ) * (L n / n) / 2 - (log (L n) - log n)) := by
  have hn : 0 < n := by have := h.hn; omega
  have ha : 0 < ct G := by have := h.ct_two; omega
  have hL := L_pos hn
  have hh := Real.log_le_log (Nat.cast_pos.mpr h.disc_pos) h.disc_upper
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    Nat.cast_sub h.dg, Nat.cast_one,log_div (by positivity) (by positivity),
    log_exp,log_div (by positivity) (by positivity)] at hh
  exact hh

lemma Factor.product_log (h : Factor n G H) :
    log (ct G) + log (atOne G) + log (disc G) + log (cross G H) =
      G.natDegree * (log n + log ((n:ℝ)+1)) := by
  have hn : 0 < n := by have := h.hn; omega
  have ha : 0 < ct G := by have := h.ct_two; omega
  have hb := h.one_pos
  have hc := h.disc_pos
  have hd := h.cross_pos
  have hh := congrArg (fun z : ℕ => log (z:ℝ)) h.product
  push_cast at hh
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity)] at hh
  exact hh

lemma Factor.log_one_upper (h : Factor n G H) :
    log (atOne G) ≤ log n + log ((n:ℝ)+1) - log 2 := by
  have hh : 2*(atOne G:ℝ) ≤ n*((n:ℝ)+1) := by exact_mod_cast h.one_le
  have hn : 0 < n := by have := h.hn; omega
  have ha := h.one_pos
  have he := Real.log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at he
  linarith

lemma Factor.cost_lower (h : Factor n G H) :
    (G.natDegree:ℝ)/n * (log n - log (ct G) + log (L n) -
      ((G.natDegree:ℝ)/n) * L n / 2) ≤ cost n (cross G H) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := h.hn; omega)
  have he := Real.log_le_log hn (by linarith : (n:ℝ) ≤ (n:ℝ)+1)
  rw [cost,le_div_iff₀ hn]
  have hl : (G.natDegree:ℝ)/n * L n = G.natDegree * (L n / n) := by ring
  rw [hl, mul_right_comm,div_mul_cancel₀ _ hn.ne']
  linarith [h.disc_log,h.product_log,h.log_one_upper,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg G.natDegree)]

lemma Factor.log_half (h : Factor n G H) (hd : G.natDegree ≤ H.natDegree) :
    log (ct G) < L n / 2 := by
  have hn : 0 < n := by have := h.hn; omega
  have hl : (G.natDegree:ℝ)*2 < n := by
    exact_mod_cast (show G.natDegree*2 < n by have := h.size; omega)
  have hn' := (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  apply h.log_ct_lt.trans
  change G.natDegree * (L n / n) < _
  rw [← mul_div_assoc,div_lt_div_iff₀ hn' (by norm_num)]
  nlinarith [L_pos hn]

lemma lower_endpoint {t l u x : ℝ} (hl : 0 < l) (hu : u ≤ l/2)
    (hx : x ≤ 1/2) (hxu : u ≤ x*l) (hgap : l ≤ t + log l) :
    endpoint t l u ≤ x * (t-u+log l - x*l/2) := by
  have hp : 0 ≤ x-u/l := sub_nonneg.mpr ((div_le_iff₀ hl).mpr hxu)
  have hq : 0 ≤ t + log l - (3*u+x*l)/2 := by nlinarith
  have he : x * (t-u+log l - x*l/2) - endpoint t l u =
      (x-u/l) * (t + log l - (3*u+x*l)/2) := by
    unfold endpoint
    field_simp
    ring
  exact sub_nonneg.mp (he.ge.trans' (mul_nonneg hp hq))

lemma Factor.endpoint_le (h : Factor n G H) (hd : G.natDegree ≤ H.natDegree)
    (hgap : L n ≤ log n + log (L n)) :
    endpoint (log n) (L n) (log (ct G)) ≤ cost n (cross G H) := by
  have hn : 0 < n := by have := h.hn; omega
  apply le_trans _ h.cost_lower
  apply lower_endpoint (L_pos hn) (h.log_half hd).le _ _ hgap
  · rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show G.natDegree*2 ≤ n by have := h.size; omega)
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    exact h.log_ct_lt.le

end ShortSeries
end

/-
A217785, irreducibility of 1 + 2X + ... + (n+1)X^n over the rationals.
Mathematical inspiration: TheSil's argument for the derivative of a
geometric sum, https://math.stackexchange.com/questions/3218248/
and https://github.com/TheSil/mse_3218248 (informal exposition).
This formalization is independently written; the shell analysis, determinant
estimate, constants and finite arithmetic certificate are developed here.
The finite ranges below concern only elementary upper bounds, not a finite
test of the desired irreducibility statement.
-/

noncomputable section
namespace ShortSeries
open Real

lemma upper_cert {x y : ℝ} (a b : ℕ) (hx : 0 < x) (_hb : 0 < b)
    (hpow : x^b < (2:ℝ)^a) (hnum : (a:ℝ)*0.6931471808 ≤ b*y) : log x < y := by
  have he := Real.log_lt_log (pow_pos hx _) hpow
  rw [Real.log_pow,Real.log_pow] at he
  have hh : (a:ℝ)*log 2 ≤ a * 0.6931471808 :=
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg a)
  exact lt_of_mul_lt_mul_left (he.trans_le (hh.trans hnum)) (Nat.cast_nonneg _)

lemma lower_cert {x y : ℝ} (a b : ℕ) (_hb : 0 < b)
    (hpow : (2:ℝ)^a < x^b) (hnum : (b:ℝ)*y ≤ a*0.6931471803) : y < log x := by
  have he := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow,Real.log_pow] at he
  have hh : (a:ℝ)*0.6931471803 ≤ a * log 2 :=
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg a)
  exact lt_of_mul_lt_mul_left (hnum.trans_lt (hh.trans_lt he)) (Nat.cast_nonneg _)

lemma log2lo : (0.69:ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
lemma log2hi : log (2:ℝ) < 0.694 := by linarith [Real.log_two_lt_d9]

lemma log2p1hi : log (2.1:ℝ) < 0.75 := by
  apply upper_cert 14 13 <;> norm_num

lemma log3hi : log (3:ℝ) < 1.1 := by
  apply upper_cert 46 29 <;> norm_num

lemma log5lo : (1.6:ℝ) < log 5 := by
  apply lower_cert 37 16 <;> norm_num

lemma log5hi : log (5:ℝ) < 1.61 := by
  apply upper_cert 72 31 <;> norm_num

lemma log7hi : log (7:ℝ) < 1.95 := by
  apply upper_cert 45 16 <;> norm_num

lemma log30lo : (3.4:ℝ) < log 30 := by
  apply lower_cert 157 32 <;> norm_num

lemma log30hi : log (30:ℝ) < 3.41 := by
  apply upper_cert 54 11 <;> norm_num

lemma log60lo : (4.09:ℝ) < log 60 := by
  apply lower_cert 124 21 <;> norm_num

lemma log60hi : log (60:ℝ) < 4.1 := by
  apply upper_cert 65 11 <;> norm_num

lemma log99lo : (4.59:ℝ) < log 99 := by
  apply lower_cert 53 8 <;> norm_num

lemma log99hi : log (99:ℝ) < 4.6 := by
  apply upper_cert 73 11 <;> norm_num

lemma log181lo : (5.19:ℝ) < log 181 := by
  apply lower_cert 307 41 <;> norm_num
  rw [show (307:ℕ) = 154+153 by decide, pow_add]; norm_num

lemma log181hi : log (181:ℝ) < 5.2 := by
  apply upper_cert 15 2 <;> norm_num

lemma log501lo : (6.21:ℝ) < log 501 := by
  apply lower_cert 224 25 <;> norm_num

lemma log501hi : log (501:ℝ) < 6.22 := by
  apply upper_cert 287 32 <;> norm_num
  rw [show (287:ℕ) = 144+143 by decide, pow_add]; norm_num

lemma log1000lo : (6.9:ℝ) < log 1000 := by
  apply lower_cert 229 23 <;> norm_num

lemma log1000hi : log (1000:ℝ) < 7 := by
  apply upper_cert 10 1 <;> norm_num

lemma log4p09lo : (1.4:ℝ) < log 4.09 := by
  apply lower_cert 65 32 <;> norm_num

lemma log4p78lo : (1.56:ℝ) < log 4.78 := by
  apply lower_cert 88 39 <;> norm_num

lemma log5p28lo : (1.66:ℝ) < log 5.28 := by
  apply lower_cert 12 5 <;> norm_num

lemma log5p88lo : (1.77:ℝ) < log 5.88 := by
  apply lower_cert 23 9 <;> norm_num

lemma log6p9lo : (1.93:ℝ) < log 6.9 := by
  apply lower_cert 39 14 <;> norm_num

lemma log7p59lo : (2:ℝ) < log 7.59 := by
  apply lower_cert 26 9 <;> norm_num

lemma log11hi : log (11:ℝ) < 2.4 := by
  apply upper_cert 45 13 <;> norm_num

lemma log13hi : log (13:ℝ) < 2.57 := by
  apply upper_cert 63 17 <;> norm_num

lemma log17hi : log (17:ℝ) < 2.84 := by
  apply upper_cert 45 11 <;> norm_num

lemma log19hi : log (19:ℝ) < 2.95 := by
  apply upper_cert 17 4 <;> norm_num

lemma log23hi : log (23:ℝ) < 3.14 := by
  apply upper_cert 77 17 <;> norm_num

lemma log29hi : log (29:ℝ) < 3.37 := by
  apply upper_cert 175 36 <;> norm_num

lemma log31hi : log (31:ℝ) < 3.44 := by
  apply upper_cert 109 22 <;> norm_num

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset Real
open scoped Classical

variable {n p q : ℕ} {G H : ℤ[X]}

lemma prime_pair_bounds (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p ≠ 2 → q ≠ 2 → 15 ≤ p*q) ∧ (p ≠ 3 → q ≠ 3 → 10 ≤ p*q) := by
  have hp' := hp.two_le
  have hq' := hq.two_le
  have hp4 : p ≠ 4 := by intro he; rw [he] at hp; revert hp; decide
  have hq4 : q ≠ 4 := by intro he; rw [he] at hq; revert hq; decide
  constructor
  · intro h1 h2
    rcases lt_or_gt_of_ne hne with h|h
    · exact Nat.mul_le_mul (by omega : 3 ≤ p) (by omega : 5 ≤ q)
    · exact Nat.mul_le_mul (by omega : 5 ≤ p) (by omega : 3 ≤ q)
  · intro h1 h2
    rcases lt_or_gt_of_ne hne with h|h
    · exact Nat.mul_le_mul hp' (by omega : 5 ≤ q)
    · exact Nat.mul_le_mul (by omega : 5 ≤ p) hq'

lemma Factor.ct_five (h : Factor n G H) : 5 ≤ ct G := by
  have ha := h.ct_two
  have hb := h.swap.ct_two
  have hn := h.hn
  obtain ⟨p,hp,hb'⟩ := Nat.exists_prime_and_dvd (by omega : ct H ≠ 1)
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (by omega : n+1 ≠ 1)
  have hpn : p ∣ n := by rw [← h.ct_mul]; exact dvd_mul_of_dvd_right hb' _
  have hqn : ¬ q ∣ n := fun hh => hq.not_dvd_one ((Nat.dvd_add_iff_right hh).mpr hq')
  have hne : p ≠ q := fun he => hqn (he ▸ hpn)
  have hpa : ¬p ∣ ct G := fun ht => hp.not_dvd_one (h.no_common ht (Or.inl hb'))
  have hqa : ¬q ∣ ct G := by
    intro ht
    apply hqn; rw [← h.ct_mul]; exact dvd_mul_of_dvd_left ht _
  have hcp := hp.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
  have hd := hcp.mul_dvd_of_dvd_of_dvd (h.rad_dvd hp (dvd_mul_of_dvd_left hb' _))
    (h.rad_dvd hq (dvd_mul_of_dvd_right hq' _))
  have he : ((p*q:ℕ):ℝ) < (8/3)*ct G*log (ct G) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (h.idx_nz ha)) hd)).trans_lt h.idx_crude
  obtain ⟨h2,h3⟩ := prime_pair_bounds hp hq hne
  by_contra! hs
  rcases (show ct G = 2 ∨ ct G = 3 ∨ ct G = 4 by omega) with e|e|e
  · rw [e] at hpa hqa he
    have h15 : (15:ℝ) ≤ ↑(p*q:ℕ) := by
      exact_mod_cast h2 (fun h' => hpa (h' ▸ dvd_refl _)) (fun h' => hqa (h' ▸ dvd_refl _))
    norm_num at he h15; linarith [log2hi]
  · rw [e] at hpa hqa he
    have h10 : (10:ℝ) ≤ ↑(p*q:ℕ) := by
      exact_mod_cast h3 (fun h' => hpa (h' ▸ dvd_refl _)) (fun h' => hqa (h' ▸ dvd_refl _))
    norm_num at he h10; linarith [log3hi]
  · rw [e] at hpa hqa he
    have h15 : (15:ℝ) ≤ ↑(p*q:ℕ) := by
      exact_mod_cast h2 (fun h' => hpa (by rw [h']; decide)) (fun h' => hqa (by rw [h']; decide))
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
    norm_num at he h15; linarith [log2hi]

lemma Factor.thirty (h : Factor n G H) : 30 ≤ n := by
  have ha := h.ct_five
  have hb := h.swap.ct_five
  rw [← h.ct_mul]
  by_cases h5 : ct G = 5
  · have ht : ct H ≠ 5 := by
      intro he
      have hc := h.cop
      rw [h5,he] at hc; revert hc; decide
    rw [h5]; omega
  exact Nat.mul_le_mul (by omega : 6 ≤ ct G) hb

lemma log_primes {N : ℕ} (hn : n ≠ 0) (hs : n.primeFactors ⊆ N.primeFactors) :
    log n = ∑ p ∈ N.primeFactors, (n.factorization p:ℝ) * log p := by
  have he := congrArg (fun z : ℕ => log (z:ℝ)) (Nat.prod_primeFactors_pow_factorization hn)
  rw [Nat.cast_prod,Real.log_prod (fun p h => by
    have hp := (Nat.prime_of_mem_primeFactors h).pos; positivity)] at he
  simp only [Nat.cast_pow, Real.log_pow] at he
  rw [he]
  apply sum_subset hs
  intro p hp hpn
  have hnd : ¬p ∣ n := fun hd => hpn (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,hd,hn⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd,Nat.cast_zero,zero_mul]

lemma log_primes_le (hn : n ≠ 0) (S : Finset ℕ) :
    (∑ p ∈ S, (n.factorization p:ℝ) * log p) ≤ log n := by
  rw [log_primes hn (Subset.refl n.primeFactors)]
  have hsub : S ∩ n.primeFactors ⊆ S := inter_subset_left
  have he : ∑ p ∈ S ∩ n.primeFactors, (n.factorization p:ℝ) * log p =
      ∑ p ∈ S, (n.factorization p:ℝ) * log p := by
    apply sum_subset hsub
    intro p hp h
    have hmem : p ∉ n.primeFactors := fun h' => h (mem_inter.mpr ⟨hp,h'⟩)
    have hz : n.factorization p = 0 := by
      by_cases hpp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hd => hmem (Nat.mem_primeFactors.mpr
          ⟨hpp,hd,hn⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ hpp
    rw [hz,Nat.cast_zero,zero_mul]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p hp _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)))

def N (n : ℕ) := n*(n+1)
def slots (n p : ℕ) := (N n).factorization p / 2
def fee (n p i : ℕ) := (n+1)/p^(2*i+1) - 2

lemma N_pos (hn : 0 < n) : 0 < N n := mul_pos hn (Nat.succ_pos _)

lemma Factor.log_cross (h : Factor n G H) :
    log (cross G H) =
      ∑ p ∈ (N n).primeFactors, ((cross G H).factorization p:ℝ) * log p := by
  apply log_primes h.cross_pos.ne'
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨hpp,h.cross_dvd hpp (Nat.dvd_of_mem_primeFactors hp),
    (N_pos (by have := h.hn;omega)).ne'⟩

lemma cap_sum (p r : ℕ) :
    cap p 0 r = ∑ i ∈ range (r/2), p^(r-(2*i+1)) := by
  induction r using Nat.twoStepInduction with
  | zero => simp [cap]
  | one => simp [cap]
  | more r ih _ =>
    rw [cap, Nat.sub_zero, ih, show (r+2)/2 = r/2+1 by omega, sum_range_succ', add_comm]
    congr 1
    · exact sum_congr rfl fun i _ => by rw [show r+2-(2*(i+1)+1)=r-(2*i+1) by omega]

lemma fee_cap (n p r : ℕ) (hp : p.Prime) :
    (n+1)/p^r * cap p 0 r ≤ ∑ i ∈ range (r/2), (fee n p i + 2) := by
  rw [cap_sum, Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hr : 2*i+1 ≤ r := by rw [mem_range] at hi; omega
  have hd : (n+1)/p^r * p^(r-(2*i+1)) ≤ (n+1) / p^(2*i+1) := by
    rw [Nat.le_div_iff_mul_le (pow_pos hp.pos _),mul_assoc,← pow_add,Nat.sub_add_cancel hr]
    exact Nat.div_mul_le_self _ _
  unfold fee; omega

lemma Factor.fee_bound (h : Factor n G H) (hp : p ∈ (N n).primeFactors) :
    (cross G H).factorization p ≤ ∑ i ∈ range (slots n p), fee n p i := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hl := h.local_bound hpr (Nat.dvd_of_mem_primeFactors hp)
  have hm : (cross G H).factorization p + 2 * slots n p ≤
      (n+1)/p^((N n).factorization p) * cap p 0 ((N n).factorization p) := by
    unfold slots N; exact_mod_cast hl
  have hh := hm.trans (fee_cap _ _ _ hpr)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_comm _ 2] at hh
  exact Nat.le_of_add_le_add_right hh

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset Real
open scoped Classical

variable {n p : ℕ} {G H : ℤ[X]}

def paid (n p i : ℕ) : ℕ := if N n % p^(2*i+2) = 0 then fee n p i else 0
def pack (n p : ℕ) : ℕ := paid n p 0 + paid n p 1 + paid n p 2 + paid n p 3
def price (p : ℕ) : ℕ :=
  if p = 2 then 694 else
  if p = 3 then 1100 else
  if p = 5 then 1610 else
  if p = 7 then 1950 else
  if p = 11 then 2400 else
  if p = 13 then 2570 else
  if p = 17 then 2840 else
  if p = 19 then 2950 else
  if p = 23 then 3140 else
  if p = 29 then 3370 else
  if p = 31 then 3440 else
  0

def board : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}

def bill (n : ℕ) : ℕ :=
  pack n 2 * 694 +
  pack n 3 * 1100 +
  pack n 5 * 1610 +
  pack n 7 * 1950 +
  pack n 11 * 2400 +
  pack n 13 * 2570 +
  pack n 17 * 2840 +
  pack n 19 * 2950 +
  pack n 23 * 3140 +
  pack n 29 * 3370 +
  pack n 31 * 3440

def rate (n : ℕ) : ℕ := if n < 60 then 641 else if n < 99 then 760 else
  if n < 181 then 980 else if n < 501 then 1090 else 1217

lemma small_prime (hp : p.Prime) (hu : p ≤ 31) : p ∈ board := by
  have hh : ∀ i : Fin 32, i.val.Prime → i.val ∈ board := by decide
  exact hh ⟨p, by omega⟩ hp

lemma small_price (hp : p ∈ board) : 1000 * log p ≤ price p := by
  simp [board] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [price]; linarith [log2hi]
  · norm_num [price]; linarith [log3hi]
  · norm_num [price]; linarith [log5hi]
  · norm_num [price]; linarith [log7hi]
  · norm_num [price]; linarith [log11hi]
  · norm_num [price]; linarith [log13hi]
  · norm_num [price]; linarith [log17hi]
  · norm_num [price]; linarith [log19hi]
  · norm_num [price]; linarith [log23hi]
  · norm_num [price]; linarith [log29hi]
  · norm_num [price]; linarith [log31hi]

lemma bill_eq (n : ℕ) : bill n = ∑ p ∈ board, pack n p * price p := by
  simp [board,bill,price,add_assoc]

lemma slot_pay (hp : p ∈ (N n).primeFactors) (hb : n < 1000) :
    (∑ i ∈ range (slots n p), fee n p i) ≤ pack n p := by
  obtain ⟨hpr,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have hn' : 0 < n := by by_contra! he; simp [N,show n = 0 by omega] at hn
  obtain ⟨m,s⟩ := Shape.of_dvd hpr hn' hd
  have hr : slots n p ≤ 4 := by
    by_contra! he
    have h10 : 10 ≤ (N n).factorization p := by unfold slots at he; omega
    have hlo := (Nat.pow_le_pow_left hpr.two_le 10).trans (Nat.pow_le_pow_right hpr.pos h10)
    have hhi : p^(N n).factorization p ≤ n+1 := s.bound
    norm_num at hlo
    omega
  have hsum : ∑ i ∈ range 4, paid n p i = pack n p := by
    simp [pack,sum_range_succ]
  rw [← hsum]
  have he : ∑ i ∈ range (slots n p), fee n p i = ∑ i ∈ range (slots n p), paid n p i := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range,slots] at hi
    have hd' : p^(2*i+2) ∣ N n := (hpr.pow_dvd_iff_le_factorization hn).mpr (by omega)
    rw [paid,if_pos (Nat.mod_eq_zero_of_dvd hd')]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hr) (fun _ _ _ => Nat.zero_le _)

lemma Factor.slot_board (h : Factor n G H) (hb : n < 1000)
    (hp : p ∈ (N n).primeFactors) (hc : (cross G H).factorization p ≠ 0) : p ∈ board := by
  have hfee := h.fee_bound hp
  have hpos : 0 < slots n p := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at hfee
    exact hc hfee
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨m,s⟩ := Shape.of_dvd hpr (show 0 < n by have := h.hn; omega) hd
  have hr : 2 ≤ (N n).factorization p := by unfold slots at hpos; omega
  have hhi : p^(N n).factorization p ≤ n+1 := s.bound
  apply small_prime hpr
  have hu := (Nat.pow_le_pow_right hpr.pos hr).trans hhi
  by_contra! he; nlinarith

lemma Factor.small_bill (h : Factor n G H) (hb : n < 1000) :
    1000 * log (cross G H) ≤ (bill n:ℝ) := by
  let S := (N n).primeFactors ∩ board
  have he : log (cross G H) = ∑ p ∈ S, ((cross G H).factorization p:ℝ) * log p := by
    rw [h.log_cross]; symm
    apply sum_subset inter_subset_left
    intro p hp hn
    have hz : (cross G H).factorization p = 0 := by
      by_contra hh; exact hn (mem_inter.mpr ⟨hp,h.slot_board hb hp hh⟩)
    rw [hz,Nat.cast_zero,zero_mul]
  rw [he,Finset.mul_sum,bill_eq,Nat.cast_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show S ⊆ board from inter_subset_right) (fun _ _ _ => Nat.cast_nonneg _))
  apply sum_le_sum
  intro p hp
  have hh := (mem_inter.mp hp).1
  have hpp := Nat.prime_of_mem_primeFactors hh
  rw [Nat.cast_mul,mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (small_price (mem_inter.mp hp).2) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((h.fee_bound hh).trans (slot_pay hh hb))) (Nat.cast_nonneg _)

def auditRange (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => auditRange a k && decide (bill (a+k) ≤ rate (a+k)*(a+k))

lemma auditRange_ok (a k : ℕ) (ha : auditRange a k = true) {n : ℕ} (h1 : a ≤ n)
    (h2 : n < a+k) : bill n ≤ rate n * n := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [auditRange,Bool.and_eq_true,decide_eq_true_eq] at ha
    by_cases he : n = a+k
    · rw [he]; exact ha.2
    · exact ih ha.1 (by omega)

lemma range_30 : auditRange 30 50 = true := by decide +kernel
lemma range_80 : auditRange 80 50 = true := by decide +kernel
lemma range_130 : auditRange 130 50 = true := by decide +kernel
lemma range_180 : auditRange 180 50 = true := by decide +kernel
lemma range_230 : auditRange 230 50 = true := by decide +kernel
lemma range_280 : auditRange 280 50 = true := by decide +kernel
lemma range_330 : auditRange 330 50 = true := by decide +kernel
lemma range_380 : auditRange 380 50 = true := by decide +kernel
lemma range_430 : auditRange 430 50 = true := by decide +kernel
lemma range_480 : auditRange 480 50 = true := by decide +kernel
lemma range_530 : auditRange 530 50 = true := by decide +kernel
lemma range_580 : auditRange 580 50 = true := by decide +kernel
lemma range_630 : auditRange 630 50 = true := by decide +kernel
lemma range_680 : auditRange 680 50 = true := by decide +kernel
lemma range_730 : auditRange 730 50 = true := by decide +kernel
lemma range_780 : auditRange 780 50 = true := by decide +kernel
lemma range_830 : auditRange 830 50 = true := by decide +kernel
lemma range_880 : auditRange 880 50 = true := by decide +kernel
lemma range_930 : auditRange 930 50 = true := by decide +kernel
lemma range_980 : auditRange 980 20 = true := by decide +kernel

lemma audit_ok (hn : 30 ≤ n) (hu : n < 1000) : bill n ≤ rate n * n := by
  by_cases hh30 : n < 80
  · exact auditRange_ok 30 50 range_30 (by omega) (by omega)
  by_cases hh80 : n < 130
  · exact auditRange_ok 80 50 range_80 (by omega) (by omega)
  by_cases hh130 : n < 180
  · exact auditRange_ok 130 50 range_130 (by omega) (by omega)
  by_cases hh180 : n < 230
  · exact auditRange_ok 180 50 range_180 (by omega) (by omega)
  by_cases hh230 : n < 280
  · exact auditRange_ok 230 50 range_230 (by omega) (by omega)
  by_cases hh280 : n < 330
  · exact auditRange_ok 280 50 range_280 (by omega) (by omega)
  by_cases hh330 : n < 380
  · exact auditRange_ok 330 50 range_330 (by omega) (by omega)
  by_cases hh380 : n < 430
  · exact auditRange_ok 380 50 range_380 (by omega) (by omega)
  by_cases hh430 : n < 480
  · exact auditRange_ok 430 50 range_430 (by omega) (by omega)
  by_cases hh480 : n < 530
  · exact auditRange_ok 480 50 range_480 (by omega) (by omega)
  by_cases hh530 : n < 580
  · exact auditRange_ok 530 50 range_530 (by omega) (by omega)
  by_cases hh580 : n < 630
  · exact auditRange_ok 580 50 range_580 (by omega) (by omega)
  by_cases hh630 : n < 680
  · exact auditRange_ok 630 50 range_630 (by omega) (by omega)
  by_cases hh680 : n < 730
  · exact auditRange_ok 680 50 range_680 (by omega) (by omega)
  by_cases hh730 : n < 780
  · exact auditRange_ok 730 50 range_730 (by omega) (by omega)
  by_cases hh780 : n < 830
  · exact auditRange_ok 780 50 range_780 (by omega) (by omega)
  by_cases hh830 : n < 880
  · exact auditRange_ok 830 50 range_830 (by omega) (by omega)
  by_cases hh880 : n < 930
  · exact auditRange_ok 880 50 range_880 (by omega) (by omega)
  by_cases hh930 : n < 980
  · exact auditRange_ok 930 50 range_930 (by omega) (by omega)
  exact auditRange_ok 980 20 range_980 (by omega) (by omega)

lemma Factor.small_upper (h : Factor n G H) (hb : n < 1000) :
    1000 * log (cross G H) ≤ (rate n:ℝ)*n := by
  apply (h.small_bill hb).trans
  exact_mod_cast audit_ok h.thirty hb

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset Real
open scoped Classical

variable {n p k : ℕ} {G H : ℤ[X]}

def wght (p k : ℕ) := ∑ i ∈ range k, ((p:ℝ)^(2*i+1))⁻¹
def bonus (f : ℕ → ℝ) (p : ℕ) := max (f p) 0 * log p
def f1 (p : ℕ) := (p:ℝ)⁻¹ - 1/8
def f2 (p : ℕ) := (p:ℝ) / ((p:ℝ)^2-1) - 1/10

lemma Factor.wght_bound (h : Factor n G H) (hp : p ∈ (N n).primeFactors) :
    ((cross G H).factorization p:ℝ) ≤ ((n:ℝ)+1)*wght p (slots n p) := by
  apply (Nat.cast_le.mpr (h.fee_bound hp)).trans
  rw [Nat.cast_sum,wght,mul_sum]
  apply sum_le_sum
  intro i _
  have he := (Nat.cast_le.mpr (Nat.sub_le ((n+1)/p^(2*i+1)) 2) :
    (fee n p i:ℝ) ≤ ((↑((n+1)/p^(2*i+1):ℕ)):ℝ))
  apply he.trans
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,div_eq_mul_inv] using
    (Nat.cast_div_le (α := ℝ) (m := n+1) (n := p^(2*i+1)))

lemma wght_first (hp : 2 ≤ p) (k : ℕ) :
    wght p k ≤ (k:ℝ)/8 + max (f1 p) 0 := by
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  induction k with
  | zero => simp [wght]
  | succ k ih =>
    rw [wght,sum_range_succ,← wght,Nat.cast_succ]
    by_cases h0 : k = 0
    · subst k
      have hle := le_max_left (f1 p) 0
      unfold f1 at hle ⊢
      simp only [wght,range_zero,sum_empty,Nat.cast_zero,mul_zero,zero_add,pow_one]
      linarith
    have h8 : (8:ℝ) ≤ (p:ℝ)^(2*k+1) := by
      exact (show (8:ℝ) ≤ 2^3 by norm_num).trans
        ((pow_le_pow_left₀ (by norm_num) hp' 3).trans
          (pow_le_pow_right₀ (by linarith : 1 ≤ (p:ℝ)) (by omega)))
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) h8
    rw [one_div,one_div] at hi
    linarith

lemma wght_second (hp : 2 ≤ p) (k : ℕ) : wght p k ≤ (p:ℝ)/((p:ℝ)^2-1) := by
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hden : 0 < (p:ℝ)^2-1 := by nlinarith
  induction k with
  | zero => simpa [wght] using (div_pos hp0 hden).le
  | succ k ih =>
    have he : wght p (k+1) = wght p k * ((p:ℝ)^2)⁻¹ + (p:ℝ)⁻¹ := by
      rw [wght,wght,sum_range_succ',sum_mul]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [show 2*(i+1)+1=2*i+1+2 by omega,pow_add,mul_inv]
      · simp
    rw [he]
    apply (add_le_add (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ ((p:ℝ)^2)⁻¹))
      (le_refl _)).trans
    exact le_of_eq (by field_simp; ring)

def few : Finset ℕ := {2,3,5,7}

lemma restrict_bonus (n : ℕ) (f : ℕ → ℝ) (hf : ∀ p : ℕ, 11 ≤ p → f p ≤ 0) :
    ∑ p ∈ (N n).primeFactors, bonus f p ≤ ∑ p ∈ few, bonus f p := by
  let S := (N n).primeFactors
  have he : ∑ p ∈ S ∩ few, bonus f p = ∑ p ∈ S, bonus f p := by
    apply sum_subset inter_subset_left
    intro p hp hn
    have hnp : p ∉ few := fun h => hn (mem_inter.mpr ⟨hp,h⟩)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hu : 11 ≤ p := by
      by_contra! ht
      have hall : ∀ i : Fin 11, i.val.Prime → i.val ∈ few := by decide
      exact hnp (hall ⟨p,ht⟩ hpp)
    rw [bonus,max_eq_right (hf _ hu),zero_mul]
  rw [← he]
  apply sum_le_sum_of_subset_of_nonneg inter_subset_right
  intro p hp _
  have hle : 1 ≤ p := by simp [few] at hp; omega
  exact mul_nonneg (le_max_right _ _) (Real.log_nonneg (by exact_mod_cast hle))

lemma sum_bonus1 (n : ℕ) : ∑ p ∈ (N n).primeFactors, bonus f1 p ≤ 0.65 := by
  apply (restrict_bonus n f1 ?_).trans
  · norm_num [few,bonus,f1,max_def]
    linarith [log2hi,log3hi,log5hi,log7hi]
  · intro p hp
    have hp' : 11 ≤ (p:ℝ) := by exact_mod_cast hp
    rw [f1, sub_nonpos, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma sum_bonus2 (n : ℕ) : ∑ p ∈ (N n).primeFactors, bonus f2 p ≤ 0.96 := by
  apply (restrict_bonus n f2 ?_).trans
  · norm_num [few,bonus,f2,max_def]
    linarith [log2hi,log3hi,log5hi,log7hi]
  · intro p hp
    have hp' : 11 ≤ (p:ℝ) := by exact_mod_cast hp
    rw [f2, sub_nonpos,div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith

lemma Factor.wght_ln (h : Factor n G H) :
    log (cross G H) ≤ ((n:ℝ)+1) *
      ∑ p ∈ (N n).primeFactors, wght p (slots n p) * log p := by
  rw [h.log_cross, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.wght_bound hp)
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos))

lemma Factor.upper_first (h : Factor n G H) :
    log (cross G H) ≤ ((n:ℝ)+1) * (log (N n)/16 + 0.65) := by
  have hn : 0 < n := by have := h.hn; omega
  apply h.wght_ln.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [log_primes (N_pos hn).ne' (Subset.refl (N n).primeFactors),sum_div]
  apply le_trans _ (add_le_add (le_refl _) (sum_bonus1 n))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hlog := Real.log_nonneg (by exact_mod_cast hpr.pos : (1:ℝ) ≤ p)
  have hs : 2*(slots n p:ℝ) ≤ (N n).factorization p := by
    exact_mod_cast (show 2*slots n p ≤ (N n).factorization p by unfold slots; omega)
  have hle := wght_first hpr.two_le (slots n p)
  rw [bonus]
  nlinarith

lemma Factor.split_cost (h : Factor n G H) (hp : p ∈ (N n).primeFactors)
    (hk : 0 < slots n p) :
    1 ≤ (((ct G).factorization p:ℝ)/2 + ((idx G).natAbs.factorization p:ℝ)) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hmul : N n = ct G * (ct H * (n+1)) := by rw [← mul_assoc,h.ct_mul,N]
  by_cases hd : p ∣ ct H * (n+1)
  · have he := hpr.factorization_pos_of_dvd (h.idx_nz h.ct_two) (h.rad_dvd hpr hd)
    have he' : 1 ≤ ((idx G).natAbs.factorization p:ℝ) := by exact_mod_cast he
    exact he'.trans (le_add_of_nonneg_left (by positivity))
  have hb : ct H * (n+1) ≠ 0 := fun h0 => hd (by rw [h0];exact dvd_zero _)
  have ha : ct G ≠ 0 := by have := h.ct_two; omega
  rw [slots,hmul,Nat.factorization_mul ha hb, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hd,add_zero] at hk
  have he : (2:ℝ) ≤ (ct G).factorization p :=
    by exact_mod_cast (show 2 ≤ (ct G).factorization p by omega)
  exact (show 1 ≤ ((ct G).factorization p:ℝ)/2 by linarith).trans (le_add_of_nonneg_right
    (Nat.cast_nonneg _))

lemma Factor.upper_second (h : Factor n G H) :
    log (cross G H) ≤ ((n:ℝ)+1) *
      ((log (ct G)/2 + log (idx G).natAbs)/10 + 0.96) := by
  apply h.wght_ln.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha : ct G ≠ 0 := by have := h.ct_two; omega
  have he := add_le_add (div_le_div_of_nonneg_right
      (log_primes_le ha (N n).primeFactors) (by norm_num : (0:ℝ) ≤ 2))
    (log_primes_le (h.idx_nz h.ct_two) (N n).primeFactors)
  apply le_trans _ (add_le_add (div_le_div_of_nonneg_right he
    (by norm_num : (0:ℝ) ≤ 10)) (sum_bonus2 n))
  rw [sum_div, ← sum_add_distrib,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hlog := Real.log_nonneg (by exact_mod_cast hpr.pos : (1:ℝ) ≤ p)
  have ht : wght p (slots n p) ≤
      (((ct G).factorization p:ℝ)/2 + ((idx G).natAbs.factorization p:ℝ))/10 + max (f2 p) 0 := by
    rcases Nat.eq_zero_or_pos (slots n p) with hz | hk
    · rw [hz,wght,range_zero,sum_empty]
      exact add_nonneg (by positivity) (le_max_right _ _)
    have hu := le_max_left (f2 p) 0
    unfold f2 at hu ⊢
    linarith [wght_second hpr.two_le (slots n p),h.split_cost hp hk]
  rw [bonus]
  linarith [mul_le_mul_of_nonneg_right ht hlog]

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Real Polynomial Finset
open scoped Classical

variable {n : ℕ} {G H : ℤ[X]}

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + x/y - 1 := by
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at ht
  linarith

lemma tangent_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x * y ≤ log y * y + x - y := by
  have ht := mul_le_mul_of_nonneg_right (tangent hx hy) hy.le
  rw [sub_mul,add_mul,div_mul_cancel₀ _ hy.ne',one_mul] at ht
  exact ht

lemma L_low (hn : 0 < n) : log n + 0.69 ≤ L n := by
  have h0 : 0 < (n:ℝ) := by positivity
  have ht := Real.log_le_log (show 0 < 2*(n:ℝ) by positivity)
    (show 2*(n:ℝ) ≤ 2*n+1 by linarith)
  rw [Real.log_mul (by norm_num) h0.ne'] at ht
  unfold L
  linarith [log2lo]

lemma L_high (hn : 0 < n) {ε : ℝ} (he : 1 ≤ ε*(2*(n:ℝ))) :
    L n ≤ log n + 0.694 + ε := by
  have h0 : 0 < (n:ℝ) := by positivity
  have ht := tangent_mul (show 0 < 2*(n:ℝ)+1 by positivity)
    (show 0 < 2*(n:ℝ) by positivity)
  rw [Real.log_mul (by norm_num) h0.ne'] at ht
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*(n:ℝ))
  unfold L
  nlinarith only [ht,he,mul_le_mul_of_nonneg_right log2hi.le h0.le]

lemma L_large (hn : 30 ≤ n) : L n ≤ log n + 0.711 := by
  have hr : 30 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith [L_high (by omega : 0 < n) (ε := 0.017) (by linarith)]

lemma L_gap (hn : 30 ≤ n) : L n ≤ log n + log (L n) := by
  have ht := log30lo.trans_le (Real.log_le_log (by norm_num)
    (show 30 ≤ (n:ℝ) by exact_mod_cast hn))
  have hs := L_low (by omega : 0 < n)
  have hz := log4p09lo.trans_le (Real.log_le_log (by norm_num)
    (show 4.09 ≤ L n by linarith))
  linarith [L_large hn]

lemma Factor.u_low (h : Factor n G H) : 1.6 ≤ log (ct G) := by
  exact log5lo.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h.ct_five))

lemma endpoint_half {l : ℝ} (hl : 0 < l) (t : ℝ) :
    endpoint t l (l/2) = t/2 + log l/2 - 3*l/8 := by
  unfold endpoint
  field_simp
  ring

lemma chord {l t u x y a b : ℝ} (hl : 0 < l) (hx : x ≤ u) (hy : u ≤ y)
    (h1 : a*x+b < endpoint t l x) (h2 : a*y+b < endpoint t l y) :
    a*u+b < endpoint t l u := by
  unfold endpoint at *
  rw [div_mul_eq_mul_div, lt_div_iff₀ hl] at h1 h2 ⊢
  by_cases hc : 0 ≤ t+log l-3*(u+x)/2-a*l
  · nlinarith only [h1,mul_nonneg (sub_nonneg.mpr hx) hc]
  · have hv : t+log l-3*(u+y)/2-a*l ≤ 0 := by linarith
    nlinarith only [h2,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) hv]

lemma cost_aux {x y hi B : ℝ} (hy : 0 < y) (hxy : y ≤ x)
    (hhi : log y < hi) (hb : (2*hi-2-0.69)*y + 1 ≤ (B*y-2)*y) (hb' : 2 ≤ B*y) :
    log x + log (x+1) - log 2 ≤ B*x := by
  have hx := hy.trans_le hxy
  apply le_of_mul_le_mul_right _ hy
  nlinarith only [tangent_mul hx hy,tangent_mul (show 0 < x+1 by positivity) hy,
    mul_le_mul_of_nonneg_right log2lo.le hy.le,mul_le_mul_of_nonneg_right hhi.le hy.le,
    mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hxy),hb]

lemma Factor.close_band (h : Factor n G H) (hd : G.natDegree ≤ H.natDegree)
    (hn : n < 1000) {y lo hi z k B b : ℝ}
    (hy : 0 < y) (hxy : y ≤ (n:ℝ)) (hlo : lo < log y) (hhi : log y < hi)
    (hyz : 0 < lo+0.69) (hz : z < log (lo+0.69)) (hr : (rate n:ℝ) = k)
    (hb : (2*hi-2-0.69)*y + 1 ≤ (B*y-2)*y) (hb' : 2 ≤ B*y)
    (hb0 : b = k/1000+B) (hb1 : 0 ≤ b) (hb2 : b ≤ 1.6)
    (h1 : b*(lo+0.711) < 1.6*(lo+z-2.4)) (h2 : b < lo/8+z/2-3*0.711/8) :
    False := by
  have h0 : 0 < n := by have := h.hn; omega
  have hl := L_pos h0
  have hu := h.small_upper hn
  rw [hr] at hu
  have hc : cost n (cross G H) ≤ b := by
    unfold cost
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),hb0]
    linarith only [hu,cost_aux hy hxy hhi hb hb']
  have ht := hlo.trans_le (Real.log_le_log hy hxy)
  have hz' := hz.trans_le (Real.log_le_log hyz (show lo+0.69 ≤ L n by
    linarith [L_low h0]))
  have hl' := L_large h.thirty
  have hp : 0*1.6+b < endpoint (log n) (L n) 1.6 := by
    unfold endpoint
    rw [div_mul_eq_mul_div,lt_div_iff₀ hl]
    nlinarith only [h1,hz',mul_le_mul_of_nonneg_left hl' hb1,
      mul_nonneg (sub_nonneg.mpr hb2) (sub_nonneg.mpr ht.le)]
  have hq : 0*(L n/2)+b < endpoint (log n) (L n) (L n/2) := by
    rw [endpoint_half hl]
    linarith only [hl',ht,hz',h2]
  have he := chord hl h.u_low (h.log_half hd).le hp hq
  linarith only [he,h.endpoint_le hd (L_gap h.thirty),hc]

lemma Factor.close_small (h : Factor n G H) (hd : G.natDegree ≤ H.natDegree)
    (hn : n < 1000) : False := by
  have hs := h.thirty
  by_cases hh30 : n < 60
  · apply h.close_band hd hn (y := 30) (z := 1.4) (k := 641) (B := 0.206) (b := 0.847)
      (by norm_num) (by exact_mod_cast (show 30 ≤ n by omega)) log30lo log30hi
      (by norm_num) (by convert log4p09lo using 1; norm_num)
      (by have hr : rate n = 641 := by unfold rate; split_ifs; omega
          exact_mod_cast hr) <;> norm_num
  by_cases hh60 : n < 99
  · apply h.close_band hd hn (y := 60) (z := 1.56) (k := 760) (B := 0.126) (b := 0.886)
      (by norm_num) (by exact_mod_cast (show 60 ≤ n by omega)) log60lo log60hi
      (by norm_num) (by convert log4p78lo using 1; norm_num)
      (by have hr : rate n = 760 := by unfold rate; split_ifs; omega
          exact_mod_cast hr) <;> norm_num
  by_cases hh99 : n < 181
  · apply h.close_band hd hn (y := 99) (z := 1.66) (k := 980) (B := 0.087) (b := 1.067)
      (by norm_num) (by exact_mod_cast (show 99 ≤ n by omega)) log99lo log99hi
      (by norm_num) (by convert log5p28lo using 1; norm_num)
      (by have hr : rate n = 980 := by unfold rate; split_ifs; omega
          exact_mod_cast hr) <;> norm_num
  by_cases hh181 : n < 501
  · apply h.close_band hd hn (y := 181) (z := 1.77) (k := 1090) (B := 0.054) (b := 1.144)
      (by norm_num) (by exact_mod_cast (show 181 ≤ n by omega)) log181lo log181hi
      (by norm_num) (by convert log5p88lo using 1; norm_num)
      (by have hr : rate n = 1090 := by unfold rate; split_ifs; omega
          exact_mod_cast hr) <;> norm_num
  · apply h.close_band hd hn (y := 501) (z := 1.93) (k := 1217) (B := 0.024) (b := 1.241)
      (by norm_num) (by exact_mod_cast (show 501 ≤ n by omega)) log501lo log501hi
      (by norm_num) (by convert log6p9lo using 1; norm_num)
      (by have hr : rate n = 1217 := by unfold rate; split_ifs; omega
          exact_mod_cast hr) <;> norm_num
end ShortSeries
end

noncomputable section
namespace ShortSeries
open Real Polynomial Finset
open scoped Classical

variable {n : ℕ} {G H : ℤ[X]}

lemma log_next (hn : 1000 ≤ n) : log ((n:ℝ)+1) ≤ log n + 0.001 := by
  have hr : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  apply le_of_mul_le_mul_right _ h0
  linarith [tangent_mul (show 0 < (n:ℝ)+1 by positivity) h0]

lemma log_tiny (hn : 1000 ≤ n) : log n ≤ 0.007*(n:ℝ) := by
  have hr : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith [tangent (show 0 < (n:ℝ) by linarith) (show (0:ℝ) < 1000 by norm_num),log1000hi]

lemma Factor.big_first (h : Factor n G H) (hn : 1000 ≤ n) :
    cost n (cross G H) ≤ log n/8 + 0.67 := by
  have hr : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have hu := h.upper_first
  unfold N at hu
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.log_mul h0.ne' (by positivity)] at hu
  unfold cost
  rw [div_le_iff₀ h0]
  nlinarith only [hu,log_tiny hn,log2lo,log_next hn,hr,
    mul_le_mul_of_nonneg_left (log_next hn) h0.le]

lemma Factor.big_second (h : Factor n G H) (hn : 1000 ≤ n) :
    cost n (cross G H) ≤ log (ct G)/5 + 1.03 := by
  have hr : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have hc : 0 < (ct G:ℝ) := by exact_mod_cast (show 0 < ct G by have := h.ct_five; omega)
  have hu : 0 < log (ct G) := by linarith [h.u_low]
  have ha : 0 < ((idx G).natAbs:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (h.idx_nz h.ct_two)
  have hJ := Real.log_le_log ha (h.idx_sharp hn).le
  rw [Real.log_mul (by positivity) hu.ne',Real.log_mul (by norm_num) hc.ne',
    show (21:ℝ)/10=2.1 by norm_num] at hJ
  have hB : log (idx G).natAbs ≤ 1.5*log (ct G) + 0.45 := by
    linarith only [hJ,tangent hu (show (0:ℝ)<2 by norm_num),log2p1hi,log2hi]
  have hU : log (ct G) ≤ log n := by
    apply Real.log_le_log hc
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < n) (dvd_of_mul_right_eq _ h.ct_mul)
  unfold cost
  rw [div_le_iff₀ h0]
  nlinarith only [h.upper_second,hB,mul_le_mul_of_nonneg_left hB h0.le,
    log_tiny hn,log2lo,log_next hn,hr,hU]

lemma incompatible {t l u c : ℝ} (ht : 6.9 ≤ t) (hl : 0 < l) (hl' : l ≤ t+0.7)
    (hz : 2 ≤ log l) (hu : 1.6 ≤ u) (hu' : u ≤ l/2)
    (h1 : c ≤ t/8+0.67) (h2 : c ≤ u/5+1.03) (he : endpoint t l u ≤ c) :
    False := by
  let v := 0.625*t-1.8
  have hv : 1.6 ≤ v := by unfold v; linarith
  have hA : (1/5)*1.6+1.03 < endpoint t l 1.6 := by
    unfold endpoint
    rw [div_mul_eq_mul_div 1.6 l,lt_div_iff₀ hl]
    linarith
  have hB : t/8+0.67 < endpoint t l (l/2) := by
    rw [endpoint_half hl]
    linarith
  by_cases hw : l/2 ≤ v
  · have hB' : (1/5)*(l/2)+1.03 < endpoint t l (l/2) := by
      unfold v at hw
      linarith
    linarith only [chord hl hu hu' hA hB',he,h2]
  have h18 : t ≤ 18 := by unfold v at hw; linarith
  have hC : t/8+0.67 < endpoint t l v := by
    unfold endpoint
    rw [div_mul_eq_mul_div,lt_div_iff₀ hl]
    have hD : (t/8+0.67)*(t+0.7) < v*(t+2-3*v/2) := by
      unfold v
      nlinarith only [ht,h18,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h18)]
    nlinarith only [hD,mul_le_mul_of_nonneg_left hz (show 0 ≤ v by linarith),
      mul_le_mul_of_nonneg_left hl' (show 0 ≤ t/8+0.67 by linarith)]
  rcases le_total u v with hu₁|hu₂
  · have hC' : (1/5)*v+1.03 < endpoint t l v := by unfold v at *; linarith
    linarith only [chord hl hu hu₁ hA hC',he,h2]
  · have hC' : 0*v+(t/8+0.67) < endpoint t l v := by simpa using hC
    have hB' : 0*(l/2)+(t/8+0.67) < endpoint t l (l/2) := by simpa using hB
    linarith only [chord hl hu₂ hu' hC' hB',he,h1]

lemma Factor.close (h : Factor n G H) (hd : G.natDegree ≤ H.natDegree) : False := by
  by_cases hn : n < 1000
  · exact h.close_small hd hn
  have hn' := le_of_not_gt hn
  have h0 : 0 < n := by omega
  have hr : 1000 ≤ (n:ℝ) := by exact_mod_cast hn'
  have ht := log1000lo.trans_le (Real.log_le_log (by norm_num) hr)
  have hL : L n ≤ log n + 0.7 := by
    linarith [L_high h0 (ε := 0.006) (by linarith)]
  have hz := log7p59lo.trans_le (Real.log_le_log (by norm_num)
    (show 7.59 ≤ L n by linarith [L_low h0]))
  exact incompatible ht.le (L_pos h0) hL hz.le h.u_low (h.log_half hd).le
    (h.big_first hn') (h.big_second hn') (h.endpoint_le hd (L_gap h.thirty))

lemma noFactor (h : Factor n G H) : False := by
  rcases le_total G.natDegree H.natDegree with hd|hd
  · exact h.close hd
  · exact h.swap.close hd

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

open OeisA217785

lemma series_coeff (n i : ℕ) :
    (polyS n).coeff i = if i ≤ n then (i:ℤ)+1 else 0 := by
  unfold polyS
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range,Nat.lt_succ_iff]

lemma series_deg (n : ℕ) : (polyS n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [series_coeff,if_neg (not_le.mpr hi)]
  · rw [series_coeff,if_pos le_rfl]
    omega

lemma rev_coeff (n i : ℕ) :
    (polyS n).reverse.coeff i = if i ≤ n then (n:ℤ)+1-i else 0 := by
  rw [coeff_reverse,series_deg,series_coeff]
  by_cases hi : i ≤ n
  · rw [revAt_le hi,if_pos (Nat.sub_le _ _),if_pos hi]
    omega
  · rw [revAt_eq_self_of_lt (lt_of_not_ge hi),if_neg hi,if_neg hi]

lemma rev_deg (n : ℕ) : (polyS n).reverse.natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (reverse_natDegree_le _).trans_eq (series_deg n)
  · rw [rev_coeff,if_pos le_rfl]
    omega

lemma rev_monic (n : ℕ) : (polyS n).reverse.Monic := by
  rw [Monic,leadingCoeff,rev_deg,rev_coeff,if_pos le_rfl]
  omega

lemma rev_eq (n : ℕ) : tri ℤ (n+1) = (X-C 1)^2 * (polyS n).reverse := by
  have hex (p : ℤ[X]) : (X-C 1)^2 * p = X^2 * p - C 2 * (X * p) + p := by
    simp only [map_one,map_ofNat]
    ring
  rw [hex]
  ext i
  rw [tri,coeff_add,coeff_add,coeff_sub,coeff_sub,coeff_X_pow,coeff_C_mul_X,coeff_C,
    coeff_X_pow_mul',coeff_C_mul,show (X:ℤ[X])*(polyS n).reverse =
      X^1 * (polyS n).reverse by rw [pow_one],coeff_X_pow_mul',rev_coeff,rev_coeff,rev_coeff]
  split_ifs <;> omega

lemma reverse_base_unit {p : ℚ[X]} (hp : p.coeff 0 ≠ 0) (hr : IsUnit p.reverse) :
    IsUnit p := by
  have h0 : p ≠ 0 := by intro he; simp [he] at hp
  have hdeg := natDegree_eq_zero_of_isUnit hr
  rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (.inr hp),Nat.sub_zero] at hdeg
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree h0,hdeg]
  rfl

lemma irreducible_of_rev {p : ℚ[X]} (hp : p.coeff 0 ≠ 0) (hr : Irreducible p.reverse) :
    Irreducible p := by
  refine ⟨fun hu => ?_,fun a b ha => ?_⟩
  · apply hr.not_isUnit
    rw [eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit hu),reverse_C]
    rwa [← eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit hu)]
  · rw [ha] at hp hr
    rw [reverse_mul_of_domain] at hr
    have h0 : constantCoeff a * constantCoeff b ≠ 0 := by
      rw [← map_mul]
      exact hp
    have h' := mul_ne_zero_iff.mp h0
    exact (hr.isUnit_or_isUnit rfl).imp (reverse_base_unit h'.1) (reverse_base_unit h'.2)

lemma series_irr (nofac : ∀ {n : ℕ} {G H : ℤ[X]}, Factor n G H → False)
    (n : ℕ) (hn : 1 ≤ n) : Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  have hm := rev_monic n
  have hnd : (polyS n).reverse ≠ 1 := hm.natDegree_pos.mp (by rw [rev_deg]; omega)
  have hir : Irreducible (polyS n).reverse := by
    rw [irreducible_of_monic hm hnd]
    intro G H hG hH hf
    by_cases hg : G = 1
    · exact Or.inl hg
    by_cases hh : H = 1
    · exact Or.inr hh
    exact False.elim (nofac (n := n+1) (G := G) (H := H)
      ⟨by omega,hG,hH,hG.natDegree_pos.mpr hg,hH.natDegree_pos.mpr hh,by rw [hf,rev_eq]⟩)
  apply irreducible_of_rev
  · simp [coeff_map,series_coeff]
  · have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    unfold reverse
    rw [natDegree_map_eq_of_injective hinj,reflect_map]
    exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hir

end ShortSeries
end

theorem OMA.solution : type_of% @OeisA217785.conjecture_3 := by
  exact ShortSeries.series_irr ShortSeries.noFactor

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
