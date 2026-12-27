import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
# Dual Frobenius-Remainder Cascade and Exact Linear ODEs at a Rectangular Crossing

Credit: @PythonProgrammer77
SPDX-License-Identifier: Apache-2.0

For any rectangular plane Jacobian pair (p, q) in the interior remainder regime of H4.R1.H2,
we run the Frobenius-remainder cascade to termination along BOTH the vertical right edge (1, 0)
and the crossing edge (A, -B):

1. Along the vertical right edge (1, 0), strong induction on g dividing t produces a boundary
   remainder whose leading y-coefficient factors as A(y)^u * b_tilde(y), where A(y) is a root
   of lc_x(p) and lc_x(q) and b_tilde satisfies the exact first-order linear ODE
     A' * b_tilde - g * A * b_tilde' = C_0 * A  (C_0 ≠ 0).
   This forces b_tilde to be squarefree and divisible by every linear factor of A. Moreover,
   whenever g = 1 or deg(A) ≠ g * deg(b_tilde), A must be a pure monomial y^(g*T/t), so
   lc_x(p) and lc_x(q) are pure monomials and the Newton polygon collapses to [0, r*t] x [0, r*T].

2. Along the crossing edge (A, -B), the Laurent weight homomorphism (X, Y) ↦ (T^A * X, T^(-B))
   transforms the Poisson bracket into D_x(Φ p) * E_T(Φ q) - E_T(Φ p) * D_x(Φ q) = B * d * T^m.
   Running the exact same cascade in T-degree yields a divisor G_L of D, a polynomial H_L(x)
   with W(p) = α_e * H_L^(r*(D/G_L)) and W(q) = β_e * H_L^(s*(D/G_L)), and a squarefree
   polynomial h_tilde(x) of exact degree k and trailing degree 1, with B-periodic support and
   vanishing at every root of H_L, satisfying the exact crossing-edge ODE
     m * H_L' * h_tilde - G_L * H_L * h_tilde' = C_L * H_L  (C_L ≠ 0).

The residual problem H4.R1.H2 splits cleanly into H1 (monomial top leading coefficients plus
the crossing-edge ODE) and H2 (multi-root A with 2 ≤ g and deg(A) = g * deg(b_tilde) plus
both exact ODEs).
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1_H2_R1

open Polynomial

noncomputable section

section RootAndSemigroup

variable {K : Type} [Field K]

/-- Sylvester Frobenius coin theorem for coprime positive integers. -/
lemma frobenius_semigroup {r s m : ℕ} (hr : 0 < r) (_hs : 0 < s)
    (hcop : Nat.Coprime r s) (hm : r * s < m + r + s) :
    ∃ a b : ℕ, m = a * r + b * s := by
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime s r).mpr hcop.symm
  let b : ℕ := ((m : ZMod r) * ↑u⁻¹).val
  have hbr : b < r := ZMod.val_lt _
  have hmod : (b : ZMod r) * (s : ZMod r) = (m : ZMod r) := by
    simp only [b, ZMod.natCast_zmod_val, mul_assoc, ← hu, Units.inv_mul, mul_one]
  have hle : b * s ≤ m := by
    by_contra! hgt
    have hdvd : r ∣ b * s - m := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hgt.le, Nat.cast_mul, hmod, sub_self]
    have hpos : 0 < b * s - m := Nat.sub_pos_of_lt hgt
    have hge : r ≤ b * s - m := Nat.le_of_dvd hpos hdvd
    have hupper : b * s ≤ (r - 1) * s := Nat.mul_le_mul_right s (by omega)
    have hr1 : (r - 1) * s + s = r * s := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hr]
    omega
  have hdvd : r ∣ m - b * s := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_mul, hmod, sub_self]
  obtain ⟨a, ha⟩ := hdvd
  refine ⟨a, b, ?_⟩
  rw [mul_comm r a] at ha
  omega

/-- Over an algebraically closed field, equal n-th powers in K[X] differ by a scalar. -/
lemma eq_C_mul_of_pow_eq [IsAlgClosed K] {u v : K[X]} {n : ℕ} (hn : 0 < n)
    (hv : v ≠ 0) (h : u ^ n = v ^ n) :
    ∃ ζ : K, ζ ≠ 0 ∧ u = C ζ * v := by
  let L := FractionRing K[X]
  let ι : K[X] →+* L := algebraMap K[X] L
  have hinj : Function.Injective ι := IsFractionRing.injective K[X] L
  have hvL : ι v ≠ 0 := fun hv0 => hv (hinj (by rw [hv0, map_zero]))
  let r : L := ι u / ι v
  have hrn : r ^ n = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero n hvL), ← map_pow, ← map_pow, h]
  have hsplits : Splits (X ^ n - 1 : K[X]) := IsAlgClosed.splits _
  have hmon : (X ^ n - 1 : K[X]).Monic := monic_X_pow_sub_C 1 hn.ne'
  have hprod : (X ^ n - 1 : K[X]) = ((X ^ n - 1 : K[X]).roots.map fun a => X - C a).prod := by
    simpa [hmon.leadingCoeff] using hsplits.eq_prod_roots
  have heval : aeval r (X ^ n - 1 : K[X]) = 0 := by
    simp [map_sub, map_pow, hrn]
  rw [hprod, map_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at heval
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp heval
  have hra : r = ι (C a) := by
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C] at ha
    exact sub_eq_zero.mp ha
  have hu : u = C a * v := hinj (by
    rw [map_mul, ← hra]
    exact (div_mul_cancel₀ (ι u) hvL).symm)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hu
    rw [hu, zero_pow hn.ne'] at h
    exact pow_ne_zero n hv h.symm
  exact ⟨a, ha0, hu⟩

/-- Extract a common root from b^n = C c * a^m when gcd(n, m) = 1. -/
lemma coprime_root_extract {a b : K[X]} {n m : ℕ} {c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hn : 0 < n) (_hm : 0 < m) (hcop : Nat.Coprime n m)
    (h : b ^ n = C c * a ^ m) :
    ∃ (f : K[X]) (α β : K), f ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ a = C α * f ^ n ∧ b = C β * f ^ m := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨a, 1, c, ha, one_ne_zero, hc, by simp, by simpa using h⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨um, hum⟩ := (ZMod.isUnit_iff_coprime m n).mpr hcop.symm
  let u : ℕ := (↑um⁻¹ : ZMod n).val
  have humod : (m * u : ZMod n) = 1 := by
    simp only [u, ZMod.natCast_zmod_val, ← hum, Units.mul_inv]
  have hmu_pos : 0 < m * u := by
    by_contra! h0
    have hmu0 : m * u = 0 := by omega
    have h10 : (1 : ZMod n) = 0 := by
      rw [← humod, ← Nat.cast_mul, hmu0, Nat.cast_zero]
    have hnd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h10)
    have := Nat.le_of_dvd one_pos hnd
    omega
  have hdvd : n ∣ m * u - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hmu_pos, Nat.cast_mul, Nat.cast_one, humod,
      sub_self]
  obtain ⟨v, hv⟩ := hdvd
  have huv : m * u = v * n + 1 := by
    rw [mul_comm n v] at hv; omega
  let L := FractionRing K[X]
  let ι : K[X] →+* L := algebraMap K[X] L
  have hinj : Function.Injective ι := IsFractionRing.injective K[X] L
  have haL : ι a ≠ 0 := fun h0 => ha (hinj (by rw [h0, map_zero]))
  have hbL : ι b ≠ 0 := fun h0 => hb (hinj (by rw [h0, map_zero]))
  let x : L := ι (b ^ u) / ι (a ^ v)
  have hxn : x ^ n = ι (C (c ^ u) * a) := by
    rw [div_pow, ← map_pow, ← map_pow, ← pow_mul, mul_comm u n, pow_mul, h, mul_pow,
      ← map_pow, ← pow_mul, huv, pow_add, pow_one, mul_comm v n, pow_mul]
    simp only [map_mul, map_pow]
    rw [div_eq_iff (by simp [haL])]
    ring
  have hxm : x ^ m = ι (C (c ^ v) * b) := by
    rw [div_pow, ← map_pow, ← map_pow, ← pow_mul, mul_comm u m, huv, pow_add, pow_one,
      mul_comm v n, pow_mul, h, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm v m]
    simp only [map_mul, map_pow]
    rw [div_eq_iff (by simp [haL])]
    ring
  have hint : IsIntegral K[X] x := by
    refine ⟨X ^ n - C (C (c ^ u) * a), monic_X_pow_sub_C _ hn.ne', ?_⟩
    simp [eval₂_sub, eval₂_X_pow, eval₂_C, hxn, ι]
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hfn : f ^ n = C (c ^ u) * a := hinj (by rw [map_pow, hf, hxn])
  have hfm : f ^ m = C (c ^ v) * b := hinj (by rw [map_pow, hf, hxm])
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hfn
    exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero u hc)) ha hfn.symm
  refine ⟨f, (c ^ u)⁻¹, (c ^ v)⁻¹, hf0, inv_ne_zero (pow_ne_zero u hc),
    inv_ne_zero (pow_ne_zero v hc), ?_, ?_⟩
  · rw [hfn, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero u hc), map_one, one_mul]
  · rw [hfm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero v hc), map_one, one_mul]

/-- Extract a common root from b^g = C z * a^e over an algebraically closed field. -/
lemma pow_root_extract [IsAlgClosed K] {a b : K[X]} {g e : ℕ} {z : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hz : z ≠ 0) (hg : 0 < g) (he : 0 < e)
    (h : b ^ g = C z * a ^ e) :
    let g' := Nat.gcd g e
    ∃ (f : K[X]) (α β : K), f ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧
      a = C α * f ^ (g / g') ∧ b = C β * f ^ (e / g') := by
  intro g'
  have hg' : 0 < g' := Nat.gcd_pos_of_pos_left e hg
  let d := g / g'
  let e' := e / g'
  have hgd : g = d * g' := (Nat.div_mul_cancel (Nat.gcd_dvd_left g e)).symm
  have hed : e = e' * g' := (Nat.div_mul_cancel (Nat.gcd_dvd_right g e)).symm
  have hd : 0 < d := Nat.pos_of_mul_pos_right (hgd ▸ hg)
  have he' : 0 < e' := Nat.pos_of_mul_pos_right (hed ▸ he)
  have hcop : Nat.Coprime d e' := Nat.coprime_div_gcd_div_gcd hg'
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ g' - C z) (by
    rw [degree_X_pow_sub_C hg' z]
    exact_mod_cast hg'.ne')
  have hwg : w ^ g' = z := sub_eq_zero.mp (by simpa [IsRoot] using hw)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hg'.ne'] at hwg
    exact hz hwg.symm
  have hpow : (b ^ d) ^ g' = (C w * a ^ e') ^ g' := by
    rw [← pow_mul, ← hgd, h, mul_pow, ← map_pow, hwg, ← pow_mul, ← hed]
  obtain ⟨ζ, hζ, heq⟩ := eq_C_mul_of_pow_eq hg'
    (mul_ne_zero (C_ne_zero.mpr hw0) (pow_ne_zero e' ha)) hpow
  rw [← mul_assoc, ← map_mul] at heq
  exact coprime_root_extract ha hb (mul_ne_zero hζ hw0) hd he' hcop heq

/-- If a nonzero polynomial over an algebraically closed field has 0 as its only root,
it is a pure monomial C c * X^d. -/
lemma monomial_of_only_zero_root [IsAlgClosed K] {f : K[X]} (hf : f ≠ 0)
    (h0 : ∀ ρ : K, f.IsRoot ρ → ρ = 0) :
    f = C f.leadingCoeff * X ^ f.natDegree := by
  have hs : Splits f := IsAlgClosed.splits f
  have heq := hs.eq_prod_roots
  have hroots : ∀ a ∈ f.roots, a = 0 := fun a ha => h0 a ((mem_roots hf).mp ha)
  have hmap : (f.roots.map fun a => X - C a) = Multiset.replicate f.roots.card (X : K[X]) := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp, ?_⟩
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
    rw [hroots a ha, map_zero, sub_zero]
  rw [hmap, Multiset.prod_replicate, ← hs.natDegree_eq_card_roots] at heq
  exact heq

/-- If f^n (n > 0, char 0) has B-periodic support, then so does f. -/
lemma support_periodic_of_pow [CharZero K] {f : K[X]} {n B : ℕ}
    (hf : f ≠ 0) (hn : 0 < n) (hB : 0 < B)
    (hper : ∀ a : ℕ, (f ^ n).coeff a ≠ 0 → a % B = (n * f.natDegree) % B) :
    ∀ a : ℕ, f.coeff a ≠ 0 → a % B = f.natDegree % B := by
  by_contra! hbad
  let S : Finset ℕ := f.support.filter fun a => a % B ≠ f.natDegree % B
  have hSne : S.Nonempty := by
    obtain ⟨a, ha1, ha2⟩ := hbad
    exact ⟨a, Finset.mem_filter.mpr ⟨mem_support_iff.mpr ha1, ha2⟩⟩
  let a₀ := S.max' hSne
  have ha₀_mem : a₀ ∈ S := Finset.max'_mem S hSne
  have ha₀_supp : f.coeff a₀ ≠ 0 := mem_support_iff.mp (Finset.mem_filter.mp ha₀_mem).1
  have ha₀_mod : a₀ % B ≠ f.natDegree % B := (Finset.mem_filter.mp ha₀_mem).2
  have ha₀_lt : a₀ < f.natDegree := by
    have hle := le_natDegree_of_ne_zero ha₀_supp
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact ha₀_mod (by rw [heq])
  have hmax : ∀ b : ℕ, a₀ < b → f.coeff b ≠ 0 → b % B = f.natDegree % B := by
    intro b hgt hb
    by_contra hne
    have hmem : b ∈ S := Finset.mem_filter.mpr ⟨mem_support_iff.mpr hb, hne⟩
    have := Finset.le_max' S b hmem
    omega
  -- Prove by induction on m that (f^m).coeff ((m-1)*d + a₀) = m * lc^(m-1) * coeff a₀
  -- and for any j > (m-1)*d + a₀ with (f^m).coeff j ≠ 0, j % B = (m*d) % B.
  have hclaim : ∀ m : ℕ, 0 < m →
      (f ^ m).coeff ((m - 1) * f.natDegree + a₀) =
        (m : K) * f.leadingCoeff ^ (m - 1) * f.coeff a₀ ∧
      ∀ j : ℕ, (m - 1) * f.natDegree + a₀ < j → (f ^ m).coeff j ≠ 0 →
        j % B = (m * f.natDegree) % B := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.sub_self, zero_mul, zero_add, pow_one, Nat.cast_one, pow_zero, mul_one,
          one_mul]
        exact ⟨trivial, fun j hj hne => hmax j hj hne⟩
      · obtain ⟨ihc, ihp⟩ := ih (Nat.pos_of_ne_zero hm0)
        have hdegm : (f ^ m).natDegree = m * f.natDegree := natDegree_pow f m
        have hlcm : (f ^ m).leadingCoeff = f.leadingCoeff ^ m := leadingCoeff_pow f m
        have hstep1 : (f ^ (m + 1)).coeff (m * f.natDegree + a₀) =
            ((m + 1 : ℕ) : K) * f.leadingCoeff ^ m * f.coeff a₀ := by
          rw [pow_succ, coeff_mul]
          have hpair : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (m * f.natDegree + a₀),
              x ≠ (m * f.natDegree, a₀) →
              x ≠ ((m - 1) * f.natDegree + a₀, f.natDegree) →
              (f ^ m).coeff x.1 * f.coeff x.2 = 0 := by
            rintro ⟨i, j⟩ hij hne1 hne2
            have hsum : i + j = m * f.natDegree + a₀ :=
              Finset.HasAntidiagonal.mem_antidiagonal.mp hij
            by_contra hnz
            have hi0 : (f ^ m).coeff i ≠ 0 := left_ne_zero_of_mul hnz
            have hj0 : f.coeff j ≠ 0 := right_ne_zero_of_mul hnz
            have hile : i ≤ m * f.natDegree := hdegm ▸ le_natDegree_of_ne_zero hi0
            have hjle : j ≤ f.natDegree := le_natDegree_of_ne_zero hj0
            have hm1 : (m - 1) * f.natDegree + f.natDegree = m * f.natDegree := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
            have hi_ne : i ≠ m * f.natDegree := fun hi => hne1 (Prod.ext hi (by omega))
            have hj_ne : j ≠ f.natDegree := fun hj => hne2 (Prod.ext (by omega) hj)
            have hjgt : a₀ < j := by omega
            have higt : (m - 1) * f.natDegree + a₀ < i := by omega
            have hjmod := hmax j hjgt hj0
            have himod := ihp i higt hi0
            have htot : (i + j) % B = ((m + 1) * f.natDegree) % B := by
              rw [Nat.add_mod, himod, hjmod, ← Nat.add_mod, Nat.succ_mul]
            have htot2 : (m * f.natDegree + a₀) % B = ((m + 1) * f.natDegree) % B := by
              rw [← hsum, htot]
            have hmod_eq : a₀ % B = f.natDegree % B := by
              have : NeZero B := ⟨hB.ne'⟩
              have hz : ((m * f.natDegree : ℕ) : ZMod B) + (a₀ : ZMod B) =
                  ((m * f.natDegree : ℕ) : ZMod B) + (f.natDegree : ZMod B) := by
                rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
                exact htot2.trans (by rw [Nat.succ_mul])
              have hz2 : (a₀ : ZMod B) = (f.natDegree : ZMod B) := add_left_cancel hz
              exact (ZMod.natCast_eq_natCast_iff' a₀ f.natDegree B).mp hz2
            exact ha₀_mod hmod_eq
          have hmem1 : (m * f.natDegree, a₀) ∈
              Finset.HasAntidiagonal.antidiagonal (m * f.natDegree + a₀) :=
            Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
          have hmem2 : ((m - 1) * f.natDegree + a₀, f.natDegree) ∈
              Finset.HasAntidiagonal.antidiagonal (m * f.natDegree + a₀) := by
            rw [Finset.HasAntidiagonal.mem_antidiagonal]
            have : (m - 1) * f.natDegree + f.natDegree = m * f.natDegree := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
            omega
          have hne12 : (m * f.natDegree, a₀) ≠ ((m - 1) * f.natDegree + a₀, f.natDegree) := by
            intro heq
            exact ha₀_lt.ne (Prod.mk.inj heq).2
          rw [Finset.sum_eq_add (m * f.natDegree, a₀) ((m - 1) * f.natDegree + a₀, f.natDegree)
            hne12 (fun x hx h1 => hpair x hx h1.1 h1.2) (fun h => (h hmem1).elim)
            (fun h => (h hmem2).elim)]
          rw [← hdegm, coeff_natDegree, hlcm, ihc, coeff_natDegree]
          have hpowm : f.leadingCoeff ^ (m - 1) * f.leadingCoeff = f.leadingCoeff ^ m := by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
          push_cast
          linear_combination (m : K) * f.coeff a₀ * hpowm
        refine ⟨by simpa using hstep1, ?_⟩
        intro j hj hnz
        simp only [Nat.add_sub_cancel] at hj
        rw [pow_succ, coeff_mul] at hnz
        obtain ⟨⟨a, b⟩, hab, habnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        have hsum : a + b = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have ha_nz : (f ^ m).coeff a ≠ 0 := left_ne_zero_of_mul habnz
        have hb_nz : f.coeff b ≠ 0 := right_ne_zero_of_mul habnz
        have hale : a ≤ m * f.natDegree := hdegm ▸ le_natDegree_of_ne_zero ha_nz
        have hble : b ≤ f.natDegree := le_natDegree_of_ne_zero hb_nz
        have hm1 : (m - 1) * f.natDegree + f.natDegree = m * f.natDegree := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
        have hbgt : a₀ < b := by omega
        have hagt : (m - 1) * f.natDegree + a₀ < a := by omega
        rw [← hsum, Nat.add_mod, ihp a hagt ha_nz, hmax b hbgt hb_nz, ← Nat.add_mod, Nat.succ_mul]
  obtain ⟨hval, _⟩ := hclaim n hn
  have hnz : (f ^ n).coeff ((n - 1) * f.natDegree + a₀) ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))) ha₀_supp
  have hmod := hper _ hnz
  have : NeZero B := ⟨hB.ne'⟩
  have h1 : (((n - 1) * f.natDegree + a₀ : ℕ) : ZMod B) = ((n * f.natDegree : ℕ) : ZMod B) :=
    (ZMod.natCast_eq_natCast_iff' _ _ B).mpr hmod
  have h2 : (n - 1) * f.natDegree + f.natDegree = n * f.natDegree := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
  rw [← h2, Nat.cast_add, Nat.cast_add] at h1
  exact ha₀_mod ((ZMod.natCast_eq_natCast_iff' a₀ f.natDegree B).mp (add_left_cancel h1))

/-- If u * v and u both have B-periodic support, then so does v. -/
lemma support_periodic_of_mul {u v : K[X]} {B : ℕ}
    (hu : u ≠ 0) (_hv : v ≠ 0) (hB : 0 < B)
    (huper : ∀ a : ℕ, u.coeff a ≠ 0 → a % B = u.natDegree % B)
    (huvper : ∀ a : ℕ, (u * v).coeff a ≠ 0 → a % B = (u.natDegree + v.natDegree) % B) :
    ∀ a : ℕ, v.coeff a ≠ 0 → a % B = v.natDegree % B := by
  by_contra! hbad
  let S : Finset ℕ := v.support.filter fun a => a % B ≠ v.natDegree % B
  have hSne : S.Nonempty := by
    obtain ⟨a, ha1, ha2⟩ := hbad
    exact ⟨a, Finset.mem_filter.mpr ⟨mem_support_iff.mpr ha1, ha2⟩⟩
  let a₀ := S.max' hSne
  have ha₀_mem : a₀ ∈ S := Finset.max'_mem S hSne
  have ha₀_supp : v.coeff a₀ ≠ 0 := mem_support_iff.mp (Finset.mem_filter.mp ha₀_mem).1
  have ha₀_mod : a₀ % B ≠ v.natDegree % B := (Finset.mem_filter.mp ha₀_mem).2
  have hmax : ∀ b : ℕ, a₀ < b → v.coeff b ≠ 0 → b % B = v.natDegree % B := by
    intro b hgt hb
    by_contra hne
    have := Finset.le_max' S b (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hb, hne⟩)
    omega
  have hcoeff : (u * v).coeff (u.natDegree + a₀) = u.leadingCoeff * v.coeff a₀ := by
    rw [coeff_mul, Finset.sum_eq_single (u.natDegree, a₀)]
    · rw [coeff_natDegree]
    · rintro ⟨i, j⟩ hij hne
      have hsum : i + j = u.natDegree + a₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_contra hnz
      have hi0 : u.coeff i ≠ 0 := left_ne_zero_of_mul hnz
      have hj0 : v.coeff j ≠ 0 := right_ne_zero_of_mul hnz
      have hile : i ≤ u.natDegree := le_natDegree_of_ne_zero hi0
      have hi_ne : i ≠ u.natDegree := fun hi => hne (Prod.ext hi (by omega))
      have hjgt : a₀ < j := by omega
      have h1 := huper i hi0
      have h2 := hmax j hjgt hj0
      have : NeZero B := ⟨hB.ne'⟩
      have heq : ((u.natDegree + a₀ : ℕ) : ZMod B) = ((u.natDegree + v.natDegree : ℕ) : ZMod B) := by
        rw [← hsum, Nat.cast_add, Nat.cast_add,
          (ZMod.natCast_eq_natCast_iff' i u.natDegree B).mpr h1,
          (ZMod.natCast_eq_natCast_iff' j v.natDegree B).mpr h2]
      rw [Nat.cast_add, Nat.cast_add] at heq
      exact ha₀_mod ((ZMod.natCast_eq_natCast_iff' a₀ v.natDegree B).mp (add_left_cancel heq))
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
  have hnz : (u * v).coeff (u.natDegree + a₀) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hu) ha₀_supp
  have hmod := huvper _ hnz
  have : NeZero B := ⟨hB.ne'⟩
  have heq : ((u.natDegree + a₀ : ℕ) : ZMod B) = ((u.natDegree + v.natDegree : ℕ) : ZMod B) :=
    (ZMod.natCast_eq_natCast_iff' _ _ B).mpr hmod
  rw [Nat.cast_add, Nat.cast_add] at heq
  exact ha₀_mod ((ZMod.natCast_eq_natCast_iff' a₀ v.natDegree B).mp (add_left_cancel heq))

end RootAndSemigroup

section LinearODE

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
/-- Shift by X + C ρ commutes with derivative. -/
lemma comp_X_add_C_derivative (ρ : K) (f : K[X]) :
    (f.comp (X + C ρ)).derivative = f.derivative.comp (X + C ρ) := by
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]

omit [CharZero K] in
/-- Shift by X + C ρ is injective. -/
lemma comp_X_add_C_injective (ρ : K) : Function.Injective (fun f : K[X] => f.comp (X + C ρ)) := by
  intro f g h
  have := congrArg (fun p : K[X] => p.comp (X - C ρ)) h
  simpa [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X] using this

omit [CharZero K] in
/-- Coefficient of (a : K[X]) * f' * g - (b : K[X]) * f * g' at the lowest exponent. -/
lemma ode_lowest_coeff (f g : K[X]) (a b : ℕ) :
    let μ := f.natTrailingDegree
    let ν := g.natTrailingDegree
    0 < μ + ν →
    (((a : K[X]) * f.derivative * g - (b : K[X]) * f * g.derivative).coeff (μ + ν - 1)) =
      ((a : K) * μ - (b : K) * ν) * f.coeff μ * g.coeff ν := by
  dsimp only
  set μ := f.natTrailingDegree
  set ν := g.natTrailingDegree
  intro hpos
  have hf (i : ℕ) (hi : i < μ) : f.coeff i = 0 := coeff_eq_zero_of_lt_natTrailingDegree hi
  have hg (j : ℕ) (hj : j < ν) : g.coeff j = 0 := coeff_eq_zero_of_lt_natTrailingDegree hj
  have hterm1 : (f.derivative * g).coeff (μ + ν - 1) = (μ : K) * f.coeff μ * g.coeff ν := by
    rw [coeff_mul]
    by_cases hμ0 : μ = 0
    · rw [hμ0]
      rw [Finset.sum_eq_zero]
      · simp
      · rintro ⟨i, j⟩ hij
        have hsum : i + j = 0 + ν - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [hg j (by omega), mul_zero]
    · rw [Finset.sum_eq_single (μ - 1, ν)]
      · rw [coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hμ0),
          ← Nat.cast_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hμ0)]
        ring
      · rintro ⟨i, j⟩ hij hne
        have hsum : i + j = μ + ν - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        by_cases hjlt : j < ν
        · rw [hg j hjlt, mul_zero]
        · have hilt : i + 1 < μ := by
            have : i ≠ μ - 1 := fun hi => hne (Prod.ext hi (by omega))
            omega
          rw [coeff_derivative, hf (i + 1) hilt, zero_mul, zero_mul]
      · intro hnot
        exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
  have hterm2 : (f * g.derivative).coeff (μ + ν - 1) = (ν : K) * f.coeff μ * g.coeff ν := by
    rw [coeff_mul]
    by_cases hν0 : ν = 0
    · rw [hν0]
      rw [Finset.sum_eq_zero]
      · simp
      · rintro ⟨i, j⟩ hij
        have hsum : i + j = μ + 0 - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [hf i (by omega), zero_mul]
    · rw [Finset.sum_eq_single (μ, ν - 1)]
      · rw [coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hν0),
          ← Nat.cast_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hν0)]
        ring
      · rintro ⟨i, j⟩ hij hne
        have hsum : i + j = μ + ν - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        by_cases hilt : i < μ
        · rw [hf i hilt, zero_mul]
        · have hjlt : j + 1 < ν := by
            have : j ≠ ν - 1 := fun hj => hne (Prod.ext (by omega) hj)
            omega
          rw [coeff_derivative, hg (j + 1) hjlt, zero_mul, mul_zero]
      · intro hnot
        exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
  rw [show (a : K[X]) * f.derivative * g - (b : K[X]) * f * g.derivative =
    C (a : K) * (f.derivative * g) - C (b : K) * (f * g.derivative) by simp [mul_assoc]]
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, hterm1, hterm2]
  ring

/-- Every root of A of multiplicity μ has multiplicity ≥ u*μ + 1 in b under the boundary ODE
(g*u + M) * A' * b - g * A * b' = C c * A^(u+1). -/
lemma ode_rootMultiplicity_ge {A b : K[X]} {g u M : ℕ} {c : K}
    (hA : A ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (_hg : 0 < g) (hM : 0 < M)
    (hode : ((g * u + M : ℕ) : K[X]) * A.derivative * b - (g : K[X]) * A * b.derivative =
      C c * A ^ (u + 1))
    (ρ : K) (hρ : A.IsRoot ρ) :
    u * A.rootMultiplicity ρ + 1 ≤ b.rootMultiplicity ρ := by
  let A₁ := A.comp (X + C ρ)
  let b₁ := b.comp (X + C ρ)
  have hA₁ : A₁ ≠ 0 := fun h0 => hA (comp_X_add_C_injective ρ (by dsimp only; rw [zero_comp]; exact h0))
  have hb₁ : b₁ ≠ 0 := fun h0 => hb (comp_X_add_C_injective ρ (by dsimp only; rw [zero_comp]; exact h0))
  have hμ : A₁.natTrailingDegree = A.rootMultiplicity ρ :=
    rootMultiplicity_eq_natTrailingDegree.symm
  have hν : b₁.natTrailingDegree = b.rootMultiplicity ρ :=
    rootMultiplicity_eq_natTrailingDegree.symm
  have hμpos : 0 < A₁.natTrailingDegree := by
    rw [hμ]
    exact (rootMultiplicity_pos hA).mpr hρ
  have hode1 : ((g * u + M : ℕ) : K[X]) * A₁.derivative * b₁ - (g : K[X]) * A₁ * b₁.derivative =
      C c * A₁ ^ (u + 1) := by
    have h := congrArg (fun p : K[X] => p.comp (X + C ρ)) hode
    simp only [sub_comp, mul_comp, pow_comp, natCast_comp, C_comp, ← comp_X_add_C_derivative] at h
    exact h
  rw [← hμ, ← hν]
  by_cases hcan : (g * u + M) * A₁.natTrailingDegree = g * b₁.natTrailingDegree
  · have : g * (u * A₁.natTrailingDegree) < g * b₁.natTrailingDegree := by
      have hMm : 0 < M * A₁.natTrailingDegree := Nat.mul_pos hM hμpos
      nlinarith
    have hlt := Nat.lt_of_mul_lt_mul_left this
    omega
  · have hlow := ode_lowest_coeff A₁ b₁ (g * u + M) g (by omega)
    rw [hode1] at hlow
    have hnz : (C c * A₁ ^ (u + 1)).coeff (A₁.natTrailingDegree + b₁.natTrailingDegree - 1) ≠ 0 := by
      rw [hlow]
      have hne : ((g * u + M : ℕ) : K) * (A₁.natTrailingDegree : K) -
          (g : K) * (b₁.natTrailingDegree : K) ≠ 0 := by
        intro heq
        apply hcan
        have heq' : (((g * u + M) * A₁.natTrailingDegree : ℕ) : K) =
            ((g * b₁.natTrailingDegree : ℕ) : K) := by
          rw [Nat.cast_mul, Nat.cast_mul]
          exact sub_eq_zero.mp heq
        exact Nat.cast_injective heq'
      exact mul_ne_zero (mul_ne_zero hne (trailingCoeff_nonzero_iff_nonzero.mpr hA₁))
        (trailingCoeff_nonzero_iff_nonzero.mpr hb₁)
    have hord' : (C c * A₁ ^ (u + 1)).natTrailingDegree ≤
        A₁.natTrailingDegree + b₁.natTrailingDegree - 1 := by
      by_contra! hlt
      exact hnz (coeff_eq_zero_of_lt_natTrailingDegree hlt)
    rw [natTrailingDegree_mul (C_ne_zero.mpr hc) (pow_ne_zero _ hA₁),
      natTrailingDegree_C, zero_add,
      OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1.order_power
        A₁ hA₁ (u + 1)] at hord'
    have hmul : (u + 1) * A₁.natTrailingDegree = u * A₁.natTrailingDegree + A₁.natTrailingDegree := by
      ring
    omega

/-- Factor A^u out of b and reduce the boundary ODE to M * A' * bt - g * A * bt' = C c * A. -/
lemma ode_factor_and_reduce [IsAlgClosed K] {A b : K[X]} {g u M : ℕ} {c : K}
    (hA : A ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hg : 0 < g) (hM : 0 < M)
    (hode : ((g * u + M : ℕ) : K[X]) * A.derivative * b - (g : K[X]) * A * b.derivative =
      C c * A ^ (u + 1)) :
    ∃ bt : K[X], bt ≠ 0 ∧ b = A ^ u * bt ∧
      (M : K[X]) * A.derivative * bt - (g : K[X]) * A * bt.derivative = C c * A ∧
      (∀ ρ : K, bt.rootMultiplicity ρ ≤ 1) ∧
      (∀ ρ : K, A.IsRoot ρ → bt.rootMultiplicity ρ = 1 ∧ M * A.rootMultiplicity ρ ≠ g) := by
  classical
  have hrm_pow : ∀ (n : ℕ) (ρ : K), (A ^ n).rootMultiplicity ρ = n * A.rootMultiplicity ρ := by
    intro n ρ
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hA) hA), ih]
      ring
  have hdvd : A ^ u ∣ b := by
    have hAu : A ^ u ≠ 0 := pow_ne_zero u hA
    have hsA : Splits (A ^ u) := IsAlgClosed.splits _
    rw [hsA.eq_prod_roots]
    have hdvd_prod : ((A ^ u).roots.map fun ρ => X - C ρ).prod ∣ b := by
      have hsb : Splits b := IsAlgClosed.splits b
      rw [hsb.eq_prod_roots]
      apply dvd_mul_of_dvd_right
      apply Multiset.prod_dvd_prod_of_le
      apply Multiset.map_le_map
      rw [Multiset.le_iff_count]
      intro ρ
      rw [count_roots, count_roots, hrm_pow u ρ]
      by_cases hρ : A.IsRoot ρ
      · have := ode_rootMultiplicity_ge hA hb hc hg hM hode ρ hρ
        omega
      · rw [rootMultiplicity_eq_zero hρ, mul_zero]
        exact Nat.zero_le _
    obtain ⟨q, hq⟩ := hdvd_prod
    refine ⟨C (A ^ u).leadingCoeff⁻¹ * q, ?_⟩
    have hinv : C (A ^ u).leadingCoeff * C (A ^ u).leadingCoeff⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hAu), map_one]
    linear_combination hq - ((A ^ u).roots.map fun ρ => X - C ρ).prod * q * hinv
  obtain ⟨bt, hbteq⟩ := hdvd
  have hbt0 : bt ≠ 0 := right_ne_zero_of_mul (hbteq ▸ hb)
  have hode2 : (M : K[X]) * A.derivative * bt - (g : K[X]) * A * bt.derivative = C c * A := by
    apply mul_left_cancel₀ (pow_ne_zero u hA)
    have hderiv : b.derivative = (u : K[X]) * A ^ (u - 1) * A.derivative * bt + A ^ u * bt.derivative := by
      rw [hbteq, derivative_mul, derivative_pow, C_eq_natCast]
    have hAu1 : A * A ^ (u - 1) = A ^ u ∨ u = 0 := by
      cases u with
      | zero => exact .inr rfl
      | succ u => left; simp [pow_succ']
    have hlhs : A ^ u * ((M : K[X]) * A.derivative * bt - (g : K[X]) * A * bt.derivative) =
        ((g * u + M : ℕ) : K[X]) * A.derivative * b - (g : K[X]) * A * b.derivative := by
      rw [hderiv, hbteq]
      push_cast
      rcases hAu1 with h1 | rfl
      · linear_combination (g : K[X]) * (u : K[X]) * A.derivative * bt * h1
      · simp
    rw [hlhs, hode, pow_succ']
    ring
  have hmult_root : ∀ ρ : K, A.IsRoot ρ → bt.rootMultiplicity ρ = 1 ∧ M * A.rootMultiplicity ρ ≠ g := by
    intro ρ hρ
    have hge := ode_rootMultiplicity_ge hA hb hc hg hM hode ρ hρ
    rw [hbteq, rootMultiplicity_mul (hbteq ▸ hb), hrm_pow u ρ] at hge
    have hge1 : 1 ≤ bt.rootMultiplicity ρ := by omega
    let A₁ := A.comp (X + C ρ)
    let b₁ := bt.comp (X + C ρ)
    have hA₁ : A₁ ≠ 0 := fun h0 => hA (comp_X_add_C_injective ρ (by dsimp only; rw [zero_comp]; exact h0))
    have hb₁ : b₁ ≠ 0 := fun h0 => hbt0 (comp_X_add_C_injective ρ (by dsimp only; rw [zero_comp]; exact h0))
    have hμ : A₁.natTrailingDegree = A.rootMultiplicity ρ :=
      rootMultiplicity_eq_natTrailingDegree.symm
    have hν : b₁.natTrailingDegree = bt.rootMultiplicity ρ :=
      rootMultiplicity_eq_natTrailingDegree.symm
    have hode1 : (M : K[X]) * A₁.derivative * b₁ - (g : K[X]) * A₁ * b₁.derivative = C c * A₁ := by
      have h := congrArg (fun p : K[X] => p.comp (X + C ρ)) hode2
      simp only [sub_comp, mul_comp, natCast_comp, C_comp, ← comp_X_add_C_derivative] at h
      exact h
    have hμpos : 0 < A₁.natTrailingDegree := hμ ▸ (rootMultiplicity_pos hA).mpr hρ
    have hν1 : b₁.natTrailingDegree = 1 := by
      by_contra hne
      have hge2 : 2 ≤ b₁.natTrailingDegree := by omega
      have hzero : (C c * A₁).coeff A₁.natTrailingDegree = 0 := by
        rw [← hode1, show (M : K[X]) * A₁.derivative * b₁ - (g : K[X]) * A₁ * b₁.derivative =
          C (M : K) * (A₁.derivative * b₁) - C (g : K) * (A₁ * b₁.derivative) by simp [mul_assoc]]
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul, coeff_mul]
        have hz1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal A₁.natTrailingDegree,
            A₁.derivative.coeff x.1 * b₁.coeff x.2 = 0 := by
          apply Finset.sum_eq_zero
          rintro ⟨i, j⟩ hij
          have hsum : i + j = A₁.natTrailingDegree :=
            Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          by_cases hj : j < b₁.natTrailingDegree
          · rw [coeff_eq_zero_of_lt_natTrailingDegree hj, mul_zero]
          · rw [coeff_derivative, coeff_eq_zero_of_lt_natTrailingDegree (by omega), zero_mul, zero_mul]
        have hz2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal A₁.natTrailingDegree,
            A₁.coeff x.1 * b₁.derivative.coeff x.2 = 0 := by
          apply Finset.sum_eq_zero
          rintro ⟨i, j⟩ hij
          have hsum : i + j = A₁.natTrailingDegree :=
            Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          by_cases hi : i < A₁.natTrailingDegree
          · rw [coeff_eq_zero_of_lt_natTrailingDegree hi, zero_mul]
          · rw [coeff_derivative, coeff_eq_zero_of_lt_natTrailingDegree (p := b₁) (by omega),
              zero_mul, mul_zero]
        rw [hz1, hz2]; ring
      rw [coeff_C_mul] at hzero
      exact mul_ne_zero hc (trailingCoeff_nonzero_iff_nonzero.mpr hA₁) hzero
    refine ⟨hν ▸ hν1, ?_⟩
    intro heq
    have hlow := ode_lowest_coeff A₁ b₁ M g (by omega)
    rw [hode1, hν1, Nat.add_sub_cancel, coeff_C_mul, Nat.cast_one] at hlow
    have hzero : ((M : K) * A₁.natTrailingDegree - (g : K) * 1) = 0 := by
      have : ((M * A₁.natTrailingDegree : ℕ) : K) = (g : K) := by
        rw [hμ, heq]
      push_cast at this
      linear_combination this
    rw [hzero, zero_mul, zero_mul] at hlow
    exact mul_ne_zero hc (trailingCoeff_nonzero_iff_nonzero.mpr hA₁) hlow
  have hsq : ∀ ρ : K, bt.rootMultiplicity ρ ≤ 1 := by
    intro ρ
    by_cases hρ : A.IsRoot ρ
    · exact (hmult_root ρ hρ).1.le
    · by_contra! hgt
      have h0 : bt.eval ρ = 0 := by
        exact (rootMultiplicity_pos hbt0).mp (by omega)
      have hd0 : bt.derivative.eval ρ = 0 := by
        have hdvd2 : (X - C ρ) ^ 2 ∣ bt :=
          (pow_dvd_pow (X - C ρ) hgt).trans (pow_rootMultiplicity_dvd bt ρ)
        obtain ⟨q, hq⟩ := hdvd2
        rw [hq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
        simp
      have hev := congrArg (eval ρ) hode2
      simp only [eval_sub, eval_mul, eval_natCast, eval_C, h0, hd0, mul_zero, sub_self] at hev
      exact mul_ne_zero hc (by simpa [IsRoot] using hρ) hev.symm
  exact ⟨bt, hbt0, hbteq, hode2, hsq, hmult_root⟩

/-- Degree dichotomy for M * A' * bt - g * A * bt' = C c * A. -/
lemma ode_degree_dichotomy {A bt : K[X]} {M g : ℕ} {c : K}
    (hA : A ≠ 0) (hbt : bt ≠ 0) (hc : c ≠ 0)
    (hode : (M : K[X]) * A.derivative * bt - (g : K[X]) * A * bt.derivative = C c * A) :
    bt.natDegree = 1 ∨ M * A.natDegree = g * bt.natDegree := by
  by_cases hcan : M * A.natDegree = g * bt.natDegree
  · exact .inr hcan
  · left
    have hne0 : 0 < A.natDegree + bt.natDegree := by
      by_contra! h0
      have hA0 : A.natDegree = 0 := by omega
      have hb0 : bt.natDegree = 0 := by omega
      rw [hA0, hb0, mul_zero, mul_zero] at hcan
      exact hcan rfl
    have hcoeff : ((M : K[X]) * A.derivative * bt - (g : K[X]) * A * bt.derivative).coeff
        (A.natDegree + bt.natDegree - 1) =
        ((M : K) * A.natDegree - (g : K) * bt.natDegree) * A.leadingCoeff * bt.leadingCoeff := by
      have ht1 : (A.derivative * bt).coeff (A.natDegree + bt.natDegree - 1) =
          (A.natDegree : K) * A.leadingCoeff * bt.leadingCoeff := by
        by_cases hAd : A.natDegree = 0
        · rw [eq_C_of_natDegree_eq_zero hAd, derivative_C, zero_mul, coeff_zero, natDegree_C]
          simp
        · have h1 : (A.derivative).natDegree ≤ A.natDegree - 1 := natDegree_derivative_le A
          have h2 : A.natDegree - 1 + bt.natDegree = A.natDegree + bt.natDegree - 1 := by omega
          rw [← h2, coeff_mul_add_eq_of_natDegree_le h1 (le_refl _), coeff_derivative,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero hAd), coeff_natDegree, coeff_natDegree,
            ← Nat.cast_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hAd)]
          ring
      have ht2 : (A * bt.derivative).coeff (A.natDegree + bt.natDegree - 1) =
          (bt.natDegree : K) * A.leadingCoeff * bt.leadingCoeff := by
        by_cases hbd : bt.natDegree = 0
        · rw [eq_C_of_natDegree_eq_zero hbd, derivative_C, mul_zero, coeff_zero, natDegree_C]
          simp
        · have h1 : (bt.derivative).natDegree ≤ bt.natDegree - 1 := natDegree_derivative_le bt
          have h2 : A.natDegree + (bt.natDegree - 1) = A.natDegree + bt.natDegree - 1 := by omega
          rw [← h2, coeff_mul_add_eq_of_natDegree_le (le_refl _) h1, coeff_derivative,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero hbd), coeff_natDegree, coeff_natDegree,
            ← Nat.cast_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hbd)]
          ring
      rw [show (M : K[X]) * A.derivative * bt - (g : K[X]) * A * bt.derivative =
        C (M : K) * (A.derivative * bt) - C (g : K) * (A * bt.derivative) by simp [mul_assoc]]
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, ht1, ht2]
      ring
    have hnz : (C c * A).coeff (A.natDegree + bt.natDegree - 1) ≠ 0 := by
      rw [← hode, hcoeff]
      have hcoef0 : (M : K) * A.natDegree - (g : K) * bt.natDegree ≠ 0 := by
        intro heq
        apply hcan
        have : ((M * A.natDegree : ℕ) : K) = ((g * bt.natDegree : ℕ) : K) := by
          rw [Nat.cast_mul, Nat.cast_mul]
          exact sub_eq_zero.mp heq
        exact Nat.cast_injective this
      exact mul_ne_zero (mul_ne_zero hcoef0 (leadingCoeff_ne_zero.mpr hA))
        (leadingCoeff_ne_zero.mpr hbt)
    have hle1 : A.natDegree + bt.natDegree - 1 ≤ A.natDegree := by
      have := le_natDegree_of_ne_zero hnz
      rwa [natDegree_C_mul hc] at this
    have hle2 : A.natDegree ≤ A.natDegree + bt.natDegree - 1 := by
      have hdeg_lhs : ((M : K[X]) * A.derivative * bt - (g : K[X]) * A * bt.derivative).natDegree ≤
          A.natDegree + bt.natDegree - 1 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · by_cases hAd : A.natDegree = 0
          · rw [eq_C_of_natDegree_eq_zero hAd, derivative_C, mul_zero, zero_mul, natDegree_zero]
            exact Nat.zero_le _
          · refine natDegree_mul_le.trans ?_
            have := (natDegree_mul_le (p := (M : K[X])) (q := A.derivative)).trans
              (Nat.add_le_add (natDegree_natCast M).le (natDegree_derivative_le A))
            omega
        · by_cases hbd : bt.natDegree = 0
          · rw [eq_C_of_natDegree_eq_zero hbd, derivative_C, mul_zero, natDegree_zero]
            exact Nat.zero_le _
          · refine natDegree_mul_le.trans ?_
            have := (natDegree_mul_le (p := (g : K[X])) (q := A)).trans
              (Nat.add_le_add (natDegree_natCast g).le (le_refl _))
            have := natDegree_derivative_le bt
            omega
      rw [hode, natDegree_C_mul hc] at hdeg_lhs
      exact hdeg_lhs
    omega

/-- When M = 1 and g = 1, A' * bt - A * bt' = C c * A forces A to have at most one root;
if 0 is a root of A, then A is a pure monomial. -/
lemma ode_g_one_monomial [IsAlgClosed K] {A bt : K[X]} {c : K}
    (hA : A ≠ 0) (hbt : bt ≠ 0) (hc : c ≠ 0)
    (hA0 : A.IsRoot 0) (hAroot : ∀ ρ : K, A.IsRoot ρ → bt.IsRoot ρ)
    (hode : A.derivative * bt - A * bt.derivative = C c * A) :
    A = C A.leadingCoeff * X ^ A.natDegree := by
  classical
  have h1 : ∀ b₁ : K[X], b₁ ≠ 0 → (∀ ρ : K, A.IsRoot ρ → b₁.IsRoot ρ) →
      A.derivative * b₁ - A * b₁.derivative = C c * A →
      b₁.natDegree ≠ A.natDegree →
      A = C A.leadingCoeff * X ^ A.natDegree := by
    intro b₁ hb₁ hroot1 hode1 hne
    have hd := ode_degree_dichotomy (M := 1) (g := 1) hA hb₁ hc (by simpa using hode1)
    have hdeg1 : b₁.natDegree = 1 := hd.resolve_right (by simpa [eq_comm] using hne)
    apply monomial_of_only_zero_root hA
    intro ρ hρ
    by_contra hρ0
    have h0b : b₁.IsRoot 0 := hroot1 0 hA0
    have hρb : b₁.IsRoot ρ := hroot1 ρ hρ
    have h2 : 2 ≤ b₁.roots.toFinset.card := by
      have hsub : ({0, ρ} : Finset K) ⊆ b₁.roots.toFinset := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Multiset.mem_toFinset, mem_roots hb₁]
        rcases hz with rfl | rfl <;> assumption
      exact (Finset.card_pair (Ne.symm hρ0)) ▸ Finset.card_le_card hsub
    have hcard := (Multiset.toFinset_card_le b₁.roots).trans (card_roots' b₁)
    omega
  by_cases hne : bt.natDegree ≠ A.natDegree
  · exact h1 bt hbt hAroot hode hne
  · push Not at hne
    let lam := bt.leadingCoeff / A.leadingCoeff
    let b₁ := bt - C lam * A
    have hode1 : A.derivative * b₁ - A * b₁.derivative = C c * A := by
      simp only [b₁, map_sub, derivative_mul, derivative_C, zero_mul, zero_add]
      linear_combination hode
    have hb₁0 : b₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, derivative_zero, mul_zero, sub_self] at hode1
      exact mul_ne_zero (C_ne_zero.mpr hc) hA hode1.symm
    have hroot1 : ∀ ρ : K, A.IsRoot ρ → b₁.IsRoot ρ := by
      intro ρ hρ
      simp only [b₁, IsRoot, eval_sub, eval_mul, eval_C, show A.eval ρ = 0 from hρ, mul_zero,
        sub_zero]
      exact hAroot ρ hρ
    have hlt : b₁.natDegree < A.natDegree := by
      have hub : b₁.natDegree ≤ A.natDegree :=
        (natDegree_sub_le _ _).trans (max_le hne.le (natDegree_C_mul_le _ _))
      refine lt_of_le_of_ne hub ?_
      intro heq
      have hnz := leadingCoeff_ne_zero.mpr hb₁0
      apply hnz
      rw [leadingCoeff, heq, coeff_sub, coeff_C_mul, ← hne, coeff_natDegree, hne, coeff_natDegree]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hA)).symm
    exact h1 b₁ hb₁0 hroot1 hode1 hlt.ne

end LinearODE

section VerticalCascade

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

open OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1
  (aligned_powers top_bracket order_power order_scalar)

omit [CharZero K] [IsAlgClosed K] in
/-- Leibniz rules for the Poisson bracket B f = δ p * f' - p' * δ f. -/
lemma vbracket_add (p f g : K[X][X]) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    δ p * (f + g).derivative - p.derivative * δ (f + g) =
      (δ p * f.derivative - p.derivative * δ f) +
      (δ p * g.derivative - p.derivative * δ g) := by
  intro δ; simp only [map_add]; ring

omit [CharZero K] [IsAlgClosed K] in
lemma vbracket_sub (p f g : K[X][X]) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    δ p * (f - g).derivative - p.derivative * δ (f - g) =
      (δ p * f.derivative - p.derivative * δ f) -
      (δ p * g.derivative - p.derivative * δ g) := by
  intro δ; simp only [map_sub]; ring

omit [CharZero K] [IsAlgClosed K] in
lemma vbracket_mul (p f g : K[X][X]) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    δ p * (f * g).derivative - p.derivative * δ (f * g) =
      (δ p * f.derivative - p.derivative * δ f) * g +
      f * (δ p * g.derivative - p.derivative * δ g) := by
  intro δ
  simp only [derivative_mul, Derivation.leibniz, smul_eq_mul]
  ring

omit [CharZero K] [IsAlgClosed K] in
lemma vbracket_C_C_mul (p f : K[X][X]) (c : K) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    δ p * (C (C c) * f).derivative - p.derivative * δ (C (C c) * f) =
      C (C c) * (δ p * f.derivative - p.derivative * δ f) := by
  intro δ
  have dc : δ (C (C c)) = 0 := by
    ext i : 1
    change ((C (C c) : K[X][X]).coeff i).derivative = _
    simp only [coeff_C, coeff_zero]
    split <;> simp
  simp only [derivative_mul, derivative_C, Derivation.leibniz, dc, smul_eq_mul]
  ring

omit [CharZero K] [IsAlgClosed K] in
lemma vbracket_pow (p f : K[X][X]) (n : ℕ) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    δ p * (f ^ n).derivative - p.derivative * δ (f ^ n) =
      (n : K[X][X]) * f ^ (n - 1) * (δ p * f.derivative - p.derivative * δ f) := by
  intro δ
  have dp : δ (f ^ n) = (n : K[X][X]) * f ^ (n - 1) * δ f := by
    simpa only [nsmul_eq_mul, smul_eq_mul, mul_assoc] using δ.leibniz_pow f n
  rw [derivative_pow, C_eq_natCast, dp]
  ring

/-- Strong induction step for the vertical-edge Frobenius-remainder cascade. -/
lemma vertical_cascade_ind (p q : K[X][X]) (r s t : ℕ)
    (hr : 1 < r) (_hs : 1 < s) (ht : 0 < t)
    (hp : p.natDegree = r * t) (_hq : q.natDegree = s * t) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    let B := fun f : K[X][X] => δ p * f.derivative - p.derivative * δ f
    ∀ (g F S : ℕ) (A : K[X]),
      0 < g → g ∣ t → 0 < F → g ∣ F → 2 ≤ S → A ≠ 0 →
      (∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧
        p.leadingCoeff = C α * A ^ (r * (t / g)) ∧
        q.leadingCoeff = C β * A ^ (s * (t / g))) →
      (∀ M : ℕ, F < M → g ∣ M →
        ∃ (P : K[X][X]) (lam : K), lam ≠ 0 ∧ P.natDegree = M ∧
          P.leadingCoeff = C lam * A ^ (M / g) ∧
          (B P = 0 ∨ (B P).natDegree + S ≤ M + r * t)) →
      (∃ (h₀ : K[X][X]) (μ₀ : K), μ₀ ≠ 0 ∧ h₀.natDegree < F + S ∧
        (B h₀).natDegree = F + r * t ∧
        (B h₀).leadingCoeff = C μ₀ * A ^ ((F + r * t) / g)) →
      ∃ (g' : ℕ) (A' bt : K[X]) (α' β' C₀ : K),
        0 < g' ∧ g' ∣ t ∧ A' ≠ 0 ∧ bt ≠ 0 ∧ α' ≠ 0 ∧ β' ≠ 0 ∧ C₀ ≠ 0 ∧
        p.leadingCoeff = C α' * A' ^ (r * (t / g')) ∧
        q.leadingCoeff = C β' * A' ^ (s * (t / g')) ∧
        A'.derivative * bt - (g' : K[X]) * A' * bt.derivative = C C₀ * A' ∧
        (∀ ρ : K, bt.rootMultiplicity ρ ≤ 1) ∧
        (∀ ρ : K, A'.IsRoot ρ → bt.rootMultiplicity ρ = 1 ∧ A'.rootMultiplicity ρ ≠ g') := by
  intro δ B g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro F S A hg hgt hF hgF hS hA ⟨α, β, hα, hβ, hplc, hqlc⟩ hrep ⟨h₀, μ₀, hμ₀, hh₀lt, hBh₀deg, hBh₀lc⟩
    classical
    -- Choose h minimizing h.natDegree among elements with the same B-leading term
    let good : ℕ → Prop := fun e => ∃ h : K[X][X], h.natDegree = e ∧
      h.natDegree < F + S ∧ (B h).natDegree = F + r * t ∧
      (B h).leadingCoeff = C μ₀ * A ^ ((F + r * t) / g)
    have hex : ∃ e, good e := ⟨h₀.natDegree, h₀, rfl, hh₀lt, hBh₀deg, hBh₀lc⟩
    set e := Nat.find hex
    obtain ⟨h, hhe, hhlt, hBhdeg, hBhlc⟩ := Nat.find_spec hex
    change h.natDegree = e at hhe
    have hmin : ∀ e' < e, ¬ good e' := fun e' he' => Nat.find_min hex he'
    have hBhnz : B h ≠ 0 := ne_zero_of_natDegree_gt (by rw [hBhdeg]; positivity)
    have hXBhdeg : (X * B h).natDegree = 1 + (F + r * t) := by
      rw [natDegree_X_mul hBhnz, hBhdeg]; omega
    have htop := top_bracket p h
    change (X * B h).natDegree ≤ p.natDegree + h.natDegree ∧
      (X * B h).coeff (p.natDegree + h.natDegree) = _ at htop
    obtain ⟨hbd, htop_eq⟩ := htop
    rw [hXBhdeg, hp, hhe] at hbd
    have hFle : F + 1 ≤ e := by omega
    have hepos : 0 < e := by omega
    have hhnz : h ≠ 0 := ne_zero_of_natDegree_gt (by rw [hhe]; exact hepos)
    have hpnz : p ≠ 0 := ne_zero_of_natDegree_gt (hp ▸ Nat.mul_pos (by omega) ht)
    rcases hFle.eq_or_lt with heq | hlt
    · -- Boundary case: e = F + 1
      let u := F / g
      have hFu : g * u = F := Nat.mul_div_cancel' hgF
      have heu : e = g * u + 1 := by omega
      have hNpos : 0 < r * (t / g) := Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd ht hgt) hg)
      have hrtg : r * t = g * (r * (t / g)) := by
        rw [mul_left_comm, Nat.mul_div_cancel' hgt]
      have hdiv_sum : (F + r * t) / g = u + r * (t / g) := by
        rw [← hFu, hrtg, ← mul_add, Nat.mul_div_right _ hg]
      have hdiff : (e : K[X]) * p.leadingCoeff.derivative * h.leadingCoeff -
          (r * t : K[X]) * p.leadingCoeff * h.leadingCoeff.derivative =
          C μ₀ * A ^ (u + r * (t / g)) := by
        have hidx : p.natDegree + h.natDegree = (X * B h).natDegree := by
          rw [hXBhdeg, hp, hhe]; omega
        rw [hidx, coeff_natDegree, leadingCoeff_mul, leadingCoeff_X, one_mul,
          hBhlc, hdiv_sum, hp, hhe, Nat.cast_mul] at htop_eq
        exact htop_eq.symm
      -- Cancel C α * N * A^(N-1)
      let N := r * (t / g)
      have hplc_d : p.leadingCoeff.derivative = C α * (N : K[X]) * A ^ (N - 1) * A.derivative := by
        rw [hplc, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, C_eq_natCast]
        ring
      have hAN : A ^ (N - 1) * A = A ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel hNpos]
      have hode_raw : ((g * u + 1 : ℕ) : K[X]) * A.derivative * h.leadingCoeff -
          (g : K[X]) * A * h.leadingCoeff.derivative =
          C (μ₀ / (α * (N : K))) * A ^ (u + 1) := by
        have hαN : α * (N : K) ≠ 0 := mul_ne_zero hα (Nat.cast_ne_zero.mpr hNpos.ne')
        apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hαN) (pow_ne_zero (N - 1) hA))
        have hrhs : C (α * (N : K)) * A ^ (N - 1) * (C (μ₀ / (α * (N : K))) * A ^ (u + 1)) =
            C μ₀ * A ^ (u + N) := by
          have hc1 : C (α * (N : K)) * C (μ₀ / (α * (N : K))) = C μ₀ := by
            rw [← map_mul, mul_div_cancel₀ _ hαN]
          have hp1 : A ^ (N - 1) * A ^ (u + 1) = A ^ (u + N) := by
            rw [← pow_add]; congr 1; omega
          calc C (α * (N : K)) * A ^ (N - 1) * (C (μ₀ / (α * (N : K))) * A ^ (u + 1))
              = (C (α * (N : K)) * C (μ₀ / (α * (N : K)))) * (A ^ (N - 1) * A ^ (u + 1)) := by ring
            _ = C μ₀ * A ^ (u + N) := by rw [hc1, hp1]
        have hrtgK : (r : K[X]) * (t : K[X]) = (g : K[X]) * (N : K[X]) := by
          exact_mod_cast hrtg
        rw [hrhs, ← hdiff, ← heu, hplc_d, hplc, hrtgK, map_mul, map_natCast]
        linear_combination -(g : K[X]) * C α * (N : K[X]) * h.leadingCoeff.derivative * hAN
      obtain ⟨bt, hbt0, _, hode2, hsq, hmr⟩ := ode_factor_and_reduce hA
        (leadingCoeff_ne_zero.mpr hhnz)
        (div_ne_zero hμ₀ (mul_ne_zero hα (Nat.cast_ne_zero.mpr hNpos.ne')))
        hg one_pos hode_raw
      exact ⟨g, A, bt, α, β, μ₀ / (α * (N : K)), hg, hgt, hA, hbt0, hα, hβ,
        div_ne_zero hμ₀ (mul_ne_zero hα (Nat.cast_ne_zero.mpr hNpos.ne')),
        hplc, hqlc, by simpa only [Nat.cast_one, one_mul] using hode2, hsq,
        fun ρ hρ => by simpa only [one_mul] using hmr ρ hρ⟩
    · -- Interior case: F + 1 < e
      have hlt_deg : (X * B h).natDegree < p.natDegree + h.natDegree := by
        rw [hXBhdeg, hp, hhe]; omega
      rw [coeff_eq_zero_of_natDegree_lt hlt_deg, hp, hhe, Nat.cast_mul] at htop_eq
      have hcross : (e : K[X]) * p.leadingCoeff.derivative * h.leadingCoeff =
          (r * t : K[X]) * p.leadingCoeff * h.leadingCoeff.derivative := by
        linear_combination -htop_eq
      obtain ⟨z, hz, hpow_rt⟩ := aligned_powers (n := r * t) (m := e)
        (leadingCoeff_ne_zero.mpr hpnz) (leadingCoeff_ne_zero.mpr hhnz)
        (Nat.mul_pos (by omega) ht) hepos (by simpa [Nat.cast_mul] using hcross)
      -- Reduce h.leadingCoeff^(r*t) = C z * p.leadingCoeff^e to h.leadingCoeff^g = C z' * A^e
      let N := r * (t / g)
      have hNpos : 0 < N := Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd ht hgt) hg)
      have hrtg : r * t = g * N := by
        dsimp only [N]; rw [mul_left_comm, Nat.mul_div_cancel' hgt]
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ N - C (z * α ^ e)) (by
        rw [degree_X_pow_sub_C hNpos]; exact_mod_cast hNpos.ne')
      have hwN : w ^ N = z * α ^ e := sub_eq_zero.mp (by simpa [IsRoot] using hw)
      have hw0 : w ≠ 0 := by
        rintro rfl
        rw [zero_pow hNpos.ne'] at hwN
        exact mul_ne_zero hz (pow_ne_zero e hα) hwN.symm
      have hpow_gN : (h.leadingCoeff ^ g) ^ N = (C w * A ^ e) ^ N := by
        rw [← pow_mul, ← hrtg, hpow_rt, hplc, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
          mul_pow, ← map_pow, hwN, ← pow_mul, ← pow_mul, mul_comm e N]
      obtain ⟨ζ, hζ, hpow_g⟩ := eq_C_mul_of_pow_eq hNpos
        (mul_ne_zero (C_ne_zero.mpr hw0) (pow_ne_zero e hA)) hpow_gN
      rw [← mul_assoc, ← map_mul] at hpow_g
      let z' := ζ * w
      have hz' : z' ≠ 0 := mul_ne_zero hζ hw0
      -- Show ¬ g ∣ e by minimality of e
      have hndvd : ¬ g ∣ e := by
        intro hdvd
        obtain ⟨P, lam, hlam, hPdeg, hPlc, hBP⟩ := hrep e (by omega) hdvd
        obtain ⟨w', hw'⟩ := IsAlgClosed.exists_root (X ^ g - C z') (by
          rw [degree_X_pow_sub_C hg]; exact_mod_cast hg.ne')
        have hw'g : w' ^ g = z' := sub_eq_zero.mp (by simpa [IsRoot] using hw')
        have hw'0 : w' ≠ 0 := by
          rintro rfl; rw [zero_pow hg.ne'] at hw'g; exact hz' hw'g.symm
        have hpow_g' : h.leadingCoeff ^ g = (C w' * A ^ (e / g)) ^ g := by
          rw [hpow_g, mul_pow, ← map_pow, hw'g, ← pow_mul, Nat.div_mul_cancel hdvd]
        obtain ⟨ζ', hζ', hhlc⟩ := eq_C_mul_of_pow_eq hg
          (mul_ne_zero (C_ne_zero.mpr hw'0) (pow_ne_zero _ hA)) hpow_g'
        rw [← mul_assoc, ← map_mul] at hhlc
        let csub := (ζ' * w') / lam
        let h_new := h - C (C csub) * P
        have hhnew_lt : h_new.natDegree < e := by
          have hub : h_new.natDegree ≤ e :=
            (natDegree_sub_le _ _).trans (max_le hhe.le ((natDegree_C_mul_le _ _).trans hPdeg.le))
          refine lt_of_le_of_ne hub ?_
          intro heq_e
          have hnz := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (heq_e.symm ▸ hepos))
          apply hnz
          rw [leadingCoeff, heq_e, coeff_sub, coeff_C_mul, ← hhe, coeff_natDegree, hhe, ← hPdeg,
            coeff_natDegree, hhlc, hPlc, ← mul_assoc, ← map_mul,
            div_mul_cancel₀ _ hlam, sub_self]
        have hBhnew : B h_new = B h - C (C csub) * B P := by
          dsimp only [B, h_new]
          rw [vbracket_sub, vbracket_C_C_mul]
        have hBhnew_deg_lc : (B h_new).natDegree = F + r * t ∧
            (B h_new).leadingCoeff = C μ₀ * A ^ ((F + r * t) / g) := by
          rw [hBhnew]
          rcases hBP with hBP0 | hBPdeg
          · rw [hBP0, mul_zero, sub_zero]; exact ⟨hBhdeg, hBhlc⟩
          · have hltBP : (C (C csub) * B P).natDegree < (B h).natDegree := by
              have h1 := natDegree_C_mul_le (C csub) (B P)
              omega
            refine ⟨?_, ?_⟩
            · rw [natDegree_sub_eq_left_of_natDegree_lt hltBP, hBhdeg]
            · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hltBP), hBhlc]
        exact hmin h_new.natDegree hhnew_lt
          ⟨h_new, rfl, hhnew_lt.trans (hhe ▸ hhlt), hBhnew_deg_lc.1, hBhnew_deg_lc.2⟩
      -- Extract A' and recurse on g' = gcd(g, e) < g
      let g' := Nat.gcd g e
      have hg'pos : 0 < g' := Nat.gcd_pos_of_pos_left e hg
      have hg'dvd : g' ∣ g := Nat.gcd_dvd_left g e
      have hg'lt : g' < g := lt_of_le_of_ne (Nat.le_of_dvd hg hg'dvd) (fun h =>
        hndvd (h ▸ Nat.gcd_dvd_right g e))
      let d' := g / g'
      have hd'ge2 : 2 ≤ d' := by
        have h1 : d' * g' = g := Nat.div_mul_cancel hg'dvd
        by_contra! hlt2
        have : d' = 1 := by
          have : 0 < d' := Nat.pos_of_mul_pos_right (h1 ▸ hg)
          omega
        rw [this, one_mul] at h1
        exact hg'lt.ne h1
      obtain ⟨A', cA, ch, hA'0, hcA, hch, hAA', hhA'⟩ :=
        pow_root_extract hA (leadingCoeff_ne_zero.mpr hhnz) hz' hg hepos hpow_g
      -- Check new parameters F', S', A'
      let S' := e - F
      have hS'ge2 : 2 ≤ S' := by omega
      have hS'ltS : S' < S := by omega
      let F' := F + (d' - 1) * e
      have hF'pos : 0 < F' := by omega
      have hg'F' : g' ∣ F' := dvd_add (hg'dvd.trans hgF) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right g e) _)
      have hFS' : F' + S' = d' * e := by
        dsimp only [F', S']
        have h1 : (d' - 1) * e + e = d' * e := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      have htdiv : t / g' = (t / g) * d' := by
        have h1 : g * (t / g) = t := Nat.mul_div_cancel' hgt
        have h2 : g' * d' = g := Nat.mul_div_cancel' hg'dvd
        apply Nat.eq_of_mul_eq_mul_left hg'pos
        rw [Nat.mul_div_cancel' (hg'dvd.trans hgt), ← mul_assoc, mul_comm g' (t / g),
          mul_assoc, h2, mul_comm, h1]
      have hApow (m : ℕ) : A ^ m = C (cA ^ m) * A' ^ (m * d') := by
        rw [hAA', mul_pow, ← map_pow, ← pow_mul, mul_comm d' m]
      have hplc' : p.leadingCoeff = C (α * cA ^ (r * (t / g))) * A' ^ (r * (t / g')) := by
        rw [hplc, hApow, ← mul_assoc, ← map_mul, htdiv, mul_assoc]
      have hqlc' : q.leadingCoeff = C (β * cA ^ (s * (t / g))) * A' ^ (s * (t / g')) := by
        rw [hqlc, hApow, ← mul_assoc, ← map_mul, htdiv, mul_assoc]
      -- Build new Γ'-representation
      have hrep' : ∀ M : ℕ, F' < M → g' ∣ M →
          ∃ (P : K[X][X]) (lam : K), lam ≠ 0 ∧ P.natDegree = M ∧
            P.leadingCoeff = C lam * A' ^ (M / g') ∧
            (B P = 0 ∨ (B P).natDegree + S' ≤ M + r * t) := by
        intro M hMF' hg'M
        have hcop_ed : Nat.Coprime (e / g') d' := (Nat.coprime_div_gcd_div_gcd hg'pos).symm
        have : NeZero d' := ⟨by omega⟩
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (e / g') d').mpr hcop_ed
        let kc : ℕ := (((M / g' : ℕ) : ZMod d') * ↑u⁻¹).val
        have hkc_lt : kc < d' := ZMod.val_lt _
        have hkc_mod : ((kc * (e / g') : ℕ) : ZMod d') = ((M / g' : ℕ) : ZMod d') := by
          simp only [kc, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc, ← hu, Units.inv_mul,
            mul_one]
        have hMge : kc * e ≤ M := by
          have : kc * e ≤ (d' - 1) * e := Nat.mul_le_mul_right e (by omega)
          omega
        let M0 := M - kc * e
        have hM0gt : F < M0 := by
          have : kc * e ≤ (d' - 1) * e := Nat.mul_le_mul_right e (by omega)
          omega
        have hgM0 : g ∣ M0 := by
          have h1 : d' ∣ M / g' - kc * (e / g') := by
            have hle_div : kc * (e / g') ≤ M / g' := by
              apply Nat.le_of_mul_le_mul_left _ hg'pos
              rw [Nat.mul_div_cancel' hg'M, mul_left_comm,
                Nat.mul_div_cancel' (Nat.gcd_dvd_right g e)]
              exact hMge
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle_div, hkc_mod, sub_self]
          have h2 : M0 = g' * (M / g' - kc * (e / g')) := by
            rw [Nat.mul_sub, Nat.mul_div_cancel' hg'M, mul_left_comm,
              Nat.mul_div_cancel' (Nat.gcd_dvd_right g e)]
          have h3 : g = g' * d' := (Nat.mul_div_cancel' hg'dvd).symm
          rw [h2, h3]
          exact Nat.mul_dvd_mul_left g' h1
        obtain ⟨P0, lam0, hlam0, hP0deg, hP0lc, hBP0⟩ := hrep M0 hM0gt hgM0
        have hP0nz : P0 ≠ 0 := ne_zero_of_natDegree_gt (show 0 < P0.natDegree by omega)
        let P := P0 * h ^ kc
        have hPdeg : P.natDegree = M := by
          rw [natDegree_mul hP0nz (pow_ne_zero kc hhnz), hP0deg, natDegree_pow, hhe]
          dsimp only [M0]; omega
        have hM0div : M0 / g' = (M0 / g) * d' := by
          apply Nat.eq_of_mul_eq_mul_left hg'pos
          rw [Nat.mul_div_cancel' (hg'dvd.trans hgM0), ← mul_assoc, mul_comm g' (M0 / g),
            mul_assoc, Nat.mul_div_cancel' hg'dvd, mul_comm, Nat.mul_div_cancel' hgM0]
        have hMdiv : M / g' = M0 / g' + kc * (e / g') := by
          apply Nat.eq_of_mul_eq_mul_left hg'pos
          rw [Nat.mul_div_cancel' hg'M, mul_add, Nat.mul_div_cancel' (hg'dvd.trans hgM0),
            mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right g e)]
          dsimp only [M0]; omega
        have hPlc : P.leadingCoeff = C (lam0 * cA ^ (M0 / g) * ch ^ kc) * A' ^ (M / g') := by
          rw [leadingCoeff_mul, leadingCoeff_pow, hP0lc, hhA', hApow, mul_pow, ← map_pow,
            ← pow_mul, mul_comm (e / g') kc, hMdiv, pow_add, hM0div]
          simp only [map_mul]
          ring
        have hBP : B P = 0 ∨ (B P).natDegree + S' ≤ M + r * t := by
          by_cases h0 : B P = 0
          · exact .inl h0
          · right
            have hBPeq : B P = B P0 * h ^ kc + P0 * ((kc : K[X][X]) * h ^ (kc - 1) * B h) := by
              dsimp only [B, P]
              rw [vbracket_mul, vbracket_pow]
            rw [hBPeq]
            have ht1 : (B P0 * h ^ kc).natDegree + S' ≤ M + r * t := by
              rcases hBP0 with hBP0_0 | hBP0_deg
              · rw [hBP0_0, zero_mul, natDegree_zero, zero_add]
                have : e ≤ (d' - 1) * e := Nat.le_mul_of_pos_left e (by omega)
                dsimp only [S', F'] at *; omega
              · have h1 := natDegree_mul_le (p := B P0) (q := h ^ kc)
                rw [natDegree_pow, hhe] at h1
                dsimp only [M0] at hBP0_deg
                omega
            have ht2 : (P0 * ((kc : K[X][X]) * h ^ (kc - 1) * B h)).natDegree + S' ≤ M + r * t := by
              by_cases hkc0 : kc = 0
              · rw [hkc0]; simp; omega
              · have h1 : (P0 * ((kc : K[X][X]) * h ^ (kc - 1) * B h)).natDegree ≤
                    P0.natDegree + ((kc - 1) * h.natDegree + (B h).natDegree) := by
                  refine natDegree_mul_le.trans (Nat.add_le_add_left ?_ _)
                  refine natDegree_mul_le.trans (Nat.add_le_add_right ?_ _)
                  refine natDegree_mul_le.trans ?_
                  rw [natDegree_pow]
                  have := (natDegree_natCast kc (R := K[X])).le
                  omega
                rw [hP0deg, hhe, hBhdeg] at h1
                have hkce : (kc - 1) * e + e = kc * e := by
                  rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hkc0)]
                dsimp only [M0, S'] at *
                omega
            have hadd := natDegree_add_le (B P0 * h ^ kc)
              (P0 * ((kc : K[X][X]) * h ^ (kc - 1) * B h))
            omega
        exact ⟨P, lam0 * cA ^ (M0 / g) * ch ^ kc,
          mul_ne_zero (mul_ne_zero hlam0 (pow_ne_zero _ hcA)) (pow_ne_zero _ hch),
          hPdeg, hPlc, hBP⟩
      -- Build new seed h₀' cancelling h^d' using old Γ-rep at M = d' * e
      have hde_gt : F < d' * e := by nlinarith
      have hde_dvd : g ∣ d' * e := by
        have h1 : d' * e = (g / g') * (g' * (e / g')) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right g e)]
        rw [h1, ← mul_assoc, Nat.div_mul_cancel hg'dvd]
        exact dvd_mul_right g _
      obtain ⟨P_c, lam_c, hlam_c, hPcdeg, hPclc, hBPc⟩ := hrep (d' * e) hde_gt hde_dvd
      have hde_div : d' * e / g = e / g' := by
        apply Nat.eq_of_mul_eq_mul_left hg
        rw [Nat.mul_div_cancel' hde_dvd]
        have h1 : g = d' * g' := (Nat.div_mul_cancel hg'dvd).symm
        rw [h1, mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right g e)]
      let c_can := ch ^ d' / (lam_c * cA ^ (e / g'))
      let h₀' := h ^ d' - C (C c_can) * P_c
      have hh₀'lt : h₀'.natDegree < F' + S' := by
        rw [hFS']
        have hub : h₀'.natDegree ≤ d' * e :=
          (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_pow, hhe])
            ((natDegree_C_mul_le _ _).trans hPcdeg.le))
        refine lt_of_le_of_ne hub ?_
        intro heq
        have hnz := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
          (by rw [heq]; exact Nat.mul_pos (by omega) hepos))
        apply hnz
        have hhd_deg : (h ^ d').natDegree = d' * e := by rw [natDegree_pow, hhe]
        rw [leadingCoeff, heq, coeff_sub, coeff_C_mul, ← hhd_deg, coeff_natDegree,
          hhd_deg, ← hPcdeg, coeff_natDegree, leadingCoeff_pow, hhA', mul_pow, ← map_pow,
          ← pow_mul, hPclc, hde_div, hApow]
        have hc_eq : C c_can * (C lam_c * C (cA ^ (e / g'))) = C (ch ^ d') := by
          rw [← map_mul, ← map_mul, div_mul_cancel₀ _ (mul_ne_zero hlam_c (pow_ne_zero _ hcA))]
        change C (ch ^ d') * A' ^ (e / g' * d') -
            C c_can * (C lam_c * (C (cA ^ (e / g')) * A' ^ (e / g' * d'))) = 0
        linear_combination -A' ^ (e / g' * d') * hc_eq
      have hBh_d' : B (h ^ d') = C (C (d' : K)) * (h ^ (d' - 1) * B h) := by
        dsimp only [B]
        rw [vbracket_pow]
        simp only [map_natCast]; ring
      have hBh_d'deg : (B (h ^ d')).natDegree = F' + r * t := by
        rw [hBh_d', natDegree_C_mul (C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))),
          natDegree_mul (pow_ne_zero _ hhnz) hBhnz, natDegree_pow, hhe, hBhdeg]
        dsimp only [F']; omega
      have hF'div : (F' + r * t) / g' = (d' - 1) * (e / g') + ((F + r * t) / g) * d' := by
        apply Nat.eq_of_mul_eq_mul_left hg'pos
        rw [Nat.mul_div_cancel' (dvd_add hg'F' (dvd_mul_of_dvd_right (hg'dvd.trans hgt) r)),
          mul_add, mul_left_comm g' (d' - 1), Nat.mul_div_cancel' (Nat.gcd_dvd_right g e),
          ← mul_assoc, mul_comm g' ((F + r * t) / g), mul_assoc, Nat.mul_div_cancel' hg'dvd,
          mul_comm _ g, Nat.mul_div_cancel' (dvd_add hgF (dvd_mul_of_dvd_right hgt r))]
        dsimp only [F']; omega
      have hBh_d'lc : (B (h ^ d')).leadingCoeff =
          C ((d' : K) * ch ^ (d' - 1) * μ₀ * cA ^ ((F + r * t) / g)) *
            A' ^ ((F' + r * t) / g') := by
        rw [hBh_d', leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_pow,
          hhA', hBhlc, hApow, mul_pow, ← map_pow, ← pow_mul, mul_comm (e / g') (d' - 1),
          hF'div, pow_add]
        simp only [map_mul]
        ring
      have hBh₀' : B h₀' = B (h ^ d') - C (C c_can) * B P_c := by
        dsimp only [B, h₀']
        rw [vbracket_sub, vbracket_C_C_mul]
      have hBh₀'_deg_lc : (B h₀').natDegree = F' + r * t ∧
          (B h₀').leadingCoeff =
            C ((d' : K) * ch ^ (d' - 1) * μ₀ * cA ^ ((F + r * t) / g)) *
              A' ^ ((F' + r * t) / g') := by
        rw [hBh₀']
        rcases hBPc with hBPc0 | hBPcdeg
        · rw [hBPc0, mul_zero, sub_zero]; exact ⟨hBh_d'deg, hBh_d'lc⟩
        · have hltBPc : (C (C c_can) * B P_c).natDegree < (B (h ^ d')).natDegree := by
            have h1 := natDegree_C_mul_le (C c_can) (B P_c)
            rw [hBh_d'deg]
            omega
          refine ⟨?_, ?_⟩
          · rw [natDegree_sub_eq_left_of_natDegree_lt hltBPc, hBh_d'deg]
          · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hltBPc), hBh_d'lc]
      exact ih g' hg'lt F' S' A' hg'pos (hg'dvd.trans hgt) hF'pos hg'F' hS'ge2 hA'0
        ⟨α * cA ^ (r * (t / g)), β * cA ^ (s * (t / g)),
          mul_ne_zero hα (pow_ne_zero _ hcA), mul_ne_zero hβ (pow_ne_zero _ hcA),
          hplc', hqlc'⟩
        hrep'
        ⟨h₀', (d' : K) * ch ^ (d' - 1) * μ₀ * cA ^ ((F + r * t) / g),
          mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
            (pow_ne_zero _ hch)) hμ₀) (pow_ne_zero _ hcA),
          hh₀'lt, hBh₀'_deg_lc.1, hBh₀'_deg_lc.2⟩

/-- Complete vertical-edge ODE and monomial-versus-multi-root split. -/
lemma vertical_edge_ode_split (p q : K[X][X]) (d c : K) (r s t T : ℕ)
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (ht : 0 < t) (htT : t < T)
    (hp : p.natDegree = r * t) (hq : q.natDegree = s * t)
    (hpT : p.leadingCoeff.natTrailingDegree = r * T)
    (_hqT : q.leadingCoeff.natTrailingDegree = s * T)
    (hc : c ≠ 0) (htop : q.leadingCoeff ^ r = C c * p.leadingCoeff ^ s)
    (hlt : (q ^ r - C (C c) * p ^ s).natDegree < r * s * t)
    (hd : d ≠ 0) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    δ p * q.derivative - p.derivative * δ q = C (C d) →
    (∃ cp cq : K, cp ≠ 0 ∧ cq ≠ 0 ∧
      p.leadingCoeff = C cp * X ^ (r * T) ∧ q.leadingCoeff = C cq * X ^ (s * T)) ∨
    (∃ (g : ℕ) (A bt : K[X]) (α β C₀ : K),
      2 ≤ g ∧ g ∣ t ∧ t ∣ g * T ∧ A ≠ 0 ∧ bt ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ C₀ ≠ 0 ∧
      A.natTrailingDegree < A.natDegree ∧
      A.natDegree = g * bt.natDegree ∧
      p.leadingCoeff = C α * A ^ (r * (t / g)) ∧
      q.leadingCoeff = C β * A ^ (s * (t / g)) ∧
      A.derivative * bt - (g : K[X]) * A * bt.derivative = C C₀ * A ∧
      (∀ ρ : K, bt.rootMultiplicity ρ ≤ 1) ∧
      (∀ ρ : K, A.IsRoot ρ → bt.rootMultiplicity ρ = 1 ∧ A.rootMultiplicity ρ ≠ g)) := by
  intro δ hj
  have hpnz : p ≠ 0 := ne_zero_of_natDegree_gt (hp ▸ Nat.mul_pos (by omega) ht)
  have hqnz : q ≠ 0 := ne_zero_of_natDegree_gt (hq ▸ Nat.mul_pos (by omega) ht)
  obtain ⟨a, α, β, ha0, hα, hβ, hplc, hqlc⟩ := coprime_root_extract
    (leadingCoeff_ne_zero.mpr hpnz) (leadingCoeff_ne_zero.mpr hqnz) hc
    (by omega) (by omega) hcop htop
  have hrs_gt : r + s < r * s := by
    have h1 : 2 ≤ (r - 1) * (s - 1) := by
      by_contra! hle
      have hr1 : 1 ≤ r - 1 := by omega
      have hs1 : 1 ≤ s - 1 := by omega
      have hr2 : r = 2 := by
        by_contra hne
        have : 2 * 1 ≤ (r - 1) * (s - 1) := Nat.mul_le_mul (by omega) hs1
        omega
      have hs2 : s = 2 := by
        by_contra hne
        have : 1 * 2 ≤ (r - 1) * (s - 1) := Nat.mul_le_mul hr1 (by omega)
        omega
      rw [hr2, hs2] at hcop
      exact absurd hcop (by decide)
    have h2 : (r - 1) * (s - 1) + r + s = r * s + 1 := by
      zify [show 1 ≤ r by omega, show 1 ≤ s by omega]; ring
    omega
  let F0 := (r * s - r - s) * t
  let S0 := (r + s) * t
  have hF0pos : 0 < F0 := Nat.mul_pos (by omega) ht
  have hS0ge2 : 2 ≤ S0 := by
    have h1 : 4 ≤ r + s := by omega
    have h2 : 4 * 1 ≤ (r + s) * t := Nat.mul_le_mul h1 ht
    dsimp only [S0]; omega
  have hFS0 : F0 + S0 = r * s * t := by
    dsimp only [F0, S0]
    rw [← Nat.add_mul]
    congr 1; omega
  have hrep0 : ∀ M : ℕ, F0 < M → t ∣ M →
      ∃ (P : K[X][X]) (lam : K), lam ≠ 0 ∧ P.natDegree = M ∧
        P.leadingCoeff = C lam * a ^ (M / t) ∧
        (δ p * P.derivative - p.derivative * δ P = 0 ∨
          (δ p * P.derivative - p.derivative * δ P).natDegree + S0 ≤ M + r * t) := by
    intro M hMF0 htM
    have hMdiv : r * s < M / t + r + s := by
      have : F0 < (M / t) * t := by rwa [Nat.div_mul_cancel htM]
      have hlt' := Nat.lt_of_mul_lt_mul_right this
      omega
    obtain ⟨u0, v0, huv0⟩ := frobenius_semigroup (by omega) (by omega) hcop hMdiv
    let P := p ^ u0 * q ^ v0
    have hPdeg : P.natDegree = M := by
      rw [natDegree_mul (pow_ne_zero u0 hpnz) (pow_ne_zero v0 hqnz),
        natDegree_pow, natDegree_pow, hp, hq]
      have h1 : u0 * (r * t) + v0 * (s * t) = (u0 * r + v0 * s) * t := by ring
      rw [h1, ← huv0, Nat.div_mul_cancel htM]
    have hPlc : P.leadingCoeff = C (α ^ u0 * β ^ v0) * a ^ (M / t) := by
      rw [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_pow, hplc, hqlc, mul_pow, mul_pow,
        ← map_pow, ← map_pow, ← pow_mul, ← pow_mul, huv0, pow_add]
      simp only [map_mul]
      ring
    have hBP : δ p * P.derivative - p.derivative * δ P =
        C (C ((v0 : K) * d)) * (p ^ u0 * q ^ (v0 - 1)) := by
      dsimp only [P]
      rw [vbracket_mul, vbracket_pow, vbracket_pow, hj]
      have hpp : δ p * p.derivative - p.derivative * δ p = 0 := by ring
      rw [hpp, mul_zero, zero_mul, zero_add]
      simp only [map_mul, map_natCast]; ring
    refine ⟨P, α ^ u0 * β ^ v0, mul_ne_zero (pow_ne_zero u0 hα) (pow_ne_zero v0 hβ),
      hPdeg, hPlc, ?_⟩
    by_cases hv0 : v0 = 0
    · left; rw [hBP, hv0]; simp
    · right
      rw [hBP, natDegree_C_mul (C_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hv0) hd)),
        natDegree_mul (pow_ne_zero u0 hpnz) (pow_ne_zero _ hqnz),
        natDegree_pow, natDegree_pow, hp, hq]
      have hM1 : M = u0 * (r * t) + v0 * (s * t) := by
        rw [show u0 * (r * t) + v0 * (s * t) = (u0 * r + v0 * s) * t by ring,
          ← huv0, Nat.div_mul_cancel htM]
      have hv1 : (v0 - 1) * (s * t) + s * t = v0 * (s * t) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)]
      dsimp only [S0]; nlinarith
  have hseed0 : ∃ (h₀ : K[X][X]) (μ₀ : K), μ₀ ≠ 0 ∧ h₀.natDegree < F0 + S0 ∧
      (δ p * h₀.derivative - p.derivative * δ h₀).natDegree = F0 + r * t ∧
      (δ p * h₀.derivative - p.derivative * δ h₀).leadingCoeff =
        C μ₀ * a ^ ((F0 + r * t) / t) := by
    let h₀ := q ^ r - C (C c) * p ^ s
    have hBh₀ : δ p * h₀.derivative - p.derivative * δ h₀ =
        C (C ((r : K) * d)) * q ^ (r - 1) := by
      dsimp only [h₀]
      rw [vbracket_sub, vbracket_C_C_mul, vbracket_pow, vbracket_pow, hj]
      have hpp : δ p * p.derivative - p.derivative * δ p = 0 := by ring
      rw [hpp, mul_zero, mul_zero, sub_zero]
      simp only [map_mul, map_natCast]; ring
    have hFrt : F0 + r * t = (r - 1) * (s * t) := by
      dsimp only [F0]
      have h1 : (r - 1) * s = r * s - s := by
        rw [Nat.sub_mul, one_mul]
      rw [← mul_assoc, h1, ← Nat.add_mul]
      congr 1; omega
    have hFrt_div : (F0 + r * t) / t = (r - 1) * s := by
      rw [hFrt, ← mul_assoc, Nat.mul_div_cancel _ ht]
    refine ⟨h₀, (r : K) * d * β ^ (r - 1),
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hd) (pow_ne_zero _ hβ),
      hFS0.symm ▸ hlt, ?_, ?_⟩
    · rw [hBh₀, natDegree_C_mul (C_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hd)),
        natDegree_pow, hq, hFrt]
    · rw [hBh₀, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, hqlc, mul_pow, ← map_pow,
        ← pow_mul, hFrt_div, mul_comm s (r - 1)]
      simp only [map_mul]; ring
  obtain ⟨g, A, bt, α', β', C₀, hg, hgt, hA0, hbt0, hα', hβ', hC₀, hplc', hqlc', hode, hsq, hmr⟩ :=
    vertical_cascade_ind p q r s t hr hs ht hp hq t F0 S0 a ht (dvd_refl t) hF0pos
      (dvd_mul_left t _) hS0ge2 ha0
      ⟨α, β, hα, hβ, by simpa [Nat.div_self ht] using hplc, by simpa [Nat.div_self ht] using hqlc⟩
      hrep0 hseed0
  -- Compute A.natTrailingDegree from p.leadingCoeff.natTrailingDegree = r * T
  have hAT : r * T = r * (t / g) * A.natTrailingDegree := by
    have := congrArg natTrailingDegree hplc'
    rw [hpT, order_scalar (pow_ne_zero _ hA0) hα', order_power A hA0] at this
    exact this
  have hAT' : T = (t / g) * A.natTrailingDegree :=
    Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) (by rw [hAT, mul_assoc])
  have htgT : t ∣ g * T := by
    refine ⟨A.natTrailingDegree, ?_⟩
    rw [hAT', ← mul_assoc, Nat.mul_div_cancel' hgt]
  have hAord_gt : g < A.natTrailingDegree := by
    apply Nat.lt_of_mul_lt_mul_left (a := t / g)
    rw [← hAT', Nat.div_mul_cancel hgt]
    exact htT
  have hA0root : A.IsRoot 0 := by
    rw [← rootMultiplicity_pos hA0, rootMultiplicity_eq_natTrailingDegree']
    omega
  have hAmono_imp : A = C A.leadingCoeff * X ^ A.natDegree →
      ∃ cp cq : K, cp ≠ 0 ∧ cq ≠ 0 ∧
        p.leadingCoeff = C cp * X ^ (r * T) ∧ q.leadingCoeff = C cq * X ^ (s * T) := by
    intro hAm
    set lcA := A.leadingCoeff
    have hAdeg_eq : A.natDegree = A.natTrailingDegree := by
      have := congrArg natTrailingDegree hAm
      rw [order_scalar (pow_ne_zero _ X_ne_zero) (leadingCoeff_ne_zero.mpr hA0),
        order_power X X_ne_zero, natTrailingDegree_X, mul_one] at this
      exact this.symm
    refine ⟨α' * lcA ^ (r * (t / g)), β' * lcA ^ (s * (t / g)),
      mul_ne_zero hα' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hA0)),
      mul_ne_zero hβ' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hA0)), ?_, ?_⟩
    · rw [hplc', hAm, mul_pow, ← map_pow, ← pow_mul, hAdeg_eq, ← mul_assoc (C α'), ← map_mul,
        mul_comm A.natTrailingDegree, ← hAT]
    · rw [hqlc', hAm, mul_pow, ← map_pow, ← pow_mul, hAdeg_eq, ← mul_assoc (C β'), ← map_mul]
      congr 2; rw [hAT']; ring
  by_cases hAeq : A.natTrailingDegree = A.natDegree
  · left
    apply hAmono_imp
    ext i
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hi : i = A.natDegree
    · subst hi; simp [coeff_natDegree]
    · rw [if_neg hi, mul_zero]
      by_cases hlt : i < A.natDegree
      · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · have hAlt : A.natTrailingDegree < A.natDegree :=
      lt_of_le_of_ne (natTrailingDegree_le_natDegree A) hAeq
    by_cases hg1 : g = 1
    · left
      subst hg1
      apply hAmono_imp
      exact ode_g_one_monomial hA0 hbt0 hC₀ hA0root
        (fun ρ hρ => (rootMultiplicity_pos hbt0).mp (by rw [(hmr ρ hρ).1]; omega))
        (by simpa using hode)
    · have hg2 : 2 ≤ g := by omega
      have hdich := ode_degree_dichotomy (M := 1) (g := g) hA0 hbt0 hC₀ (by simpa using hode)
      rcases hdich with hb1 | hdeg_eq
      · left
        classical
        apply hAmono_imp
        apply monomial_of_only_zero_root hA0
        intro ρ hρ
        by_contra hρ0
        have h0b : bt.IsRoot 0 := (rootMultiplicity_pos hbt0).mp (by rw [(hmr 0 hA0root).1]; omega)
        have hρb : bt.IsRoot ρ := (rootMultiplicity_pos hbt0).mp (by rw [(hmr ρ hρ).1]; omega)
        have h2 : 2 ≤ bt.roots.toFinset.card := by
          have hsub : ({0, ρ} : Finset K) ⊆ bt.roots.toFinset := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [Multiset.mem_toFinset, mem_roots hbt0]
            rcases hz with rfl | rfl <;> assumption
          exact (Finset.card_pair (Ne.symm hρ0)) ▸ Finset.card_le_card hsub
        have hcard := (Multiset.toFinset_card_le bt.roots).trans (card_roots' bt)
        omega
      · right
        exact ⟨g, A, bt, α', β', C₀, hg2, hgt, htgT, hA0, hbt0, hα', hβ', hC₀, hAlt,
          by simpa using hdeg_eq, hplc', hqlc', hode, hsq, hmr⟩

end VerticalCascade

section CrossingCascade

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

open OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1
  (aligned_powers order_power order_scalar)

omit [CharZero K] [IsAlgClosed K] in
lemma lcoeff_C_mul (c : K[X]) (F : LaurentPolynomial (K[X])) (n : ℤ) :
    (LaurentPolynomial.C c * F).coeff n = c * F.coeff n := by
  rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]

omit [CharZero K] [IsAlgClosed K] in
lemma lcoeff_T_mul (m : ℤ) (F : LaurentPolynomial (K[X])) (n : ℤ) :
    (LaurentPolynomial.T m * F).coeff n = F.coeff (n - m) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

omit [CharZero K] [IsAlgClosed K] in
lemma lcoeff_mul_le {F G : LaurentPolynomial (K[X])} {N₁ N₂ : ℤ}
    (hF : ∀ n : ℤ, N₁ < n → F.coeff n = 0)
    (hG : ∀ n : ℤ, N₂ < n → G.coeff n = 0) :
    (∀ n : ℤ, N₁ + N₂ < n → (F * G).coeff n = 0) ∧
    (F * G).coeff (N₁ + N₂) = F.coeff N₁ * G.coeff N₂ := by
  constructor
  · intro n hn
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro k hk
    have hkle : k ≤ N₁ := by
      by_contra! hgt
      exact Finsupp.mem_support_iff.mp hk (hF k hgt)
    rw [hG (-k + n) (by omega), mul_zero]
  · rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    by_cases hmem : N₁ ∈ F.coeff.support
    · rw [Finset.sum_eq_single N₁]
      · simp
      · intro k hk hne
        have hkle : k ≤ N₁ := by
          by_contra! hgt
          exact Finsupp.mem_support_iff.mp hk (hF k hgt)
        rw [hG (-k + (N₁ + N₂)) (by omega), mul_zero]
      · intro hnot; exact (hnot hmem).elim
    · have h0 : F.coeff N₁ = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, zero_mul]
      apply Finset.sum_eq_zero
      intro k hk
      have hkle : k ≤ N₁ := by
        by_contra! hgt
        exact Finsupp.mem_support_iff.mp hk (hF k hgt)
      have hkne : k ≠ N₁ := fun heq => hmem (heq ▸ hk)
      rw [hG (-k + (N₁ + N₂)) (by omega), mul_zero]

omit [CharZero K] [IsAlgClosed K] in
lemma lcoeff_pow {F : LaurentPolynomial (K[X])} {N : ℤ}
    (hF : ∀ n : ℤ, N < n → F.coeff n = 0) (k : ℕ) :
    (∀ n : ℤ, (k : ℤ) * N < n → (F ^ k).coeff n = 0) ∧
    (F ^ k).coeff ((k : ℤ) * N) = (F.coeff N) ^ k := by
  induction k with
  | zero =>
    constructor
    · intro n hn
      rw [pow_zero, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
      simp only [Nat.cast_zero, zero_mul] at hn
      rw [if_neg (by omega)]
    · rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul, ← LaurentPolynomial.T_zero,
        LaurentPolynomial.T_apply, if_pos rfl]
  | succ k ih =>
    have hmul := lcoeff_mul_le ih.1 hF
    have hcast : ((k + 1 : ℕ) : ℤ) * N = (k : ℤ) * N + N := by push_cast; ring
    rw [pow_succ, pow_succ, hcast]
    exact ⟨hmul.1, by rw [hmul.2, ih.2]⟩

omit [CharZero K] [IsAlgClosed K] in
lemma lDx_coeff (F : LaurentPolynomial (K[X])) (n : ℤ) :
    (AddMonoidAlgebra.ofCoeff
      (F.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero)).coeff n =
      (F.coeff n).derivative := by
  simp [Finsupp.mapRange_apply]

omit [CharZero K] [IsAlgClosed K] in
lemma lET_coeff (F : LaurentPolynomial (K[X])) (n : ℤ) :
    (F.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k).coeff n =
      (n : K[X]) * F.coeff n := by
  rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum]
  simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hn : n ∈ F.coeff.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hne; exact if_neg hne
    · intro hnot; exact (hnot hn).elim
  · rw [Finsupp.notMem_support_iff.mp hn, mul_zero]
    apply Finset.sum_eq_zero
    intro k hk
    exact if_neg (fun (heq : k = n) => hn (heq ▸ hk))

omit [CharZero K] [IsAlgClosed K] in
lemma lDx_add (F G : LaurentPolynomial (K[X])) :
    AddMonoidAlgebra.ofCoeff
      ((F + G).coeff.mapRange Polynomial.derivative Polynomial.derivative_zero) =
      AddMonoidAlgebra.ofCoeff
        (F.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero) +
      AddMonoidAlgebra.ofCoeff
        (G.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero) := by
  apply LaurentPolynomial.ext; intro n
  rw [lDx_coeff, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finsupp.add_apply, lDx_coeff, lDx_coeff, map_add]

omit [CharZero K] [IsAlgClosed K] in
lemma lDx_sub (F G : LaurentPolynomial (K[X])) :
    AddMonoidAlgebra.ofCoeff
      ((F - G).coeff.mapRange Polynomial.derivative Polynomial.derivative_zero) =
      AddMonoidAlgebra.ofCoeff
        (F.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero) -
      AddMonoidAlgebra.ofCoeff
        (G.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero) := by
  apply LaurentPolynomial.ext; intro n
  rw [lDx_coeff, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    Finsupp.sub_apply, lDx_coeff, lDx_coeff, map_sub]

omit [CharZero K] [IsAlgClosed K] in
lemma lET_add (F G : LaurentPolynomial (K[X])) :
    ((F + G).coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k) =
      (F.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k) +
      (G.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k) := by
  apply LaurentPolynomial.ext; intro n
  rw [lET_coeff, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finsupp.add_apply, lET_coeff, lET_coeff, mul_add]

omit [CharZero K] [IsAlgClosed K] in
lemma lET_sub (F G : LaurentPolynomial (K[X])) :
    ((F - G).coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k) =
      (F.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k) -
      (G.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k) := by
  apply LaurentPolynomial.ext; intro n
  rw [lET_coeff, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    Finsupp.sub_apply, lET_coeff, lET_coeff, mul_sub]

omit [CharZero K] [IsAlgClosed K] in
lemma lDx_C_mul_T (a : K[X]) (m : ℤ) :
    AddMonoidAlgebra.ofCoeff
      ((LaurentPolynomial.C a * LaurentPolynomial.T m).coeff.mapRange
        Polynomial.derivative Polynomial.derivative_zero) =
      LaurentPolynomial.C a.derivative * LaurentPolynomial.T m := by
  ext n
  rw [lDx_coeff, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  split <;> simp

omit [CharZero K] [IsAlgClosed K] in
lemma lET_C_mul_T (a : K[X]) (m : ℤ) :
    ((LaurentPolynomial.C a * LaurentPolynomial.T m).coeff.sum fun k c =>
        LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k) =
      LaurentPolynomial.C ((m : K[X]) * a) * LaurentPolynomial.T m := by
  ext n
  rw [lET_coeff, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  split
  · next h => subst h; rfl
  · simp

omit [CharZero K] [IsAlgClosed K] in
lemma lDx_mul (F G : LaurentPolynomial (K[X])) :
    AddMonoidAlgebra.ofCoeff
      ((F * G).coeff.mapRange Polynomial.derivative Polynomial.derivative_zero) =
      AddMonoidAlgebra.ofCoeff
        (F.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero) * G +
      F * AddMonoidAlgebra.ofCoeff
        (G.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero) := by
  induction F using LaurentPolynomial.induction_on' with
  | add F₁ F₂ h₁ h₂ =>
    rw [add_mul, lDx_add, lDx_add, h₁, h₂]; ring
  | C_mul_T n a =>
    induction G using LaurentPolynomial.induction_on' with
    | add G₁ G₂ h₁ h₂ =>
      rw [mul_add, lDx_add, lDx_add, h₁, h₂]; ring
    | C_mul_T m b =>
      have hprod : (LaurentPolynomial.C a * LaurentPolynomial.T n) *
          (LaurentPolynomial.C b * LaurentPolynomial.T m) =
          LaurentPolynomial.C (a * b) * LaurentPolynomial.T (n + m) := by
        rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.single_mul_single, LaurentPolynomial.single_eq_C_mul_T]
      have h1 : (LaurentPolynomial.C a.derivative * LaurentPolynomial.T n) *
          (LaurentPolynomial.C b * LaurentPolynomial.T m) =
          LaurentPolynomial.C (a.derivative * b) * LaurentPolynomial.T (n + m) := by
        rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.single_mul_single, LaurentPolynomial.single_eq_C_mul_T]
      have h2 : (LaurentPolynomial.C a * LaurentPolynomial.T n) *
          (LaurentPolynomial.C b.derivative * LaurentPolynomial.T m) =
          LaurentPolynomial.C (a * b.derivative) * LaurentPolynomial.T (n + m) := by
        rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.single_mul_single, LaurentPolynomial.single_eq_C_mul_T]
      rw [hprod, lDx_C_mul_T, lDx_C_mul_T, lDx_C_mul_T, h1, h2, derivative_mul, map_add, add_mul]

omit [CharZero K] [IsAlgClosed K] in
lemma lET_mul (F G : LaurentPolynomial (K[X])) :
    ((F * G).coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k) =
      (F.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k) * G +
      F * (G.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k) := by
  induction F using LaurentPolynomial.induction_on' with
  | add F₁ F₂ h₁ h₂ =>
    rw [add_mul, lET_add, lET_add, h₁, h₂]; ring
  | C_mul_T n a =>
    induction G using LaurentPolynomial.induction_on' with
    | add G₁ G₂ h₁ h₂ =>
      rw [mul_add, lET_add, lET_add, h₁, h₂]; ring
    | C_mul_T m b =>
      have hprod : (LaurentPolynomial.C a * LaurentPolynomial.T n) *
          (LaurentPolynomial.C b * LaurentPolynomial.T m) =
          LaurentPolynomial.C (a * b) * LaurentPolynomial.T (n + m) := by
        rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.single_mul_single, LaurentPolynomial.single_eq_C_mul_T]
      have h1 : (LaurentPolynomial.C ((n : K[X]) * a) * LaurentPolynomial.T n) *
          (LaurentPolynomial.C b * LaurentPolynomial.T m) =
          LaurentPolynomial.C ((n : K[X]) * a * b) * LaurentPolynomial.T (n + m) := by
        rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.single_mul_single, LaurentPolynomial.single_eq_C_mul_T]
      have h2 : (LaurentPolynomial.C a * LaurentPolynomial.T n) *
          (LaurentPolynomial.C ((m : K[X]) * b) * LaurentPolynomial.T m) =
          LaurentPolynomial.C (a * ((m : K[X]) * b)) * LaurentPolynomial.T (n + m) := by
        rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.single_mul_single, LaurentPolynomial.single_eq_C_mul_T]
      rw [hprod, lET_C_mul_T, lET_C_mul_T, lET_C_mul_T, h1, h2, ← add_mul, ← map_add]
      congr 2; push_cast; ring

omit [CharZero K] [IsAlgClosed K] in
lemma lbracket_rules (P : LaurentPolynomial (K[X])) :
    let Dx := fun Z : LaurentPolynomial (K[X]) =>
      AddMonoidAlgebra.ofCoeff (Z.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero)
    let ET := fun Z : LaurentPolynomial (K[X]) =>
      Z.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k
    let BL := fun Z : LaurentPolynomial (K[X]) => Dx P * ET Z - ET P * Dx Z
    (∀ F G, BL (F + G) = BL F + BL G) ∧
    (∀ F G, BL (F - G) = BL F - BL G) ∧
    (∀ F G, BL (F * G) = BL F * G + F * BL G) ∧
    (∀ (c : K) (F : LaurentPolynomial (K[X])),
      BL (LaurentPolynomial.C (C c) * F) = LaurentPolynomial.C (C c) * BL F) ∧
    (∀ (F : LaurentPolynomial (K[X])) (n : ℕ),
      BL (F ^ n) = LaurentPolynomial.C (C (n : K)) * F ^ (n - 1) * BL F) := by
  intro Dx ET BL
  have hadd : ∀ F G, BL (F + G) = BL F + BL G := fun F G => by
    dsimp only [BL, Dx, ET]; rw [lET_add, lDx_add]; ring
  have hsub : ∀ F G, BL (F - G) = BL F - BL G := fun F G => by
    dsimp only [BL, Dx, ET]; rw [lET_sub, lDx_sub]; ring
  have hmul : ∀ F G, BL (F * G) = BL F * G + F * BL G := fun F G => by
    dsimp only [BL, Dx, ET]; rw [lET_mul, lDx_mul]; ring
  have hC0 : ∀ c : K, BL (LaurentPolynomial.C (C c)) = 0 := fun c => by
    dsimp only [BL]
    have h1 : Dx (LaurentPolynomial.C (C c)) = 0 := by
      dsimp only [Dx]
      have := lDx_C_mul_T (C c) 0
      rwa [LaurentPolynomial.T_zero, mul_one, derivative_C, map_zero, zero_mul] at this
    have h2 : ET (LaurentPolynomial.C (C c)) = 0 := by
      dsimp only [ET]
      have := lET_C_mul_T (C c) 0
      rwa [LaurentPolynomial.T_zero, mul_one, Int.cast_zero, zero_mul, map_zero, zero_mul] at this
    rw [h1, h2]; ring
  have hCmul : ∀ (c : K) (F : LaurentPolynomial (K[X])),
      BL (LaurentPolynomial.C (C c) * F) = LaurentPolynomial.C (C c) * BL F := fun c F => by
    rw [hmul, hC0, zero_mul, zero_add]
  have hpow : ∀ (F : LaurentPolynomial (K[X])) (n : ℕ),
      BL (F ^ n) = LaurentPolynomial.C (C (n : K)) * F ^ (n - 1) * BL F := by
    intro F n
    induction n with
    | zero =>
      have : (1 : LaurentPolynomial (K[X])) = LaurentPolynomial.C (C (1 : K)) := by simp
      rw [pow_zero, this, hC0]; simp
    | succ n ih =>
      rw [pow_succ, hmul, ih]
      cases n with
      | zero => simp
      | succ k =>
        have hF : F ^ k * F = F ^ (k + 1) := by rw [pow_succ]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
        linear_combination LaurentPolynomial.C (C ((k : K) + 1)) * BL F * hF
  exact ⟨hadd, hsub, hmul, hCmul, hpow⟩

omit [CharZero K] [IsAlgClosed K] in
lemma lbracket_top {P F : LaurentPolynomial (K[X])} {Np NF : ℤ}
    (hP : ∀ n : ℤ, Np < n → P.coeff n = 0)
    (hF : ∀ n : ℤ, NF < n → F.coeff n = 0) :
    let Dx := fun Z : LaurentPolynomial (K[X]) =>
      AddMonoidAlgebra.ofCoeff (Z.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero)
    let ET := fun Z : LaurentPolynomial (K[X]) =>
      Z.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k
    (∀ n : ℤ, Np + NF < n → (Dx P * ET F - ET P * Dx F).coeff n = 0) ∧
    (Dx P * ET F - ET P * Dx F).coeff (Np + NF) =
      (NF : K[X]) * (P.coeff Np).derivative * F.coeff NF -
      (Np : K[X]) * P.coeff Np * (F.coeff NF).derivative := by
  intro Dx ET
  have hDxP : ∀ n : ℤ, Np < n → (Dx P).coeff n = 0 := fun n hn => by
    rw [lDx_coeff, hP n hn, derivative_zero]
  have hETP : ∀ n : ℤ, Np < n → (ET P).coeff n = 0 := fun n hn => by
    rw [lET_coeff, hP n hn, mul_zero]
  have hDxF : ∀ n : ℤ, NF < n → (Dx F).coeff n = 0 := fun n hn => by
    rw [lDx_coeff, hF n hn, derivative_zero]
  have hETF : ∀ n : ℤ, NF < n → (ET F).coeff n = 0 := fun n hn => by
    rw [lET_coeff, hF n hn, mul_zero]
  have hm1 := lcoeff_mul_le hDxP hETF
  have hm2 := lcoeff_mul_le hETP hDxF
  constructor
  · intro n hn
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hm1.1 n hn, hm2.1 n hn, sub_self]
  · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hm1.2, hm2.2,
      lDx_coeff, lET_coeff, lET_coeff, lDx_coeff]
    ring

omit [CharZero K] [IsAlgClosed K] in
lemma lDx_phi (A B : ℕ) (f : K[X][X]) :
    let φy : K[X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom (LaurentPolynomial.C.comp Polynomial.C)
        (LaurentPolynomial.T (-(B : ℤ)))
    let Φ : K[X][X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom φy (LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (A : ℤ))
    let Dx := fun Z : LaurentPolynomial (K[X]) =>
      AddMonoidAlgebra.ofCoeff (Z.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero)
    Dx (Φ f) = LaurentPolynomial.T (A : ℤ) * Φ f.derivative := by
  intro φy Φ Dx
  have hφy : ∀ b : K[X], Dx (φy b) = 0 := by
    intro b
    induction b using Polynomial.induction_on with
    | C c =>
      have := lDx_C_mul_T (C c) 0
      simpa [φy, Dx] using this
    | add b₁ b₂ h₁ h₂ =>
      rw [map_add]; dsimp only [Dx] at h₁ h₂ ⊢; rw [lDx_add, h₁, h₂, add_zero]
    | monomial n c _ =>
      have h1 : φy (C c * X ^ (n + 1)) =
          LaurentPolynomial.C (C c) * LaurentPolynomial.T (((n + 1 : ℕ) : ℤ) * (-(B : ℤ))) := by
        simp [φy]
      rw [h1]
      dsimp only [Dx]
      rw [lDx_C_mul_T, derivative_C, map_zero, zero_mul]
  have hX : Dx (Φ X) = LaurentPolynomial.T (A : ℤ) := by
    have h1 : Φ X = LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (A : ℤ) := by simp [Φ]
    rw [h1]
    dsimp only [Dx]
    rw [lDx_C_mul_T, derivative_X, map_one, one_mul]
  induction f using Polynomial.induction_on with
  | C b =>
    rw [derivative_C, map_zero, mul_zero]
    simpa [Φ] using hφy b
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, mul_add]; dsimp only [Dx] at h₁ h₂ ⊢; rw [lDx_add, h₁, h₂]
  | monomial n b ih =>
    set g : K[X][X] := C b * X ^ n
    have hpow : C b * X ^ (n + 1) = g * X := by dsimp only [g]; rw [pow_succ, mul_assoc]
    rw [hpow, map_mul Φ g X, derivative_mul, derivative_X, mul_one, map_add, map_mul Φ g.derivative X]
    dsimp only [Dx] at ih hX ⊢
    rw [lDx_mul, ih, hX, mul_add]
    ring

omit [CharZero K] [IsAlgClosed K] in
lemma lET_phi (A B : ℕ) (f : K[X][X]) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    let φy : K[X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom (LaurentPolynomial.C.comp Polynomial.C)
        (LaurentPolynomial.T (-(B : ℤ)))
    let Φ : K[X][X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom φy (LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (A : ℤ))
    let ET := fun Z : LaurentPolynomial (K[X]) =>
      Z.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k
    ET (Φ f) =
      LaurentPolynomial.C (C (A : K) * X) * LaurentPolynomial.T (A : ℤ) * Φ f.derivative -
      LaurentPolynomial.C (C (B : K)) * LaurentPolynomial.T (-(B : ℤ)) * Φ (δ f) := by
  intro δ φy Φ ET
  have hδC : ∀ b : K[X], δ (C b) = C b.derivative := by
    intro b; ext i : 1
    change ((C b : K[X][X]).coeff i).derivative = (C b.derivative : K[X][X]).coeff i
    simp only [coeff_C]
    split <;> simp
  have hδX : δ (X : K[X][X]) = 0 := by
    ext i : 1
    change ((X : K[X][X]).coeff i).derivative = 0
    simp only [coeff_X]
    split <;> simp
  have hφy : ∀ b : K[X],
      ET (φy b) = -LaurentPolynomial.C (C (B : K)) * LaurentPolynomial.T (-(B : ℤ)) * φy b.derivative := by
    intro b
    induction b using Polynomial.induction_on with
    | C c =>
      have := lET_C_mul_T (C c) 0
      simpa [φy, ET] using this
    | add b₁ b₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, mul_add]; dsimp only [ET] at h₁ h₂ ⊢; rw [lET_add, h₁, h₂]
    | monomial n c _ =>
      have h1 : φy (C c * X ^ (n + 1)) =
          LaurentPolynomial.C (C c) * LaurentPolynomial.T (((n + 1 : ℕ) : ℤ) * (-(B : ℤ))) := by
        simp [φy]
      have h2 : (C c * X ^ (n + 1)).derivative = C (c * ((n + 1 : ℕ) : K)) * X ^ n := by
        rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, derivative_X, mul_one,
          map_mul]
        simp only [Nat.add_sub_cancel, C_eq_natCast]; ring
      have h3 : φy (C (c * ((n + 1 : ℕ) : K)) * X ^ n) =
          LaurentPolynomial.C (C (c * ((n + 1 : ℕ) : K))) *
            LaurentPolynomial.T ((n : ℤ) * (-(B : ℤ))) := by
        simp [φy]
      rw [h1, h2, h3]
      dsimp only [ET]
      rw [lET_C_mul_T]
      have hT : (LaurentPolynomial.T (-(B : ℤ)) : LaurentPolynomial (K[X])) *
            LaurentPolynomial.T ((n : ℤ) * (-(B : ℤ))) =
          LaurentPolynomial.T (((n + 1 : ℕ) : ℤ) * (-(B : ℤ))) := by
        rw [← LaurentPolynomial.T_add]
        congr 1; push_cast; ring
      have hC : -(LaurentPolynomial.C (C (B : K)) * LaurentPolynomial.C (C (c * ((n + 1 : ℕ) : K)))) =
          LaurentPolynomial.C ((((((n + 1 : ℕ) : ℤ) * (-(B : ℤ)) : ℤ) : K[X])) * C c) := by
        rw [← map_mul, ← map_neg]
        congr 1
        simp only [map_mul, map_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_neg]
        ring
      rw [← hC, ← hT]
      ring
  have hX : ET (Φ X) = LaurentPolynomial.C (C (A : K) * X) * LaurentPolynomial.T (A : ℤ) := by
    have h1 : Φ X = LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (A : ℤ) := by simp [Φ]
    rw [h1]
    dsimp only [ET]
    rw [lET_C_mul_T]
    congr 2; simp
  induction f using Polynomial.induction_on with
  | C b =>
    rw [derivative_C, map_zero, mul_zero, zero_sub, hδC]
    have h1 : Φ (C b) = φy b := by simp [Φ]
    have h2 : Φ (C b.derivative) = φy b.derivative := by simp [Φ]
    rw [h1, h2, hφy b]; ring
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, map_add]; dsimp only [ET] at h₁ h₂ ⊢
    rw [lET_add, h₁, h₂]; ring
  | monomial n b ih =>
    set g : K[X][X] := C b * X ^ n
    have hpow : C b * X ^ (n + 1) = g * X := by dsimp only [g]; rw [pow_succ, mul_assoc]
    rw [hpow, map_mul Φ g X, derivative_mul, derivative_X, mul_one,
      Derivation.leibniz, hδX, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      map_add, map_mul Φ g.derivative X, map_mul Φ X (δ g)]
    dsimp only [ET] at ih hX ⊢
    rw [lET_mul, ih, hX]
    ring

omit [CharZero K] [IsAlgClosed K] in
lemma lbracket_phi (A B m : ℕ) (hAB : m + B = A) (f g : K[X][X]) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    let φy : K[X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom (LaurentPolynomial.C.comp Polynomial.C)
        (LaurentPolynomial.T (-(B : ℤ)))
    let Φ : K[X][X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom φy (LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (A : ℤ))
    let Dx := fun Z : LaurentPolynomial (K[X]) =>
      AddMonoidAlgebra.ofCoeff (Z.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero)
    let ET := fun Z : LaurentPolynomial (K[X]) =>
      Z.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k
    Dx (Φ f) * ET (Φ g) - ET (Φ f) * Dx (Φ g) =
      LaurentPolynomial.C (C (B : K)) * LaurentPolynomial.T (m : ℤ) *
        Φ (δ f * g.derivative - f.derivative * δ g) := by
  intro δ φy Φ Dx ET
  have h1 : Dx (Φ f) = LaurentPolynomial.T (A : ℤ) * Φ f.derivative := lDx_phi A B f
  have h2 : Dx (Φ g) = LaurentPolynomial.T (A : ℤ) * Φ g.derivative := lDx_phi A B g
  have h3 : ET (Φ f) =
      LaurentPolynomial.C (C (A : K) * X) * LaurentPolynomial.T (A : ℤ) * Φ f.derivative -
      LaurentPolynomial.C (C (B : K)) * LaurentPolynomial.T (-(B : ℤ)) * Φ (δ f) := lET_phi A B f
  have h4 : ET (Φ g) =
      LaurentPolynomial.C (C (A : K) * X) * LaurentPolynomial.T (A : ℤ) * Φ g.derivative -
      LaurentPolynomial.C (C (B : K)) * LaurentPolynomial.T (-(B : ℤ)) * Φ (δ g) := lET_phi A B g
  have hT : LaurentPolynomial.T (A : ℤ) * LaurentPolynomial.T (-(B : ℤ)) =
      (LaurentPolynomial.T (m : ℤ) : LaurentPolynomial (K[X])) := by
    rw [← LaurentPolynomial.T_add]
    congr 1; omega
  rw [h1, h2, h3, h4]
  simp only [map_sub, map_mul]
  linear_combination
    LaurentPolynomial.C (C (B : K)) *
      (Φ (δ f) * Φ g.derivative - Φ f.derivative * Φ (δ g)) * hT

omit [CharZero K] [IsAlgClosed K] in
lemma lphi_coeff (A B : ℕ) (f : K[X][X]) (n : ℤ) :
    let φy : K[X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom (LaurentPolynomial.C.comp Polynomial.C)
        (LaurentPolynomial.T (-(B : ℤ)))
    let Φ : K[X][X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom φy (LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (A : ℤ))
    (Φ f).coeff n =
      f.sum fun a b => b.sum fun j c =>
        if (A : ℤ) * (a : ℤ) - (B : ℤ) * (j : ℤ) = n then monomial a c else 0 := by
  intro φy Φ
  have hΦ : Φ f = f.sum fun a b => b.sum fun j c =>
      LaurentPolynomial.C (monomial a c) *
        LaurentPolynomial.T ((A : ℤ) * (a : ℤ) - (B : ℤ) * (j : ℤ)) := by
    conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
    rw [Polynomial.sum_def, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    set b := f.coeff a
    have h1 : Φ (C b * X ^ a) = φy b *
        (LaurentPolynomial.C (X ^ a) * LaurentPolynomial.T ((a : ℤ) * (A : ℤ))) := by
      simp [Φ, mul_pow]
    rw [h1]
    conv_lhs => rw [b.as_sum_support_C_mul_X_pow]
    rw [Polynomial.sum_def, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have h2 : φy (C (b.coeff j) * X ^ j) =
        LaurentPolynomial.C (C (b.coeff j)) * LaurentPolynomial.T ((j : ℤ) * (-(B : ℤ))) := by
      simp [φy]
    rw [h2, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.single_mul_single, LaurentPolynomial.single_eq_C_mul_T,
      C_mul_X_pow_eq_monomial]
    congr 2; ring
  rw [hΦ, Polynomial.sum_def, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.sum_def, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

omit [CharZero K] [IsAlgClosed K] in
lemma lphi_coeff_W (A B D z : ℕ) (f : K[X][X]) :
    let φy : K[X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom (LaurentPolynomial.C.comp Polynomial.C)
        (LaurentPolynomial.T (-(B : ℤ)))
    let Φ : K[X][X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom φy (LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (A : ℤ))
    (Φ f).coeff ((z * D : ℕ) : ℤ) =
      f.sum fun i b => b.sum fun j c =>
        if (A : ℚ) * i + (-(B : ℚ)) * j = ↑(z * D : ℕ) then monomial i c else 0 := by
  intro φy Φ
  rw [lphi_coeff]
  rw [Polynomial.sum_def, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.sum_def, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro j _
  have hiff : ((A : ℤ) * (i : ℤ) - (B : ℤ) * (j : ℤ) = ((z * D : ℕ) : ℤ)) ↔
      ((A : ℚ) * i + (-(B : ℚ)) * j = ((z * D : ℕ) : ℚ)) := by
    constructor <;> intro h
    · have h' : (((A : ℤ) * (i : ℤ) - (B : ℤ) * (j : ℤ) : ℤ) : ℚ) = (((z * D : ℕ) : ℤ) : ℚ) :=
        congrArg (Int.cast : ℤ → ℚ) h
      push_cast at h' ⊢; linarith
    · apply Int.cast_injective (α := ℚ)
      push_cast at h ⊢; linarith
  simp only [hiff]

omit [CharZero K] [IsAlgClosed K] in
lemma lphi_le_deg (A B D z : ℕ) (f : K[X][X])
    (hbnd : ∀ a b : ℕ, (f.coeff a).coeff b ≠ 0 → A * a ≤ z * D + B * b) :
    let φy : K[X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom (LaurentPolynomial.C.comp Polynomial.C)
        (LaurentPolynomial.T (-(B : ℤ)))
    let Φ : K[X][X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom φy (LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (A : ℤ))
    ∀ n : ℤ, ((z * D : ℕ) : ℤ) < n → (Φ f).coeff n = 0 := by
  intro φy Φ n hn
  rw [lphi_coeff, Polynomial.sum_def]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Polynomial.sum_def]
  apply Finset.sum_eq_zero
  intro j hj
  have hnz : (f.coeff a).coeff j ≠ 0 := mem_support_iff.mp hj
  have hle := hbnd a j hnz
  rw [if_neg (by omega)]

omit [CharZero K] [IsAlgClosed K] in
lemma lphi_invB (A B : ℕ) (f : K[X][X]) :
    let φy : K[X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom (LaurentPolynomial.C.comp Polynomial.C)
        (LaurentPolynomial.T (-(B : ℤ)))
    let Φ : K[X][X] →+* LaurentPolynomial (K[X]) :=
      Polynomial.eval₂RingHom φy (LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (A : ℤ))
    ∀ (n : ℤ) (a : ℕ), ((Φ f).coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n := by
  intro φy Φ n a hnz
  rw [lphi_coeff, Polynomial.sum_def, finsetSum_coeff] at hnz
  obtain ⟨a', _, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [Polynomial.sum_def, finsetSum_coeff] at ha'
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha'
  split_ifs at hj with heq
  · rw [coeff_monomial] at hj
    split_ifs at hj with haeq
    · subst haeq
      refine ⟨(j : ℤ), ?_⟩
      omega
    · exact (hj rfl).elim
  · rw [coeff_zero] at hj; exact (hj rfl).elim

omit [CharZero K] [IsAlgClosed K] in
lemma linvB_add {A B : ℕ} {F G : LaurentPolynomial (K[X])}
    (hF : ∀ (n : ℤ) (a : ℕ), (F.coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n)
    (hG : ∀ (n : ℤ) (a : ℕ), (G.coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n) :
    ∀ (n : ℤ) (a : ℕ), ((F + G).coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n := by
  intro n a hnz
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_add] at hnz
  by_cases h1 : (F.coeff n).coeff a = 0
  · rw [h1, zero_add] at hnz; exact hG n a hnz
  · exact hF n a h1

omit [CharZero K] [IsAlgClosed K] in
lemma linvB_sub {A B : ℕ} {F G : LaurentPolynomial (K[X])}
    (hF : ∀ (n : ℤ) (a : ℕ), (F.coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n)
    (hG : ∀ (n : ℤ) (a : ℕ), (G.coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n) :
    ∀ (n : ℤ) (a : ℕ), ((F - G).coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n := by
  intro n a hnz
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_sub] at hnz
  by_cases h1 : (F.coeff n).coeff a = 0
  · rw [h1, zero_sub, neg_ne_zero] at hnz; exact hG n a hnz
  · exact hF n a h1

omit [CharZero K] [IsAlgClosed K] in
lemma linvB_C_C_mul {A B : ℕ} {F : LaurentPolynomial (K[X])} (c : K)
    (hF : ∀ (n : ℤ) (a : ℕ), (F.coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n) :
    ∀ (n : ℤ) (a : ℕ), ((LaurentPolynomial.C (C c) * F).coeff n).coeff a ≠ 0 →
      (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n := by
  intro n a hnz
  rw [lcoeff_C_mul, coeff_C_mul] at hnz
  exact hF n a (right_ne_zero_of_mul hnz)

omit [CharZero K] [IsAlgClosed K] in
lemma linvB_mul {A B : ℕ} {F G : LaurentPolynomial (K[X])}
    (hF : ∀ (n : ℤ) (a : ℕ), (F.coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n)
    (hG : ∀ (n : ℤ) (a : ℕ), (G.coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n) :
    ∀ (n : ℤ) (a : ℕ), ((F * G).coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n := by
  intro n a hnz
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, finsetSum_coeff] at hnz
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [coeff_mul] at hk
  obtain ⟨⟨a₁, a₂⟩, ha12, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hsum : a₁ + a₂ = a := Finset.HasAntidiagonal.mem_antidiagonal.mp ha12
  have h1 := hF k a₁ (left_ne_zero_of_mul hprod)
  have h2 := hG (-k + n) a₂ (right_ne_zero_of_mul hprod)
  have hadd := dvd_add h1 h2
  have heq : (A : ℤ) * (a₁ : ℤ) - k + ((A : ℤ) * (a₂ : ℤ) - (-k + n)) = (A : ℤ) * (a : ℤ) - n := by
    rw [← hsum]; push_cast; ring
  rwa [heq] at hadd

omit [CharZero K] [IsAlgClosed K] in
lemma linvB_pow {A B : ℕ} {F : LaurentPolynomial (K[X])}
    (hF : ∀ (n : ℤ) (a : ℕ), (F.coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n) (k : ℕ) :
    ∀ (n : ℤ) (a : ℕ), ((F ^ k).coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n := by
  induction k with
  | zero =>
    intro n a hnz
    rw [pow_zero, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply] at hnz
    split_ifs at hnz with hn0
    · subst hn0
      rw [coeff_one] at hnz
      split_ifs at hnz with ha0
      · subst ha0; simp
      · exact (hnz rfl).elim
    · rw [coeff_zero] at hnz; exact (hnz rfl).elim
  | succ k ih =>
    rw [pow_succ]
    exact linvB_mul ih hF

omit [CharZero K] [IsAlgClosed K] in
lemma lsupp_periodic_of_invB {A B : ℕ} {f : K[X]} {n : ℤ}
    (hB : 0 < B) (hcop : Nat.Coprime A B) (hf : f ≠ 0)
    (hinv : ∀ a : ℕ, f.coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n) :
    ∀ a : ℕ, f.coeff a ≠ 0 → a % B = f.natDegree % B := by
  intro a ha
  have : NeZero B := ⟨hB.ne'⟩
  obtain ⟨uA, huA⟩ := (ZMod.isUnit_iff_coprime A B).mpr hcop
  have h1 : (((A : ℤ) * (a : ℤ) - n : ℤ) : ZMod B) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ B).mpr (hinv a ha)
  have h2 : (((A : ℤ) * (f.natDegree : ℤ) - n : ℤ) : ZMod B) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ B).mpr (hinv f.natDegree (leadingCoeff_ne_zero.mpr hf))
  have heq : (A : ZMod B) * (a : ZMod B) = (A : ZMod B) * (f.natDegree : ZMod B) := by
    have h1' : (A : ZMod B) * (a : ZMod B) = (n : ZMod B) := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at h1
      exact sub_eq_zero.mp h1
    have h2' : (A : ZMod B) * (f.natDegree : ZMod B) = (n : ZMod B) := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at h2
      exact sub_eq_zero.mp h2
    exact h1'.trans h2'.symm
  rw [← huA] at heq
  have hcancel : (a : ZMod B) = (f.natDegree : ZMod B) := by
    simpa [← mul_assoc] using congrArg (fun z : ZMod B => (↑uA⁻¹ : ZMod B) * z) heq
  exact (ZMod.natCast_eq_natCast_iff' a f.natDegree B).mp hcancel

omit [CharZero K] [IsAlgClosed K] in
lemma support_periodic_pow {f : K[X]} {B : ℕ} (_hf : f ≠ 0)
    (hper : ∀ a : ℕ, f.coeff a ≠ 0 → a % B = f.natDegree % B) (k : ℕ) :
    ∀ a : ℕ, (f ^ k).coeff a ≠ 0 → a % B = (k * f.natDegree) % B := by
  induction k with
  | zero =>
    intro a ha
    rw [pow_zero, coeff_one] at ha
    split_ifs at ha with ha0
    · subst ha0; simp
    · exact (ha rfl).elim
  | succ k ih =>
    intro a ha
    rw [pow_succ, coeff_mul] at ha
    obtain ⟨⟨a₁, a₂⟩, ha12, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hsum : a₁ + a₂ = a := Finset.HasAntidiagonal.mem_antidiagonal.mp ha12
    have h1 := ih a₁ (left_ne_zero_of_mul hprod)
    have h2 := hper a₂ (right_ne_zero_of_mul hprod)
    rw [← hsum, Nat.add_mod, h1, h2, ← Nat.add_mod, Nat.succ_mul]

/-- Strong induction for the crossing-edge Frobenius-remainder cascade in Laurent T-degree. -/
lemma crossing_cascade_ind (P : LaurentPolynomial (K[X])) (Q : LaurentPolynomial (K[X]))
    (r s A B m D : ℕ) (hr : 1 < r) (_hs : 1 < s) (hm : 0 < m) (hD : 0 < D)
    (hPle : ∀ n : ℤ, ((r * D : ℕ) : ℤ) < n → P.coeff n = 0)
    (hPnz : P.coeff ((r * D : ℕ) : ℤ) ≠ 0) :
    let Dx := fun Z : LaurentPolynomial (K[X]) =>
      AddMonoidAlgebra.ofCoeff (Z.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero)
    let ET := fun Z : LaurentPolynomial (K[X]) =>
      Z.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k
    let BL := fun Z : LaurentPolynomial (K[X]) => Dx P * ET Z - ET P * Dx Z
    let invB := fun Z : LaurentPolynomial (K[X]) =>
      ∀ (n : ℤ) (a : ℕ), (Z.coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n
    ∀ (G F S : ℕ) (H : K[X]),
      0 < G → G ∣ D → 0 < F → G ∣ F → m < S → H ≠ 0 →
      (∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧
        P.coeff ((r * D : ℕ) : ℤ) = C α * H ^ (r * (D / G)) ∧
        Q.coeff ((s * D : ℕ) : ℤ) = C β * H ^ (s * (D / G))) →
      (∀ M : ℕ, F < M → G ∣ M →
        ∃ (R : LaurentPolynomial (K[X])) (lam : K), lam ≠ 0 ∧
          (∀ n : ℤ, (M : ℤ) < n → R.coeff n = 0) ∧
          R.coeff (M : ℤ) = C lam * H ^ (M / G) ∧
          (∀ n : ℤ, ((M + r * D + m : ℕ) : ℤ) < n + (S : ℤ) → (BL R).coeff n = 0) ∧
          invB R) →
      (∃ (h₀ : LaurentPolynomial (K[X])) (μ₀ : K) (e₀ : ℕ), μ₀ ≠ 0 ∧ e₀ < F + S ∧
        (∀ n : ℤ, (e₀ : ℤ) < n → h₀.coeff n = 0) ∧
        (∀ n : ℤ, ((F + r * D + m : ℕ) : ℤ) < n → (BL h₀).coeff n = 0) ∧
        (BL h₀).coeff ((F + r * D + m : ℕ) : ℤ) = C μ₀ * H ^ ((F + r * D) / G) ∧
        invB h₀) →
      ∃ (G' : ℕ) (H' ht : K[X]) (α' β' C₁ : K) (U : ℕ),
        0 < G' ∧ G' ∣ D ∧ H' ≠ 0 ∧ ht ≠ 0 ∧ α' ≠ 0 ∧ β' ≠ 0 ∧ C₁ ≠ 0 ∧
        P.coeff ((r * D : ℕ) : ℤ) = C α' * H' ^ (r * (D / G')) ∧
        Q.coeff ((s * D : ℕ) : ℤ) = C β' * H' ^ (s * (D / G')) ∧
        (m : K[X]) * H'.derivative * ht - (G' : K[X]) * H' * ht.derivative = C C₁ * H' ∧
        (∀ ρ : K, ht.rootMultiplicity ρ ≤ 1) ∧
        (∀ ρ : K, H'.IsRoot ρ → ht.rootMultiplicity ρ = 1 ∧ m * H'.rootMultiplicity ρ ≠ G') ∧
        (∀ a : ℕ, (H' ^ U * ht).coeff a ≠ 0 →
          (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - ((G' * U + m : ℕ) : ℤ)) := by
  intro Dx ET BL invB G
  have hrules : (∀ F G, BL (F + G) = BL F + BL G) ∧
      (∀ F G, BL (F - G) = BL F - BL G) ∧
      (∀ F G, BL (F * G) = BL F * G + F * BL G) ∧
      (∀ (c : K) (F : LaurentPolynomial (K[X])),
        BL (LaurentPolynomial.C (C c) * F) = LaurentPolynomial.C (C c) * BL F) ∧
      (∀ (F : LaurentPolynomial (K[X])) (n : ℕ),
        BL (F ^ n) = LaurentPolynomial.C (C (n : K)) * F ^ (n - 1) * BL F) :=
    lbracket_rules P
  obtain ⟨hBL_add, hBL_sub, hBL_mul, hBL_Cmul, hBL_pow⟩ := hrules
  induction G using Nat.strong_induction_on with
  | h G ih =>
    intro F S H hG hGD hF hGF hS hH ⟨α, β, hα, hβ, hPlc, hQlc⟩ hrep
      ⟨h₀, μ₀, e₀, hμ₀, he₀lt, hh₀le, hBh₀le, hBh₀c, hh₀inv⟩
    classical
    let good : ℕ → Prop := fun e => ∃ h : LaurentPolynomial (K[X]),
      e < F + S ∧ (∀ n : ℤ, (e : ℤ) < n → h.coeff n = 0) ∧
      (∀ n : ℤ, ((F + r * D + m : ℕ) : ℤ) < n → (BL h).coeff n = 0) ∧
      (BL h).coeff ((F + r * D + m : ℕ) : ℤ) = C μ₀ * H ^ ((F + r * D) / G) ∧
      invB h
    have hex : ∃ e, good e := ⟨e₀, h₀, he₀lt, hh₀le, hBh₀le, hBh₀c, hh₀inv⟩
    set e := Nat.find hex
    obtain ⟨h, helt, hhle, hBhle, hBhc, hhinv⟩ := Nat.find_spec hex
    change e < F + S at helt
    change ∀ n : ℤ, (e : ℤ) < n → h.coeff n = 0 at hhle
    have hmin : ∀ e' < e, ¬ good e' := fun e' he' => Nat.find_min hex he'
    have htop := lbracket_top hPle hhle
    change (∀ n : ℤ, ((r * D : ℕ) : ℤ) + (e : ℤ) < n → (BL h).coeff n = 0) ∧
      (BL h).coeff (((r * D : ℕ) : ℤ) + (e : ℤ)) = _ at htop
    obtain ⟨hBh_ub, htop_eq⟩ := htop
    have hBh_nz : (BL h).coeff ((F + r * D + m : ℕ) : ℤ) ≠ 0 := by
      rw [hBhc]
      exact mul_ne_zero (C_ne_zero.mpr hμ₀) (pow_ne_zero _ hH)
    have hFme : F + m ≤ e := by
      by_contra! hlt
      exact hBh_nz (hBh_ub ((F + r * D + m : ℕ) : ℤ) (by omega))
    have hepos : 0 < e := by omega
    have hhc_nz : h.coeff (e : ℤ) ≠ 0 := by
      intro h0
      have hhle' : ∀ n : ℤ, ((e - 1 : ℕ) : ℤ) < n → h.coeff n = 0 := by
        intro n hn
        rcases lt_or_eq_of_le (show (e : ℤ) ≤ n by omega) with hgt | heq
        · exact hhle n hgt
        · rw [← heq]; exact h0
      exact hmin (e - 1) (by omega) ⟨h, by omega, hhle', hBhle, hBhc, hhinv⟩
    rcases hFme.eq_or_lt with heq | hlt
    · -- Boundary case: e = F + m = G * U + m
      let U := F / G
      have hFU : G * U = F := Nat.mul_div_cancel' hGF
      have heU : e = G * U + m := by omega
      have hNpos : 0 < r * (D / G) :=
        Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd hD hGD) hG)
      have hrDG : r * D = G * (r * (D / G)) := by
        rw [mul_left_comm, Nat.mul_div_cancel' hGD]
      have hdiv_sum : (F + r * D) / G = U + r * (D / G) := by
        rw [← hFU, hrDG, ← mul_add, Nat.mul_div_right _ hG]
      have hdiff : (e : K[X]) * (P.coeff ((r * D : ℕ) : ℤ)).derivative * h.coeff (e : ℤ) -
          (r * D : K[X]) * P.coeff ((r * D : ℕ) : ℤ) * (h.coeff (e : ℤ)).derivative =
          C μ₀ * H ^ (U + r * (D / G)) := by
        have hidx : ((r * D : ℕ) : ℤ) + (e : ℤ) = ((F + r * D + m : ℕ) : ℤ) := by omega
        have hcrD : (((r * D : ℕ) : ℤ) : K[X]) = (r : K[X]) * (D : K[X]) := by push_cast; ring
        rw [hidx, hBhc, hdiv_sum, hcrD, Int.cast_natCast] at htop_eq
        exact htop_eq.symm
      let N := r * (D / G)
      have hPlc_d : (P.coeff ((r * D : ℕ) : ℤ)).derivative =
          C α * (N : K[X]) * H ^ (N - 1) * H.derivative := by
        rw [hPlc, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, C_eq_natCast]
        ring
      have hHN : H ^ (N - 1) * H = H ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel hNpos]
      have hode_raw : ((G * U + m : ℕ) : K[X]) * H.derivative * h.coeff (e : ℤ) -
          (G : K[X]) * H * (h.coeff (e : ℤ)).derivative =
          C (μ₀ / (α * (N : K))) * H ^ (U + 1) := by
        have hαN : α * (N : K) ≠ 0 := mul_ne_zero hα (Nat.cast_ne_zero.mpr hNpos.ne')
        apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hαN) (pow_ne_zero (N - 1) hH))
        have hrhs : C (α * (N : K)) * H ^ (N - 1) * (C (μ₀ / (α * (N : K))) * H ^ (U + 1)) =
            C μ₀ * H ^ (U + N) := by
          have hc1 : C (α * (N : K)) * C (μ₀ / (α * (N : K))) = C μ₀ := by
            rw [← map_mul, mul_div_cancel₀ _ hαN]
          have hp1 : H ^ (N - 1) * H ^ (U + 1) = H ^ (U + N) := by
            rw [← pow_add]; congr 1; omega
          calc C (α * (N : K)) * H ^ (N - 1) * (C (μ₀ / (α * (N : K))) * H ^ (U + 1))
              = (C (α * (N : K)) * C (μ₀ / (α * (N : K)))) * (H ^ (N - 1) * H ^ (U + 1)) := by ring
            _ = C μ₀ * H ^ (U + N) := by rw [hc1, hp1]
        have hrDGK : (r : K[X]) * (D : K[X]) = (G : K[X]) * (N : K[X]) := by
          exact_mod_cast hrDG
        rw [hrhs, ← hdiff, ← heU, hPlc_d, hPlc, hrDGK, map_mul, map_natCast]
        linear_combination -(G : K[X]) * C α * (N : K[X]) * (h.coeff (e : ℤ)).derivative * hHN
      obtain ⟨ht, hht0, hfact, hode2, hsq, hmr⟩ := ode_factor_and_reduce hH hhc_nz
        (div_ne_zero hμ₀ (mul_ne_zero hα (Nat.cast_ne_zero.mpr hNpos.ne')))
        hG hm hode_raw
      refine ⟨G, H, ht, α, β, μ₀ / (α * (N : K)), U, hG, hGD, hH, hht0, hα, hβ,
        div_ne_zero hμ₀ (mul_ne_zero hα (Nat.cast_ne_zero.mpr hNpos.ne')),
        hPlc, hQlc, hode2, hsq, hmr, ?_⟩
      intro a ha
      rw [← hfact] at ha
      have := hhinv (e : ℤ) a ha
      rwa [heU] at this
    · -- Interior case: F + m < e
      have htop0 : (BL h).coeff (((r * D : ℕ) : ℤ) + (e : ℤ)) = 0 :=
        hBhle _ (by omega)
      have hcrD : (((r * D : ℕ) : ℤ) : K[X]) = (r : K[X]) * (D : K[X]) := by push_cast; ring
      rw [htop0, hcrD, Int.cast_natCast] at htop_eq
      have hcross : (e : K[X]) * (P.coeff ((r * D : ℕ) : ℤ)).derivative * h.coeff (e : ℤ) =
          (r * D : K[X]) * P.coeff ((r * D : ℕ) : ℤ) * (h.coeff (e : ℤ)).derivative := by
        linear_combination -htop_eq
      obtain ⟨z, hz, hpow_rD⟩ := aligned_powers (n := r * D) (m := e)
        hPnz hhc_nz (Nat.mul_pos (by omega) hD) hepos (by simpa [Nat.cast_mul] using hcross)
      let N := r * (D / G)
      have hNpos : 0 < N := Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd hD hGD) hG)
      have hrDG : r * D = G * N := by
        dsimp only [N]; rw [mul_left_comm, Nat.mul_div_cancel' hGD]
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ N - C (z * α ^ e)) (by
        rw [degree_X_pow_sub_C hNpos]; exact_mod_cast hNpos.ne')
      have hwN : w ^ N = z * α ^ e := sub_eq_zero.mp (by simpa [IsRoot] using hw)
      have hw0 : w ≠ 0 := by
        rintro rfl; rw [zero_pow hNpos.ne'] at hwN
        exact mul_ne_zero hz (pow_ne_zero e hα) hwN.symm
      have hpow_GN : ((h.coeff (e : ℤ)) ^ G) ^ N = (C w * H ^ e) ^ N := by
        rw [← pow_mul, ← hrDG, hpow_rD, hPlc, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
          mul_pow, ← map_pow, hwN, ← pow_mul, ← pow_mul, mul_comm e N]
      obtain ⟨ζ, hζ, hpow_G⟩ := eq_C_mul_of_pow_eq hNpos
        (mul_ne_zero (C_ne_zero.mpr hw0) (pow_ne_zero e hH)) hpow_GN
      rw [← mul_assoc, ← map_mul] at hpow_G
      let z' := ζ * w
      have hz' : z' ≠ 0 := mul_ne_zero hζ hw0
      -- Show ¬ G ∣ e by minimality of e
      have hndvd : ¬ G ∣ e := by
        intro hdvd
        obtain ⟨R, lam, hlam, hRle, hRc, hBRle, hRinv⟩ := hrep e (by omega) hdvd
        obtain ⟨w', hw'⟩ := IsAlgClosed.exists_root (X ^ G - C z') (by
          rw [degree_X_pow_sub_C hG]; exact_mod_cast hG.ne')
        have hw'G : w' ^ G = z' := sub_eq_zero.mp (by simpa [IsRoot] using hw')
        have hw'0 : w' ≠ 0 := by
          rintro rfl; rw [zero_pow hG.ne'] at hw'G; exact hz' hw'G.symm
        have hpow_G' : (h.coeff (e : ℤ)) ^ G = (C w' * H ^ (e / G)) ^ G := by
          rw [hpow_G, mul_pow, ← map_pow, hw'G, ← pow_mul, Nat.div_mul_cancel hdvd]
        obtain ⟨ζ', hζ', hhc⟩ := eq_C_mul_of_pow_eq hG
          (mul_ne_zero (C_ne_zero.mpr hw'0) (pow_ne_zero _ hH)) hpow_G'
        rw [← mul_assoc, ← map_mul] at hhc
        let csub := (ζ' * w') / lam
        let h_new := h - LaurentPolynomial.C (C csub) * R
        have hhnew_le : ∀ n : ℤ, ((e - 1 : ℕ) : ℤ) < n → h_new.coeff n = 0 := by
          intro n hn
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, lcoeff_C_mul]
          rcases lt_or_eq_of_le (show (e : ℤ) ≤ n by omega) with hgt | rfl
          · rw [hhle n hgt, hRle n hgt, mul_zero, sub_self]
          · rw [hhc, hRc, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hlam, sub_self]
        have hBhnew : BL h_new = BL h - LaurentPolynomial.C (C csub) * BL R := by
          dsimp only [h_new]
          rw [hBL_sub, hBL_Cmul]
        have hBR_zero_ge : ∀ n : ℤ, ((F + r * D + m : ℕ) : ℤ) ≤ n → (BL R).coeff n = 0 :=
          fun n hn => hBRle n (by omega)
        have hBhnew_le : ∀ n : ℤ, ((F + r * D + m : ℕ) : ℤ) < n → (BL h_new).coeff n = 0 := by
          intro n hn
          rw [hBhnew, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, lcoeff_C_mul,
            hBhle n hn, hBR_zero_ge n hn.le, mul_zero, sub_self]
        have hBhnew_c : (BL h_new).coeff ((F + r * D + m : ℕ) : ℤ) =
            C μ₀ * H ^ ((F + r * D) / G) := by
          rw [hBhnew, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, lcoeff_C_mul,
            hBR_zero_ge _ (le_refl _), mul_zero, sub_zero, hBhc]
        exact hmin (e - 1) (by omega)
          ⟨h_new, by omega, hhnew_le, hBhnew_le, hBhnew_c,
            linvB_sub hhinv (linvB_C_C_mul csub hRinv)⟩
      -- Extract H' and recurse on G' = gcd(G, e) < G
      let G' := Nat.gcd G e
      have hG'pos : 0 < G' := Nat.gcd_pos_of_pos_left e hG
      have hG'dvd : G' ∣ G := Nat.gcd_dvd_left G e
      have hG'lt : G' < G := lt_of_le_of_ne (Nat.le_of_dvd hG hG'dvd) (fun h =>
        hndvd (h ▸ Nat.gcd_dvd_right G e))
      let d' := G / G'
      have hd'ge2 : 2 ≤ d' := by
        have h1 : d' * G' = G := Nat.div_mul_cancel hG'dvd
        by_contra! hlt2
        have : d' = 1 := by
          have : 0 < d' := Nat.pos_of_mul_pos_right (h1 ▸ hG)
          omega
        rw [this, one_mul] at h1
        exact hG'lt.ne h1
      obtain ⟨H', cH, ch, hH'0, hcH, hch, hHH', hhH'⟩ :=
        pow_root_extract hH hhc_nz hz' hG hepos hpow_G
      let S' := e - F
      have hS'gt : m < S' := by omega
      have hS'ltS : S' < S := by omega
      let F' := F + (d' - 1) * e
      have hF'pos : 0 < F' := by omega
      have hG'F' : G' ∣ F' :=
        dvd_add (hG'dvd.trans hGF) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right G e) _)
      have hFS' : F' + S' = d' * e := by
        dsimp only [F', S']
        have h1 : (d' - 1) * e + e = d' * e := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hDdiv : D / G' = (D / G) * d' := by
        have h1 : G * (D / G) = D := Nat.mul_div_cancel' hGD
        have h2 : G' * d' = G := Nat.mul_div_cancel' hG'dvd
        apply Nat.eq_of_mul_eq_mul_left hG'pos
        rw [Nat.mul_div_cancel' (hG'dvd.trans hGD), ← mul_assoc, mul_comm G' (D / G),
          mul_assoc, h2, mul_comm, h1]
      have hHpow (k : ℕ) : H ^ k = C (cH ^ k) * H' ^ (k * d') := by
        rw [hHH', mul_pow, ← map_pow, ← pow_mul, mul_comm d' k]
      have hPlc' : P.coeff ((r * D : ℕ) : ℤ) =
          C (α * cH ^ (r * (D / G))) * H' ^ (r * (D / G')) := by
        rw [hPlc, hHpow, ← mul_assoc, ← map_mul, hDdiv, mul_assoc]
      have hQlc' : Q.coeff ((s * D : ℕ) : ℤ) =
          C (β * cH ^ (s * (D / G))) * H' ^ (s * (D / G')) := by
        rw [hQlc, hHpow, ← mul_assoc, ← map_mul, hDdiv, mul_assoc]
      -- Build new Γ'-representation
      have hrep' : ∀ M : ℕ, F' < M → G' ∣ M →
          ∃ (R : LaurentPolynomial (K[X])) (lam : K), lam ≠ 0 ∧
            (∀ n : ℤ, (M : ℤ) < n → R.coeff n = 0) ∧
            R.coeff (M : ℤ) = C lam * H' ^ (M / G') ∧
            (∀ n : ℤ, ((M + r * D + m : ℕ) : ℤ) < n + (S' : ℤ) → (BL R).coeff n = 0) ∧
            invB R := by
        intro M hMF' hG'M
        have hcop_ed : Nat.Coprime (e / G') d' := (Nat.coprime_div_gcd_div_gcd hG'pos).symm
        have : NeZero d' := ⟨by omega⟩
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (e / G') d').mpr hcop_ed
        let kc : ℕ := (((M / G' : ℕ) : ZMod d') * ↑u⁻¹).val
        have hkc_lt : kc < d' := ZMod.val_lt _
        have hkc_mod : ((kc * (e / G') : ℕ) : ZMod d') = ((M / G' : ℕ) : ZMod d') := by
          simp only [kc, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc, ← hu, Units.inv_mul,
            mul_one]
        have hMge : kc * e ≤ M := by
          have : kc * e ≤ (d' - 1) * e := Nat.mul_le_mul_right e (by omega)
          omega
        let M0 := M - kc * e
        have hM0gt : F < M0 := by
          have : kc * e ≤ (d' - 1) * e := Nat.mul_le_mul_right e (by omega)
          omega
        have hGM0 : G ∣ M0 := by
          have h1 : d' ∣ M / G' - kc * (e / G') := by
            have hle_div : kc * (e / G') ≤ M / G' := by
              apply Nat.le_of_mul_le_mul_left _ hG'pos
              rw [Nat.mul_div_cancel' hG'M, mul_left_comm,
                Nat.mul_div_cancel' (Nat.gcd_dvd_right G e)]
              exact hMge
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle_div, hkc_mod, sub_self]
          have h2 : M0 = G' * (M / G' - kc * (e / G')) := by
            rw [Nat.mul_sub, Nat.mul_div_cancel' hG'M, mul_left_comm,
              Nat.mul_div_cancel' (Nat.gcd_dvd_right G e)]
          have h3 : G = G' * d' := (Nat.mul_div_cancel' hG'dvd).symm
          rw [h2, h3]
          exact Nat.mul_dvd_mul_left G' h1
        obtain ⟨R0, lam0, hlam0, hR0le, hR0c, hBR0le, hR0inv⟩ := hrep M0 hM0gt hGM0
        let R := R0 * h ^ kc
        have hhk := lcoeff_pow hhle kc
        have hRmul := lcoeff_mul_le hR0le hhk.1
        have hMsum : (M0 : ℤ) + (kc : ℤ) * (e : ℤ) = (M : ℤ) := by
          dsimp only [M0]; omega
        have hM0div : M0 / G' = (M0 / G) * d' := by
          apply Nat.eq_of_mul_eq_mul_left hG'pos
          rw [Nat.mul_div_cancel' (hG'dvd.trans hGM0), ← mul_assoc, mul_comm G' (M0 / G),
            mul_assoc, Nat.mul_div_cancel' hG'dvd, mul_comm, Nat.mul_div_cancel' hGM0]
        have hMdiv : M / G' = M0 / G' + kc * (e / G') := by
          apply Nat.eq_of_mul_eq_mul_left hG'pos
          rw [Nat.mul_div_cancel' hG'M, mul_add, Nat.mul_div_cancel' (hG'dvd.trans hGM0),
            mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right G e)]
          dsimp only [M0]; omega
        have hRle : ∀ n : ℤ, (M : ℤ) < n → R.coeff n = 0 := by
          intro n hn; exact hRmul.1 n (by omega)
        have hRc : R.coeff (M : ℤ) = C (lam0 * cH ^ (M0 / G) * ch ^ kc) * H' ^ (M / G') := by
          rw [← hMsum, hRmul.2, hR0c, hhk.2, hhH', hHpow, mul_pow, ← map_pow, ← pow_mul,
            mul_comm (e / G') kc, hMdiv, pow_add, hM0div]
          simp only [map_mul]; ring
        have hBRle : ∀ n : ℤ, ((M + r * D + m : ℕ) : ℤ) < n + (S' : ℤ) → (BL R).coeff n = 0 := by
          intro n hn
          have hBReq : BL R = BL R0 * h ^ kc +
              R0 * (LaurentPolynomial.C (C (kc : K)) * h ^ (kc - 1) * BL h) := by
            dsimp only [R]; rw [hBL_mul, hBL_pow]
          rw [hBReq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          have ht1 : (BL R0 * h ^ kc).coeff n = 0 := by
            have h1 : ∀ k : ℤ, ((M0 + r * D + m : ℕ) : ℤ) - (S : ℤ) < k → (BL R0).coeff k = 0 :=
              fun k hk => hBR0le k (by omega)
            have hm := lcoeff_mul_le h1 hhk.1
            exact hm.1 n (by dsimp only [M0] at *; omega)
          have ht2 : (R0 * (LaurentPolynomial.C (C (kc : K)) * h ^ (kc - 1) * BL h)).coeff n = 0 := by
            by_cases hkc0 : kc = 0
            · rw [hkc0]; simp
            · have hhk1 := lcoeff_pow hhle (kc - 1)
              have hC : ∀ k : ℤ, ((kc - 1 : ℕ) : ℤ) * (e : ℤ) < k →
                  (LaurentPolynomial.C (C (kc : K)) * h ^ (kc - 1)).coeff k = 0 := by
                intro k hk; rw [lcoeff_C_mul, hhk1.1 k hk, mul_zero]
              have hm1 := lcoeff_mul_le hC hBhle
              have hm2 := lcoeff_mul_le hR0le hm1.1
              have hkce : (kc - 1) * e + e = kc * e := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hkc0)]
              have hkceZ : ((kc - 1 : ℕ) : ℤ) * (e : ℤ) + (e : ℤ) = (kc : ℤ) * (e : ℤ) := by
                exact_mod_cast hkce
              exact hm2.1 n (by dsimp only [M0, S'] at *; omega)
          rw [ht1, ht2, add_zero]
        exact ⟨R, lam0 * cH ^ (M0 / G) * ch ^ kc,
          mul_ne_zero (mul_ne_zero hlam0 (pow_ne_zero _ hcH)) (pow_ne_zero _ hch),
          hRle, hRc, hBRle, linvB_mul hR0inv (linvB_pow hhinv kc)⟩
      -- Build new seed h₀' cancelling h^d'
      have hde_gt : F < d' * e := by nlinarith
      have hde_dvd : G ∣ d' * e := by
        have h1 : d' * e = (G / G') * (G' * (e / G')) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right G e)]
        rw [h1, ← mul_assoc, Nat.div_mul_cancel hG'dvd]
        exact dvd_mul_right G _
      obtain ⟨R_c, lam_c, hlam_c, hRcle, hRcc, hBRcle, hRcinv⟩ := hrep (d' * e) hde_gt hde_dvd
      have hde_div : d' * e / G = e / G' := by
        apply Nat.eq_of_mul_eq_mul_left hG
        rw [Nat.mul_div_cancel' hde_dvd]
        have h1 : G = d' * G' := (Nat.div_mul_cancel hG'dvd).symm
        rw [h1, mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right G e)]
      let c_can := ch ^ d' / (lam_c * cH ^ (e / G'))
      let h₀' := h ^ d' - LaurentPolynomial.C (C c_can) * R_c
      have hhd := lcoeff_pow hhle d'
      have hde_pos : 0 < d' * e := Nat.mul_pos (by omega) hepos
      have hh₀'le : ∀ n : ℤ, ((d' * e - 1 : ℕ) : ℤ) < n → h₀'.coeff n = 0 := by
        intro n hn
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, lcoeff_C_mul]
        rcases lt_or_eq_of_le (show ((d' * e : ℕ) : ℤ) ≤ n by omega) with hgt | rfl
        · rw [hhd.1 n (by push_cast at hgt ⊢; exact hgt), hRcle n hgt, mul_zero, sub_self]
        · have hcast : ((d' * e : ℕ) : ℤ) = (d' : ℤ) * (e : ℤ) := by push_cast; ring
          rw [hcast, hhd.2, ← hcast, hRcc, hhH', hde_div, hHpow, mul_pow, ← map_pow, ← pow_mul]
          have hc_eq : C c_can * (C lam_c * C (cH ^ (e / G'))) = C (ch ^ d') := by
            rw [← map_mul, ← map_mul, div_mul_cancel₀ _ (mul_ne_zero hlam_c (pow_ne_zero _ hcH))]
          change C (ch ^ d') * H' ^ (e / G' * d') -
              C c_can * (C lam_c * (C (cH ^ (e / G')) * H' ^ (e / G' * d'))) = 0
          linear_combination -H' ^ (e / G' * d') * hc_eq
      have hF'div : (F' + r * D) / G' = (d' - 1) * (e / G') + ((F + r * D) / G) * d' := by
        apply Nat.eq_of_mul_eq_mul_left hG'pos
        rw [Nat.mul_div_cancel' (dvd_add hG'F' (dvd_mul_of_dvd_right (hG'dvd.trans hGD) r)),
          mul_add, mul_left_comm G' (d' - 1), Nat.mul_div_cancel' (Nat.gcd_dvd_right G e),
          ← mul_assoc, mul_comm G' ((F + r * D) / G), mul_assoc, Nat.mul_div_cancel' hG'dvd,
          mul_comm _ G, Nat.mul_div_cancel' (dvd_add hGF (dvd_mul_of_dvd_right hGD r))]
        dsimp only [F']; omega
      have hBh_d' : BL (h ^ d') = LaurentPolynomial.C (C (d' : K)) * (h ^ (d' - 1) * BL h) := by
        rw [hBL_pow, mul_assoc]
      have hhd1 := lcoeff_pow hhle (d' - 1)
      have hBhmul := lcoeff_mul_le hhd1.1 hBhle
      have hF'sum : ((d' - 1 : ℕ) : ℤ) * (e : ℤ) + ((F + r * D + m : ℕ) : ℤ) =
          ((F' + r * D + m : ℕ) : ℤ) := by
        dsimp only [F']; push_cast; ring
      have hBh₀' : BL h₀' = BL (h ^ d') - LaurentPolynomial.C (C c_can) * BL R_c := by
        dsimp only [h₀']; rw [hBL_sub, hBL_Cmul]
      have hBRc_zero_ge : ∀ n : ℤ, ((F' + r * D + m : ℕ) : ℤ) ≤ n → (BL R_c).coeff n = 0 :=
        fun n hn => hBRcle n (by omega)
      have hBh₀'le : ∀ n : ℤ, ((F' + r * D + m : ℕ) : ℤ) < n → (BL h₀').coeff n = 0 := by
        intro n hn
        rw [hBh₀', hBh_d', AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          lcoeff_C_mul, lcoeff_C_mul, hBhmul.1 n (by omega), hBRc_zero_ge n hn.le,
          mul_zero, mul_zero, sub_self]
      have hBh₀'c : (BL h₀').coeff ((F' + r * D + m : ℕ) : ℤ) =
          C ((d' : K) * ch ^ (d' - 1) * μ₀ * cH ^ ((F + r * D) / G)) *
            H' ^ ((F' + r * D) / G') := by
        rw [hBh₀', hBh_d', AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          lcoeff_C_mul, lcoeff_C_mul, hBRc_zero_ge _ (le_refl _), mul_zero, sub_zero,
          ← hF'sum, hBhmul.2, hhd1.2, hhH', hBhc, hHpow, mul_pow, ← map_pow, ← pow_mul,
          mul_comm (e / G') (d' - 1), hF'div, pow_add]
        simp only [map_mul]; ring
      exact ih G' hG'lt F' S' H' hG'pos (hG'dvd.trans hGD) hF'pos hG'F' hS'gt hH'0
        ⟨α * cH ^ (r * (D / G)), β * cH ^ (s * (D / G)),
          mul_ne_zero hα (pow_ne_zero _ hcH), mul_ne_zero hβ (pow_ne_zero _ hcH),
          hPlc', hQlc'⟩
        hrep'
        ⟨h₀', (d' : K) * ch ^ (d' - 1) * μ₀ * cH ^ ((F + r * D) / G), d' * e - 1,
          mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
            (pow_ne_zero _ hch)) hμ₀) (pow_ne_zero _ hcH),
          by omega, hh₀'le, hBh₀'le, hBh₀'c,
          linvB_sub (linvB_pow hhinv d') (linvB_C_C_mul c_can hRcinv)⟩

/-- Complete crossing-edge cascade and exact linear ODE with degree, trailing degree,
root multiplicities, and B-periodicity. -/
lemma crossing_edge_ode (p q : K[X][X]) (d : K) (r s A B m D u i k γ : ℕ) (x : K)
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hAB : m + B = A) (hm : 0 < m) (hB : 0 < B) (hcopAB : Nat.Coprime A B) (hAD : A ≤ D)
    (hDku : D * k = m * u) (hγ : D < m * γ) (hu4 : 4 ≤ u) (hx : x ≠ 0) (hi0 : 0 < i)
    (hp_bnd : ∀ a b : ℕ, (p.coeff a).coeff b ≠ 0 → A * a ≤ r * D + B * b)
    (hq_bnd : ∀ a b : ℕ, (q.coeff a).coeff b ≠ 0 → A * a ≤ s * D + B * b)
    (hd : d ≠ 0) :
    let δ : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    let W := fun (A B D z : ℕ) (f : K[X][X]) =>
      f.sum fun i b => b.sum fun j c =>
        if (A : ℚ) * i + (-(B : ℚ)) * j = ↑(z * D : ℕ) then monomial i c else 0
    (W A B D r p).natDegree = r * u → (W A B D r p).natTrailingDegree = r * i →
    (taylor x (W A B D r p)).natTrailingDegree = r * γ →
    (W A B D s q).natDegree = s * u →
    δ p * q.derivative - p.derivative * δ q = C (C d) →
    ∃ (G : ℕ) (H ht : K[X]) (α β C₁ : K),
      0 < G ∧ G ∣ D ∧ H ≠ 0 ∧ ht ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ C₁ ≠ 0 ∧
      W A B D r p = C α * H ^ (r * (D / G)) ∧
      W A B D s q = C β * H ^ (s * (D / G)) ∧
      D * H.natDegree = G * u ∧ D * H.natTrailingDegree = G * i ∧
      D * H.rootMultiplicity x = G * γ ∧
      (m : K[X]) * H.derivative * ht - (G : K[X]) * H * ht.derivative = C C₁ * H ∧
      ht.natDegree = k ∧ ht.natTrailingDegree = 1 ∧
      (∀ ρ : K, ht.rootMultiplicity ρ ≤ 1) ∧
      (∀ ρ : K, H.IsRoot ρ → ht.rootMultiplicity ρ = 1 ∧ m * H.rootMultiplicity ρ ≠ G) ∧
      (∀ a : ℕ, ht.coeff a ≠ 0 → a % B = 1 % B) := by
  intro δ W hWp_deg hWp_ord hWp_x hWq_deg hj
  classical
  let φy : K[X] →+* LaurentPolynomial (K[X]) :=
    Polynomial.eval₂RingHom (LaurentPolynomial.C.comp Polynomial.C)
      (LaurentPolynomial.T (-(B : ℤ)))
  let Φ : K[X][X] →+* LaurentPolynomial (K[X]) :=
    Polynomial.eval₂RingHom φy (LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (A : ℤ))
  let Dx := fun Z : LaurentPolynomial (K[X]) =>
    AddMonoidAlgebra.ofCoeff (Z.coeff.mapRange Polynomial.derivative Polynomial.derivative_zero)
  let ET := fun Z : LaurentPolynomial (K[X]) =>
    Z.coeff.sum fun k c => LaurentPolynomial.C ((k : K[X]) * c) * LaurentPolynomial.T k
  let BL := fun Z : LaurentPolynomial (K[X]) => Dx (Φ p) * ET Z - ET (Φ p) * Dx Z
  let invB := fun Z : LaurentPolynomial (K[X]) =>
    ∀ (n : ℤ) (a : ℕ), (Z.coeff n).coeff a ≠ 0 → (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - n
  have hD : 0 < D := by omega
  have hWp_eq : (Φ p).coeff ((r * D : ℕ) : ℤ) = W A B D r p := lphi_coeff_W A B D r p
  have hWq_eq : (Φ q).coeff ((s * D : ℕ) : ℤ) = W A B D s q := lphi_coeff_W A B D s q
  have hPle : ∀ n : ℤ, ((r * D : ℕ) : ℤ) < n → (Φ p).coeff n = 0 := lphi_le_deg A B D r p hp_bnd
  have hQle : ∀ n : ℤ, ((s * D : ℕ) : ℤ) < n → (Φ q).coeff n = 0 := lphi_le_deg A B D s q hq_bnd
  have hPinv : invB (Φ p) := lphi_invB A B p
  have hQinv : invB (Φ q) := lphi_invB A B q
  have hWpnz : W A B D r p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < (W A B D r p).natDegree by
    rw [hWp_deg]; exact Nat.mul_pos (by omega) (by omega))
  have hWqnz : W A B D s q ≠ 0 := ne_zero_of_natDegree_gt (show 0 < (W A B D s q).natDegree by
    rw [hWq_deg]; exact Nat.mul_pos (by omega) (by omega))
  have hPnz : (Φ p).coeff ((r * D : ℕ) : ℤ) ≠ 0 := hWp_eq.symm ▸ hWpnz
  have hQnz : (Φ q).coeff ((s * D : ℕ) : ℤ) ≠ 0 := hWq_eq.symm ▸ hWqnz
  have hBLq : BL (Φ q) = LaurentPolynomial.C (C ((B : K) * d)) * LaurentPolynomial.T (m : ℤ) := by
    have h1 := lbracket_phi A B m hAB p q
    change BL (Φ q) = LaurentPolynomial.C (C (B : K)) * LaurentPolynomial.T (m : ℤ) *
      Φ (δ p * q.derivative - p.derivative * δ q) at h1
    rw [h1, hj]
    have hΦc : Φ (C (C d)) = LaurentPolynomial.C (C d) := by simp [Φ, φy]
    rw [hΦc, mul_right_comm, ← map_mul, ← map_mul]
  have hBLp : BL (Φ p) = 0 := by dsimp only [BL]; ring
  -- Deduce (W q)^r = C c_e * (W p)^s from BL (Φ q) having degree m < (r + s) * D
  have hm_lt : (m : ℤ) < ((r * D : ℕ) : ℤ) + ((s * D : ℕ) : ℤ) := by
    have : 4 * D ≤ (r + s) * D := Nat.mul_le_mul_right D (by omega)
    have : (r + s) * D = r * D + s * D := Nat.add_mul r s D
    omega
  have htop_pq := (lbracket_top hPle hQle).2
  change (BL (Φ q)).coeff (((r * D : ℕ) : ℤ) + ((s * D : ℕ) : ℤ)) = _ at htop_pq
  have hBLq_top0 : (BL (Φ q)).coeff (((r * D : ℕ) : ℤ) + ((s * D : ℕ) : ℤ)) = 0 := by
    rw [hBLq, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg (by omega)]
  have hcsD : (((s * D : ℕ) : ℤ) : K[X]) = (s : K[X]) * (D : K[X]) := by push_cast; ring
  have hcrD : (((r * D : ℕ) : ℤ) : K[X]) = (r : K[X]) * (D : K[X]) := by push_cast; ring
  rw [hBLq_top0, hWp_eq, hWq_eq, hcsD, hcrD] at htop_pq
  have hcross_pq : (s : K[X]) * (W A B D r p).derivative * W A B D s q =
      (r : K[X]) * W A B D r p * (W A B D s q).derivative := by
    apply mul_left_cancel₀ (show (D : K[X]) ≠ 0 from Nat.cast_ne_zero.mpr hD.ne')
    linear_combination -htop_pq
  obtain ⟨c_e, hc_e, htop_e⟩ := aligned_powers (n := r) (m := s) hWpnz hWqnz
    (by omega) (by omega) hcross_pq
  obtain ⟨H0, α0, β0, hH0, hα0, hβ0, hWp0, hWq0⟩ := coprime_root_extract
    hWpnz hWqnz hc_e (by omega) (by omega) hcop htop_e
  have hrs_gt : r + s < r * s := by
    have h1 : 2 ≤ (r - 1) * (s - 1) := by
      by_contra! hle
      have hr1 : 1 ≤ r - 1 := by omega
      have hs1 : 1 ≤ s - 1 := by omega
      have hr2 : r = 2 := by
        by_contra hne
        have : 2 * 1 ≤ (r - 1) * (s - 1) := Nat.mul_le_mul (by omega) hs1
        omega
      have hs2 : s = 2 := by
        by_contra hne
        have : 1 * 2 ≤ (r - 1) * (s - 1) := Nat.mul_le_mul hr1 (by omega)
        omega
      rw [hr2, hs2] at hcop
      exact absurd hcop (by decide)
    have h2 : (r - 1) * (s - 1) + r + s = r * s + 1 := by
      zify [show 1 ≤ r by omega, show 1 ≤ s by omega]; ring
    omega
  have hrules : (∀ F G, BL (F + G) = BL F + BL G) ∧
      (∀ F G, BL (F - G) = BL F - BL G) ∧
      (∀ F G, BL (F * G) = BL F * G + F * BL G) ∧
      (∀ (c : K) (F : LaurentPolynomial (K[X])),
        BL (LaurentPolynomial.C (C c) * F) = LaurentPolynomial.C (C c) * BL F) ∧
      (∀ (F : LaurentPolynomial (K[X])) (n : ℕ),
        BL (F ^ n) = LaurentPolynomial.C (C (n : K)) * F ^ (n - 1) * BL F) :=
    lbracket_rules (Φ p)
  obtain ⟨_, hBL_sub, hBL_mul, hBL_Cmul, hBL_pow⟩ := hrules
  let F0 := (r * s - r - s) * D
  let S0 := (r + s) * D
  have hF0pos : 0 < F0 := Nat.mul_pos (by omega) hD
  have hS0gt : m < S0 := by
    have : 4 * D ≤ S0 := Nat.mul_le_mul_right D (by omega)
    omega
  have hFS0 : F0 + S0 = r * s * D := by
    dsimp only [F0, S0]; rw [← Nat.add_mul]; congr 1; omega
  have hrep0 : ∀ M : ℕ, F0 < M → D ∣ M →
      ∃ (R : LaurentPolynomial (K[X])) (lam : K), lam ≠ 0 ∧
        (∀ n : ℤ, (M : ℤ) < n → R.coeff n = 0) ∧
        R.coeff (M : ℤ) = C lam * H0 ^ (M / D) ∧
        (∀ n : ℤ, ((M + r * D + m : ℕ) : ℤ) < n + (S0 : ℤ) → (BL R).coeff n = 0) ∧
        invB R := by
    intro M hMF0 hDM
    have hMdiv : r * s < M / D + r + s := by
      have : F0 < (M / D) * D := by rwa [Nat.div_mul_cancel hDM]
      have hlt' := Nat.lt_of_mul_lt_mul_right this
      omega
    obtain ⟨u0, v0, huv0⟩ := frobenius_semigroup (by omega) (by omega) hcop hMdiv
    let R := (Φ p) ^ u0 * (Φ q) ^ v0
    have hpu := lcoeff_pow hPle u0
    have hqv := lcoeff_pow hQle v0
    have hRmul := lcoeff_mul_le hpu.1 hqv.1
    have hMsum : (u0 : ℤ) * ((r * D : ℕ) : ℤ) + (v0 : ℤ) * ((s * D : ℕ) : ℤ) = (M : ℤ) := by
      have h1 : u0 * (r * D) + v0 * (s * D) = M := by
        rw [show u0 * (r * D) + v0 * (s * D) = (u0 * r + v0 * s) * D by ring,
          ← huv0, Nat.div_mul_cancel hDM]
      exact_mod_cast h1
    have hRle : ∀ n : ℤ, (M : ℤ) < n → R.coeff n = 0 := fun n hn => hRmul.1 n (by omega)
    have hRc : R.coeff (M : ℤ) = C (α0 ^ u0 * β0 ^ v0) * H0 ^ (M / D) := by
      rw [← hMsum, hRmul.2, hpu.2, hqv.2, hWp_eq, hWq_eq, hWp0, hWq0, mul_pow, mul_pow,
        ← map_pow, ← map_pow, ← pow_mul, ← pow_mul, huv0, pow_add]
      simp only [map_mul]; ring
    have hBR : BL R = LaurentPolynomial.C (C ((v0 : K) * (B : K) * d)) *
        LaurentPolynomial.T (m : ℤ) * ((Φ p) ^ u0 * (Φ q) ^ (v0 - 1)) := by
      dsimp only [R]
      rw [hBL_mul, hBL_pow, hBL_pow, hBLp, hBLq]
      simp only [mul_zero, zero_mul, zero_add, map_mul]
      ring
    have hBRle : ∀ n : ℤ, ((M + r * D + m : ℕ) : ℤ) < n + (S0 : ℤ) → (BL R).coeff n = 0 := by
      intro n hn
      rw [hBR]
      by_cases hv0 : v0 = 0
      · rw [hv0]; simp
      · have hqv1 := lcoeff_pow hQle (v0 - 1)
        have hmul1 := lcoeff_mul_le hpu.1 hqv1.1
        rw [mul_assoc, lcoeff_C_mul, lcoeff_T_mul]
        have hM1 : M = u0 * (r * D) + v0 * (s * D) := by
          rw [show u0 * (r * D) + v0 * (s * D) = (u0 * r + v0 * s) * D by ring,
            ← huv0, Nat.div_mul_cancel hDM]
        have hv1 : (v0 - 1) * (s * D) + s * D = v0 * (s * D) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)]
        have hv1Z : ((v0 - 1 : ℕ) : ℤ) * ((s * D : ℕ) : ℤ) + ((s * D : ℕ) : ℤ) =
            (v0 : ℤ) * ((s * D : ℕ) : ℤ) := by exact_mod_cast hv1
        have hS0Z : (S0 : ℤ) = ((r * D : ℕ) : ℤ) + ((s * D : ℕ) : ℤ) := by
          dsimp only [S0]; push_cast; ring
        rw [hmul1.1 (n - (m : ℤ)) (by omega), mul_zero]
    exact ⟨R, α0 ^ u0 * β0 ^ v0, mul_ne_zero (pow_ne_zero u0 hα0) (pow_ne_zero v0 hβ0),
      hRle, hRc, hBRle, linvB_mul (linvB_pow hPinv u0) (linvB_pow hQinv v0)⟩
  have hseed0 : ∃ (h₀ : LaurentPolynomial (K[X])) (μ₀ : K) (e₀ : ℕ), μ₀ ≠ 0 ∧ e₀ < F0 + S0 ∧
      (∀ n : ℤ, (e₀ : ℤ) < n → h₀.coeff n = 0) ∧
      (∀ n : ℤ, ((F0 + r * D + m : ℕ) : ℤ) < n → (BL h₀).coeff n = 0) ∧
      (BL h₀).coeff ((F0 + r * D + m : ℕ) : ℤ) = C μ₀ * H0 ^ ((F0 + r * D) / D) ∧
      invB h₀ := by
    let h₀ := (Φ q) ^ r - LaurentPolynomial.C (C c_e) * (Φ p) ^ s
    have hqr := lcoeff_pow hQle r
    have hps := lcoeff_pow hPle s
    have hrsD_pos : 0 < r * s * D := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hD
    have hh₀le : ∀ n : ℤ, ((r * s * D - 1 : ℕ) : ℤ) < n → h₀.coeff n = 0 := by
      intro n hn
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, lcoeff_C_mul]
      rcases lt_or_eq_of_le (show ((r * s * D : ℕ) : ℤ) ≤ n by omega) with hgt | rfl
      · rw [hqr.1 n (by push_cast at hgt ⊢; linarith),
          hps.1 n (by push_cast at hgt ⊢; linarith), mul_zero, sub_self]
      · have h1 : ((r * s * D : ℕ) : ℤ) = (r : ℤ) * ((s * D : ℕ) : ℤ) := by push_cast; ring
        have h2 : ((r * s * D : ℕ) : ℤ) = (s : ℤ) * ((r * D : ℕ) : ℤ) := by push_cast; ring
        rw [h1, hqr.2, ← h1, h2, hps.2, hWp_eq, hWq_eq, htop_e, sub_self]
    have hBh₀ : BL h₀ = LaurentPolynomial.C (C ((r : K) * (B : K) * d)) *
        LaurentPolynomial.T (m : ℤ) * (Φ q) ^ (r - 1) := by
      dsimp only [h₀]
      rw [hBL_sub, hBL_Cmul, hBL_pow, hBL_pow, hBLp, hBLq]
      simp only [mul_zero, sub_zero, map_mul]
      ring
    have hFrD : F0 + r * D = (r - 1) * (s * D) := by
      dsimp only [F0]
      have h1 : (r - 1) * s = r * s - s := by rw [Nat.sub_mul, one_mul]
      rw [← mul_assoc, h1, ← Nat.add_mul]; congr 1; omega
    have hFrD_div : (F0 + r * D) / D = (r - 1) * s := by
      rw [hFrD, ← mul_assoc, Nat.mul_div_cancel _ hD]
    have hqr1 := lcoeff_pow hQle (r - 1)
    have hBh₀le : ∀ n : ℤ, ((F0 + r * D + m : ℕ) : ℤ) < n → (BL h₀).coeff n = 0 := by
      intro n hn
      rw [hBh₀, mul_assoc, lcoeff_C_mul, lcoeff_T_mul]
      have hFrDZ : ((r - 1 : ℕ) : ℤ) * ((s * D : ℕ) : ℤ) = ((F0 + r * D : ℕ) : ℤ) := by
        exact_mod_cast hFrD.symm
      rw [hqr1.1 (n - (m : ℤ)) (by omega), mul_zero]
    have hBh₀c : (BL h₀).coeff ((F0 + r * D + m : ℕ) : ℤ) =
        C ((r : K) * (B : K) * d * β0 ^ (r - 1)) * H0 ^ ((F0 + r * D) / D) := by
      rw [hBh₀, mul_assoc, lcoeff_C_mul, lcoeff_T_mul]
      have hidx : ((F0 + r * D + m : ℕ) : ℤ) - (m : ℤ) =
          ((r - 1 : ℕ) : ℤ) * ((s * D : ℕ) : ℤ) := by
        have : (r - 1) * (s * D) = F0 + r * D := hFrD.symm
        omega
      rw [hidx, hqr1.2, hWq_eq, hWq0, mul_pow, ← map_pow, ← pow_mul, hFrD_div, mul_comm s (r - 1)]
      simp only [map_mul]; ring
    refine ⟨h₀, (r : K) * (B : K) * d * β0 ^ (r - 1), r * s * D - 1,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr hB.ne')) hd) (pow_ne_zero _ hβ0),
      by omega, hh₀le, hBh₀le, hBh₀c,
      linvB_sub (linvB_pow hQinv r) (linvB_C_C_mul c_e (linvB_pow hPinv s))⟩
  obtain ⟨G, H, ht, α, β, C₁, U, hG, hGD, hH, hht, hα, hβ, hC₁, hWpH, hWqH, hode, hsq, hmr,
      hinv_prod⟩ :=
    crossing_cascade_ind (Φ p) (Φ q) r s A B m D hr hs hm hD hPle hPnz D F0 S0 H0 hD (dvd_refl D)
      hF0pos (dvd_mul_left D _) hS0gt hH0
      ⟨α0, β0, hα0, hβ0, by rw [hWp_eq, Nat.div_self hD, mul_one]; exact hWp0,
        by rw [hWq_eq, Nat.div_self hD, mul_one]; exact hWq0⟩
      hrep0 hseed0
  rw [hWp_eq] at hWpH
  rw [hWq_eq] at hWqH
  have hrm_pow : ∀ (n : ℕ) (ρ : K), (H ^ n).rootMultiplicity ρ = n * H.rootMultiplicity ρ := by
    intro n ρ
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hH) hH), ih]; ring
  have hDG_pos : 0 < D / G := Nat.div_pos (Nat.le_of_dvd hD hGD) hG
  have hD_Hdeg : D * H.natDegree = G * u := by
    have h1 := congrArg natDegree hWpH
    rw [hWp_deg, natDegree_C_mul hα, natDegree_pow] at h1
    have h2 : u = (D / G) * H.natDegree :=
      Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) (by rw [h1, mul_assoc])
    rw [h2, ← mul_assoc, Nat.mul_div_cancel' hGD]
  have hD_Hord : D * H.natTrailingDegree = G * i := by
    have h1 := congrArg natTrailingDegree hWpH
    rw [hWp_ord, order_scalar (pow_ne_zero _ hH) hα, order_power H hH] at h1
    have h2 : i = (D / G) * H.natTrailingDegree :=
      Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) (by rw [h1, mul_assoc])
    rw [h2, ← mul_assoc, Nat.mul_div_cancel' hGD]
  have hD_Hx : D * H.rootMultiplicity x = G * γ := by
    have h1 : (W A B D r p).rootMultiplicity x = r * γ := by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply, hWp_x]
    rw [hWpH, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ hH)),
      rootMultiplicity_C, zero_add, hrm_pow] at h1
    have h2 : γ = (D / G) * H.rootMultiplicity x :=
      Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) (by rw [← h1, mul_assoc])
    rw [h2, ← mul_assoc, Nat.mul_div_cancel' hGD]
  have hH0root : H.IsRoot 0 := by
    rw [← rootMultiplicity_pos hH, rootMultiplicity_eq_natTrailingDegree']
    by_contra! h0
    have : H.natTrailingDegree = 0 := by omega
    rw [this, mul_zero] at hD_Hord
    have : 0 < G * i := Nat.mul_pos hG hi0
    omega
  have hHxroot : H.IsRoot x := by
    rw [← rootMultiplicity_pos hH]
    by_contra! h0
    have : H.rootMultiplicity x = 0 := by omega
    rw [this, mul_zero] at hD_Hx
    have : 0 < G * γ := Nat.mul_pos hG (by nlinarith)
    omega
  have hht_ord : ht.natTrailingDegree = 1 := by
    rw [← rootMultiplicity_eq_natTrailingDegree']
    exact (hmr 0 hH0root).1
  have hht_deg_ne1 : ht.natDegree ≠ 1 := by
    have h0b : ht.IsRoot 0 := (rootMultiplicity_pos hht).mp (by rw [(hmr 0 hH0root).1]; omega)
    have hxb : ht.IsRoot x := (rootMultiplicity_pos hht).mp (by rw [(hmr x hHxroot).1]; omega)
    have h2 : 2 ≤ ht.roots.toFinset.card := by
      have hsub : ({0, x} : Finset K) ⊆ ht.roots.toFinset := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Multiset.mem_toFinset, mem_roots hht]
        rcases hz with rfl | rfl <;> assumption
      exact (Finset.card_pair (Ne.symm hx)) ▸ Finset.card_le_card hsub
    have hcard := (Multiset.toFinset_card_le ht.roots).trans (card_roots' ht)
    omega
  have hht_deg : ht.natDegree = k := by
    have hdich := ode_degree_dichotomy hH hht hC₁ hode
    have hmg := hdich.resolve_left hht_deg_ne1
    have hGDk : G * (D * ht.natDegree) = G * (D * k) := by
      calc G * (D * ht.natDegree) = D * (G * ht.natDegree) := by ring
        _ = D * (m * H.natDegree) := by rw [← hmg]
        _ = m * (D * H.natDegree) := by ring
        _ = m * (G * u) := by rw [hD_Hdeg]
        _ = G * (m * u) := by ring
        _ = G * (D * k) := by rw [hDku]
    exact Nat.eq_of_mul_eq_mul_left hD (Nat.eq_of_mul_eq_mul_left hG hGDk)
  -- Derive B-periodicity of ht
  have hHper : ∀ a : ℕ, H.coeff a ≠ 0 → a % B = H.natDegree % B := by
    have hpow_per : ∀ a : ℕ, (H ^ (r * (D / G))).coeff a ≠ 0 →
        a % B = (r * (D / G) * H.natDegree) % B := by
      have hinvH : ∀ a : ℕ, (H ^ (r * (D / G))).coeff a ≠ 0 →
          (B : ℤ) ∣ (A : ℤ) * (a : ℤ) - ((r * D : ℕ) : ℤ) := by
        intro a ha
        apply hPinv ((r * D : ℕ) : ℤ) a
        rw [hWp_eq, hWpH, coeff_C_mul]
        exact mul_ne_zero hα ha
      have h1 := lsupp_periodic_of_invB hB hcopAB (pow_ne_zero _ hH) hinvH
      rwa [natDegree_pow] at h1
    exact support_periodic_of_pow hH (Nat.mul_pos (by omega) hDG_pos) hB hpow_per
  have hht_per : ∀ a : ℕ, ht.coeff a ≠ 0 → a % B = 1 % B := by
    have hHUper : ∀ a : ℕ, (H ^ U).coeff a ≠ 0 → a % B = (H ^ U).natDegree % B := by
      rw [natDegree_pow]
      exact support_periodic_pow hH hHper U
    have hprod_per : ∀ a : ℕ, (H ^ U * ht).coeff a ≠ 0 →
        a % B = ((H ^ U).natDegree + ht.natDegree) % B := by
      have h1 := lsupp_periodic_of_invB hB hcopAB (mul_ne_zero (pow_ne_zero U hH) hht) hinv_prod
      rwa [natDegree_mul (pow_ne_zero U hH) hht] at h1
    have hht_deg_per := support_periodic_of_mul (pow_ne_zero U hH) hht hB hHUper hprod_per
    have h1nz : ht.coeff 1 ≠ 0 := by
      rw [← hht_ord]; exact trailingCoeff_nonzero_iff_nonzero.mpr hht
    have h1mod : 1 % B = ht.natDegree % B := hht_deg_per 1 h1nz
    intro a ha
    exact (hht_deg_per a ha).trans h1mod.symm
  exact ⟨G, H, ht, α, β, C₁, hG, hGD, hH, hht, hα, hβ, hC₁, hWpH, hWqH,
    hD_Hdeg, hD_Hord, hD_Hx, hode, hht_deg, hht_ord, hsq, hmr, hht_per⟩

end CrossingCascade

/-- Hypothesis H1: Monomial top leading coefficients (Newton polygon inside [0, r*t] x [0, r*T])
plus the exact crossing-edge linear ODE, squarefreeness, and B-periodicity. -/
def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K],
  let δ : Derivation K K[X][X] K[X][X] :=
    PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
  let μ := @rootMultiplicity K _
  ∀ (p q : K[X][X]) (d : K) (r s t T A B m D u v i j k l γ : ℕ) (x : K),
  let W := fun (z : ℕ) (f : K[X][X]) =>
    f.sum fun a b => b.sum fun c e =>
      if (A : ℤ)*a - (B : ℤ)*c = ↑(z*D : ℕ) then monomial a e else 0
  1 < r → 1 < s → Nat.Coprime r s → p.natDegree = r*t → q.natDegree = s*t →
  (∀ h, (p.coeff h).natDegree ≤ r*T) → (∀ h, (q.coeff h).natDegree ≤ s*T) →
  m+B = A → 0 < m → 0 < B → Nat.Coprime A B → A ≤ D →
  u < v → j < i → A*u = D+B*v → A*i = D+B*j →
  u ≤ t → v ≤ T → t < T → 3 ≤ Nat.gcd t T → D ∣ m*t → D ∣ m*T →
  2 ≤ k → D*k = m*u → D*l = m*v → D ≠ 2*m →
  D < m*γ → D+A*(B*γ) ≤ A*u → (¬ Nat.Coprime D γ ∨ D+γ < m*γ) →
  4 ≤ u → 16 ≤ u+v → x ≠ 0 →
  (∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
    (f.coeff (z*u)).coeff (z*v) ≠ 0 ∧ (f.coeff (z*i)).coeff (z*j) ≠ 0 ∧
    ∀ a b : ℕ, (f.coeff a).coeff b ≠ 0 → A*a ≤ z*D+B*b) →
  (∃ cp cq : K, cp ≠ 0 ∧ cq ≠ 0 ∧
    p.leadingCoeff = C cp*X^(r*T) ∧ q.leadingCoeff = C cq*X^(s*T)) →
  (∃ (G : ℕ) (H h : K[X]) (α β C₁ : K),
    0 < G ∧ G ∣ D ∧ C₁ ≠ 0 ∧ W r p = C α*H^(r*(D/G)) ∧ W s q = C β*H^(s*(D/G)) ∧
    D*H.natDegree = G*u ∧ D*H.natTrailingDegree = G*i ∧ D*μ x H = G*γ ∧
    (m : K[X])*H.derivative*h - (G : K[X])*H*h.derivative = C C₁*H ∧
    h.natDegree = k ∧ h.natTrailingDegree = 1 ∧ (∀ ρ, μ ρ h ≤ 1) ∧
    (∀ ρ, H.IsRoot ρ → μ ρ h = 1 ∧ m*μ ρ H ≠ G) ∧
    (∀ a, h.coeff a ≠ 0 → a % B = 1 % B)) →
  d ≠ 0 → δ p*q.derivative - p.derivative*δ q ≠ C (C d)

/-- Hypothesis H2: Multi-root top leading coefficients with 2 ≤ g and BOTH exact linear ODEs
(vertical right edge and crossing edge) with squarefree remainders and B-periodicity. -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K],
  let δ : Derivation K K[X][X] K[X][X] :=
    PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
  let μ := @rootMultiplicity K _
  ∀ (p q : K[X][X]) (d : K) (r s t T A B m D u v i j k l γ : ℕ) (x : K),
  let lp := p.leadingCoeff
  let lq := q.leadingCoeff
  let W := fun (z : ℕ) (f : K[X][X]) =>
    f.sum fun a b => b.sum fun c e =>
      if (A : ℤ)*a - (B : ℤ)*c = ↑(z*D : ℕ) then monomial a e else 0
  1 < r → 1 < s → Nat.Coprime r s → p.natDegree = r*t → q.natDegree = s*t →
  (∀ h, (p.coeff h).natDegree ≤ lp.natDegree) → (∀ h, (q.coeff h).natDegree ≤ lq.natDegree) →
  m+B = A → 0 < m → 0 < B → Nat.Coprime A B → A ≤ D →
  u < v → j < i → A*u = D+B*v → A*i = D+B*j →
  u ≤ t → v ≤ T → t < T → 3 ≤ Nat.gcd t T → D ∣ m*t → D ∣ m*T →
  2 ≤ k → D*k = m*u → D*l = m*v → D ≠ 2*m →
  D < m*γ → D+A*(B*γ) ≤ A*u → (¬ Nat.Coprime D γ ∨ D+γ < m*γ) →
  4 ≤ u → 16 ≤ u+v → x ≠ 0 →
  (∀ (f : K[X][X]) (z : ℕ), (f = p ∧ z = r) ∨ (f = q ∧ z = s) →
    (f.coeff (z*u)).coeff (z*v) ≠ 0 ∧ (f.coeff (z*i)).coeff (z*j) ≠ 0 ∧
    ∀ a b : ℕ, (f.coeff a).coeff b ≠ 0 → A*a ≤ z*D+B*b) →
  (∃ (g G : ℕ) (P b H h : K[X]) (α₀ β₀ C₀ α β C₁ : K),
    2 ≤ g ∧ g ∣ t ∧ t*P.natTrailingDegree = g*T ∧ C₀ ≠ 0 ∧
    P.natTrailingDegree < P.natDegree ∧ P.natDegree = g*b.natDegree ∧
    lp = C α₀*P^(r*(t/g)) ∧ lq = C β₀*P^(s*(t/g)) ∧
    P.derivative*b - (g : K[X])*P*b.derivative = C C₀*P ∧
    (∀ ρ, μ ρ b ≤ 1) ∧ (∀ ρ, P.IsRoot ρ → μ ρ b = 1 ∧ μ ρ P ≠ g) ∧
    0 < G ∧ G ∣ D ∧ C₁ ≠ 0 ∧ W r p = C α*H^(r*(D/G)) ∧ W s q = C β*H^(s*(D/G)) ∧
    D*H.natDegree = G*u ∧ D*H.natTrailingDegree = G*i ∧ D*μ x H = G*γ ∧
    (m : K[X])*H.derivative*h - (G : K[X])*H*h.derivative = C C₁*H ∧
    h.natDegree = k ∧ h.natTrailingDegree = 1 ∧ (∀ ρ, μ ρ h ≤ 1) ∧
    (∀ ρ, H.IsRoot ρ → μ ρ h = 1 ∧ m*μ ρ H ≠ G) ∧
    (∀ a, h.coeff a ≠ 0 → a % B = 1 % B)) →
  d ≠ 0 → δ p*q.derivative - p.derivative*δ q ≠ C (C d)

theorem main : H1 → H2 →
    OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1.H2 := by
  intro hmono hmulti K _ _ _ δ W p q d r s t T A B m D u v i j k l γ x
    hr hs hcop hp hq hpT hqT hpbox hqbox hAB hm hB hcopAB hAD huv hji hu hi
    hut hvT htT hgcd hdt hdT hk hku hlv hD hγ hw hgap hu4 hsum hx hedge hroot
    c hc htop h e b _he0 helt _hstrict _hgrid _hpow hd hj
  have ht : 0 < t := by omega
  have hi0 : 0 < i := by
    by_contra! hi_le
    have : i = 0 := by omega
    rw [this, mul_zero] at hi
    omega
  obtain ⟨_, _, hp_bnd⟩ := hedge p r (.inl ⟨rfl, rfl⟩)
  obtain ⟨_, _, hq_bnd⟩ := hedge q s (.inr ⟨rfl, rfl⟩)
  obtain ⟨hWp_deg, hWp_ord, hWp_x⟩ := hroot p r (.inl ⟨rfl, rfl⟩)
  obtain ⟨hWq_deg, _, _⟩ := hroot q s (.inr ⟨rfl, rfl⟩)
  obtain ⟨G, H, ht_c, α, β, C₁, hG, hGD, _hH, _hht, _hα, _hβ, hC₁, hWpH, hWqH,
      hD_Hdeg, hD_Hord, hD_Hx, hode_c, hht_deg, hht_ord, hsq_c, hmr_c, hper_c⟩ :=
    crossing_edge_ode p q d r s A B m D u i k γ x hr hs hcop hAB hm hB hcopAB hAD
      hku hγ hu4 hx hi0 hp_bnd hq_bnd hd hWp_deg hWp_ord hWp_x hWq_deg hj
  have hWeq (z : ℕ) (f : K[X][X]) :
      (f.sum fun a b => b.sum fun c e =>
        if (A : ℤ) * a - (B : ℤ) * c = ↑(z * D : ℕ) then monomial a e else 0) = W A B D z f :=
    (lphi_coeff A B f ((z * D : ℕ) : ℤ)).symm.trans (lphi_coeff_W A B D z f)
  change W A B D r p = _ at hWpH
  change W A B D s q = _ at hWqH
  rw [← hWeq r p] at hWpH
  rw [← hWeq s q] at hWqH
  rcases vertical_edge_ode_split p q d c r s t T hr hs hcop ht htT hp hq hpT hqT
      hc htop helt hd hj with ⟨cp, cq, hcp, hcq, hplc, hqlc⟩ |
      ⟨g, P0, bt, α₀, β₀, C₀, hg2, hgt, _htgT, hP0, _hbt, hα₀, _hβ₀, hC₀, hP0lt, hP0deg,
        hplc, hqlc, hode_v, hsq_v, hmr_v⟩
  · have hpbox' : ∀ h, (p.coeff h).natDegree ≤ r * T := fun h => by
      have h1 := hpbox h
      rwa [hplc, natDegree_C_mul hcp, natDegree_X_pow] at h1
    have hqbox' : ∀ h, (q.coeff h).natDegree ≤ s * T := fun h => by
      have h1 := hqbox h
      rwa [hqlc, natDegree_C_mul hcq, natDegree_X_pow] at h1
    exact hmono p q d r s t T A B m D u v i j k l γ x
      hr hs hcop hp hq hpbox' hqbox' hAB hm hB hcopAB hAD huv hji hu hi
      hut hvT htT hgcd hdt hdT hk hku hlv hD hγ hw hgap hu4 hsum hx hedge
      ⟨cp, cq, hcp, hcq, hplc, hqlc⟩
      ⟨G, H, ht_c, α, β, C₁, hG, hGD, hC₁, hWpH, hWqH, hD_Hdeg, hD_Hord, hD_Hx,
        hode_c, hht_deg, hht_ord, hsq_c, hmr_c, hper_c⟩
      hd hj
  · have htP0 : t * P0.natTrailingDegree = g * T := by
      have h1 := congrArg natTrailingDegree hplc
      rw [hpT, OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1.order_scalar
        (pow_ne_zero _ hP0) hα₀,
        OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1.order_power
          P0 hP0] at h1
      have h2 : T = (t / g) * P0.natTrailingDegree :=
        Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) (by rw [h1, mul_assoc])
      rw [h2, ← mul_assoc, Nat.mul_div_cancel' hgt]
    exact hmulti p q d r s t T A B m D u v i j k l γ x
      hr hs hcop hp hq hpbox hqbox hAB hm hB hcopAB hAD huv hji hu hi
      hut hvT htT hgcd hdt hdT hk hku hlv hD hγ hw hgap hu4 hsum hx hedge
      ⟨g, G, P0, bt, H, ht_c, α₀, β₀, C₀, α, β, C₁, hg2, hgt, htP0, hC₀, hP0lt, hP0deg,
        hplc, hqlc, hode_v, hsq_v, hmr_v, hG, hGD, hC₁, hWpH, hWqH, hD_Hdeg, hD_Hord, hD_Hx,
        hode_c, hht_deg, hht_ord, hsq_c, hmr_c, hper_c⟩
      hd hj

end

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1_H2_R1
