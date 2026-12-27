import OMAReductions.R_mo_105966_R1

/-!
# Algebraicity from low-degree dilation formulas at arbitrarily large primes

Credit: @PythonProgrammer77, Codex (GPT-6). The local version of Eisenstein
adapts the repository proof credited below. Source: MathOverflow 105966.

The forward direction holds with the same d for *all* series.
For the converse, H2 asks for quotient descriptions of y(X^n) in X and y,
with degrees at most Cn in X and arbitrarily small compared with n in y.
C is independent of p. No bound on the height of the minimal equation
of y is assumed, and n can depend on both the prime and the desired ratio.

Given that equation over the residue field we can clear powers of y.
Each step has a fixed cost H for this prime. Choose the ratio so small
that even (d+1)L such steps together cost less than n. Now H1 applies
to the resulting expansions in the powers of y of degree at most d.
-/

namespace OMA.R_mo_105966_R1_H2_R1
open OMA.S_mo_105966 Filter PowerSeries

/-- Transfer a common space of expansions at sparse dilations to algebraicity. -/
def H1 : Prop :=
  ∀ (f : PowerSeries ℚ) (d C : ℕ),
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      (∀ k, ¬ p ∣ (coeff k f).den) ∧ ∃ n : ℕ, ∃ hn : n ≠ 0,
        ∃ q : PowerSeries (ZMod p), q ≠ 0 ∧ ∃ g : Fin d → PowerSeries (ZMod p),
          ∀ i : Fin (d+1), q * (expand n hn (red p f))^i.val ∈
            Submodule.span (ZMod p) (Set.range fun k : Fin (C*n) × Fin d =>
              X^k.1.val * g k.2)) →
    ∃ d, AlgDegLE ℚ f d

/-- Find low-complexity quotient formulas for selected dilations of the reductions. -/
def H2 : Prop :=
  ∀ f : PowerSeries ℚ, IsRationalDiagonal f →
    (¬ ∃ P Q : Polynomial ℤ, Q.coeff 0 = 1 ∧
      ((Q.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) * f =
        ((P.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)) →
    (∃ d N : ℕ, ∀ p : ℕ, p.Prime → N < p →
      (∀ k, ¬ p ∣ (coeff k f).den) ∧ AlgDegLE (ZMod p) (red p f) d) →
    ∃ C : ℕ, ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      let y := red p f
      let V := fun a b : ℕ => Submodule.span (ZMod p)
        (Set.range fun k : Fin (a+1) × Fin (b+1) => X^k.1.val * y^k.2.val)
      ∀ M : ℕ, ∃ n L : ℕ, M*(L+1) ≤ n ∧ ∃ hn : n ≠ 0,
        ∃ u v : PowerSeries (ZMod p), v ≠ 0 ∧ u ∈ V (C*n) L ∧ v ∈ V (C*n) L ∧
          v * expand n hn y = u

section
lemma good_prime {p : ℕ} (hp : p.Prime) [Fact p.Prime] : ∃ S : Subring ℚ,
    (∀ x : ℚ, x ∈ S ↔ ¬ p ∣ x.den) ∧
      ∃ φ : S →+* ZMod p, ∀ x : S, φ x = ((x:ℚ):ZMod p) := by

  let S : Subring ℚ := {
    carrier := {r : ℚ | r.den.Coprime p}
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := by intro x hx;simpa only [Set.mem_ofPred_eq,Rat.neg_den] using hx
    add_mem' := by
      intro x y hx hy
      exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.add_den_dvd x y)
    mul_mem' := by
      intro x y hx hy
      exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.mul_den_dvd x y) }
  have hs (x : ℚ) : x ∈ S ↔ ¬p ∣ x.den := by
    change x.den.Coprime p ↔ _
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
  have hd (x : S) : ((x:ℚ).den:ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff ..).mp ((hs _).mp x.property)
  let φ : S →+* ZMod p := {
    toFun := fun x => ((x:ℚ):ZMod p)
    map_zero' := by simp
    map_one' := by simp
    map_add' := fun x y => Rat.cast_add_of_ne_zero (hd x) (hd y)
    map_mul' := fun x y => Rat.cast_mul_of_ne_zero (hd x) (hd y) }
  exact ⟨S,hs,φ,fun _ => rfl⟩

lemma misses (x : ℚ) : ∀ᶠ p : ℕ in atTop, ¬ p ∣ x.den := by
  filter_upwards [eventually_gt_atTop x.den] with p hp
  exact fun h => hp.not_ge (Nat.le_of_dvd x.den_pos h)

lemma avoids (x : ℚ) (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], (x : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop x.num.natAbs,misses x] with p hp hd
  intro h

  rw [Rat.cast_def]
  refine div_ne_zero ?_ (mt (ZMod.natCast_eq_zero_iff ..).mp hd)
  intro hz
  have := Int.natAbs_le_of_dvd_ne_zero
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz) (Rat.num_ne_zero.mpr hx)
  omega

lemma specialize {p : ℕ} [Fact p.Prime] (f : PowerSeries ℚ)
    (S : Subring ℚ) (φ : S →+* ZMod p) (hφ : ∀ x, φ x = ((x:ℚ):ZMod p))
    (g : PowerSeries S) (hg : PowerSeries.map S.subtype g = f) :
    PowerSeries.map φ g = red p f := by

  ext n
  rw [red,coeff_mk,coeff_map,hφ,← hg,coeff_map,Rat.cast_def,div_eq_mul_inv]
  rfl

end

section
open Polynomial

lemma eval_change {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : R[X][X]) (g : PowerSeries R) :
    ((F.map (mapRingHom φ)).map coeToPowerSeries.ringHom).eval (PowerSeries.map φ g) =
      PowerSeries.map φ ((F.map coeToPowerSeries.ringHom).eval g) := by
  rw [← eval_map_apply,Polynomial.map_map,Polynomial.map_map]
  have he : (coeToPowerSeries.ringHom (R:=S)).comp (mapRingHom φ) =
      (PowerSeries.map φ).comp coeToPowerSeries.ringHom := by
    apply RingHom.ext
    intro u
    change ((u.map φ):PowerSeries S) = PowerSeries.map φ (u:PowerSeries R)
    ext n
    rw [Polynomial.coeff_coe,Polynomial.coeff_map,PowerSeries.coeff_map,Polynomial.coeff_coe]
  rw [he]

lemma coeff_ok (F : ℚ[X][X]) :
    ∀ᶠ p : ℕ in atTop, ∀ i j, ¬p ∣ ((F.coeff i).coeff j).den := by
  have h (Q : ℚ[X]) : ∀ᶠ p : ℕ in atTop, ∀ j, ¬p ∣ (Q.coeff j).den := by
    filter_upwards [(eventually_all_finite Q.finite_range_coeff).mpr (fun x _ => misses x)]
      with p hp
    exact fun j => hp _ (Set.mem_range_self j)
  filter_upwards [(eventually_all_finite F.finite_range_coeff).mpr (fun Q _ => h Q)] with p hp
  exact fun i => hp _ (Set.mem_range_self i)

lemma integral_model (F : ℚ[X][X]) (S : Subring ℚ) (h : ∀ i j, (F.coeff i).coeff j ∈ S) :
    ∃ G : (Polynomial S)[X], G.map (mapRingHom S.subtype) = F ∧ G.natDegree = F.natDegree := by
  have hm : F ∈ lifts (mapRingHom S.subtype) := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    apply (mem_lifts _ (f:=S.subtype)).mp
    exact (lifts_iff_coeff_lifts _).mpr fun j => ⟨⟨_,h i j⟩,rfl⟩
  obtain ⟨G,hg,he⟩ := exists_degree_eq_of_mem_lifts hm
  exact ⟨G,hg,by rw [natDegree,natDegree,he]⟩

lemma nonzero_index (F : ℚ[X][X]) (h : F ≠ 0) : ∃ i j, (F.coeff i).coeff j ≠ 0 := by
  by_contra! hn
  apply h
  ext i j
  simp [hn]

end

section
open Polynomial

lemma preserves {f : PowerSeries ℚ} {d : ℕ} (h : AlgDegLE ℚ f d) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (∀ n, ¬p ∣ (PowerSeries.coeff n f).den) → AlgDegLE (ZMod p) (red p f) d := by
  obtain ⟨F,hF,hd,he⟩ := h
  obtain ⟨i,j,hij⟩ := nonzero_index F hF
  filter_upwards [coeff_ok F,avoids _ hij] with p hp hu
  intro hP hf
  let _ : Fact p.Prime := ⟨hP⟩
  obtain ⟨S,hs,φ,hφ⟩ := good_prime hP
  obtain ⟨G,hG,hdeg⟩ := integral_model F S (fun i j => (hs _).mpr (hp i j))
  let g := f.toSubring S fun n => (hs _).mpr (hf n)
  have hg : PowerSeries.map S.subtype g = f := map_toSubring ..
  have hz : (G.map coeToPowerSeries.ringHom).eval g = 0 := by
    apply PowerSeries.map_injective S.subtype Subtype.val_injective
    rw [map_zero,← eval_change,hG,hg]
    exact he
  refine ⟨G.map (mapRingHom φ),?_,natDegree_map_le.trans (hdeg.le.trans hd),?_⟩
  · intro hzero
    have hh := congrArg (fun T : ℚ[X][X] => (T.coeff i).coeff j) hG
    have hm := congrArg (fun T : (ZMod p)[X][X] => (T.coeff i).coeff j) hzero
    simp only [Polynomial.coeff_map,Polynomial.coeff_zero] at hh hm
    change ((G.coeff i).map S.subtype).coeff j = _ at hh
    change ((G.coeff i).map φ).coeff j = 0 at hm
    rw [Polynomial.coeff_map] at hh hm
    rw [hφ] at hm
    rw [← hh] at hu
    exact hu hm
  rw [← specialize _ S φ hφ g hg,eval_change,hz,map_zero]

end

section
open Polynomial

lemma alg_iff (f : PowerSeries ℚ) :
    (∃ d, AlgDegLE ℚ f d) ↔ IsAlgebraic (Polynomial ℚ) f := by
  have e (F : ℚ[X][X]) : (F.map coeToPowerSeries.ringHom).eval f = aeval f F := by
    rw [eval_map,aeval_def]
    rfl
  constructor
  · rintro ⟨_,F,hF,_,he⟩
    exact ⟨F,hF,by rwa [← e]⟩
  rintro ⟨F,hF,he⟩
  exact ⟨_,F,hF,le_rfl,by rwa [e]⟩

-- Local version of the Eisenstein argument in
-- proofs/LamLitt.lam_litt.variants.eisenstein.lean by @bouchetcyril-commits,
-- commit d624006b8018cba6d886c6c440c1afcc0756c30b, following @LordMike
-- and @joshuadc11. Work directly in the primes' local subrings.
lemma finite_den (f : PowerSeries ℚ) (h : IsAlgebraic (Polynomial ℚ) f) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n, ¬p ∣ (PowerSeries.coeff n f).den := by
  classical
  obtain ⟨P0,hP0,hP0'⟩ := h
  have hexP : ∃ d, ∃ P : ℚ[X][X], P ≠ 0 ∧ aeval f P = 0 ∧ P.natDegree = d :=
    ⟨_, P0, hP0, hP0', rfl⟩
  obtain ⟨P, hPne, hPa, hPd⟩ := Nat.find_spec hexP
  have hDa : aeval f (derivative P) ≠ 0 := fun hD => by
    by_cases h0 : P.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h0] at hPa hPne
      simp only [aeval_C] at hPa
      exact hPne (C_eq_zero.mpr (coe_eq_zero_iff.mp hPa))
    · exact Nat.find_min hexP (m := (derivative P).natDegree)
        (by have := natDegree_derivative_lt h0; omega)
        ⟨_, fun h => h0 (derivative_eq_zero.mp h), hD, rfl⟩
  set Pm : ℚ⟦X⟧[X] := P.map (algebraMap ℚ[X] ℚ⟦X⟧) with hPm
  have hP : Pm.eval f = 0 := by rw [hPm, eval_map, ← aeval_def]; exact hPa
  have hD : Pm.derivative.eval f ≠ 0 := by
    rw [hPm, derivative_map, eval_map, ← aeval_def]; exact hDa
  set D := Pm.derivative.eval f
  set m := D.order.toNat
  set u0 := coeff m D
  have hu0 : u0 ≠ 0 := coeff_order hD
  set s0 : Finset ℚ := P.support.biUnion fun i => (P.coeff i).support.image (P.coeff i).coeff with hs0
  set s : Finset ℚ := insert 0 (insert u0⁻¹ (s0 ∪ (Finset.range (m + 1)).image (coeff · f))) with hs
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr (fun q _ => misses q)]
    with p hp
  intro hprime
  let _ : Fact p.Prime := ⟨hprime⟩
  obtain ⟨R,hR,_⟩ := good_prime hprime
  have hRmem : ∀ q ∈ s, q ∈ R := fun q hq => (hR _).mpr (hp q hq)
  let serR : Subring ℚ⟦X⟧ := (PowerSeries.map R.subtype).range
  have mser {p : ℚ⟦X⟧} : p ∈ serR ↔ ∀ n, coeff n p ∈ R :=
    ⟨by rintro ⟨q, rfl⟩ n; simp, fun h => ⟨p.toSubring R h, p.map_toSubring R h⟩⟩
  have hPcoef (i : ℕ) : Pm.coeff i ∈ serR := mser.2 fun n => by
    rw [hPm, Polynomial.coeff_map]
    change coeff n (P.coeff i : ℚ⟦X⟧) ∈ R
    rw [Polynomial.coeff_coe]
    by_cases h : (P.coeff i).coeff n = 0
    · simp [h]
    · apply hRmem
      simp only [hs, hs0, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_image, mem_support_iff]
      exact Or.inr (Or.inr (Or.inl ⟨i, fun hi => h (by rw [hi]; rfl), n, h, rfl⟩))
  suffices h : ∀ k, coeff k f ∈ R from fun k => (hR _).mp (h k)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ m
    · exact hRmem _ (by
        simp only [hs, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩)))
    · push Not at hk
      set g : ℚ⟦X⟧ := ((trunc k f : ℚ[X]) : ℚ⟦X⟧) with hg
      have hcg i : coeff i g = if i < k then coeff i f else 0 := by
        rw [hg, Polynomial.coeff_coe, coeff_trunc]
      have hy : (X : ℚ⟦X⟧) ^ k ∣ f - g := X_pow_dvd_iff.2 fun i hi => by
        rw [map_sub, hcg, if_pos hi, sub_self]
      obtain ⟨y', hy'⟩ := hy
      have hy0 : coeff 0 y' = coeff k f := by
        have := congrArg (PowerSeries.coeff k) hy'
        rw [map_sub, hcg, if_neg (lt_irrefl k), sub_zero, PowerSeries.coeff_X_pow_mul'] at this
        simpa using this.symm
      obtain ⟨K, hK⟩ := binomExpansion Pm g (f - g)
      rw [add_sub_cancel, hP] at hK
      have hDc : ∀ i < k, coeff i (Pm.derivative.eval g) = coeff i D :=
        fun i hi => by
          have := X_pow_dvd_iff.mp
            (dvd_trans ⟨y', hy'⟩ (sub_dvd_eval_sub f g Pm.derivative)) i hi
          rw [map_sub, sub_eq_zero] at this; exact this.symm
      have h2 := congrArg (PowerSeries.coeff (k + m)) hK
      rw [map_zero, map_add, map_add] at h2
      have e1 : coeff (k + m) (Pm.derivative.eval g * (f - g)) = u0 * coeff k f := by
        obtain ⟨z, hz⟩ : (X : ℚ⟦X⟧)^m ∣ Pm.derivative.eval g :=
          X_pow_dvd_iff.2 fun i hi => (hDc i (hi.trans hk)).trans (coeff_of_lt_order_toNat i hi)
        have hz0 : coeff 0 z = u0 := by simpa [hz, PowerSeries.coeff_X_pow_mul'] using hDc m hk
        rw [hy', hz, mul_mul_mul_comm, ← pow_add, add_comm m k, PowerSeries.coeff_X_pow_mul',
          if_pos (by omega), Nat.sub_self]
        simpa [coeff_zero_eq_constantCoeff] using congrArg₂ (· * ·) hz0 hy0
      have e2 : coeff (k + m) (K * (f - g) ^ 2) = 0 :=
        X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (by
          rw [hy', mul_pow, ← pow_mul, mul_comm k 2]; exact dvd_mul_right _ _) _) _ (by omega)
      rw [e1, e2] at h2
      have hgR : g ∈ serR := mser.2 fun n => by rw [hcg]; split_ifs with h; exact ih n h; exact R.zero_mem
      have hmem : coeff (k + m) (Pm.eval g) ∈ R := mser.1 (by
        rw [eval_eq_sum_range]
        exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hPcoef i) (Subring.pow_mem _ hgR i)) (k + m)
      have hkf : coeff k f = -u0⁻¹ * coeff (k + m) (Pm.eval g) := by
        field_simp; linarith
      rw [hkf]; exact R.mul_mem (R.neg_mem (hRmem _ (by simp [hs]))) hmem

theorem degree_specializes (f : PowerSeries ℚ) (d : ℕ) (h : AlgDegLE ℚ f d) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p →
      (∀ n, ¬p ∣ (PowerSeries.coeff n f).den) ∧ AlgDegLE (ZMod p) (red p f) d := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((finite_den f ((alg_iff f).mp ⟨d,h⟩)).and (preserves h))
  exact ⟨N,fun p hp hn => ⟨(hN p hn.le).1 hp,(hN p hn.le).2 hp ((hN p hn.le).1 hp)⟩⟩

end

section
open Submodule
variable {K : Type} [Field K] {y : PowerSeries K}
variable {V : ℕ → ℕ → Submodule K (PowerSeries K)}
variable (hv : ∀ a b, V a b = span K (Set.range fun k : Fin (a+1) × Fin (b+1) =>
  X^k.1.val * y^k.2.val))
include hv

lemma monomial_in {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    X^i * y^j ∈ V a b := by
  rw [hv]
  exact subset_span ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩

lemma box_le {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) : V a b ≤ V c d := by
  rw [hv a b]
  apply span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact monomial_in hv ((Nat.le_of_lt_succ i.isLt).trans ha) ((Nat.le_of_lt_succ j.isLt).trans hb)

lemma box_mul {a b c d : ℕ} {u v : PowerSeries K} (hu : u ∈ V a b) (hw : v ∈ V c d) :
    u*v ∈ V (a+c) (b+d) := by
  rw [hv] at hu hw
  induction hu, hw using Submodule.span_induction₂ with
  | mem_mem _ _ hx hz =>
    obtain ⟨⟨i,j⟩, rfl⟩ := hx
    obtain ⟨⟨k,l⟩, rfl⟩ := hz
    dsimp
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    exact monomial_in hv (by omega) (by omega)
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

lemma box_pow {a b : ℕ} {u : PowerSeries K} (hu : u ∈ V a b) (m : ℕ) :
    u^m ∈ V (m*a) (m*b) := by
  induction m with
  | zero => simpa using monomial_in hv (le_refl 0) (le_refl 0)
  | succ m ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact box_mul hv ih hu

lemma box_poly {a : ℕ} (P : Polynomial K) (hP : P.natDegree ≤ a) :
    (P : PowerSeries K) ∈ V a 0 := by
  rw [P.as_sum_range_C_mul_X_pow]
  change Polynomial.coeToPowerSeries.ringHom (∑ i ∈ Finset.range (P.natDegree+1),
    Polynomial.C (P.coeff i) * Polynomial.X ^ i) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  change (↑(Polynomial.C (P.coeff i) * (Polynomial.X : Polynomial K) ^ i) : PowerSeries K) ∈ _
  rw [Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,← smul_eq_C_mul]
  apply Submodule.smul_mem
  simpa using monomial_in hv ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hP) (le_refl 0)

lemma box_pure {i j : ℕ} (h : i ≤ j) : y^i ∈ V 0 j := by
  simpa using monomial_in hv (le_refl 0) h

lemma box_finite {d : ℕ} (h : AlgDegLE K y d) :
    ∃ H, ∃ T : PowerSeries K, T ≠ 0 ∧ T ∈ V H 0 ∧ T * y^(d+1) ∈ V H d := by
  obtain ⟨F,hF,hd,he⟩ := h
  let r := F.natDegree
  let H := (Finset.range (r+1)).sup fun i => (F.coeff i).natDegree
  have ht (i : ℕ) (hi : i ≤ r) : (F.coeff i : PowerSeries K) ∈ V H 0 :=
    box_poly hv _ (Finset.le_sup (f := fun j => (F.coeff j).natDegree)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  refine ⟨H, (F.coeff r : PowerSeries K), ?_, ht r le_rfl, ?_⟩
  · exact fun hx => Polynomial.leadingCoeff_ne_zero.mpr hF (Polynomial.coe_eq_zero_iff.mp hx)
  have ha : Polynomial.aeval y F = 0 := by
    rw [Polynomial.eval_map] at he
    rw [Polynomial.aeval_def]
    exact he
  rw [Polynomial.aeval_eq_sum_range,Finset.sum_range_succ] at ha
  let t := d+1-r
  have e : (F.coeff r : PowerSeries K) * y^r =
      -(∑ i ∈ Finset.range r, (F.coeff i : PowerSeries K) * y^i) :=
    eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ha)
  rw [show d+1 = r+t by unfold r t; omega, pow_add, ← mul_assoc, e, neg_mul, Finset.sum_mul]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i hi
  have hi' : i < r := Finset.mem_range.mp hi
  rw [mul_assoc, ← pow_add]
  simpa using box_mul hv (ht i hi'.le) (box_pure hv (show i+t ≤ d by unfold t; omega))

lemma box_shift {a b i : ℕ} {u : PowerSeries K} (hu : u ∈ V a b) :
    X^i * u ∈ V (i+a) b := by
  have hx : (X : PowerSeries K)^i ∈ V i 0 := by
    simpa using monomial_in hv (le_refl i) (le_refl 0)
  simpa using box_mul hv hx hu

lemma box_step {a d H : ℕ} {u T : PowerSeries K}
    (ht : T ∈ V H 0) (he : T * y^(d+1) ∈ V H d) (hu : u ∈ V a d) :
    T * y * u ∈ V (a+H) d := by
  rw [hv] at hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hz
    dsimp
    rw [show T*y*(X^i.val*y^j.val) = X^i.val*(T*y^(j.val+1)) by rw [pow_succ];ring]
    apply box_le hv (Nat.add_le_add_right (Nat.le_of_lt_succ i.isLt) H) le_rfl
    apply box_shift hv
    by_cases hj : j.val = d
    · rwa [hj]
    simpa using box_mul hv ht (box_pure hv (show j.val+1 ≤ d by omega))
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul r _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

lemma box_clear {d H : ℕ} {T : PowerSeries K} (ht : T ∈ V H 0)
    (he : T * y^(d+1) ∈ V H d) (m k : ℕ) (hk : k ≤ m) :
    T^m * y^k ∈ V (m*H) d := by
  induction m generalizing k with
  | zero =>
    have : k = 0 := by omega
    simpa [this] using box_pure hv (Nat.zero_le d)
  | succ m ih =>
    cases k with
    | zero =>
      rw [pow_zero, mul_one]
      exact box_le hv le_rfl (Nat.zero_le d) (by simpa using box_pow hv ht (m+1))
    | succ k =>
      rw [Nat.succ_mul,show T^(m+1)*y^(k+1) = T*y*(T^m*y^k) by rw [pow_succ,pow_succ];ring]
      exact box_step hv ht he (ih k (by omega))

lemma box_normalize {a m d H : ℕ} {T u : PowerSeries K} (ht : T ∈ V H 0)
    (he : T * y^(d+1) ∈ V H d) (hu : u ∈ V a m) :
    T^m * u ∈ V (a+m*H) d := by
  rw [hv] at hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hz
    dsimp
    rw [mul_left_comm]
    apply box_le hv (Nat.add_le_add_right (Nat.le_of_lt_succ i.isLt) _) le_rfl
    exact box_shift hv (box_clear hv ht he _ j.val (Nat.le_of_lt_succ j.isLt))
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul r _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

lemma box_quotient {a b : ℕ} {u v z : PowerSeries K}
    (hu : u ∈ V a b) (hw : v ∈ V a b) (he : v*z = u)
    {i m : ℕ} (hi : i ≤ m) : v^m * z^i ∈ V (m*a) (m*b) := by
  have h := box_mul hv (box_pow hv hu i) (box_pow hv hw (m-i))
  rw [← add_mul, ← add_mul, Nat.add_sub_of_le hi] at h
  rwa [show v^m * z^i = u^i * v^(m-i) by
    rw [← he,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le hi]]

lemma box_dilate {d C : ℕ} (hy : AlgDegLE K y d)
    (h : ∀ M : ℕ, ∃ n L : ℕ, M*(L+1) ≤ n ∧ ∃ hn : n ≠ 0,
      ∃ u v : PowerSeries K, v ≠ 0 ∧ u ∈ V (C*n) L ∧ v ∈ V (C*n) L ∧
        v * expand n hn y = u) :
    ∃ n : ℕ, ∃ hn : n ≠ 0, ∃ q : PowerSeries K, q ≠ 0 ∧
      ∃ g : Fin (d+1) → PowerSeries K,
        ∀ i : Fin (d+1+1), q * (expand n hn y)^i.val ∈
          span K (Set.range fun k : Fin (((d+1)*C+1)*n) × Fin (d+1) =>
            X^k.1.val * g k.2) := by
  obtain ⟨H,T,hT,ht,he⟩ := box_finite hv hy
  obtain ⟨n,L,hM,hn,u,v,hv0,hu,hw,huv⟩ := h ((d+1)*H+1)
  refine ⟨n,hn,T^((d+1)*L)*v^(d+1),mul_ne_zero (pow_ne_zero _ hT) (pow_ne_zero _ hv0),
    (fun i => y^i.val),?_⟩
  intro i
  rw [mul_assoc]
  have hp := box_quotient hv hu hw huv (Nat.le_of_lt_succ i.isLt)
  have hq := box_normalize hv ht he hp
  let A := ((d+1)*C+1)*n
  have hA : 0 < A := by unfold A; positivity
  have hg : (d+1)*(C*n)+(d+1)*L*H ≤ A-1 := by
    apply Nat.le_sub_one_of_lt
    unfold A
    nlinarith
  have hx := box_le hv hg le_rfl hq
  rw [hv, Nat.sub_add_cancel hA] at hx
  exact hx

end

theorem main : H1 → H2 → OMA.R_mo_105966_R1.H2 := by
  intro h₁ h₂ f hf hnr
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d,degree_specializes f d hd⟩
  intro h
  obtain ⟨C,hC⟩ := h₂ f hf hnr h
  obtain ⟨d,N,hN⟩ := h
  apply h₁ f (d+1) ((d+1)*C+1)
  intro B
  obtain ⟨p,hp,hP,hy⟩ := hC (max B N)
  let _ : Fact p.Prime := ⟨hP⟩
  obtain ⟨hb,hn⟩ := max_lt_iff.mp hp
  obtain ⟨hg,ha⟩ := hN p hP hn
  let V := fun a b : ℕ => Submodule.span (ZMod p)
    (Set.range fun k : Fin (a+1) × Fin (b+1) => X^k.1.val * (red p f)^k.2.val)
  exact ⟨p,hb,hP,hg,box_dilate (V := V) (C := C) (fun _ _ => rfl) ha hy⟩

end OMA.R_mo_105966_R1_H2_R1
