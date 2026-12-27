import OMAReductions.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a006318

namespace SchroderBoundary

open PowerSeries

variable {R : Type*} [CommRing R]

private noncomputable def cat : PowerSeries R := PowerSeries.mk fun k => (catalan k : R)

private lemma cat_eq : (cat : PowerSeries R) = 1 + X * cat ^ 2 := by
  ext n
  cases n with
  | zero => simp [cat]
  | succ n =>
    rw [map_add, coeff_one, if_neg (by omega), zero_add, coeff_succ_X_mul, sq, coeff_mul]
    simp [cat, catalan_succ']

-- Substitute X * G ^ 2 in the Catalan series and multiply by G = 1 / (1 - X).
private lemma expansion (G : PowerSeries R) (hG : G = PowerSeries.mk 1)
    (Y : PowerSeries R) (hy : Y = X * G ^ 2) (hs : HasSubst Y) (n : ℕ) :
    coeff n (substAlgHom hs (cat : PowerSeries R) * G) = (schroder n : R) := by
  let P : PowerSeries R := ∑ k ∈ range (n + 1), C (catalan k : R) * X ^ k
  have hd : (X : PowerSeries R) ^ (n + 1) ∣ cat - P := by
    rw [X_pow_dvd_iff]
    intro i hi
    simp only [map_sub, P, map_sum, coeff_C_mul, coeff_X_pow, cat, coeff_mk]
    rw [sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
      (fun h => (h (mem_range.mpr hi)).elim)]
    simp
  have hd' := map_dvd (substAlgHom (R := R) hs) hd
  rw [map_pow, substAlgHom_X, map_sub] at hd'
  have hx : (X : PowerSeries R) ^ (n + 1) ∣ Y ^ (n + 1) :=
    pow_dvd_pow_of_dvd (show X ∣ Y from ⟨G ^ 2, hy⟩) _
  have he := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (hx.trans hd') G) n (by omega)
  rw [sub_mul, map_sub, sub_eq_zero] at he
  rw [he]
  have hc (r : R) : substAlgHom (R := R) hs (C r) = (C r : PowerSeries R) := by
    rw [coe_substAlgHom, subst_C]
    rfl
  simp only [P, map_sum, map_mul, hc, map_pow, substAlgHom_X, sum_mul, schroder,
    Nat.cast_sum, Nat.cast_mul]
  refine sum_congr rfl fun k hk => ?_
  have hkn := mem_range.mp hk
  rw [show C (catalan k : R) * Y ^ k * G =
    C (catalan k : R) * (X ^ k * G ^ (2 * k + 1)) by rw [hy]; ring]
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), hG,
    mk_one_pow_eq_mk_choose_add, coeff_mk, show 2 * k + (n - k) = n + k by omega, mul_comm]

private noncomputable def S : PowerSeries R := PowerSeries.mk fun k => (schroder k : R)

private lemma inverse : (S : PowerSeries R) * (1 - X - X * S) = 1 := by
  let G : PowerSeries R := PowerSeries.mk 1
  let Y : PowerSeries R := X * G ^ 2
  have hs : HasSubst Y := HasSubst.of_constantCoeff_zero' (by simp [Y])
  let F : PowerSeries R →ₐ[R] PowerSeries R := substAlgHom hs
  have he : (S : PowerSeries R) = F cat * G := by
    ext n
    rw [S, coeff_mk]
    exact (expansion G rfl Y rfl hs n).symm
  have hf : F cat = 1 + Y * (F cat) ^ 2 := by
    conv_lhs => rw [cat_eq, map_add, map_one, map_mul, map_pow, show F X = Y from substAlgHom_X hs]
  rw [he]
  calc
    _ = F cat * (G * (1 - X)) - Y * F cat ^ 2 := by dsimp [Y]; ring
    _ = 1 := by rw [mk_one_mul_one_sub_eq_one, mul_one, sub_eq_iff_eq_add, hf.symm]

private lemma impossible {n : ℕ} (hn : 2 ≤ n) (h0 : (schroder n : R) = 0)
    (h1 : (schroder (n - 1) : R) ≠ 0) (f q : PowerSeries R)
    (hf : ∀ i < n, coeff i f = (schroder i : R))
    (hfn : coeff n f = 0) (hq : coeff n q = 0)
    (hprod : ∀ i ≤ n, coeff i (f * q) = coeff i 1) : False := by
  let T : PowerSeries R := 1 - X - X * S
  have hinv : S * T = 1 := inverse
  have ha : X ^ (n + 1) ∣ (S : PowerSeries R) - f := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, S, coeff_mk, sub_eq_zero]
    by_cases h : i = n
    · rw [h, h0, hfn]
    · exact (hf i (by omega)).symm
  have hb : X ^ (n + 1) ∣ f * q - 1 := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, hprod i (by omega), sub_self]
  -- Since S and f agree through degree n, q and the inverse of S do too.
  have hc : X ^ (n + 1) ∣ q - T := by
    rw [show q - T = ((S - f) * q + (f * q - 1)) * T by
      calc
        _ = q * (S * T) - T := by rw [hinv, mul_one]
        _ = _ := by ring]
    exact dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left ha _) hb) _
  have hz := X_pow_dvd_iff.mp hc n (by omega)
  unfold T at hz
  rw [map_sub, hq, zero_sub, neg_eq_zero, map_sub, map_sub, coeff_one, coeff_X,
    if_neg (by omega), if_neg (by omega), sub_zero, zero_sub, neg_eq_zero] at hz
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [coeff_succ_X_mul, S, coeff_mk] at hz
  exact h1 hz

end SchroderBoundary

open Polynomial

namespace SchroderBoundary

private lemma sch_coeff (p m j : ℕ) (hj : j ≤ m) :
    (schroderPoly p m).coeff j = (schroder (m - j) : ZMod p) := by
  unfold schroderPoly
  rw [finsetSum_coeff, sum_eq_single (m - j)]
  · rw [coeff_C_mul, coeff_X_pow, if_pos (by omega), mul_one]
  · intro k hk hne
    have := mem_range.mp hk
    simp [coeff_X_pow, show j ≠ m - k by omega]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private lemma boundary {n p : ℕ} [Fact p.Prime] (hn : 37 ≤ n)
    (h0 : (schroder n : ZMod p) = 0) (h1 : (schroder (n - 1) : ZMod p) ≠ 0)
    (hd : schroderPoly p (n - 1) ∣ (X ^ (2 * n - 2) - 1 : (ZMod p)[X])) : False := by
  obtain ⟨q, hq⟩ := hd
  let f := schroderPoly p (n - 1)
  change (X ^ (2 * n - 2) - 1 : (ZMod p)[X]) = f * q at hq
  have df : f.natDegree = n - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · unfold f schroderPoly
      apply natDegree_sum_le_of_forall_le
      intro k _
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
    · unfold f
      rw [sch_coeff p _ _ le_rfl]
      simp [schroder]
  have dt : (X ^ (2 * n - 2) - 1 : (ZMod p)[X]).natDegree = 2 * n - 2 :=
    natDegree_X_pow_sub_C
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hq, hz, mul_zero, natDegree_zero] at dt
    omega
  have dq : q.natDegree = n - 1 := by
    have he := congrArg natDegree hq
    rw [dt, natDegree_mul hf hq0, df] at he
    omega
  -- Both reversed factors have degree at most n - 1.
  apply impossible (n := n) (by omega) h0 h1
    (f.reverse : PowerSeries (ZMod p)) (q.reverse : PowerSeries (ZMod p))
  · intro i hi
    rw [coeff_coe, coeff_reverse, df, revAt_le (by omega : i ≤ n - 1)]
    unfold f
    rw [sch_coeff p _ _ (Nat.sub_le _ _), show n - 1 - (n - 1 - i) = i by omega]
  · rw [coeff_coe]
    exact coeff_eq_zero_of_natDegree_lt (f.reverse_natDegree_le.trans_lt (by omega))
  · rw [coeff_coe]
    exact coeff_eq_zero_of_natDegree_lt (q.reverse_natDegree_le.trans_lt (by omega))
  · intro i hi
    rw [← Polynomial.coe_mul, coeff_coe, ← reverse_mul_of_domain, ← hq, coeff_reverse, dt,
      revAt_le (by omega : i ≤ 2 * n - 2), coeff_sub, coeff_X_pow, coeff_one, PowerSeries.coeff_one]
    simp [show 2 * n - 2 - i ≠ 0 by omega, show 2 * n - 2 - i = 2 * n - 2 ↔ i = 0 by omega]

end SchroderBoundary

theorem OMA.solution : OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn _ hp h0 h1 hd
  let : Fact (2 * n - 1).Prime := ⟨hp⟩
  exact SchroderBoundary.boundary hn h0 h1 hd
