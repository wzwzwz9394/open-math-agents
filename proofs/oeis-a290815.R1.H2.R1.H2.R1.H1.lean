import OMAReductions.R_oeis_a290815_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A290815
-- Credit: Sudharsan Rajendiran

namespace OMA.P_oeis_a290815_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a290815

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux fuel a (e / 2) m
      let sq := h * h % m
      if e % 2 = 0 then sq else sq * a % m

private lemma powModAux_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    powModAux fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by omega
    subst h0; simp [powModAux]
  | succ f ih =>
    unfold powModAux
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ f := by
        have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih (e / 2) hlt]
      have hsq : a ^ (e / 2) % m * (a ^ (e / 2) % m) % m = a ^ (2 * (e / 2)) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add, two_mul]
      by_cases hp : e % 2 = 0
      · simp only [hp, ↓reduceIte]
        rw [hsq, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hp)]
      · simp only [hp, ↓reduceIte]
        rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
        have hdecomp : 2 * (e / 2) + 1 = e := by omega
        rw [hdecomp]

private def powMod (a e m : ℕ) : ℕ := powModAux 16 a e m

private lemma powMod_eq (a e m : ℕ) (he : e < 2 ^ 16) : powMod a e m = a ^ e % m :=
  powModAux_eq 16 a e m he

private def invSumMod (m q e : ℕ) : ℕ :=
  ((List.range m).foldl (fun acc i =>
    let k := i + 1
    if Nat.gcd k m == 1 then (acc + powMod k e q) % q else acc) 0)

private lemma invSumMod_eq (m q e : ℕ) (hq : 0 < q) :
    invSumMod m q e =
      (∑ k ∈ (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m), powMod k e q) % q := by
  have hfold : ∀ (n : ℕ) (init : ℕ),
      (List.range n).foldl (fun acc i =>
        let k := i + 1
        if Nat.gcd k m == 1 then (acc + powMod k e q) % q else acc) (init % q) =
      (init + ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k m), powMod k e q) % q := by
    intro n
    induction n with
    | zero =>
      intro init
      simp
    | succ n ih =>
      intro init
      rw [List.range_succ, List.foldl_append, ih init, List.foldl_cons, List.foldl_nil]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.filter_insert]
      by_cases hcop : Nat.Coprime (n + 1) m
      · have hgcd : Nat.gcd (n + 1) m = 1 := hcop
        rw [if_pos hcop]
        simp only [hgcd, beq_self_eq_true, ↓reduceIte]
        rw [Finset.sum_insert (by simp [hnotmem]), Nat.mod_add_mod, add_assoc,
          add_comm (powMod (n + 1) e q)]
      · have hbeq : (Nat.gcd (n + 1) m == 1) = false := beq_false_of_ne hcop
        rw [if_neg hcop]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  have h0 := hfold m 0
  simp only [Nat.zero_mod, zero_add] at h0
  exact h0

private lemma kill_by_mod {m e q φ : ℕ} (hq : 0 < q) (hφ : Nat.totient q = φ)
    (hφ1 : 1 ≤ φ) (hφlt : φ - 1 < 2 ^ 16)
    (he : 5 ≤ e) (hqm : q ∣ m ^ 5) (hcop_all : ∀ k : ℕ, Nat.Coprime k m → Nat.Coprime k q)
    (hdiv : (m : ℤ) ^ e ∣ (H 1 m).num)
    (hsum : invSumMod m q (φ - 1) ≠ 0) : False := by
  set S := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  set P : ℕ := ∏ k ∈ S, k
  set N : ℕ := ∑ k ∈ S, P / k
  have hPq : Nat.Coprime P q := by
    refine Nat.Coprime.prod_left fun k hk => ?_
    exact hcop_all k (Finset.mem_filter.mp hk).2
  have hNP : (N : ℚ) = (P : ℚ) * H 1 m := by
    unfold H
    rw [Finset.mul_sum]
    push_cast [N]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : 0 < k := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      omega
    have hk_dvd : k ∣ P := Finset.dvd_prod_of_mem _ hk
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [pow_one, mul_one_div, eq_div_iff hk_ne]
    exact_mod_cast Nat.div_mul_cancel hk_dvd
  have hZ : (N : ℤ) * ((H 1 m).den : ℤ) = (P : ℤ) * (H 1 m).num := by
    have hden_ne : ((H 1 m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H 1 m).den_nz
    apply Rat.intCast_injective
    push_cast
    rw [hNP, mul_assoc]
    congr 1
    have hnd := (H 1 m).num_div_den
    field_simp [hden_ne] at hnd ⊢
    linarith
  have hNat : N * (H 1 m).den = P * (H 1 m).num.natAbs := by
    have := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul] using this
  have hq_num : q ∣ (H 1 m).num.natAbs := by
    have h5 : (m : ℤ) ^ 5 ∣ (H 1 m).num := dvd_trans (pow_dvd_pow (m : ℤ) he) hdiv
    have hqZ : (q : ℤ) ∣ (H 1 m).num := dvd_trans (Int.ofNat_dvd.mpr hqm) h5
    exact Int.natCast_dvd.mp hqZ
  have hden_dvd_P : (H 1 m).den ∣ P := by
    have h1 : (H 1 m).den ∣ P * (H 1 m).num.natAbs := ⟨N, by linarith⟩
    exact ((H 1 m).reduced.symm.dvd_of_dvd_mul_right h1)
  have hden_cop_q : Nat.Coprime (H 1 m).den q := hPq.coprime_dvd_left hden_dvd_P
  have hq_N : q ∣ N := by
    have h1 : q ∣ N * (H 1 m).den := by
      rw [hNat]
      exact dvd_mul_of_dvd_right hq_num P
    exact hden_cop_q.symm.dvd_of_dvd_mul_right h1
  have hNZ : (N : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hq_N
  have hNZ_eq : (N : ZMod q) = (P : ZMod q) * ∑ k ∈ S, (powMod k (φ - 1) q : ZMod q) := by
    rw [Finset.mul_sum]
    push_cast [N]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_cop : Nat.Coprime k q := hcop_all k (Finset.mem_filter.mp hk).2
    have : NeZero q := ⟨by omega⟩
    have hu : ((ZMod.unitOfCoprime k hk_cop : (ZMod q)ˣ) : ZMod q) ^ φ = 1 := by
      have h1 := congrArg (Units.val : (ZMod q)ˣ → ZMod q)
        (ZMod.pow_totient (ZMod.unitOfCoprime k hk_cop))
      simpa [hφ] using h1
    have hk_pow : (k : ZMod q) ^ φ = 1 := by
      simpa [ZMod.coe_unitOfCoprime] using hu
    have hk_inv : (k : ZMod q) * (powMod k (φ - 1) q : ZMod q) = 1 := by
      rw [powMod_eq k (φ - 1) q hφlt]
      have hcast : ((k ^ (φ - 1) % q : ℕ) : ZMod q) = ((k ^ (φ - 1) : ℕ) : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _)
      rw [hcast, Nat.cast_pow, ← pow_succ']
      have hφ_eq : φ - 1 + 1 = φ := by omega
      rw [hφ_eq, hk_pow]
    have hk_dvd : k ∣ P := Finset.dvd_prod_of_mem _ hk
    have hP_eq : ((P / k : ℕ) : ZMod q) * (k : ZMod q) = (P : ZMod q) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hk_dvd]
    calc
      ((P / k : ℕ) : ZMod q) = ((P / k : ℕ) : ZMod q) * 1 := (mul_one _).symm
      _ = ((P / k : ℕ) : ZMod q) * ((k : ZMod q) * (powMod k (φ - 1) q : ZMod q)) := by
          rw [hk_inv]
      _ = (((P / k : ℕ) : ZMod q) * (k : ZMod q)) * (powMod k (φ - 1) q : ZMod q) := by ring
      _ = (P : ZMod q) * (powMod k (φ - 1) q : ZMod q) := by rw [hP_eq]
  rw [hNZ_eq] at hNZ
  have hPunit : IsUnit (P : ZMod q) := by
    have : NeZero q := ⟨by omega⟩
    exact ⟨ZMod.unitOfCoprime P hPq, ZMod.coe_unitOfCoprime P hPq⟩
  have hsumZ : (∑ k ∈ S, (powMod k (φ - 1) q : ZMod q)) = 0 :=
    hPunit.mul_right_eq_zero.mp hNZ
  have hsumZ' : ((∑ k ∈ S, powMod k (φ - 1) q : ℕ) : ZMod q) = 0 := by
    push_cast
    exact hsumZ
  have hqdvd := (ZMod.natCast_eq_zero_iff _ q).mp hsumZ'
  rw [invSumMod_eq m q (φ - 1) hq] at hsum
  exact hsum (Nat.mod_eq_zero_of_dvd hqdvd)

private lemma all_mult3_killed :
    ∀ t : Fin 100,
      let m := 3 * (t.1 + 1)
      invSumMod m 243 161 ≠ 0 ∨
      (9 ∣ m ∧ invSumMod m 59049 39365 ≠ 0) ∨
      (7 ∣ m ∧ invSumMod m 343 293 ≠ 0) := by
  decide +kernel

private lemma totient_243 : Nat.totient 243 = 162 := by decide +kernel
private lemma totient_59049 : Nat.totient 59049 = 39366 := by decide +kernel
private lemma totient_343 : Nat.totient 343 = 294 := by decide +kernel

end OMA.P_oeis_a290815_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a290815_R1_H2_R1_H2_R1.H1 := by
  intro m e hm_le hm3 hm_dvd3 _ he hdiv
  exfalso
  rcases hm_dvd3 with ⟨u, rfl⟩
  have hu1 : 1 ≤ u := by omega
  have hu100 : u - 1 < 100 := by omega
  have hu_eq : 3 * ((u - 1) + 1) = 3 * u := by omega
  have hk := OMA.P_oeis_a290815_R1_H2_R1_H2_R1_H1.all_mult3_killed ⟨u - 1, hu100⟩
  simp only [hu_eq] at hk
  rcases hk with h1 | ⟨h9, h2⟩ | ⟨h7, h3⟩
  · exact OMA.P_oeis_a290815_R1_H2_R1_H2_R1_H1.kill_by_mod (q := 243) (φ := 162)
      (by norm_num) OMA.P_oeis_a290815_R1_H2_R1_H2_R1_H1.totient_243
      (by norm_num) (by norm_num) he
      (by
        have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
        rw [h243]
        exact pow_dvd_pow_of_dvd ⟨u, rfl⟩ 5)
      (fun k hk => by
        have h3 : Nat.Coprime k 3 := hk.coprime_dvd_right ⟨u, rfl⟩
        have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
        rw [h243]
        exact h3.pow_right 5)
      hdiv h1
  · exact OMA.P_oeis_a290815_R1_H2_R1_H2_R1_H1.kill_by_mod (q := 59049) (φ := 39366)
      (by norm_num) OMA.P_oeis_a290815_R1_H2_R1_H2_R1_H1.totient_59049
      (by norm_num) (by norm_num) he
      (by
        have h59 : (59049 : ℕ) = 9 ^ 5 := by norm_num
        rw [h59]
        exact pow_dvd_pow_of_dvd h9 5)
      (fun k hk => by
        have h3 : Nat.Coprime k 3 := hk.coprime_dvd_right ⟨u, rfl⟩
        have h59 : (59049 : ℕ) = 3 ^ 10 := by norm_num
        rw [h59]
        exact h3.pow_right 10)
      hdiv h2
  · exact OMA.P_oeis_a290815_R1_H2_R1_H2_R1_H1.kill_by_mod (q := 343) (φ := 294)
      (by norm_num) OMA.P_oeis_a290815_R1_H2_R1_H2_R1_H1.totient_343
      (by norm_num) (by norm_num) he
      (by
        have h75 : 7 ^ 5 ∣ (3 * u) ^ 5 := pow_dvd_pow_of_dvd h7 5
        exact dvd_trans (by norm_num : (343 : ℕ) ∣ 7 ^ 5) h75)
      (fun k hk => by
        have h7c : Nat.Coprime k 7 := hk.coprime_dvd_right h7
        have h343 : (343 : ℕ) = 7 ^ 3 := by norm_num
        rw [h343]
        exact h7c.pow_right 3)
      hdiv h3
