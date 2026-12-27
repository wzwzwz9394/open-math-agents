import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R2

-- Proof of step Bunyakovsky.bunyakovsky_conjecture.R2.H1:
-- Translation ring automorphism preserving irreducibility, degree, leading coefficient, and
-- Schinzel admissibility, together with elementary eventual strict positivity over ℤ[X].

open Polynomial

private noncomputable def shiftEquiv (c : ℤ) : ℤ[X] ≃+* ℤ[X] where
  toFun f := f.comp (X + C c)
  invFun f := f.comp (X - C c)
  left_inv f := by
    dsimp only
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_cancel, Polynomial.comp_X]
  right_inv f := by
    dsimp only
    rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_sub_cancel_right, Polynomial.comp_X]
  map_mul' f g := Polynomial.mul_comp f g (X + C c)
  map_add' _ _ := Polynomial.add_comp

private lemma irreducible_comp_X_add_C {f : ℤ[X]} (hf : Irreducible f) (c : ℤ) :
    Irreducible (f.comp (X + C c)) := by
  let e := shiftEquiv c
  change Irreducible (e f)
  refine ⟨?_, ?_⟩
  · intro hu
    have hf_unit : IsUnit f := by
      have h := IsUnit.map e.symm.toRingHom hu
      simpa using h
    exact hf.not_isUnit hf_unit
  · intro a b hab
    have hfab : f = e.symm a * e.symm b := by
      have h := congrArg e.symm hab
      rw [map_mul] at h
      simpa using h
    rcases hf.isUnit_or_isUnit hfab with ha | hb
    · left
      have h := IsUnit.map e.toRingHom ha
      simpa using h
    · right
      have h := IsUnit.map e.toRingHom hb
      simpa using h

private lemma bunyakovsky_comp_X_add_C {f : ℤ[X]} (hb : BunyakovskyCondition f) (c : ℤ) :
    BunyakovskyCondition (f.comp (X + C c)) := by
  let g := f.comp (X + C c)
  have hnat : g.natDegree = f.natDegree := by
    dsimp [g]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hlc : g.leadingCoeff = f.leadingCoeff := by
    dsimp [g]
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  have hg_ne0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    linarith [hb.2.2]
  have hf_nat : 1 ≤ f.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) hb.1)
  have hg_deg : 1 ≤ g.degree := by
    rw [Polynomial.degree_eq_natDegree hg_ne0]
    change ((1 : ℕ) : WithBot ℕ) ≤ (g.natDegree : WithBot ℕ)
    exact WithBot.coe_le_coe.mpr (by rw [hnat]; exact hf_nat)
  refine ⟨hg_deg, irreducible_comp_X_add_C hb.2.1 c, ?_⟩
  rw [hlc]
  exact hb.2.2

private lemma schinzel_comp_X_add_C {f : ℤ[X]} (hs : SchinzelCondition {f}) (N : ℕ) :
    SchinzelCondition {f.comp (X + C (N : ℤ))} := by
  intro p hp
  obtain ⟨n, hn⟩ := hs p hp
  have hfn : ¬ (p : ℤ) ∣ f.eval (n : ℤ) := hn f (Finset.mem_singleton_self f)
  let m : ℕ := p * N + n - N
  have hmN : m + N = p * N + n := by
    have hle : N ≤ p * N := Nat.le_mul_of_pos_left N hp.pos
    omega
  refine ⟨m, ?_⟩
  intro g hg
  have hgf : g = f.comp (X + C (N : ℤ)) := Finset.mem_singleton.mp hg
  subst hgf
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have heq : (m : ℤ) + (N : ℤ) = (n : ℤ) + (p : ℤ) * (N : ℤ) := by
    have hcast : ((m + N : ℕ) : ℤ) = ((p * N + n : ℕ) : ℤ) :=
      congrArg (fun k : ℕ => (k : ℤ)) hmN
    push_cast at hcast
    linarith
  intro hdvd
  apply hfn
  have hsub : (p : ℤ) ∣ f.eval ((m : ℤ) + (N : ℤ)) - f.eval (n : ℤ) := by
    have h1 := Polynomial.sub_dvd_eval_sub ((m : ℤ) + (N : ℤ)) (n : ℤ) f
    have h2 : (m : ℤ) + (N : ℤ) - (n : ℤ) = (p : ℤ) * (N : ℤ) := by linarith
    rw [h2] at h1
    exact dvd_trans (dvd_mul_right (p : ℤ) (N : ℤ)) h1
  have hfn_eq :
      f.eval (n : ℤ) = f.eval ((m : ℤ) + (N : ℤ)) - (f.eval ((m : ℤ) + (N : ℤ)) - f.eval (n : ℤ)) := by
    ring
  rw [hfn_eq]
  exact dvd_sub hdvd hsub

private lemma neg_abs_le_self (a : ℤ) : -|a| ≤ a := by
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_neg h]
    linarith

private lemma eventually_pos_of_bunyakovsky {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    (hlc : 0 < f.leadingCoeff) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 < f.eval (n : ℤ) := by
  let d : ℕ := f.natDegree
  let B : ℤ := ∑ i ∈ Finset.range d, |f.coeff i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨(B + 1).toNat + 1, fun n hn => ?_⟩
  have hxB : B + 1 ≤ (n : ℤ) := by
    have hcast : ((B + 1).toNat : ℤ) = B + 1 := Int.toNat_of_nonneg (by linarith)
    omega
  have hx1 : (1 : ℤ) ≤ (n : ℤ) := by linarith
  have hpow_pos : (0 : ℤ) < (n : ℤ) ^ (d - 1) := pow_pos (by linarith) (d - 1)
  have hsum_ge : -B * (n : ℤ) ^ (d - 1) ≤ ∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i := by
    calc -B * (n : ℤ) ^ (d - 1)
        = ∑ i ∈ Finset.range d, (-(|f.coeff i| * (n : ℤ) ^ (d - 1))) := by
            dsimp [B]
            rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
      _ ≤ ∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i := by
            apply Finset.sum_le_sum
            intro i hi
            have hid : i ≤ d - 1 := by
              have := Finset.mem_range.mp hi
              omega
            have hpi : (n : ℤ) ^ i ≤ (n : ℤ) ^ (d - 1) := pow_le_pow_right₀ hx1 hid
            have hpi0 : (0 : ℤ) ≤ (n : ℤ) ^ i := pow_nonneg (by linarith) i
            have h1 : -|f.coeff i| ≤ f.coeff i := neg_abs_le_self (f.coeff i)
            have h2 : -|f.coeff i| * (n : ℤ) ^ i ≤ f.coeff i * (n : ℤ) ^ i :=
              mul_le_mul_of_nonneg_right h1 hpi0
            have h3 : -(|f.coeff i| * (n : ℤ) ^ (d - 1)) ≤ -(|f.coeff i| * (n : ℤ) ^ i) := by
              apply neg_le_neg
              exact mul_le_mul_of_nonneg_left hpi (abs_nonneg _)
            linarith
  have heval : f.eval (n : ℤ) =
      (∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i) + f.coeff d * (n : ℤ) ^ d := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_range_succ (fun i => f.coeff i * (n : ℤ) ^ i) d
  have hlead : B * (n : ℤ) ^ (d - 1) + (n : ℤ) ^ (d - 1) ≤ f.coeff d * (n : ℤ) ^ d := by
    have hd_eq : d = (d - 1) + 1 := by omega
    have hlc1 : (1 : ℤ) ≤ f.coeff d := by
      change (1 : ℤ) ≤ f.coeff f.natDegree
      rw [Polynomial.coeff_natDegree]
      omega
    have hxd : (n : ℤ) ^ d = (n : ℤ) * (n : ℤ) ^ (d - 1) := by
      conv_lhs => rw [hd_eq]
      rw [pow_succ, mul_comm]
    have h1 : (n : ℤ) ^ d ≤ f.coeff d * (n : ℤ) ^ d := by
      have hxd0 : (0 : ℤ) ≤ (n : ℤ) ^ d := pow_nonneg (by linarith) d
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hlc1 hxd0
    have h2 : (B + 1) * (n : ℤ) ^ (d - 1) ≤ (n : ℤ) * (n : ℤ) ^ (d - 1) :=
      mul_le_mul_of_nonneg_right hxB hpow_pos.le
    have h3 : B * (n : ℤ) ^ (d - 1) + (n : ℤ) ^ (d - 1) = (B + 1) * (n : ℤ) ^ (d - 1) := by ring
    linarith
  linarith

theorem OMA.solution : OMA.R_Bunyakovsky_bunyakovsky_conjecture_R2.H1 := by
  intro f hb hs K
  have hf_nat : 1 ≤ f.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) hb.1)
  obtain ⟨N₀, hN₀⟩ := eventually_pos_of_bunyakovsky hf_nat hb.2.2
  let N : ℕ := max K N₀
  let g : ℤ[X] := f.comp (X + C (N : ℤ))
  have hgeval : ∀ m : ℕ, g.eval (m : ℤ) = f.eval ((m + N : ℕ) : ℤ) := by
    intro m
    dsimp [g]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨N, g, le_max_left K N₀, bunyakovsky_comp_X_add_C hb (N : ℤ),
    schinzel_comp_X_add_C hs N, ?_, hgeval⟩
  intro m
  rw [hgeval m]
  exact hN₀ (m + N) (le_trans (le_max_right K N₀) (Nat.le_add_left N m))
