import OMAReductions.R_mo_509684_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic

/-!
# The balanced-exponent primality criterion for MO 509684

Write X = 2^a and Y = 2^(b-a). The modular certificate forces each prime
divisor of N to be 1 modulo X. A proper factorization would then give
Y + 1 = Xuv + u + v with u and v positive. Thus Y > X, so X divides Y.
Now u + v - 1 is a positive multiple of X, forcing uv ≥ X and Y > X².
-/

-- Credit: @qwe75983 with OpenAI Codex

namespace OMA.P_mo_509684_R1_H2_R1_H1

private lemma prime_step {p E : ℕ} (hp : p.Prime) (odd : ¬ 2 ∣ p)
    (pos : 0 < E) (cert : (5 : ZMod p)^E = -1) (i : ℕ) (d : 2^i ∣ E)
    (prev : 2^i ∣ p - 1) : 2^(i+1) ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have nz : (5 : ZMod p) ≠ 0 := by
    intro zero
    rw [zero, zero_pow pos.ne'] at cert
    exact neg_ne_zero.mpr one_ne_zero cert.symm
  have neg : (-1 : ZMod p) ≠ 1 := by
    intro eq
    have z : ((2 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact (congrArg (fun x : ZMod p => x + 1) eq.symm).trans (neg_add_cancel _)
    have h := (ZMod.natCast_eq_zero_iff _ p).mp z
    have e := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp h
    exact odd (dvd_of_eq e)
  obtain ⟨u,hu⟩ := prev
  obtain ⟨w,hw⟩ := d
  have power : (-1 : ZMod p)^u = 1 := by
    have eq : E*u = (p-1)*w := by rw [hu,hw]; ring
    rw [← cert, ← pow_mul, eq, pow_mul, ZMod.pow_card_sub_one_eq_one nz, one_pow]
  have even : Even u := by
    by_contra he
    exact neg (((Nat.not_even_iff_odd.mp he).neg_one_pow).symm.trans power)
  rw [hu, pow_succ]
  exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp even)

private lemma no_product (a c u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hc : c ≤ 2*a)
    (eq : 2^c + 1 = 2^a * (u*v) + u + v) : False := by
  have lt : 2^a < (2:ℕ)^c := by
    have lo : 2^a ≤ 2^a * (u*v) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have ac : a ≤ c := le_of_not_gt fun h =>
    lt.not_ge (Nat.pow_le_pow_right (by decide) h.le)
  have d : 2^a ∣ u+v-1 := by
    have g : 2^c = 2^a * (u*v) + (u+v-1) := by omega
    have h : 2^a ∣ (2:ℕ)^c := pow_dvd_pow 2 ac
    rw [g] at h
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr h
  have lo := Nat.le_of_dvd (by omega : 0 < u+v-1) d
  have sum : 2^a + 1 ≤ u+v := by omega
  have prod : 2^a ≤ u*v := by nlinarith
  have bound : (2:ℕ)^c ≤ 2^a * 2^a := by
    rw [← pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by decide) hc
  have := Nat.mul_le_mul_left (2^a) prod
  omega

theorem main : OMA.R_mo_509684_R1_H2_R1.H1 := by
  intro a b ha hab hba N cert
  have fac : N = 2^a * 2^(b-a) + 2^a + 1 := by
    rw [← pow_add, Nat.add_sub_of_le hab.le]
  have big : 1 < N := by
    have : 0 < (2:ℕ)^a := by positivity
    omega
  have d : 2^a ∣ N-1 := by
    rw [fac, Nat.add_sub_cancel]
    exact dvd_add (dvd_mul_right _ _) (dvd_refl _)
  have even : 2 ∣ N-1 := (dvd_pow_self _ (by omega : a ≠ 0)).trans d
  have odd : ¬ 2 ∣ N := by omega
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime big.ne'
  have pd : p ∣ N := Nat.minFac_dvd N
  have pc : (5 : ZMod p)^((N-1)/2) = -1 := by
    simpa only [map_pow, map_ofNat, map_neg, map_one] using
      congrArg (ZMod.castHom pd (ZMod p)) cert
  have dx : ∀ i ≤ a, 2^i ∣ p-1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro le
      have half : 2^i ∣ (N-1)/2 := by
        have h : 2^(i+1) ∣ N-1 := (pow_dvd_pow 2 le).trans d
        rw [pow_succ'] at h
        obtain ⟨t,ht⟩ := h
        rw [ht, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        exact dvd_mul_right _ _
      exact prime_step hp (fun f => odd (f.trans pd)) (by omega) pc i half (ih (by omega))
  by_contra np
  have lt : p < N := (Nat.not_prime_iff_minFac_lt big).mp np
  obtain ⟨m,hm⟩ := pd
  have pp := hp.one_lt
  have mm : 1 < m := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  obtain ⟨u,hu⟩ := dx a le_rfl
  have pe : p = 2^a*u + 1 := by omega
  have dm : 2^a ∣ m-1 := by
    have eq : N-1 = 2^a*(u*m) + (m-1) := by
      have e : N = 2^a*(u*m) + m := by rw [hm,pe]; ring
      omega
    rw [eq] at d
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr d
  obtain ⟨v,hv⟩ := dm
  have me : m = 2^a*v + 1 := by omega
  have up : 1 ≤ u := by
    by_contra! h
    rw [show u = 0 by omega, mul_zero] at hu
    omega
  have vp : 1 ≤ v := by
    by_contra! h
    rw [show v = 0 by omega, mul_zero] at hv
    omega
  apply no_product a (b-a) u v up vp (by omega)
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a)
  suffices 2^a * (2^(b-a) + 1) + 1 = 2^a * (2^a*(u*v) + u + v) + 1 by omega
  calc
    _ = N := by rw [fac]; ring
    _ = _ := by rw [hm, pe, me]; ring

end OMA.P_mo_509684_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_509684_R1_H2_R1.H1 := OMA.P_mo_509684_R1_H2_R1_H1.main
