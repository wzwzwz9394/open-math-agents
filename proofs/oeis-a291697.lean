import OMAStatements.S_oeis_a291697
import Mathlib

open OMA.S_oeis_a291697 PowerSeries Finset

-- F' = p L F with L even. Modulo p³ the odd series l (l' = L below degree p - 1) gives W = l + p l²/2 + p² l³/6 with
-- W' = l' (1 + p W), so F = 1 + p W below degree p, and [x^p] F = [x^(p-1)] L F = [x^(p-1)] L + p [x^p] W with p [x^p] W = 0.
theorem U {R : Type} [CommRing R] (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (F L : R⟦X⟧) (h0 : coeff 0 F = 1) (h : derivative R F = C (p : R) * (L * F)) (f : coeff p F = coeff (p - 1) (L * F))
    (o : ∀ n, coeff (2 * n + 1) L = 0) (q : (p : R) ^ 3 = 0) (v : ℕ → R) (u : ∀ n < p, 0 < n → n * v n = 1) : coeff p F = coeff (p - 1) L := by
  have a := u 2 (by omega) (by simp)
  have b := u 3 (by omega) (by simp)
  obtain ⟨l, l0, l1⟩ : ∃ l : R⟦X⟧, coeff 0 l = 0 ∧ ∀ n, coeff (n + 1) l = if n + 1 < p then coeff n L * v (n + 1) else 0 := ⟨X * .mk _, by simp, fun n => (coeff_succ_X_mul ..).trans (coeff_mk ..)⟩
  let W := l + C (p * v 2) * l ^ 2 + C (p ^ 2 * v 2 * v 3) * l ^ 3
  let E := 1 + C (p : R) * W
  have dl n : coeff n (derivative _ l) = if n + 1 < p then coeff n L else 0 := by
    have := u (n + 1)
    push_cast at this
    rw [coeff_derivative, l1]
    split_ifs with h
    · linear_combination coeff n L * this h (by simp)
    · simp
  have dW : derivative _ W = derivative _ l * E := by
    have J x y : x = y → C (R := R) x = C y := congrArg _
    have A := J _ _ a
    have B := J _ _ b
    have Q := J _ _ q
    simp only [W, E, map_add, map_mul, map_pow, Derivation.leibniz, derivative_C, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_one, map_zero, map_natCast] at *
    simp at *
    linear_combination l * derivative _ l * p * A + l ^ 2 * derivative _ l * p ^ 2 * C (v 2) * B - derivative _ l * C (v 2) * C (v 3) * l ^ 3 * Q
  have w : coeff p W * p = 0 := by
    have e n (h : n % 2 = 0) : coeff n l = 0 := by
      obtain _ | n := n
      · exact l0
      · rw [l1, show n = 2 * (n / 2) + 1 by omega, o]
        simp
    have : coeff p (l ^ 2) = 0 := by
      rw [pow_two, coeff_mul]
      refine sum_eq_zero fun x hx => ?_
      have := HasAntidiagonal.mem_antidiagonal.1 hx
      obtain h | h : x.1 % 2 = 0 ∨ x.2 % 2 = 0 := by grind [hp.eq_two_or_odd]
      all_goals simp [e _ h]
    have : coeff p l = 0 := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp.pos
      simp [l1]
    simp only [W, map_add, coeff_C_mul, *]
    linear_combination coeff p (l ^ 3) * v 2 * v 3 * q
  have E0 : coeff 0 E = 1 := by simp at l0; simp [E, W, l0]
  have k n (hn : n < p) (i : ∀ m ≤ n, coeff m F = coeff m E) : coeff n (L * F) = coeff n (derivative _ W) + coeff n (C (coeff (p - 1) L) * (X ^ (p - 1) * E)) := by
    rw [dW, ← map_add, ← mul_assoc, ← add_mul, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    have := HasAntidiagonal.mem_antidiagonal.1 hx
    rw [i _ (by omega), map_add (coeff x.1), dl, coeff_C_mul, coeff_X_pow]
    split_ifs <;> first | omega | simp [*]
  have c : ∀ n < p, coeff n F = coeff n E := fun n => n.strongRec fun n i hn => by
    obtain _ | n := n
    · rw [h0, E0]
    · have e := congrArg (coeff n) h
      rw [coeff_C_mul, k n (by omega) fun m hm => i m (by omega) (by omega), coeff_derivative, coeff_derivative, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega)] at e
      have := u (n + 1) hn (by simp)
      push_cast at this
      simp [E, coeff_one, -map_natCast]
      linear_combination v (n + 1) * e + (p * coeff (n + 1) W - coeff (n + 1) F) * this
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp.pos
  rw [f, k _ (by simp) fun m hm => c m (by grind), Nat.add_sub_cancel, coeff_derivative, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, E0]
  simp at w ⊢
  exact w

noncomputable def g (k : ℕ) : ℤ⟦X⟧ := C (2 * (2 * k + 1) : ℤ) * (X ^ (2 * k) * expand (2 * (2 * k + 1)) (by simp) (PowerSeries.mk 1))

theorem V (k : ℕ) : derivative ℤ (factor (2 * k + 1)) = g k * factor (2 * k + 1) ∧ constantCoeff (factor (2 * k + 1)) = 1 := by
  have t : (1 - X ^ (2 * k + 1)) * factor (2 * k + 1) = 1 + X ^ (2 * k + 1) := by
    simp [factor, mul_left_comm, Ring.mul_inverse_cancel, isUnit_iff_constantCoeff]
  constructor
  · have c := congrArg (derivative ℤ) t
    have s := congrArg (expand (R := ℤ) (2 * (2 * k + 1)) (by simp)) (mk_one_mul_one_sub_eq_one ℤ)
    simp [Derivation.leibniz_pow] at c s
    apply mul_left_cancel₀ (fun z => by simpa using congrArg constantCoeff z : (1 - X ^ (2 * k + 1) : ℤ⟦X⟧) ^ 2 ≠ 0)
    have e := g.eq_1 k
    simp at e
    linear_combination (1 - X ^ (2 * k + 1)) * c + ((2 * k + 1) * X ^ (2 * k) - (1 - X ^ (2 * k + 1)) * g k) * t - 2 * (2 * k + 1) * X ^ (2 * k) * s - (1 - X ^ (2 * (2 * k + 1))) * e
  · simpa using congrArg constantCoeff t

theorem OMA.solution : type_of% @OMA.S_oeis_a291697.main := by
  intro p hp h5
  let F (N : ℕ) := ∏ k ∈ range N, factor (2 * k + 1) ^ p
  let L (N : ℕ) := ∑ k ∈ range N, g k
  have h N : derivative ℤ (F N) = C (p : ℤ) * (L N * F N) := by
    induction N with
    | zero => simp [F, L]
    | succ N i =>
      simp only [F, L, prod_range_succ, sum_range_succ, Derivation.leibniz, Derivation.leibniz_pow, (V N).1, smul_eq_mul, nsmul_eq_mul] at *
      rw [i]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp.pos
      simp
      ring
  let N := (p + 1) / 2
  have o n : coeff (2 * n + 1) (L N) = 0 := by
    simp only [L, map_sum, g, coeff_C_mul, coeff_X_pow_mul', coeff_expand]
    refine sum_eq_zero fun k _ => ?_
    split_ifs with a b
    · have := dvd_of_mul_right_dvd b
      omega
    all_goals simp
  have c : coeff (p - 1) (L N) = 2 * p + 2 := by
    simp only [L, map_sum, g, coeff_C_mul, coeff_X_pow_mul', coeff_expand]
    obtain ⟨r, e⟩ : ∃ r, p = 2 * r + 3 := ⟨(p - 3) / 2, by have := hp.eq_two_or_odd; omega⟩
    rw [show N = r + 2 by omega, sum_range_succ, sum_range_succ', sum_eq_zero fun x hx => ?_]
    · simp [e, mul_add]
      ring
    · split_ifs with a b
      · have := Nat.dvd_add (dvd_of_mul_left_dvd b) (dvd_refl (2 * (x + 1) + 1))
        rw [show p - 1 - 2 * (x + 1) + (2 * (x + 1) + 1) = p by omega, Nat.dvd_prime hp] at this
        simp at hx
        omega
      all_goals simp
  have D (A : ℤ⟦X⟧) : derivative _ (map (Int.castRingHom (ZMod (p ^ 3))) A) = map (Int.castRingHom _) (derivative ℤ A) := by
    ext
    simp [coeff_derivative]
  have f : coeff p (F N) = coeff (p - 1) (L N * F N) := by
    have := congrArg (coeff (p - 1)) (h N)
    rw [coeff_derivative, Nat.sub_add_cancel hp.one_le, coeff_C_mul, Nat.cast_pred hp.pos] at this
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linarith)
  have := U (R := ZMod (p ^ 3)) p hp h5 (map (Int.castRingHom _) (F N)) (map (Int.castRingHom _) (L N)) (by rw [coeff_map]; simp [F, V]) (by rw [D, h]; simp) (by rw [← map_mul, coeff_map, coeff_map, f]) (by simp [o]) (by exact_mod_cast ZMod.natCast_self (p ^ 3)) (fun n => (n : ZMod (p ^ 3))⁻¹) fun n h g => ZMod.coe_mul_inv_eq_one _ ((Nat.coprime_of_lt_prime g.ne' h hp).symm.pow_right 3)
  rw [← c]
  simp at this
  exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this.symm
