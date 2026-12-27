import OMAReductions.R_oeis_a326929_R1

-- Reduction oeis-a326929.R1.H1.R1 of step oeis-a326929.R1.H1
-- Credit: @zainhash

namespace OMA.R_oeis_a326929_R1_H1_R1

open OMA.S_oeis_a326929

theorem pal_window {n k : ℕ} (hp : Pal n)
    (hlo : 10 ^ k ≤ n) (hhi : n < 10 * 10 ^ k) :
    0 < n % 10 ∧ n % 10 * 10 ^ k ≤ n ∧ n < (n % 10 + 1) * 10 ^ k := by
  have hpos : 0 < n := (pow_pos (by decide : 0 < (10 : ℕ)) _).trans_le hlo
  let l := Nat.digits 10 n
  have hn : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne'
  have hlenLow : k < l.length := (Nat.lt_digits_length_iff (by decide) n).mpr hlo
  have hlenHigh : l.length ≤ k + 1 := (Nat.digits_length_le_iff (by decide) n).mpr (by
    simpa only [pow_succ, Nat.mul_comm] using hhi)
  have hk : l.dropLast.length = k := by rw [List.length_dropLast]; omega
  have hlast : l.getLast hn = n % 10 := by
    have hhead : l.head? = some (n % 10) := by
      simp only [l, Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hpos.ne',
        List.head?_cons]
    have hrev : l.reverse = l := hp
    have h := List.head?_reverse (l := l)
    rw [hrev, hhead, List.getLast?_eq_some_getLast hn] at h
    exact (Option.some.inj h).symm
  have hsplit := congrArg (Nat.ofDigits 10) (List.dropLast_append_getLast hn)
  simp only [Nat.ofDigits_append, Nat.ofDigits_singleton, hk, hlast] at hsplit
  have hrepr : Nat.ofDigits 10 l = n := Nat.ofDigits_digits 10 n
  rw [hrepr] at hsplit
  have hrest : Nat.ofDigits 10 l.dropLast < 10 ^ k := by
    rw [← hk]
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro d hd
    exact Nat.digits_lt_base (by decide) (List.dropLast_subset l hd)
  have hnz : n % 10 ≠ 0 := hlast ▸ Nat.getLast_digit_ne_zero 10 hpos.ne'
  refine ⟨Nat.pos_of_ne_zero hnz, ?_, ?_⟩
  · calc
      n % 10 * 10 ^ k = 10 ^ k * (n % 10) := Nat.mul_comm _ _
      _ ≤ Nat.ofDigits 10 l.dropLast + 10 ^ k * (n % 10) := Nat.le_add_left _ _
      _ = n := hsplit
  · calc
      n = Nat.ofDigits 10 l.dropLast + 10 ^ k * (n % 10) := hsplit.symm
      _ < 10 ^ k + 10 ^ k * (n % 10) := Nat.add_lt_add_right hrest _
      _ = (n % 10 + 1) * 10 ^ k := by ring

theorem pal_two_windows {n k : ℕ} (hp : Pal n)
    (hlo : 10 ^ k ≤ n) (hhi : n < 100 * 10 ^ k) :
    (0 < n % 10 ∧ n % 10 * 10 ^ k ≤ n ∧ n < (n % 10 + 1) * 10 ^ k) ∨
    (0 < n % 10 ∧ (n % 10 * 10) * 10 ^ k ≤ n ∧ n < ((n % 10 + 1) * 10) * 10 ^ k) := by
  by_cases h : n < 10 * 10 ^ k
  · exact Or.inl (pal_window hp hlo h)
  · right
    have H := pal_window (k := k + 1) hp
      (by simpa [pow_succ, Nat.mul_comm] using (Nat.le_of_not_gt h))
      (by rw [pow_succ, Nat.mul_comm (10 ^ k), ← Nat.mul_assoc]; exact hhi)
    simpa only [pow_succ, Nat.mul_comm (10 ^ k), ← Nat.mul_assoc] using H

theorem square_window {p k : ℕ} (hodd : Odd p) (hp : Pal p) (hsq : Pal (p^2))
    (hlo : 10 ^ k ≤ p) (hhi : p < 10 * 10 ^ k) :
    (p % 10 = 1 ∧ (10 ^ k)^2 ≤ p^2 ∧ p^2 < 2 * (10 ^ k)^2) ∨
    (p % 10 = 3 ∧ 9 * (10 ^ k)^2 ≤ p^2 ∧ p^2 < 10 * (10 ^ k)^2) := by
  obtain ⟨hd, hl, hu⟩ := pal_window hp hlo hhi
  let D := 10 ^ k
  change p % 10 * D ≤ p at hl
  change p < (p % 10 + 1) * D at hu
  have hD : 0 < D := by positivity
  have hslo : 10 ^ (k + k) ≤ p^2 := by
    rw [pow_add, ← pow_two]
    gcongr
  have hshi : p^2 < 100 * 10 ^ (k + k) := by
    rw [pow_add]
    calc
      p^2 < (10 * 10^k)^2 := by gcongr
      _ = 100 * (10^k * 10^k) := by ring
  have eqD : 10 ^ (k + k) = D^2 := by simp only [D, pow_add, pow_two]
  have hs := pal_two_windows hsq hslo hshi
  rw [eqD] at hs
  have hmod := Nat.odd_iff.mp hodd
  have hpl : p % 10 < 10 := Nat.mod_lt _ (by decide)
  have hsmod : p^2 % 10 = ((p % 10)^2) % 10 := by
    simp only [pow_two, Nat.mul_mod_mod, Nat.mod_mul_mod]
  rw [hsmod] at hs
  change (_ ∧ D^2 ≤ p^2 ∧ p^2 < 2 * D^2) ∨ (_ ∧ 9 * D^2 ≤ p^2 ∧ p^2 < 10 * D^2)
  have h_low : ((p % 10) * D)^2 ≤ p^2 := by gcongr
  have h_high : p^2 < ((p % 10 + 1) * D)^2 := by gcongr
  interval_cases a : p % 10 <;>
    first | omega | (simp [mul_pow] at hs h_low h_high ⊢; rcases hs with hs | hs <;> omega)

theorem strip {s : List ℕ} (hs : s.Palindrome) {n : ℕ} (hlen : s.length = n + 2) :
    ∃ d t, s = d :: (t ++ [d]) ∧ t.Palindrome ∧ t.length = n := by
  cases hs with
  | nil => simp at hlen
  | singleton d => simp at hlen
  | cons_concat d ht => exact ⟨d, _, rfl, ht, by simpa using hlen⟩

theorem wrap_value (d : ℕ) (s : List ℕ) :
    Nat.ofDigits 10 (d :: (s ++ [d])) = d + 10 * Nat.ofDigits 10 s + d * 10 ^ (s.length + 1) := by
  rw [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, pow_succ]
  ring

/-- A symmetric nonnegative coefficient list cannot acquire a same-length
palindrome by carrying. The leading and trailing entries force each other. -/
theorem palindrome_coeffs_unique {l r : List ℕ} (hl : l.Palindrome) (hr : r.Palindrome)
    (hlen : l.length = r.length) (hrd : ∀ d ∈ r, d < 10)
    (hv : Nat.ofDigits 10 l = Nat.ofDigits 10 r) : l = r := by
  induction hl generalizing r with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | singleton a =>
    cases hr with
    | nil => simp at hlen
    | singleton b => simpa [Nat.ofDigits_singleton] using hv
    | cons_concat b h => simp at hlen
  | @cons_concat a s hs ih =>
    obtain ⟨b,t,rfl,ht,htlen⟩ := strip hr (n := s.length) (by simpa using hlen.symm)
    have hb : b < 10 := hrd b (by simp)
    have hbt : ∀ d ∈ t, d < 10 := fun d hd => hrd d (by simp [hd])
    have hlow := congrArg (· % 10) hv
    simp only [Nat.ofDigits_cons, Nat.add_mul_mod_self_left] at hlow
    rw [Nat.mod_eq_of_lt hb] at hlow
    rw [wrap_value, wrap_value, htlen] at hv
    have hbound := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) hbt
    rw [htlen] at hbound
    have hlt : b + 10 * Nat.ofDigits 10 t + b * 10 ^ (s.length + 1) <
        (b + 1) * 10 ^ (s.length + 1) := by
      rw [pow_succ, Nat.add_mul, one_mul]
      omega
    have hab : a ≤ b := by
      by_contra! hc
      have hm := Nat.mul_le_mul_right (10 ^ (s.length + 1)) hc
      change (b+1) * 10 ^ (s.length+1) ≤ a * 10 ^ (s.length+1) at hm
      omega
    have heq : a = b := by omega
    rw [← heq] at hv ⊢
    have heq' : Nat.ofDigits 10 s = Nat.ofDigits 10 t := by omega
    rw [ih ht htlen.symm hbt heq']

theorem window_of_pal_powers {p k : ℕ} (hpmod : p % 10 = 1)
    (hlo : 10 ^ k ≤ p) (hhi : p < 2 * 10 ^ k) {e : ℕ}
    (hpal : ∀ i ≤ e, Pal (p^i)) : (10 ^ k)^e ≤ p^e ∧ p^e < 2 * (10 ^ k)^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    obtain ⟨hl, hu⟩ := ih (fun i hi => hpal i (by omega))
    have hmod (i : ℕ) : p^i % 10 = 1 := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, Nat.mul_mod, ih,hpmod]
    have hl' : (10 ^ k)^(e+1) ≤ p^(e+1) := by
      rw [pow_succ, pow_succ]
      gcongr
    have hu' : p^(e+1) < 10 * (10 ^ k)^(e+1) := by
      calc
        p^(e+1) < (2 * (10^k)^e) * (2 * 10^k) := by
          rw [pow_succ]
          gcongr
        _ = 4 * (10^k)^(e+1) := by rw [pow_succ]; ring
        _ < 10 * (10^k)^(e+1) := by gcongr; decide
    have h := pal_window (k := k*(e+1)) (hpal (e+1) (le_refl _))
      (by simpa only [pow_mul] using hl') (by simpa only [pow_mul] using hu')
    rw [hmod, pow_mul] at h
    exact ⟨hl', h.2.2⟩

open Polynomial

theorem digits_as_fin_sum (l : List ℕ) :
    Nat.ofDigits 10 l = ∑ i : Fin l.length, l[i.val] * 10^i.val := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons]
    rw [Nat.ofDigits_cons, ih, Fin.sum_univ_succ]
    simp only [List.getElem_cons_zero, Fin.val_zero, pow_zero, mul_one,
      Fin.val_succ, List.getElem_cons_succ, pow_succ, ← Nat.mul_assoc]
    rw [← Finset.sum_mul, Nat.mul_comm 10]

theorem poly_coeffs_value (P : ℕ[X]) (N : ℕ) (hN : P.natDegree ≤ N) :
    Nat.ofDigits 10 (List.ofFn fun i : Fin (N+1) => P.coeff i) = P.eval 10 := by
  rw [digits_as_fin_sum, Polynomial.eval_eq_sum_range' (n := N+1) (by omega)]
  simp only [List.getElem_ofFn]
  rw [List.length_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => P.coeff i * 10^i) (N+1)

theorem pal_poly_coeffs (P : ℕ[X]) (hp : P.reverse = P) :
    (List.ofFn fun i : Fin (P.natDegree+1) => P.coeff i).Palindrome := by
  apply List.Palindrome.of_reverse_eq
  apply List.ext_getElem
  · simp
  · intro i hi h'i
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn] at hi h'i ⊢
    have h := congrArg (fun Q : ℕ[X] => Q.coeff i) hp
    simp only [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega : i ≤ P.natDegree)] at h
    convert h using 2; omega

theorem coeffwise_pow_le {P Q : ℕ[X]} (h : ∀ j, P.coeff j ≤ Q.coeff j)
    (e j : ℕ) : (P^e).coeff j ≤ (Q^e).coeff j := by
  induction e generalizing j with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul (ih _) (h _)

theorem fifth_coeff_ge_ten {P : ℕ[X]} {k : ℕ} (hk : 0 < k)
    (h0 : P.coeff 0 = 1) (hk1 : P.coeff k = 1) : 10 ≤ (P^5).coeff (2*k) := by
  have hdom : ∀ j, (((1 : ℕ[X]) + X^k).coeff j) ≤ P.coeff j := by
    intro j
    by_cases hj : j = 0
    · subst j
      simp [Polynomial.coeff_X_pow, hk.ne, h0]
    by_cases hj' : j = k
    · subst j
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hk.ne', hk1]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hj, hj']
  have h := coeffwise_pow_le hdom 5 (2*k)
  have hbin : ((1 : ℕ[X]) + X^k)^5 =
      1 + 5 * X^k + 10 * X^(2*k) + 10 * X^(3*k) + 5 * X^(4*k) + X^(5*k) := by
    simp only [pow_mul']
    ring
  rw [hbin] at h
  have hne1 : k ≠ 2*k := by omega
  have hnz : 2*k ≠ 0 := by omega
  simpa [Polynomial.coeff_one, Polynomial.coeff_X_pow, Ne.symm hne1, hk.ne', hnz] using h

/-- The fifth power of a palindromic digit polynomial has a coefficient at
least ten. The palindromic lower powers fix its decimal length. -/
theorem no_pal_fifth {p k : ℕ} (hk : 0 < k) (hpmod : p % 10 = 1)
    (hlo : 10^k ≤ p) (hhi : p < 2 * 10^k) (hpal : ∀ i ≤ 5, Pal (p^i)) : False := by
  let l := Nat.digits 10 p
  have hlen : l.length = k+1 := by
    have h1 := (Nat.lt_digits_length_iff (by decide : 1 < (10 : ℕ)) p).mpr hlo
    have h2 := (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) p).mpr
      (show p < 10^(k+1) by rw [pow_succ]; omega)
    change k < l.length at h1
    change l.length ≤ k+1 at h2
    omega
  have hlo' : 0 < l.length := by omega
  have hk' : k < l.length := by omega
  have hp0 : p ≠ 0 := (pow_pos (by decide : 0 < (10 : ℕ)) _).trans_le hlo |>.ne'
  have hrev : l.reverse = l := by simpa only [Pal, pow_one, l] using hpal 1 (by decide)
  have hl0 : l[0] = 1 := by
    have hhead : l.head? = some 1 := by
      simp [l, Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hp0, hpmod]
    rwa [List.head?_eq_getElem?, List.getElem?_eq_getElem hlo', Option.some.injEq] at hhead
  have hlk : l[k] = 1 := by
    have h0 : 0 < l.reverse.length := by simpa using hlo'
    have h := List.getElem_reverse (l := l) h0
    simp only [Nat.sub_zero] at h
    calc
      l[k] = l[l.length-1] := by congr 1; omega
      _ = l.reverse[0] := h.symm
      _ = l[0] := by congr 1
      _ = 1 := hl0
  let P : ℕ[X] := Polynomial.ofFn l.length (fun i => l[i.val])
  have hc (i : ℕ) (hi : i < l.length) : P.coeff i = l[i] := by
    exact Polynomial.ofFn_coeff_eq_val_of_lt _ hi
  have hc0 : P.coeff 0 = 1 := (hc _ hlo').trans hl0
  have hck : P.coeff k = 1 := (hc _ hk').trans hlk
  have hdeg : P.natDegree = k := by
    have hlower := Polynomial.le_natDegree_of_ne_zero (show P.coeff k ≠ 0 by simp [hck])
    have hupper := Polynomial.ofFn_natDegree_lt hlo' (fun i => l[i.val])
    change P.natDegree < l.length at hupper
    omega
  have hPR : P.reverse = P := by
    ext i
    rw [Polynomial.coeff_reverse, hdeg]
    by_cases hi : i ≤ k
    · rw [Polynomial.revAt_le hi, hc _ (by omega), hc _ (by omega)]
      have hir : i < l.reverse.length := by simpa using (show i < l.length by omega)
      have h := List.getElem_reverse (l := l) hir
      calc
        l[k-i] = l[l.length-1-i] := by congr 1; omega
        _ = l.reverse[i] := h.symm
        _ = l[i] := by congr 1
    · have he : Polynomial.revAt k i = i := Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)
      rw [he]
  have hEval : P.eval 10 = p := by
    rw [show P = Polynomial.ofFn l.length (fun i => l[i.val]) from rfl,
      Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
    rw [← digits_as_fin_sum]
    exact Nat.ofDigits_digits 10 p
  let Q := P^5
  have hreverse (e : ℕ) : (P^(e+1)).reverse = P^(e+1) := by
    induction e with
    | zero => simpa only [Nat.zero_add, pow_one] using hPR
    | succ e ih => rw [pow_succ _ (e+1),
        Polynomial.reverse_mul_of_domain, ih, hPR]
  have hQR : Q.reverse = Q := hreverse 4
  have hqdeg : Q.natDegree = 5*k := by simp [Q, Polynomial.natDegree_pow, hdeg]
  let c := List.ofFn fun i : Fin (Q.natDegree+1) => Q.coeff i
  have hcp : c.Palindrome := pal_poly_coeffs Q hQR
  let r := Nat.digits 10 (p^5)
  have hrp : r.Palindrome := List.Palindrome.of_reverse_eq (hpal 5 (by decide))
  obtain ⟨hwl, hwu⟩ := window_of_pal_powers hpmod hlo hhi hpal
  have hrl : r.length = 5*k+1 := by
    have H : (10^k)^5 = (10:ℕ)^(5*k) := by rw [pow_mul']
    have h1 := (Nat.lt_digits_length_iff (by decide : 1 < (10 : ℕ)) (p^5)).mpr (H ▸ hwl)
    have h2 := (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) (p^5)).mpr
      (show p^5 < 10^(5*k+1) by rw [pow_succ (10 : ℕ) (5*k), ← H]; omega)
    change 5*k < r.length at h1
    change r.length ≤ 5*k+1 at h2
    omega
  have hcl : c.length = Q.natDegree+1 := List.length_ofFn
  have heq : c = r := by
    apply palindrome_coeffs_unique hcp hrp (by rw [hcl,hqdeg,hrl])
    · intro d hd
      exact Nat.digits_lt_base (by decide) hd
    · rw [show Nat.ofDigits 10 c = Q.eval 10 from poly_coeffs_value Q _ le_rfl]
      simp only [Q, Polynomial.eval_pow, hEval]
      exact (Nat.ofDigits_digits 10 (p^5)).symm
  have hbig : 10 ≤ Q.coeff (2*k) := fifth_coeff_ge_ten hk hc0 hck
  have hmem : Q.coeff (2*k) ∈ c := by
    apply (List.mem_ofFn' _ _).mpr
    exact ⟨⟨2*k, by rw [hqdeg]; omega⟩, rfl⟩
  rw [heq] at hmem
  exact (Nat.not_lt_of_ge hbig) (Nat.digits_lt_base (by decide) hmem)

theorem pal_powers_of_spec {p e : ℕ} (hp : p.Prime) (hs : spec (p^e)) :
    ∀ i ≤ e, Pal (p^i) := by
  intro i hi
  exact hs.1 _ ((Nat.mem_divisors_prime_pow hp e).mpr ⟨i, hi, rfl⟩)

theorem mean_prime_pow {p e : ℕ} (hp : p.Prime) (hs : spec (p^e)) :
    ∃ m, Pal m ∧ (e+1)*m = ∑ i ∈ Finset.range (e+1), p^i := by
  obtain ⟨_, hd, hm⟩ := hs
  have hcard : (p^e).divisors.card = e+1 := by simp [Nat.divisors_prime_pow hp]
  have hsum : (p^e).divisors.sum id = ∑ i ∈ Finset.range (e+1), p^i := by
    simp [Nat.divisors_prime_pow hp]
  rw [hcard, hsum] at hd hm
  exact ⟨_, hm, Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr hd)⟩

theorem geom_window {p D e : ℕ} (hD : 10 ≤ D)
    (hp : ∀ i ≤ e, p^i < 2 * D^i) : ∑ i ∈ Finset.range (e+1), p^i ≤ 3 * D^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have h₁ := ih (fun i hi => hp i (by omega))
    have h₂ := hp (e+1) (le_refl _)
    have h₃ : 3 * D^e ≤ D^(e+1) := by
      rw [pow_succ]
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (D^e) (show 3 ≤ D by omega)
    omega

theorem sum_window {p D e : ℕ} (hD : 10 ≤ D) (he : 1 ≤ e) (hl : D^e ≤ p^e)
    (hb : ∀ i ≤ e, p^i < 2 * D^i) :
    D^e ≤ ∑ i ∈ Finset.range (e+1), p^i ∧ 10*(∑ i ∈ Finset.range (e+1), p^i) < 23 * D^e := by
  obtain ⟨f,rfl⟩ : ∃ f, e = f+1 := ⟨e-1, by omega⟩
  have h₁ := geom_window hD (e := f) (fun i hi => hb i (by omega))
  have h₂ := hb (f+1) (le_refl _)
  have h₃ : 10 * D^f ≤ D^(f+1) := by
    rw [pow_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (D^f) hD
  rw [Finset.sum_range_succ]
  omega

theorem digit_three_cube_impossible {p k : ℕ} (hp3 : p % 10 = 3) (hpal : Pal p)
    (hlo : 10^k ≤ p) (hhi : p < 10 * 10^k) (hsqlo : 9 * (10^k)^2 ≤ p^2)
    (hsqhi : p^2 < 10 * (10^k)^2) (hcube : Pal (p^3)) : False := by
  let D := 10^k
  have hw := pal_window hpal hlo hhi
  rw [hp3] at hw
  have h₁ : 27 * D^3 ≤ p^3 := calc
    27 * D^3 = (9 * D^2) * (3 * D) := by ring
    _ ≤ p^2 * p := Nat.mul_le_mul hsqlo hw.2.1
    _ = p^3 := by ring
  have h₂ : p^3 < 40 * D^3 := calc
    p^3 = p^2 * p := by ring
    _ < (10 * D^2) * (4 * D) := by gcongr; exact hw.2.2
    _ = 40 * D^3 := by ring
  have hmod : p^3 % 10 = 7 := by
    calc
      _ = (p % 10)^3 % 10 := (show p ≡ p % 10 [MOD 10] from by simp [Nat.ModEq]).pow 3
      _ = _ := by simp [hp3]
  have Hd : 10^(k*3) = D^3 := by rw [pow_mul]
  have hz := pal_two_windows hcube (show 10^(k*3) ≤ p^3 by rw [Hd]; omega)
    (show p^3 < 100 * 10^(k*3) by rw [Hd]; omega)
  rw [Hd,hmod] at hz
  rcases hz with h | h <;> norm_num at h <;> omega

theorem digit_three_square_mean_impossible {p k m : ℕ} (hk : 0 < k) (hp3 : p % 10 = 3)
    (hp : Pal p) (hl : 10^k ≤ p) (hu : p < 10 * 10^k) (hslo : 9 * (10^k)^2 ≤ p^2)
    (hshi : p^2 < 10 * (10^k)^2) (hm : Pal m) (heq : 3*m = 1+p+p^2) : False := by
  let D := 10^k
  have hD : 10 ≤ D := pow_le_pow_right₀ (by decide : 1 ≤ (10 : ℕ)) hk
  have hw := pal_window hp hl hu
  rw [hp3] at hw
  have hh := hw.2.2
  change p < 4 * D at hh
  have hb : p+1 ≤ D^2 := calc
    p+1 ≤ 4*D := by omega
    _ ≤ D^2 := by rw [pow_two]; exact Nat.mul_le_mul_right D (by omega)
  have hm1 : m % 10 = 1 := by
    have H : p^2 % 10 = 9 := by
      calc
        _ = (p % 10)^2 % 10 := (show p ≡ p % 10 [MOD 10] from by simp [Nat.ModEq]).pow 2
        _ = _ := by simp [hp3]
    omega
  have hd : 10^(k*2) = D^2 := by rw [pow_mul]
  change 9*D^2 ≤ p^2 at hslo
  change p^2 < 10*D^2 at hshi
  have hL : D^2 ≤ m := by omega
  have hU : m < 10*D^2 := by omega
  have h := pal_window hm (hd.symm ▸ hL) (hd.symm ▸ hU)
  rw [hd,hm1] at h
  omega

theorem pow_mod_ten_of_one {p : ℕ} (hp : p % 10 = 1) (i : ℕ) : p^i % 10 = 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hp]

theorem mean_four_mod {p m : ℕ} (hp : p % 10 = 1)
    (h : 5*m = 1+p+p^2+p^3+p^4) : m % 10 = 1 := by
  let t := p/10
  have he : p = 10*t+1 := by dsimp [t]; omega
  have hs : 1+p+p^2+p^3+p^4 = 5 + 50*(2*t+20*t^2+100*t^3+200*t^4) := by
    conv_lhs => rw [he]
    ring
  rw [hs] at h
  omega

theorem no_mean_of_one {p k e m : ℕ} (hk : 0 < k) (he : 2 ≤ e) (he' : e ≤ 4)
    (hpmod : p % 10 = 1) (hl : 10^k ≤ p) (hu : p < 2*10^k)
    (hp : ∀ i ≤ e, Pal (p^i)) (hm : Pal m) (hmean : (e+1)*m = ∑ i ∈ Finset.range (e+1), p^i) : False := by
  let D := 10^k
  have hD : 10 ≤ D := pow_le_pow_right₀ (by decide : 1 ≤ (10 : ℕ)) hk
  have hB (i : ℕ) (hi : i ≤ e) : D^i ≤ p^i ∧ p^i < 2*D^i :=
    window_of_pal_powers hpmod hl hu (fun j hj => hp j (hj.trans hi))
  have hsum := sum_window (e := e) hD (by omega) (hB e le_rfl).1 (fun i hi => (hB i hi).2)
  let j := k*e-1
  let E := 10^j
  have hej : j+1 = k*e := by
    have hkp := Nat.mul_pos hk (show 0 < e by omega)
    dsimp [j]; omega
  have hDE : D^e = 10*E := by
    change (10^k)^e = 10 * 10^j
    rw [← pow_mul, ← hej, pow_succ, Nat.mul_comm]
  rw [hDE, ← hmean] at hsum
  have hs2 := pow_mod_ten_of_one hpmod 2
  have hs3 := pow_mod_ten_of_one hpmod 3
  have hs4 := pow_mod_ten_of_one hpmod 4
  interval_cases e
  · have hmod : m % 10 = 1 := by
      have hS : (3*m) = 1+p+p^2 := by
        simpa [Finset.sum_range_succ, Nat.add_assoc] using hmean
      omega
    have hw := pal_window (k := j) hm (by change E ≤ m; omega) (by change m < 10*E; omega)
    rw [hmod] at hw
    have H : m < 2*E := hw.2.2
    omega
  · have hmod : m % 10 = 1 ∨ m % 10 = 6 := by
      have hS : (4*m) = 1+p+p^2+p^3 := by
        simpa [Finset.sum_range_succ, Nat.add_assoc] using hmean
      omega
    have hw := pal_window (k := j) hm (by change E ≤ m; omega) (by change m < 10*E; omega)
    rcases hmod with h | h <;> rw [h] at hw <;> change _ ∧ _*_ ≤ m ∧ m < _*_ at hw <;> omega
  · have hmod : m % 10 = 1 := mean_four_mod hpmod (by
        simpa [Finset.sum_range_succ, Nat.add_assoc] using hmean)
    have hw := pal_window (k := j) hm (by change E ≤ m; omega) (by change m < 10*E; omega)
    rw [hmod] at hw
    have H : m < 2*E := hw.2.2
    omega

theorem no_odd_composite_prime_power {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : 2 ≤ e) (hlarge : 10 < p^e) (hs : spec (p^e)) : False := by
  have hpal := pal_powers_of_spec hp hs
  by_cases hsmall : p < 10
  · have hsmall' : p = 3 ∨ p = 5 ∨ p = 7 := by
      have hpos := hp.two_le
      have hpodd := Nat.odd_iff.mp hodd
      interval_cases p <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
          omega | exact ((by decide : ¬ Nat.Prime 9) hp).elim
    rcases hsmall' with rfl | rfl | rfl
    · have he3 : 3 ≤ e := by
        by_contra! h
        have he2 : e = 2 := by omega
        subst e
        norm_num at hlarge
      exact (by unfold Pal; decide : ¬ Pal (3^3)) (hpal 3 he3)
    · exact (by unfold Pal; decide : ¬ Pal (5^2)) (hpal 2 he)
    · exact (by unfold Pal; decide : ¬ Pal (7^2)) (hpal 2 he)
  let k := Nat.log 10 p
  have hk : 0 < k := by
    exact (Nat.log_pos (by decide) (Nat.le_of_not_gt hsmall))
  have hl : 10^k ≤ p := Nat.pow_log_le_self _ hp.ne_zero
  have hu : p < 10*10^k := by
    simpa [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < (10 : ℕ)) p
  have hpPal : Pal p := by simpa using hpal 1 (by omega)
  obtain ⟨m,hm,heq⟩ := mean_prime_pow hp hs
  rcases square_window hodd hpPal (hpal 2 he) hl hu with ⟨hp1,_,_⟩ | ⟨hp3,hslo,hshi⟩
  · have hu' := (pal_window hpPal hl hu).2.2
    rw [hp1] at hu'
    by_cases he5 : 5 ≤ e
    · exact no_pal_fifth hk hp1 hl hu' (fun i hi => hpal i (hi.trans he5))
    exact no_mean_of_one hk he (by omega) hp1 hl hu' hpal hm heq
  · by_cases he3 : 3 ≤ e
    · exact digit_three_cube_impossible hp3 hpPal hl hu hslo hshi (hpal 3 he3)
    have he2 : e = 2 := by omega
    subst e
    apply digit_three_square_mean_impossible hk hp3 hpPal hl hu hslo hshi hm
    simpa [Finset.sum_range_succ, Nat.add_assoc] using heq

theorem semiprime_info {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : p ≠ q)
    (hs : spec (p*q)) : Pal p ∧ Pal q ∧ Pal (p*q) ∧ ∃ m, Pal m ∧ 4*m = (p+1)*(q+1) := by
  obtain ⟨ha, hd, hm⟩ := hs
  have hpq := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  have pc : p.Coprime q := (hp.coprime_iff_not_dvd).mpr fun h => hn ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have haP : Pal p := ha p (Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hpq⟩)
  have haQ : Pal q := ha q (Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hpq⟩)
  have haPQ : Pal (p*q) := ha _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hpq⟩)
  have hc : (p*q).divisors.card = 4 := by
    rw [pc.card_divisors_mul, hp.divisors, hq.divisors]
    simp [Ne.symm hp.ne_one, Ne.symm hq.ne_one]
  have hsum : (p*q).divisors.sum id = (p+1)*(q+1) := by
    change (∑ d ∈ (p*q).divisors, d) = _
    rw [pc.sum_divisors_mul, hp.divisors, hq.divisors]
    simp [Ne.symm hp.ne_one, Ne.symm hq.ne_one, Nat.add_comm]
  rw [hc,hsum] at hd hm
  exact ⟨haP,haQ,haPQ,_,hm,Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr hd)⟩

theorem prime_divisor_odd {p t : ℕ} (hp : p.Prime) (hd : p ∣ t) (ht : Odd t) : Odd p := by
  rcases hp.eq_two_or_odd' with h | h
  · rw [h] at hd
    exact ((Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr hd)).elim
  · exact h

theorem odd_prime_digit {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : 5 < p) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have hh := Nat.odd_iff.mp ho
  have h5 : ¬ 5 ∣ p := by
    intro hd
    have H := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp hd
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at h5
  omega

theorem pal_at_log {n : ℕ} (hn : n ≠ 0) (hp : Pal n) :
    0 < n%10 ∧ n%10 * 10 ^ (Nat.log 10 n) ≤ n ∧ n < (n%10+1) * 10 ^ (Nat.log 10 n) := by
  apply pal_window hp (Nat.pow_log_le_self _ hn)
  simpa [pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < (10:ℕ)) n

theorem small_odd_prime {p : ℕ} (hp : p.Prime) (hop : Odd p) (hlt : p < 11) :
    p = 3 ∨ p = 5 ∨ p = 7 := by
  have hplo := hp.two_le
  have hpo := Nat.odd_iff.mp hop
  interval_cases p <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
      omega | exact ((by decide : ¬ Nat.Prime 9) hp).elim

theorem smaller_semiprime_digits {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p)
    (hoq : Odd q) (hlp : p < 11) (hq11 : 11 ≤ q) (hqPal : Pal q)
    (htPal : Pal (p*q)) (hm : Pal m) (heq : 4*m = (p+1)*(q+1)) : False := by
  let k := Nat.log 10 q
  let D := 10^k
  have hD : 10 ≤ D := pow_le_pow_right₀ (by decide : 1 ≤ (10:ℕ))
    (Nat.log_pos (by decide) (by omega : 10 ≤ q))
  have hD10 : D % 10 = 0 := by
    obtain ⟨j,hj⟩ : ∃ j, k = j+1 := ⟨k-1, by
      have H : 0 < k := Nat.log_pos (by decide) (by omega : 10 ≤ q)
      omega⟩
    simp [D,hj,pow_succ]
  have hqLo : D ≤ q := Nat.pow_log_le_self _ hq.ne_zero
  have hqHi : q < 10*D := by
    simpa [D,k,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < (10:ℕ)) q
  have hqW := pal_at_log hq.ne_zero hqPal
  change _ ∧ (q%10)*D ≤ q ∧ q < (q%10+1)*D at hqW
  have hdigits := odd_prime_digit hq hoq (by omega)
  have hps := small_odd_prime hp hop hlp
  rcases hps with rfl | rfl | rfl
  · have hmq : m=q+1 := by omega
    have hmnon : m ≠ 0 := by omega
    have hm0 := (pal_at_log hmnon hm).1
    have ha : q%10 ≤ 8 := by omega
    have hmD : m < 10*D := by
      have H : (q%10+1)*D ≤ 9*D := Nat.mul_le_mul_right D (by omega)
      omega
    have hmW := pal_window (k := k) hm (by change D ≤ m; omega) hmD
    have hc : m%10 = q%10+1 := by omega
    rw [hc] at hmW
    change _ ∧ (q%10+1)*D ≤ m ∧ _ at hmW
    have H : m = (q%10+1)*D := by omega
    have hn : m%10 = 0 := by rw [H, Nat.mul_mod, hD10]; simp
    omega
  · have hqodd := Nat.odd_iff.mp hoq
    have hmod : (5*q)%10 = 5 := by omega
    have htW := pal_two_windows (k := k) htPal (by change D ≤ 5*q; omega)
      (by change 5*q < 100*D; omega)
    rw [hmod] at htW
    have h5q : 5*q < 6*D := by rcases htW with h | h <;> omega
    have hqa : q%10 = 1 := by
      rcases hdigits with h | h | h | h <;> rw [h] at hqW <;> omega
    have hmean : 2*m = 3*(q+1) := by omega
    have hmW := pal_window (k := k) hm (by change D ≤ m; omega) (by change m < 10*D; omega)
    have hmDigit : m%10 = 1 := by
      have h0 := hmW.1
      have h1 : m < 2*D := by omega
      by_contra! H
      have h2 : 2*D ≤ (m%10)*D := Nat.mul_le_mul_right D (by omega)
      have h3 : (m%10)*D ≤ m := hmW.2.1
      omega
    omega
  · have htW := pal_two_windows (k := k) htPal (by change D ≤ 7*q; omega)
      (by change 7*q < 100*D; omega)
    have hqa : q%10 = 1 := by
      have H : (7*q)%10 = (7 * (q%10))%10 := by omega
      change (_ ∧ _*D ≤ 7*q ∧ 7*q < _*D) ∨ (_ ∧ _*D ≤ 7*q ∧ 7*q < _*D) at htW
      rcases hdigits with h | h | h | h
      · exact h
      all_goals
        rw [H,h] at htW
        rw [h] at hqW
        norm_num at htW hqW
        rcases htW with hA | hB <;> omega
    have hmod : (7*q)%10 = 7 := by omega
    rw [hmod] at htW
    have h7q : 7*q < 8*D := by rcases htW with h | h <;> omega
    have hmean : m = 2*(q+1) := by omega
    have hmDigit : m%10 = 4 := by omega
    have hmW := pal_window (k := k) hm (by change D ≤ m; omega) (by change m < 10*D; omega)
    rw [hmDigit] at hmW
    change _ ∧ 4*D ≤ m ∧ _ at hmW
    omega

/-- Matching the leading and trailing digits of the product and mean leaves
only the prime digit pair 1 and 3. -/
theorem large_semiprime_window {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (h11p : 11 ≤ p) (h11q : 11 ≤ q)
    (hpp : Pal p) (hqp : Pal q) (hnp : Pal (p*q)) (hmp : Pal m)
    (heq : 4*m = (p+1)*(q+1)) :
    ((p%10 = 1 ∧ q%10 = 3) ∨ (p%10 = 3 ∧ q%10 = 1)) ∧
    m % 10 = 7 ∧ let j := Nat.log 10 p + Nat.log 10 q - 1
    7 * 10^j ≤ m ∧ m < 8 * 10^j := by
  let k := Nat.log 10 p
  let l := Nat.log 10 q
  let A := 10^k
  let B := 10^l
  let D := 10^(k+l)
  let j := k+l-1
  let E := 10^j
  let n := p*q
  change 4*m = (p+1)*(q+1) at heq
  have hD : D = A*B := by dsimp [D,A,B]; rw [pow_add]
  have hk : 0 < k := Nat.log_pos (by decide) (by omega : 10 ≤ p)
  have hl : 0 < l := Nat.log_pos (by decide) (by omega : 10 ≤ q)
  have hDE : D = 10*E := by
    have hj : k+l = j+1 := by dsimp [j]; omega
    dsimp only [D,E]
    rw [hj,pow_succ,Nat.mul_comm]
  have hpD := odd_prime_digit hp hop (by omega)
  have hqD := odd_prime_digit hq hoq (by omega)
  obtain ⟨_,hpl,hpu⟩ := pal_at_log hp.ne_zero hpp
  obtain ⟨_,hql,hqu⟩ := pal_at_log hq.ne_zero hqp
  change p%10*A ≤ p at hpl
  change p < (p%10+1)*A at hpu
  change q%10*B ≤ q at hql
  change q < (q%10+1)*B at hqu
  have hnrange : (p%10)*(q%10)*D ≤ n ∧ n < (p%10+1)*(q%10+1)*D := by
    rw [hD]
    constructor
    · calc
        _ = (p%10*A)*(q%10*B) := by ring
        _ ≤ n := Nat.mul_le_mul hpl hql
    · calc
        n < ((p%10+1)*A)*((q%10+1)*B) := by dsimp [n]; gcongr
        _ = _ := by ring
  have hnlo : D ≤ n := by
    rw [hD]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ hp.ne_zero) (Nat.pow_log_le_self _ hq.ne_zero)
  have hnhi : n < 100*D := by
    have H₁ : p%10+1 ≤ 10 := by omega
    have H₂ : q%10+1 ≤ 10 := by omega
    have H : (p%10+1)*(q%10+1) ≤ 100 := Nat.mul_le_mul H₁ H₂
    exact hnrange.2.trans_le (Nat.mul_le_mul_right D H)
  have hnmod : n%10 = ((p%10)*(q%10))%10 := Nat.mul_mod _ _ _
  have hnW := pal_two_windows (k := k+l) hnp hnlo hnhi
  change (_ ∧ _*D ≤ n ∧ n < _*D) ∨ (_ ∧ _*D ≤ n ∧ n < _*D) at hnW
  have hnW' : 0 < n%10 ∧ n%10*D ≤ n ∧ n < (n%10+1)*D := by
    rcases hnW with h | h
    · exact h
    exfalso
    rw [hnmod] at h
    rcases hpD with a|a|a|a <;> rcases hqD with b|b|b|b <;>
      simp [a,b] at hnrange h <;> omega
  have hmLo : n ≤ 4*m := by
    rw [heq]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hmHi : 121 * (4*m) ≤ 144*n := by
    have H₁ : 11*(p+1) ≤ 12*p := by omega
    have H₂ : 11*(q+1) ≤ 12*q := by omega
    calc
      _ = (11*(p+1))*(11*(q+1)) := by rw [heq]; ring
      _ ≤ (12*p)*(12*q) := Nat.mul_le_mul H₁ H₂
      _ = _ := by dsimp [n]; ring
  have hnsmall : n < 10*D := by
    have h : n%10+1 ≤ 10 := by omega
    exact hnW'.2.2.trans_le (Nat.mul_le_mul_right D h)
  have hmW := pal_two_windows (k := j) hmp (by change E ≤ m; omega)
    (by change m < 100*E; omega)
  change (_ ∧ _*E ≤ m ∧ m < _*E) ∨ (_ ∧ _*E ≤ m ∧ m < _*E) at hmW
  have hmMod : (4*(m%10))%10 = ((p%10+1)*(q%10+1))%10 := by
    have H₁ : p+1 ≡ p%10+1 [MOD 10] := (show p ≡ p%10 [MOD 10] by simp [Nat.ModEq]).add_right 1
    have H₂ : q+1 ≡ q%10+1 [MOD 10] := (show q ≡ q%10 [MOD 10] by simp [Nat.ModEq]).add_right 1
    calc
      _ = (4*m)%10 := by omega
      _ = _ := heq ▸ H₁.mul H₂
  rw [hnmod] at hnW'
  change ((p%10 = 1 ∧ q%10 = 3) ∨ (p%10 = 3 ∧ q%10 = 1)) ∧
    m%10 = 7 ∧ 7*E ≤ m ∧ m < 8*E
  rcases hpD with a|a|a|a <;> rcases hqD with b|b|b|b <;>
    simp [a,b] at hnrange hnW' hmMod ⊢ <;>
    first
    | omega
    | (have hmPos : 0 < m%10 := by rcases hmW with h | h <;> exact h.1
       have hmLt : m%10 < 10 := Nat.mod_lt _ (by decide)
       interval_cases hmDigit : m%10 <;> norm_num at hmMod hmW ⊢ <;>
         rcases hmW with h | h <;> omega)

theorem prime_log_even {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) (hpal : Pal p) :
    Even (Nat.log 10 p) := by
  have h := Nat.length_digits 10 p (by decide) hp.ne_zero
  have hn : ¬ Even (Nat.digits 10 p).length := by
    intro he
    have hd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hpal) he
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp hd
    exact h11 heq.symm
  have ho := Nat.not_even_iff_odd.mp hn
  rw [h] at ho
  rw [Nat.odd_iff] at ho
  rw [Nat.even_iff]
  omega

theorem odd_semiprime_obstruction {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hop : Odd p) (hoq : Odd q) (hs : spec (p*q)) :
    11 < p ∧ 11 < q ∧ ((p%10=1 ∧ q%10=3) ∨ (p%10=3 ∧ q%10=1)) ∧ 11 ∣ (p+1)*(q+1) := by
  obtain ⟨hpp,hqp,hnp,m,hmp,heq⟩ := semiprime_info hp hq hpq hs
  have hpLo : 11 ≤ p := by
    by_contra! h
    by_cases hq11 : 11 ≤ q
    · exact smaller_semiprime_digits hp hq hop hoq h hq11 hqp hnp hmp heq
    rcases small_odd_prime hp hop h with rfl|rfl|rfl <;>
      rcases small_odd_prime hq hoq (by omega) with rfl|rfl|rfl <;>
      first | exact hpq rfl | (unfold Pal at hnp; revert hnp; decide)
  have hqLo : 11 ≤ q := by
    by_contra! h
    rw [Nat.mul_comm p q] at hnp
    rw [Nat.mul_comm (p+1) (q+1)] at heq
    exact smaller_semiprime_digits hq hp hoq hop h hpLo hpp hnp hmp heq
  obtain ⟨hdig,_,hmlo,hmhi⟩ := large_semiprime_window hp hq hop hoq hpLo hqLo hpp hqp hnp hmp heq
  have hp11 : 11 < p := by
    by_contra! h
    have h' : p=11 := by omega
    subst p
    norm_num [show Nat.log 10 11 = 1 by decide] at hdig hmhi heq
    have hw := pal_at_log hq.ne_zero hqp
    rw [hdig] at hw
    omega
  have hq11 : 11 < q := by
    by_contra! h
    have h' : q=11 := by omega
    subst q
    norm_num [show Nat.log 10 11 = 1 by decide] at hdig hmhi heq
    have hw := pal_at_log hp.ne_zero hpp
    rw [hdig] at hw
    omega
  refine ⟨hp11,hq11,hdig,?_⟩
  let k := Nat.log 10 p + Nat.log 10 q
  have hk : 0 < k := by
    have h : 0 < Nat.log 10 p := Nat.log_pos (by decide) (by omega : 10 ≤ p)
    dsimp [k]; omega
  change 7*10^(k-1) ≤ m at hmlo
  change m < 8*10^(k-1) at hmhi
  have hLen : (Nat.digits 10 m).length = k := by
    have hs : k = (k-1)+1 := by omega
    have hL := (Nat.lt_digits_length_iff (by decide : 1 < (10:ℕ)) m).mpr
      (show 10^(k-1) ≤ m by omega)
    have hU := (Nat.digits_length_le_iff (by decide : 1 < (10:ℕ)) m).mpr
      (show m < 10^k by
        conv_rhs => rw [hs,pow_succ]
        omega)
    omega
  have hEven : Even (Nat.digits 10 m).length := by
    rw [hLen]
    exact (prime_log_even hp (by omega) hpp).add (prime_log_even hq (by omega) hqp)
  rw [← heq]
  exact dvd_mul_of_dvd_right (Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hmp) hEven) 4

theorem odd_spec_factorization_le_four {t : ℕ} (ht : t ≠ 0) (ho : Odd t) (hs : spec t) :
    ∀ p, t.factorization p ≤ 4 := by
  intro p
  by_cases hp : p.Prime
  · by_contra! h
    have hpd : p^5 ∣ t := (hp.pow_dvd_iff_le_factorization ht).mpr h
    have hop := prime_divisor_odd hp ((dvd_pow_self p (by decide : 5 ≠ 0)).trans hpd) ho
    have hpal (i : ℕ) (hi : i ≤ 5) : Pal (p^i) :=
      hs.1 _ (Nat.mem_divisors.mpr ⟨(pow_dvd_pow p hi).trans hpd, ht⟩)
    by_cases hsmall : p < 11
    · rcases small_odd_prime hp hop hsmall with rfl|rfl|rfl
      · exact (by unfold Pal; decide : ¬ Pal (3^3)) (hpal 3 (by decide))
      · exact (by unfold Pal; decide : ¬ Pal (5^2)) (hpal 2 (by decide))
      · exact (by unfold Pal; decide : ¬ Pal (7^2)) (hpal 2 (by decide))
    let k := Nat.log 10 p
    have hk : 0 < k := Nat.log_pos (by decide) (by omega : 10 ≤ p)
    have hlo : 10^k ≤ p := Nat.pow_log_le_self _ hp.ne_zero
    have hhi : p < 10*10^k := by
      simpa [pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < (10:ℕ)) p
    have hpp : Pal p := by simpa using hpal 1 (by decide)
    rcases square_window hop hpp (hpal 2 (by decide)) hlo hhi with ⟨h1,_,_⟩ | ⟨h3,hlo',hhi'⟩
    · have hu := (pal_window hpp hlo hhi).2.2
      rw [h1] at hu
      exact no_pal_fifth hk h1 hlo hu hpal
    · exact digit_three_cube_impossible h3 hpp hlo hhi hlo' hhi' (hpal 3 (by decide))
  · simp [Nat.factorization_eq_zero_of_not_prime t hp]


/-- The remaining semiprimes have last digits 1 and 3, with divisor means divisible by eleven. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 11 < p → 11 < q →
  p % 10 = 1 → q % 10 = 3 → 11 ∣ (p+1)*(q+1) → ¬ spec (p*q)

/-- Squarefree odd numbers with at least three prime divisors. -/
def H2 : Prop := ∀ t : ℕ, 10 < t → Odd t → Squarefree t → 3 ≤ t.primeFactors.card → ¬ spec t

/-- Nonsquarefree odd numbers with at least two distinct prime divisors and bounded exponents. -/
def H3 : Prop := ∀ t : ℕ, 10 < t → Odd t → ¬ Squarefree t → 2 ≤ t.primeFactors.card →
  (∀ p, t.factorization p ≤ 4) → ¬ spec t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a326929_R1.H1 := by
  intro h₁ h₂ h₃ t ht hs ho
  have ht2 : 2 ≤ t := by omega
  by_cases hpow : IsPrimePow t
  · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff t).mp hpow
    have hop := prime_divisor_odd hp (dvd_pow_self p he.ne') ho
    by_cases he1 : e = 1
    · simpa [he1] using hp
    exact (no_odd_composite_prime_power hp hop (by omega) ht hs).elim
  have hc : 2 ≤ t.primeFactors.card := by
    have H := (Nat.not_isPrimePow_iff_nontrivial_of_two_le ht2).mp hpow
    exact Finset.one_lt_card_iff_nontrivial.mpr H
  by_cases hsf : Squarefree t
  · by_cases hc3 : 3 ≤ t.primeFactors.card
    · exact (h₂ t ht ho hsf hc3 hs).elim
    have hc2 : t.primeFactors.card = 2 := by omega
    obtain ⟨p,q,hpq,hset⟩ := Finset.card_eq_two.mp hc2
    have hpM : p ∈ t.primeFactors := by simp [hset]
    have hqM : q ∈ t.primeFactors := by simp [hset]
    have hp := Nat.prime_of_mem_primeFactors hpM
    have hq := Nat.prime_of_mem_primeFactors hqM
    have hop := prime_divisor_odd hp (Nat.dvd_of_mem_primeFactors hpM) ho
    have hoq := prime_divisor_odd hq (Nat.dvd_of_mem_primeFactors hqM) ho
    have he : t = p*q := by
      have H := Nat.prod_primeFactors_of_squarefree hsf
      rw [hset, Finset.prod_pair hpq] at H
      exact H.symm
    rw [he] at ht hs
    obtain ⟨hp11,hq11,hd,hm⟩ := odd_semiprime_obstruction hp hq hpq hop hoq hs
    rcases hd with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact (h₁ p q hp hq hp11 hq11 ha hb hm hs).elim
    · rw [Nat.mul_comm p q] at hs
      rw [Nat.mul_comm (p+1) (q+1)] at hm
      exact (h₁ q p hq hp hq11 hp11 hb ha hm hs).elim
  exact (h₃ t ht ho hsf hc (odd_spec_factorization_le_four (by omega) ho hs) hs).elim

end OMA.R_oeis_a326929_R1_H1_R1
