import OMAStatements.S_oeis_a217499

-- Reduction oeis-a217499.R2 of A217499: Primes of the form 2*n^2 + 70*n + 33.
-- Credit: @teamwong111

/-!
# A quadratic Frobenius test for A217499

Write p = f n, M = 2^p - 1, x = 2n + 35 and a = x + w where w² = 1159.
The norm of a is x² - 1159 = 2p. The first ten prime exponents have explicit
proper divisor certificates. For the rest, a sieve modulo 180 leaves two cases.

Suppose M is prime. The two residues of p give M = 1 or 932 modulo 1159.
Since M and 1159 are both 3 modulo 4, quadratic reciprocity gives the
character of 1159 as -1 or +1 respectively. Thus a^M is the conjugate of a
in the first case and a itself in the second. Moreover, 2 and p are squares
modulo M, since M is 7 modulo 8, p is 1 modulo 4 and M is 1 modulo p.

Set z = a^(2^(p-1)). Then z² = a^M a and the norm of z is 2p. Comparing
real parts with norms forces the coefficient of w in z to be zero in the
first case and ±1 in the second. In the latter case the cross term fixes
the sign of the real part as well. Both open hypotheses concern only
modular powers, and neither assumes M prime. They can be tested by
iterating (u,v) ↦ (u² + 1159v², 2uv) starting at (x,1) modulo M.
-/

namespace OMA.R_oeis_a217499_R2

open OMA.S_oeis_a217499

/-- Nonsplit case. Exclude a scalar half-power whose square is the norm. -/
def H1 : Prop :=
  ∀ n p : ℕ, 137 ≤ n → p = f n → p.Prime → p % 180 = 1 →
    let M : ℕ := 2^p-1
    let z := (⟨↑(2*n+35),1⟩ : QuadraticAlgebra (ZMod M) 1159 0) ^ (2^(p-1))
    ¬ (z.im = 0 ∧ z.re^2 = 2*(p : ZMod M))

/-- Split case. Exclude a return to the starting pair up to an overall sign. -/
def H2 : Prop :=
  ∀ n p : ℕ, 137 ≤ n → p = f n → p.Prime → p % 180 = 73 →
    let M : ℕ := 2^p-1
    let a := (⟨↑(2*n+35),1⟩ : QuadraticAlgebra (ZMod M) 1159 0)
    ¬ (a ^ (2^(p-1)) = a ∨ a ^ (2^(p-1)) = -a)

lemma square_index (n : ℕ) : (2*n+35)^2 = 2*f n + 1159 := by
  unfold f
  ring

lemma residue {n : ℕ} (hp : (f n).Prime) : f n % 180 = 1 ∨ f n % 180 = 73 := by
  have h : f (n % 180) ≡ f n [MOD 180] := by
    have e := Nat.mod_modEq n 180
    exact (((e.pow 2).mul_left 2).add (e.mul_left 70)).add_right 33
  have small : ∀ i : Fin 180, 3 ∣ f i ∨ 5 ∣ f i ∨ f i % 180 = 1 ∨ f i % 180 = 73 := by
    decide +kernel
  have lb : 33 ≤ f n := by unfold f; omega
  rcases small ⟨n % 180, Nat.mod_lt _ (by decide)⟩ with h3 | h5 | hend
  · have := hp.eq_one_or_self_of_dvd 3 ((h.dvd_iff (by decide : 3 ∣ 180)).mp h3)
    omega
  · have := hp.eq_one_or_self_of_dvd 5 ((h.dvd_iff (by decide : 5 ∣ 180)).mp h5)
    omega
  · unfold Nat.ModEq at h
    rw [← h]
    exact hend

lemma mod_four {p : ℕ} (hp : 2 ≤ p) : (2^p-1) % 4 = 3 := by
  have h : 4 ∣ 2^p := pow_dvd_pow 2 hp
  have := Nat.one_le_two_pow (n := p)
  omega

lemma mod_disc (p : ℕ) : 2^p - 1 ≡ 2^(p % 180) - 1 [MOD 1159] := by
  apply Nat.ModEq.sub_right Nat.one_le_two_pow Nat.one_le_two_pow
  have e : 2^180 ≡ 1 [MOD 1159] := by decide
  calc
    2^p = (2^180)^(p / 180) * 2^(p % 180) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≡ 1^(p / 180) * 2^(p % 180) [MOD 1159] := (e.pow _).mul_right _
    _ = _ := by simp

lemma symbol_disc {p : ℕ} (hp : 2 ≤ p) :
    jacobiSym 1159 (2^p-1) = -jacobiSym (↑((2^(p % 180)-1) % 1159 : ℕ)) 1159 := by
  have h := mod_disc p
  unfold Nat.ModEq at h
  have hq := jacobiSym.quadratic_reciprocity_three_mod_four
    (by decide : 1159 % 4 = 3) (mod_four hp)
  rw [← h, Int.natCast_emod, ← jacobiSym.mod_left]
  exact hq

lemma pow_p {p m : ℕ} [Fact p.Prime] [Fact m.Prime]
    (hm : m = 2^p-1) (h4 : p % 4 = 1) (hm4 : m % 4 = 3) :
    (p : ZMod m) ^ (m/2) = 1 := by
  have hcast : (m : ZMod p) = 1 := by
    rw [hm, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
      ZMod.pow_card, Nat.cast_one]
    ring
  have e := legendreSym.quadratic_reciprocity_one_mod_four h4 (show m ≠ 2 by omega)
  have ez : legendreSym p (↑m) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_left, ← Int.natCast_emod]
    have hmod : m % p = 1 := by
      have h0 : 1 < p := (Fact.out : p.Prime).one_lt
      have he : m ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hcast)
      exact Eq.trans he (Nat.mod_eq_of_lt h0)
    rw [hmod, Nat.cast_one, jacobiSym.one_left]
  have hl := legendreSym.eq_pow m (↑p)
  rw [e, ez, Int.cast_one, Int.cast_natCast] at hl
  exact hl.symm


open QuadraticAlgebra

lemma frobenius_pair {m : ℕ} [fm : Fact m.Prime] (hm : m % 4 = 3) (x : ZMod m) :
    (⟨x,1⟩ : QuadraticAlgebra (ZMod m) 1159 0)^m =
      ⟨x, (jacobiSym 1159 m : ZMod m)⟩ := by
  let w : QuadraticAlgebra (ZMod m) 1159 0 := QuadraticAlgebra.omega
  have hw : w^2 = QuadraticAlgebra.C 1159 := by
    rw [sq]
    exact omega_mul_omega_eq_mk
  have hw' : w^m = QuadraticAlgebra.C (jacobiSym 1159 m : ZMod m) * w := by
    have e : (jacobiSym 1159 m : ZMod m) = (1159 : ZMod m)^(m/2) := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, Int.cast_ofNat]
    rw [e, C_pow, ← hw, ← pow_mul, ← pow_succ]
    congr 1
    omega
  have he : (⟨x,1⟩ : QuadraticAlgebra (ZMod m) 1159 0) = QuadraticAlgebra.C x + w := by
    ext <;> simp [w]
  obtain ⟨r,hr⟩ := exists_add_pow_prime_eq fm.out (QuadraticAlgebra.C x) w
  have hc : (m : QuadraticAlgebra (ZMod m) 1159 0) = 0 := by
    rw [← C_natCast, ZMod.natCast_self, C_zero]
  rw [he,hr, hc, ← C_pow, ZMod.pow_card, hw']
  ext <;> simp [w]

lemma half_pair {m k : ℕ} [Fact m.Prime] (x : ZMod m)
    (hk : k*2 = m+1) (h4 : m % 4 = 3)
    (hn : (x^2-1159)^(m/2) = 1) :
    let z := (⟨x,1⟩ : QuadraticAlgebra (ZMod m) 1159 0)^k
    z.re^2 + 1159*z.im^2 = x^2 + 1159*(jacobiSym 1159 m : ZMod m) ∧
    z.re*z.im + z.im*z.re = x + (jacobiSym 1159 m : ZMod m)*x ∧
    z.re^2 - 1159*z.im^2 = x^2 - 1159 := by
  let a : QuadraticAlgebra (ZMod m) 1159 0 := ⟨x,1⟩
  have he : (a^k)^2 = (⟨x,(jacobiSym 1159 m : ZMod m)⟩ : QuadraticAlgebra (ZMod m) 1159 0) * a := by
    rw [← pow_mul,hk,pow_succ,frobenius_pair h4]
  have hnorm : norm (a^k) = x^2 - 1159 := by
    have ha : norm a = x^2 - 1159 := by simp [norm_def,a,sq]
    rw [map_pow,ha,show k = m/2+1 by omega,pow_succ,hn,one_mul]
  have hr := congrArg QuadraticAlgebra.re he
  have hi := congrArg QuadraticAlgebra.im he
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [sq, re_mul, a] at hr
    linear_combination hr
  · simpa [sq,a, add_comm, mul_comm, mul_left_comm] using hi
  · simp only [norm_def, a] at hnorm
    linear_combination hnorm


-- The ten divisors are from @hafidh561, desk note 723632. All checks below use the kernel.
lemma via_factor (p q : ℕ) (lo : 1 < q) (hi : q + 1 < 2^p)
    (test : 2^p % q = 1) : ¬ (2^p-1).Prime := by
  have h : 1 ≡ 2^p [MOD q] := (Nat.mod_eq_of_lt lo).trans test.symm
  have hq := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp h
  intro hp
  have := hp.eq_one_or_self_of_dvd q hq
  omega

set_option maxRecDepth 10000 in
lemma first_cases {n : ℕ} (hn : n < 137) (hp : (f n).Prime) : ¬ (2^f n-1).Prime := by
  have sieve : ∀ k : Fin 137,
      [3,5,7,11,19,23,29,37,43].any (fun d => decide (1 < d ∧ d < f k ∧ d ∣ f k)) = true ∨
      f k ∈ ([181,433,1801,4933,5581,7741,13033,18433,24733,41761] : List ℕ) := by
    decide +kernel
  rcases sieve ⟨n,hn⟩ with hd | he
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hd
    have h : 1 < d ∧ d < f n ∧ d ∣ f n := of_decide_eq_true hd
    have := hp.eq_one_or_self_of_dvd d h.2.2
    omega
  · change f n ∈ _ at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with e | e | e | e | e | e | e | e | e | e <;> rw [e]
    · exact via_factor 181 43441 (by decide) (by decide +kernel) (by decide +kernel)
    · exact via_factor 433 22086765417396827057 (by decide) (by decide +kernel) (by decide +kernel)
    · exact via_factor 1801 28817 (by decide) (by decide +kernel) (by decide +kernel)
    · exact via_factor 4933 29599 (by decide) (by decide +kernel) (by decide +kernel)
    · exact via_factor 5581 129359320121 (by decide) (by decide +kernel) (by decide +kernel)
    · exact via_factor 7741 8964079 (by decide) (by decide +kernel) (by decide +kernel)
    · exact via_factor 13033 12622506629205261223 (by decide) (by decide +kernel) (by decide +kernel)
    · exact via_factor 18433 53399104951733369 (by decide) (by decide +kernel) (by decide +kernel)
    · exact via_factor 24733 14871053562444872311487153750389492681471
        (by decide) (by decide +kernel) (by decide +kernel)
    · exact via_factor 41761 29316223 (by decide) (by decide +kernel) (by decide +kernel)


lemma pow_two {p m : ℕ} [Fact m.Prime] (h : 3 ≤ p) (hm : m = 2^p-1) :
    (2 : ZMod m)^(m/2) = 1 := by
  have h8 : 8 ∣ 2^p := pow_dvd_pow 2 h
  have hpos := Nat.one_le_two_pow (n := p)
  have h7 : m % 8 = 7 := by omega
  have hne : (2 : ZMod m) ≠ 0 := by
    have hlt : 2 < m := by omega
    have he : ((2 : ℕ) : ZMod m) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hlt
    exact he
  have hs := (ZMod.exists_sq_eq_two_iff (show m ≠ 2 by omega)).mpr (Or.inr h7)
  have hl := legendreSym.eq_pow m 2
  rw [(legendreSym.eq_one_iff m (a := 2) (by simpa using hne)).mpr (by simpa using hs),
    Int.cast_one, Int.cast_ofNat] at hl
  exact hl.symm

lemma nonsplit {m : ℕ} [Fact m.Prime] (x : ZMod m) (a : QuadraticAlgebra (ZMod m) 1159 0)
    (hne : (2318 : ZMod m) ≠ 0)
    (hr : a.re^2 + 1159*a.im^2 = x^2 + 1159*(-1))
    (hn : a.re^2 - 1159*a.im^2 = x^2 - 1159) :
    a.im = 0 ∧ a.re^2 = x^2 - 1159 := by
  have e : (2318 : ZMod m)*a.im^2 = 0 := by linear_combination hr - hn
  have h0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hne)
  exact ⟨h0, by simpa [h0] using hn⟩

lemma split_case {m : ℕ} [Fact m.Prime] (x : ZMod m) (a : QuadraticAlgebra (ZMod m) 1159 0)
    (hne : (2318 : ZMod m) ≠ 0) (ht : (2 : ZMod m) ≠ 0)
    (hr : a.re^2 + 1159*a.im^2 = x^2 + 1159*1)
    (hi : a.re*a.im + a.im*a.re = x + 1*x)
    (hn : a.re^2 - 1159*a.im^2 = x^2 - 1159) :
    a = ⟨x,1⟩ ∨ a = -⟨x,1⟩ := by
  have e : (2318 : ZMod m)*(a.im^2 - 1^2) = 0 := by linear_combination hr - hn
  have he := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hne)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · rw [h] at hi
    have t : 2*(a.re-x) = 0 := by linear_combination hi
    have r := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left ht)
    left
    ext <;> simp [r,h]
  · rw [h] at hi
    have t : 2*(a.re - -x) = 0 := by linear_combination -hi
    have r := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left ht)
    right
    ext <;> simp [r,h]


set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217499.main := by
  intro h1 h2 n hp
  by_cases hn : n < 137
  · exact first_cases hn hp
  intro hM
  have hr := residue hp
  have hp33 : 33 ≤ f n := by unfold f; omega
  have hx0 := square_index n
  generalize he : f n = p at hp hM hr hp33 hx0
  have hM4 := mod_four (p := p) (by omega)
  have hd := symbol_disc (p := p) (by omega)
  have hp4 : p % 4 = 1 := by omega
  have hlarge : 2318 < 2^p-1 := by
    have e : (2 : ℕ)^12 ≤ 2^p := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hk : 2^(p-1)*2 = 2^p-1+1 := by
    rw [Nat.two_pow_pred_mul_two (by omega : 0 < p)]
    exact (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have hf :=
    And.intro (h1 n p (by omega) he.symm hp) (h2 n p (by omega) he.symm hp)
  generalize hm : 2^p-1 = M at hM hM4 hd hlarge hk hf
  let x : ZMod M := ↑(2*n+35)
  let a : QuadraticAlgebra (ZMod M) 1159 0 := ⟨x,1⟩
  let z := a ^ (2^(p-1))
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact M.Prime := ⟨hM⟩
  have hne : (2318 : ZMod M) ≠ 0 := by
    change ((2318 : ℕ) : ZMod M) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hlarge
  have hx : x^2 - 1159 = 2*(p : ZMod M) := by
    have e := congrArg (fun t : ℕ => (t : ZMod M)) hx0
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at e
    unfold x
    push_cast
    exact sub_eq_iff_eq_add.mpr e
  have hnrm : (x^2-1159)^(M/2) = 1 := by
    rw [hx, mul_pow, pow_two (p := p) (by omega) hm.symm, pow_p hm.symm hp4 hM4, one_mul]
  obtain ⟨hre, him, hnorm⟩ := half_pair x hk hM4 hnrm
  rcases hr with hr | hr
  · have hs : jacobiSym 1159 M = -1 := by
      rw [hr] at hd
      exact hd.trans (by norm_num)
    rw [hs,Int.cast_neg,Int.cast_one] at hre
    apply hf.1 hr
    exact (nonsplit x z hne hre hnorm).imp_right (fun e => e.trans hx)
  · have hs : jacobiSym 1159 M = 1 := by
      rw [hr] at hd
      exact hd.trans (by norm_num)
    have ht : (2 : ZMod M) ≠ 0 := by
      change ((2 : ℕ) : ZMod M) ≠ 0
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    rw [hs,Int.cast_one] at hre him
    apply hf.2 hr
    exact split_case x z hne ht hre him hnorm
end OMA.R_oeis_a217499_R2
