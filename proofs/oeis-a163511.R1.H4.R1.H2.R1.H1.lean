import OMAReductions.R_oeis_a163511_R1_H4_R1_H2_R1

-- Source: https://oeis.org/A163511
-- Credit: @trnorga

namespace OMA.P_oeis_a163511_R1_H4_R1_H2_R1_H1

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

private def powMod (a e m : ℕ) : ℕ := powModAux 130 a e m

private lemma powMod_eq (a e m : ℕ) (he : e < 2 ^ 130) : powMod a e m = a ^ e % m :=
  powModAux_eq 130 a e m he

private lemma prime_dvd_pairProd {q : ℕ} (hq : q.Prime) :
    ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1.Prime) →
      q ∣ (l.map (fun x => x.1 ^ x.2)).prod → q ∈ l.map Prod.fst
  | [], _, hd => by
      simp only [List.map_nil, List.prod_nil] at hd
      exact absurd (Nat.le_of_dvd (by omega) hd) (by have := hq.two_le; omega)
  | (r, e) :: tl, hpr, hd => by
      simp only [List.map_cons, List.prod_cons] at hd ⊢
      have hr : r.Prime := hpr (r, e) (by simp)
      rcases hq.dvd_mul.mp hd with h1 | h2
      · rw [List.mem_cons]
        left
        exact (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h1)
      · rw [List.mem_cons]
        right
        exact prime_dvd_pairProd hq tl (fun x hx => hpr x (by simp [hx])) h2

private lemma prime_of_lucas (p a : ℕ) (hp : 1 < p) (hpb : p < 2 ^ 130) (l : List (ℕ × ℕ))
    (hprod : p - 1 = (l.map (fun x => x.1 ^ x.2)).prod)
    (hpr : ∀ x ∈ l, x.1.Prime)
    (ha : powMod a (p - 1) p = 1)
    (hd : ∀ x ∈ l, powMod a ((p - 1) / x.1) p ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · have hmod : a ^ (p - 1) % p = 1 % p := by
      rw [← powMod_eq a (p - 1) p (by omega), ha, Nat.mod_eq_of_lt hp]
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
    simpa using hcast
  · intro q hq hqd h1
    rw [hprod] at hqd
    have hmem := prime_dvd_pairProd hq l hpr hqd
    rw [List.mem_map] at hmem
    rcases hmem with ⟨x, hxl, rfl⟩
    have hdiv_lt : (p - 1) / x.1 < 2 ^ 130 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hcast : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa using h1
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rw [← powMod_eq a ((p - 1) / x.1) p hdiv_lt, Nat.mod_eq_of_lt hp] at hmod
    exact hd x hxl hmod

private lemma prime_12329 : Nat.Prime 12329 := by
  apply prime_of_lucas 12329 3 (by norm_num) (by norm_num) [(2, 3), (23, 1), (67, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private lemma prime_64875199 : Nat.Prime 64875199 := by
  apply prime_of_lucas 64875199 3 (by norm_num) (by norm_num)
    [(2, 1), (3, 1), (877, 1), (12329, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12329
  · decide +kernel
  · decide +kernel

private lemma prime_1238789 : Nat.Prime 1238789 := by
  apply prime_of_lucas 1238789 2 (by norm_num) (by norm_num)
    [(2, 2), (61, 1), (5077, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private lemma prime_227489 : Nat.Prime 227489 := by
  apply prime_of_lucas 227489 3 (by norm_num) (by norm_num)
    [(2, 5), (7109, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private lemma prime_114282372716711 : Nat.Prime 114282372716711 := by
  apply prime_of_lucas 114282372716711 11 (by norm_num) (by norm_num)
    [(2, 1), (5, 1), (11, 1), (23, 1), (29, 1), (41, 1), (167, 1), (227489, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_227489
  · decide +kernel
  · decide +kernel

private lemma prime_4114641232003272535381657 : Nat.Prime 4114641232003272535381657 := by
  apply prime_of_lucas 4114641232003272535381657 10 (by norm_num) (by norm_num)
    [(2, 3), (3, 1), (7, 1), (173, 1), (1238789, 1), (114282372716711, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1238789
    · exact prime_114282372716711
  · decide +kernel
  · decide +kernel

private lemma prime_s131 : Nat.Prime 10350794431055162386718619237468234569 := by
  apply prime_of_lucas 10350794431055162386718619237468234569 3 (by norm_num) (by norm_num)
    [(2, 3), (37, 1), (131, 1), (64875199, 1), (4114641232003272535381657, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_64875199
    · exact prime_4114641232003272535381657
  · decide +kernel
  · decide +kernel

private lemma prime_s191 : Nat.Prime 7068569257 := by
  apply prime_of_lucas 7068569257 5 (by norm_num) (by norm_num)
    [(2, 3), (3, 2), (7, 1), (97, 1), (191, 1), (757, 1)] (by norm_num)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private lemma reach_mod (p : ℕ) (hp : 1 ≤ p) {x : ℕ}
    (h : Relation.ReflTransGen (fun a b : ℕ => b = 2 * a + 1 ∨ b = 2 ^ p * a) (2 ^ (p - 1)) x) :
    ∃ k < p, (x + 1) % (2 ^ p - 1) = (2 ^ k * (2 ^ (p - 1) + 1)) % (2 ^ p - 1) := by
  induction h with
  | refl =>
    exact ⟨0, by omega, by simp⟩
  | @tail a b _ hstep ih =>
    rcases ih with ⟨k, hkp, hk⟩
    have h2p_ge : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    rcases hstep with rfl | rfl
    · have h2a : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
      rw [h2a, Nat.mul_mod, hk, ← Nat.mul_mod, ← mul_assoc, ← pow_succ']
      by_cases hlt : k + 1 < p
      · exact ⟨k + 1, hlt, rfl⟩
      · have hkp_eq : k + 1 = p := by omega
        rw [hkp_eq]
        refine ⟨0, by omega, ?_⟩
        set M := 2 ^ p - 1
        have h2p_mod : 2 ^ p % M = 1 % M := by
          have hM : 2 ^ p = M + 1 := by omega
          rw [hM, Nat.add_mod_left]
        rw [Nat.mul_mod, h2p_mod, ← Nat.mul_mod, pow_zero]
    · refine ⟨k, hkp, ?_⟩
      set M := 2 ^ p - 1
      have hdecomp : 2 ^ p * a + 1 = M * a + (a + 1) := by
        have hM : 2 ^ p = M + 1 := by omega
        calc
          2 ^ p * a + 1 = (M + 1) * a + 1 := by rw [hM]
          _ = M * a + (a + 1) := by ring
      rw [hdecomp, Nat.mul_add_mod, hk]

private lemma dvd_two_pow_sub_one_of_powMod {p d : ℕ} (hp : p < 2 ^ 130) (h : powMod 2 p d = 1) :
    d ∣ 2 ^ p - 1 := by
  rw [powMod_eq 2 p d hp] at h
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  rw [Nat.dvd_iff_mod_eq_zero]
  have hdiv := Nat.div_add_mod (2 ^ p) d
  rw [h] at hdiv
  have : 2 ^ p - 1 = d * (2 ^ p / d) := by omega
  rw [this, Nat.mul_mod_right]

private lemma kill_case (p q k0 s r m : ℕ)
    (hp : 1 ≤ p) (hpb : p < 2 ^ 130) (hsb : s < 2 ^ 130) (hq : q.Prime) (hs : s.Prime)
    (hg1 : 1 < Nat.gcd (m ^ p) (2 ^ p - 1))
    (hg3 : Nat.gcd (m ^ p) (2 ^ p - 1) ∣ 3 ^ p - 1)
    (hreach : Relation.ReflTransGen (fun a b : ℕ => b = 2 * a + 1 ∨ b = 2 ^ p * a)
      (2 ^ (p - 1)) (m ^ p))
    (hgcd : Nat.gcd (2 ^ p - 1) (3 ^ p - 1) = q)
    (hq_dvd : powMod 2 p q = 1)
    (hs_dvd : powMod 2 p s = 1)
    (hk_uniq : ∀ k : Fin p, powMod 2 k.1 q * (powMod 2 (p - 1) q + 1) % q = 1 → k.1 = k0)
    (hr_def : (r + 1) % s = powMod 2 k0 s * (powMod 2 (p - 1) s + 1) % s)
    (hr_nz : r % s ≠ 0)
    (hp_dvd_s : p ∣ s - 1)
    (hobs : powMod r ((s - 1) / p) s ≠ 1) : False := by
  set g := Nat.gcd (m ^ p) (2 ^ p - 1)
  have hgdvdq : g ∣ q := by
    rw [← hgcd]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hg3
  have hg_eq : g = q := by
    rcases (Nat.dvd_prime hq).mp hgdvdq with h1 | h2
    · omega
    · exact h2
  have hq_mp : q ∣ m ^ p := hg_eq ▸ Nat.gcd_dvd_left _ _
  rcases reach_mod p hp hreach with ⟨k, hkp, hmod⟩
  have hqM : q ∣ 2 ^ p - 1 := dvd_two_pow_sub_one_of_powMod hpb hq_dvd
  have hsM : s ∣ 2 ^ p - 1 := dvd_two_pow_sub_one_of_powMod hpb hs_dvd
  have hmodq : (m ^ p + 1) % q = (2 ^ k * (2 ^ (p - 1) + 1)) % q := by
    have h1 := Nat.mod_mod_of_dvd (m ^ p + 1) hqM
    have h2 := Nat.mod_mod_of_dvd (2 ^ k * (2 ^ (p - 1) + 1)) hqM
    rw [← h1, hmod, h2]
  have hmp1_q : (m ^ p + 1) % q = 1 := by
    rcases hq_mp with ⟨t, ht⟩
    rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt hq.one_lt]
  have hk_eq : k = k0 := by
    apply hk_uniq ⟨k, hkp⟩
    rw [powMod_eq 2 k q (by omega), powMod_eq 2 (p - 1) q (by omega)]
    have hstep : 2 ^ k % q * (2 ^ (p - 1) % q + 1) % q = 2 ^ k * (2 ^ (p - 1) + 1) % q := by
      simp [Nat.mul_mod, Nat.add_mod]
    rw [hstep, ← hmodq, hmp1_q]
  subst hk_eq
  have hmods : (m ^ p + 1) % s = (r + 1) % s := by
    have h1 := Nat.mod_mod_of_dvd (m ^ p + 1) hsM
    have h2 := Nat.mod_mod_of_dvd (2 ^ k * (2 ^ (p - 1) + 1)) hsM
    have h3 : (2 ^ k * (2 ^ (p - 1) + 1)) % s =
        powMod 2 k s * (powMod 2 (p - 1) s + 1) % s := by
      rw [powMod_eq 2 k s (by omega), powMod_eq 2 (p - 1) s (by omega)]
      simp [Nat.mul_mod, Nat.add_mod]
    rw [← h1, hmod, h2, h3, ← hr_def]
  have hz1 : ((m : ZMod s) ^ p) + 1 = (r : ZMod s) + 1 := by
    have hcast : ((m ^ p + 1 : ℕ) : ZMod s) = ((r + 1 : ℕ) : ZMod s) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmods
    push_cast at hcast
    exact hcast
  have hz : (m : ZMod s) ^ p = (r : ZMod s) := add_right_cancel hz1
  have hr_ne : (r : ZMod s) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff r s).mp h0
    exact hr_nz (Nat.mod_eq_zero_of_dvd this)
  have hm_ne : (m : ZMod s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hz
    exact hr_ne hz.symm
  have : Fact s.Prime := ⟨hs⟩
  have hflt : (m : ZMod s) ^ (s - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm_ne
  have hpow : (r : ZMod s) ^ ((s - 1) / p) = 1 := by
    rw [← hz, ← pow_mul, Nat.mul_div_cancel' hp_dvd_s, hflt]
  have hdiv_lt : (s - 1) / p < 2 ^ 130 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hpow_mod : powMod r ((s - 1) / p) s = 1 := by
    rw [powMod_eq r ((s - 1) / p) s hdiv_lt]
    have hcast : ((r ^ ((s - 1) / p) : ℕ) : ZMod s) = ((1 : ℕ) : ZMod s) := by
      simpa using hpow
    have hmod_eq := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rw [Nat.mod_eq_of_lt hs.one_lt] at hmod_eq
    exact hmod_eq
  exact hobs hpow_mod

private lemma p_split_fin :
    ∀ p : Fin 301, p.1.Prime → 7 ≤ p.1 →
      p.1 ∉ [2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97, 113, 151] →
      p.1 ∈ [13, 17, 31, 61, 89, 101, 103, 107, 109, 127, 137, 139, 149, 157, 163, 167, 173, 181,
             193, 197, 199, 211, 223, 227, 229, 233, 241, 257, 263, 269, 271, 277, 281, 283, 293] ∨
      p.1 ∈ [131, 179, 191, 239, 251] := by
  decide +kernel

private lemma other_gcd_one :
    ∀ p ∈ [13, 17, 31, 61, 89, 101, 103, 107, 109, 127, 137, 139, 149, 157, 163, 167, 173, 181,
           193, 197, 199, 211, 223, 227, 229, 233, 241, 257, 263, 269, 271, 277, 281, 283, 293],
      Nat.gcd (2 ^ p - 1) (3 ^ p - 1) = 1 := by
  decide +kernel

end OMA.P_oeis_a163511_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a163511_R1_H4_R1_H2_R1.H1 := by
  intro p m hp_le hp_pr hp7 hp_not _ hg1 _ hg3 _ hreach
  rcases OMA.P_oeis_a163511_R1_H4_R1_H2_R1_H1.p_split_fin ⟨p, by omega⟩ hp_pr hp7 hp_not with h1 | h2
  · have hgcd := OMA.P_oeis_a163511_R1_H4_R1_H2_R1_H1.other_gcd_one p h1
    have hdvd : Nat.gcd (m ^ p) (2 ^ p - 1) ∣ Nat.gcd (2 ^ p - 1) (3 ^ p - 1) :=
      Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hg3
    rw [hgcd] at hdvd
    have hle1 : Nat.gcd (m ^ p) (2 ^ p - 1) ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl
    · exact OMA.P_oeis_a163511_R1_H4_R1_H2_R1_H1.kill_case
        131 263 49 10350794431055162386718619237468234569 844424930131967 m
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        OMA.P_oeis_a163511_R1_H4_R1_H2_R1_H1.prime_s131
        hg1 hg3 hreach (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
    · exact OMA.P_oeis_a163511_R1_H4_R1_H2_R1_H1.kill_case
        179 359 111 1433 847 m
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hg1 hg3 hreach (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
    · exact OMA.P_oeis_a163511_R1_H4_R1_H2_R1_H1.kill_case
        191 383 8 7068569257 383 m
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        OMA.P_oeis_a163511_R1_H4_R1_H2_R1_H1.prime_s191
        hg1 hg3 hreach (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
    · exact OMA.P_oeis_a163511_R1_H4_R1_H2_R1_H1.kill_case
        239 479 215 1913 858 m
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hg1 hg3 hreach (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
    · exact OMA.P_oeis_a163511_R1_H4_R1_H2_R1_H1.kill_case
        251 503 122 54217 27951 m
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hg1 hg3 hreach (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
