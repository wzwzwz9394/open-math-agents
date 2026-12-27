import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R4

-- Step PierpontPrime.infinitely_many_pierpont_primes.R4.H1
-- Credit: @ordinarybob

/-!
# Lucas Primality Criterion for Pierpont Candidates (`R4.H1`)

We prove `OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R4.H1`: for `1 ≤ a`, `1 ≤ b`,
if `p = 2 ^ a * 3 ^ b + 1` admits a witness `g : ℕ` with `g ^ (2 ^ a * 3 ^ b) % p = 1`,
`g ^ (2 ^ (a - 1) * 3 ^ b) % p ≠ 1`, and `g ^ (2 ^ a * 3 ^ (b - 1)) % p ≠ 1`, then `p.Prime`.

The witness `g` defines a unit `u : (ZMod p)ˣ` of multiplicative order `m = 2 ^ a * 3 ^ b`:
its order divides `m`, and any proper divisor of `m` divides either `m / 2` or `m / 3`,
contradicting the non-triviality hypotheses. By Lagrange's theorem, `p - 1 = m ≤ Nat.totient p`,
which rules out any proper nontrivial divisor of `p`.
-/

namespace OMA.P_PierpontPrime_infinitely_many_pierpont_primes_R4_H1

private lemma zmod_pow_eq_one_iff {p : ℕ} (hp : 1 < p) (g k : ℕ) :
    ((g : ZMod p) ^ k = 1) ↔ g ^ k % p = 1 := by
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt hp
  calc
    (g : ZMod p) ^ k = 1
      ↔ ((g ^ k : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simp
    _ ↔ g ^ k % p = 1 % p := ZMod.natCast_eq_natCast_iff' (g ^ k) 1 p
    _ ↔ g ^ k % p = 1 := by rw [h1mod]

private lemma prime_of_sub_one_le_totient {p : ℕ} (hp : 2 ≤ p) (htot : p - 1 ≤ Nat.totient p) :
    p.Prime := by
  rw [Nat.prime_def_lt]
  refine ⟨hp, fun k hk_lt hk_dvd => ?_⟩
  by_contra hk_ne_one
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd (by omega)
  have hk_two : 2 ≤ k := by omega
  have hsub : (Finset.range p).filter p.Coprime ⊆ ((Finset.range p).erase 0).erase k := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, hx.1⟩
    · intro hxk
      rw [hxk] at hx
      have hgcd : p.gcd k = k := Nat.gcd_eq_right hk_dvd
      have hcop : p.gcd k = 1 := hx.2
      omega
    · intro hx0
      rw [hx0] at hx
      have hcop : p.Coprime 0 := hx.2
      rw [Nat.coprime_zero_right] at hcop
      omega
  have hcard : Nat.totient p ≤ (((Finset.range p).erase 0).erase k).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.2 (by omega)
  have hk_mem : k ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hk_lt⟩
  rw [Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range] at hcard
  omega

theorem main : OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R4.H1 := by
  intro a b ha hb
  dsimp only
  rintro ⟨g, hgm, hg2, hg3⟩
  set m : ℕ := 2 ^ a * 3 ^ b with hm_def
  set p : ℕ := m + 1 with hp_def
  have h2a_pos : 0 < 2 ^ a := pow_pos (by omega) a
  have h3b_pos : 0 < 3 ^ b := pow_pos (by omega) b
  have hm_pos : 0 < m := mul_pos h2a_pos h3b_pos
  have hp_gt_one : 1 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have hgm_z : (g : ZMod p) ^ m = 1 := (zmod_pow_eq_one_iff hp_gt_one g m).2 hgm
  have hmul1 : (g : ZMod p) * (g : ZMod p) ^ (m - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hm_pos, hgm_z]
  have hmul2 : (g : ZMod p) ^ (m - 1) * (g : ZMod p) = 1 := by
    rw [mul_comm, hmul1]
  let u : (ZMod p)ˣ := ⟨(g : ZMod p), (g : ZMod p) ^ (m - 1), hmul1, hmul2⟩
  have hu_pow : ∀ k : ℕ, ((u ^ k : (ZMod p)ˣ) : ZMod p) = (g : ZMod p) ^ k := fun k => by
    rw [Units.val_pow_eq_pow_val]
  have hum : u ^ m = 1 := by
    apply Units.ext
    rw [hu_pow, Units.val_one, hgm_z]
  have hd_dvd : orderOf u ∣ m := orderOf_dvd_of_pow_eq_one hum
  have hd_eq : orderOf u = m := by
    by_contra hd_ne
    obtain ⟨r, hr⟩ := hd_dvd
    have hd_pos : 0 < orderOf u := Nat.pos_of_dvd_of_pos ⟨r, hr⟩ hm_pos
    have hr_gt_one : 1 < r := by
      rcases r with _ | _ | r'
      · simp at hr; omega
      · simp at hr; exact absurd hr.symm hd_ne
      · omega
    set q : ℕ := r.minFac with hq_def
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_r : q ∣ r := Nat.minFac_dvd r
    have hq_dvd_m : q ∣ 2 ^ a * 3 ^ b := by
      have : r ∣ m := ⟨orderOf u, by rw [hr, mul_comm]⟩
      exact dvd_trans hq_dvd_r this
    rcases hq_prime.dvd_mul.1 hq_dvd_m with hq2a | hq3b
    · have hq2 : q ∣ 2 := hq_prime.dvd_of_dvd_pow hq2a
      have hq_eq : q = 2 := by
        have hle : q ≤ 2 := Nat.le_of_dvd (by omega) hq2
        have hge : 2 ≤ q := hq_prime.two_le
        omega
      rw [hq_eq] at hq_dvd_r
      obtain ⟨r', hr'⟩ := hq_dvd_r
      have h2a_split : 2 ^ a = 2 ^ (a - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
      have hd_dvd2 : orderOf u ∣ 2 ^ (a - 1) * 3 ^ b := by
        refine ⟨r', ?_⟩
        have hm_eq : 2 ^ (a - 1) * 3 ^ b * 2 = orderOf u * r' * 2 := by
          calc
            2 ^ (a - 1) * 3 ^ b * 2 = 2 ^ (a - 1) * 2 * 3 ^ b := by ring
            _ = 2 ^ a * 3 ^ b := by rw [← h2a_split]
            _ = orderOf u * (2 * r') := by rw [← hm_def, hr, hr']
            _ = orderOf u * r' * 2 := by ring
        omega
      have hu2 : u ^ (2 ^ (a - 1) * 3 ^ b) = 1 :=
        orderOf_dvd_iff_pow_eq_one.1 hd_dvd2
      have hzg : (g : ZMod p) ^ (2 ^ (a - 1) * 3 ^ b) = 1 := by
        rw [← hu_pow, hu2, Units.val_one]
      exact hg2 ((zmod_pow_eq_one_iff hp_gt_one g (2 ^ (a - 1) * 3 ^ b)).1 hzg)
    · have hq3 : q ∣ 3 := hq_prime.dvd_of_dvd_pow hq3b
      have hq_eq : q = 3 := by
        have hle : q ≤ 3 := Nat.le_of_dvd (by omega) hq3
        have hge : 2 ≤ q := hq_prime.two_le
        have hne2 : q ≠ 2 := by
          intro h2
          rw [h2] at hq3
          omega
        omega
      rw [hq_eq] at hq_dvd_r
      obtain ⟨r', hr'⟩ := hq_dvd_r
      have h3b_split : 3 ^ b = 3 ^ (b - 1) * 3 := by
        conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ]
      have hd_dvd3 : orderOf u ∣ 2 ^ a * 3 ^ (b - 1) := by
        refine ⟨r', ?_⟩
        have hm_eq : 2 ^ a * 3 ^ (b - 1) * 3 = orderOf u * r' * 3 := by
          calc
            2 ^ a * 3 ^ (b - 1) * 3 = 2 ^ a * (3 ^ (b - 1) * 3) := by ring
            _ = 2 ^ a * 3 ^ b := by rw [← h3b_split]
            _ = orderOf u * (3 * r') := by rw [← hm_def, hr, hr']
            _ = orderOf u * r' * 3 := by ring
        omega
      have hu3 : u ^ (2 ^ a * 3 ^ (b - 1)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.1 hd_dvd3
      have hzg : (g : ZMod p) ^ (2 ^ a * 3 ^ (b - 1)) = 1 := by
        rw [← hu_pow, hu3, Units.val_one]
      exact hg3 ((zmod_pow_eq_one_iff hp_gt_one g (2 ^ a * 3 ^ (b - 1))).1 hzg)
  have h_dvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hd_eq, ZMod.card_units_eq_totient] at h_dvd_card
  have htot_pos : 0 < Nat.totient p := Nat.totient_pos.2 (by omega)
  have hm_le_tot : m ≤ Nat.totient p := Nat.le_of_dvd htot_pos h_dvd_card
  exact prime_of_sub_one_le_totient (by omega) (by omega)

end OMA.P_PierpontPrime_infinitely_many_pierpont_primes_R4_H1

theorem OMA.solution : OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R4.H1 :=
  OMA.P_PierpontPrime_infinitely_many_pierpont_primes_R4_H1.main
