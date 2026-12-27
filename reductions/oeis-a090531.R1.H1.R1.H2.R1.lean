import OMAReductions.R_oeis_a090531_R1_H1_R1

/-!
Reduction oeis-a090531.R1.H1.R1.H2.R1 of step oeis-a090531.R1.H1.R1.H2.
Normalizes every squarefree modulus d > 300 by removing its factors of 2 and 3:
setting e = d / gcd(d, 6), we have d ∣ 6 * e, Squarefree e, Coprime 6 e, and 51 ≤ e.
Every twin-prime center m ≥ 5 is divisible by 6, so restricting to multiples of 6 * e
loses no solutions. We also prove that for any squarefree d > 210, ¬ d ∣ 8! is automatic.
The remaining moduli 6 * e split cleanly into three distinct structural regimes:
  H1: e is prime (p ≥ 53), seeking twin primes 6 * p * k ± 1;
  H2: 5 ∣ e (e = 5 * f with f ≥ 11 squarefree, Coprime 30 f), seeking twin primes 30 * f * k ± 1;
  H3: e is composite and coprime to 30 (necessarily e ≥ 7 * 11 = 77), seeking twin primes 6 * e * k ± 1.
-/

namespace OMA.R_oeis_a090531_R1_H1_R1_H2_R1

private lemma twin_center_dvd_six {m : ℕ} (hm : 5 ≤ m) (h1 : (m - 1).Prime) (h2 : (m + 1).Prime) :
    6 ∣ m := by
  have htwo : 2 ∣ m := by
    by_contra h
    have hodd : m % 2 = 1 := by omega
    have heven : 2 ∣ m + 1 := by omega
    have := h2.eq_one_or_self_of_dvd 2 heven
    omega
  have hthree : 3 ∣ m := by
    by_contra h
    rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with hmod | hmod
    · have hdvd : 3 ∣ m - 1 := by omega
      have := h1.eq_one_or_self_of_dvd 3 hdvd
      omega
    · have hdvd : 3 ∣ m + 1 := by omega
      have := h2.eq_one_or_self_of_dvd 3 hdvd
      omega
  have hcop : Nat.Coprime 2 3 := by decide
  exact hcop.mul_dvd_of_dvd_of_dvd htwo hthree

private lemma squarefree_dvd_primorial_eight {d : ℕ} (hd : Squarefree d)
    (hdvd : d ∣ (8 : ℕ).factorial) : d ∣ 210 := by
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.factorial_pos 8)
  have hprod : d.primeFactors.prod id = d := Nat.prod_primeFactors_of_squarefree hd
  rw [← hprod]
  have hsub : d.primeFactors ⊆ (210 : ℕ).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, ?_, by decide⟩
    have hpf : p ∣ (8 : ℕ).factorial := hp.2.1.trans hdvd
    have hle8 : p ≤ 8 := (hp.1.dvd_factorial).1 hpf
    have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      interval_cases p <;> norm_num at hp <;> tauto
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hdvd_prod : d.primeFactors.prod id ∣ (210 : ℕ).primeFactors.prod id :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h210 : (210 : ℕ).primeFactors.prod id = 210 := by
    apply Nat.prod_primeFactors_of_squarefree
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hle : p ≤ 210 := Nat.le_of_dvd (by decide) ((dvd_mul_right p p).trans hdvd)
    have hpm : p ∈ ({2, 3, 5, 7} : Finset ℕ) := by
      have : p ∣ 2 * 3 * 5 * 7 := by simpa using (dvd_mul_right p p).trans hdvd
      have := hp.dvd_mul.1 this
      rcases this with h | h7
      · rcases hp.dvd_mul.1 h with h | h5
        · rcases hp.dvd_mul.1 h with h2 | h3
          · simp [((by decide : Nat.Prime 2).eq_one_or_self_of_dvd p h2).resolve_left hp.ne_one]
          · simp [((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h3).resolve_left hp.ne_one]
        · simp [((by decide : Nat.Prime 5).eq_one_or_self_of_dvd p h5).resolve_left hp.ne_one]
      · simp [((by decide : Nat.Prime 7).eq_one_or_self_of_dvd p h7).resolve_left hp.ne_one]
    fin_cases hpm <;> norm_num at hdvd
  rwa [h210] at hdvd_prod

private lemma not_dvd_factorial_eight_of_squarefree {d : ℕ} (hgt : 210 < d) (hd : Squarefree d) :
    ¬ d ∣ (8 : ℕ).factorial := by
  intro hdvd
  have h210 : d ∣ 210 := squarefree_dvd_primorial_eight hd hdvd
  have := Nat.le_of_dvd (by decide) h210
  omega

private lemma coprime_of_squarefree_div_gcd {d a : ℕ} (hd : Squarefree d) :
    Nat.Coprime a (d / Nat.gcd d a) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd d a
  set e := d / g
  have hge : g * e = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
  set c := Nat.gcd a e
  have hcg : c ∣ g := Nat.dvd_gcd ((Nat.gcd_dvd_right a e).trans (by rw [← hge]; exact dvd_mul_left e g)) (Nat.gcd_dvd_left a e)
  have hce : c ∣ e := Nat.gcd_dvd_right a e
  have hsq : c * c ∣ d := by
    rw [← hge]
    exact mul_dvd_mul hcg hce
  exact Nat.isUnit_iff.1 (hd c hsq)

private lemma composite_coprime_30_ge_77 {e : ℕ} (he : 51 ≤ e) (hnp : ¬ e.Prime)
    (hsq : Squarefree e) (hcop : Nat.Coprime 30 e) : 77 ≤ e := by
  by_contra hlt
  have hlt' : e < 77 := by omega
  have hmin : ∀ p : ℕ, p.Prime → p ∣ e → 7 ≤ p := by
    intro p hp hdvd
    by_contra hpl
    have : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p <;> norm_num at hp <;> tauto
    rcases this with rfl | rfl | rfl
    · have : 2 ∣ Nat.gcd 30 e := Nat.dvd_gcd (by decide) hdvd
      rw [hcop.gcd_eq_one] at this; omega
    · have : 3 ∣ Nat.gcd 30 e := Nat.dvd_gcd (by decide) hdvd
      rw [hcop.gcd_eq_one] at this; omega
    · have : 5 ∣ Nat.gcd 30 e := Nat.dvd_gcd (by decide) hdvd
      rw [hcop.gcd_eq_one] at this; omega
  have hne1 : e ≠ 1 := by omega
  obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd hne1
  have hp7 : 7 ≤ p := hmin p hp hpe
  set q := e / p
  have hpq : p * q = e := Nat.mul_div_cancel' hpe
  have hq_ne1 : q ≠ 1 := by
    intro hq1
    rw [hq1, mul_one] at hpq
    exact hnp (hpq ▸ hp)
  obtain ⟨r, hr, hrq⟩ := Nat.exists_prime_and_dvd hq_ne1
  have hr7 : 7 ≤ r := hmin r hr (hrq.trans ((dvd_mul_left q p).trans hpq.dvd))
  have hpr : p ≠ r := by
    intro heq
    subst heq
    have : p * p ∣ e := by
      rw [← hpq]
      exact mul_dvd_mul_left p hrq
    have := Nat.isUnit_iff.1 (hsq p this)
    omega
  have hdvd_pr : p * r ∣ e := by
    rw [← hpq]
    exact mul_dvd_mul_left p hrq
  have hpr_le : p * r ≤ e := Nat.le_of_dvd (by omega) hdvd_pr
  have hpr_ge : 77 ≤ p * r := by
    by_cases hp11 : 11 ≤ p
    · nlinarith
    · have : p = 7 := by
        interval_cases p <;> norm_num at hp <;> omega
      have hr11 : 11 ≤ r := by
        by_contra hrl
        interval_cases r <;> norm_num at hr <;> omega
      nlinarith
  omega

/-- Prime cofactor case: for every prime p ≥ 53, some multiple 6 * p * k sits between twin primes. -/
def H1 : Prop :=
  ∀ p : ℕ, 53 ≤ p → p.Prime →
    ∃ k : ℕ, 0 < k ∧ (6 * p * k - 1).Prime ∧ (6 * p * k + 1).Prime

/-- Multiple-of-5 cofactor case: for every squarefree f ≥ 11 coprime to 30, some 30 * f * k sits between twin primes. -/
def H2 : Prop :=
  ∀ f : ℕ, 11 ≤ f → Squarefree f → Nat.Coprime 30 f →
    ∃ k : ℕ, 0 < k ∧ (30 * f * k - 1).Prime ∧ (30 * f * k + 1).Prime

/-- Composite cofactor coprime to 30 case: for every composite squarefree e ≥ 77 coprime to 30, some 6 * e * k sits between twin primes. -/
def H3 : Prop :=
  ∀ e : ℕ, 77 ≤ e → ¬ e.Prime → Squarefree e → Nat.Coprime 30 e →
    ∃ k : ℕ, 0 < k ∧ (6 * e * k - 1).Prime ∧ (6 * e * k + 1).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a090531_R1_H1_R1.H2 := by
  intro h1 h2 h3 d hd300 hsq _
  set g := Nat.gcd d 6
  set e := d / g
  have hge : g * e = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d 6)
  have hg6 : g ∣ 6 := Nat.gcd_dvd_right d 6
  have hd_dvd : d ∣ 6 * e := by
    rw [← hge]
    exact mul_dvd_mul_right hg6 e
  have he_le_d : e ∣ d := ⟨g, by rw [← hge, mul_comm]⟩
  have he_sq : Squarefree e := hsq.squarefree_of_dvd he_le_d
  have hcop6 : Nat.Coprime 6 e := coprime_of_squarefree_div_gcd hsq
  have hg_le6 : g ≤ 6 := Nat.le_of_dvd (by decide) hg6
  have he51 : 51 ≤ e := by nlinarith
  by_cases hp : e.Prime
  · have hp53 : 53 ≤ e := by
      by_contra hlt
      interval_cases e <;> norm_num at hp
    obtain ⟨k, hk, hkm, hkp⟩ := h1 e hp53 hp
    refine ⟨6 * e * k, by positivity, ?_, hkm, hkp⟩
    exact hd_dvd.trans (dvd_mul_right (6 * e) k)
  · by_cases h5 : 5 ∣ e
    · set f := e / 5
      have hf5 : 5 * f = e := Nat.mul_div_cancel' h5
      have hf_dvd : f ∣ e := ⟨5, by rw [← hf5, mul_comm]⟩
      have hf_sq : Squarefree f := he_sq.squarefree_of_dvd hf_dvd
      have hgcd5 : Nat.gcd e 5 = 5 := Nat.gcd_eq_right h5
      have hcop5f : Nat.Coprime 5 f := by
        simpa [f, hgcd5] using coprime_of_squarefree_div_gcd (a := 5) he_sq
      have hcop6f : Nat.Coprime 6 f := hcop6.coprime_dvd_right hf_dvd
      have hcop30f : Nat.Coprime 30 f := by
        change Nat.Coprime (6 * 5) f
        exact hcop6f.mul_left hcop5f
      have hf11 : 11 ≤ f := by omega
      obtain ⟨k, hk, hkm, hkp⟩ := h2 f hf11 hf_sq hcop30f
      refine ⟨30 * f * k, by positivity, ?_, hkm, hkp⟩
      have heq : 30 * f = 6 * e := by omega
      rw [heq]
      exact hd_dvd.trans (dvd_mul_right (6 * e) k)
    · have hcop5e : Nat.Coprime 5 e := (Nat.prime_five.coprime_iff_not_dvd).2 h5
      have hcop30e : Nat.Coprime 30 e := by
        change Nat.Coprime (6 * 5) e
        exact hcop6.mul_left hcop5e
      have he77 : 77 ≤ e := composite_coprime_30_ge_77 he51 hp he_sq hcop30e
      obtain ⟨k, hk, hkm, hkp⟩ := h3 e he77 hp he_sq hcop30e
      refine ⟨6 * e * k, by positivity, ?_, hkm, hkp⟩
      exact hd_dvd.trans (dvd_mul_right (6 * e) k)

end OMA.R_oeis_a090531_R1_H1_R1_H2_R1
