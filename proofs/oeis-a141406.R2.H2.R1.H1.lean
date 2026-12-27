import OMAReductions.R_oeis_a141406_R2_H2_R1

-- Proof of oeis-a141406.R2.H2.R1.H1
-- Credit: @ordinarybob

namespace OMA.P_oeis_a141406_R2_H2_R1_H1

open OMA.S_oeis_a141406 OMA.R_oeis_a141406_R2 OMA.R_oeis_a141406_R2_H2_R1

/-! ### Part 1: Kronecker-packed pure-Nat windowed DP lower bound for S1(B) -/

private def prodB : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (p, f, _) :: rest => p ^ f * prodB rest

private def prodR (M : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (p, f, w) :: rest => (max (2 ^ w) (p ^ M)) ^ f * prodR M rest

private def totalWt : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (_, f, w) :: rest => f * w + totalWt rest

private def divCard : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (_, f, _) :: rest => (f + 1) * divCard rest

private def divWt : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (p, _, w) :: rest, d => d.factorization p * w + divWt rest d

private def validSpec : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | (p, _, _) :: rest => p.Prime ∧ (∀ x ∈ rest, p ≠ x.1) ∧ validSpec rest

private lemma prodB_append (a b : List (ℕ × ℕ × ℕ)) : prodB (a ++ b) = prodB a * prodB b := by
  induction a with
  | nil => simp [prodB]
  | cons x xs ih => rcases x with ⟨p, f, w⟩; simp only [List.cons_append, prodB, ih, mul_assoc]

private lemma prodR_append (M : ℕ) (a b : List (ℕ × ℕ × ℕ)) :
    prodR M (a ++ b) = prodR M a * prodR M b := by
  induction a with
  | nil => simp [prodR]
  | cons x xs ih => rcases x with ⟨p, f, w⟩; simp only [List.cons_append, prodR, ih, mul_assoc]

private lemma totalWt_append (a b : List (ℕ × ℕ × ℕ)) : totalWt (a ++ b) = totalWt a + totalWt b := by
  induction a with
  | nil => simp [totalWt]
  | cons x xs ih => rcases x with ⟨p, f, w⟩; simp only [List.cons_append, totalWt, ih, add_assoc]

private lemma divCard_append (a b : List (ℕ × ℕ × ℕ)) : divCard (a ++ b) = divCard a * divCard b := by
  induction a with
  | nil => simp [divCard]
  | cons x xs ih => rcases x with ⟨p, f, w⟩; simp only [List.cons_append, divCard, ih, mul_assoc]

private lemma prodB_pos : ∀ L : List (ℕ × ℕ × ℕ), validSpec L → 0 < prodB L
  | [], _ => Nat.one_pos
  | (_p, f, _) :: rest, ⟨hp, _, hr⟩ => Nat.mul_pos (pow_pos hp.pos f) (prodB_pos rest hr)

private lemma prodR_pos (M : ℕ) : ∀ L : List (ℕ × ℕ × ℕ), validSpec L → 0 < prodR M L
  | [], _ => Nat.one_pos
  | (_p, f, _w) :: rest, ⟨hp, _, hr⟩ =>
    Nat.mul_pos (pow_pos (lt_of_lt_of_le (pow_pos hp.pos M) (le_max_right _ _)) f)
      (prodR_pos M rest hr)

private lemma prime_not_dvd_prodB {q : ℕ} (hq : q.Prime) :
    ∀ L : List (ℕ × ℕ × ℕ), validSpec L → (∀ x ∈ L, q ≠ x.1) → ¬ q ∣ prodB L
  | [], _, _ => hq.not_dvd_one
  | (p, f, _) :: rest, ⟨hp, _, hr⟩, hne => by
    intro hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
      exact hne (p, f, _) List.mem_cons_self ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
    · exact prime_not_dvd_prodB hq rest hr (fun x hx => hne x (List.mem_cons_of_mem _ hx)) h2

private lemma divCard_eq : ∀ L : List (ℕ × ℕ × ℕ), validSpec L → (prodB L).divisors.card = divCard L
  | [], _ => by simp [prodB, divCard]
  | (p, f, _) :: rest, ⟨hp, hne, hr⟩ => by
    have hcop : Nat.Coprime (p ^ f) (prodB rest) :=
      (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_prodB hp rest hr hne)).pow_left f
    rw [prodB, divCard, hcop.card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range, divCard_eq rest hr]

private lemma prodB_factorization_eq :
    ∀ L : List (ℕ × ℕ × ℕ), validSpec L →
      ∀ p f w, (p, f, w) ∈ L → (prodB L).factorization p = f
  | [], _, _, _, _, h => by simp at h
  | (p0, f0, w0) :: rest, ⟨hp0, hne0, hr⟩, p, f, w, hmem => by
    have hpos_rest := prodB_pos rest hr
    have hpos_p0 := pow_pos hp0.pos f0
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      have hndvd : ¬ p0 ∣ prodB rest := prime_not_dvd_prodB hp0 rest hr hne0
      rw [prodB, Nat.factorization_mul hpos_p0.ne' hpos_rest.ne', Finsupp.add_apply,
        hp0.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    · have hne : p0 ≠ p := hne0 (p, f, w) htail
      rw [prodB, Nat.factorization_mul hpos_p0.ne' hpos_rest.ne', Finsupp.add_apply,
        hp0.factorization_pow, Finsupp.single_eq_of_ne hne.symm, zero_add]
      exact prodB_factorization_eq rest hr p f w htail

private lemma prodB_nonsquare (L : List (ℕ × ℕ × ℕ)) (hV : validSpec L)
    (hodd : ∃ x ∈ L, Odd x.2.1) : ∀ d : ℕ, d * d ≠ prodB L := by
  intro d heq
  obtain ⟨⟨p, f, w⟩, hmem, hof⟩ := hodd
  have hBpos := prodB_pos L hV
  have hdpos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul] at heq
    omega
  have hlhs : (d * d).factorization p = 2 * d.factorization p := by
    rw [Nat.factorization_mul hdpos.ne' hdpos.ne', Finsupp.add_apply]; omega
  have hrhs : (prodB L).factorization p = f := prodB_factorization_eq L hV p f w hmem
  have hpar : 2 * d.factorization p = f :=
    hlhs.symm.trans ((congrArg (fun n => n.factorization p) heq).trans hrhs)
  dsimp only at hof
  obtain ⟨k, hk⟩ := hof
  rw [← hpar] at hk
  omega

private lemma divWt_mul_prime_pow {p a d' : ℕ} (hp : p.Prime) (hd' : 0 < d') :
    ∀ L' : List (ℕ × ℕ × ℕ), (∀ x ∈ L', p ≠ x.1) → divWt L' (p ^ a * d') = divWt L' d'
  | [], _ => rfl
  | (q, fq, wq) :: xs, hL' => by
    have hpq : p ≠ q := hL' (q, fq, wq) List.mem_cons_self
    have hfq : (p ^ a * d').factorization q = d'.factorization q := by
      rw [Nat.factorization_mul (pow_pos hp.pos a).ne' hd'.ne', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_of_ne hpq.symm, zero_add]
    simp only [divWt, hfq, divWt_mul_prime_pow hp hd' xs (fun y hy => hL' y (List.mem_cons_of_mem _ hy))]

private lemma divWt_comp :
    ∀ L : List (ℕ × ℕ × ℕ), validSpec L →
      ∀ d : ℕ, d ∣ prodB L → divWt L d + divWt L (prodB L / d) = totalWt L
  | [], _, d, _ => by simp [divWt, totalWt]
  | (p, f, w) :: rest, ⟨hp, hne, hr⟩, d, hdvd => by
    have hBpos := prodB_pos ((p, f, w) :: rest) ⟨hp, hne, hr⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hBpos
    have hqpos : 0 < prodB ((p, f, w) :: rest) / d :=
      Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdvd) hBpos
    have hmul : d * (prodB ((p, f, w) :: rest) / d) = prodB ((p, f, w) :: rest) :=
      Nat.mul_div_cancel' hdvd
    have hfac_sum : d.factorization p + (prodB ((p, f, w) :: rest) / d).factorization p = f := by
      have h1 := congrArg (fun n => n.factorization p) hmul
      rw [Nat.factorization_mul hdpos.ne' hqpos.ne', Finsupp.add_apply] at h1
      rw [h1]
      exact prodB_factorization_eq ((p, f, w) :: rest) ⟨hp, hne, hr⟩ p f w List.mem_cons_self
    let a := d.factorization p
    let d' := d / p ^ a
    have hd_eq : p ^ a * d' = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
    have hd'_pos : 0 < d' := Nat.pos_of_mul_pos_left (hd_eq.symm ▸ hdpos)
    have hd'_cop : Nat.Coprime d' (p ^ f) :=
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hdpos.ne')).symm).pow_right f
    have hd'_dvd_rest : d' ∣ prodB rest := by
      have h1 : d' ∣ p ^ f * prodB rest := (dvd_mul_left d' _).trans (hd_eq.symm ▸ hdvd)
      exact hd'_cop.dvd_of_dvd_mul_left h1
    have hwt_d : divWt rest d = divWt rest d' := by
      rw [← hd_eq]; exact divWt_mul_prime_pow hp hd'_pos rest hne
    have hq_eq : prodB ((p, f, w) :: rest) / d = p ^ (f - a) * (prodB rest / d') := by
      have hle : a ≤ f := by omega
      have h1 : d * (p ^ (f - a) * (prodB rest / d')) = prodB ((p, f, w) :: rest) := by
        calc d * (p ^ (f - a) * (prodB rest / d'))
          _ = (p ^ a * d') * (p ^ (f - a) * (prodB rest / d')) := by rw [hd_eq]
          _ = (p ^ a * p ^ (f - a)) * (d' * (prodB rest / d')) := by ring
          _ = p ^ (a + (f - a)) * prodB rest := by rw [← pow_add, Nat.mul_div_cancel' hd'_dvd_rest]
          _ = p ^ f * prodB rest := by rw [Nat.add_sub_of_le hle]
      exact Nat.eq_of_mul_eq_mul_left hdpos (hmul.trans h1.symm)
    have hq'_pos : 0 < prodB rest / d' :=
      Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd'_dvd_rest) (prodB_pos rest hr)
    have hwt_q : divWt rest (prodB ((p, f, w) :: rest) / d) = divWt rest (prodB rest / d') := by
      rw [hq_eq]; exact divWt_mul_prime_pow hp hq'_pos rest hne
    have ih := divWt_comp rest hr d' hd'_dvd_rest
    simp only [divWt, totalWt]
    rw [hwt_d, hwt_q]
    have hmul_w : d.factorization p * w + (prodB ((p, f, w) :: rest) / d).factorization p * w = f * w := by
      rw [← Nat.add_mul, hfac_sum]
    omega

private lemma pow_wt_bound (M : ℕ) :
    ∀ L : List (ℕ × ℕ × ℕ), validSpec L →
      ∀ d : ℕ, d ∣ prodB L → (prodB L) ^ M * 2 ^ (divWt L d) ≤ prodR M L * d ^ M
  | [], _, d, hdvd => by
    have hd1 : d = 1 := Nat.dvd_one.mp hdvd
    simp [prodB, prodR, divWt, hd1]
  | (p, f, w) :: rest, ⟨hp, hne, hr⟩, d, hdvd => by
    have hBpos := prodB_pos ((p, f, w) :: rest) ⟨hp, hne, hr⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hBpos
    let a := d.factorization p
    let d' := d / p ^ a
    have hd_eq : p ^ a * d' = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
    have hd'_pos : 0 < d' := Nat.pos_of_mul_pos_left (hd_eq.symm ▸ hdpos)
    have ha_le : a ≤ f := by
      have h1 := (Nat.factorization_le_iff_dvd hdpos.ne' hBpos.ne').mpr hdvd p
      rwa [prodB_factorization_eq ((p, f, w) :: rest) ⟨hp, hne, hr⟩ p f w List.mem_cons_self] at h1
    have hd'_cop : Nat.Coprime d' (p ^ f) :=
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hdpos.ne')).symm).pow_right f
    have hd'_dvd : d' ∣ prodB rest := by
      have h1 : d' ∣ p ^ f * prodB rest := (dvd_mul_left d' _).trans (hd_eq.symm ▸ hdvd)
      exact hd'_cop.dvd_of_dvd_mul_left h1
    have hwt_d : divWt rest d = divWt rest d' := by
      rw [← hd_eq]; exact divWt_mul_prime_pow hp hd'_pos rest hne
    have ih := pow_wt_bound M rest hr d' hd'_dvd
    set r := max (2 ^ w) (p ^ M)
    have hstep : (p ^ f) ^ M * 2 ^ (a * w) ≤ r ^ f * (p ^ a) ^ M := by
      have h1 : (2 ^ w) ^ a ≤ r ^ a := Nat.pow_le_pow_left (le_max_left _ _) a
      have h2 : (p ^ M) ^ (f - a) ≤ r ^ (f - a) := Nat.pow_le_pow_left (le_max_right _ _) (f - a)
      have h3 : (2 ^ w) ^ a * (p ^ M) ^ (f - a) ≤ r ^ f := by
        calc (2 ^ w) ^ a * (p ^ M) ^ (f - a)
          _ ≤ r ^ a * r ^ (f - a) := Nat.mul_le_mul h1 h2
          _ = r ^ (a + (f - a)) := (pow_add r a (f - a)).symm
          _ = r ^ f := by rw [Nat.add_sub_of_le ha_le]
      have h4 := Nat.mul_le_mul_right ((p ^ M) ^ a) h3
      have hl : (2 ^ w) ^ a * (p ^ M) ^ (f - a) * (p ^ M) ^ a = (p ^ f) ^ M * 2 ^ (a * w) := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ha_le, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm f M, mul_comm w a, mul_comm]
      have hr' : r ^ f * (p ^ M) ^ a = r ^ f * (p ^ a) ^ M := by
        rw [← pow_mul, ← pow_mul, mul_comm M a]
      rwa [hl, hr'] at h4
    change (p ^ f * prodB rest) ^ M * 2 ^ (a * w + divWt rest d) ≤
      (r ^ f * prodR M rest) * d ^ M
    rw [hwt_d, mul_pow, pow_add, ← hd_eq, mul_pow]
    calc (p ^ f) ^ M * (prodB rest) ^ M * (2 ^ (a * w) * 2 ^ divWt rest d')
      _ = ((p ^ f) ^ M * 2 ^ (a * w)) * ((prodB rest) ^ M * 2 ^ divWt rest d') := by ring
      _ ≤ (r ^ f * (p ^ a) ^ M) * (prodR M rest * d' ^ M) := Nat.mul_le_mul hstep ih
      _ = r ^ f * prodR M rest * ((p ^ a) ^ M * d' ^ M) := by ring

-- Kronecker-packed polynomial representation: N = sum_{d | prodB L} (2^B)^(divWt L d)
private def geomSum (B w : ℕ) : ℕ → ℕ
  | 0 => 1
  | f + 1 => geomSum B w f + 2 ^ (B * ((f + 1) * w))

private lemma geomSum_eq (B w : ℕ) :
    ∀ f : ℕ, geomSum B w f = ∑ a ∈ Finset.range (f + 1), (2 ^ B) ^ (a * w)
  | 0 => by simp [geomSum]
  | f + 1 => by
    conv_rhs => rw [Finset.sum_range_succ]
    rw [geomSum, geomSum_eq B w f, pow_mul]

private def dpPolyNat (B : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (_, f, w) :: rest => dpPolyNat B rest * geomSum B w f

private def applyDeltaNat (B : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], poly => poly
  | (_, f, w) :: rest, poly => applyDeltaNat B rest poly * geomSum B w f

private lemma dpPolyNat_append (B : ℕ) (delta L : List (ℕ × ℕ × ℕ)) :
    dpPolyNat B (delta ++ L) = applyDeltaNat B delta (dpPolyNat B L) := by
  induction delta with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨_, f, w⟩; simp only [List.cons_append, dpPolyNat, applyDeltaNat, ih]

private lemma applyDeltaNat_one (B : ℕ) (L : List (ℕ × ℕ × ℕ)) :
    applyDeltaNat B L 1 = dpPolyNat B L := by
  simpa [dpPolyNat] using (dpPolyNat_append B L []).symm

private lemma dpPolyNat_eq_sum_divisors (B : ℕ) :
    ∀ L : List (ℕ × ℕ × ℕ), validSpec L →
      dpPolyNat B L = ∑ d ∈ (prodB L).divisors, (2 ^ B) ^ (divWt L d)
  | [], _ => by simp [dpPolyNat, prodB, divWt]
  | (p, f, w) :: rest, ⟨hp, hne, hr⟩ => by
    have hrest_pos := prodB_pos rest hr
    have hB_pos := prodB_pos ((p, f, w) :: rest) ⟨hp, hne, hr⟩
    have hndvd_rest : ¬ p ∣ prodB rest := prime_not_dvd_prodB hp rest hr hne
    rw [dpPolyNat, dpPolyNat_eq_sum_divisors B rest hr, geomSum_eq, mul_comm, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => p ^ x.1 * x.2) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨ha, hd'⟩ := Finset.mem_product.mp hx
      have ha_le : x.1 ≤ f := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (pow_dvd_pow p ha_le)
        (Nat.dvd_of_mem_divisors hd'), hB_pos.ne'⟩
    · intro x1 hx1 x2 hx2 heq
      obtain ⟨_, hd1⟩ := Finset.mem_product.mp hx1
      obtain ⟨_, hd2⟩ := Finset.mem_product.mp hx2
      have hpos1 := Nat.pos_of_mem_divisors hd1
      have hpos2 := Nat.pos_of_mem_divisors hd2
      have hnd1 : ¬ p ∣ x1.2 := fun h => hndvd_rest (h.trans (Nat.dvd_of_mem_divisors hd1))
      have hnd2 : ¬ p ∣ x2.2 := fun h => hndvd_rest (h.trans (Nat.dvd_of_mem_divisors hd2))
      have hf1 : (p ^ x1.1 * x1.2).factorization p = x1.1 := by
        rw [Nat.factorization_mul (pow_pos hp.pos _).ne' hpos1.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnd1, add_zero]
      have hf2 : (p ^ x2.1 * x2.2).factorization p = x2.1 := by
        rw [Nat.factorization_mul (pow_pos hp.pos _).ne' hpos2.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero]
      have h1 : x1.1 = x2.1 := by rw [← hf1, heq, hf2]
      have h2 : x1.2 = x2.2 := Nat.mul_left_cancel (pow_pos hp.pos x1.1) (by rw [← h1] at heq; exact heq)
      exact Prod.ext h1 h2
    · intro d hd
      have hd_pos := Nat.pos_of_mem_divisors hd
      have hd_dvd := Nat.dvd_of_mem_divisors hd
      let a := d.factorization p
      let d' := d / p ^ a
      have ha_le : a ≤ f := by
        have h1 := (Nat.factorization_le_iff_dvd hd_pos.ne' hB_pos.ne').mpr hd_dvd p
        rwa [prodB_factorization_eq ((p, f, w) :: rest) ⟨hp, hne, hr⟩ p f w List.mem_cons_self] at h1
      have hd_eq : p ^ a * d' = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
      have hd'_cop : Nat.Coprime d' (p ^ f) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hd_pos.ne')).symm).pow_right f
      have hd'_dvd : d' ∣ prodB rest := by
        have h1 : d' ∣ p ^ f * prodB rest := (dvd_mul_left d' _).trans (hd_eq.symm ▸ hd_dvd)
        exact hd'_cop.dvd_of_dvd_mul_left h1
      exact ⟨(a, d'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le),
        Nat.mem_divisors.mpr ⟨hd'_dvd, hrest_pos.ne'⟩⟩, hd_eq⟩
    · intro x hx
      obtain ⟨_, hd'⟩ := Finset.mem_product.mp hx
      have hd'_pos := Nat.pos_of_mem_divisors hd'
      have hd'_ndvd : ¬ p ∣ x.2 := fun h => hndvd_rest (h.trans (Nat.dvd_of_mem_divisors hd'))
      have hfac : (p ^ x.1 * x.2).factorization p = x.1 := by
        rw [Nat.factorization_mul (pow_pos hp.pos _).ne' hd'_pos.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hd'_ndvd, add_zero]
      simp only [divWt, hfac, divWt_mul_prime_pow hp hd'_pos rest hne]
      exact (pow_add (2 ^ B) (x.1 * w) (divWt rest x.2)).symm

private def cntW (L : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ :=
  ((prodB L).divisors.filter (fun d => divWt L d = k)).card

private lemma dpPolyNat_eq_sum_weights (B : ℕ) (L : List (ℕ × ℕ × ℕ)) (hV : validSpec L) :
    dpPolyNat B L = ∑ k ∈ Finset.range (totalWt L + 1), cntW L k * (2 ^ B) ^ k := by
  rw [dpPolyNat_eq_sum_divisors B L hV]
  have hmaps : ∀ d ∈ (prodB L).divisors, divWt L d ∈ Finset.range (totalWt L + 1) := by
    intro d hd
    have hcomp := divWt_comp L hV d (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcongr : ∑ d ∈ (prodB L).divisors.filter (fun d => divWt L d = k), (2 ^ B) ^ divWt L d =
      ∑ _d ∈ (prodB L).divisors.filter (fun d => divWt L d = k), (2 ^ B) ^ k :=
    Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul, cntW]

private lemma sum_digits_lt_base_pow (base : ℕ) (hb : 0 < base) (f : ℕ → ℕ) :
    ∀ n : ℕ, (∀ i < n, f i < base) → ∑ i ∈ Finset.range n, f i * base ^ i < base ^ n
  | 0, _ => by simp
  | n + 1, hf => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := sum_digits_lt_base_pow base hb f n (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn : f n + 1 ≤ base := hf n (Nat.lt_succ_self n)
    have h1 : f n * base ^ n + base ^ n ≤ base ^ n * base := by
      calc f n * base ^ n + base ^ n = (f n + 1) * base ^ n := by ring
        _ ≤ base * base ^ n := Nat.mul_le_mul_right _ hfn
        _ = base ^ n * base := by ring
    omega

private lemma sum_digits_split (base : ℕ) (hb : 0 < base) (f : ℕ → ℕ) (k0 len half : ℕ)
    (hh : half ≤ len) (hf : ∀ i < len, f (k0 + i) < base) :
    let N := ∑ i ∈ Finset.range len, f (k0 + i) * base ^ i
    N % base ^ half = ∑ i ∈ Finset.range half, f (k0 + i) * base ^ i ∧
    N / base ^ half = ∑ i ∈ Finset.range (len - half), f (k0 + half + i) * base ^ i := by
  intro N
  set lo := ∑ i ∈ Finset.range half, f (k0 + i) * base ^ i
  set hi := ∑ i ∈ Finset.range (len - half), f (k0 + half + i) * base ^ i
  have hdecomp : N = lo + base ^ half * hi := by
    have hlen : len = half + (len - half) := (Nat.add_sub_of_le hh).symm
    change (∑ i ∈ Finset.range len, f (k0 + i) * base ^ i) = lo + base ^ half * hi
    conv_lhs => rw [hlen, Finset.sum_range_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add, Nat.add_assoc]; ring
  have hlo_lt : lo < base ^ half :=
    sum_digits_lt_base_pow base hb (fun i => f (k0 + i)) half (fun i hi' => hf i (lt_of_lt_of_le hi' hh))
  have hbp : 0 < base ^ half := pow_pos hb half
  constructor
  · rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
  · rw [hdecomp, Nat.add_mul_div_left _ _ hbp, Nat.div_eq_of_lt hlo_lt, zero_add]

private def dpScoreSplit (B T M : ℕ) (powTab : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | _ + 1, _, 0, _ => 0
  | _ + 1, k0, 1, N =>
    if N = 0 then 0
    else
      let m := min k0 (T - k0)
      N * (powTab.getD (m % M) 0 * 2 ^ (m / M))
  | fuel + 1, k0, len + 2, N =>
    if N = 0 then 0
    else
      let tot := len + 2
      let half := tot / 2
      let baseH := 2 ^ (B * half)
      let lo := N % baseH
      let hi := N / baseH
      dpScoreSplit B T M powTab fuel k0 half lo +
      dpScoreSplit B T M powTab fuel (k0 + half) (tot - half) hi

private lemma dpScoreSplit_le (B T M : ℕ) (powTab : List ℕ) (f : ℕ → ℕ) :
    ∀ (fuel k0 len N : ℕ),
      N = ∑ i ∈ Finset.range len, f (k0 + i) * (2 ^ B) ^ i →
      (∀ i < len, f (k0 + i) < 2 ^ B) →
      dpScoreSplit B T M powTab fuel k0 len N ≤
        ∑ i ∈ Finset.range len,
          f (k0 + i) * (powTab.getD (min (k0 + i) (T - (k0 + i)) % M) 0 *
            2 ^ (min (k0 + i) (T - (k0 + i)) / M))
  | 0, _, _, _, _, _ => Nat.zero_le _
  | _ + 1, _, 0, _, _, _ => by simp [dpScoreSplit]
  | _ + 1, k0, 1, N, hN, _ => by
    simp only [Finset.range_one, Finset.sum_singleton, add_zero, pow_zero, mul_one] at hN ⊢
    simp only [dpScoreSplit]
    split_ifs
    · exact Nat.zero_le _
    · rw [hN]
  | fuel + 1, k0, len + 2, N, hN, hf => by
    simp only [dpScoreSplit]
    split_ifs
    · exact Nat.zero_le _
    · set half := (len + 2) / 2
      have hhalf_le : half ≤ len + 2 := Nat.div_le_self _ 2
      have hsplit := sum_digits_split (2 ^ B) (pow_pos (by decide) B) f k0 (len + 2) half hhalf_le hf
      rw [← hN, ← pow_mul] at hsplit
      have hlo := dpScoreSplit_le B T M powTab f fuel k0 half (N % 2 ^ (B * half)) hsplit.1
        (fun i hi => hf i (lt_of_lt_of_le hi hhalf_le))
      have hhi := dpScoreSplit_le B T M powTab f fuel (k0 + half) (len + 2 - half) (N / 2 ^ (B * half))
        hsplit.2 (fun i hi => by
          rw [Nat.add_assoc]
          exact hf (half + i) (by omega))
      have hadd := Nat.add_le_add hlo hhi
      have hsum_eq :
          (∑ i ∈ Finset.range half,
            f (k0 + i) * (powTab.getD (min (k0 + i) (T - (k0 + i)) % M) 0 *
              2 ^ (min (k0 + i) (T - (k0 + i)) / M))) +
          (∑ i ∈ Finset.range (len + 2 - half),
            f (k0 + half + i) * (powTab.getD (min (k0 + half + i) (T - (k0 + half + i)) % M) 0 *
              2 ^ (min (k0 + half + i) (T - (k0 + half + i)) / M))) =
          ∑ i ∈ Finset.range (len + 2),
            f (k0 + i) * (powTab.getD (min (k0 + i) (T - (k0 + i)) % M) 0 *
              2 ^ (min (k0 + i) (T - (k0 + i)) / M)) := by
        have hlen_eq : len + 2 = half + (len + 2 - half) := (Nat.add_sub_of_le hhalf_le).symm
        conv_rhs => rw [hlen_eq, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc]
      exact hadd.trans hsum_eq.le

private theorem dp_window_S1_lower (B : ℕ) (L : List (ℕ × ℕ × ℕ)) (M S fuel winLo winLen : ℕ)
    (powTab : List ℕ)
    (hV : validSpec L) (hodd : ∃ x ∈ L, Odd x.2.1) (hM : 0 < M)
    (hcard : divCard L < 2 ^ B)
    (hwin : winLo + winLen ≤ totalWt L + 1)
    (htab : ∀ r < M, (powTab.getD r 0) ^ M * prodR M L ≤ S ^ M * (prodB L) ^ M * 2 ^ r) :
    let winPoly := (dpPolyNat B L / 2 ^ (B * winLo)) % 2 ^ (B * winLen)
    dpScoreSplit B (totalWt L) M powTab fuel winLo winLen winPoly ≤ 2 * S * S1 (prodB L) := by
  intro winPoly
  have hBpos := prodB_pos L hV
  have hRpos := prodR_pos M L hV
  have hBMpos : 0 < (prodB L) ^ M := pow_pos hBpos M
  have hcnt_lt : ∀ k : ℕ, cntW L k < 2 ^ B := by
    intro k
    have hle : cntW L k ≤ (prodB L).divisors.card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [divCard_eq L hV] at hle
    exact lt_of_le_of_lt hle hcard
  have hpoly := dpPolyNat_eq_sum_weights B L hV
  have hsp1 := sum_digits_split (2 ^ B) (pow_pos (by decide) B) (cntW L) 0 (totalWt L + 1) winLo
    (by omega) (fun i _ => by simpa using hcnt_lt i)
  have hdiv : dpPolyNat B L / 2 ^ (B * winLo) =
      ∑ i ∈ Finset.range (totalWt L + 1 - winLo), cntW L (winLo + i) * (2 ^ B) ^ i := by
    have h1 := hsp1.2
    simp only [zero_add] at h1
    rw [← hpoly, ← pow_mul] at h1
    exact h1
  have hsp2 := sum_digits_split (2 ^ B) (pow_pos (by decide) B) (cntW L) winLo
    (totalWt L + 1 - winLo) winLen (by omega) (fun i _ => hcnt_lt _)
  have hwinPoly : winPoly = ∑ i ∈ Finset.range winLen, cntW L (winLo + i) * (2 ^ B) ^ i := by
    have h2 := hsp2.1
    rw [← hdiv, ← pow_mul] at h2
    exact h2
  set val : ℕ → ℕ := fun k =>
    powTab.getD (min k (totalWt L - k) % M) 0 * 2 ^ (min k (totalWt L - k) / M)
  have hstep1 : dpScoreSplit B (totalWt L) M powTab fuel winLo winLen winPoly ≤
      ∑ i ∈ Finset.range winLen, cntW L (winLo + i) * val (winLo + i) :=
    dpScoreSplit_le B (totalWt L) M powTab (cntW L) fuel winLo winLen winPoly hwinPoly
      (fun i _ => hcnt_lt _)
  have hstep2 : ∑ i ∈ Finset.range winLen, cntW L (winLo + i) * val (winLo + i) ≤
      ∑ k ∈ Finset.range (totalWt L + 1), cntW L k * val k := by
    have himg : ∑ i ∈ Finset.range winLen, cntW L (winLo + i) * val (winLo + i) =
        ∑ k ∈ (Finset.range winLen).image (fun i => winLo + i), cntW L k * val k := by
      rw [Finset.sum_image]
      intro a _ b _ hab; dsimp only at hab; omega
    rw [himg]
    refine Finset.sum_le_sum_of_subset (fun k hk => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
  have hmaps : ∀ d ∈ (prodB L).divisors, divWt L d ∈ Finset.range (totalWt L + 1) := by
    intro d hd
    have hcomp := divWt_comp L hV d (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_range.mpr (by omega)
  have hstep3 : ∑ k ∈ Finset.range (totalWt L + 1), cntW L k * val k =
      ∑ d ∈ (prodB L).divisors, val (divWt L d) := by
    symm
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr : ∑ d ∈ (prodB L).divisors.filter (fun d => divWt L d = k), val (divWt L d) =
        ∑ _d ∈ (prodB L).divisors.filter (fun d => divWt L d = k), val k :=
      Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, cntW]
  have hterm : ∀ d ∈ (prodB L).divisors, val (divWt L d) ≤ S * min d (prodB L / d) := by
    intro d hd
    dsimp only [val]
    have hdvd : d ∣ prodB L := Nat.dvd_of_mem_divisors hd
    have hqvd : prodB L / d ∣ prodB L := Nat.div_dvd_of_dvd hdvd
    have hcomp := divWt_comp L hV d hdvd
    have hwt_q : divWt L (prodB L / d) = totalWt L - divWt L d := by omega
    set m := min (divWt L d) (totalWt L - divWt L d)
    have hm_bound : (prodB L) ^ M * 2 ^ m ≤ prodR M L * (min d (prodB L / d)) ^ M := by
      rcases le_total d (prodB L / d) with hle | hle
      · rw [min_eq_left hle]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (min_le_left _ _))).trans
          (pow_wt_bound M L hV d hdvd)
      · rw [min_eq_right hle]
        have h1 : m ≤ divWt L (prodB L / d) := hwt_q ▸ min_le_right _ _
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h1)).trans
          (pow_wt_bound M L hV (prodB L / d) hqvd)
    have hrm : m % M < M := Nat.mod_lt m hM
    have hdivmod : m % M + M * (m / M) = m := Nat.mod_add_div m M
    have hpow_le : (powTab.getD (m % M) 0 * 2 ^ (m / M)) ^ M * (prodR M L * (prodB L) ^ M) ≤
        (S * min d (prodB L / d)) ^ M * (prodR M L * (prodB L) ^ M) := by
      calc (powTab.getD (m % M) 0 * 2 ^ (m / M)) ^ M * (prodR M L * (prodB L) ^ M)
        _ = ((powTab.getD (m % M) 0) ^ M * prodR M L) * (prodB L) ^ M * (2 ^ (m / M)) ^ M := by
            rw [mul_pow]; ring
        _ ≤ (S ^ M * (prodB L) ^ M * 2 ^ (m % M)) * (prodB L) ^ M * (2 ^ (m / M)) ^ M :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (htab (m % M) hrm))
        _ = S ^ M * (prodB L) ^ M * ((prodB L) ^ M * (2 ^ (m % M) * 2 ^ (M * (m / M)))) := by
            rw [← pow_mul, mul_comm (m / M) M]; ring
        _ = S ^ M * (prodB L) ^ M * ((prodB L) ^ M * 2 ^ m) := by
            rw [← pow_add, hdivmod]
        _ ≤ S ^ M * (prodB L) ^ M * (prodR M L * (min d (prodB L / d)) ^ M) :=
            Nat.mul_le_mul_left _ hm_bound
        _ = (S * min d (prodB L / d)) ^ M * (prodR M L * (prodB L) ^ M) := by
            rw [mul_pow]; ring
    have hpow_le' : (powTab.getD (m % M) 0 * 2 ^ (m / M)) ^ M ≤ (S * min d (prodB L / d)) ^ M :=
      Nat.le_of_mul_le_mul_right hpow_le (Nat.mul_pos hRpos hBMpos)
    exact (Nat.pow_le_pow_iff_left hM.ne').mp hpow_le'
  calc dpScoreSplit B (totalWt L) M powTab fuel winLo winLen winPoly
    _ ≤ ∑ i ∈ Finset.range winLen, cntW L (winLo + i) * val (winLo + i) := hstep1
    _ ≤ ∑ k ∈ Finset.range (totalWt L + 1), cntW L k * val k := hstep2
    _ = ∑ d ∈ (prodB L).divisors, val (divWt L d) := hstep3
    _ ≤ ∑ d ∈ (prodB L).divisors, S * min d (prodB L / d) := Finset.sum_le_sum hterm
    _ = S * ∑ d ∈ (prodB L).divisors, min d (prodB L / d) := (Finset.mul_sum ..).symm
    _ = S * (2 * S1 (prodB L)) := by rw [centered_nonsquare (prodB L) (prodB_nonsquare L hV hodd)]
    _ = 2 * S * S1 (prodB L) := by ring

/-! ### Part 2: Pure-Nat Ramanujan and multi-prime convex geometric upper bounds -/

private lemma pow_two_mul_add_one_le (num den p : ℕ) (hp : 3 ^ den ≤ p ^ num) :
    ∀ e : ℕ, (2 * e + 1) ^ den ≤ p ^ (num * e)
  | 0 => by simp
  | e + 1 => by
    have ih := pow_two_mul_add_one_le num den p hp e
    have h3 : 2 * (e + 1) + 1 ≤ 3 * (2 * e + 1) := by omega
    calc (2 * (e + 1) + 1) ^ den
      _ ≤ (3 * (2 * e + 1)) ^ den := Nat.pow_le_pow_left h3 den
      _ = 3 ^ den * (2 * e + 1) ^ den := mul_pow 3 (2 * e + 1) den
      _ ≤ p ^ num * p ^ (num * e) := Nat.mul_le_mul hp ih
      _ = p ^ (num * (e + 1)) := by rw [← pow_add, Nat.mul_succ, add_comm]

private lemma prime_ratio_step (num den p e0 : ℕ)
    (hstep : (2 * e0 + 3) ^ den ≤ p ^ num * (2 * e0 + 1) ^ den) :
    ∀ e : ℕ, e0 ≤ e → (2 * e + 1) ^ den * p ^ (num * e0) ≤ (2 * e0 + 1) ^ den * p ^ (num * e) := by
  intro e he
  induction e with
  | zero =>
    have h0 : e0 = 0 := by omega
    subst h0; exact le_rfl
  | succ e ih =>
    by_cases hlt : e0 ≤ e
    · have ih' := ih hlt
      have hratio : (2 * (e + 1) + 1) * (2 * e0 + 1) ≤ (2 * e0 + 3) * (2 * e + 1) := by
        nlinarith only [hlt]
      have hpow : (2 * (e + 1) + 1) ^ den * (2 * e0 + 1) ^ den ≤
          (2 * e0 + 3) ^ den * (2 * e + 1) ^ den := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hratio den
      have hpos : 0 < (2 * e0 + 1) ^ den := pow_pos (by omega) den
      apply Nat.le_of_mul_le_mul_left _ hpos
      calc (2 * e0 + 1) ^ den * ((2 * (e + 1) + 1) ^ den * p ^ (num * e0))
        _ = ((2 * (e + 1) + 1) ^ den * (2 * e0 + 1) ^ den) * p ^ (num * e0) := by ring
        _ ≤ ((2 * e0 + 3) ^ den * (2 * e + 1) ^ den) * p ^ (num * e0) :=
            Nat.mul_le_mul_right _ hpow
        _ = (2 * e0 + 3) ^ den * ((2 * e + 1) ^ den * p ^ (num * e0)) := by ring
        _ ≤ (p ^ num * (2 * e0 + 1) ^ den) * ((2 * e0 + 1) ^ den * p ^ (num * e)) :=
            Nat.mul_le_mul hstep ih'
        _ = (2 * e0 + 1) ^ den * ((2 * e0 + 1) ^ den * (p ^ num * p ^ (num * e))) := by ring
        _ = (2 * e0 + 1) ^ den * ((2 * e0 + 1) ^ den * p ^ (num * (e + 1))) := by
            rw [← pow_add, Nat.mul_succ, add_comm num (num * e)]
    · have heq : e0 = e + 1 := by omega
      subst heq; exact le_rfl

private lemma prime_factor_bound (num den p e0 C D : ℕ) (hp : 0 < p)
    (hstep : (2 * e0 + 3) ^ den ≤ p ^ num * (2 * e0 + 1) ^ den)
    (hsmall : ∀ e ≤ e0, D * (2 * e + 1) ^ den ≤ C * p ^ (num * e)) :
    ∀ e : ℕ, D * (2 * e + 1) ^ den ≤ C * p ^ (num * e) := by
  intro e
  by_cases hle : e ≤ e0
  · exact hsmall e hle
  · have hge : e0 ≤ e := by omega
    have h0 := hsmall e0 le_rfl
    have h1 := prime_ratio_step num den p e0 hstep e hge
    have hpos : 0 < (2 * e0 + 1) ^ den * p ^ (num * e0) :=
      Nat.mul_pos (pow_pos (by omega) den) (pow_pos hp _)
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc (2 * e0 + 1) ^ den * p ^ (num * e0) * (D * (2 * e + 1) ^ den)
      _ = (D * (2 * e0 + 1) ^ den) * ((2 * e + 1) ^ den * p ^ (num * e0)) := by ring
      _ ≤ (C * p ^ (num * e0)) * ((2 * e0 + 1) ^ den * p ^ (num * e)) := Nat.mul_le_mul h0 h1
      _ = (2 * e0 + 1) ^ den * p ^ (num * e0) * (C * p ^ (num * e)) := by ring

private lemma card_divisors_sq_eq (m : ℕ) (hm : 0 < m) :
    (m * m).divisors.card = ∏ p ∈ m.primeFactors, (2 * m.factorization p + 1) := by
  have hm2 : m * m ≠ 0 := (Nat.mul_pos hm hm).ne'
  rw [Nat.card_divisors hm2]
  have hpf : (m * m).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_mul hm.ne' hm.ne', Finset.union_idempotent]
  rw [hpf]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_mul hm.ne' hm.ne', Finsupp.add_apply]
  omega

private lemma ramanujan_div_bound (num den Pmin : ℕ)
    (spec : Finset ℕ) (Cf Df : ℕ → ℕ)
    (hle : ∀ p ∈ spec, Df p ≤ Cf p)
    (hspec : ∀ p ∈ spec, ∀ e : ℕ, Df p * (2 * e + 1) ^ den ≤ Cf p * p ^ (num * e))
    (htail : ∀ p : ℕ, p.Prime → Pmin ≤ p → p ∉ spec → 3 ^ den ≤ p ^ num)
    (m : ℕ) (hm : 0 < m) (hmin : ∀ p ∈ m.primeFactors, Pmin ≤ p) :
    (∏ p ∈ spec, Df p) * (m * m).divisors.card ^ den ≤ (∏ p ∈ spec, Cf p) * m ^ num := by
  classical
  rw [card_divisors_sq_eq m hm, ← Finset.prod_pow]
  have hm_eq : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
    (Nat.prod_factorization_pow_eq_self hm.ne').symm
  have hm_pow : m ^ num = ∏ p ∈ m.primeFactors, p ^ (num * m.factorization p) := by
    conv_lhs => rw [hm_eq]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hm_pow]
  let S := m.primeFactors ∪ spec
  have h1 : ∏ p ∈ spec, Df p = ∏ p ∈ S, (if p ∈ spec then Df p else 1) := by
    rw [← Finset.prod_filter]; congr 1; ext p; simp [S]
  have h2 : ∏ p ∈ spec, Cf p = ∏ p ∈ S, (if p ∈ spec then Cf p else 1) := by
    rw [← Finset.prod_filter]; congr 1; ext p; simp [S]
  have h3 : ∏ p ∈ m.primeFactors, (2 * m.factorization p + 1) ^ den =
      ∏ p ∈ S, (if p ∈ m.primeFactors then (2 * m.factorization p + 1) ^ den else 1) := by
    rw [← Finset.prod_filter]; congr 1; ext p; simp only [S, Finset.mem_filter, Finset.mem_union]; tauto
  have h4 : ∏ p ∈ m.primeFactors, p ^ (num * m.factorization p) =
      ∏ p ∈ S, (if p ∈ m.primeFactors then p ^ (num * m.factorization p) else 1) := by
    rw [← Finset.prod_filter]; congr 1; ext p; simp only [S, Finset.mem_filter, Finset.mem_union]; tauto
  rw [h1, h2, h3, h4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun p _ => ?_
  by_cases hps : p ∈ spec
  · by_cases hpm : p ∈ m.primeFactors
    · simp only [hps, hpm, ↓reduceIte]
      exact hspec p hps (m.factorization p)
    · simp only [hps, hpm, ↓reduceIte, mul_one]
      exact hle p hps
  · by_cases hpm : p ∈ m.primeFactors
    · simp only [hps, hpm, ↓reduceIte, one_mul]
      have hpr := Nat.prime_of_mem_primeFactors hpm
      exact pow_two_mul_add_one_le num den p (htail p hpr (hmin p hpm) hps) (m.factorization p)
    · simp [hps, hpm]

private def checkSingleP (num den p e0 Cp Dp : ℕ) : Bool :=
  decide (0 < p ∧ Dp ≤ Cp ∧ (2 * e0 + 3) ^ den ≤ p ^ num * (2 * e0 + 1) ^ den) &&
  (List.range (e0 + 1)).all (fun e => decide (Dp * (2 * e + 1) ^ den ≤ Cp * p ^ (num * e)))

private lemma checkSingleP_sound (num den p e0 Cp Dp : ℕ)
    (h : checkSingleP num den p e0 Cp Dp = true) :
    Dp ≤ Cp ∧ ∀ e : ℕ, Dp * (2 * e + 1) ^ den ≤ Cp * p ^ (num * e) := by
  simp only [checkSingleP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.2.1, prime_factor_bound num den p e0 Cp Dp h.1.1 h.1.2.2 fun e he => ?_⟩
  exact h.2 e (List.mem_range.mpr (Nat.lt_succ_of_le he))

private def checkRamSpec (num den Pmin Pmax Crest Drest : ℕ)
    (specL : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  specL.all (fun x => checkSingleP num den x.1 x.2.1 x.2.2.1 x.2.2.2) &&
  decide (specL.map (·.1)).Nodup &&
  (List.range (Pmax + 1)).all (fun p =>
    decide (¬ (p.Prime ∧ Pmin ≤ p ∧ p ^ num < 3 ^ den) ∨ p ∈ specL.map (·.1))) &&
  decide (3 ^ den ≤ (Pmax + 1) ^ num) &&
  decide ((specL.map (·.2.2.1)).prod = Crest ∧ (specL.map (·.2.2.2)).prod = Drest)

private def lookupC (specL : List (ℕ × ℕ × ℕ × ℕ)) (p : ℕ) : ℕ :=
  match specL.find? (fun x => x.1 == p) with
  | some x => x.2.2.1
  | none => 1

private def lookupD (specL : List (ℕ × ℕ × ℕ × ℕ)) (p : ℕ) : ℕ :=
  match specL.find? (fun x => x.1 == p) with
  | some x => x.2.2.2
  | none => 1

private lemma find_of_mem_nodup {L : List (ℕ × ℕ × ℕ × ℕ)} (hn : (L.map (·.1)).Nodup)
    {x : ℕ × ℕ × ℕ × ℕ} (hx : x ∈ L) : L.find? (fun y => y.1 == x.1) = some x := by
  induction L with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp [List.find?]
    · have hne : a.1 ≠ x.1 := fun h => hn.1 (h ▸ List.mem_map.mpr ⟨x, hmem, rfl⟩)
      have hbeq : (a.1 == x.1) = false := beq_false_of_ne hne
      simp only [List.find?, hbeq]
      exact ih hn.2 hmem

private lemma prod_lookup_eq (specL : List (ℕ × ℕ × ℕ × ℕ)) (hn : (specL.map (·.1)).Nodup) :
    (∏ p ∈ (specL.map (·.1)).toFinset, lookupC specL p) = (specL.map (·.2.2.1)).prod ∧
    (∏ p ∈ (specL.map (·.1)).toFinset, lookupD specL p) = (specL.map (·.2.2.2)).prod := by
  have hgen : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)), (L.map (·.1)).Nodup →
      (∀ x ∈ L, x ∈ specL) →
      (∏ p ∈ (L.map (·.1)).toFinset, lookupC specL p) = (L.map (·.2.2.1)).prod ∧
      (∏ p ∈ (L.map (·.1)).toFinset, lookupD specL p) = (L.map (·.2.2.2)).prod := by
    intro L hLn hsub
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.nodup_cons] at hLn
      have hnot : a.1 ∉ (as.map (·.1)).toFinset := by simpa using hLn.1
      have hfind := find_of_mem_nodup hn (hsub a List.mem_cons_self)
      have ⟨ih1, ih2⟩ := ih hLn.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.toFinset_cons, Finset.prod_insert hnot, List.prod_cons]
      exact ⟨by rw [lookupC, hfind, ih1], by rw [lookupD, hfind, ih2]⟩
  exact hgen specL hn (fun _ h => h)

private lemma ramanujan_list_bound (num den Pmin Pmax Crest Drest : ℕ)
    (specL : List (ℕ × ℕ × ℕ × ℕ))
    (hchk : checkRamSpec num den Pmin Pmax Crest Drest specL = true)
    (m : ℕ) (hm : 0 < m) (hmin : ∀ p ∈ m.primeFactors, Pmin ≤ p) :
    Drest * (m * m).divisors.card ^ den ≤ Crest * m ^ num := by
  simp only [checkRamSpec, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨hall, hnodup⟩, hrange⟩, hbig⟩, hCrest, hDrest⟩ := hchk
  have ⟨hCeq, hDeq⟩ := prod_lookup_eq specL hnodup
  rw [← hCrest, ← hDrest, ← hCeq, ← hDeq]
  apply ramanujan_div_bound num den Pmin (specL.map (·.1)).toFinset (lookupC specL) (lookupD specL)
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have hfind := find_of_mem_nodup hnodup hx
    rw [lookupC, lookupD, hfind]
    exact (checkSingleP_sound num den x.1 x.2.1 x.2.2.1 x.2.2.2 (hall x hx)).1
  · intro p hp e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have hfind := find_of_mem_nodup hnodup hx
    rw [lookupC, lookupD, hfind]
    exact (checkSingleP_sound num den x.1 x.2.1 x.2.2.1 x.2.2.2 (hall x hx)).2 e
  · intro p hpr hpmin hpnot
    by_cases hle : p ≤ Pmax
    · have h1 := hrange p (List.mem_range.mpr (Nat.lt_succ_of_le hle))
      rcases h1 with hneg | hmem
      · by_contra hlt
        exact hneg ⟨hpr, hpmin, Nat.lt_of_not_ge hlt⟩
      · exact False.elim (hpnot (List.mem_toFinset.mpr hmem))
    · exact hbig.trans (Nat.pow_le_pow_left (by omega) num)
  · exact hm
  · exact hmin

/-! ### Part 2B: Multi-prime convex geometric bound -/

private lemma filter_take_drop_of_pairwise {u k : ℕ} :
    ∀ (xs : List ℕ), xs.Pairwise (· < ·) →
      ∃ i ≤ xs.length,
        xs.filter (fun d => decide (d * u ≤ k)) = xs.take i ∧
        xs.filter (fun d => decide (¬ d * u ≤ k)) = xs.drop i
  | [], _ => ⟨0, le_rfl, rfl, rfl⟩
  | x :: xs, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    by_cases hx : x * u ≤ k
    · obtain ⟨i, hi, h1, h2⟩ := filter_take_drop_of_pairwise (u := u) (k := k) xs htail
      refine ⟨i + 1, Nat.succ_le_succ hi, ?_, ?_⟩
      · simp only [List.filter_cons, decide_eq_true_eq, hx, ↓reduceIte, List.take_succ_cons]
        rw [h1]
      · simp only [List.filter_cons, decide_eq_true_eq, hx, not_true_eq_false, ↓reduceIte,
          List.drop_succ_cons]
        exact h2
    · have hall : ∀ y ∈ xs, ¬ y * u ≤ k := by
        intro y hy hle
        have hxy : x < y := hhead y hy
        have hmul : x * u ≤ y * u := Nat.mul_le_mul_right u hxy.le
        omega
      refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · simp only [List.filter_cons, decide_eq_true_eq, hx, ↓reduceIte, List.take_zero]
        exact List.filter_eq_nil_iff.mpr fun y hy => by simpa using hall y hy
      · simp only [List.filter_cons, decide_eq_true_eq, hx, not_false_eq_true, ↓reduceIte,
          List.drop_zero, List.cons.injEq, true_and]
        exact List.filter_eq_self.mpr fun y hy => by simpa using hall y hy

private lemma convex_quad_step (M2 u v k P Q da db Cnum Cden : ℕ)
    (hM2 : 0 < M2) (hu : 0 < u) (hrel : M2 * (u * v) = k * k)
    (hlt : da < db) (hlo : da * u ≤ k) (hhi : k < db * u)
    (hA : Cden * (P * M2 + Q * (da * da)) ≤ Cnum * M2 * da)
    (hB : Cden * (P * M2 + Q * (db * db)) ≤ Cnum * M2 * db) :
    Cden * (P * u + Q * v) ≤ Cnum * k := by
  set X := db * u - k
  set Y := k - da * u
  have hXY : X + Y = (db - da) * u := by
    dsimp only [X, Y]; zify [hlo, hhi.le, hlt.le]; ring
  have hdaX : da * X + db * Y = (db - da) * k := by
    dsimp only [X, Y]; zify [hlo, hhi.le, hlt.le]; ring
  have hsq : (db - da) * (k * k) ≤ u * (da * da * X + db * db * Y) := by
    dsimp only [X, Y]
    zify [hlo, hhi.le, hlt.le]
    have h1 : (0 : ℤ) ≤ (db : ℤ) - (da : ℤ) := by
      have : (da : ℤ) < (db : ℤ) := by exact_mod_cast hlt
      linarith
    have h2 : (0 : ℤ) ≤ (k : ℤ) - (da : ℤ) * (u : ℤ) := by
      have : (da : ℤ) * (u : ℤ) ≤ (k : ℤ) := by exact_mod_cast hlo
      linarith
    have h3 : (0 : ℤ) ≤ (db : ℤ) * (u : ℤ) - (k : ℤ) := by
      have : (k : ℤ) < (db : ℤ) * (u : ℤ) := by exact_mod_cast hhi
      linarith
    have hprod : (0 : ℤ) ≤ ((db : ℤ) - (da : ℤ)) * ((k : ℤ) - (da : ℤ) * (u : ℤ)) *
        ((db : ℤ) * (u : ℤ) - (k : ℤ)) := mul_nonneg (mul_nonneg h1 h2) h3
    linarith only [hprod]
  have hpos : 0 < (db - da) * M2 * u := Nat.mul_pos (Nat.mul_pos (by omega) hM2) hu
  apply Nat.le_of_mul_le_mul_left _ hpos
  have hstep1 : (db - da) * M2 * u * (Cden * (P * u + Q * v)) ≤
      u * (Cden * (P * M2 + Q * (da * da)) * X + Cden * (P * M2 + Q * (db * db)) * Y) := by
    have hlhs : (db - da) * M2 * u * (Cden * (P * u + Q * v)) =
        Cden * P * M2 * u * ((db - da) * u) + Cden * Q * ((db - da) * (M2 * (u * v))) := by ring
    rw [hlhs, ← hXY, hrel]
    have hrhs : u * (Cden * (P * M2 + Q * (da * da)) * X + Cden * (P * M2 + Q * (db * db)) * Y) =
        Cden * P * M2 * u * (X + Y) + Cden * Q * (u * (da * da * X + db * db * Y)) := by ring
    rw [hrhs]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left (Cden * Q) hsq) _
  have hstep2 : u * (Cden * (P * M2 + Q * (da * da)) * X + Cden * (P * M2 + Q * (db * db)) * Y) ≤
      (db - da) * M2 * u * (Cnum * k) := by
    calc u * (Cden * (P * M2 + Q * (da * da)) * X + Cden * (P * M2 + Q * (db * db)) * Y)
      _ ≤ u * ((Cnum * M2 * da) * X + (Cnum * M2 * db) * Y) :=
          Nat.mul_le_mul_left u (Nat.add_le_add (Nat.mul_le_mul_right X hA) (Nat.mul_le_mul_right Y hB))
      _ = u * (Cnum * M2 * (da * X + db * Y)) := by ring
      _ = u * (Cnum * M2 * ((db - da) * k)) := by rw [hdaX]
      _ = (db - da) * M2 * u * (Cnum * k) := by ring
  exact hstep1.trans hstep2

private def checkSweep (M2 Cnum Cden : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | P, _Q, [d] =>
    let P' := P + d
    decide (Cden * P' ≤ Cnum * d)
  | P, Q, da :: db :: rest =>
    let P' := P + da
    let Q' := Q - M2 / da
    decide (Cden * (P' * M2 + Q' * (da * da)) ≤ Cnum * M2 * da) &&
    decide (Cden * (P' * M2 + Q' * (db * db)) ≤ Cnum * M2 * db) &&
    checkSweep M2 Cnum Cden P' Q' (db :: rest)

private def checkDivList (M2 Cnum Cden : ℕ) (ds : List ℕ) : Bool :=
  match ds with
  | [] => false
  | d0 :: _ =>
    let Q0 := (ds.map (fun d => M2 / d)).sum
    decide (Cden * (Q0 * d0) ≤ Cnum * M2) && checkSweep M2 Cnum Cden 0 Q0 ds

private lemma checkSweep_sound (M2 Cnum Cden : ℕ) :
    ∀ (xs : List ℕ) (P Q : ℕ),
      Q = (xs.map (fun d => M2 / d)).sum →
      checkSweep M2 Cnum Cden P Q xs = true →
      (∀ i : ℕ, 1 ≤ i → i < xs.length →
        let P' := P + (xs.take i).sum
        let Q' := ((xs.drop i).map (fun d => M2 / d)).sum
        let da := xs[i - 1]!
        let db := xs[i]!
        Cden * (P' * M2 + Q' * (da * da)) ≤ Cnum * M2 * da ∧
        Cden * (P' * M2 + Q' * (db * db)) ≤ Cnum * M2 * db) ∧
      (xs ≠ [] → Cden * (P + xs.sum) ≤ Cnum * xs[xs.length - 1]!)
  | [], _, _, _, _ => ⟨fun _ h1 h2 => by simp at h2, fun h => absurd rfl h⟩
  | [d], P, _Q, _, hchk => by
    constructor
    · intro i h1 h2; simp at h2; omega
    · intro _
      simp only [checkSweep, decide_eq_true_eq] at hchk
      simpa using hchk
  | da :: db :: rest, P, Q, hQ, hchk => by
    simp only [checkSweep, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hA, hB⟩, hrec⟩ := hchk
    have hQ' : Q - M2 / da = ((db :: rest).map (fun d => M2 / d)).sum := by
      rw [hQ, List.map_cons, List.sum_cons]; omega
    obtain ⟨hmid, hend⟩ := checkSweep_sound M2 Cnum Cden (db :: rest) (P + da) (Q - M2 / da) hQ' hrec
    constructor
    · intro i h1 h2
      rcases i with _ | i
      · omega
      · rcases i with _ | j
        · simpa [hQ'] using And.intro hA hB
        · have hj1 : 1 ≤ j + 1 := by omega
          have hj2 : j + 1 < (db :: rest).length := by simp at h2 ⊢; omega
          have h := hmid (j + 1) hj1 hj2
          simpa [Nat.add_assoc] using h
    · intro _
      have h := hend (List.cons_ne_nil _ _)
      simpa [Nat.add_assoc] using h

private lemma checkDivList_bound (M2 Cnum Cden : ℕ) (ds : List ℕ)
    (hpw : ds.Pairwise (· < ·)) (hpos_ds : ∀ d ∈ ds, 0 < d)
    (hM2 : 0 < M2) (hchk : checkDivList M2 Cnum Cden ds = true)
    (u v k : ℕ) (hu : 0 < u) (hrel : M2 * (u * v) = k * k) :
    Cden * (ds.map (fun d => min (d * u) ((M2 / d) * v))).sum ≤ Cnum * k := by
  cases ds with
  | nil => simp [checkDivList] at hchk
  | cons d0 rest =>
    simp only [checkDivList, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨h0, hsweep⟩ := hchk
    obtain ⟨hmid, hend⟩ := checkSweep_sound M2 Cnum Cden (d0 :: rest) 0 _ rfl hsweep
    obtain ⟨i, hi_le, htake, hdrop⟩ := filter_take_drop_of_pairwise (u := u) (k := k) (d0 :: rest) hpw
    set xs := d0 :: rest
    have hsplit_sum :
        (xs.map (fun d => min (d * u) ((M2 / d) * v))).sum ≤
          (xs.take i).sum * u + ((xs.drop i).map (fun d => M2 / d)).sum * v := by
      have hcat : xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
      conv_lhs => rw [hcat, List.map_append, List.sum_append]
      refine Nat.add_le_add ?_ ?_
      · have h1 : ((xs.take i).map (fun d => min (d * u) ((M2 / d) * v))).sum ≤
            ((xs.take i).map (fun d => d * u)).sum := by
          clear htake hdrop h0 hsweep hmid hend hcat
          induction (xs.take i) with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (min_le_left _ _) ih
        have h2 : ((xs.take i).map (fun d => d * u)).sum = (xs.take i).sum * u := by
          clear htake hdrop h0 hsweep hmid hend hcat h1
          induction (xs.take i) with
          | nil => simp
          | cons a as ih => simp [List.map_cons, List.sum_cons, ih, Nat.add_mul]
        exact h1.trans h2.le
      · have h1 : ((xs.drop i).map (fun d => min (d * u) ((M2 / d) * v))).sum ≤
            ((xs.drop i).map (fun d => (M2 / d) * v)).sum := by
          clear htake hdrop h0 hsweep hmid hend hcat
          induction (xs.drop i) with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (min_le_right _ _) ih
        have h2 : ((xs.drop i).map (fun d => (M2 / d) * v)).sum =
            ((xs.drop i).map (fun d => M2 / d)).sum * v := by
          clear htake hdrop h0 hsweep hmid hend hcat h1
          induction (xs.drop i) with
          | nil => simp
          | cons a as ih => simp [List.map_cons, List.sum_cons, ih, Nat.add_mul]
        exact h1.trans h2.le
    refine (Nat.mul_le_mul_left Cden hsplit_sum).trans ?_
    by_cases hi0 : i = 0
    · subst hi0
      simp only [List.take_zero, List.sum_nil, zero_mul, zero_add, List.drop_zero]
      have hd0_gt : k < d0 * u := by
        have hmem : d0 ∈ xs.filter (fun d => decide (¬ d * u ≤ k)) := by
          rw [hdrop]; exact List.mem_cons_self
        have := (List.mem_filter.mp hmem).2
        simp only [decide_eq_true_eq] at this
        omega
      have hv_bound : M2 * v ≤ d0 * k := by
        have h1 : u * (M2 * v) = k * k := by rw [← hrel]; ring
        have h2 : k * k ≤ k * (d0 * u) := Nat.mul_le_mul_left k hd0_gt.le
        have h3 : u * (M2 * v) ≤ u * (d0 * k) := by
          calc u * (M2 * v) = k * k := h1
            _ ≤ k * (d0 * u) := h2
            _ = u * (d0 * k) := by ring
        exact Nat.le_of_mul_le_mul_left h3 hu
      apply Nat.le_of_mul_le_mul_left _ hM2
      calc M2 * (Cden * ((xs.map (fun d => M2 / d)).sum * v))
        _ = Cden * (xs.map (fun d => M2 / d)).sum * (M2 * v) := by ring
        _ ≤ Cden * (xs.map (fun d => M2 / d)).sum * (d0 * k) := Nat.mul_le_mul_left _ hv_bound
        _ = Cden * ((xs.map (fun d => M2 / d)).sum * d0) * k := by ring
        _ ≤ Cnum * M2 * k := Nat.mul_le_mul_right k h0
        _ = M2 * (Cnum * k) := by ring
    · by_cases hilast : i = xs.length
      · subst hilast
        simp only [List.take_length, List.drop_length, List.map_nil, List.sum_nil, zero_mul, add_zero]
        have hlast_mem : xs[xs.length - 1]! ∈ xs := by
          have hlt : xs.length - 1 < xs.length := by simp [xs]
          rw [getElem!_pos xs (xs.length - 1) hlt]
          exact List.getElem_mem hlt
        have hlast_pos : 0 < xs[xs.length - 1]! := hpos_ds _ hlast_mem
        have hlast_le : xs[xs.length - 1]! * u ≤ k := by
          have hmem : xs[xs.length - 1]! ∈ xs.filter (fun d => decide (d * u ≤ k)) := by
            rw [htake, List.take_length]; exact hlast_mem
          exact of_decide_eq_true (List.mem_filter.mp hmem).2
        have hEnd := hend (List.cons_ne_nil _ _)
        rw [zero_add] at hEnd
        apply Nat.le_of_mul_le_mul_left _ hlast_pos
        calc xs[xs.length - 1]! * (Cden * (xs.sum * u))
          _ = (Cden * xs.sum) * (xs[xs.length - 1]! * u) := by ring
          _ ≤ (Cnum * xs[xs.length - 1]!) * k := Nat.mul_le_mul hEnd hlast_le
          _ = xs[xs.length - 1]! * (Cnum * k) := by ring
      · have hi1 : 1 ≤ i := by omega
        have hi2 : i < xs.length := by omega
        obtain ⟨hA, hB⟩ := hmid i hi1 hi2
        rw [zero_add] at hA hB
        have hlt_da : i - 1 < xs.length := by omega
        have hda_eq : xs[i - 1]! = xs[i - 1] := getElem!_pos xs (i - 1) hlt_da
        have hdb_eq : xs[i]! = xs[i] := getElem!_pos xs i hi2
        have hlt : xs[i - 1]! < xs[i]! := by
          rw [hda_eq, hdb_eq]
          exact List.pairwise_iff_getElem.mp hpw (i - 1) i hlt_da hi2 (by omega)
        have hda_mem : xs[i - 1]! ∈ xs.take i := by
          rw [hda_eq]
          have h1 : i - 1 < (xs.take i).length := by rw [List.length_take]; omega
          have h2 : (xs.take i)[i - 1] = xs[i - 1] := List.getElem_take
          rw [← h2]
          exact List.getElem_mem h1
        have hdb_mem : xs[i]! ∈ xs.drop i := by
          rw [hdb_eq]
          have h1 : 0 < (xs.drop i).length := by rw [List.length_drop]; omega
          have h2 : (xs.drop i)[0] = xs[i] := by simp [List.getElem_drop]
          rw [← h2]
          exact List.getElem_mem h1
        have hlo : xs[i - 1]! * u ≤ k := by
          have hmem : xs[i - 1]! ∈ xs.filter (fun d => decide (d * u ≤ k)) := htake ▸ hda_mem
          exact of_decide_eq_true (List.mem_filter.mp hmem).2
        have hhi : k < xs[i]! * u := by
          have hmem : xs[i]! ∈ xs.filter (fun d => decide (¬ d * u ≤ k)) := hdrop ▸ hdb_mem
          have := of_decide_eq_true (List.mem_filter.mp hmem).2
          omega
        exact convex_quad_step M2 u v k (xs.take i).sum ((xs.drop i).map (fun d => M2 / d)).sum
          xs[i - 1]! xs[i]! Cnum Cden hM2 hu hrel hlt hlo hhi hA hB

private theorem multi_prime_geom_bound (k M Cnum Cden : ℕ) (ds : List ℕ)
    (hk : 0 < k) (hM : 0 < M) (hMdvd : M ∣ k) (hcop : Nat.Coprime M (k / M))
    (hpw : ds.Pairwise (· < ·)) (hsub : ∀ d ∈ ds, d ∣ M * M)
    (hlen : ds.length = (M * M).divisors.card)
    (hchk : checkDivList (M * M) Cnum Cden ds = true) :
    Cden * (∑ d ∈ (k * k).divisors, min d (k * k / d)) ≤
      Cnum * k * ((k / M) * (k / M)).divisors.card := by
  set m := k / M
  have hkm : M * m = k := Nat.mul_div_cancel' hMdvd
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hkm.symm ▸ hk)
  have hM2_pos : 0 < M * M := Nat.mul_pos hM hM
  have hm2_pos : 0 < m * m := Nat.mul_pos hm_pos hm_pos
  have hk2_eq : k * k = (M * M) * (m * m) := by
    calc k * k = (M * m) * (M * m) := by rw [hkm]
      _ = (M * M) * (m * m) := by ring
  have hcop2 : Nat.Coprime (M * M) (m * m) := (hcop.mul_left hcop).mul_right (hcop.mul_left hcop)
  have hnodup : ds.Nodup := hpw.imp ne_of_lt
  have htoFinset : ds.toFinset = (M * M).divisors := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨hsub d (List.mem_toFinset.mp hd), hM2_pos.ne'⟩
    · rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hpos_ds : ∀ d ∈ ds, 0 < d := fun d hd => Nat.pos_of_dvd_of_pos (hsub d hd) hM2_pos
  have hbij :
      ∑ d ∈ (k * k).divisors, min d (k * k / d) =
        ∑ z ∈ (M * M).divisors ×ˢ (m * m).divisors,
          min (z.1 * z.2) (k * k / (z.1 * z.2)) := by
    symm
    refine Finset.sum_bij (fun z _ => z.1 * z.2) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz
      exact Nat.mem_divisors.mpr ⟨hk2_eq.symm ▸ Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors h1)
        (Nat.dvd_of_mem_divisors h2), (Nat.mul_pos hk hk).ne'⟩
    · intro z1 hz1 z2 hz2 heq
      obtain ⟨ha1, hu1⟩ := Finset.mem_product.mp hz1
      obtain ⟨ha2, hu2⟩ := Finset.mem_product.mp hz2
      have g1 : (z1.1 * z1.2).gcd (M * M) = z1.1 :=
        ((hcop2.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hu1)).gcd_mul_right_cancel z1.1).trans
          (Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha1))
      have g2 : (z2.1 * z2.2).gcd (M * M) = z2.1 :=
        ((hcop2.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hu2)).gcd_mul_right_cancel z2.1).trans
          (Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha2))
      have h1 : z1.1 = z2.1 := g1.symm.trans ((congrArg (fun n => n.gcd (M * M)) heq).trans g2)
      have h2 : z1.2 = z2.2 :=
        Nat.mul_left_cancel (Nat.pos_of_mem_divisors ha2) (by rw [h1] at heq; exact heq)
      exact Prod.ext h1 h2
    · intro d hd
      have hd_dvd : d ∣ (M * M) * (m * m) := hk2_eq ▸ Nat.dvd_of_mem_divisors hd
      let a := d.gcd (M * M)
      let u := d / a
      have ha_dvd_d : a ∣ d := Nat.gcd_dvd_left d (M * M)
      have ha_dvd_M2 : a ∣ M * M := Nat.gcd_dvd_right d (M * M)
      have hd_eq : a * u = d := Nat.mul_div_cancel' ha_dvd_d
      have hu_cop : Nat.Coprime u (M * M / a) := by
        have hpos_a : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd_M2 hM2_pos
        exact Nat.coprime_div_gcd_div_gcd hpos_a
      have hu_dvd : u ∣ m * m := by
        have h1 : a * u ∣ a * ((M * M / a) * (m * m)) := by
          rw [← mul_assoc, Nat.mul_div_cancel' ha_dvd_M2, hd_eq]; exact hd_dvd
        have h2 : u ∣ (M * M / a) * (m * m) :=
          (Nat.mul_dvd_mul_iff_left (Nat.pos_of_dvd_of_pos ha_dvd_M2 hM2_pos)).mp h1
        exact hu_cop.dvd_of_dvd_mul_left h2
      exact ⟨(a, u), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha_dvd_M2, hM2_pos.ne'⟩,
        Nat.mem_divisors.mpr ⟨hu_dvd, hm2_pos.ne'⟩⟩, hd_eq⟩
    · intro _ _; rfl
  rw [hbij, Finset.sum_product_right, Finset.mul_sum]
  calc ∑ u ∈ (m * m).divisors, Cden * ∑ d ∈ (M * M).divisors, min (d * u) (k * k / (d * u))
    _ ≤ ∑ _u ∈ (m * m).divisors, (Cnum * k) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu
        have hu_dvd : u ∣ m * m := Nat.dvd_of_mem_divisors hu
        set v := m * m / u
        have huv : u * v = m * m := Nat.mul_div_cancel' hu_dvd
        have hcongr : ∑ d ∈ (M * M).divisors, min (d * u) (k * k / (d * u)) =
            ∑ d ∈ (M * M).divisors, min (d * u) ((M * M / d) * v) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hd_dvd : d ∣ M * M := Nat.dvd_of_mem_divisors hd
          have hmul : (d * u) * ((M * M / d) * v) = k * k := by
            calc (d * u) * ((M * M / d) * v)
              _ = (d * (M * M / d)) * (u * v) := by ring
              _ = (M * M) * (m * m) := by rw [Nat.mul_div_cancel' hd_dvd, huv]
              _ = k * k := hk2_eq.symm
          rw [← hmul, Nat.mul_div_cancel_left _ (Nat.mul_pos hd_pos hu_pos)]
        rw [hcongr, ← htoFinset, List.sum_toFinset _ hnodup]
        exact checkDivList_bound (M * M) Cnum Cden ds hpw hpos_ds hM2_pos hchk u v k hu_pos
          (by rw [huv, hk2_eq])
    _ = (Cnum * k) * (m * m).divisors.card := by simp [Nat.mul_comm]
private structure StepRec where
  delta : List (ℕ × ℕ × ℕ)
  head : List (ℕ × ℕ × ℕ)
  powTab : List ℕ
  lo : ℕ
  hi : ℕ
  v : ℕ
  c : ℕ
  q : ℕ
  isFix : Bool
  ubId : ℕ
  winLo : ℕ
  winLen : ℕ
  deriving Inhabited

private def allPrimesList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571]

private lemma allPrimes_ok : allPrimesList.all (fun p => decide p.Prime) = true := by
  decide +kernel

private def validSpecFast (L : List (ℕ × ℕ × ℕ)) : Bool :=
  L.all (fun x => decide (x.1 ∈ allPrimesList)) && decide (L.map (·.1)).Nodup

private lemma validSpec_of_all_nodup :
    ∀ L : List (ℕ × ℕ × ℕ), (∀ x ∈ L, x.1.Prime) → (L.map (·.1)).Nodup → validSpec L
  | [], _, _ => trivial
  | (p, f, w) :: rest, hpr, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine ⟨hpr (p, f, w) List.mem_cons_self, ?_,
      validSpec_of_all_nodup rest (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hnd.2⟩
    intro x hx heq
    exact hnd.1 (heq ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)

private lemma validSpecFast_sound (L : List (ℕ × ℕ × ℕ)) (h : validSpecFast L = true) :
    validSpec L := by
  simp only [validSpecFast, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hallP : ∀ p ∈ allPrimesList, p.Prime := by
    have h0 := List.all_eq_true.mp allPrimes_ok
    intro p hp; exact of_decide_eq_true (h0 p hp)
  exact validSpec_of_all_nodup L (fun x hx => hallP x.1 (h.1 x hx)) h.2

private def ub14_Bnum : Nat := 1933269
private def ub14_Bden : Nat := 1000
private def ub14_Crest : Nat := 14080249715586984007400092421732900625
private def ub14_Drest : Nat := 750783779046157011843119729297
private def ub14_Ctot : Nat := 27220910287403132985002369276071143058393125
private def ub14_Dtot : Nat := 750783779046157011843119729297000
private def ub14_Pmax : Nat := 83
private def ub14_ram : List (Nat × Nat × Nat × Nat) := [(7, 2, 625, 49), (11, 1, 81, 11), (13, 1, 81, 13), (17, 1, 81, 17), (19, 1, 81, 19), (23, 1, 81, 23), (29, 1, 81, 29), (31, 1, 81, 31), (37, 1, 81, 37), (41, 1, 81, 41), (43, 1, 81, 43), (47, 1, 81, 47), (53, 1, 81, 53), (59, 1, 81, 59), (61, 1, 81, 61), (67, 1, 81, 67), (71, 1, 81, 71), (73, 1, 81, 73), (79, 1, 81, 79)]
private def box14Cnum : Nat → Nat → Nat → Nat
  | 2, 1, 1 => 18454
  | 2, 2, 1 => 24287
  | 2, 2, 2 => 36318
  | 2, 3, 2 => 47798
  | 3, 1, 1 => 21946
  | 3, 2, 1 => 28883
  | 3, 2, 2 => 43190
  | 3, 3, 1 => 38012
  | 3, 3, 2 => 56842
  | 4, 1, 1 => 26099
  | 4, 1, 2 => 39027
  | 4, 2, 1 => 34348
  | 4, 2, 2 => 51362
  | 4, 3, 1 => 45205
  | 4, 3, 2 => 67597
  | 4, 4, 2 => 88962
  | 5, 2, 1 => 40847
  | 5, 2, 2 => 61081
  | 5, 3, 1 => 53758
  | 5, 3, 2 => 80387
  | 5, 4, 2 => 105795
  | 6, 2, 2 => 72637
  | 6, 3, 2 => 95596
  | 6, 4, 2 => 125812
  | _, _, _ => 0
private def ep1_base : List (Nat × Nat × Nat) := [(109, 1, 108), (107, 1, 108), (103, 1, 107), (101, 1, 107), (97, 1, 106), (89, 1, 104), (83, 1, 102), (79, 1, 101), (73, 1, 99), (71, 1, 98), (67, 1, 97), (61, 1, 95), (59, 1, 94), (53, 1, 92), (47, 1, 89), (43, 1, 87), (41, 1, 86), (37, 1, 83), (31, 1, 79), (29, 1, 78), (23, 1, 72), (19, 1, 68), (17, 1, 65), (13, 2, 59), (11, 2, 55)]
private def ep1_steps : List StepRec := [
  ⟨[], [(2, 7, 16), (3, 4, 25), (5, 3, 37), (7, 3, 45)], [3573, 3731, 3896, 4069, 4249, 4437, 4634, 4839, 5053, 5277, 5511, 5755, 6009, 6276, 6553, 6844], 309485009821345068724781056, 430861692660145621315134026, 290992190446336638508742498, 994034405, 1, true, 0, 955, 901⟩,
  ⟨[], [(2, 8, 16), (3, 4, 25), (5, 3, 37), (7, 3, 45)], [3573, 3731, 3896, 4069, 4249, 4437, 4634, 4839, 5053, 5277, 5511, 5755, 6009, 6276, 6553, 6844], 430861692660145621315134026, 623271861254986567660188981, 411525102273863852892041364, 1090150167, 1, true, 0, 963, 901⟩,
  ⟨[], [(2, 9, 16), (3, 4, 25), (5, 3, 37), (7, 3, 45)], [3573, 3731, 3896, 4069, 4249, 4437, 4634, 4839, 5053, 5277, 5511, 5755, 6009, 6276, 6553, 6844], 623271861254986567660188981, 892476856814633129728577223, 581984380892673277017484996, 1192521414, 1, true, 0, 971, 901⟩,
  ⟨[(113, 1, 109)], [(2, 6, 16), (3, 4, 25), (5, 3, 37), (7, 2, 45)], [3586, 3745, 3910, 4084, 4264, 4453, 4650, 4856, 5071, 5296, 5530, 5775, 6031, 6298, 6577, 6868], 892476856814633129728577223, 1222535813719987159070632337, 826716370597107111956440085, 1290126640, 1, true, 0, 979, 901⟩,
  ⟨[], [(2, 7, 16), (3, 4, 25), (5, 3, 37), (7, 2, 45)], [3586, 3745, 3910, 4084, 4264, 4453, 4650, 4856, 5071, 5296, 5530, 5775, 6031, 6298, 6577, 6868], 1222535813719987159070632337, 1791499411087080170675161396, 1169153503534290700328532580, 1419453313, 1, true, 0, 987, 901⟩,
  ⟨[], [(2, 7, 16), (3, 3, 25), (5, 3, 37), (7, 3, 45)], [3573, 3731, 3896, 4069, 4249, 4437, 4634, 4839, 5053, 5277, 5511, 5755, 6009, 6276, 6553, 6844], 1791499411087080170675161396, 2648530582397456285045644080, 1785911476322902450458808699, 1565194069, 1, true, 0, 997, 901⟩,
  ⟨[], [(2, 8, 16), (3, 3, 25), (5, 3, 37), (7, 3, 45)], [3573, 3731, 3896, 4069, 4249, 4437, 4634, 4839, 5053, 5277, 5511, 5755, 6009, 6276, 6553, 6844], 2648530582397456285045644080, 3831705918632738247720214623, 2525660231013605266056069630, 1716583714, 1, true, 0, 1005, 901⟩,
  ⟨[], [(2, 6, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3573, 3731, 3896, 4069, 4249, 4437, 4634, 4839, 5053, 5277, 5511, 5755, 6009, 6276, 6553, 6844], 3831705918632738247720214623, 5908455017612465896313023012, 3788490346520407899084104445, 1912869880, 1, true, 0, 1014, 901⟩,
  ⟨[(127, 1, 112)], [(2, 7, 16), (3, 4, 25), (5, 2, 37), (7, 2, 45)], [3558, 3715, 3880, 4052, 4231, 4418, 4614, 4818, 5032, 5254, 5487, 5730, 5984, 6249, 6525, 6814], 5908455017612465896313023012, 8906012337162043330866695086, 5892348074969202810668037417, 2119521218, 1, true, 0, 1025, 901⟩,
  ⟨[], [(2, 8, 16), (3, 4, 25), (5, 2, 37), (7, 2, 45)], [3558, 3715, 3880, 4052, 4231, 4418, 4614, 4818, 5032, 5254, 5487, 5730, 5984, 6249, 6525, 6814], 8906012337162043330866695086, 12885097530139995334110673894, 8333038561844445239762428126, 2324549897, 1, true, 0, 1033, 901⟩,
  ⟨[], [(2, 8, 16), (3, 3, 25), (5, 2, 37), (7, 3, 45)], [3545, 3702, 3866, 4037, 4216, 4403, 4598, 4801, 5014, 5236, 5468, 5710, 5963, 6227, 6502, 6790], 12885097530139995334110673894, 19053226579189141186616221240, 12728926659546040732833717105, 2563356903, 1, true, 0, 1043, 901⟩,
  ⟨[], [(2, 8, 16), (3, 4, 25), (5, 3, 37), (7, 2, 45)], [3558, 3715, 3880, 4052, 4231, 4418, 4614, 4818, 5032, 5254, 5487, 5730, 5984, 6249, 6525, 6814], 19053226579189141186616221240, 30646871557869085359952962184, 18633240683411264868953025066, 2886778634, 1, true, 0, 1052, 899⟩,
  ⟨[], [(2, 8, 16), (3, 3, 25), (5, 3, 37), (7, 3, 45)], [3545, 3702, 3866, 4037, 4216, 4403, 4598, 4801, 5014, 5236, 5468, 5710, 5963, 6227, 6502, 6790], 30646871557869085359952962184, 45319754702330295041680783097, 28462745291354269430616240100, 3183382562, 1, true, 0, 1061, 901⟩,
  ⟨[], [(2, 6, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3545, 3702, 3866, 4037, 4216, 4403, 4598, 4801, 5014, 5236, 5468, 5710, 5963, 6227, 6502, 6790], 45319754702330295041680783097, 69890580242096193070200557520, 42694117937031404145924360150, 3547493487, 1, true, 0, 1070, 901⟩,
  ⟨[], [(2, 9, 16), (3, 4, 25), (5, 3, 37), (7, 3, 45)], [3545, 3702, 3866, 4037, 4216, 4403, 4598, 4801, 5014, 5236, 5468, 5710, 5963, 6227, 6502, 6790], 69890580242096193070200557520, 119369784250896402733881208155, 69719202642622482984955199808, 4055463971, 1, true, 0, 1082, 901⟩,
  ⟨[(131, 1, 113)], [(2, 7, 16), (3, 5, 25), (5, 2, 37), (7, 2, 45)], [3487, 3641, 3802, 3971, 4147, 4330, 4522, 4722, 4931, 5150, 5378, 5616, 5864, 6124, 6395, 6678], 119369784250896402733881208155, 188766226019940235096832521580, 116811249346033257602166960694, 4547765037, 1, true, 0, 1094, 901⟩,
  ⟨[], [(2, 6, 16), (3, 5, 25), (5, 3, 37), (7, 2, 45)], [3487, 3641, 3802, 3971, 4147, 4330, 4522, 4722, 4931, 5150, 5378, 5616, 5864, 6124, 6395, 6678], 188766226019940235096832521580, 306394497297334465487927517898, 184694802131659590133599508850, 5133188180, 1, true, 0, 1104, 901⟩,
  ⟨[], [(2, 9, 16), (3, 4, 25), (5, 3, 37), (7, 2, 45)], [3487, 3641, 3802, 3971, 4147, 4330, 4522, 4722, 4931, 5150, 5378, 5616, 5864, 6124, 6395, 6678], 306394497297334465487927517898, 523355112506228206682007058296, 301605348911245882232382168660, 5868350741, 1, true, 0, 1116, 901⟩,
  ⟨[], [(2, 9, 16), (3, 5, 25), (5, 3, 37), (7, 2, 45)], [3487, 3641, 3802, 3971, 4147, 4330, 4522, 4722, 4931, 5150, 5378, 5616, 5864, 6124, 6395, 6678], 523355112506228206682007058296, 930754264256792872928411904486, 522395788148816436298055189363, 6776816153, 1, true, 0, 1128, 901⟩,
  ⟨[], [(2, 9, 16), (3, 4, 25), (5, 3, 37), (7, 2, 45)], [3487, 3641, 3802, 3971, 4147, 4330, 4522, 4722, 4931, 5150, 5378, 5616, 5864, 6124, 6395, 6678], 930754264256792872928411904486, 1501313020386687417526787241561, 301605348911245882232382168660, 7637210447, 3, false, 0, 1117, 899⟩,
  ⟨[], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 2, 45)], [3487, 3641, 3802, 3971, 4147, 4330, 4522, 4722, 4931, 5150, 5378, 5616, 5864, 6124, 6395, 6678], 1501313020386687417526787241561, 2548833765957159186344944702618, 369389604263319180267199017700, 8717708099, 4, false, 0, 1121, 899⟩,
  ⟨[], [(2, 9, 16), (3, 4, 25), (5, 3, 37), (7, 3, 45)], [3474, 3628, 3789, 3957, 4132, 4315, 4506, 4705, 4914, 5131, 5359, 5596, 5844, 6102, 6372, 6655], 2548833765957159186344944702618, 4556418632226545584037539211168, 797972747306022083144299952949, 10080285902, 3, false, 0, 1138, 901⟩,
  ⟨[], [(2, 9, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3474, 3628, 3789, 3957, 4132, 4315, 4506, 4705, 4914, 5131, 5359, 5596, 5844, 6102, 6372, 6655], 4556418632226545584037539211168, 9026178124827950391879838662192, 1382129341389351201866016522400, 11958946420, 3, false, 0, 1152, 899⟩,
  ⟨[(137, 1, 114)], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 2, 45)], [3422, 3574, 3732, 3897, 4070, 4250, 4438, 4635, 4840, 5054, 5278, 5512, 5756, 6011, 6277, 6555], 9026178124827950391879838662192, 17344099392619045119550049363659, 4323594468041629659843930089334, 14080072258, 2, false, 0, 1177, 901⟩,
  ⟨[], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 2, 45)], [3422, 3574, 3732, 3897, 4070, 4250, 4438, 4635, 4840, 5054, 5278, 5512, 5756, 6011, 6277, 6555], 17344099392619045119550049363659, 35964724496277685774810553948530, 4323594468041629659843930089334, 16896086709, 4, false, 0, 1178, 899⟩,
  ⟨[], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3410, 3561, 3719, 3883, 4055, 4235, 4422, 4618, 4823, 5036, 5259, 5492, 5735, 5989, 6254, 6531], 35964724496277685774810553948530, 84586665778900330981178146264061, 11439155732332752794888890191056, 20923889689, 3, false, 0, 1200, 901⟩,
  ⟨[], [(2, 9, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3410, 3561, 3719, 3883, 4055, 4235, 4422, 4618, 4823, 5036, 5259, 5492, 5735, 5989, 6254, 6531], 84586665778900330981178146264061, 194443050749433028361688879698850, 16177409178762913265530078512391, 25764104486, 5, false, 0, 1208, 901⟩,
  ⟨[(139, 1, 114)], [(2, 7, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3396, 3546, 3703, 3867, 4038, 4217, 4404, 4599, 4803, 5015, 5237, 5469, 5711, 5964, 6228, 6504], 194443050749433028361688879698850, 485694857321366497847242106696190, 95364420665492478073024416766521, 32389766818, 2, false, 0, 1249, 901⟩,
  ⟨[], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3396, 3546, 3703, 3867, 4038, 4217, 4404, 4599, 4803, 5015, 5237, 5469, 5711, 5964, 6228, 6504], 485694857321366497847242106696190, 1234986021031742690560032802083780, 134865657072992521081995445336963, 40900861491, 3, false, 0, 1257, 901⟩,
  ⟨[], [(2, 9, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3396, 3546, 3703, 3867, 4038, 4217, 4404, 4599, 4803, 5015, 5237, 5469, 5711, 5964, 6228, 6504], 1234986021031742690560032802083780, 3178902419121080942568335807310398, 190728841330984956146048833533041, 51806737580, 6, false, 0, 1265, 901⟩,
  ⟨[(149, 1, 116)], [(2, 8, 16), (3, 4, 25), (5, 3, 37), (7, 3, 45)], [3324, 3471, 3625, 3785, 3953, 4128, 4311, 4502, 4701, 4909, 5126, 5353, 5591, 5838, 6097, 6366], 3178902419121080942568335807310398, 8783209306308209042348143849628942, 950460076875364717653914515730511, 66792892808, 3, false, 0, 1302, 901⟩,
  ⟨[], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3324, 3471, 3625, 3785, 3953, 4128, 4311, 4502, 4701, 4909, 5126, 5353, 5591, 5838, 6097, 6366], 8783209306308209042348143849628942, 26565900657168531590602128902263731, 1646245143713952653770535852942015, 88084213567, 5, false, 0, 1315, 901⟩,
  ⟨[(151, 1, 116)], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 2, 45)], [3309, 3456, 3609, 3768, 3935, 4110, 4292, 4482, 4680, 4887, 5104, 5330, 5566, 5812, 6069, 6338], 26565900657168531590602128902263731, 82954334846539911454973959822219781, 7645994133750857371554316544972415, 117091863152, 3, false, 0, 1350, 901⟩,
  ⟨[], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3297, 3443, 3596, 3755, 3921, 4095, 4276, 4466, 4663, 4870, 5085, 5311, 5546, 5791, 6048, 6316], 82954334846539911454973959822219781, 328160403429707361539406176218564981, 20229399003763499514234705006927100, 165134756120, 4, false, 0, 1373, 901⟩,
  ⟨[(157, 1, 117)], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 2, 45)], [3268, 3413, 3564, 3722, 3887, 4059, 4239, 4426, 4622, 4827, 5041, 5264, 5497, 5740, 5995, 6260], 328160403429707361539406176218564981, 1197677354536365318285457623227401533, 95804031898748114417060960889024539, 228245332225, 3, false, 0, 1409, 901⟩,
  ⟨[], [(2, 9, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3257, 3401, 3552, 3709, 3873, 4044, 4224, 4411, 4606, 4810, 5023, 5245, 5477, 5720, 5973, 6238], 1197677354536365318285457623227401533, 5525468918915486742450325272039809830, 358465863636677191654396006332462884, 334510096229, 3, false, 0, 1439, 901⟩,
  ⟨[(163, 1, 118)], [(2, 9, 16), (3, 5, 25), (5, 3, 37), (7, 2, 45)], [3209, 3351, 3500, 3655, 3817, 3986, 4162, 4346, 4539, 4740, 4950, 5169, 5398, 5637, 5886, 6147], 5525468918915486742450325272039809830, 25850888438877607705968869934894370246, 1729786831995887542222275035742553481, 491966820151, 3, false, 0, 1476, 901⟩,
  ⟨[], [(2, 9, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3198, 3340, 3487, 3642, 3803, 3971, 4147, 4331, 4523, 4723, 4932, 5151, 5379, 5617, 5865, 6125], 25850888438877607705968869934894370246, 120451039865996382175479325914075284742, 4576585778615384164363685608511105275, 722802396078, 5, false, 0, 1498, 901⟩,
  ⟨[(167, 1, 118)], [(2, 9, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3198, 3340, 3487, 3642, 3803, 3971, 4147, 4331, 4523, 4723, 4932, 5151, 5379, 5617, 5865, 6125], 120451039865996382175479325914075284742, 725061215669297011702600944990081211062, 59142522299671200385873993790623715441, 1132167317513, 2, false, 0, 1557, 901⟩,
  ⟨[(173, 1, 119)], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 2, 45)], [3203, 3345, 3493, 3648, 3809, 3978, 4154, 4338, 4530, 4730, 4940, 5159, 5387, 5626, 5875, 6135], 725061215669297011702600944990081211062, 3718881590970294533050275055970438760728, 207902099952685354207921902876299586073, 1703805566608, 3, false, 0, 1586, 901⟩,
  ⟨[], [(2, 9, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3192, 3333, 3480, 3635, 3796, 3964, 4139, 4322, 4514, 4714, 4922, 5140, 5368, 5606, 5854, 6113], 3718881590970294533050275055970438760728, 22331275415591120047735466334580818744887, 777898428013779445409249492406504246148, 2667137017836, 4, false, 0, 1617, 901⟩,
  ⟨[(179, 1, 120)], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3156, 3296, 3442, 3594, 3753, 3919, 4093, 4274, 4463, 4661, 4867, 5083, 5308, 5543, 5788, 6045], 22331275415591120047735466334580818744887, 166327984305555953633508784672895307758318, 7359264488073157543318827247279578485570, 4406139837911, 3, false, 0, 1669, 901⟩,
  ⟨[(181, 1, 120)], [(2, 9, 16), (3, 5, 25), (5, 3, 37), (7, 2, 45)], [3167, 3307, 3454, 3606, 3766, 3933, 4107, 4289, 4479, 4677, 4884, 5101, 5326, 5562, 5809, 6066], 166327984305555953633508784672895307758318, 1223728216644396879739708870718400928598846, 52922417768924611031318389021986888899985, 7256683615644, 3, false, 0, 1714, 901⟩,
  ⟨[(191, 1, 121)], [(2, 8, 16), (3, 4, 25), (5, 3, 37), (7, 2, 45)], [3167, 3307, 3454, 3606, 3766, 3933, 4107, 4289, 4479, 4677, 4884, 5101, 5326, 5562, 5809, 6066], 1223728216644396879739708870718400928598846, 7711104907379969650299456867359139572533183, 298593765222679589423962391361676967066678, 11497306207224, 4, false, 0, 1754, 901⟩,
  ⟨[], [(2, 8, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3156, 3295, 3441, 3594, 3753, 3919, 4092, 4274, 4463, 4661, 4867, 5082, 5307, 5542, 5788, 6044], 7711104907379969650299456867359139572533183, 55486760814725302022555904579132659386353815, 1368328531174801850561745391619090729401411, 18830605640928, 5, false, 0, 1789, 901⟩,
  ⟨[(193, 1, 121)], [(2, 7, 16), (3, 5, 25), (5, 3, 37), (7, 3, 45)], [3156, 3295, 3441, 3594, 3753, 3919, 4092, 4274, 4463, 4661, 4867, 5082, 5307, 5542, 5788, 6044], 55486760814725302022555904579132659386353815, 356811923176489970264571492362373784095686656, 13441695076529767813728980582241166075856269, 29986569495721, 4, false, 0, 2221, 143⟩
]
private def ep2_base : List (Nat × Nat × Nat) := [(181, 1, 120), (179, 1, 120), (173, 1, 119), (167, 1, 118), (163, 1, 118), (157, 1, 117), (151, 1, 116), (149, 1, 116), (139, 1, 114), (137, 1, 114), (131, 1, 113), (127, 1, 112), (113, 1, 109), (109, 1, 108), (107, 1, 108), (103, 1, 107), (101, 1, 107), (97, 1, 106), (89, 1, 104), (83, 1, 102), (79, 1, 101), (73, 1, 99), (71, 1, 98), (67, 1, 97), (61, 1, 95), (59, 1, 94), (53, 1, 92), (47, 1, 89), (43, 1, 87), (41, 1, 86), (37, 1, 83), (31, 1, 79), (29, 1, 78), (23, 2, 72), (19, 2, 68), (17, 2, 65), (13, 2, 59), (11, 2, 55), (7, 3, 45), (5, 4, 37), (3, 6, 25), (2, 11, 16)]
private def ep2_steps : List StepRec := [
  ⟨[], [], [3151, 3291, 3436, 3588, 3747, 3913, 4087, 4268, 4457, 4654, 4860, 5075, 5300, 5534, 5780, 6035], 356811923176489970264571492362373784095686656, 3234894149152657787567824642415749511166214145, 93482324129437669043249193790945480408331393, 52033371124368, 3, false, 0, 2247, 179⟩,
  ⟨[(191, 1, 121)], [], [3151, 3291, 3436, 3588, 3747, 3913, 4087, 4268, 4457, 4654, 4860, 5075, 5300, 5534, 5780, 6035], 3234894149152657787567824642415749511166214145, 29781429974046725189209506612244341918514644001, 1291951423470123218412149006748881408243203499, 90636542847888, 2, false, 0, 2308, 179⟩,
  ⟨[(193, 1, 121)], [], [3151, 3291, 3436, 3588, 3747, 3913, 4087, 4268, 4457, 4654, 4860, 5075, 5300, 5534, 5780, 6035], 29781429974046725189209506612244341918514644001, 136089544369816508153279499114191441897341496539, 17948362787648632401671901785712701863258071913, 132517469802488, 1, false, 0, 2368, 179⟩,
  ⟨[], [], [3151, 3291, 3436, 3588, 3747, 3913, 4087, 4268, 4457, 4654, 4860, 5075, 5300, 5534, 5780, 6035], 136089544369816508153279499114191441897341496539, 1276371078249754630789929517219757604068704633000, 17948362787648632401671901785712701863258071913, 231905572154355, 7, false, 0, 2368, 179⟩,
  ⟨[(197, 1, 122)], [], [3145, 3284, 3429, 3581, 3740, 3905, 4078, 4259, 4447, 4644, 4850, 5065, 5289, 5523, 5768, 6023], 1276371078249754630789929517219757604068704633000, 15770564155234880971293437523132951151685267672943, 251917276444349657426054737147099606616483269859, 434789204694156, 5, false, 0, 2429, 179⟩,
  ⟨[(199, 1, 122)], [], [3145, 3284, 3429, 3581, 3740, 3905, 4078, 4259, 4447, 4644, 4850, 5065, 5289, 5523, 5768, 6023], 15770564155234880971293437523132951151685267672943, 199118142688719895469064520477190521552414179109424, 3553730507516944294499648753365557267810315496042, 819586230340890, 4, false, 0, 2490, 179⟩,
  ⟨[(211, 1, 124)], [], [3082, 3219, 3361, 3510, 3666, 3828, 3997, 4174, 4359, 4552, 4754, 4964, 5184, 5414, 5653, 5904], 199118142688719895469064520477190521552414179109424, 2231841808168365860431663104071250436825667017879040, 51620917366237794485457195738138991488832299497103, 1499625433316263, 3, false, 0, 2552, 179⟩,
  ⟨[(223, 1, 125)], [], [3058, 3193, 3334, 3482, 3636, 3797, 3965, 4141, 4324, 4516, 4716, 4925, 5143, 5370, 5608, 5856], 2231841808168365860431663104071250436825667017879040, 20743684656731034910768488957377052916177740827976926, 770864684280078438380999659382929676022875203062688, 2618414640379187, 2, false, 0, 2615, 179⟩,
  ⟨[(227, 1, 125)], [], [3058, 3193, 3334, 3482, 3636, 3797, 3965, 4141, 4324, 4516, 4716, 4925, 5143, 5370, 5608, 5856], 20743684656731034910768488957377052916177740827976926, 97350398208870609028184853484836321281098648731403494, 11614247545740579626411419566146257132135883000254031, 3853908312510944, 1, false, 0, 2677, 179⟩,
  ⟨[], [], [3058, 3193, 3334, 3482, 3636, 3797, 3965, 4141, 4324, 4516, 4716, 4925, 5143, 5370, 5608, 5856], 97350398208870609028184853484836321281098648731403494, 1123390837880972180107068858180456199010027463989570464, 11614247545740579626411419566146257132135883000254031, 6851392555575011, 8, false, 1, 2677, 179⟩,
  ⟨[(229, 1, 125)], [], [3058, 3193, 3334, 3482, 3636, 3797, 3965, 4141, 4324, 4516, 4716, 4925, 5143, 5370, 5608, 5856], 1123390837880972180107068858180456199010027463989570464, 19505086995959962977280593710247178652678148126617192479, 175755457514999250985010400754959934010364697290485020, 12919606878956197, 6, false, 1, 2740, 179⟩,
  ⟨[(233, 1, 126)], [], [3035, 3169, 3309, 3456, 3609, 3769, 3936, 4110, 4292, 4482, 4680, 4888, 5104, 5330, 5566, 5813], 19505086995959962977280593710247178652678148126617192479, 448438904514410224455144735805784597021170772043125595589, 2682790624925743745538076403809226883673134164258628901, 25930874528977324, 7, false, 1, 2803, 179⟩,
  ⟨[], [], [3035, 3169, 3309, 3456, 3609, 3769, 3936, 4110, 4292, 4482, 4680, 4888, 5104, 5330, 5566, 5813], 448438904514410224455144735805784597021170772043125595589, 605481920460164634394565696927379960059782770224480093557, 2682790624925743745538076403809226883673134164258628901, 27720079671404331, 167, false, 1, 2834, 117⟩,
  ⟨[(239, 1, 126)], [], [3035, 3169, 3309, 3456, 3609, 3769, 3936, 4110, 4292, 4482, 4680, 4888, 5104, 5330, 5566, 5813], 605481920460164634394565696927379960059782770224480093557, 13460903594353407980037446883986808515685285789249720310851, 41474936568827704180005566090818182022874999857503392174, 55223231298017800, 14, false, 1, 2106, 1699⟩,
  ⟨[(251, 1, 128), (241, 1, 127)], [], [2925, 3055, 3190, 3331, 3479, 3633, 3794, 3962, 4137, 4320, 4511, 4711, 4920, 5138, 5365, 5603], 13460903594353407980037446883986808515685285789249720310851, 340591965024353304807439616066417270836963460898243256563622, 10200726711941681107479835930781992389670851745339360457273, 113223138551083961, 1, false, 1, 2203, 1759⟩,
  ⟨[(257, 1, 128)], [], [2925, 3055, 3190, 3331, 3479, 3633, 3794, 3962, 4137, 4320, 4511, 4711, 4920, 5138, 5365, 5603], 340591965024353304807439616066417270836963460898243256563622, 26366328783724980856918141620163443828133618794170072729969481, 163530089405871049866299503839217899271165621493876990747238, 297626717763578287, 2, false, 1, 2251, 1791⟩,
  ⟨[(263, 1, 129)], [], [2878, 3005, 3138, 3277, 3422, 3574, 3732, 3897, 4070, 4250, 4438, 4635, 4840, 5054, 5278, 5512], 26366328783724980856918141620163443828133618794170072729969481, 2101710124690166636169298924117988170188855545273654139959715941, 2652012388188871766208073993199058111903115071545047854805673, 787467457957579781, 9, false, 1, 2302, 1819⟩,
  ⟨[(271, 1, 129), (269, 1, 129)], [], [2878, 3005, 3138, 3277, 3422, 3574, 3732, 3897, 4070, 4250, 4438, 4635, 4840, 5054, 5278, 5512], 2101710124690166636169298924117988170188855545273654139959715941, 239689183904931082515493289962852890942606300036821265315304314208, 716038433660101036247609493960797620312336613009819362595738555, 2256111354662906344, 2, false, 1, 2421, 1839⟩,
  ⟨[(281, 1, 130), (277, 1, 130)], [], [2855, 2982, 3114, 3252, 3396, 3546, 3703, 3867, 4038, 4217, 4404, 4599, 4802, 5015, 5237, 5469], 239689183904931082515493289962852890942606300036821265315304314208, 29365509274845889206236451626029940409650781600157595215833027345444, 199769590033228206075506228102752062875147576087747966447607063784, 6567537383871350201, 1, false, 1, 2505, 1931⟩,
  ⟨[(283, 1, 130)], [], [2855, 2982, 3114, 3252, 3396, 3546, 3703, 3867, 4038, 4217, 4404, 4599, 4802, 5015, 5237, 5469], 29365509274845889206236451626029940409650781600157595215833027345444, 8164274155423528649852511056373625779102151371025208766779063596192929, 3360644672660064469442914196585556690725787132947376044211062188028, 22936727341086243522, 8, false, 1, 2535, 2001⟩,
  ⟨[(307, 1, 132), (293, 1, 131)], [], [2855, 2982, 3114, 3252, 3396, 3546, 3703, 3867, 4038, 4217, 4404, 4599, 4802, 5015, 5237, 5469], 8164274155423528649852511056373625779102151371025208766779063596192929, 3670027371465628070126689226743348158229074730965066029608920059715843599, 1007918911783524589260076854215634283913651231037266788765523622207560, 89131627161169540036, 8, false, 1, 2640, 2053⟩,
  ⟨[(313, 1, 133), (311, 1, 132)], [], [2811, 2936, 3066, 3201, 3343, 3491, 3646, 3807, 3976, 4152, 4336, 4528, 4728, 4938, 5156, 5384], 3670027371465628070126689226743348158229074730965066029608920059715843599, 1805983018432203667843160067019818731855225716949345515157428345170474918086, 314469085217645014853467325203521074598836380968454271554745787697098480, 353397859538915074138, 11, false, 1, 2762, 2075⟩,
  ⟨[(331, 1, 134), (317, 1, 133)], [], [2795, 2918, 3048, 3183, 3324, 3471, 3624, 3785, 3953, 4128, 4310, 4501, 4700, 4909, 5126, 5353], 1805983018432203667843160067019818731855225716949345515157428345170474918086, 57896044618658097711785492504343953926634992332820282019728792003956564819968, 101864201536872875105751060242075069739602508904939147450551861359016023719, 1421972273054071567816, 17, false, 2, 2836, 2193⟩
]
private def ep3_base : List (Nat × Nat × Nat) := [(331, 1, 67), (317, 1, 66), (313, 1, 66), (311, 1, 66), (307, 1, 66), (293, 1, 66), (283, 1, 65), (281, 1, 65), (277, 1, 65), (271, 1, 65), (269, 1, 65), (263, 1, 64), (257, 1, 64), (251, 1, 64), (241, 1, 63), (239, 1, 63), (233, 1, 63), (229, 1, 63), (227, 1, 63), (223, 1, 62), (211, 1, 62), (199, 1, 61), (197, 1, 61), (193, 1, 61), (191, 1, 61), (181, 1, 60), (179, 1, 60), (173, 1, 59), (167, 1, 59), (163, 1, 59), (157, 1, 58), (151, 1, 58), (149, 1, 58), (139, 1, 57), (137, 1, 57), (131, 1, 56), (127, 1, 56), (113, 1, 55), (109, 1, 54), (107, 1, 54), (103, 1, 53), (101, 1, 53), (97, 1, 53), (89, 1, 52), (83, 1, 51), (79, 1, 50), (73, 1, 50), (71, 1, 49), (67, 1, 49), (61, 1, 47), (59, 1, 47), (53, 1, 46), (47, 1, 44), (43, 1, 43), (41, 1, 43), (37, 1, 42), (31, 1, 40), (29, 2, 39), (23, 2, 36), (19, 2, 34), (17, 2, 33), (13, 2, 30), (11, 3, 28), (7, 4, 22), (5, 4, 19), (3, 7, 13), (2, 12, 8)]
private def ep3_steps : List StepRec := [
  ⟨[], [], [1246, 1359, 1482, 1616, 1762, 1922, 2096, 2286], 57896044618658097711785492504343953926634992332820282019728792003956564819968, 9250508387197540392727033789928477833679996289883622164670998596352723896989292, 11790753826726638817625044229748362323877719630563317568906636965552595888028, 2104710216664025256089, 4, false, 2, 1481, 1087⟩,
  ⟨[(347, 1, 68), (337, 1, 67)], [], [1194, 1302, 1420, 1549, 1689, 1842, 2009, 2191], 9250508387197540392727033789928477833679996289883622164670998596352723896989292, 2972199696301397772971648143219959451621464381770274057937393897301557981633456926, 4032006837105426836592973438216696012712727668867155074550695820920670710147042, 6676898681032213570045, 2, false, 2, 1538, 1107⟩,
  ⟨[(353, 1, 68), (349, 1, 68)], [], [1122, 1224, 1335, 1456, 1588, 1731, 1888, 2059], 2972199696301397772971648143219959451621464381770274057937393897301557981633456926, 2367937965473409516575355841395742125784553951561789298217741808170511768429657407742, 1415211425239590578628148977714697247624336158287203047266663448938520485234203132, 25399972890802559908361, 2, false, 2, 1592, 1135⟩,
  ⟨[(367, 1, 68), (359, 1, 68)], [], [1113, 1214, 1324, 1444, 1574, 1717, 1872, 2042], 2367937965473409516575355841395742125784553951561789298217741808170511768429657407742, 5207213928183468079780429020773014517232879446483506569790994990626309672082526726142103, 513690557182616594958813075097500304101677303141906870402505071283652186451383537703, 118380528088029072308403, 4, false, 2, 1636, 1183⟩,
  ⟨[(383, 1, 69), (379, 1, 69), (373, 1, 68)], [], [1036, 1130, 1233, 1344, 1466, 1599, 1743, 1901], 5207213928183468079780429020773014517232879446483506569790994990626309672082526726142103, 11024705131152150991498776753248384128012271146556988484945167580155412959551536881437722197, 3779853696771383101390077091787297964251568642799706310404046080405761404864003942269290, 547561097730438003193948, 1, false, 2, 1726, 1209⟩,
  ⟨[(397, 1, 69), (389, 1, 69)], [], [1021, 1114, 1215, 1324, 1444, 1575, 1718, 1873], 11024705131152150991498776753248384128012271146556988484945167580155412959551536881437722197, 161444035482680496544453263721812864582222985751615460347623488933896681162266476075560280127172, 1485405557251622847286382939946415788103109108911587941633685715541397253085887028752611373, 3728752777836127358350952, 7, false, 2, 1744, 1311⟩,
  ⟨[(419, 1, 70), (409, 1, 69), (401, 1, 69)], [], [994, 1084, 1182, 1289, 1406, 1533, 1672, 1823], 161444035482680496544453263721812864582222985751615460347623488933896681162266476075560280127172, 5165255449842323208779792769817078072776167847723976733973871946570684921097475869185859301841891348, 12313624227521645868543390746223838204123895459323700556684629242639553692756973778584768823928, 29687768163833537955315577, 13, false, 2, 1860, 1287⟩,
  ⟨[(439, 1, 70), (433, 1, 70), (431, 1, 70), (421, 1, 70)], [], [972, 1060, 1156, 1260, 1375, 1499, 1635, 1783], 5165255449842323208779792769817078072776167847723976733973871946570684921097475869185859301841891348, 777764501215003070011000208157842298750489880432611335402038641845198317502236579768993756183592227145776, 2286871633322745931298642794264046793991188945303980549729560667928111665371793761697235531059322763, 322202430683043326924611632, 2, false, 2, 1966, 1355⟩,
  ⟨[(461, 1, 71), (457, 1, 71), (449, 1, 70), (443, 1, 70)], [], [929, 1013, 1105, 1205, 1314, 1433, 1562, 1704], 777764501215003070011000208157842298750489880432611335402038641845198317502236579768993756183592227145776, 124197703735145923976347201226056919912396994463353224858694953044465932222451110027222803129032177017762724561, 468139604418012612971136451826797699490494853460225547693124704727143852868970650145584651541986034989325, 3538196122598537409838191480, 1, false, 2, 2069, 1431⟩,
  ⟨[(487, 1, 71), (479, 1, 71), (467, 1, 71), (463, 1, 71)], [], [911, 993, 1083, 1182, 1289, 1405, 1532, 1671], 124197703735145923976347201226056919912396994463353224858694953044465932222451110027222803129032177017762724561, 92822633576234320850141844151882013055762251863356106285007341843050963787343082155150428371515739713264813496530712, 105137236351754378971845433198260154180969915422253944273486771960599588669099094384691509833881353055135976263, 52904177424292439446274145844, 1, false, 2, 2192, 1469⟩,
  ⟨[(509, 1, 72), (503, 1, 72), (499, 1, 72), (491, 1, 72)], [], [832, 907, 989, 1078, 1176, 1283, 1399, 1525], 92822633576234320850141844151882013055762251863356106285007341843050963787343082155150428371515739713264813496530712, 510151102680393356604686003004756150239818425784158818568465157420040359657412586581364747381591381110262371163853488817705, 26332400964677680813697362509953303579877007668643137368273128194284760791372839154974537759182435909360726350636121, 1178959686169997802176923585205, 3, false, 2, 2298, 1545⟩,
  ⟨[(557, 1, 73), (547, 1, 73), (541, 1, 73), (523, 1, 72), (521, 1, 72)], [], [787, 859, 936, 1021, 1114, 1215, 1325, 1445], 510151102680393356604686003004756150239818425784158818568465157420040359657412586581364747381591381110262371163853488817705, 6370476669592598376125494029251668486920607643092122086952897433296541868698361250068718829263976704699841483971817201044866514621, 176473727448419805158443687008901601837879938831043245139648729079810202914108995419393330266524778593290459997703052134240, 30959474102834101195712788802278, 2, false, 2, 2451, 1603⟩,
  ⟨[(569, 1, 73), (563, 1, 73)], [], [787, 859, 936, 1021, 1114, 1215, 1325, 1445], 6370476669592598376125494029251668486920607643092122086952897433296541868698361250068718829263976704699841483971817201044866514621, 2839213766779714416208296124562517712318911565184836172974571090549372219192960637992933791850638927971728600024477257552869537611776, 99882726666280644590078423905770841108911546491058584431277807040285882602727432738696254943720842595422277788395330224469708, 180848982003097548373029983948483, 63779, false, 2, 2504, 1643⟩
]

private def ub29_Bnum : Nat := 1162261467
private def ub29_Bden : Nat := 64
private def ub29_Crest : Nat := 4058063467150021761035103070566159260833204483842894303043018405147126490905281618324568425349502471587707642326743340968105724176025390625
private def ub29_Drest : Nat := 5460404699201690254602738577617664670018228244123756725380382052870085881585272293680765153619450599127533841
private def ub29_Ctot : Nat := 4716530798508890601062582333292428783051635885702220130180721135674299586154134771762046980188592730347654903537792008806071759191924636737060546875
private def ub29_Dtot : Nat := 349465900748908176294575268967530538881166607623920430424344451383685496421457426795568969831644838344162165824
private def ub29_ram : List (Nat × Nat × Nat × Nat) := [(5, 2, 3125, 1), (7, 2, 1953125, 2401), (11, 1, 19683, 121), (13, 1, 19683, 169), (17, 1, 19683, 289), (19, 1, 19683, 361), (23, 1, 19683, 529), (29, 1, 19683, 841), (31, 1, 19683, 961), (37, 1, 19683, 1369), (41, 1, 19683, 1681), (43, 1, 19683, 1849), (47, 1, 19683, 2209), (53, 1, 19683, 2809), (59, 1, 19683, 3481), (61, 1, 19683, 3721), (67, 1, 19683, 4489), (71, 1, 19683, 5041), (73, 1, 19683, 5329), (79, 1, 19683, 6241), (83, 1, 19683, 6889), (89, 1, 19683, 7921), (97, 1, 19683, 9409), (101, 1, 19683, 10201), (103, 1, 19683, 10609), (107, 1, 19683, 11449), (109, 1, 19683, 11881), (113, 1, 19683, 12769), (127, 1, 19683, 16129), (131, 1, 19683, 17161), (137, 1, 19683, 18769), (139, 1, 19683, 19321)]
private def ub29_p2 : Nat × Nat × Nat := (6, 10604499373, 4096)
private def ub29_p3 : Nat × Nat × Nat := (4, 59049, 1)
private def ub15_Bnum : Nat := 177147
private def ub15_Bden : Nat := 8
private def ub15_Crest : Nat := 530018924067399386760824060813281969730495936381049813254999407947885627873339791351994201129962419756910903203762367255859375
private def ub15_Drest : Nat := 82146538523887212071206157247081954265235298266167148486003426600749627794269823086727099223589813375
private def ub15_Ctot : Nat := 93891262341767599166519699900890461091848163642093831268683380119744095320878524018631716747569452772677495769836892072273720703125
private def ub15_Dtot : Nat := 657172308191097696569649257976655634121882386129337187888027412805997022354158584693816793788718507000
private def ub15_ram : List (Nat × Nat × Nat × Nat) := [(5, 3, 16807, 125), (7, 2, 3125, 49), (11, 2, 3125, 121), (13, 1, 243, 13), (17, 1, 243, 17), (19, 1, 243, 19), (23, 1, 243, 23), (29, 1, 243, 29), (31, 1, 243, 31), (37, 1, 243, 37), (41, 1, 243, 41), (43, 1, 243, 43), (47, 1, 243, 47), (53, 1, 243, 53), (59, 1, 243, 59), (61, 1, 243, 61), (67, 1, 243, 67), (71, 1, 243, 71), (73, 1, 243, 73), (79, 1, 243, 79), (83, 1, 243, 83), (89, 1, 243, 89), (97, 1, 243, 97), (101, 1, 243, 101), (103, 1, 243, 103), (107, 1, 243, 107), (109, 1, 243, 109), (113, 1, 243, 113), (127, 1, 243, 127), (131, 1, 243, 131), (137, 1, 243, 137), (139, 1, 243, 139), (149, 1, 243, 149), (151, 1, 243, 151), (157, 1, 243, 157), (163, 1, 243, 163), (167, 1, 243, 167), (173, 1, 243, 173), (179, 1, 243, 179), (181, 1, 243, 181), (191, 1, 243, 191), (193, 1, 243, 193), (197, 1, 243, 197), (199, 1, 243, 199), (211, 1, 243, 211), (223, 1, 243, 223), (227, 1, 243, 227), (229, 1, 243, 229), (233, 1, 243, 233), (239, 1, 243, 239), (241, 1, 243, 241)]
private def ub15_p2 : Nat × Nat × Nat := (7, 759375, 128)
private def ub15_p3 : Nat × Nat × Nat := (4, 729, 1)

private lemma sum_min_le_card_mul (k : ℕ) (hk : 0 < k) :
    (∑ d ∈ (k * k).divisors, min d (k * k / d)) ≤ k * (k * k).divisors.card := by
  have h1 := square_upper k hk
  rw [centered_sum k hk] at h1
  linarith [show k * ((k * k).divisors.card + 1) = k * (k * k).divisors.card + k by ring]

private lemma card_div_sq_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    ((a * b) * (a * b)).divisors.card = (a * a).divisors.card * (b * b).divisors.card := by
  rw [show (a * b) * (a * b) = (a * a) * (b * b) by ring]
  exact ((hab.mul_left hab).mul_right (hab.mul_left hab)).card_divisors_mul

private lemma card_div_sq_prime_pow {p e : ℕ} (hp : p.Prime) :
    (p ^ e * p ^ e).divisors.card = 2 * e + 1 := by
  rw [← pow_add, show e + e = 2 * e by omega, Nat.divisors_prime_pow hp,
    Finset.card_map, Finset.card_range]

private lemma coprime_div_of_not_dvd {k M p : ℕ} (hk : 0 < k) (hMdvd : M ∣ k) (hp : p.Prime)
    (hp_dvd : p ^ k.factorization p ∣ M) : ¬ p ∣ (k / M) := by
  intro hdvd
  have hkm : M * (k / M) = k := Nat.mul_div_cancel' hMdvd
  obtain ⟨r, hr⟩ := hp_dvd
  have h1 : p ^ k.factorization p * (r * (k / M)) = k := by rw [← mul_assoc, ← hr, hkm]
  have h2 : r * (k / M) = k / p ^ k.factorization p :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (h1.trans (Nat.mul_div_cancel' (Nat.ordProj_dvd k p)).symm)
  exact Nat.not_dvd_ordCompl hp hk.ne' (h2 ▸ dvd_mul_of_dvd_right hdvd r)

private lemma split23 (k : ℕ) (hk : 0 < k) :
    let e2 := k.factorization 2
    let e3 := k.factorization 3
    let M := 2 ^ e2 * 3 ^ e3
    let m := k / M
    0 < M ∧ 0 < m ∧ M ∣ k ∧ M * m = k ∧ Nat.Coprime M m ∧
    (∀ p ∈ m.primeFactors, 5 ≤ p) ∧
    (k * k).divisors.card = (2 * e2 + 1) * (2 * e3 + 1) * (m * m).divisors.card ∧
    ((k / 2 ^ e2) * (k / 2 ^ e2)).divisors.card = (2 * e3 + 1) * (m * m).divisors.card ∧
    ((k / 3 ^ e3) * (k / 3 ^ e3)).divisors.card = (2 * e2 + 1) * (m * m).divisors.card := by
  set e2 := k.factorization 2
  set e3 := k.factorization 3
  set M := 2 ^ e2 * 3 ^ e3
  set m := k / M
  have hc23 : Nat.Coprime (2 ^ e2) (3 ^ e3) := (by decide : Nat.Coprime 2 3).pow e2 e3
  have hM_pos : 0 < M := Nat.mul_pos (pow_pos (by decide) e2) (pow_pos (by decide) e3)
  have hMdvd : M ∣ k := hc23.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd k 2) (Nat.ordProj_dvd k 3)
  have hkm : M * m = k := Nat.mul_div_cancel' hMdvd
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hkm.symm ▸ hk)
  have hnd2 : ¬ 2 ∣ m := coprime_div_of_not_dvd hk hMdvd (by decide) (dvd_mul_right _ _)
  have hnd3 : ¬ 3 ∣ m := coprime_div_of_not_dvd hk hMdvd (by decide) (dvd_mul_left _ _)
  have hcop2 : Nat.Coprime (2 ^ e2) m := ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hnd2).pow_left e2
  have hcop3 : Nat.Coprime (3 ^ e3) m := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hnd3).pow_left e3
  have hcop : Nat.Coprime M m := hcop2.mul_left hcop3
  have hmin : ∀ p ∈ m.primeFactors, 5 ≤ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ≠ 2 := fun h => hnd2 (h ▸ hd)
    have h3 : p ≠ 3 := fun h => hnd3 (h ▸ hd)
    have h4 : p ≠ 4 := fun h => by rw [h] at hpr; exact (by decide : ¬ Nat.Prime 4) hpr
    have hge2 := hpr.two_le
    omega
  have hk_card : (k * k).divisors.card = (2 * e2 + 1) * (2 * e3 + 1) * (m * m).divisors.card := by
    rw [← hkm, card_div_sq_mul_coprime hcop, card_div_sq_mul_coprime hc23,
      card_div_sq_prime_pow (by decide), card_div_sq_prime_pow (by decide)]
  have hdiv2 : k / 2 ^ e2 = 3 ^ e3 * m := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) e2)
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd k 2), ← mul_assoc]; exact hkm.symm
  have hdiv3 : k / 3 ^ e3 = 2 ^ e2 * m := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) e3)
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd k 3)]
    symm
    calc 3 ^ e3 * (2 ^ e2 * m) = (2 ^ e2 * 3 ^ e3) * m := by ring
      _ = k := hkm
  have hc2 : ((k / 2 ^ e2) * (k / 2 ^ e2)).divisors.card = (2 * e3 + 1) * (m * m).divisors.card := by
    rw [hdiv2, card_div_sq_mul_coprime hcop3, card_div_sq_prime_pow (by decide)]
  have hc3 : ((k / 3 ^ e3) * (k / 3 ^ e3)).divisors.card = (2 * e2 + 1) * (m * m).divisors.card := by
    rw [hdiv3, card_div_sq_mul_coprime hcop2, card_div_sq_prime_pow (by decide)]
  exact ⟨hM_pos, hm_pos, hMdvd, hkm, hcop, hmin, hk_card, hc2, hc3⟩

private lemma ub_1p23_bound (num den Pmax Bnum Bden Crest Drest e3_0 c3_n c3_d : ℕ)
    (specL : List (ℕ × ℕ × ℕ × ℕ))
    (hram : checkRamSpec num den 5 Pmax Crest Drest specL = true)
    (hp3 : checkSingleP num den 3 e3_0 c3_n c3_d = true)
    (hc00 : Bden ≤ Bnum)
    (hc01 : 2 ^ den * Bden ≤ Bnum * 3 ^ num)
    (hc10 : 3 ^ den * Bden ≤ Bnum * 2 ^ num)
    (hc11 : 6 ^ den * Bden ≤ Bnum * (2 ^ num * 3 ^ num))
    (hc20 : 5 ^ den * Bden ≤ Bnum * 2 ^ (2 * num))
    (hc21 : 10 ^ den * Bden ≤ Bnum * (2 ^ (2 * num) * 3 ^ num))
    (hc3 : 3 ^ den * c3_n * Bden ≤ Bnum * (2 ^ (3 * num) * c3_d))
    (hBden_pos : 0 < c3_d)
    (k : ℕ) (hk : 0 < k) :
    (Bden * Drest) * (∑ d ∈ (k * k).divisors, min d (k * k / d)) ^ den ≤
      (Bnum * Crest) * k ^ (den + num) := by
  obtain ⟨_, hm_pos, _, hkm, _, hmin, hk_card, hc2, hc3'⟩ := split23 k hk
  set e2 := k.factorization 2
  set e3 := k.factorization 3
  set M := 2 ^ e2 * 3 ^ e3
  set m := k / M
  set Ssum := ∑ d ∈ (k * k).divisors, min d (k * k / d)
  have h1p2 : Ssum ≤ 3 * k * ((2 * e3 + 1) * (m * m).divisors.card) := by
    have h := one_prime_divisor_bound k 2 hk (by decide)
    rw [hc2] at h; simpa [Ssum] using h
  have h1p3 : 2 * Ssum ≤ 4 * k * ((2 * e2 + 1) * (m * m).divisors.card) := by
    have h := one_prime_divisor_bound k 3 hk (by decide)
    rw [hc3'] at h; simpa [Ssum] using h
  have h1p3' : Ssum ≤ 2 * k * ((2 * e2 + 1) * (m * m).divisors.card) :=
    Nat.le_of_mul_le_mul_left (by linarith only [h1p3] :
      2 * Ssum ≤ 2 * (2 * k * ((2 * e2 + 1) * (m * m).divisors.card))) (by decide)
  have hplain : Ssum ≤ k * ((2 * e2 + 1) * (2 * e3 + 1) * (m * m).divisors.card) := by
    have h := sum_min_le_card_mul k hk; rwa [hk_card] at h
  have hM_bound : Bden * Ssum ^ den ≤ Bnum * M ^ num * k ^ den * (m * m).divisors.card ^ den := by
    have hS_step : ∀ A : ℕ, Ssum ≤ A * k * (m * m).divisors.card →
        A ^ den * Bden ≤ Bnum * M ^ num →
        Bden * Ssum ^ den ≤ Bnum * M ^ num * k ^ den * (m * m).divisors.card ^ den := by
      intro A hSA hAB
      have h1 : Ssum ^ den ≤ A ^ den * k ^ den * (m * m).divisors.card ^ den := by
        calc Ssum ^ den ≤ (A * k * (m * m).divisors.card) ^ den := Nat.pow_le_pow_left hSA den
          _ = A ^ den * k ^ den * (m * m).divisors.card ^ den := by rw [mul_pow, mul_pow]
      calc Bden * Ssum ^ den
        _ ≤ Bden * (A ^ den * k ^ den * (m * m).divisors.card ^ den) := Nat.mul_le_mul_left _ h1
        _ = (A ^ den * Bden) * k ^ den * (m * m).divisors.card ^ den := by ring
        _ ≤ (Bnum * M ^ num) * k ^ den * (m * m).divisors.card ^ den :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hAB)
    rcases (show e2 = 0 ∨ e2 = 1 ∨ e2 = 2 ∨ 3 ≤ e2 by omega) with h2 | h2 | h2 | h2
    · by_cases h3 : e3 = 0
      · have hM1 : M = 1 := by simp [M, h2, h3]
        apply hS_step 1 (by simpa [h2, h3] using hplain)
        simpa [hM1] using hc00
      · have h3ge : 1 ≤ e3 := by omega
        have hMge : 3 ^ num ≤ M ^ num := by
          have : 3 ≤ M := by
            have : 3 ^ 1 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) h3ge
            simp [M, h2]; omega
          exact Nat.pow_le_pow_left this num
        apply hS_step 2 (by simpa [h2] using h1p3')
        exact hc01.trans (Nat.mul_le_mul_left Bnum hMge)
    · by_cases h3 : e3 = 0
      · have hM2 : M = 2 := by simp [M, h2, h3]
        apply hS_step 3 (by simpa [h2, h3, mul_comm, mul_left_comm, mul_assoc] using hplain)
        simpa [hM2] using hc10
      · have h3ge : 1 ≤ e3 := by omega
        have hMge : 2 ^ num * 3 ^ num ≤ M ^ num := by
          have : 2 * 3 ≤ M := by
            have : 3 ^ 1 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) h3ge
            simp only [M, h2, pow_one]; exact Nat.mul_le_mul_left 2 this
          rw [← mul_pow]; exact Nat.pow_le_pow_left this num
        apply hS_step 6 (by
          have : 2 * k * ((2 * 1 + 1) * (m * m).divisors.card) = 6 * k * (m * m).divisors.card := by ring
          rw [h2, this] at h1p3'; exact h1p3')
        exact hc11.trans (Nat.mul_le_mul_left Bnum hMge)
    · by_cases h3 : e3 = 0
      · have hM4 : M = 2 ^ 2 := by simp [M, h2, h3]
        apply hS_step 5 (by
          have : k * ((2 * 2 + 1) * (2 * 0 + 1) * (m * m).divisors.card) = 5 * k * (m * m).divisors.card := by ring
          rw [h2, h3, this] at hplain; exact hplain)
        rw [hM4, ← pow_mul]; exact hc20
      · have h3ge : 1 ≤ e3 := by omega
        have hMge : 2 ^ (2 * num) * 3 ^ num ≤ M ^ num := by
          have : 2 ^ 2 * 3 ≤ M := by
            have : 3 ^ 1 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) h3ge
            simp only [M, h2]; exact Nat.mul_le_mul_left (2 ^ 2) this
          have hpow := Nat.pow_le_pow_left this num
          rwa [mul_pow, ← pow_mul] at hpow
        apply hS_step 10 (by
          have : 2 * k * ((2 * 2 + 1) * (m * m).divisors.card) = 10 * k * (m * m).divisors.card := by ring
          rw [h2, this] at h1p3'; exact h1p3')
        exact hc21.trans (Nat.mul_le_mul_left Bnum hMge)
    · have hp3_e := (checkSingleP_sound num den 3 e3_0 c3_n c3_d hp3).2 e3
      have hM_split : M ^ num = 2 ^ (num * e2) * 3 ^ (num * e3) := by
        dsimp only [M]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e2 num, mul_comm e3 num]
      have h2ge : 2 ^ (3 * num) ≤ 2 ^ (num * e2) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      have hS_pow : Ssum ^ den ≤ 3 ^ den * (2 * e3 + 1) ^ den * k ^ den * (m * m).divisors.card ^ den := by
        have h1 : Ssum ≤ 3 * (2 * e3 + 1) * k * (m * m).divisors.card := by linarith only [h1p2]
        calc Ssum ^ den ≤ (3 * (2 * e3 + 1) * k * (m * m).divisors.card) ^ den :=
              Nat.pow_le_pow_left h1 den
          _ = 3 ^ den * (2 * e3 + 1) ^ den * k ^ den * (m * m).divisors.card ^ den := by
              rw [mul_pow, mul_pow, mul_pow]
      apply Nat.le_of_mul_le_mul_left _ hBden_pos
      calc c3_d * (Bden * Ssum ^ den)
        _ ≤ c3_d * (Bden * (3 ^ den * (2 * e3 + 1) ^ den * k ^ den * (m * m).divisors.card ^ den)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS_pow)
        _ = (3 ^ den * Bden) * (c3_d * (2 * e3 + 1) ^ den) * k ^ den * (m * m).divisors.card ^ den := by ring
        _ ≤ (3 ^ den * Bden) * (c3_n * 3 ^ (num * e3)) * k ^ den * (m * m).divisors.card ^ den :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp3_e))
        _ = (3 ^ den * c3_n * Bden) * 3 ^ (num * e3) * k ^ den * (m * m).divisors.card ^ den := by ring
        _ ≤ (Bnum * (2 ^ (3 * num) * c3_d)) * 3 ^ (num * e3) * k ^ den * (m * m).divisors.card ^ den :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc3))
        _ = c3_d * (Bnum * (2 ^ (3 * num) * 3 ^ (num * e3)) * k ^ den * (m * m).divisors.card ^ den) := by ring
        _ ≤ c3_d * (Bnum * (2 ^ (num * e2) * 3 ^ (num * e3)) * k ^ den * (m * m).divisors.card ^ den) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2ge))))
        _ = c3_d * (Bnum * M ^ num * k ^ den * (m * m).divisors.card ^ den) := by rw [← hM_split]
  have hram_m := ramanujan_list_bound num den 5 Pmax Crest Drest specL hram m hm_pos hmin
  calc (Bden * Drest) * Ssum ^ den
    _ = Drest * (Bden * Ssum ^ den) := by ring
    _ ≤ Drest * (Bnum * M ^ num * k ^ den * (m * m).divisors.card ^ den) := Nat.mul_le_mul_left _ hM_bound
    _ = Bnum * M ^ num * k ^ den * (Drest * (m * m).divisors.card ^ den) := by ring
    _ ≤ Bnum * M ^ num * k ^ den * (Crest * m ^ num) := Nat.mul_le_mul_left _ hram_m
    _ = (Bnum * Crest) * (k ^ den * (M * m) ^ num) := by rw [mul_pow]; ring
    _ = (Bnum * Crest) * k ^ (den + num) := by rw [hkm, ← pow_add]

private theorem ub29_bound (k : ℕ) (hk : 0 < k) :
    ub29_Dtot * (∑ d ∈ (k * k).divisors, min d (k * k / d)) ^ 9 ≤ ub29_Ctot * k ^ 11 := by
  have h := ub_1p23_bound 2 9 140 ub29_Bnum ub29_Bden ub29_Crest ub29_Drest 4 59049 1 ub29_ram
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) k hk
  have h1 : ub29_Bden * ub29_Drest = ub29_Dtot := by decide
  have h2 : ub29_Bnum * ub29_Crest = ub29_Ctot := by decide
  rwa [h1, h2] at h

private theorem ub15_bound (k : ℕ) (hk : 0 < k) :
    ub15_Dtot * (∑ d ∈ (k * k).divisors, min d (k * k / d)) ^ 5 ≤ ub15_Ctot * k ^ 6 := by
  have h := ub_1p23_bound 1 5 243 ub15_Bnum ub15_Bden ub15_Crest ub15_Drest 4 729 1 ub15_ram
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) k hk
  have h1 : ub15_Bden * ub15_Drest = ub15_Dtot := by decide
  have h2 : ub15_Bnum * ub15_Crest = ub15_Ctot := by decide
  rwa [h1, h2] at h

/-! ### Part 3B: Exact 3-prime upper bound ub14 (alpha = 1/4, primes 2, 3, 5) -/

private def merge2Fuel : ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys, acc => ys.reverseAux (xs.reverseAux acc)
  | _ + 1, [], ys, acc => ys.reverseAux acc
  | _ + 1, xs, [], acc => xs.reverseAux acc
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x ≤ y then merge2Fuel fuel xs (y :: ys) (x :: acc)
    else merge2Fuel fuel (x :: xs) ys (y :: acc)

private def merge2 (xs ys : List ℕ) : List ℕ :=
  (merge2Fuel (xs.length + ys.length) xs ys []).reverse

private def mulPowSorted (p : ℕ) (xs : List ℕ) : ℕ → List ℕ
  | 0 => xs
  | e + 1 => merge2 (mulPowSorted p xs e) (xs.map (fun d => d * p ^ (e + 1)))

private def genDivs3 (e2 e3 e5 : ℕ) : List ℕ :=
  mulPowSorted 5 (mulPowSorted 3 (mulPowSorted 2 [1] (2 * e2)) (2 * e3)) (2 * e5)

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

private lemma isStrictSorted_pairwise : ∀ xs : List ℕ, isStrictSorted xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := isStrictSorted_pairwise (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, htail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp htail).1 x hmem)

private def checkBox14 (e2 e3 e5 : ℕ) : Bool :=
  let M := 2 ^ e2 * 3 ^ e3 * 5 ^ e5
  let a2 := 2 * e2 + 1
  let a3 := 2 * e3 + 1
  let a5 := 2 * e5 + 1
  if decide ((a2 * a3 * a5) ^ 4 * ub14_Bden ≤ ub14_Bnum * 1 ^ 4 * M) then true
  else if decide ((3 * a3 * a5) ^ 4 * ub14_Bden ≤ ub14_Bnum * 1 ^ 4 * M) then true
  else if decide ((2 * a2 * a5) ^ 4 * ub14_Bden ≤ ub14_Bnum * 1 ^ 4 * M) then true
  else if decide ((3 * a2 * a3) ^ 4 * ub14_Bden ≤ ub14_Bnum * 2 ^ 4 * M) then true
  else
    let Cnum := box14Cnum e2 e3 e5
    let ds := genDivs3 e2 e3 e5
    let M2 := M * M
    decide (Cnum ^ 4 * ub14_Bden ≤ ub14_Bnum * 1000 ^ 4 * M) &&
    isStrictSorted ds &&
    ds.all (fun d => M2 % d == 0) &&
    decide (ds.length = a2 * a3 * a5) &&
    checkDivList M2 Cnum 1000 ds

private lemma box14_ok_0 : (List.range 5).all (fun e3 => (List.range 4).all (fun e5 => checkBox14 0 e3 e5)) = true := by decide +kernel
private lemma box14_ok_1 : (List.range 5).all (fun e3 => (List.range 4).all (fun e5 => checkBox14 1 e3 e5)) = true := by decide +kernel
private lemma box14_ok_2 : (List.range 5).all (fun e3 => (List.range 4).all (fun e5 => checkBox14 2 e3 e5)) = true := by decide +kernel
private lemma box14_ok_3 : (List.range 5).all (fun e3 => (List.range 4).all (fun e5 => checkBox14 3 e3 e5)) = true := by decide +kernel
private lemma box14_ok_4 : (List.range 5).all (fun e3 => (List.range 4).all (fun e5 => checkBox14 4 e3 e5)) = true := by decide +kernel
private lemma box14_ok_5 : (List.range 5).all (fun e3 => (List.range 4).all (fun e5 => checkBox14 5 e3 e5)) = true := by decide +kernel
private lemma box14_ok_6 : (List.range 5).all (fun e3 => (List.range 4).all (fun e5 => checkBox14 6 e3 e5)) = true := by decide +kernel
private lemma box14_ok_7 : (List.range 5).all (fun e3 => (List.range 4).all (fun e5 => checkBox14 7 e3 e5)) = true := by decide +kernel

private lemma box14_all_ok (e2 e3 e5 : ℕ) (h2 : e2 < 8) (h3 : e3 < 5) (h5 : e5 < 4) :
    checkBox14 e2 e3 e5 = true := by
  have hrun : (List.range 5).all (fun e3 => (List.range 4).all (fun e5 => checkBox14 e2 e3 e5)) = true := by
    interval_cases e2
    · exact box14_ok_0
    · exact box14_ok_1
    · exact box14_ok_2
    · exact box14_ok_3
    · exact box14_ok_4
    · exact box14_ok_5
    · exact box14_ok_6
    · exact box14_ok_7
  have ha := List.all_eq_true.mp hrun e3 (List.mem_range.mpr h3)
  exact List.all_eq_true.mp ha e5 (List.mem_range.mpr h5)

private lemma split235 (k : ℕ) (hk : 0 < k) :
    let e2 := k.factorization 2
    let e3 := k.factorization 3
    let e5 := k.factorization 5
    let M := 2 ^ e2 * 3 ^ e3 * 5 ^ e5
    let m := k / M
    0 < M ∧ 0 < m ∧ M ∣ k ∧ M * m = k ∧ Nat.Coprime M m ∧
    (∀ p ∈ m.primeFactors, 7 ≤ p) ∧
    (M * M).divisors.card = (2 * e2 + 1) * (2 * e3 + 1) * (2 * e5 + 1) ∧
    (k * k).divisors.card = (2 * e2 + 1) * (2 * e3 + 1) * (2 * e5 + 1) * (m * m).divisors.card ∧
    ((k / 2 ^ e2) * (k / 2 ^ e2)).divisors.card = (2 * e3 + 1) * (2 * e5 + 1) * (m * m).divisors.card ∧
    ((k / 3 ^ e3) * (k / 3 ^ e3)).divisors.card = (2 * e2 + 1) * (2 * e5 + 1) * (m * m).divisors.card ∧
    ((k / 5 ^ e5) * (k / 5 ^ e5)).divisors.card = (2 * e2 + 1) * (2 * e3 + 1) * (m * m).divisors.card := by
  set e2 := k.factorization 2
  set e3 := k.factorization 3
  set e5 := k.factorization 5
  set p2 := 2 ^ e2
  set p3 := 3 ^ e3
  set p5 := 5 ^ e5
  set M := p2 * p3 * p5
  set m := k / M
  have hc23 : Nat.Coprime p2 p3 := (by decide : Nat.Coprime 2 3).pow e2 e3
  have hc25 : Nat.Coprime p2 p5 := (by decide : Nat.Coprime 2 5).pow e2 e5
  have hc35 : Nat.Coprime p3 p5 := (by decide : Nat.Coprime 3 5).pow e3 e5
  have h23_5 : Nat.Coprime (p2 * p3) p5 := hc25.mul_left hc35
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e2) (pow_pos (by decide) e3))
    (pow_pos (by decide) e5)
  have hd23 : p2 * p3 ∣ k := hc23.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd k 2) (Nat.ordProj_dvd k 3)
  have hMdvd : M ∣ k := h23_5.mul_dvd_of_dvd_of_dvd hd23 (Nat.ordProj_dvd k 5)
  have hkm : M * m = k := Nat.mul_div_cancel' hMdvd
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hkm.symm ▸ hk)
  have hnd2 : ¬ 2 ∣ m := coprime_div_of_not_dvd hk hMdvd (by decide)
    (by dsimp only [M]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hnd3 : ¬ 3 ∣ m := coprime_div_of_not_dvd hk hMdvd (by decide)
    (by dsimp only [M]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hnd5 : ¬ 5 ∣ m := coprime_div_of_not_dvd hk hMdvd (by decide)
    (by dsimp only [M]; exact dvd_mul_left _ _)
  have hcop2 : Nat.Coprime p2 m := ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hnd2).pow_left e2
  have hcop3 : Nat.Coprime p3 m := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hnd3).pow_left e3
  have hcop5 : Nat.Coprime p5 m := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnd5).pow_left e5
  have hcop : Nat.Coprime M m := (hcop2.mul_left hcop3).mul_left hcop5
  have hmin : ∀ p ∈ m.primeFactors, 7 ≤ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    by_contra hlt
    have hp6 : p ≤ 6 := by omega
    interval_cases p
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
    · exact hnd2 hd
    · exact hnd3 hd
    · exact absurd hpr (by decide)
    · exact hnd5 hd
    · exact absurd hpr (by decide)
  have hM_card : (M * M).divisors.card = (2 * e2 + 1) * (2 * e3 + 1) * (2 * e5 + 1) := by
    dsimp only [M]
    rw [card_div_sq_mul_coprime h23_5, card_div_sq_mul_coprime hc23,
      card_div_sq_prime_pow (by decide), card_div_sq_prime_pow (by decide),
      card_div_sq_prime_pow (by decide)]
  have hk_card : (k * k).divisors.card = (2 * e2 + 1) * (2 * e3 + 1) * (2 * e5 + 1) * (m * m).divisors.card := by
    rw [← hkm, card_div_sq_mul_coprime hcop, hM_card]
  have hdiv2 : k / p2 = p3 * p5 * m := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) e2)
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)]
    symm
    calc p2 * (p3 * p5 * m) = M * m := by dsimp only [M]; ring
      _ = k := hkm
  have hdiv3 : k / p3 = p2 * p5 * m := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) e3)
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd k 3)]
    symm
    calc p3 * (p2 * p5 * m) = M * m := by dsimp only [M]; ring
      _ = k := hkm
  have hdiv5 : k / p5 = p2 * p3 * m := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 5) e5)
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd k 5)]
    symm
    calc p5 * (p2 * p3 * m) = M * m := by dsimp only [M]; ring
      _ = k := hkm
  have hc2' : ((k / p2) * (k / p2)).divisors.card = (2 * e3 + 1) * (2 * e5 + 1) * (m * m).divisors.card := by
    rw [hdiv2, card_div_sq_mul_coprime (hcop3.mul_left hcop5), card_div_sq_mul_coprime hc35,
      card_div_sq_prime_pow (by decide), card_div_sq_prime_pow (by decide)]
  have hc3' : ((k / p3) * (k / p3)).divisors.card = (2 * e2 + 1) * (2 * e5 + 1) * (m * m).divisors.card := by
    rw [hdiv3, card_div_sq_mul_coprime (hcop2.mul_left hcop5), card_div_sq_mul_coprime hc25,
      card_div_sq_prime_pow (by decide), card_div_sq_prime_pow (by decide)]
  have hc5' : ((k / p5) * (k / p5)).divisors.card = (2 * e2 + 1) * (2 * e3 + 1) * (m * m).divisors.card := by
    rw [hdiv5, card_div_sq_mul_coprime (hcop2.mul_left hcop3), card_div_sq_mul_coprime hc23,
      card_div_sq_prime_pow (by decide), card_div_sq_prime_pow (by decide)]
  exact ⟨hM_pos, hm_pos, hMdvd, hkm, hcop, hmin, hM_card, hk_card, hc2', hc3', hc5'⟩

private theorem ub14_bound (k : ℕ) (hk : 0 < k) :
    ub14_Dtot * (∑ d ∈ (k * k).divisors, min d (k * k / d)) ^ 4 ≤ ub14_Ctot * k ^ 5 := by
  obtain ⟨hM_pos, hm_pos, hMdvd, hkm, hcop, hmin, hM_card, hk_card, hc2, hc3, hc5⟩ := split235 k hk
  set e2 := k.factorization 2
  set e3 := k.factorization 3
  set e5 := k.factorization 5
  set M := 2 ^ e2 * 3 ^ e3 * 5 ^ e5
  set m := k / M
  set Ssum := ∑ d ∈ (k * k).divisors, min d (k * k / d)
  have hp2_ok := (checkSingleP_sound 1 4 2 5 14641 32 (by decide +kernel)).2
  have hp3_ok := (checkSingleP_sound 1 4 3 3 2401 27 (by decide +kernel)).2
  have hp5_ok := (checkSingleP_sound 1 4 5 2 25 1 (by decide +kernel)).2
  have h1p2 : Ssum ≤ 3 * k * ((2 * e3 + 1) * (2 * e5 + 1) * (m * m).divisors.card) := by
    have h := one_prime_divisor_bound k 2 hk (by decide); rw [hc2] at h; simpa [Ssum] using h
  have h1p3 : Ssum ≤ 2 * k * ((2 * e2 + 1) * (2 * e5 + 1) * (m * m).divisors.card) := by
    have h := one_prime_divisor_bound k 3 hk (by decide); rw [hc3] at h
    have h' : 2 * Ssum ≤ 4 * k * ((2 * e2 + 1) * (2 * e5 + 1) * (m * m).divisors.card) := by
      simpa [Ssum] using h
    exact Nat.le_of_mul_le_mul_left (by linarith only [h'] :
      2 * Ssum ≤ 2 * (2 * k * ((2 * e2 + 1) * (2 * e5 + 1) * (m * m).divisors.card))) (by decide)
  have h1p5 : 2 * Ssum ≤ 3 * k * ((2 * e2 + 1) * (2 * e3 + 1) * (m * m).divisors.card) := by
    have h := one_prime_divisor_bound k 5 hk (by decide); rw [hc5] at h
    have h' : 4 * Ssum ≤ 6 * k * ((2 * e2 + 1) * (2 * e3 + 1) * (m * m).divisors.card) := by
      simpa [Ssum] using h
    exact Nat.le_of_mul_le_mul_left (by linarith only [h'] :
      2 * (2 * Ssum) ≤ 2 * (3 * k * ((2 * e2 + 1) * (2 * e3 + 1) * (m * m).divisors.card))) (by decide)
  have hplain : Ssum ≤ k * ((2 * e2 + 1) * (2 * e3 + 1) * (2 * e5 + 1) * (m * m).divisors.card) := by
    have h := sum_min_le_card_mul k hk; rwa [hk_card] at h
  have hS_scale : ∀ mn md : ℕ, 0 < md → md * Ssum ≤ mn * k * (m * m).divisors.card →
      mn ^ 4 * ub14_Bden ≤ ub14_Bnum * md ^ 4 * M →
      ub14_Bden * Ssum ^ 4 ≤ ub14_Bnum * M * k ^ 4 * (m * m).divisors.card ^ 4 := by
    intro mn md hmd hle hcoef
    have hpow : md ^ 4 * Ssum ^ 4 ≤ mn ^ 4 * k ^ 4 * (m * m).divisors.card ^ 4 := by
      calc md ^ 4 * Ssum ^ 4 = (md * Ssum) ^ 4 := (mul_pow md Ssum 4).symm
        _ ≤ (mn * k * (m * m).divisors.card) ^ 4 := Nat.pow_le_pow_left hle 4
        _ = mn ^ 4 * k ^ 4 * (m * m).divisors.card ^ 4 := by rw [mul_pow, mul_pow]
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hmd 4)
    calc md ^ 4 * (ub14_Bden * Ssum ^ 4)
      _ = ub14_Bden * (md ^ 4 * Ssum ^ 4) := by ring
      _ ≤ ub14_Bden * (mn ^ 4 * k ^ 4 * (m * m).divisors.card ^ 4) := Nat.mul_le_mul_left _ hpow
      _ = (mn ^ 4 * ub14_Bden) * k ^ 4 * (m * m).divisors.card ^ 4 := by ring
      _ ≤ (ub14_Bnum * md ^ 4 * M) * k ^ 4 * (m * m).divisors.card ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef)
      _ = md ^ 4 * (ub14_Bnum * M * k ^ 4 * (m * m).divisors.card ^ 4) := by ring
  have hM_bound : ub14_Bden * Ssum ^ 4 ≤ ub14_Bnum * M * k ^ 4 * (m * m).divisors.card ^ 4 := by
    by_cases he2 : 8 ≤ e2
    · have h2 : 2 ^ 8 ≤ 2 ^ e2 := Nat.pow_le_pow_right (by decide) he2
      have h3 := hp3_ok e3; have h5 := hp5_ok e5
      simp only [one_mul] at h3 h5
      have hconst : 3 ^ 4 * (2401 * 25) * ub14_Bden ≤ ub14_Bnum * (2 ^ 8 * 27) := by decide
      have hSpow : Ssum ^ 4 ≤ 3 ^ 4 * (2 * e3 + 1) ^ 4 * (2 * e5 + 1) ^ 4 *
          k ^ 4 * (m * m).divisors.card ^ 4 := by
        have h1 : Ssum ≤ 3 * (2 * e3 + 1) * (2 * e5 + 1) * k * (m * m).divisors.card := by
          linarith only [h1p2]
        calc Ssum ^ 4 ≤ (3 * (2 * e3 + 1) * (2 * e5 + 1) * k * (m * m).divisors.card) ^ 4 :=
              Nat.pow_le_pow_left h1 4
          _ = 3 ^ 4 * (2 * e3 + 1) ^ 4 * (2 * e5 + 1) ^ 4 *
                k ^ 4 * (m * m).divisors.card ^ 4 := by repeat rw [mul_pow]
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 27)
      calc 27 * (ub14_Bden * Ssum ^ 4)
        _ ≤ 27 * (ub14_Bden * (3 ^ 4 * (2 * e3 + 1) ^ 4 * (2 * e5 + 1) ^ 4 *
              k ^ 4 * (m * m).divisors.card ^ 4)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSpow)
        _ = (3 ^ 4 * ub14_Bden) * ((27 * (2 * e3 + 1) ^ 4) * ((2 * e5 + 1) ^ 4)) *
              k ^ 4 * (m * m).divisors.card ^ 4 := by ring
        _ ≤ (3 ^ 4 * ub14_Bden) * ((2401 * 3 ^ e3) * (25 * 5 ^ e5)) *
              k ^ 4 * (m * m).divisors.card ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
              (Nat.mul_le_mul h3 h5)))
        _ = (3 ^ 4 * (2401 * 25) * ub14_Bden) * (3 ^ e3 * 5 ^ e5) *
              k ^ 4 * (m * m).divisors.card ^ 4 := by ring
        _ ≤ (ub14_Bnum * (2 ^ 8 * 27)) * (3 ^ e3 * 5 ^ e5) *
              k ^ 4 * (m * m).divisors.card ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hconst))
        _ = 27 * (ub14_Bnum * (2 ^ 8 * 3 ^ e3 * 5 ^ e5) *
              k ^ 4 * (m * m).divisors.card ^ 4) := by ring
        _ ≤ 27 * (ub14_Bnum * M * k ^ 4 * (m * m).divisors.card ^ 4) := by
            have hMge : 2 ^ 8 * 3 ^ e3 * 5 ^ e5 ≤ M := by
              dsimp only [M]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ hMge)))
    · by_cases he3 : 5 ≤ e3
      · have h3 : 3 ^ 5 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
        have h2 := hp2_ok e2; have h5 := hp5_ok e5
        simp only [one_mul] at h2 h5
        have hconst : 2 ^ 4 * (14641 * 25) * ub14_Bden ≤ ub14_Bnum * (3 ^ 5 * 32) := by decide
        have hSpow : Ssum ^ 4 ≤ 2 ^ 4 * (2 * e2 + 1) ^ 4 * (2 * e5 + 1) ^ 4 *
            k ^ 4 * (m * m).divisors.card ^ 4 := by
          have h1 : Ssum ≤ 2 * (2 * e2 + 1) * (2 * e5 + 1) * k * (m * m).divisors.card := by
            linarith only [h1p3]
          calc Ssum ^ 4 ≤ (2 * (2 * e2 + 1) * (2 * e5 + 1) * k * (m * m).divisors.card) ^ 4 :=
                Nat.pow_le_pow_left h1 4
            _ = 2 ^ 4 * (2 * e2 + 1) ^ 4 * (2 * e5 + 1) ^ 4 *
                  k ^ 4 * (m * m).divisors.card ^ 4 := by repeat rw [mul_pow]
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 32)
        calc 32 * (ub14_Bden * Ssum ^ 4)
          _ ≤ 32 * (ub14_Bden * (2 ^ 4 * (2 * e2 + 1) ^ 4 * (2 * e5 + 1) ^ 4 *
                k ^ 4 * (m * m).divisors.card ^ 4)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSpow)
          _ = (2 ^ 4 * ub14_Bden) * ((32 * (2 * e2 + 1) ^ 4) * ((2 * e5 + 1) ^ 4)) *
                k ^ 4 * (m * m).divisors.card ^ 4 := by ring
          _ ≤ (2 ^ 4 * ub14_Bden) * ((14641 * 2 ^ e2) * (25 * 5 ^ e5)) *
                k ^ 4 * (m * m).divisors.card ^ 4 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                (Nat.mul_le_mul h2 h5)))
          _ = (2 ^ 4 * (14641 * 25) * ub14_Bden) * (2 ^ e2 * 5 ^ e5) *
                k ^ 4 * (m * m).divisors.card ^ 4 := by ring
          _ ≤ (ub14_Bnum * (3 ^ 5 * 32)) * (2 ^ e2 * 5 ^ e5) *
                k ^ 4 * (m * m).divisors.card ^ 4 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hconst))
          _ = 32 * (ub14_Bnum * (2 ^ e2 * 3 ^ 5 * 5 ^ e5) *
                k ^ 4 * (m * m).divisors.card ^ 4) := by ring
          _ ≤ 32 * (ub14_Bnum * M * k ^ 4 * (m * m).divisors.card ^ 4) := by
              have hMge : 2 ^ e2 * 3 ^ 5 * 5 ^ e5 ≤ M := by
                dsimp only [M]
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left _ hMge)))
      · by_cases he5 : 4 ≤ e5
        · have h5 : 5 ^ 4 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5
          have h2 := hp2_ok e2; have h3 := hp3_ok e3
          simp only [one_mul] at h2 h3
          have hconst : 3 ^ 4 * (14641 * 2401) * ub14_Bden ≤ ub14_Bnum * (16 * 5 ^ 4 * (32 * 27)) := by decide
          have hSpow : 16 * Ssum ^ 4 ≤ 3 ^ 4 * (2 * e2 + 1) ^ 4 * (2 * e3 + 1) ^ 4 *
              k ^ 4 * (m * m).divisors.card ^ 4 := by
            have h1 : 2 * Ssum ≤ 3 * (2 * e2 + 1) * (2 * e3 + 1) * k * (m * m).divisors.card := by
              linarith only [h1p5]
            calc 16 * Ssum ^ 4 = (2 * Ssum) ^ 4 := by ring
              _ ≤ (3 * (2 * e2 + 1) * (2 * e3 + 1) * k * (m * m).divisors.card) ^ 4 :=
                  Nat.pow_le_pow_left h1 4
              _ = 3 ^ 4 * (2 * e2 + 1) ^ 4 * (2 * e3 + 1) ^ 4 *
                    k ^ 4 * (m * m).divisors.card ^ 4 := by repeat rw [mul_pow]
          apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16 * (32 * 27))
          calc (16 * (32 * 27)) * (ub14_Bden * Ssum ^ 4)
            _ = (32 * 27) * (ub14_Bden * (16 * Ssum ^ 4)) := by ring
            _ ≤ (32 * 27) * (ub14_Bden * (3 ^ 4 * (2 * e2 + 1) ^ 4 * (2 * e3 + 1) ^ 4 *
                  k ^ 4 * (m * m).divisors.card ^ 4)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSpow)
            _ = (3 ^ 4 * ub14_Bden) * ((32 * (2 * e2 + 1) ^ 4) * (27 * (2 * e3 + 1) ^ 4)) *
                  k ^ 4 * (m * m).divisors.card ^ 4 := by ring
            _ ≤ (3 ^ 4 * ub14_Bden) * ((14641 * 2 ^ e2) * (2401 * 3 ^ e3)) *
                  k ^ 4 * (m * m).divisors.card ^ 4 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul h2 h3)))
            _ = (3 ^ 4 * (14641 * 2401) * ub14_Bden) * (2 ^ e2 * 3 ^ e3) *
                  k ^ 4 * (m * m).divisors.card ^ 4 := by ring
            _ ≤ (ub14_Bnum * (16 * 5 ^ 4 * (32 * 27))) * (2 ^ e2 * 3 ^ e3) *
                  k ^ 4 * (m * m).divisors.card ^ 4 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hconst))
            _ = (16 * (32 * 27)) * (ub14_Bnum * (2 ^ e2 * 3 ^ e3 * 5 ^ 4) *
                  k ^ 4 * (m * m).divisors.card ^ 4) := by ring
            _ ≤ (16 * (32 * 27)) * (ub14_Bnum * M * k ^ 4 * (m * m).divisors.card ^ 4) := by
                have hMge : 2 ^ e2 * 3 ^ e3 * 5 ^ 4 ≤ M := by
                  dsimp only [M]; exact Nat.mul_le_mul_left _ h5
                exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_left _ hMge)))
        · have hbox : checkBox14 e2 e3 e5 = true := box14_all_ok e2 e3 e5 (by omega) (by omega) (by omega)
          unfold checkBox14 at hbox
          dsimp only at hbox
          split_ifs at hbox with c0 c1 c2 c3
          · exact hS_scale ((2 * e2 + 1) * (2 * e3 + 1) * (2 * e5 + 1)) 1 (by decide)
              (by linarith only [hplain]) (of_decide_eq_true c0)
          · exact hS_scale (3 * (2 * e3 + 1) * (2 * e5 + 1)) 1 (by decide)
              (by linarith only [h1p2]) (of_decide_eq_true c1)
          · exact hS_scale (2 * (2 * e2 + 1) * (2 * e5 + 1)) 1 (by decide)
              (by linarith only [h1p3]) (of_decide_eq_true c2)
          · exact hS_scale (3 * (2 * e2 + 1) * (2 * e3 + 1)) 2 (by decide)
              (by linarith only [h1p5]) (of_decide_eq_true c3)
          · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hbox
            obtain ⟨⟨⟨⟨hCnum, hsort⟩, hdvd_ds⟩, hlen_ds⟩, hchk_ds⟩ := hbox
            set Cnum := box14Cnum e2 e3 e5
            set ds := genDivs3 e2 e3 e5
            have hgeom := multi_prime_geom_bound k M Cnum 1000 ds hk hM_pos hMdvd hcop
              (isStrictSorted_pairwise ds hsort)
              (fun d hd => Nat.dvd_of_mod_eq_zero (hdvd_ds d hd))
              (hlen_ds.trans hM_card.symm) hchk_ds
            exact hS_scale Cnum 1000 (by decide) hgeom hCnum
  have hram_m := ramanujan_list_bound 1 4 7 ub14_Pmax ub14_Crest ub14_Drest ub14_ram
    (by decide +kernel) m hm_pos hmin
  have hDtot : ub14_Bden * ub14_Drest = ub14_Dtot := by decide
  have hCtot : ub14_Bnum * ub14_Crest = ub14_Ctot := by decide
  rw [← hDtot, ← hCtot]
  calc (ub14_Bden * ub14_Drest) * Ssum ^ 4
    _ = ub14_Drest * (ub14_Bden * Ssum ^ 4) := by ring
    _ ≤ ub14_Drest * (ub14_Bnum * M * k ^ 4 * (m * m).divisors.card ^ 4) :=
        Nat.mul_le_mul_left _ hM_bound
    _ = ub14_Bnum * M * k ^ 4 * (ub14_Drest * (m * m).divisors.card ^ 4) := by ring
    _ ≤ ub14_Bnum * M * k ^ 4 * (ub14_Crest * m ^ 1) := Nat.mul_le_mul_left _ hram_m
    _ = (ub14_Bnum * ub14_Crest) * (k ^ 4 * (M * m)) := by ring
    _ = (ub14_Bnum * ub14_Crest) * k ^ 5 := by rw [hkm]; ring

/-! ### Part 3C: Chunked Kronecker epoch verifier and soundness -/

private def checkPowTabAux (M SM wBM wR : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | r, val :: rest =>
    decide (val ^ M * wR ≤ SM * wBM * 2 ^ r) && checkPowTabAux M SM wBM wR (r + 1) rest

private lemma checkPowTabAux_sound (M SM wBM wR : ℕ) :
    ∀ (xs : List ℕ) (r0 : ℕ),
      checkPowTabAux M SM wBM wR r0 xs = true →
      ∀ i < xs.length, (xs.getD i 0) ^ M * wR ≤ SM * wBM * 2 ^ (r0 + i)
  | [], _, _, _, hi => by simp at hi
  | val :: rest, r0, h, i, hi => by
    simp only [checkPowTabAux, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      simpa [List.getD_cons_succ, show r0 + (j + 1) = r0 + 1 + j by omega] using
        checkPowTabAux_sound M SM wBM wR rest (r0 + 1) h.2 j hj

private def checkUB (ubId hi c : ℕ) : Bool :=
  decide (1 ≤ c) &&
  match ubId with
  | 0 => decide (ub14_Ctot * hi ≤ ub14_Dtot * (2 * c - 1) ^ 4)
  | 1 => decide (ub29_Ctot * hi ^ 2 ≤ ub29_Dtot * (2 * c - 1) ^ 9)
  | _ => decide (ub15_Ctot * hi ≤ ub15_Dtot * (2 * c - 1) ^ 5)

private lemma checkUB_sound (ubId hi c k : ℕ) (hk : 0 < k) (hkle : k ≤ hi)
    (hchk : checkUB ubId hi c = true) :
    (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k) := by
  simp only [checkUB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hc1, hub⟩ := hchk
  set Ssum := ∑ d ∈ (k * k).divisors, min d (k * k / d)
  have hfinish : Ssum ≤ (2 * c - 1) * k → Ssum + k ≤ 2 * (c * k) := by
    intro hle
    have h1 : (2 * c - 1) * k + k = 2 * (c * k) := by
      have : 2 * c - 1 + 1 = 2 * c := by omega
      calc (2 * c - 1) * k + k = (2 * c - 1 + 1) * k := by ring
        _ = 2 * c * k := by rw [this]
        _ = 2 * (c * k) := by ring
    omega
  apply hfinish
  match ubId with
  | 0 =>
    simp only [decide_eq_true_eq] at hub
    have h1 := ub14_bound k hk
    have hDpos : 0 < ub14_Dtot := by decide
    have hpow : ub14_Dtot * Ssum ^ 4 ≤ ub14_Dtot * ((2 * c - 1) * k) ^ 4 := by
      calc ub14_Dtot * Ssum ^ 4 ≤ ub14_Ctot * k ^ 5 := h1
        _ = (ub14_Ctot * k) * k ^ 4 := by ring
        _ ≤ (ub14_Ctot * hi) * k ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkle)
        _ ≤ (ub14_Dtot * (2 * c - 1) ^ 4) * k ^ 4 := Nat.mul_le_mul_right _ hub
        _ = ub14_Dtot * ((2 * c - 1) * k) ^ 4 := by rw [mul_pow]; ring
    exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (Nat.le_of_mul_le_mul_left hpow hDpos)
  | 1 =>
    simp only [decide_eq_true_eq] at hub
    have h1 := ub29_bound k hk
    have hDpos : 0 < ub29_Dtot := by decide
    have hpow : ub29_Dtot * Ssum ^ 9 ≤ ub29_Dtot * ((2 * c - 1) * k) ^ 9 := by
      calc ub29_Dtot * Ssum ^ 9 ≤ ub29_Ctot * k ^ 11 := h1
        _ = (ub29_Ctot * k ^ 2) * k ^ 9 := by ring
        _ ≤ (ub29_Ctot * hi ^ 2) * k ^ 9 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkle 2))
        _ ≤ (ub29_Dtot * (2 * c - 1) ^ 9) * k ^ 9 := Nat.mul_le_mul_right _ hub
        _ = ub29_Dtot * ((2 * c - 1) * k) ^ 9 := by rw [mul_pow]; ring
    exact (Nat.pow_le_pow_iff_left (by decide : 9 ≠ 0)).mp (Nat.le_of_mul_le_mul_left hpow hDpos)
  | _ + 2 =>
    simp only [decide_eq_true_eq] at hub
    have h1 := ub15_bound k hk
    have hDpos : 0 < ub15_Dtot := by decide
    have hpow : ub15_Dtot * Ssum ^ 5 ≤ ub15_Dtot * ((2 * c - 1) * k) ^ 5 := by
      calc ub15_Dtot * Ssum ^ 5 ≤ ub15_Ctot * k ^ 6 := h1
        _ = (ub15_Ctot * k) * k ^ 5 := by ring
        _ ≤ (ub15_Ctot * hi) * k ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkle)
        _ ≤ (ub15_Dtot * (2 * c - 1) ^ 5) * k ^ 5 := Nat.mul_le_mul_right _ hub
        _ = ub15_Dtot * ((2 * c - 1) * k) ^ 5 := by rw [mul_pow]; ring
    exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp (Nat.le_of_mul_le_mul_left hpow hDpos)

private def advanceL : List StepRec → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [], curL => curL
  | s :: rest, curL => advanceL rest (s.delta ++ curL)

private def checkStepsNat (B M S : ℕ) (curL : List (ℕ × ℕ × ℕ)) (curPoly : ℕ)
    (curB curR curT curCard curLo endHi : ℕ) : List StepRec → Bool
  | [] => decide (curLo = endHi)
  | s :: rest =>
    let nextL := s.delta ++ curL
    let nextPoly := applyDeltaNat B s.delta curPoly
    let nextB := prodB s.delta * curB
    let nextR := prodR M s.delta * curR
    let nextT := totalWt s.delta + curT
    let nextCard := divCard s.delta * curCard
    let wL := s.head ++ nextL
    let wPoly := applyDeltaNat B s.head nextPoly
    let wB := prodB s.head * nextB
    let wR := prodR M s.head * nextR
    let wT := totalWt s.head + nextT
    let wCard := divCard s.head * nextCard
    let winPoly := (wPoly / 2 ^ (B * s.winLo)) % 2 ^ (B * s.winLen)
    let sc := dpScoreSplit B wT M s.powTab 13 s.winLo s.winLen winPoly
    decide (s.lo = curLo) &&
    decide (wCard < 2 ^ B ∧ s.winLo + s.winLen ≤ wT + 1) &&
    validSpecFast wL &&
    wL.any (fun x => decide (x.2.1 % 2 = 1)) &&
    decide (0 < s.v ∧ (s.v - 1) * (s.v - 1) ≤ wB ∧ wB < s.v * s.v) &&
    decide (s.v ≤ s.lo ∧ 0 < s.q ∧ s.q * s.v ≤ s.lo) &&
    decide (s.powTab.length = M) &&
    checkPowTabAux M (S ^ M) (wB ^ M) wR 0 s.powTab &&
    (if s.isFix then decide (2 * S * (s.c * s.hi) ≤ s.q * sc)
     else decide (2 * S * (s.c * (s.q + 1) * s.v) ≤ s.q * sc)) &&
    checkUB s.ubId s.hi s.c &&
    checkStepsNat B M S nextL nextPoly nextB nextR nextT nextCard s.hi endHi rest

private def checkChunkNat (B M S : ℕ) (baseL : List (ℕ × ℕ × ℕ)) (steps : List StepRec)
    (start cnt lo hi : ℕ) : Bool :=
  let sub := (steps.drop start).take cnt
  let curL := advanceL (steps.take start) baseL
  checkStepsNat B M S curL (applyDeltaNat B curL 1) (prodB curL) (prodR M curL)
    (totalWt curL) (divCard curL) lo hi sub

private lemma checkStepsNat_sound (B M S : ℕ) (hM : 0 < M) (hS : 0 < S) :
    ∀ (steps : List StepRec) (curL : List (ℕ × ℕ × ℕ)) (curPoly : ℕ)
      (curB curR curT curCard curLo endHi : ℕ),
      curPoly = dpPolyNat B curL → curB = prodB curL → curR = prodR M curL →
      curT = totalWt curL → curCard = divCard curL →
      checkStepsNat B M S curL curPoly curB curR curT curCard curLo endHi steps = true →
      ∀ k : ℕ, 0 < k → curLo ≤ k → k < endHi →
        ∃ B0 c : ℕ, 0 < B0 ∧ B0.sqrt + 1 ≤ k ∧ c * k ≤ (k / (B0.sqrt + 1)) * S1 B0 ∧
          (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k)
  | [], _, _, _, _, _, _, curLo, endHi, _, _, _, _, _, hchk, k, _, hlo, hhi => by
    simp only [checkStepsNat, decide_eq_true_eq] at hchk
    omega
  | s :: rest, curL, curPoly, curB, curR, curT, curCard, curLo, endHi,
      hPoly, hB, hR, hT, hCard, hchk, k, hk, hlo, hhi => by
    simp only [checkStepsNat, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hEqLo, hWinCard⟩, hVbool⟩, hOddB⟩, hSqrtB⟩, hQvB⟩, hLenTab⟩, hPowTab⟩, hScaleB⟩, hUB⟩, hRec⟩ := hchk
    have hNextPoly : applyDeltaNat B s.delta curPoly = dpPolyNat B (s.delta ++ curL) := by
      rw [hPoly, dpPolyNat_append]
    have hNextB : prodB s.delta * curB = prodB (s.delta ++ curL) := by
      rw [hB, prodB_append]
    have hNextR : prodR M s.delta * curR = prodR M (s.delta ++ curL) := by
      rw [hR, prodR_append]
    have hNextT : totalWt s.delta + curT = totalWt (s.delta ++ curL) := by
      rw [hT, totalWt_append]
    have hNextCard : divCard s.delta * curCard = divCard (s.delta ++ curL) := by
      rw [hCard, divCard_append]
    by_cases hlt : k < s.hi
    · set wL := s.head ++ (s.delta ++ curL)
      have hwPoly : applyDeltaNat B s.head (applyDeltaNat B s.delta curPoly) = dpPolyNat B wL := by
        rw [hNextPoly, ← dpPolyNat_append]
      have hwB : prodB s.head * (prodB s.delta * curB) = prodB wL := by
        rw [hNextB, ← prodB_append]
      have hwR : prodR M s.head * (prodR M s.delta * curR) = prodR M wL := by
        rw [hNextR, ← prodR_append]
      have hwT : totalWt s.head + (totalWt s.delta + curT) = totalWt wL := by
        rw [hNextT, ← totalWt_append]
      have hwCard : divCard s.head * (divCard s.delta * curCard) = divCard wL := by
        rw [hNextCard, ← divCard_append]
      have hV := validSpecFast_sound wL hVbool
      obtain ⟨hcard_lt, hwin_le⟩ := of_decide_eq_true hWinCard
      rw [hwCard] at hcard_lt
      rw [hwT] at hwin_le
      have hOdd : ∃ x ∈ wL, Odd x.2.1 := by
        obtain ⟨x, hx, hmod⟩ := List.any_eq_true.mp hOddB
        have hm := of_decide_eq_true hmod
        exact ⟨x, hx, ⟨x.2.1 / 2, by omega⟩⟩
      have hlo_eq : s.lo = curLo := of_decide_eq_true hEqLo
      obtain ⟨hv_pos, hv_lo, hv_hi⟩ := of_decide_eq_true hSqrtB
      obtain ⟨hv_le, hq_pos, hqv_le⟩ := of_decide_eq_true hQvB
      have hlen_eq : s.powTab.length = M := of_decide_eq_true hLenTab
      have hv_sqrt : (prodB wL).sqrt + 1 = s.v := by
        rw [← hwB]
        have hlt_v : (prodB s.head * (prodB s.delta * curB)).sqrt < s.v := Nat.sqrt_lt.mpr hv_hi
        have hle_v : s.v - 1 ≤ (prodB s.head * (prodB s.delta * curB)).sqrt := Nat.le_sqrt.mpr hv_lo
        omega
      have htab_all : ∀ r < M, (s.powTab.getD r 0) ^ M * prodR M wL ≤
          S ^ M * (prodB wL) ^ M * 2 ^ r := by
        intro r hr
        have h1 := checkPowTabAux_sound M (S ^ M) ((prodB s.head * (prodB s.delta * curB)) ^ M)
          (prodR M s.head * (prodR M s.delta * curR)) s.powTab 0 hPowTab r (hlen_eq.symm ▸ hr)
        simpa only [zero_add, hwB, hwR] using h1
      have hsc_le : dpScoreSplit B (totalWt s.head + (totalWt s.delta + curT)) M s.powTab 13
          s.winLo s.winLen
          ((applyDeltaNat B s.head (applyDeltaNat B s.delta curPoly) / 2 ^ (B * s.winLo)) %
            2 ^ (B * s.winLen)) ≤ 2 * S * S1 (prodB wL) := by
        rw [hwT, hwPoly]
        exact dp_window_S1_lower B wL M S 13 s.winLo s.winLen s.powTab hV hOdd hM hcard_lt hwin_le htab_all
      have hq_le_div : s.q ≤ k / s.v :=
        (Nat.le_div_iff_mul_le hv_pos).mpr (hqv_le.trans (hlo_eq.symm ▸ hlo))
      have hscale : s.c * k ≤ (k / s.v) * S1 (prodB wL) := by
        have h2S_pos : 0 < 2 * S := by omega
        split_ifs at hScaleB with hfix
        · have hsf := of_decide_eq_true hScaleB
          apply Nat.le_of_mul_le_mul_left _ h2S_pos
          calc 2 * S * (s.c * k)
            _ ≤ 2 * S * (s.c * s.hi) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlt.le)
            _ ≤ s.q * dpScoreSplit B (totalWt s.head + (totalWt s.delta + curT)) M s.powTab 13
                  s.winLo s.winLen
                  ((applyDeltaNat B s.head (applyDeltaNat B s.delta curPoly) / 2 ^ (B * s.winLo)) %
                    2 ^ (B * s.winLen)) := hsf
            _ ≤ s.q * (2 * S * S1 (prodB wL)) := Nat.mul_le_mul_left _ hsc_le
            _ ≤ (k / s.v) * (2 * S * S1 (prodB wL)) := Nat.mul_le_mul_right _ hq_le_div
            _ = 2 * S * ((k / s.v) * S1 (prodB wL)) := by ring
        · have hsg := of_decide_eq_true hScaleB
          have hrem : k < (k / s.v + 1) * s.v := by
            have h1 := Nat.div_add_mod k s.v
            have h2 := Nat.mod_lt k hv_pos
            linarith only [h1, h2]
          have hq_ratio : s.q * k ≤ (s.q + 1) * (k / s.v) * s.v := by nlinarith only [hq_le_div, hrem]
          have hpos_f : 0 < 2 * S * s.q := Nat.mul_pos h2S_pos hq_pos
          apply Nat.le_of_mul_le_mul_left _ hpos_f
          calc 2 * S * s.q * (s.c * k)
            _ = 2 * S * s.c * (s.q * k) := by ring
            _ ≤ 2 * S * s.c * ((s.q + 1) * (k / s.v) * s.v) := Nat.mul_le_mul_left _ hq_ratio
            _ = (k / s.v) * (2 * S * (s.c * (s.q + 1) * s.v)) := by ring
            _ ≤ (k / s.v) * (s.q * dpScoreSplit B (totalWt s.head + (totalWt s.delta + curT)) M s.powTab 13
                  s.winLo s.winLen
                  ((applyDeltaNat B s.head (applyDeltaNat B s.delta curPoly) / 2 ^ (B * s.winLo)) %
                    2 ^ (B * s.winLen))) := Nat.mul_le_mul_left _ hsg
            _ ≤ (k / s.v) * (s.q * (2 * S * S1 (prodB wL))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsc_le)
            _ = 2 * S * s.q * ((k / s.v) * S1 (prodB wL)) := by ring
      refine ⟨prodB wL, s.c, prodB_pos wL hV, ?_, ?_, checkUB_sound s.ubId s.hi s.c k hk hlt.le hUB⟩
      · rw [hv_sqrt]; exact hv_le.trans (hlo_eq.symm ▸ hlo)
      · rwa [hv_sqrt]
    · exact checkStepsNat_sound B M S hM hS rest (s.delta ++ curL) (applyDeltaNat B s.delta curPoly)
        (prodB s.delta * curB) (prodR M s.delta * curR) (totalWt s.delta + curT)
        (divCard s.delta * curCard) s.hi endHi
        hNextPoly hNextB hNextR hNextT hNextCard hRec k hk (Nat.le_of_not_lt hlt) hhi

private lemma checkChunkNat_sound (B M S : ℕ) (hM : 0 < M) (hS : 0 < S)
    (baseL : List (ℕ × ℕ × ℕ)) (steps : List StepRec) (start cnt lo hi : ℕ)
    (hchk : checkChunkNat B M S baseL steps start cnt lo hi = true) :
    ∀ k : ℕ, 0 < k → lo ≤ k → k < hi →
      ∃ B0 c : ℕ, 0 < B0 ∧ B0.sqrt + 1 ≤ k ∧ c * k ≤ (k / (B0.sqrt + 1)) * S1 B0 ∧
        (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k) :=
  checkStepsNat_sound B M S hM hS ((steps.drop start).take cnt)
    (advanceL (steps.take start) baseL)
    (applyDeltaNat B (advanceL (steps.take start) baseL) 1)
    (prodB (advanceL (steps.take start) baseL))
    (prodR M (advanceL (steps.take start) baseL))
    (totalWt (advanceL (steps.take start) baseL))
    (divCard (advanceL (steps.take start) baseL))
    lo hi (applyDeltaNat_one B _) rfl rfl rfl rfl hchk

private lemma chain_range {P : ℕ → Prop} {a b c : ℕ}
    (h1 : ∀ k, a ≤ k → k < b → P k) (h2 : ∀ k, b ≤ k → k < c → P k) :
    ∀ k, a ≤ k → k < c → P k := fun k ha hc =>
  if h : k < b then h1 k ha h else h2 k (Nat.le_of_not_lt h) hc

private lemma ep1_c0 : checkChunkNat 56 16 4096 ep1_base ep1_steps 0 4 (2 ^ 88) (1222535813719987159070632337) = true := by
  decide +kernel

private lemma ep1_c1 : checkChunkNat 56 16 4096 ep1_base ep1_steps 4 4 (1222535813719987159070632337) (5908455017612465896313023012) = true := by
  decide +kernel

private lemma ep1_c2 : checkChunkNat 56 16 4096 ep1_base ep1_steps 8 4 (5908455017612465896313023012) (30646871557869085359952962184) = true := by
  decide +kernel

private lemma ep1_c3 : checkChunkNat 56 16 4096 ep1_base ep1_steps 12 4 (30646871557869085359952962184) (188766226019940235096832521580) = true := by
  decide +kernel

private lemma ep1_c4 : checkChunkNat 56 16 4096 ep1_base ep1_steps 16 4 (188766226019940235096832521580) (1501313020386687417526787241561) = true := by
  decide +kernel

private lemma ep1_c5 : checkChunkNat 56 16 4096 ep1_base ep1_steps 20 4 (1501313020386687417526787241561) (17344099392619045119550049363659) = true := by
  decide +kernel

private lemma ep1_c6 : checkChunkNat 56 16 4096 ep1_base ep1_steps 24 4 (17344099392619045119550049363659) (485694857321366497847242106696190) = true := by
  decide +kernel

private lemma ep1_c7 : checkChunkNat 56 16 4096 ep1_base ep1_steps 28 4 (485694857321366497847242106696190) (26565900657168531590602128902263731) = true := by
  decide +kernel

private lemma ep1_c8 : checkChunkNat 56 16 4096 ep1_base ep1_steps 32 4 (26565900657168531590602128902263731) (5525468918915486742450325272039809830) = true := by
  decide +kernel

private lemma ep1_c9 : checkChunkNat 56 16 4096 ep1_base ep1_steps 36 4 (5525468918915486742450325272039809830) (3718881590970294533050275055970438760728) = true := by
  decide +kernel

private lemma ep1_c10 : checkChunkNat 56 16 4096 ep1_base ep1_steps 40 4 (3718881590970294533050275055970438760728) (7711104907379969650299456867359139572533183) = true := by
  decide +kernel

private lemma ep1_c11 : checkChunkNat 56 16 4096 ep1_base ep1_steps 44 2 (7711104907379969650299456867359139572533183) (356811923176489970264571492362373784095686656) = true := by
  decide +kernel

private lemma ep2_c0 : checkChunkNat 80 16 4096 ep2_base ep2_steps 0 2 (356811923176489970264571492362373784095686656) (29781429974046725189209506612244341918514644001) = true := by
  decide +kernel

private lemma ep2_c1 : checkChunkNat 80 16 4096 ep2_base ep2_steps 2 2 (29781429974046725189209506612244341918514644001) (1276371078249754630789929517219757604068704633000) = true := by
  decide +kernel

private lemma ep2_c2 : checkChunkNat 80 16 4096 ep2_base ep2_steps 4 2 (1276371078249754630789929517219757604068704633000) (199118142688719895469064520477190521552414179109424) = true := by
  decide +kernel

private lemma ep2_c3 : checkChunkNat 80 16 4096 ep2_base ep2_steps 6 2 (199118142688719895469064520477190521552414179109424) (20743684656731034910768488957377052916177740827976926) = true := by
  decide +kernel

private lemma ep2_c4 : checkChunkNat 80 16 4096 ep2_base ep2_steps 8 2 (20743684656731034910768488957377052916177740827976926) (1123390837880972180107068858180456199010027463989570464) = true := by
  decide +kernel

private lemma ep2_c5 : checkChunkNat 80 16 4096 ep2_base ep2_steps 10 2 (1123390837880972180107068858180456199010027463989570464) (448438904514410224455144735805784597021170772043125595589) = true := by
  decide +kernel

private lemma ep2_c6 : checkChunkNat 80 16 4096 ep2_base ep2_steps 12 2 (448438904514410224455144735805784597021170772043125595589) (13460903594353407980037446883986808515685285789249720310851) = true := by
  decide +kernel

private lemma ep2_c7 : checkChunkNat 80 16 4096 ep2_base ep2_steps 14 2 (13460903594353407980037446883986808515685285789249720310851) (26366328783724980856918141620163443828133618794170072729969481) = true := by
  decide +kernel

private lemma ep2_c8 : checkChunkNat 80 16 4096 ep2_base ep2_steps 16 2 (26366328783724980856918141620163443828133618794170072729969481) (239689183904931082515493289962852890942606300036821265315304314208) = true := by
  decide +kernel

private lemma ep2_c9 : checkChunkNat 80 16 4096 ep2_base ep2_steps 18 2 (239689183904931082515493289962852890942606300036821265315304314208) (8164274155423528649852511056373625779102151371025208766779063596192929) = true := by
  decide +kernel

private lemma ep2_c10 : checkChunkNat 80 16 4096 ep2_base ep2_steps 20 2 (8164274155423528649852511056373625779102151371025208766779063596192929) (1805983018432203667843160067019818731855225716949345515157428345170474918086) = true := by
  decide +kernel

private lemma ep2_c11 : checkChunkNat 80 16 4096 ep2_base ep2_steps 22 1 (1805983018432203667843160067019818731855225716949345515157428345170474918086) (57896044618658097711785492504343953926634992332820282019728792003956564819968) = true := by
  decide +kernel

private lemma ep3_c0 : checkChunkNat 128 8 4096 ep3_base ep3_steps 0 2 (57896044618658097711785492504343953926634992332820282019728792003956564819968) (2972199696301397772971648143219959451621464381770274057937393897301557981633456926) = true := by
  decide +kernel

private lemma ep3_c1 : checkChunkNat 128 8 4096 ep3_base ep3_steps 2 2 (2972199696301397772971648143219959451621464381770274057937393897301557981633456926) (5207213928183468079780429020773014517232879446483506569790994990626309672082526726142103) = true := by
  decide +kernel

private lemma ep3_c2 : checkChunkNat 128 8 4096 ep3_base ep3_steps 4 2 (5207213928183468079780429020773014517232879446483506569790994990626309672082526726142103) (161444035482680496544453263721812864582222985751615460347623488933896681162266476075560280127172) = true := by
  decide +kernel

private lemma ep3_c3 : checkChunkNat 128 8 4096 ep3_base ep3_steps 6 2 (161444035482680496544453263721812864582222985751615460347623488933896681162266476075560280127172) (777764501215003070011000208157842298750489880432611335402038641845198317502236579768993756183592227145776) = true := by
  decide +kernel

private lemma ep3_c4 : checkChunkNat 128 8 4096 ep3_base ep3_steps 8 2 (777764501215003070011000208157842298750489880432611335402038641845198317502236579768993756183592227145776) (92822633576234320850141844151882013055762251863356106285007341843050963787343082155150428371515739713264813496530712) = true := by
  decide +kernel

private lemma ep3_c5 : checkChunkNat 128 8 4096 ep3_base ep3_steps 10 2 (92822633576234320850141844151882013055762251863356106285007341843050963787343082155150428371515739713264813496530712) (6370476669592598376125494029251668486920607643092122086952897433296541868698361250068718829263976704699841483971817201044866514621) = true := by
  decide +kernel

private lemma ep3_c6 : checkChunkNat 128 8 4096 ep3_base ep3_steps 12 1 (6370476669592598376125494029251668486920607643092122086952897433296541868698361250068718829263976704699841483971817201044866514621) (2 ^ 440) = true := by
  decide +kernel

private abbrev Goal (k : ℕ) : Prop :=
  ∃ B c : ℕ, 0 < B ∧ B.sqrt + 1 ≤ k ∧ c * k ≤ (k / (B.sqrt + 1)) * S1 B ∧
    (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k)

private theorem main_cover : ∀ k : ℕ, 2 ^ 88 ≤ k → k < 2 ^ 440 → Goal k := by
  have hc0 : ∀ k, 2 ^ 88 ≤ k → k < 1222535813719987159070632337 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 0 4 (2 ^ 88) (1222535813719987159070632337) ep1_c0 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc1 : ∀ k, 1222535813719987159070632337 ≤ k → k < 5908455017612465896313023012 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 4 4 (1222535813719987159070632337) (5908455017612465896313023012) ep1_c1 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc2 : ∀ k, 5908455017612465896313023012 ≤ k → k < 30646871557869085359952962184 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 8 4 (5908455017612465896313023012) (30646871557869085359952962184) ep1_c2 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc3 : ∀ k, 30646871557869085359952962184 ≤ k → k < 188766226019940235096832521580 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 12 4 (30646871557869085359952962184) (188766226019940235096832521580) ep1_c3 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc4 : ∀ k, 188766226019940235096832521580 ≤ k → k < 1501313020386687417526787241561 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 16 4 (188766226019940235096832521580) (1501313020386687417526787241561) ep1_c4 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc5 : ∀ k, 1501313020386687417526787241561 ≤ k → k < 17344099392619045119550049363659 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 20 4 (1501313020386687417526787241561) (17344099392619045119550049363659) ep1_c5 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc6 : ∀ k, 17344099392619045119550049363659 ≤ k → k < 485694857321366497847242106696190 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 24 4 (17344099392619045119550049363659) (485694857321366497847242106696190) ep1_c6 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc7 : ∀ k, 485694857321366497847242106696190 ≤ k → k < 26565900657168531590602128902263731 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 28 4 (485694857321366497847242106696190) (26565900657168531590602128902263731) ep1_c7 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc8 : ∀ k, 26565900657168531590602128902263731 ≤ k → k < 5525468918915486742450325272039809830 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 32 4 (26565900657168531590602128902263731) (5525468918915486742450325272039809830) ep1_c8 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc9 : ∀ k, 5525468918915486742450325272039809830 ≤ k → k < 3718881590970294533050275055970438760728 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 36 4 (5525468918915486742450325272039809830) (3718881590970294533050275055970438760728) ep1_c9 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc10 : ∀ k, 3718881590970294533050275055970438760728 ≤ k → k < 7711104907379969650299456867359139572533183 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 40 4 (3718881590970294533050275055970438760728) (7711104907379969650299456867359139572533183) ep1_c10 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc11 : ∀ k, 7711104907379969650299456867359139572533183 ≤ k → k < 356811923176489970264571492362373784095686656 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 56 16 4096 (by decide) (by decide) ep1_base ep1_steps 44 2 (7711104907379969650299456867359139572533183) (356811923176489970264571492362373784095686656) ep1_c11 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc12 : ∀ k, 356811923176489970264571492362373784095686656 ≤ k → k < 29781429974046725189209506612244341918514644001 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 0 2 (356811923176489970264571492362373784095686656) (29781429974046725189209506612244341918514644001) ep2_c0 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc13 : ∀ k, 29781429974046725189209506612244341918514644001 ≤ k → k < 1276371078249754630789929517219757604068704633000 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 2 2 (29781429974046725189209506612244341918514644001) (1276371078249754630789929517219757604068704633000) ep2_c1 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc14 : ∀ k, 1276371078249754630789929517219757604068704633000 ≤ k → k < 199118142688719895469064520477190521552414179109424 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 4 2 (1276371078249754630789929517219757604068704633000) (199118142688719895469064520477190521552414179109424) ep2_c2 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc15 : ∀ k, 199118142688719895469064520477190521552414179109424 ≤ k → k < 20743684656731034910768488957377052916177740827976926 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 6 2 (199118142688719895469064520477190521552414179109424) (20743684656731034910768488957377052916177740827976926) ep2_c3 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc16 : ∀ k, 20743684656731034910768488957377052916177740827976926 ≤ k → k < 1123390837880972180107068858180456199010027463989570464 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 8 2 (20743684656731034910768488957377052916177740827976926) (1123390837880972180107068858180456199010027463989570464) ep2_c4 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc17 : ∀ k, 1123390837880972180107068858180456199010027463989570464 ≤ k → k < 448438904514410224455144735805784597021170772043125595589 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 10 2 (1123390837880972180107068858180456199010027463989570464) (448438904514410224455144735805784597021170772043125595589) ep2_c5 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc18 : ∀ k, 448438904514410224455144735805784597021170772043125595589 ≤ k → k < 13460903594353407980037446883986808515685285789249720310851 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 12 2 (448438904514410224455144735805784597021170772043125595589) (13460903594353407980037446883986808515685285789249720310851) ep2_c6 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc19 : ∀ k, 13460903594353407980037446883986808515685285789249720310851 ≤ k → k < 26366328783724980856918141620163443828133618794170072729969481 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 14 2 (13460903594353407980037446883986808515685285789249720310851) (26366328783724980856918141620163443828133618794170072729969481) ep2_c7 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc20 : ∀ k, 26366328783724980856918141620163443828133618794170072729969481 ≤ k → k < 239689183904931082515493289962852890942606300036821265315304314208 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 16 2 (26366328783724980856918141620163443828133618794170072729969481) (239689183904931082515493289962852890942606300036821265315304314208) ep2_c8 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc21 : ∀ k, 239689183904931082515493289962852890942606300036821265315304314208 ≤ k → k < 8164274155423528649852511056373625779102151371025208766779063596192929 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 18 2 (239689183904931082515493289962852890942606300036821265315304314208) (8164274155423528649852511056373625779102151371025208766779063596192929) ep2_c9 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc22 : ∀ k, 8164274155423528649852511056373625779102151371025208766779063596192929 ≤ k → k < 1805983018432203667843160067019818731855225716949345515157428345170474918086 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 20 2 (8164274155423528649852511056373625779102151371025208766779063596192929) (1805983018432203667843160067019818731855225716949345515157428345170474918086) ep2_c10 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc23 : ∀ k, 1805983018432203667843160067019818731855225716949345515157428345170474918086 ≤ k → k < 57896044618658097711785492504343953926634992332820282019728792003956564819968 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 80 16 4096 (by decide) (by decide) ep2_base ep2_steps 22 1 (1805983018432203667843160067019818731855225716949345515157428345170474918086) (57896044618658097711785492504343953926634992332820282019728792003956564819968) ep2_c11 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc24 : ∀ k, 57896044618658097711785492504343953926634992332820282019728792003956564819968 ≤ k → k < 2972199696301397772971648143219959451621464381770274057937393897301557981633456926 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 128 8 4096 (by decide) (by decide) ep3_base ep3_steps 0 2 (57896044618658097711785492504343953926634992332820282019728792003956564819968) (2972199696301397772971648143219959451621464381770274057937393897301557981633456926) ep3_c0 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc25 : ∀ k, 2972199696301397772971648143219959451621464381770274057937393897301557981633456926 ≤ k → k < 5207213928183468079780429020773014517232879446483506569790994990626309672082526726142103 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 128 8 4096 (by decide) (by decide) ep3_base ep3_steps 2 2 (2972199696301397772971648143219959451621464381770274057937393897301557981633456926) (5207213928183468079780429020773014517232879446483506569790994990626309672082526726142103) ep3_c1 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc26 : ∀ k, 5207213928183468079780429020773014517232879446483506569790994990626309672082526726142103 ≤ k → k < 161444035482680496544453263721812864582222985751615460347623488933896681162266476075560280127172 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 128 8 4096 (by decide) (by decide) ep3_base ep3_steps 4 2 (5207213928183468079780429020773014517232879446483506569790994990626309672082526726142103) (161444035482680496544453263721812864582222985751615460347623488933896681162266476075560280127172) ep3_c2 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc27 : ∀ k, 161444035482680496544453263721812864582222985751615460347623488933896681162266476075560280127172 ≤ k → k < 777764501215003070011000208157842298750489880432611335402038641845198317502236579768993756183592227145776 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 128 8 4096 (by decide) (by decide) ep3_base ep3_steps 6 2 (161444035482680496544453263721812864582222985751615460347623488933896681162266476075560280127172) (777764501215003070011000208157842298750489880432611335402038641845198317502236579768993756183592227145776) ep3_c3 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc28 : ∀ k, 777764501215003070011000208157842298750489880432611335402038641845198317502236579768993756183592227145776 ≤ k → k < 92822633576234320850141844151882013055762251863356106285007341843050963787343082155150428371515739713264813496530712 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 128 8 4096 (by decide) (by decide) ep3_base ep3_steps 8 2 (777764501215003070011000208157842298750489880432611335402038641845198317502236579768993756183592227145776) (92822633576234320850141844151882013055762251863356106285007341843050963787343082155150428371515739713264813496530712) ep3_c4 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc29 : ∀ k, 92822633576234320850141844151882013055762251863356106285007341843050963787343082155150428371515739713264813496530712 ≤ k → k < 6370476669592598376125494029251668486920607643092122086952897433296541868698361250068718829263976704699841483971817201044866514621 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 128 8 4096 (by decide) (by decide) ep3_base ep3_steps 10 2 (92822633576234320850141844151882013055762251863356106285007341843050963787343082155150428371515739713264813496530712) (6370476669592598376125494029251668486920607643092122086952897433296541868698361250068718829263976704699841483971817201044866514621) ep3_c5 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  have hc30 : ∀ k, 6370476669592598376125494029251668486920607643092122086952897433296541868698361250068718829263976704699841483971817201044866514621 ≤ k → k < 2 ^ 440 → Goal k :=
    fun k hlo hhi => checkChunkNat_sound 128 8 4096 (by decide) (by decide) ep3_base ep3_steps 12 1 (6370476669592598376125494029251668486920607643092122086952897433296541868698361250068718829263976704699841483971817201044866514621) (2 ^ 440) ep3_c6 k (lt_of_lt_of_le (by positivity) hlo) hlo hhi
  exact chain_range hc0 (chain_range hc1 (chain_range hc2 (chain_range hc3 (chain_range hc4 (chain_range hc5 (chain_range hc6 (chain_range hc7 (chain_range hc8 (chain_range hc9 (chain_range hc10 (chain_range hc11 (chain_range hc12 (chain_range hc13 (chain_range hc14 (chain_range hc15 (chain_range hc16 (chain_range hc17 (chain_range hc18 (chain_range hc19 (chain_range hc20 (chain_range hc21 (chain_range hc22 (chain_range hc23 (chain_range hc24 (chain_range hc25 (chain_range hc26 (chain_range hc27 (chain_range hc28 (chain_range hc29 (hc30))))))))))))))))))))))))))))))

end OMA.P_oeis_a141406_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a141406_R2_H2_R1.H1 :=
  fun k hk88 hk440 _ _ => OMA.P_oeis_a141406_R2_H2_R1_H1.main_cover k hk88 hk440
