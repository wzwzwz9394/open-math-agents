import OMAReductions.R_oeis_a306238_R1

/-!
# Prime residue tests for the least odd factorial quotient

Reduction oeis-a306238.R1.H2.R2. Source: https://oeis.org/A306238
Credit: @MonMothma1ABY.
The earlier R1 of this step uses a conjectural bound of 3n. Here we prove
an unconditional logarithmic bound and remove all smooth candidates.
We reprove the quadratic band estimate of @wesleyfei1, note #909328.
The use of Wilson residues was suggested in @thematthewdunlop-cpu's
notes #162697 and #162795. The proofs below are independent.

If j * 2^b precedes the minimum k, the bottom b+1 bits of n! / j vanish.
For each d ≤ D < 2^(b+1), apply this at j = p*d. The resulting remainders
are all the same small integer, n! mod p. It must be divisible by
2^(b+1) times lcm(1,...,D). At a prime p above n this integer is nonzero.
Bertrand and the exponential lower bound for the lcm now bound k.
Prime valuations and a finite certificate leave only k = p*m with p > n
prime and a small multiplier m. Dividing the natural quotient n! / p by m has zero remainder precisely
when m is a power of two.

The two open questions involve only residues at primes. W(q) is the least
nonnegative representative of the signed reciprocal of the gap factorial.
A witness q,D,b violates one required divisibility before the candidate.
Taking D=1 and b=0 asks for an odd residue. Larger parameters can give
an obstruction even at an even residue.
-/

-- uses note #909328
namespace OMA.R_oeis_a306238_R1_H2_R2
open OMA.S_oeis_a306238

/-- Power-of-two multipliers, with the exceptional residue m modulo 2m. -/
def H1 : Prop :=
  ∀ n : ℕ, 224 ≤ n →
    let W (q : ℕ) := ((-1 : ZMod q)^(q-n) * ((q-1-n).factorial : ZMod q)⁻¹).val
    ∀ p m : ℕ, p.Prime → n < p → 2 ≤ m → 4*m < n →
      m < 2*(Nat.log 2 n+2)^2 → p*m ≤ 2*n*(Nat.log 2 n+2)^2 →
      (∃ a : ℕ, m = 2^(a+1)) → 2*m ∣ m + W p →
      (∀ D b : ℕ, 0 < D → D < 2^(b+1) → D * 2^b < m →
        2^(b+1) * Nat.lcmUpto D ∣ W p) →
      ∃ q D b : ℕ, q.Prime ∧ n < q ∧ 0 < D ∧ D < 2^(b+1) ∧
        2^(b+1) ≤ n ∧ q * D * 2^b < p*m ∧ ¬ 2^(b+1) * Nat.lcmUpto D ∣ W q

/-- Multipliers with an odd factor and a strictly positive remainder s. -/
def H2 : Prop :=
  ∀ n : ℕ, 224 ≤ n →
    let W (q : ℕ) := ((-1 : ZMod q)^(q-n) * ((q-1-n).factorial : ZMod q)⁻¹).val
    ∀ p m : ℕ, p.Prime → n < p → 2 ≤ m → 4*m < n →
      m < 2*(Nat.log 2 n+2)^2 → p*m ≤ 2*n*(Nat.log 2 n+2)^2 →
      (∀ a : ℕ, m ≠ 2^a) →
      (∃ s : ℕ, 0 < s ∧ s < m ∧ 2*m ∣ p*(m+s) + W p) →
      (∀ D b : ℕ, 0 < D → D < 2^(b+1) → D * 2^b < m →
        2^(b+1) * Nat.lcmUpto D ∣ W p) →
      ∃ q D b : ℕ, q.Prime ∧ n < q ∧ 0 < D ∧ D < 2^(b+1) ∧
        2^(b+1) ≤ n ∧ q * D * 2^b < p*m ∧ ¬ 2^(b+1) * Nat.lcmUpto D ∣ W q

lemma earlier_even {n k j : ℕ} (h : IsLeastOddQuotient n k) (hj : 0 < j)
    (hlt : j < k) : 2 ∣ n.factorial / j :=
  even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (fun ho => (not_le.mpr hlt) (h.2.2 j hj ho)))

lemma earlier_bits {n k j b : ℕ} (h : IsLeastOddQuotient n k) (hj : 0 < j)
    (hb : j * 2^b < k) : 2^(b+1) ∣ n.factorial / j := by
  induction b with
  | zero =>
      rw [pow_zero, mul_one] at hb
      rw [pow_one]
      exact earlier_even h hj hb
  | succ b ih =>
      have hd := ih (by rw [pow_succ, ← mul_assoc] at hb; omega)
      have he := earlier_even h (j := j * 2^(b+1)) (by positivity) hb
      rw [← Nat.div_div_eq_div_mul] at he
      rw [pow_succ 2 (b+1)]
      simpa only [Nat.mul_div_cancel' hd] using Nat.mul_dvd_mul_left (2^(b+1)) he

lemma earlier_window {n k j b : ℕ} (h : IsLeastOddQuotient n k) (hj : 0 < j)
    (hb : j * 2^b < k) : n.factorial % (j * 2^(b+1)) < j := by
  have hd := earlier_bits h hj hb
  rw [Nat.mod_eq_sub_mul_div, ← Nat.div_div_eq_div_mul, mul_assoc,
    Nat.mul_div_cancel' hd, ← Nat.mod_eq_sub_mul_div]
  exact Nat.mod_lt _ hj

lemma earlier_lcm {n k p b D : ℕ} (h : IsLeastOddQuotient n k) (hp : 0 < p)
    (hd : 0 < D) (hs : D < 2^(b+1)) (hn : 2^(b+1) ≤ n)
    (hk : p*D*2^b < k) :
    2^(b+1) * Nat.lcmUpto D ∣ n.factorial % p := by
  let s := 2^(b+1)
  have hs0 : 0 < s := by unfold s; positivity
  have hsmall : n.factorial % (p*s) < p := by
    apply earlier_window h hp (b := b)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right p hd)) hk
  have same : n.factorial % (p*s) = n.factorial % p := by
    rw [← Nat.mod_mod_of_dvd n.factorial (show p ∣ p*s from dvd_mul_right _ _),
      Nat.mod_eq_of_lt hsmall]
  have each : ∀ i : ℕ, 1 ≤ i → i ≤ D → s*i ∣ n.factorial % p := by
    intro i hi hD
    have hi' : i < s := lt_of_le_of_lt hD hs
    have he : n.factorial % (p*i*s) < p*i :=
      earlier_window h (by positivity) (b := b)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p hD)) hk)
    have hsmall' := he.trans (Nat.mul_lt_mul_of_pos_left hi' hp)
    have hfac : s*i ∣ n.factorial := by
      apply dvd_trans _ (Nat.factorial_dvd_factorial hn)
      change s*i ∣ s.factorial
      conv_rhs => rw [← Nat.sub_add_cancel hs0, Nat.factorial_succ, Nat.sub_add_cancel hs0]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hi (by omega))
    rw [← same, ← Nat.mod_mod_of_dvd n.factorial
      (show p*s ∣ p*i*s from ⟨i, by ring⟩), Nat.mod_eq_of_lt hsmall']
    exact (Nat.dvd_mod_iff (show s*i ∣ p*i*s from ⟨p, by ring⟩)).mpr hfac
  have hsdiv := each 1 le_rfl hd
  rw [mul_one] at hsdiv
  change s * Nat.lcmUpto D ∣ n.factorial % p
  obtain ⟨q, hq⟩ := hsdiv
  rw [hq]
  apply Nat.mul_dvd_mul_left
  unfold Nat.lcmUpto
  refine Finset.lcm_dvd ?_
  intro i hi
  obtain ⟨hil, hir⟩ := Finset.mem_Icc.mp hi
  apply Nat.dvd_of_mul_dvd_mul_left hs0
  rw [← hq]
  exact each i hil hir

lemma prime_cutoff {n k p b D : ℕ} (h : IsLeastOddQuotient n k)
    (hp : p.Prime) (hnp : n < p) (hd : 0 < D)
    (hs : D < 2^(b+1)) (hn : 2^(b+1) ≤ n) (hpD : p ≤ 2^D) :
    k ≤ p*D*2^b := by
  by_contra! hbad
  have hdiv := earlier_lcm h hp.pos hd hs hn hbad
  have hp0 : 0 < n.factorial % p := Nat.pos_of_ne_zero
    (fun hz => hnp.not_ge (hp.dvd_factorial.mp (Nat.dvd_of_mod_eq_zero hz)))
  exact (Nat.mod_lt n.factorial hp.pos).not_ge <| calc
    p ≤ 2^D := hpD
    _ ≤ (D+1)*Nat.lcmUpto D := Chebyshev.two_pow_le_mul_lcmUpto D
    _ ≤ 2^(b+1)*Nat.lcmUpto D := Nat.mul_le_mul_right _ hs
    _ ≤ n.factorial % p := Nat.le_of_dvd hp0 hdiv

lemma logarithmic_cutoff {n k : ℕ} (hn : 8 ≤ n) (h : IsLeastOddQuotient n k) :
    k ≤ 2*n*(Nat.log 2 n + 2)^2 := by
  let m := Nat.log 2 n
  let D := m + 2
  let b := Nat.log 2 D
  have hm : 3 ≤ m := Nat.log_mono_right (b := 2) hn
  have low : 2^m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have high : 2*n ≤ 2^D := by
    have t := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    change n < 2^(m+1) at t
    change 2*n ≤ 2^((m+1)+1)
    rw [pow_succ]
    omega
  have aux : ∀ r : ℕ, 3 ≤ r → r + 2 < 2^r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  have hD : D < 2^m := aux _ hm
  have hd : 0 < D := by unfold D; omega
  have lb : 2^b ≤ D := Nat.pow_log_le_self 2 hd.ne'
  have hb : b < m := by
    by_contra! he
    exact hD.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) he).trans lb)
  have hs : D < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D
  have hs' : 2^(b+1) ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans low
  obtain ⟨p,hp,hnp,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hk := prime_cutoff h hp hnp hd hs hs' (hp2.trans high)
  exact hk.trans (by
    change p*D*2^b ≤ 2*n*D^2
    rw [sq, ← mul_assoc (2*n)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hp2) lb)
lemma lcm_cutoff {n k p b D : ℕ} (h : IsLeastOddQuotient n k)
    (hp : p.Prime) (hnp : n < p) (hd : 0 < D)
    (hs : D < 2^(b+1)) (hn : 2^(b+1) ≤ n) (hpD : p ≤ 2^(b+1)*Nat.lcmUpto D) :
    k ≤ p*D*2^b := by
  by_contra! hbad
  have hdiv := earlier_lcm h hp.pos hd hs hn hbad
  have hp0 : 0 < n.factorial % p := Nat.pos_of_ne_zero
    (fun hz => hnp.not_ge (hp.dvd_factorial.mp (Nat.dvd_of_mod_eq_zero hz)))
  exact (Nat.mod_lt n.factorial hp.pos).not_ge <| calc
    p ≤ 2^(b+1)*Nat.lcmUpto D := hpD
    _ ≤ n.factorial % p := Nat.le_of_dvd hp0 hdiv

lemma quarter_cutoff {n k : ℕ} (hn : 224 ≤ n) (h : IsLeastOddQuotient n k) :
    4*k ≤ n^2 := by
  obtain ⟨p,hp,hnp,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  by_cases hn' : n < 768
  · have hl : 2^(2+1) * Nat.lcmUpto 7 = 3360 := by decide +kernel
    have hc := lcm_cutoff h hp hnp (D := 7) (b := 2) (by decide)
      (by decide) (by norm_num; omega) (by rw [hl]; omega)
    norm_num at hc
    nlinarith
  by_cases hn'' : n < 2048
  · have hc := prime_cutoff h hp hnp (D := 12) (b := 3) (by decide)
      (by decide) (by norm_num; omega) (by norm_num; omega)
    norm_num at hc
    nlinarith
  have aux : ∀ m : ℕ, 11 ≤ m → 8*(m+2)^2 ≤ 2^m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ 2 j]; nlinarith
  have hm : 11 ≤ Nat.log 2 n := Nat.log_mono_right (b := 2) (show 2048 ≤ n by omega)
  have hd := (aux _ hm).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  calc
    4*k ≤ 4*(2*n*(Nat.log 2 n + 2)^2) :=
      Nat.mul_le_mul_left 4 (logarithmic_cutoff (by omega) h)
    _ = n*(8*(Nat.log 2 n + 2)^2) := by ring
    _ ≤ n*n := Nat.mul_le_mul_left n hd
    _ = n^2 := (sq n).symm

lemma square_exp {p e : ℕ} (hp : 3 ≤ p) (he : 2 ≤ e) :
    (p*e)^2 ≤ 4*p^e := by
  induction e, he using Nat.le_induction with
  | base => nlinarith
  | succ e he ih =>
    have he' : (e+1)^2 ≤ e^2*p := by
      have aux : 3*e^2 ≤ e^2*p := by simpa [mul_comm] using Nat.mul_le_mul_left (e^2) hp
      nlinarith
    calc
      (p*(e+1))^2 = p^2*(e+1)^2 := mul_pow _ _ _
      _ ≤ p^2*(e^2*p) := Nat.mul_le_mul_left _ he'
      _ = (p*e)^2*p := by ring
      _ ≤ 4*p^e*p := Nat.mul_le_mul_right _ ih
      _ = 4*p^(e+1) := by rw [pow_succ, mul_assoc]

lemma square_exp_two {e : ℕ} (he : 6 ≤ e) : (e+1)^2 ≤ 2^e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e he ih => rw [pow_succ 2 e]; nlinarith

lemma smooth_even {n k : ℕ} (hn : 12 ≤ n) (hk : 0 < k) (hsmall : 4*k ≤ n^2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ n) : 2*k ∣ n.factorial := by
  apply (Nat.factorization_prime_le_iff_dvd (by positivity) n.factorial_ne_zero).mp
  intro p hp
  let e := k.factorization p
  have he : p^e ≤ k := Nat.ordProj_le p hk.ne'
  have hmul : p * (2*k).factorization p ≤ n := by
    rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hk.ne', Finsupp.add_apply]
    by_cases ht : p = 2
    · subst p
      rw [Nat.prime_two.factorization_self]
      change 2*(1+e) ≤ n
      by_cases he6 : 6 ≤ e
      · have h := (square_exp_two he6).trans he
        nlinarith
      · omega
    · have ht' : ¬ p ∣ 2 := fun hd => ht ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      rw [Nat.factorization_eq_zero_of_not_dvd ht', zero_add]
      change p*e ≤ n
      by_cases hpk : p ∣ k
      · have hpn := hs p hp hpk
        by_cases he2 : 2 ≤ e
        · have h := (square_exp (p := p) (by have := hp.two_le; omega) he2).trans
            ((Nat.mul_le_mul_left 4 he).trans hsmall)
          nlinarith
        · exact (Nat.mul_le_mul_left p (show e ≤ 1 by omega)).trans (by simpa using hpn)
      · simp [e, Nat.factorization_eq_zero_of_not_dvd hpk]
  have hd := Nat.factorial_dvd_factorial hmul
  have hle := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr hd p
  rw [Nat.factorization_factorial_mul hp] at hle
  exact (Nat.le_add_left _ _).trans hle

lemma large_factor {n k : ℕ} (hn : 12 ≤ n) (h : IsLeastOddQuotient n k) (hsmall : 4*k ≤ n^2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ n < p := by
  by_contra! hbad
  have hf := smooth_even hn h.1 hsmall hbad
  obtain ⟨z,hz⟩ := hf
  have ha := h.2.1
  rw [hz, mul_right_comm, Nat.mul_div_cancel _ h.1] at ha
  exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_mul_right _ _)) ha

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma small_rows {n k : ℕ} (hn : 1 < n) (hu : n < 224)
    (h : IsLeastOddQuotient n k) (hf : 2*n < k) : k.Prime := by
  have cert : ∀ i : Fin 224,
      let j := ([
        0,0,2,2,7,7,11,13,11,11,19,13,37,17,19,17,
        19,19,31,41,23,23,31,31,37,29,31,29,31,31,37,37,
        53,37,53,37,41,41,61,41,43,43,47,61,47,47,53,53,
        53,53,59,53,61,61,59,67,59,59,83,61,73,67,67,89,
        67,67,83,79,71,71,83,73,79,79,79,89,79,79,89,89,
        83,83,89,89,89,89,103,89,109,113,101,101,109,97,101,97,
        101,101,113,101,103,103,107,113,107,107,127,109,131,113,127,113,
        131,127,127,127,127,127,131,127,131,137,127,137,127,127,137,137,
        131,131,139,151,137,137,157,137,139,139,151,151,157,149,179,149,
        149,149,157,149,151,151,157,163,157,157,167,157,163,167,163,167,
        163,163,173,173,167,167,173,179,179,173,179,173,193,179,191,181,
        179,179,191,181,191,191,199,191,193,193,191,193,191,191,197,193,
        197,197,211,197,199,199,227,211,211,227,211,211,211,211,211,227,
        211,211,227,223,227,223,223,223,227,229,223,227,223,223,229,229] : List ℕ).getD i.val 0
      i.val ≤ 1 ∨ i.val = 12 ∨ i.val = 19 ∨
        (1 ≤ j ∧ j ≤ 2*i.val ∧ i.val.factorial / j % 2 = 1) := by decide +kernel
  have hc := cert ⟨n, hu⟩
  dsimp only at hc
  have uniq : ∀ t, IsLeastOddQuotient n t → k = t :=
    fun t ht => le_antisymm (h.2.2 t ht.1 ht.2.1) (ht.2.2 k h.1 h.2.1)
  rcases hc with ha|ha|ha|⟨hj,hj',ho⟩
  · omega
  · subst n
    suffices hh : IsLeastOddQuotient 12 37 by rw [uniq _ hh]; decide
    refine ⟨by decide, Nat.odd_iff.mpr (by decide), ?_⟩
    intro j hj ho
    by_contra! hh
    rw [Nat.odd_iff] at ho
    interval_cases j <;> norm_num [Nat.factorial] at ho
  · subst n
    suffices hh : IsLeastOddQuotient 19 41 by rw [uniq _ hh]; decide
    refine ⟨by decide, Nat.odd_iff.mpr (by decide), ?_⟩
    intro j hj ho
    by_contra! hh
    rw [Nat.odd_iff] at ho
    interval_cases j <;> norm_num [Nat.factorial] at ho
  · exact (hf.not_ge ((h.2.2 _ hj (Nat.odd_iff.mpr ho)).trans hj')).elim

lemma counterexample_form {n k : ℕ} (hn : 1 < n)
    (h : IsLeastOddQuotient n k) (hf : 2*n < k) (hc : ¬k.Prime) :
    224 ≤ n ∧ ∃ p m : ℕ, p.Prime ∧ n < p ∧ k = p*m ∧ 2 ≤ m ∧
      4*m < n ∧ m < 2*(Nat.log 2 n+2)^2 ∧ p*m ≤ 2*n*(Nat.log 2 n+2)^2 := by
  have hn' : 224 ≤ n := le_of_not_gt (fun hu => hc (small_rows hn hu h hf))
  have hs := quarter_cutoff hn' h
  obtain ⟨p,hp,hpn,hnp⟩ := large_factor (by omega) h hs
  obtain ⟨m,rfl⟩ := hpn
  have hm : 2 ≤ m := by
    by_contra! h1
    interval_cases m
    · simp at hf
    · simp [hp] at hc
  have hk := logarithmic_cutoff (by omega) h
  refine ⟨hn', p, m, hp, hnp, rfl, hm, ?_, ?_, hk⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := n)
    have hlt := Nat.mul_lt_mul_of_pos_right hnp (by omega : 0 < m)
    nlinarith
  · apply Nat.lt_of_mul_lt_mul_left (a := n)
    have hlt := Nat.mul_lt_mul_of_pos_right hnp (by omega : 0 < m)
    nlinarith

lemma residue_divides {n p m : ℕ} (h : IsLeastOddQuotient n (p*m))
    (hp : 0 < p) (hm : 2 ≤ m) (hn : 4*m < n) :
    (∀ D b : ℕ, 0 < D → D < 2^(b+1) → D * 2^b < m →
      2^(b+1) * Nat.lcmUpto D ∣ n.factorial % p) ∧
    2*m ∣ p*(m + n.factorial / p % m) + n.factorial % p := by
  constructor
  · intro D b hd hs hb
    have hD : 2^b ≤ D*2^b := Nat.le_mul_of_pos_left _ hd
    apply earlier_lcm h hp hd hs
    · rw [pow_succ]; omega
    · rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hb hp
  · have hf : 2*m ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨r,hr⟩ := h.2.1
    rw [← Nat.div_div_eq_div_mul] at hr
    have hq := Nat.mod_add_div (n.factorial / p) m
    rw [hr] at hq
    have hex : n.factorial =
        p*(m + n.factorial / p % m) + n.factorial % p + 2*m*(p*r) := by
      calc
        n.factorial = n.factorial % p + p*(n.factorial/p) := (Nat.mod_add_div _ _).symm
        _ = n.factorial % p + p*(n.factorial / p % m + m*(2*r+1)) := by
          rw [hq]
        _ = _ := by ring
    rw [hex] at hf
    exact (Nat.dvd_add_left (dvd_mul_right (2*m) (p*r))).mp hf

lemma quotient_shape {n p m : ℕ} (h : IsLeastOddQuotient n (p*m))
    (hp : 0 < p) (hm : 2 ≤ m) :
    (n.factorial / p % m = 0 ∧ ∃ b : ℕ, m = 2^(b+1)) ∨
    (0 < n.factorial / p % m ∧ ∀ b : ℕ, m ≠ 2^b) := by
  have least : ∀ j : ℕ, 0 < j → j < m → 2 ∣ n.factorial / p / j := by
    intro j hj hjm
    rw [Nat.div_div_eq_div_mul]
    exact earlier_even h (by positivity) (Nat.mul_lt_mul_of_pos_left hjm hp)
  by_cases he : n.factorial / p % m = 0
  · left
    refine ⟨he, ?_⟩
    obtain ⟨b,u,hu,hmu⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
    have ho := h.2.1
    rw [← Nat.div_div_eq_div_mul] at ho
    have hu1 : u = 1 := by
      by_contra hne
      have hpos : 0 < u := by
        by_contra! h0
        have : u = 0 := by omega
        rw [this,mul_zero] at hmu
        omega
      have hlt : 2^b < m := by
        rw [hmu]
        simpa using Nat.mul_lt_mul_of_pos_left (show 1 < u by omega) (by positivity : 0 < 2^b)
      have heven := even_iff_two_dvd.mpr (least _ (by positivity) hlt)
      have hd : m ∣ n.factorial / p := Nat.dvd_of_mod_eq_zero he
      have hid : n.factorial / p / 2^b = u * (n.factorial / p / m) := by
        have hx : n.factorial / p = 2^b * (u * (n.factorial / p / m)) := by
          rw [← mul_assoc, ← hmu, Nat.mul_div_cancel' hd]
        exact (Nat.div_eq_of_eq_mul_right (by positivity) hx)
      rw [hid] at heven
      exact Nat.not_odd_iff_even.mpr heven (hu.mul ho)
    rw [hu1, mul_one] at hmu
    cases b with
    | zero => simp at hmu; omega
    | succ b => exact ⟨b, hmu⟩
  · right
    refine ⟨Nat.pos_of_ne_zero he, ?_⟩
    rintro (_|b) hb
    · simp at hb; omega
    · have lt : p * 2^b < p*m := by
        apply Nat.mul_lt_mul_of_pos_left _ hp
        rw [hb,pow_succ]
        have : 0 < 2^b := by positivity
        omega
      exact he (Nat.mod_eq_zero_of_dvd (hb.symm ▸ earlier_bits h hp lt))

lemma tail_identity {n p : ℕ} (hp : p.Prime) (hn : n < p) :
    ((n.factorial % p : ℕ) : ZMod p) * ((n+1).ascFactorial (p-1-n) : ZMod p) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [ZMod.natCast_mod, ← Nat.cast_mul, Nat.factorial_mul_ascFactorial,
    show n + (p - 1 - n) = p - 1 by omega, ZMod.wilsons_lemma]

lemma tail_signed {p u : ℕ} (h : u < p) :
    ((p-u).ascFactorial u : ZMod p) = (-1 : ZMod p)^u * (u.factorial : ZMod p) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial,
      show (p - u.succ).succ = p-u by omega, Nat.cast_mul, ih (by omega),
      Nat.cast_sub (by omega : u.succ ≤ p), ZMod.natCast_self,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

lemma residue_formula {n p : ℕ} (hp : p.Prime) (hnp : n < p) :
    n.factorial % p =
      ((-1 : ZMod p)^(p-n) * ((p-1-n).factorial : ZMod p)⁻¹).val := by
  have : Fact p.Prime := ⟨hp⟩
  have he := tail_identity hp hnp
  have ha := tail_signed (show p-1-n < p by omega)
  rw [show p - (p-1-n) = n+1 by omega] at ha
  rw [ha, ZMod.natCast_mod] at he
  have hnz : ((p-1-n).factorial : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, mul_zero, mul_zero] at he
    exact neg_ne_zero.mpr one_ne_zero he.symm
  have hinv : (n.factorial : ZMod p) =
      (-1 : ZMod p)^(p-n) * ((p-1-n).factorial : ZMod p)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hnz).mpr
    have hsign : ((-1 : ZMod p)^(p-1-n))^2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    calc
      (n.factorial : ZMod p) * ((p-1-n).factorial : ZMod p) =
        n.factorial * ((-1 : ZMod p)^(p-1-n) * ((p-1-n).factorial : ZMod p)) * (-1)^(p-1-n) := by
          linear_combination -((n.factorial : ZMod p) * ((p-1-n).factorial : ZMod p)) * hsign
      _ = (-1 : ZMod p)^(p-n) := by
          rw [he, show p-n = p-1-n+1 by omega, pow_succ, mul_comm]
  rw [← hinv, ZMod.val_natCast]

theorem main : H1 → H2 → OMA.R_oeis_a306238_R1.H2 := by
  intro hd hu n k hn h hf
  by_contra hc
  obtain ⟨hn', p, m, hp, hnp, rfl, hm, hsm, hlog, hcap⟩ :=
    counterexample_form hn h hf hc
  let W (q : ℕ) := ((-1 : ZMod q)^(q-n) * ((q-1-n).factorial : ZMod q)⁻¹).val
  obtain ⟨limits, hres⟩ := residue_divides h hp.pos hm hsm
  have hw : n.factorial % p = W p := residue_formula hp hnp
  rw [hw] at limits hres
  have hit : ∃ q D b : ℕ, q.Prime ∧ n < q ∧ 0 < D ∧ D < 2^(b+1) ∧
      2^(b+1) ≤ n ∧ q * D * 2^b < p*m ∧ ¬ 2^(b+1) * Nat.lcmUpto D ∣ W q := by
    rcases quotient_shape h hp.pos hm with ⟨hz, hpow⟩ | ⟨hpos,hodd⟩
    · apply hd n hn' p m hp hnp hm hsm hlog hcap hpow _ limits
      obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
      rw [hz, add_zero, show p*m + W p = m + W p + 2*m*r by
        conv_lhs => lhs; lhs; rw [hr]
        ring] at hres
      exact (Nat.dvd_add_left (dvd_mul_right (2*m) r)).mp hres
    · exact hu n hn' p m hp hnp hm hsm hlog hcap hodd
        ⟨_, hpos, Nat.mod_lt _ (by omega : 0 < m), hres⟩ limits
  obtain ⟨q,D,b,hq,hnq,hD,hs,hsize,hlt,hbad⟩ := hit
  apply hbad
  have he : n.factorial % q = W q := residue_formula hq hnq
  rw [← he]
  exact earlier_lcm h hq.pos hD hs hsize hlt

end OMA.R_oeis_a306238_R1_H2_R2
