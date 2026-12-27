import OMAStatements.S_mo_150492

open OMA.S_mo_150492 MvPowerSeries Finset

private abbrev Idx := Σ _ : ℕ, ℕ
private def S (t : ℕ) : Finset Idx := (Icc 1 t).sigma fun i => range (i + 1)
private noncomputable def vec (s : Idx) : Fin 2 →₀ ℕ := Finsupp.single 0 s.1 + Finsupp.single 1 s.2
private noncomputable def geom (v : Fin 2 →₀ ℕ) : MvPowerSeries (Fin 2) ℚ :=
  open Classical in fun w => if ∃ c : ℕ, w = c • v then 1 else 0
private def dv (p q : ℕ) (s : Idx) : ℕ := p ^ (s.1 - s.2) * q ^ s.2
private noncomputable def Φ (p q t : ℕ) (l : Idx →₀ (Fin 2 →₀ ℕ)) : Multiset ℕ :=
  ∑ s ∈ S t, Multiset.replicate (l s 0 / s.1) (dv p q s)
private noncomputable def A (t : ℕ) (d : Fin 2 →₀ ℕ) : Finset (Idx →₀ (Fin 2 →₀ ℕ)) :=
  open Classical in (finsuppAntidiag (S t) d).filter fun l => ∀ s ∈ S t, ∃ c : ℕ, l s = c • vec s

@[simp] private lemma v0 (s : Idx) : vec s 0 = s.1 := by simp [vec]
@[simp] private lemma v1 (s : Idx) : vec s 1 = s.2 := by simp [vec]
private lemma mS {t : ℕ} {s : Idx} : s ∈ S t ↔ 1 ≤ s.1 ∧ s.1 ≤ t ∧ s.2 ≤ s.1 := by
  simp [S, and_assoc]

private lemma geom_eq (v : Fin 2 →₀ ℕ) (hv : v ≠ 0) :
    (1 - monomial v (1 : ℚ))⁻¹ = geom v := by
  classical
  symm; rw [MvPowerSeries.eq_inv_iff_mul_eq_one]
  · ext w; rw [mul_sub, mul_one, map_sub, coeff_mul_monomial, coeff_one]
    change (if ∃ c : ℕ, w = c • v then (1 : ℚ) else 0) -
      (if v ≤ w then (if ∃ c : ℕ, w - v = c • v then 1 else 0) * 1 else 0) = _
    by_cases hw : w = 0
    · subst hw; simp [show ¬ v ≤ 0 from fun h => hv (nonpos_iff_eq_zero.1 h)]; exact ⟨0, by simp⟩
    · simp only [hw, if_false, mul_one]
      by_cases hvw : v ≤ w
      · rw [if_pos hvw]; simp [show (∃ c : ℕ, w = c • v) ↔ ∃ c : ℕ, w - v = c • v from
          ⟨fun ⟨c, hc⟩ => match c, hc with
            | 0, hc => absurd (by simpa using hc) hw
            | c + 1, hc => ⟨c, by rw [hc, succ_nsmul, add_tsub_cancel_right]⟩,
           fun ⟨c, hc⟩ => ⟨c + 1, by rw [succ_nsmul, ← hc, tsub_add_cancel_of_le hvw]⟩⟩]
      · rw [if_neg hvw, sub_zero, if_neg]
        rintro ⟨_ | c, hc⟩
        · exact hw (by simpa using hc)
        · exact hvw (by rw [hc, succ_nsmul]; exact le_add_self)
  · rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_monomial, if_neg hv.symm]; simp

private lemma pq_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {a b a' b' : ℕ} (h : p ^ a * q ^ b = p ^ a' * q ^ b') : a = a' ∧ b = b' := by
  have fac (x y : ℕ) : (p ^ x * q ^ y).factorization p = x ∧ (p ^ x * q ^ y).factorization q = y := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
    simp [hp.factorization_self, hq.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd fun d => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 d),
      Nat.factorization_eq_zero_of_not_dvd fun d => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 d).symm]
  have h1 := fac a b; have h2 := fac a' b'; rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

private lemma prod_Φ (p q t : ℕ) (l : Idx →₀ (Fin 2 →₀ ℕ)) : (Φ p q t l).prod =
    p ^ (∑ s ∈ S t, (l s 0 / s.1) * (s.1 - s.2)) * q ^ (∑ s ∈ S t, (l s 0 / s.1) * s.2) := by
  simp only [Φ, Multiset.prod_sum, Multiset.prod_replicate, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  exact prod_congr rfl fun s _ => by
    simp only [dv, mul_pow, ← pow_mul, mul_comm (s.1 - s.2), mul_comm s.2]

private lemma A_val {t : ℕ} {d : Fin 2 →₀ ℕ} {l : Idx →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ A t d) {s : Idx} (hs : s ∈ S t) : l s = (l s 0 / s.1) • vec s := by
  classical
  obtain ⟨c, hc⟩ := (mem_filter.1 hl).2 s hs
  rw [hc, show (c • vec s) 0 / s.1 = c by simp; exact Nat.mul_div_cancel c (by linarith [(mS.1 hs).1])]

private lemma count_Φ {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (l : Idx →₀ (Fin 2 →₀ ℕ)) {s : Idx} (hs : s ∈ S t) :
    (Φ p q t l).count (dv p q s) = l s 0 / s.1 := by
  rw [Φ, Multiset.count_sum', sum_eq_single s]
  · simp
  · intro s' hs' hne; rw [Multiset.count_replicate, if_neg]
    intro h; obtain ⟨ha, hb⟩ := pq_inj hp hq hpq h
    have := (mS.1 hs).2.2; have := (mS.1 hs').2.2
    obtain ⟨a, b⟩ := s; obtain ⟨a', b'⟩ := s'; simp only at *
    have : a = a' := by omega
    subst this; exact hne (by congr)
  · exact fun h => absurd hs h

private lemma split_sum {t : ℕ} (f : Idx → ℕ) :
    ∑ s ∈ S t, f s * s.1 = ∑ s ∈ S t, f s * (s.1 - s.2) + ∑ s ∈ S t, f s * s.2 := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun s hs => by rw [← mul_add, Nat.sub_add_cancel (mS.1 hs).2.2]

private lemma sum_eval {t n k : ℕ} {l : Idx →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ A t (Finsupp.single 0 n + Finsupp.single 1 k)) :
    ∑ s ∈ S t, (l s 0 / s.1) * s.1 = n ∧ ∑ s ∈ S t, (l s 0 / s.1) * s.2 = k := by
  classical
  have h := (mem_finsuppAntidiag.1 (mem_filter.1 hl).1).1
  have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
  simp only [Finsupp.finsetSum_apply] at h0 h1
  rw [sum_congr rfl fun s hs => by rw [A_val hl hs]] at h0 h1
  simp at h0 h1; exact ⟨h0, h1⟩

theorem OMA.solution : type_of% @OMA.S_mo_150492.main := by
  classical
  intro p q hp hq hpq t n k hkn hnt
  rw [show coeff (Finsupp.single 0 n + Finsupp.single 1 k) (genFun t) =
      ((A t (Finsupp.single 0 n + Finsupp.single 1 k)).card : ℚ) by
    rw [show genFun t = ∏ s ∈ S t, geom (vec s) by
      unfold genFun S; rw [prod_sigma']
      refine prod_congr rfl fun s hs => ?_
      rw [← geom_eq (vec s) fun h => by
        have := congrArg (· 0) h; simp at this; linarith [(mS.1 hs).1],
        X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]; rfl, coeff_prod]
    change ∑ l ∈ finsuppAntidiag (S t) _,
      ∏ s ∈ S t, (if ∃ c : ℕ, l s = c • vec s then (1 : ℚ) else 0) = _
    simp_rw [prod_boole, sum_boole]; rfl]
  unfold numFactorizations
  have hF : {s : Multiset ℕ | (∀ x ∈ s, 2 ≤ x) ∧ s.prod = p ^ (n - k) * q ^ k} =
      ((A t (Finsupp.single 0 n + Finsupp.single 1 k)).image (Φ p q t) : Set (Multiset ℕ)) := by
    ext m; simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe]; constructor
    · rintro ⟨h2, hprod⟩
      have hel : ∀ x ∈ m, ∃ s ∈ S t, x = dv p q s := fun x hx => by
        obtain ⟨_, _, hy, hz, hyz⟩ := Nat.dvd_mul.1 (hprod ▸ Multiset.dvd_prod hx)
        obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hp).1 hy
        obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hq).1 hz
        refine ⟨⟨a + b, b⟩, mS.2 ⟨?_, by dsimp; omega, by dsimp; omega⟩, by simp [dv, hyz]⟩
        by_contra h0; dsimp at h0; have := h2 x hx
        rw [show a = 0 by omega, show b = 0 by omega] at hyz; simp at hyz; omega
      let l : Idx →₀ (Fin 2 →₀ ℕ) := ∑ s ∈ S t, Finsupp.single s (m.count (dv p q s) • vec s)
      have lapp (s : Idx) (hs : s ∈ S t) : l s = m.count (dv p q s) • vec s := by
        rw [Finsupp.finsetSum_apply, sum_eq_single s] <;> simp_all
      have lc (s : Idx) (hs : s ∈ S t) : l s 0 / s.1 = m.count (dv p q s) := by
        rw [lapp s hs]; simp only [Finsupp.smul_apply, v0, smul_eq_mul]
        exact Nat.mul_div_cancel _ (by linarith [(mS.1 hs).1])
      have hm : Φ p q t l = m := by
        ext x; by_cases hx : ∃ s ∈ S t, x = dv p q s
        · obtain ⟨s, hs, rfl⟩ := hx; rw [count_Φ hp hq hpq l hs, lc s hs]
        · rw [Multiset.count_eq_zero.2 fun h => hx (hel x h), Φ, Multiset.count_sum']
          exact sum_eq_zero fun s hs => by
            rw [Multiset.count_replicate, if_neg fun h => hx ⟨s, hs, h.symm⟩]
      have hsum := prod_Φ p q t l; rw [hm, hprod] at hsum
      obtain ⟨hs1, hs2⟩ := pq_inj hp hq hpq hsum
      rw [sum_congr rfl fun s hs => by rw [lc s hs]] at hs1 hs2
      have hkey : ∑ s ∈ S t, m.count (dv p q s) * s.1 = n := by rw [split_sum]; omega
      refine ⟨l, ?_, hm⟩; unfold A; rw [mem_filter, mem_finsuppAntidiag]
      refine ⟨⟨?_, fun s hs => by_contra fun h => Finsupp.mem_support_iff.1 hs <| by
          rw [Finsupp.finsetSum_apply]
          exact sum_eq_zero fun s' hs' => by simp [show s' ≠ s from fun e => h (e ▸ hs')]⟩,
        fun s hs => ⟨_, lapp s hs⟩⟩
      ext i; rw [Finsupp.finsetSum_apply, sum_congr rfl fun s hs => by rw [lapp s hs]]
      fin_cases i <;> [simpa using hkey; simpa using hs2.symm]
    · rintro ⟨l, hl, rfl⟩; refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨s, hs, hx'⟩ := Multiset.mem_sum.1 hx
        rw [Multiset.eq_of_mem_replicate hx']
        have := (mS.1 hs).1; have := (mS.1 hs).2.2
        have : dv p q s ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
        have : dv p q s ≠ 1 := fun h => by
          obtain ⟨_, _⟩ := pq_inj hp hq hpq (by simpa [dv] using h : _ = p ^ 0 * q ^ 0); omega
        omega
      · rw [prod_Φ]; obtain ⟨h0, h1⟩ := sum_eval hl; rw [split_sum] at h0; rw [h1]; congr 2; omega
  rw [hF, Set.ncard_coe_finset, card_image_of_injOn]
  intro l hl l' hl' h; ext s : 1
  by_cases hs : s ∈ S t
  · rw [A_val hl hs, A_val hl' hs, ← count_Φ hp hq hpq l hs, ← count_Φ hp hq hpq l' hs, h]
  · rw [Finsupp.notMem_support_iff.1 fun e => hs ((mem_finsuppAntidiag.1 (mem_filter.1 hl).1).2 e),
      Finsupp.notMem_support_iff.1 fun e => hs ((mem_finsuppAntidiag.1 (mem_filter.1 hl').1).2 e)]
