import OMAReductions.R_mo_504015_R1_H1_R1

namespace PrimitiveWindow504015

private def extendExp (e d : ℕ) : ℕ := 2*e+d
private def extendMod (a m r d : ℕ) : ℕ := (r*r*a^d)%m

private theorem from_mod_bit {a m e r : ℕ} (h : a^e%m = r) (d : ℕ) :
    a^(extendExp e d)%m = extendMod a m r d := by
  have hr : a^e ≡ r [MOD m] := by
    change a^e%m = r%m
    rw [← h, Nat.mod_mod]
  have he : a^(extendExp e d) = a^e*a^e*a^d := by
    rw [extendExp, two_mul, pow_add, pow_add]
  rw [he]
  exact (hr.mul hr).mul_right _

private def modPower (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | fuel+1, e => extendMod a m (modPower a m fuel (e/2)) (e%2)

private theorem modPower_spec (a m fuel e : ℕ) (h : e < 2^fuel) :
    modPower a m fuel e = a^e%m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, modPower]
  | succ fuel ih =>
    have hhalf : e/2 < 2^fuel := by rw [pow_succ] at h; omega
    have hmod := from_mod_bit (ih _ hhalf).symm (e%2)
    rw [show extendExp (e/2) (e%2) = e by unfold extendExp; omega] at hmod
    exact hmod.symm




private def factorProduct (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun (q,e) => q ^ e).prod

private theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hpr : ∀ r ∈ fs.map Prod.fst, r.Prime) (hd : q ∣ factorProduct fs) :
    q ∈ fs.map Prod.fst := by
  induction fs with
  | nil => exact False.elim (hq.not_dvd_one hd)
  | cons pair rs ih =>
    obtain ⟨r,e⟩ := pair
    change q ∣ r^e * factorProduct rs at hd
    change q ∈ r :: rs.map Prod.fst
    rcases hq.dvd_mul.mp hd with h | h
    · have eq : q = r := Nat.prime_eq_prime_of_dvd_pow hq (hpr r List.mem_cons_self) h
      simp [eq]
    · exact List.mem_cons_of_mem _ (ih (fun s hs => hpr s (List.mem_cons_of_mem _ hs)) h)

private theorem fromPratt {p a : ℕ} {fs : List (ℕ × ℕ)} (hp : 1 < p)
    (hfs : factorProduct fs = p-1) (bound : p-1 < 2^13) (ha : modPower a p 13 (p-1) = 1)
    (hpr : ∀ q ∈ fs.map Prod.fst, q.Prime ∧ modPower a p 13 ((p-1)/q) ≠ 1) : p.Prime := by
  have one : 1 % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [modPower_spec _ _ _ _ bound] at ha
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff (a^(p-1)) 1 p).mpr (ha.trans one.symm)
  · intro q hq hd heq
    have hmem : q ∈ fs.map Prod.fst :=
      prime_mem_of_dvd_prod hq (fun r hr => (hpr r hr).1) (hfs.symm ▸ hd)
    have hne := (hpr q hmem).2
    have hbound : (p-1)/q < 2^13 := (Nat.div_le_self _ _).trans_lt bound
    rw [modPower_spec _ _ _ _ hbound] at hne
    have hm := (ZMod.natCast_eq_natCast_iff (a^((p-1)/q)) 1 p).mp
      (by simpa only [Nat.cast_pow, Nat.cast_one] using heq)
    change a^((p-1)/q) % p = 1 % p at hm
    exact hne (hm.trans one)

/- The modular arithmetic in the finite certificates is checked by reduction. -/

private structure Witness where
  p : ℕ
  factors : List (ℕ × ℕ)

private def checked (q : ℕ) : Sum ℕ Witness → Bool
  | .inl d => decide (1 < d ∧ d < q ∧ d ∣ q)
  | .inr w =>
    decide (q < w.p ∧ w.p - 1 < 2 ^ 13 ∧ factorProduct w.factors = w.p - 1 ∧
      modPower q w.p 13 (w.p-1) = 1 ∧ modPower w.p q 13 (q/2) ≠ 1) &&
      (w.factors.map Prod.fst).all
        (fun r => decide (r.Prime ∧ modPower q w.p 13 ((w.p-1)/r) ≠ 1))

private theorem cast_pow_ne_one {a m e : ℕ} (hm : 1 < m) (he : e < 2^13)
    (h : modPower a m 13 e ≠ 1) : (a : ZMod m)^e ≠ 1 := by
  rw [modPower_spec _ _ _ _ he] at h
  intro hEq
  have hmEq := (ZMod.natCast_eq_natCast_iff (a^e) 1 m).mp
    (by simpa only [Nat.cast_pow, Nat.cast_one] using hEq)
  change a^e % m = 1%m at hmEq
  rw [Nat.mod_eq_of_lt hm] at hmEq
  exact h hmEq

private theorem recover {q : ℕ} (hq : q.Prime) (hqbound : q < 4096)
    {row : Sum ℕ Witness} (h : checked q row = true) :
    ∃ p : ℕ, p.Prime ∧ q < p ∧ jacobiSym p q = -1 ∧ orderOf (q : ZMod p) = p - 1 := by
  cases row with
  | inl divisor =>
    simp only [checked, decide_eq_true_eq] at h
    rcases (Nat.dvd_prime hq).mp h.2.2 with he | he <;> omega
  | inr w =>
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hqp, hpowBound, hprod, hfull, hrecip⟩, hlist⟩
    have htest (r : ℕ) (hr : r ∈ w.factors.map Prod.fst) :
        r.Prime ∧ modPower q w.p 13 ((w.p-1)/r) ≠ 1 :=
      of_decide_eq_true (List.all_eq_true.mp hlist r hr)
    have := hq.two_le
    have hp := fromPratt (p := w.p) (a := q) (fs := w.factors)
      (by omega) hprod hpowBound hfull htest
    have hw := hp.two_le
    let : Fact w.p.Prime := ⟨hp⟩
    let : Fact q.Prime := ⟨hq⟩
    have qnz : (q : ZMod w.p) ≠ 0 := by
      intro hz
      exact (not_le_of_gt hqp)
        (Nat.le_of_dvd hq.pos ((ZMod.natCast_eq_zero_iff q w.p).mp hz))
    have pnz : (w.p : ZMod q) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff w.p q).mp hz
      rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
    have hJacobi : jacobiSym w.p q = -1 := by
      rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
      simpa only [Int.cast_natCast, ZMod.euler_criterion q pnz] using
        (cast_pow_ne_one (m := q) (e := q/2) (by omega) (by omega) hrecip)
    refine ⟨w.p, hp, hqp, hJacobi, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one qnz)
    intro r hr hdr
    have hmem := prime_mem_of_dvd_prod hr (fun s hs => (htest s hs).1) (hprod.symm ▸ hdr)
    exact cast_pow_ne_one (by omega) ((Nat.div_le_self _ _).trans_lt hpowBound) (htest r hmem).2

private def table0 : Array (Sum ℕ Witness) :=
  #[.inl 3,
  .inr ⟨2087, [(2,1),(7,1),(149,1)]⟩,
  .inl 11,
  .inl 3,
  .inl 5,
  .inr ⟨2083, [(2,1),(3,1),(347,1)]⟩,
  .inl 3,
  .inl 31,
  .inr ⟨2087, [(2,1),(7,1),(149,1)]⟩,
  .inl 3,
  .inr ⟨2131, [(2,1),(3,1),(5,1),(71,1)]⟩,
  .inl 7,
  .inl 3,
  .inl 11,
  .inl 5,
  .inl 3,
  .inr ⟨2141, [(2,2),(5,1),(107,1)]⟩,
  .inl 29,
  .inl 3,
  .inl 5,
  .inr ⟨2153, [(2,3),(269,1)]⟩,
  .inl 3,
  .inr ⟨2207, [(2,1),(1103,1)]⟩,
  .inr ⟨2153, [(2,3),(269,1)]⟩,
  .inl 3,
  .inl 7,
  .inr ⟨2179, [(2,1),(3,2),(11,2)]⟩,
  .inl 3,
  .inr ⟨2203, [(2,1),(3,1),(367,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 41,
  .inl 7,
  .inl 3,
  .inl 5,
  .inl 11,
  .inl 3,
  .inl 13,
  .inl 31,
  .inl 3,
  .inl 47,
  .inr ⟨2239, [(2,1),(3,1),(373,1)]⟩,
  .inl 3,
  .inr ⟨2239, [(2,1),(3,1),(373,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 7,
  .inr ⟨2239, [(2,1),(3,1),(373,1)]⟩]

private theorem checked0 : ((List.range 48).all fun i =>
    checked (2049 + 4*(0+i)) (table0[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window0 (i : ℕ) (lo : 0 ≤ i) (hi : i < 48)
    (hq : (2049 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2049 + 4*i < p ∧ jacobiSym p (2049 + 4*i) = -1 ∧
      orderOf ((2049 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 0 + (i - 0) = i := by omega
  have h := List.all_eq_true.mp checked0 (i - 0) (List.mem_range.mpr (by omega))
  change checked (2049 + 4*(0 + (i - 0))) (table0[i - 0]?.getD (.inl 1)) = true at h
  rw [index] at h
  exact recover hq (by omega) h

private def table1 : Array (Sum ℕ Witness) :=
  #[.inl 3,
  .inl 5,
  .inl 13,
  .inl 3,
  .inl 37,
  .inl 7,
  .inl 3,
  .inr ⟨2293, [(2,2),(3,1),(191,1)]⟩,
  .inr ⟨2287, [(2,1),(3,2),(127,1)]⟩,
  .inl 3,
  .inr ⟨2309, [(2,2),(577,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨2339, [(2,1),(7,1),(167,1)]⟩,
  .inr ⟨2309, [(2,2),(577,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨2311, [(2,1),(3,1),(5,1),(7,1),(11,1)]⟩,
  .inl 3,
  .inl 7,
  .inl 11,
  .inl 3,
  .inl 17,
  .inr ⟨2351, [(2,1),(5,2),(47,1)]⟩,
  .inl 3,
  .inr ⟨2347, [(2,1),(3,1),(17,1),(23,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 13,
  .inr ⟨2377, [(2,3),(3,3),(11,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 23,
  .inl 3,
  .inr ⟨2411, [(2,1),(5,1),(241,1)]⟩,
  .inr ⟨2393, [(2,3),(13,1),(23,1)]⟩,
  .inl 3,
  .inr ⟨2399, [(2,1),(11,1),(109,1)]⟩,
  .inr ⟨2399, [(2,1),(11,1),(109,1)]⟩,
  .inl 3,
  .inl 7,
  .inl 5,
  .inl 3,
  .inl 19,
  .inr ⟨2423, [(2,1),(7,1),(173,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 7]

private theorem checked1 : ((List.range 48).all fun i =>
    checked (2049 + 4*(48+i)) (table1[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window1 (i : ℕ) (lo : 48 ≤ i) (hi : i < 96)
    (hq : (2049 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2049 + 4*i < p ∧ jacobiSym p (2049 + 4*i) = -1 ∧
      orderOf ((2049 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 48 + (i - 48) = i := by omega
  have h := List.all_eq_true.mp checked1 (i - 48) (List.mem_range.mpr (by omega))
  change checked (2049 + 4*(48 + (i - 48))) (table1[i - 48]?.getD (.inl 1)) = true at h
  rw [index] at h
  exact recover hq (by omega) h

private def table2 : Array (Sum ℕ Witness) :=
  #[.inl 3,
  .inr ⟨2543, [(2,1),(31,1),(41,1)]⟩,
  .inr ⟨2447, [(2,1),(1223,1)]⟩,
  .inl 3,
  .inl 31,
  .inl 11,
  .inl 3,
  .inl 23,
  .inl 5,
  .inl 3,
  .inr ⟨2503, [(2,1),(3,2),(139,1)]⟩,
  .inr ⟨2521, [(2,3),(3,2),(5,1),(7,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 19,
  .inl 3,
  .inl 11,
  .inl 41,
  .inl 3,
  .inl 13,
  .inl 7,
  .inl 3,
  .inr ⟨2543, [(2,1),(31,1),(41,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 17,
  .inl 43,
  .inl 3,
  .inl 5,
  .inr ⟨2551, [(2,1),(3,1),(5,2),(17,1)]⟩,
  .inl 3,
  .inr ⟨2579, [(2,1),(1289,1)]⟩,
  .inl 13,
  .inl 3,
  .inl 7,
  .inl 31,
  .inl 3,
  .inl 29,
  .inl 5,
  .inl 3,
  .inr ⟨2621, [(2,2),(5,1),(131,1)]⟩,
  .inl 7,
  .inl 3,
  .inl 5,
  .inr ⟨2621, [(2,2),(5,1),(131,1)]⟩,
  .inl 3,
  .inr ⟨2647, [(2,1),(3,3),(7,2)]⟩,
  .inr ⟨2663, [(2,1),(11,3)]⟩]

private theorem checked2 : ((List.range 48).all fun i =>
    checked (2049 + 4*(96+i)) (table2[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window2 (i : ℕ) (lo : 96 ≤ i) (hi : i < 144)
    (hq : (2049 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2049 + 4*i < p ∧ jacobiSym p (2049 + 4*i) = -1 ∧
      orderOf ((2049 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 96 + (i - 96) = i := by omega
  have h := List.all_eq_true.mp checked2 (i - 96) (List.mem_range.mpr (by omega))
  change checked (2049 + 4*(96 + (i - 96))) (table2[i - 96]?.getD (.inl 1)) = true at h
  rw [index] at h
  exact recover hq (by omega) h

private def table3 : Array (Sum ℕ Witness) :=
  #[.inl 3,
  .inl 11,
  .inr ⟨2657, [(2,5),(83,1)]⟩,
  .inl 3,
  .inl 19,
  .inl 5,
  .inl 3,
  .inl 7,
  .inr ⟨2663, [(2,1),(11,3)]⟩,
  .inl 3,
  .inl 5,
  .inl 17,
  .inl 3,
  .inr ⟨2683, [(2,1),(3,2),(149,1)]⟩,
  .inl 7,
  .inl 3,
  .inr ⟨2741, [(2,2),(5,1),(137,1)]⟩,
  .inr ⟨2741, [(2,2),(5,1),(137,1)]⟩,
  .inl 3,
  .inl 37,
  .inl 5,
  .inl 3,
  .inr ⟨2753, [(2,6),(43,1)]⟩,
  .inl 11,
  .inl 3,
  .inl 5,
  .inr ⟨2753, [(2,6),(43,1)]⟩,
  .inl 3,
  .inl 7,
  .inr ⟨2753, [(2,6),(43,1)]⟩,
  .inl 3,
  .inr ⟨2767, [(2,1),(3,1),(461,1)]⟩,
  .inr ⟨2777, [(2,3),(347,1)]⟩,
  .inl 3,
  .inl 11,
  .inl 5,
  .inl 3,
  .inl 47,
  .inr ⟨2789, [(2,2),(17,1),(41,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨2801, [(2,4),(5,2),(7,1)]⟩,
  .inl 3,
  .inr ⟨2803, [(2,1),(3,1),(467,1)]⟩,
  .inr ⟨2843, [(2,1),(7,2),(29,1)]⟩,
  .inl 3,
  .inl 53,
  .inl 29]

private theorem checked3 : ((List.range 48).all fun i =>
    checked (2049 + 4*(144+i)) (table3[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window3 (i : ℕ) (lo : 144 ≤ i) (hi : i < 192)
    (hq : (2049 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2049 + 4*i < p ∧ jacobiSym p (2049 + 4*i) = -1 ∧
      orderOf ((2049 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 144 + (i - 144) = i := by omega
  have h := List.all_eq_true.mp checked3 (i - 144) (List.mem_range.mpr (by omega))
  change checked (2049 + 4*(144 + (i - 144))) (table3[i - 144]?.getD (.inl 1)) = true at h
  rw [index] at h
  exact recover hq (by omega) h

private def table4 : Array (Sum ℕ Witness) :=
  #[.inl 3,
  .inl 7,
  .inl 5,
  .inl 3,
  .inr ⟨2843, [(2,1),(7,2),(29,1)]⟩,
  .inr ⟨2903, [(2,1),(1451,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 7,
  .inl 3,
  .inr ⟨2879, [(2,1),(1439,1)]⟩,
  .inr ⟨2879, [(2,1),(1439,1)]⟩,
  .inl 3,
  .inl 19,
  .inl 13,
  .inl 3,
  .inl 43,
  .inl 5,
  .inl 3,
  .inl 11,
  .inr ⟨2903, [(2,1),(1451,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨2927, [(2,1),(7,1),(11,1),(19,1)]⟩,
  .inl 3,
  .inr ⟨2969, [(2,3),(7,1),(53,1)]⟩,
  .inl 23,
  .inl 3,
  .inl 29,
  .inl 7,
  .inl 3,
  .inl 17,
  .inl 5,
  .inl 3,
  .inr ⟨2963, [(2,1),(1481,1)]⟩,
  .inr ⟨2969, [(2,3),(7,1),(53,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨2999, [(2,1),(1499,1)]⟩,
  .inl 3,
  .inl 13,
  .inl 11,
  .inl 3,
  .inl 7,
  .inl 41,
  .inl 3,
  .inr ⟨3079, [(2,1),(3,4),(19,1)]⟩,
  .inl 5]

private theorem checked4 : ((List.range 48).all fun i =>
    checked (2049 + 4*(192+i)) (table4[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window4 (i : ℕ) (lo : 192 ≤ i) (hi : i < 240)
    (hq : (2049 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2049 + 4*i < p ∧ jacobiSym p (2049 + 4*i) = -1 ∧
      orderOf ((2049 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 192 + (i - 192) = i := by omega
  have h := List.all_eq_true.mp checked4 (i - 192) (List.mem_range.mpr (by omega))
  change checked (2049 + 4*(192 + (i - 192))) (table4[i - 192]?.getD (.inl 1)) = true at h
  rw [index] at h
  exact recover hq (by omega) h

private def table5 : Array (Sum ℕ Witness) :=
  #[.inl 3,
  .inl 23,
  .inl 7,
  .inl 3,
  .inl 5,
  .inl 13,
  .inl 3,
  .inr ⟨3061, [(2,2),(3,2),(5,1),(17,1)]⟩,
  .inr ⟨3089, [(2,4),(193,1)]⟩,
  .inl 3,
  .inr ⟨3083, [(2,1),(23,1),(67,1)]⟩,
  .inl 43,
  .inl 3,
  .inr ⟨3067, [(2,1),(3,1),(7,1),(73,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 7,
  .inl 17,
  .inl 3,
  .inl 5,
  .inr ⟨3119, [(2,1),(1559,1)]⟩,
  .inl 3,
  .inl 19,
  .inl 7,
  .inl 3,
  .inr ⟨3119, [(2,1),(1559,1)]⟩,
  .inl 11,
  .inl 3,
  .inr ⟨3163, [(2,1),(3,1),(17,1),(31,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 13,
  .inr ⟨3191, [(2,1),(5,1),(11,1),(29,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 47,
  .inl 3,
  .inl 7,
  .inl 29,
  .inl 3,
  .inr ⟨3203, [(2,1),(1601,1)]⟩,
  .inl 19,
  .inl 3,
  .inr ⟨3187, [(2,1),(3,3),(59,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 31,
  .inl 23]

private theorem checked5 : ((List.range 48).all fun i =>
    checked (2049 + 4*(240+i)) (table5[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window5 (i : ℕ) (lo : 240 ≤ i) (hi : i < 288)
    (hq : (2049 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2049 + 4*i < p ∧ jacobiSym p (2049 + 4*i) = -1 ∧
      orderOf ((2049 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 240 + (i - 240) = i := by omega
  have h := List.all_eq_true.mp checked5 (i - 240) (List.mem_range.mpr (by omega))
  change checked (2049 + 4*(240 + (i - 240))) (table5[i - 240]?.getD (.inl 1)) = true at h
  rw [index] at h
  exact recover hq (by omega) h

private def table6 : Array (Sum ℕ Witness) :=
  #[.inl 3,
  .inl 5,
  .inr ⟨3257, [(2,3),(11,1),(37,1)]⟩,
  .inl 3,
  .inr ⟨3257, [(2,3),(11,1),(37,1)]⟩,
  .inr ⟨3253, [(2,2),(3,1),(271,1)]⟩,
  .inl 3,
  .inr ⟨3299, [(2,1),(17,1),(97,1)]⟩,
  .inl 53,
  .inl 3,
  .inl 7,
  .inl 5,
  .inl 3,
  .inr ⟨3259, [(2,1),(3,2),(181,1)]⟩,
  .inr ⟨3299, [(2,1),(17,1),(97,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 7,
  .inl 3,
  .inl 29,
  .inl 17,
  .inl 3,
  .inl 11,
  .inl 37,
  .inl 3,
  .inr ⟨3307, [(2,1),(3,1),(19,1),(29,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨3323, [(2,1),(11,1),(151,1)]⟩,
  .inl 31,
  .inl 3,
  .inl 5,
  .inr ⟨3359, [(2,1),(23,1),(73,1)]⟩,
  .inl 3,
  .inl 47,
  .inl 13,
  .inl 3,
  .inl 17,
  .inl 7,
  .inl 3,
  .inr ⟨3413, [(2,2),(853,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨3391, [(2,1),(3,1),(5,1),(113,1)]⟩,
  .inl 11,
  .inl 3,
  .inl 5,
  .inr ⟨3407, [(2,1),(13,1),(131,1)]⟩]

private theorem checked6 : ((List.range 48).all fun i =>
    checked (2049 + 4*(288+i)) (table6[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window6 (i : ℕ) (lo : 288 ≤ i) (hi : i < 336)
    (hq : (2049 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2049 + 4*i < p ∧ jacobiSym p (2049 + 4*i) = -1 ∧
      orderOf ((2049 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 288 + (i - 288) = i := by omega
  have h := List.all_eq_true.mp checked6 (i - 288) (List.mem_range.mpr (by omega))
  change checked (2049 + 4*(288 + (i - 288))) (table6[i - 288]?.getD (.inl 1)) = true at h
  rw [index] at h
  exact recover hq (by omega) h

private def table7 : Array (Sum ℕ Witness) :=
  #[.inl 3,
  .inl 43,
  .inl 19,
  .inl 3,
  .inl 7,
  .inr ⟨3463, [(2,1),(3,1),(577,1)]⟩,
  .inl 3,
  .inl 11,
  .inl 5,
  .inl 3,
  .inr ⟨3461, [(2,2),(5,1),(173,1)]⟩,
  .inl 7,
  .inl 3,
  .inl 5,
  .inr ⟨3461, [(2,2),(5,1),(173,1)]⟩,
  .inl 3,
  .inr ⟨3467, [(2,1),(1733,1)]⟩,
  .inr ⟨3529, [(2,3),(3,2),(7,2)]⟩,
  .inl 3,
  .inr ⟨3499, [(2,1),(3,1),(11,1),(53,1)]⟩,
  .inl 23,
  .inl 3,
  .inl 59,
  .inl 5,
  .inl 3,
  .inl 7,
  .inl 13,
  .inl 3,
  .inl 5,
  .inl 11,
  .inl 3,
  .inr ⟨3541, [(2,2),(3,1),(5,1),(59,1)]⟩,
  .inl 7,
  .inl 3,
  .inr ⟨3581, [(2,2),(5,1),(179,1)]⟩,
  .inr ⟨3583, [(2,1),(3,2),(199,1)]⟩,
  .inl 3,
  .inr ⟨3559, [(2,1),(3,1),(593,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 11,
  .inr ⟨3559, [(2,1),(3,1),(593,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 43,
  .inl 3,
  .inl 7,
  .inr ⟨3583, [(2,1),(3,2),(199,1)]⟩]

private theorem checked7 : ((List.range 48).all fun i =>
    checked (2049 + 4*(336+i)) (table7[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window7 (i : ℕ) (lo : 336 ≤ i) (hi : i < 384)
    (hq : (2049 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2049 + 4*i < p ∧ jacobiSym p (2049 + 4*i) = -1 ∧
      orderOf ((2049 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 336 + (i - 336) = i := by omega
  have h := List.all_eq_true.mp checked7 (i - 336) (List.mem_range.mpr (by omega))
  change checked (2049 + 4*(336 + (i - 336))) (table7[i - 336]?.getD (.inl 1)) = true at h
  rw [index] at h
  exact recover hq (by omega) h

private def table8 : Array (Sum ℕ Witness) :=
  #[.inl 3,
  .inl 37,
  .inr ⟨3613, [(2,2),(3,1),(7,1),(43,1)]⟩,
  .inl 3,
  .inl 13,
  .inl 5,
  .inl 3,
  .inr ⟨3637, [(2,2),(3,2),(101,1)]⟩,
  .inr ⟨3623, [(2,1),(1811,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 19,
  .inl 3,
  .inr ⟨3643, [(2,1),(3,1),(607,1)]⟩,
  .inl 11,
  .inl 3,
  .inl 41,
  .inl 13,
  .inl 3,
  .inl 7,
  .inl 5,
  .inl 3,
  .inr ⟨3701, [(2,2),(5,2),(37,1)]⟩,
  .inr ⟨3691, [(2,1),(3,2),(5,1),(41,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 7,
  .inl 3,
  .inr ⟨3779, [(2,1),(1889,1)]⟩,
  .inr ⟨3719, [(2,1),(11,1),(13,2)]⟩,
  .inl 3,
  .inr ⟨3719, [(2,1),(11,1),(13,2)]⟩,
  .inl 47,
  .inl 3,
  .inl 61,
  .inl 5,
  .inl 3,
  .inr ⟨3739, [(2,1),(3,1),(7,1),(89,1)]⟩,
  .inl 37,
  .inl 3,
  .inl 5,
  .inl 23,
  .inl 3,
  .inl 13,
  .inr ⟨3767, [(2,1),(7,1),(269,1)]⟩,
  .inl 3,
  .inr ⟨3797, [(2,2),(13,1),(73,1)]⟩,
  .inl 7]

private theorem checked8 : ((List.range 48).all fun i =>
    checked (2049 + 4*(384+i)) (table8[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window8 (i : ℕ) (lo : 384 ≤ i) (hi : i < 432)
    (hq : (2049 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2049 + 4*i < p ∧ jacobiSym p (2049 + 4*i) = -1 ∧
      orderOf ((2049 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 384 + (i - 384) = i := by omega
  have h := List.all_eq_true.mp checked8 (i - 384) (List.mem_range.mpr (by omega))
  change checked (2049 + 4*(384 + (i - 384))) (table8[i - 384]?.getD (.inl 1)) = true at h
  rw [index] at h
  exact recover hq (by omega) h

private def table9 : Array (Sum ℕ Witness) :=
  #[.inl 3,
  .inl 19,
  .inl 5,
  .inl 3,
  .inr ⟨3803, [(2,1),(1901,1)]⟩,
  .inr ⟨3863, [(2,1),(1931,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 13,
  .inl 3,
  .inl 11,
  .inr ⟨3833, [(2,3),(479,1)]⟩,
  .inl 3,
  .inl 7,
  .inr ⟨3853, [(2,2),(3,2),(107,1)]⟩,
  .inl 3,
  .inl 23,
  .inl 5,
  .inl 3,
  .inr ⟨3877, [(2,2),(3,1),(17,1),(19,1)]⟩,
  .inl 7,
  .inl 3,
  .inl 5,
  .inl 53,
  .inl 3,
  .inr ⟨3911, [(2,1),(5,1),(17,1),(23,1)]⟩,
  .inr ⟨3911, [(2,1),(5,1),(17,1),(23,1)]⟩,
  .inl 3,
  .inr ⟨3911, [(2,1),(5,1),(17,1),(23,1)]⟩,
  .inl 17,
  .inl 3,
  .inl 47,
  .inl 5,
  .inl 3,
  .inl 7,
  .inr ⟨3919, [(2,1),(3,1),(653,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨3967, [(2,1),(3,1),(661,1)]⟩,
  .inl 3,
  .inl 31,
  .inl 7,
  .inl 3,
  .inl 11,
  .inl 59,
  .inl 3,
  .inl 17,
  .inl 5]

private theorem checked9 : ((List.range 48).all fun i =>
    checked (2049 + 4*(432+i)) (table9[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window9 (i : ℕ) (lo : 432 ≤ i) (hi : i < 480)
    (hq : (2049 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2049 + 4*i < p ∧ jacobiSym p (2049 + 4*i) = -1 ∧
      orderOf ((2049 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 432 + (i - 432) = i := by omega
  have h := List.all_eq_true.mp checked9 (i - 432) (List.mem_range.mpr (by omega))
  change checked (2049 + 4*(432 + (i - 432))) (table9[i - 432]?.getD (.inl 1)) = true at h
  rw [index] at h
  exact recover hq (by omega) h

private def table10 : Array (Sum ℕ Witness) :=
  #[.inl 3,
  .inl 29,
  .inl 41,
  .inl 3,
  .inl 5,
  .inr ⟨4007, [(2,1),(2003,1)]⟩,
  .inl 3,
  .inl 7,
  .inr ⟨4007, [(2,1),(2003,1)]⟩,
  .inl 3,
  .inl 19,
  .inr ⟨4051, [(2,1),(3,4),(5,2)]⟩,
  .inl 3,
  .inr ⟨4027, [(2,1),(3,1),(11,1),(61,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 37,
  .inl 11,
  .inl 3,
  .inl 5,
  .inr ⟨4073, [(2,3),(509,1)]⟩,
  .inl 3,
  .inr ⟨4091, [(2,1),(5,1),(409,1)]⟩,
  .inl 31,
  .inl 3,
  .inl 13,
  .inr ⟨4079, [(2,1),(2039,1)]⟩,
  .inl 3,
  .inl 7,
  .inl 5,
  .inl 3,
  .inr ⟨4099, [(2,1),(3,1),(683,1)]⟩]

private theorem checked10 : ((List.range 32).all fun i =>
    checked (2049 + 4*(480+i)) (table10[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window10 (i : ℕ) (lo : 480 ≤ i) (hi : i < 512)
    (hq : (2049 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2049 + 4*i < p ∧ jacobiSym p (2049 + 4*i) = -1 ∧
      orderOf ((2049 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 480 + (i - 480) = i := by omega
  have h := List.all_eq_true.mp checked10 (i - 480) (List.mem_range.mpr (by omega))
  change checked (2049 + 4*(480 + (i - 480))) (table10[i - 480]?.getD (.inl 1)) = true at h
  rw [index] at h
  exact recover hq (by omega) h

theorem result : OMA.R_mo_504015_R1_H1_R1.H2 := by
  intro q hq hlo hhi hm
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, q = 2049 + 4*i := ⟨(q-2049)/4, by omega⟩
  by_cases bound0 : i < 48
  · exact window0 i (by omega) bound0 hq
  by_cases bound1 : i < 96
  · exact window1 i (by omega) bound1 hq
  by_cases bound2 : i < 144
  · exact window2 i (by omega) bound2 hq
  by_cases bound3 : i < 192
  · exact window3 i (by omega) bound3 hq
  by_cases bound4 : i < 240
  · exact window4 i (by omega) bound4 hq
  by_cases bound5 : i < 288
  · exact window5 i (by omega) bound5 hq
  by_cases bound6 : i < 336
  · exact window6 i (by omega) bound6 hq
  by_cases bound7 : i < 384
  · exact window7 i (by omega) bound7 hq
  by_cases bound8 : i < 432
  · exact window8 i (by omega) bound8 hq
  by_cases bound9 : i < 480
  · exact window9 i (by omega) bound9 hq
  by_cases bound10 : i < 512
  · exact window10 i (by omega) bound10 hq

  omega

end PrimitiveWindow504015

theorem OMA.solution : OMA.R_mo_504015_R1_H1_R1.H2 := PrimitiveWindow504015.result
