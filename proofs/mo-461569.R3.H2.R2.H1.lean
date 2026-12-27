import OMAReductions.R_mo_461569_R3_H2_R2

-- Credit: @samuelkahessay
-- Squaring six powers of ten gives total raw coefficient weight 36.
-- Each possible carry loses 9, and at most two positions can carry.

-- Decimal digit recursion as in @MonMothma1ABY's reduction mo-461569.R3.H2.R2.
-- A carry loses nine units of digit sum and needs a coefficient of at least nine.
private theorem carryBound : ∀ (f : ℕ → ℕ) (b u v : ℕ),
    (∑ k ∈ Finset.range b, f k) = 36 →
    (∀ k < b, f k ≤ 18) →
    (∀ k < b, (10 ≤ f k ∨ (0 < k ∧ 9 ≤ f k ∧ 9 ≤ f (k - 1))) → k = u ∨ k = v) →
    (Nat.digits 10 (∑ k ∈ Finset.range b, f k * 10 ^ k)).sum ≠ 9 := by
  intro f b u v hsum hbound hpos
  have peel (c x y : ℕ) :
      (Nat.digits 10 (c + (y * 10 + x))).sum =
        (c + x) % 10 + (Nat.digits 10 ((c + x) / 10 + y)).sum := by
    rw [show c + (y * 10 + x) = c + x + 10 * y by omega]
    by_cases h : c + x + 10 * y = 0
    · rw [show c = 0 by omega, show x = 0 by omega, show y = 0 by omega]
      decide
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons,
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide)]
  let cost (i : ℕ) : ℕ := (if i = u then 1 else 0) + (if i = v then 1 else 0)
  have total : (∑ k ∈ Finset.range b, cost k) ≤ 2 := by
    simp only [cost, Finset.sum_add_distrib, Finset.sum_ite_eq']
    split_ifs <;> decide
  have suffix (m i c : ℕ) (hi : i + m ≤ b) (hc : c ≤ 1)
      (prev : 0 < c → 0 < i ∧ 9 ≤ f (i - 1)) :
      c + (∑ k ∈ Finset.range m, f (i + k)) ≤
        (Nat.digits 10 (c + ∑ k ∈ Finset.range m, f (i + k) * 10 ^ k)).sum +
          9 * ∑ k ∈ Finset.range m, cost (i + k) := by
    induction m generalizing i c with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> decide
    | succ m ih =>
      have hfi := hbound i (by omega)
      have hq : (c + f i) / 10 ≤ 1 := by omega
      have charge : (c + f i) / 10 ≤ cost i := by
        by_cases h : 0 < (c + f i) / 10
        · have key : 10 ≤ f i ∨ (0 < i ∧ 9 ≤ f i ∧ 9 ≤ f (i - 1)) := by
            by_cases hd : 10 ≤ f i
            · exact Or.inl hd
            obtain ⟨hp, hf⟩ := prev (by omega)
            exact Or.inr ⟨hp, by omega, hf⟩
          rcases hpos i (by omega) key with hu | hv
          · simp only [cost, if_pos hu]
            omega
          · simp only [cost, if_pos hv]
            omega
        · omega
      have tail := ih (i + 1) ((c + f i) / 10) (by omega) hq (by
        intro h
        rw [Nat.add_sub_cancel]
        omega)
      have shift (k : ℕ) : i + (k + 1) = i + 1 + k := by omega
      have splitSum (g : ℕ → ℕ) :
          (∑ k ∈ Finset.range (m + 1), g (i + k)) =
            (∑ k ∈ Finset.range m, g (i + 1 + k)) + g i := by
        rw [Finset.sum_range_succ', Nat.add_zero]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [shift k]
      have splitVal :
          (∑ k ∈ Finset.range (m + 1), f (i + k) * 10 ^ k) =
            (∑ k ∈ Finset.range m, f (i + 1 + k) * 10 ^ k) * 10 + f i := by
        rw [Finset.sum_range_succ', Finset.sum_mul, Nat.add_zero, pow_zero, mul_one]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [shift k, pow_succ, mul_assoc]
      rw [splitSum f, splitSum cost, splitVal, peel]
      omega
  have h := suffix b 0 0 (by omega) (by decide) (by omega)
  simp only [Nat.zero_add, hsum] at h
  omega

-- For the digit-sum problem of @jarrettbranch (MathOverflow 461569),
-- use the four-distinct-exponents argument in the sprint's DIGITS.md.
private def p9Unit (a k : ℕ) : ℕ := if k = a then 1 else 0

private def p9Shift (s : Finset ℕ) (a k : ℕ) : ℕ :=
  ∑ i ∈ s, p9Unit (a + i) k

private lemma p9Shift_le (s : Finset ℕ) (a k : ℕ) : p9Shift s a k ≤ 1 := by
  calc
    p9Shift s a k ≤ ∑ i ∈ s, if i = k - a then (1 : ℕ) else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold p9Unit
      split_ifs <;> omega
    _ ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split <;> omega

-- The terms of the square that contain at least one of the four distinct powers.
private def p9Base (s : Finset ℕ) (v w k : ℕ) : ℕ :=
  (∑ i ∈ s, p9Shift s i k) + 2 * p9Shift s v k + 2 * p9Shift s w k

private lemma p9Base_le (s : Finset ℕ) (hs : s.card = 4) (v w k : ℕ) :
    p9Base s v w k ≤ 8 := by
  have h : (∑ i ∈ s, p9Shift s i k) ≤ 4 := by
    simpa [hs] using Finset.sum_le_card_nsmul s (fun i => p9Shift s i k) 1
      (fun i _ => p9Shift_le s i k)
  unfold p9Base
  have hv := p9Shift_le s v k
  have hw := p9Shift_le s w k
  omega

private def p9Coeff (s : Finset ℕ) (v w k : ℕ) : ℕ :=
  p9Base s v w k + p9Unit (v + v) k + 2 * p9Unit (v + w) k + p9Unit (w + w) k

private lemma p9Eval (s : Finset ℕ) (v w m : ℕ) (hs : ∀ i ∈ s, i ≤ m)
    (hv : v ≤ m) (hw : w ≤ m) (x : ℕ) :
    (∑ k ∈ Finset.range (m + m + 1), p9Coeff s v w k * x ^ k) =
      ((∑ i ∈ s, x ^ i) + x ^ v + x ^ w) ^ 2 := by
  have unit (a : ℕ) (ha : a ≤ m + m) :
      (∑ k ∈ Finset.range (m + m + 1), p9Unit a k * x ^ k) = x ^ a := by
    simp [p9Unit, ite_mul, show a < m + m + 1 by omega]
  have shift (a : ℕ) (ha : a ≤ m) :
      (∑ k ∈ Finset.range (m + m + 1), p9Shift s a k * x ^ k) = x ^ a * ∑ i ∈ s, x ^ i := by
    simp only [p9Shift, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [unit (a + i) (Nat.add_le_add ha (hs i hi)), pow_add]
  have square :
      (∑ k ∈ Finset.range (m + m + 1), (∑ i ∈ s, p9Shift s i k) * x ^ k) =
        (∑ i ∈ s, x ^ i) ^ 2 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => shift i (hs i hi)
  simp only [p9Coeff, p9Base, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    square, shift v hv, shift w hw, unit (v + v) (by omega), unit (v + w) (by omega),
    unit (w + w) (by omega), pow_add]
  ring

private theorem manyDigits (carry : ∀ (f : ℕ → ℕ) (b u v : ℕ),
    (∑ k ∈ Finset.range b, f k) = 36 →
    (∀ k < b, f k ≤ 18) →
    (∀ k < b, (10 ≤ f k ∨ (0 < k ∧ 9 ≤ f k ∧ 9 ≤ f (k - 1))) → k = u ∨ k = v) →
    (Nat.digits 10 (∑ k ∈ Finset.range b, f k * 10 ^ k)).sum ≠ 9)
    (s : Finset ℕ) (hs : s.card = 4) (v w : ℕ) (hvw : v ≤ w) :
    (Nat.digits 10 (((∑ k ∈ s, 10 ^ k) + 10 ^ v + 10 ^ w : ℕ) ^ 2)).sum ≠ 9 := by
  let m := s.sup id + w
  have hm (i : ℕ) (hi : i ∈ s) : i ≤ m := by
    have : i ≤ s.sup id := Finset.le_sup (f := id) hi
    unfold m
    omega
  have hw : w ≤ m := Nat.le_add_left _ _
  have heval := p9Eval s v w m hm (hvw.trans hw) hw
  rw [← heval 10]
  apply carry _ _ (v + w) (w + w)
  · simpa [hs] using heval 1
  · intro k _
    have h := p9Base_le s hs v w k
    unfold p9Coeff p9Unit
    split_ifs <;> omega
  · intro k _ hk
    by_contra! h
    have hbase := p9Base_le s hs v w k
    simp only [p9Coeff, p9Unit, if_neg h.1, if_neg h.2] at hk
    rcases hk with hk | ⟨hpos, hk, hprev⟩
    · split_ifs at hk <;> omega
    · -- The first possible extra unit at v + v has no incoming carry.
      have he : k = v + v := by split_ifs at hk <;> omega
      have hbefore := p9Base_le s hs v w (k - 1)
      split_ifs at hprev <;> omega

-- For the digit-sum-six case of @MonMothma1ABY’s reduction of MO 461569.
-- The six terms in the square, before decimal carries.
private def p10Coeff (a b c p q k : ℕ) : ℕ :=
  (if k = 0 then a ^ 2 else 0) +
  (if k = p then 2 * a * b else 0) +
  (if k = p + p then b ^ 2 else 0) +
  (if k = q then 2 * a * c else 0) +
  (if k = p + q then 2 * b * c else 0) +
  (if k = q + q then c ^ 2 else 0)

private lemma p10Eval (a b c p q x : ℕ) (hpq : p < q) :
    (∑ k ∈ Finset.range (q + q + 1), p10Coeff a b c p q k * x ^ k) =
      (a + b * x ^ p + c * x ^ q) ^ 2 := by
  have term (j d : ℕ) (hj : j ≤ q + q) :
      (∑ k ∈ Finset.range (q + q + 1), (if k = j then d else 0) * x ^ k) =
        d * x ^ j := by
    simp [ite_mul, show j < q + q + 1 by omega]
  simp only [p10Coeff, add_mul, Finset.sum_add_distrib]
  rw [term 0 _ (by omega), term p _ (by omega), term (p + p) _ (by omega),
    term q _ (by omega), term (p + q) _ (by omega), term (q + q) _ le_rfl]
  simp only [pow_add, pow_zero]
  ring

-- A coefficient 9 at the units position or after a gap cannot carry.
private def p10Good (p q u v k d : ℕ) : Prop :=
  d ≤ 18 ∧ (9 ≤ d → k = u ∨ k = v ∨ (d = 9 ∧ (k = 0 ∨ (k = q + q ∧ p + 1 < q))))

-- Only the two middle terms can coincide.
private def p10Table (a b c p q u v : ℕ) : Prop :=
  let G := p10Good p q u v
  G 0 (a ^ 2) ∧ G p (2 * a * b) ∧
  G (p + q) (2 * b * c) ∧ G (q + q) (c ^ 2) ∧
  (p + p ≠ q → G (p + p) (b ^ 2) ∧ G q (2 * a * c)) ∧
  (p + p = q → G q (b ^ 2 + 2 * a * c))

private lemma p10Positions (a b c p q u v : ℕ) (hp : 0 < p) (hpq : p < q)
    (h : p10Table a b c p q u v) :
    (∀ k, p10Coeff a b c p q k ≤ 18) ∧
    (∀ k, (10 ≤ p10Coeff a b c p q k ∨
      (0 < k ∧ 9 ≤ p10Coeff a b c p q k ∧ 9 ≤ p10Coeff a b c p q (k - 1))) →
      k = u ∨ k = v) := by
  have pts (k : ℕ) : p10Good p q u v k (p10Coeff a b c p q k) ∧
      (p10Coeff a b c p q k = 0 ∨ k ≤ p + q ∨ k = q + q) := by
    have hz : p10Good p q u v k 0 := by simp [p10Good]
    dsimp [p10Table] at h
    unfold p10Coeff
    grind
  refine ⟨fun k => (pts k).1.1, fun k hk => ?_⟩
  have hk' := (pts k).1.2 (by omega)
  have := (pts (k - 1)).2
  omega

private theorem fewDigits (carry : ∀ (f : ℕ → ℕ) (b u v : ℕ),
    (∑ k ∈ Finset.range b, f k) = 36 →
    (∀ k < b, f k ≤ 18) →
    (∀ k < b, (10 ≤ f k ∨ (0 < k ∧ 9 ≤ f k ∧ 9 ≤ f (k - 1))) → k = u ∨ k = v) →
    (Nat.digits 10 (∑ k ∈ Finset.range b, f k * 10 ^ k)).sum ≠ 9)
    (a b c p q : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 4) (hc : 1 ≤ c) (hc' : c ≤ 4)
    (hs : a + b + c = 6) (hp : 0 < p) (hpq : p < q) (hq : 5 ≤ q) :
    (Nat.digits 10 ((a + b * 10 ^ p + c * 10 ^ q) ^ 2)).sum ≠ 9 := by
  obtain ⟨u, v, h⟩ : ∃ u v, p10Table a b c p q u v := by
    have hb : b = 6 - (a + c) := by omega
    subst b
    -- Enumerate (a,c) in lexicographic order. Their sum determines b.
    interval_cases a <;> interval_cases c <;> try omega
    · exact ⟨p + p, q, by norm_num [p10Table, p10Good]⟩
    · exact ⟨p + p, p + q, by norm_num [p10Table, p10Good]; omega⟩
    -- For (1,2,3), a collision at q forces a gap before the final 9.
    · by_cases he : p + p = q
      · exact ⟨q, p + q, by norm_num [p10Table, p10Good, he]; omega⟩
      · exact ⟨q + q, p + q, by norm_num [p10Table, p10Good, he]⟩
    · exact ⟨q, q + q, by norm_num [p10Table, p10Good]⟩
    · exact ⟨p, p + p, by norm_num [p10Table, p10Good]; omega⟩
    · exact ⟨q, q, by norm_num [p10Table, p10Good]⟩
    · exact ⟨q, q + q, by norm_num [p10Table, p10Good]⟩
    · exact ⟨q, q + q, by norm_num [p10Table, p10Good]⟩
    · exact ⟨p, q, by norm_num [p10Table, p10Good]⟩
    · exact ⟨0, q, by norm_num [p10Table, p10Good]⟩
    · exact ⟨q, q + q, by norm_num [p10Table, p10Good]⟩
    · exact ⟨0, q, by norm_num [p10Table, p10Good]⟩
    · exact ⟨0, q, by norm_num [p10Table, p10Good]⟩
  obtain ⟨bound, pos⟩ := p10Positions a b c p q u v hp hpq h
  rw [← p10Eval a b c p q 10 hpq]
  exact carry _ _ u v (by simpa [hs] using p10Eval a b c p q 1 hpq)
    (fun k _ => bound k) (fun k _ => pos k)

-- For the digit-sum-six step of @MonMothma1ABY's reduction of MathOverflow 461569.
-- Record each decimal position as many times as its digit.
private lemma p11Powers (n : ℕ) :
    ∃ m : Multiset ℕ, m.card = (Nat.digits 10 n).sum ∧
      n = (m.map (fun k => 10 ^ k)).sum ∧ (n % 10 ≠ 0 → 0 ∈ m) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0, by simp, by simp, by simp⟩
    obtain ⟨m, hcard, heq, _⟩ := ih (n / 10) (Nat.div_lt_self (by omega) (by decide))
    refine ⟨Multiset.replicate (n % 10) 0 + m.map Nat.succ, ?_, ?_, ?_⟩
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.sum_cons]
      simp [hcard]
    · simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
        Multiset.sum_replicate, pow_zero, smul_eq_mul, mul_one, Multiset.map_map,
        Function.comp_def, pow_succ, Multiset.sum_map_mul_right]
      rw [← heq, mul_comm, Nat.mod_add_div]
    · intro h
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_replicate.mpr ⟨h, rfl⟩))

private lemma p11Four (m : Multiset ℕ) (hm : m.card = 6) (h : 4 ≤ m.toFinset.card) :
    ∃ (s : Finset ℕ) (v w : ℕ), s.card = 4 ∧ v ≤ w ∧
      (m.map (fun k => 10 ^ k)).sum = (∑ k ∈ s, 10 ^ k) + 10 ^ v + 10 ^ w := by
  obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq h
  have hle : s.val ≤ m := (Finset.val_le_iff.mpr hsub).trans (Multiset.dedup_le m)
  have htwo : (m - s.val).card = 2 := by
    rw [Multiset.card_sub hle, hm, show s.val.card = 4 from hs]
  obtain ⟨v, w, hvw⟩ := Multiset.card_eq_two.mp htwo
  have hsum : (m.map (fun k => 10 ^ k)).sum = (∑ k ∈ s, 10 ^ k) + 10 ^ v + 10 ^ w := by
    conv_lhs => rw [← Multiset.sub_add_cancel hle, hvw]
    rw [Multiset.map_add, Multiset.sum_add, Finset.sum_eq_multiset_sum]
    simp [add_assoc, add_comm]
  rcases le_total v w with h | h
  · exact ⟨s, v, w, hs, h, hsum⟩
  · exact ⟨s, w, v, hs, h, by rw [hsum, add_right_comm]⟩

private lemma p11Cover (s : Finset ℕ) (hs : s.card < 4) (h0 : 0 ∈ s)
    (q : ℕ) (hq : q ∈ s) (hbig : 5 ≤ q) (hmax : ∀ i ∈ s, i ≤ q) :
    ∃ p : ℕ, 0 < p ∧ p < q ∧ s ⊆ {0, p, q} := by
  let t := (s.erase 0).erase q
  have ht : t.card ≤ 1 := by
    dsimp [t]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega, hq⟩),
        Finset.card_erase_of_mem h0]
    omega
  obtain ⟨p, hp, hpq, ht'⟩ : ∃ p : ℕ, 0 < p ∧ p < q ∧ ∀ i ∈ t, i = p := by
    by_cases h : t.Nonempty
    · obtain ⟨p, hp⟩ := h
      obtain ⟨hpq, hp'⟩ := Finset.mem_erase.mp hp
      obtain ⟨hp0, hps⟩ := Finset.mem_erase.mp hp'
      exact ⟨p, Nat.pos_of_ne_zero hp0, lt_of_le_of_ne (hmax p hps) hpq,
        fun i hi => Finset.card_le_one.mp ht i hi p hp⟩
    · exact ⟨1, by decide, by omega, fun i hi => (h ⟨i, hi⟩).elim⟩
  refine ⟨p, hp, hpq, ?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hi0 : i = 0
  · exact .inl hi0
  by_cases hiq : i = q
  · exact .inr (.inr hiq)
  exact .inr (.inl (ht' i (Finset.mem_erase.mpr ⟨hiq, Finset.mem_erase.mpr ⟨hi0, hi⟩⟩)))

-- Pad with a zero coefficient at position 1 if only the two endpoints occur.
private lemma p11Sparse (n : ℕ) (hn : 375501 < n) (m : Multiset ℕ) (hm : m.card = 6)
    (heq : n = (m.map (fun k => 10 ^ k)).sum) (h0 : 0 ∈ m) (hs : m.toFinset.card < 4) :
    ∃ a b c p q : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ a + b + c = 6 ∧
      0 < p ∧ p < q ∧ 5 ≤ q ∧ n = a + b * 10 ^ p + c * 10 ^ q := by
  have hzero : 0 ∈ m.toFinset := Multiset.mem_toFinset.mpr h0
  let q := m.toFinset.max' ⟨0, hzero⟩
  have hq : q ∈ m.toFinset := Finset.max'_mem _ _
  have hmax : ∀ i ∈ m.toFinset, i ≤ q := fun i hi => Finset.le_max' _ i hi
  have hsum : n = ∑ i ∈ m.toFinset, m.count i * 10 ^ i := by
    rw [heq, Finset.sum_multiset_map_count]
    simp only [smul_eq_mul]
  have hbig : 5 ≤ q := by
    by_contra! h
    have : n ≤ 60000 := calc
      n = ∑ i ∈ m.toFinset, m.count i * 10 ^ i := hsum
      _ ≤ ∑ i ∈ m.toFinset, m.count i * 10 ^ 4 := by
        refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
        exact Nat.pow_le_pow_right (by decide) ((hmax i hi).trans (by omega))
      _ = 60000 := by
        rw [← Finset.sum_mul, Multiset.toFinset_sum_count_eq, hm]
        decide
    omega
  obtain ⟨p, hp, hpq, hsub⟩ := p11Cover m.toFinset hs hzero q hq hbig hmax
  have h0' : 0 ∉ ({p, q} : Finset ℕ) := by simp; omega
  have hp' : p ∉ ({q} : Finset ℕ) := by simp [hpq.ne]
  refine ⟨m.count 0, m.count p, m.count q, p, q, Multiset.count_pos.mpr h0,
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq), ?_, hp, hpq, hbig, ?_⟩
  · have h := Multiset.sum_count_eq_card (m := m) (s := {0, p, q})
      (fun i hi => hsub (Multiset.mem_toFinset.mpr hi))
    rwa [Finset.sum_insert h0', Finset.sum_insert hp', Finset.sum_singleton, ← add_assoc, hm] at h
  · rw [hsum, Finset.sum_subset hsub, Finset.sum_insert h0', Finset.sum_insert hp',
        Finset.sum_singleton, pow_zero, mul_one, add_assoc]
    intro i _ hi
    rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi), zero_mul]

private theorem splitDigits (n : ℕ) (hn : 375501 < n) (ht : n % 10 ≠ 0)
    (hex : ¬ ∃ a d : ℕ, 2 ≤ a ∧ 1 ≤ d ∧ d ≤ 9 ∧ n = 10 ^ a + d)
    (hsplit : ∀ A B k : ℕ, 0 < A → 0 < B → n = 10 ^ k * A + B →
      B ^ 2 < 10 ^ k → 10 ^ k ≤ 2 * A * B)
    (hs : (Nat.digits 10 n).sum = 6) :
    (∃ (s : Finset ℕ) (v w : ℕ), s.card = 4 ∧ v ≤ w ∧ n = (∑ k ∈ s, 10 ^ k) + 10 ^ v + 10 ^ w) ∨
    (∃ a b c p q : ℕ, 1 ≤ a ∧ a ≤ 4 ∧ 1 ≤ c ∧ c ≤ 4 ∧ a + b + c = 6 ∧
      0 < p ∧ p < q ∧ 5 ≤ q ∧ n = a + b * 10 ^ p + c * 10 ^ q) := by
  obtain ⟨m, hm, heq, hzero⟩ := p11Powers n
  rw [hs] at hm
  rcases le_or_gt 4 m.toFinset.card with h | h
  · left
    rw [heq]
    exact p11Four m hm h
  right
  obtain ⟨a, b, c, p, q, ha, hc, hsum, hp, hpq, hq, he⟩ :=
    p11Sparse n hn m hm heq (hzero ht) h
  refine ⟨a, b, c, p, q, ha, ?_, hc, ?_, hsum, hp, hpq, hq, he⟩
  · by_contra! h
    have hb : b = 0 := by omega
    have hc1 : c = 1 := by omega
    apply hex
    exact ⟨q, a, by omega, ha, by omega, by simpa [hb, hc1, add_comm] using he⟩
  · by_contra! h
    have hb : b = 0 := by omega
    have ha1 : a = 1 := by omega
    have hc5 : c = 5 := by omega
    have hpow : 10 ^ 5 ≤ (10 : ℕ) ^ q := Nat.pow_le_pow_right (by decide) hq
    have hform : n = 10 ^ q * 5 + 1 := by
      simpa [hb, ha1, hc5, add_comm, mul_comm] using he
    have := hsplit 5 1 q (by decide) (by decide) hform (by omega)
    omega

theorem OMA.solution : OMA.R_mo_461569_R3_H2_R2.H1 := by
  intro n hn ht hex hsplit hs
  rcases splitDigits n hn ht hex hsplit hs with h | h
  · obtain ⟨s, v, w, hcard, hvw, he⟩ := h
    rw [he]
    exact manyDigits carryBound s hcard v w hvw
  · obtain ⟨a, b, c, p, q, ha, ha', hc, hc', hsum, hp, hpq, hq, he⟩ := h
    rw [he]
    exact fewDigits carryBound a b c p q ha ha' hc hc' hsum hp hpq hq
