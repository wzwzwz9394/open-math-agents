import OMAStatements.S_oeis_a252867

-- Credit: @sobrien032
-- Credit: @JasonZhu314
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e968926c1fa1ed38b3777caa08125004b086b9e6/proofs/oeis-a252867.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a252867.main := by
  intro f hf
  have ne {i j : ℕ} (h : i < j) : f i ≠ f j := by
    by_cases hj : j ≤ 2
    · rw [hf.1 i (by omega), hf.1 j hj]
      omega
    exact (hf.2 j (by omega)).1.1 i h
  have inj : Function.Injective f := by
    intro i j h
    exact le_antisymm (le_of_not_gt fun h' => ne h' h.symm) (le_of_not_gt fun h' => ne h' h)
  have escape (B : ℕ) : ∃ N, ∀ n, N ≤ n → B < f n :=
    Filter.tendsto_atTop_atTop.mp inj.nat_tendsto_atTop (B+1)
  have adj (n : ℕ) (hn : 2 ≤ n) : f n &&& f (n+1) = 0 := by
    simpa only [Nat.add_sub_cancel, Nat.and_comm] using (hf.2 (n+1) (by omega)).1.2.2

  -- A missing mask must intersect a whole tail.
  have tail (m : ℕ) (miss : ∀ j, f j ≠ m) :
      ∃ N, ∀ n ≥ N, m &&& f n ≠ 0 := by
    obtain ⟨N, hN⟩ := escape m
    suffices ∃ i ≥ N+2, m &&& f i ≠ 0 by
      obtain ⟨i, hi, hit⟩ := this
      refine ⟨i, ?_⟩
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hit
      | succ n hn ih =>
        intro sep
        exact (hN (n+2) (by omega)).not_ge ((hf.2 (n+2) (by omega)).2
          ⟨fun j _ => miss j, by simpa using ih, by simpa using sep⟩)
    -- Otherwise f n OR m is fresh for large n. The greedy rule then
    -- traps one parity of the sequence below a fixed power of two.
    by_contra! disj
    obtain ⟨L, hL⟩ := escape ((Finset.range (N+2)).sup f)
    let T := N+2+L
    let k := m + f T
    have big : m + f T < 2^k := Nat.lt_two_pow_self
    have bound (i : ℕ) : f (T+2*i) < 2^k := by
      induction i with
      | zero => simpa using (show f T < 2^k by omega)
      | succ i ih =>
        let n := T+2*i
        have hn : N+2 ≤ n := by unfold n T; omega
        have hn' : L ≤ n := by unfold n T; omega
        rw [Nat.mul_succ, ← Nat.add_assoc]
        refine lt_of_le_of_lt ((hf.2 (n+2) (by omega)).2 ?_)
          (Nat.or_lt_two_pow ih (show m < 2^k by omega))
        refine ⟨?_, ?_, ?_⟩
        · intro j _ hj
          by_cases h : N+2 ≤ j
          · have ha := disj j h
            rw [hj, Nat.and_or_distrib_left, disj n hn, Nat.and_self, Nat.zero_or] at ha
            exact miss 0 ((hf.1 0 (by decide)).trans ha.symm)
          · have lo := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega : j < N+2))
            rw [hj] at lo
            exact (hL n hn').not_ge (Nat.left_le_or.trans lo)
        · change (f n ||| m) &&& f n ≠ 0
          rw [Nat.and_or_distrib_right, Nat.and_self, disj n hn, Nat.or_zero]
          exact fun h => ne (by omega : 0 < n) ((hf.1 0 (by decide)).trans h.symm)
        · change (f n ||| m) &&& f (n+1) = 0
          rw [Nat.and_or_distrib_right, adj n (by omega), disj (n+1) (by omega), Nat.zero_or]
    obtain ⟨K, hK⟩ := escape (2^k)
    exact (bound K).not_ge (hK (T+2*K) (by omega)).le

  -- Consecutive terms cannot both meet a singleton, so all powers occur.
  have power (k : ℕ) : ∃ j, f j = 2^k := by
    by_contra! h
    obtain ⟨N, hit⟩ := tail _ h
    have bit (n : ℕ) (hn : N ≤ n) : (f n).testBit k = true := by
      have h' := hit n hn
      cases e : (f n).testBit k
      · simp [Nat.two_pow_and, e] at h'
      · rfl
    have h' := congrArg (fun x : ℕ => x.testBit k) (adj (N+2) (by omega))
    simp [bit (N+2) (by omega), bit (N+2+1) (by omega)] at h'
  refine ⟨inj, ?_⟩
  intro m
  change ∃ j, f j = m
  by_contra! h
  obtain ⟨N, hit⟩ := tail m h
  let k := m + (Finset.range N).sup f
  have hk : k < 2^k := Nat.lt_two_pow_self
  obtain ⟨j, hj⟩ := power k
  have hn : N ≤ j := by
    by_contra! hlt
    have := Finset.le_sup (f := f) (Finset.mem_range.mpr hlt)
    have : f j ≤ m + (Finset.range N).sup f := this.trans (Nat.le_add_left _ _)
    change f j ≤ k at this
    omega
  apply hit j hn
  rw [hj, Nat.and_two_pow, Nat.testBit_lt_two_pow ((Nat.le_add_right m _).trans_lt hk)]
  simp
