import OMAStatements.S_oeis_a296440

-- Reduction oeis-a296440.R2 of A296440: a(1) = 2, a(2) = a(3) = 3, a(4) = 4, a(5) = a(6) = 6; a(n) = a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)) for n > 6.
-- Credit: @bjquinn
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a296440_R2

/- Altug Alkan, OEIS A296440. The construction of the guarded orbit and
   finite table comparison are adapted from @sturdy4days, A296440.R1.
   The packing trick there credits @yi908478-oss. The cutoff in H1 comes
   from the observed low ratio at 1785 reported by @csjune (desk 1570047).
   This argument uses no discounted-energy assumption.

   Maintain the following stronger assertion at each source s from 81.
   Every k up to s - a(s) + 3 has 3 a(k) ≤ s + 1. At its first failure
   let q be the first index exceeding the price limit. Earlier assertions
   force all three arguments in row s below q. The ratio of the output
   to the sum J of its arguments is a weighted average of their ratios.
   H1 supplies a witness v below q in a fixed finite set with ratio no
   greater than this average. H2 bounds the sum of the last three terms
   against that finite set, giving a(s) > s + 3 - q, a contradiction. -/

private theorem buildOrbit : ∃ a : ℕ → ℕ, a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 3 ∧ a 4 = 4 ∧ a 5 = 6 ∧ a 6 = 6 ∧
    ∀ n, 6 < n → (∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (n - j) ∧ a (n - j) < n) →
    a n = a (n - a (n-1)) + a (n - a (n-2)) + a (n - a (n-3)) := by
  -- The fallback is used only when at least one of the three lookups is invalid.
  let step : (n : ℕ) → ((m : ℕ) → m < n → ℕ) → ℕ := fun n prev =>
    if hn : 6 < n then
      let u := prev (n - 1) (by omega)
      let v := prev (n - 2) (by omega)
      let w := prev (n - 3) (by omega)
      if h : (1 ≤ u ∧ u < n) ∧ (1 ≤ v ∧ v < n) ∧ (1 ≤ w ∧ w < n) then
        prev (n - u) (by omega) + prev (n - v) (by omega) + prev (n - w) (by omega)
      else 1
    else if n = 1 then 2 else if n = 2 ∨ n = 3 then 3 else if n = 4 then 4 else 6
  let a := Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) step
  have eqn (n : ℕ) : a n = step n (fun m _ => a m) :=
    WellFounded.fix_eq (C := fun _ => ℕ) Nat.lt_wfRel.wf step n
  refine ⟨a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eqn]; norm_num [step]
  · rw [eqn]; norm_num [step]
  · rw [eqn]; norm_num [step]
  · rw [eqn]; norm_num [step]
  · rw [eqn]; norm_num [step]
  · rw [eqn]; norm_num [step]
  · intro n hn h
    have h₁ := h 1 (by omega) (by omega)
    have h₂ := h 2 (by omega) (by omega)
    have h₃ := h 3 (by omega) (by omega)
    rw [eqn n]
    simp only [step, dif_pos hn, dif_pos (And.intro h₁ (And.intro h₂ h₃))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem checkStart (a : ℕ → ℕ) (ha1 : a 1 = 2) (ha2 : a 2 = 3) (ha3 : a 3 = 3)
    (ha4 : a 4 = 4) (ha5 : a 5 = 6) (ha6 : a 6 = 6)
    (step : ∀ n, 6 < n → (∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (n - j) ∧ a (n - j) < n) →
      a n = a (n - a (n-1)) + a (n - a (n-2)) + a (n - a (n-3))) :
    ∀ n : ℕ, 6 < n → n ≤ 83 → 6 ≤ a n ∧ a n ≤ n ∧
      (81 ≤ n → ∀ k, 1 ≤ k → k ≤ n - a n + 3 → 3 * a k ≤ n + 1) := by

  let packed : ℕ :=
    0xebce7be39d3acbacf5c36c71cf0af0bb2a29b6ca699ea9e49e59258e286281f79e75c6db69a6585d85d65155534914ce41038c34d2ca2492081c61840c3080
  let t : ℕ → ℕ := fun i => (packed >>> (6 * i)) % 64
  have init : t 1 = 2 ∧ t 2 = 3 ∧ t 3 = 3 ∧ t 4 = 4 ∧ t 5 = 6 ∧ t 6 = 6 := by
    unfold t packed
    decide +kernel
  have rows : ∀ i : Fin 77, let m := i.val + 7
      (1 ≤ t (m-1) ∧ t (m-1) < m) ∧ (1 ≤ t (m-2) ∧ t (m-2) < m) ∧
      (1 ≤ t (m-3) ∧ t (m-3) < m) ∧
      t m = t (m - t (m-1)) + t (m - t (m-2)) + t (m - t (m-3)) ∧
      6 ≤ t m ∧ t m ≤ m := by
    unfold t packed
    decide +kernel
  have row (m : ℕ) (hm : 6 < m) (hM : m ≤ 83) :
      (1 ≤ t (m-1) ∧ t (m-1) < m) ∧ (1 ≤ t (m-2) ∧ t (m-2) < m) ∧
      (1 ≤ t (m-3) ∧ t (m-3) < m) ∧
      t m = t (m - t (m-1)) + t (m - t (m-2)) + t (m - t (m-3)) ∧
      6 ≤ t m ∧ t m ≤ m := by
    simpa only [Nat.sub_add_cancel (show 7 ≤ m by omega)] using rows ⟨m-7, by omega⟩
  have agree (m : ℕ) (hm : 1 ≤ m) (hM : m ≤ 83) : a m = t m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hs : m ≤ 6
      · obtain ⟨t₁,t₂,t₃,t₄,t₅,t₆⟩ := init
        interval_cases m
        · exact ha1.trans t₁.symm
        · exact ha2.trans t₂.symm
        · exact ha3.trans t₃.symm
        · exact ha4.trans t₄.symm
        · exact ha5.trans t₅.symm
        · exact ha6.trans t₆.symm
      obtain ⟨h₁,h₂,h₃,ht,_⟩ := row m (by omega) hM
      have e₁ := ih (m-1) (by omega) (by omega) (by omega)
      have e₂ := ih (m-2) (by omega) (by omega) (by omega)
      have e₃ := ih (m-3) (by omega) (by omega) (by omega)
      have valid : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (m-j) ∧ a (m-j) < m := by
        intro j hj hj'
        interval_cases j
        · rw [e₁]; exact h₁
        · rw [e₂]; exact h₂
        · rw [e₃]; exact h₃
      rw [step m (by omega) valid, e₁, e₂, e₃, ht,
        ih (m - t (m-1)) (by omega) (by omega) (by omega),
        ih (m - t (m-2)) (by omega) (by omega) (by omega),
        ih (m - t (m-3)) (by omega) (by omega) (by omega)]
  have tab : ∀ i : Fin 3, ∀ j : Fin 84, let n := i.val + 81
      1 ≤ j.val → j.val ≤ n - t n + 3 → 3 * t j.val ≤ n + 1 := by
    unfold t packed
    decide +kernel
  intro n hn hN
  rw [agree n (by omega) hN]
  obtain ⟨lo, hi⟩ := (row n hn hN).2.2.2.2
  refine ⟨lo, hi, ?_⟩
  intro h81 k hk hkn
  rw [agree k hk (by omega)]
  have tmp := tab ⟨n-81, by omega⟩ ⟨k, by omega⟩
  simpa only [Nat.sub_add_cancel h81] using
    (tmp hk (by simpa only [Nat.sub_add_cancel h81] using hkn))

private theorem transfer {v j A B L J : ℕ} (hj : 0 < j)
    (h : A*j ≤ B*v) (hb : v*L < A*J) : j*L < B*J := by
  have u := Nat.mul_lt_mul_of_pos_left hb hj
  have w := Nat.mul_le_mul_right J h
  suffices v * (j*L) < v * (B*J) from Nat.lt_of_mul_lt_mul_left this
  calc
    v * (j*L) = j * (v*L) := by ring
    _ < j * (A*J) := u
    _ = (A*j)*J := by ring
    _ ≤ (B*v)*J := w
    _ = v*(B*J) := by ring

private theorem combine {x y z X Y Z L : ℕ}
    (h₁ : x*L < X*(x+y+z)) (h₂ : y*L < Y*(x+y+z))
    (h₃ : z*L < Z*(x+y+z)) : L < X+Y+Z := by
  have h := Nat.add_lt_add (Nat.add_lt_add h₁ h₂) h₃
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at h
  rw [Nat.mul_comm (X+Y+Z)] at h
  exact Nat.lt_of_mul_lt_mul_left h

/-- A new strict minimum of a(j)/j cannot occur beyond 1785. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1785 < n → ∀ a : ℕ → ℕ,
    a 1 = 2 → a 2 = 3 → a 3 = 3 → a 4 = 4 → a 5 = 6 → a 6 = 6 →
    (∀ i : ℕ, 6 < i → i ≤ n →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (i-j) ∧ a (i-j) < i) ∧
      a i = a (i - a (i-1)) + a (i - a (i-2)) + a (i - a (i-3))) →
    ∃ v : ℕ, 1 ≤ v ∧ v ≤ 1785 ∧ a v * n ≤ a n * v

/-- A restriction on the lag sum before row s is evaluated.
    q is the first record too large for s. The benchmark indices v
    are confined to the fixed initial segment, independently of s. -/
def H2 : Prop :=
  ∀ (s : ℕ), 83 < s → ∀ a : ℕ → ℕ,
    a 1 = 2 → a 2 = 3 → a 3 = 3 → a 4 = 4 → a 5 = 6 → a 6 = 6 →
    (∀ i : ℕ, 6 < i → i < s →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (i-j) ∧ a (i-j) < i) ∧
      a i = a (i - a (i-1)) + a (i - a (i-2)) + a (i - a (i-3))) →
    ∀ q : ℕ, 1 ≤ q → q ≤ s - 3 → s + 1 < 3 * a q →
    (∀ k : ℕ, 1 ≤ k → k < q → 3 * a k ≤ s + 1) →
    ∀ v : ℕ, 1 ≤ v → v ≤ 1785 → v < q →
      v * (s + 3 - q) < a v * ((s - a (s-1)) + (s - a (s-2)) + (s - a (s-3)))

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a296440.main := by
  intro lower budget
  obtain ⟨a, h1, h2, h3, h4, h5, h6, step⟩ := buildOrbit
  have base := checkStart a h1 h2 h3 h4 h5 h6 step
  let Good := fun n : ℕ => 2 ≤ a n ∧ (6 < n → 6 ≤ a n ∧ a n ≤ n ∧
      (81 ≤ n → ∀ k, 1 ≤ k → k ≤ n - a n + 3 → 3 * a k ≤ n + 1))
  have guards (n : ℕ) (old : ∀ m < n, 1 ≤ m → Good m)
      (i : ℕ) (hi : 6 < i) (hin : i ≤ n) :
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (i-j) ∧ a (i-j) < i := by
    intro j hj hj'
    have prev := old (i-j) (by omega) (by omega)
    refine ⟨le_trans (by decide : 1 ≤ 2) prev.1, ?_⟩
    by_cases h : 6 < i-j
    · have := (prev.2 h).2.1
      omega
    · have hsmall : i-j = 4 ∨ i-j = 5 ∨ i-j = 6 := by omega
      rcases hsmall with e | e | e <;> rw [e] <;> omega
  have safe (s : ℕ) : 1 ≤ s → Good s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs
      by_cases init : s ≤ 6
      · interval_cases s <;> simp [Good, h1, h2, h3, h4, h5, h6]
      by_cases small : s ≤ 83
      · have b := base s (by omega) small
        exact ⟨le_trans (by decide : 2 ≤ 6) b.1, fun _ => b⟩
      have hist : ∀ i : ℕ, 6 < i → i < s →
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (i-j) ∧ a (i-j) < i) ∧
          a i = a (i - a (i-1)) + a (i - a (i-2)) + a (i - a (i-3)) := by
        intro i hi his
        have g := guards s ih i hi his.le
        exact ⟨g, step i hi g⟩
      have eq := step s (by omega) (guards s ih s (by omega) le_rfl)
      -- Each earlier source protects its entire prefix of possible charges.
      have child (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 3) :
          1 ≤ s - a (s-j) ∧ 2 ≤ a (s - a (s-j)) ∧
          (∀ k, 1 ≤ k → k ≤ s - a (s-j) → 3 * a k ≤ s) := by
        obtain ⟨ll,hh,cap⟩ := (ih (s-j) (by omega) (by omega)).2 (by omega)
        refine ⟨by omega, (ih _ (by omega) (by omega)).1, ?_⟩
        intro k hk hk'
        have bound := cap (by omega) k hk (by omega)
        omega
      obtain ⟨l1,d1,c1⟩ := child 1 (by decide) (by decide)
      obtain ⟨l2,d2,c2⟩ := child 2 (by decide) (by decide)
      obtain ⟨l3,d3,c3⟩ := child 3 (by decide) (by decide)
      have lo : 6 ≤ a s := by omega
      have up : a s ≤ s := by
        have b1 := c1 _ l1 le_rfl
        have b2 := c2 _ l2 le_rfl
        have b3 := c3 _ l3 le_rfl
        omega
      refine ⟨by omega, fun _ => ⟨lo, up, ?_⟩⟩
      intro _ k hk hk'
      by_contra bad
      have ex : ∃ r : ℕ, 1 ≤ r ∧ s+1 < 3*a r := ⟨k, hk, by omega⟩
      let q := Nat.find ex
      have hq : 1 ≤ q ∧ s+1 < 3*a q := Nat.find_spec ex
      have qk : q ≤ k := Nat.find_min' ex ⟨hk, by omega⟩
      have front (r : ℕ) (hr : 1 ≤ r) (rq : r < q) : 3*a r ≤ s+1 := by
        by_contra h
        exact Nat.find_min ex rq ⟨hr, by omega⟩
      have limit := budget s (by omega) a h1 h2 h3 h4 h5 h6 hist q hq.1 (by omega) hq.2 front
      let J := (s-a (s-1)) + (s-a (s-2)) + (s-a (s-3))
      have pay (x : ℕ) (hx : 1 ≤ x) (cover : ∀ r, 1 ≤ r → r ≤ x → 3*a r ≤ s) :
          x * (s+3-q) < a x * J := by
        have xq : x < q := by
          by_contra h
          have := cover q hq.1 (by omega)
          omega
        by_cases h : x ≤ 1785
        · exact limit x hx h xq
        obtain ⟨v,hv,hb,ratio⟩ := lower x (by omega) a h1 h2 h3 h4 h5 h6
          (fun i hi hix => hist i hi (by omega))
        exact transfer hx ratio (limit v hv hb (by omega))
      have forced := combine (pay _ l1 c1) (pay _ l2 c2) (pay _ l3 c3)
      omega
  refine ⟨a,h1,h2,h3,h4,h5,h6,?_⟩
  intro n hn
  have g := guards n (fun m _ => safe m) n hn le_rfl
  exact ⟨g 1 (by decide) (by decide), g 2 (by decide) (by decide),
    g 3 (by decide) (by decide), step n hn g⟩

end OMA.R_oeis_a296440_R2
