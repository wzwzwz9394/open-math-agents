import OMAStatements.S_oeis_a296440

-- Reduction oeis-a296440.R3 of A296440: a(1) = 2, a(2) = a(3) = 3, a(4) = 4, a(5) = a(6) = 6; a(n) = a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)) for n > 6.
-- Credit: @bjquinn
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a296440_R3

/- Altug Alkan, OEIS A296440. This split only needs a lower bound on a
   three-term sum, and a local sum of squares. It removes the signed
   cross-term estimate of R1 and the record-crossing estimate of PR #383122.
   Neither reduction is a prerequisite. The guarded construction, table
   comparison and induction are adapted from @sturdy4days (A296440.R1),
   who credits @yi908478-oss for packing. The idea of using child squares
   also appears in the desk work by @wzwzwz9394.

   Write B for the sum of the three child errors and L for the lag sum.
   Then 3(a(n)-n) = B + (4n-2L-3) + 3 - n. Integer overshoot forces
   B + D ≥ n, where D = max(0,4n-2L-3). H1 gives D ≤ n/2. Thus at
   overshoot 9 Σ b² + D² ≥ 3(n-D)² + D² ≥ n², contradicting H2. -/

private theorem recSeed : ∃ a : ℕ → ℕ, a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 3 ∧ a 4 = 4 ∧ a 5 = 6 ∧ a 6 = 6 ∧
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

-- Packed table method also used by @yi908478-oss for A240827 in PR #378425.
-- Here the nine-bit slots, starting at index zero, encode A296440 through 320.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem recBase (a : ℕ → ℕ) (ha1 : a 1 = 2) (ha2 : a 2 = 3) (ha3 : a 3 = 3)
    (ha4 : a 4 = 4) (ha5 : a 5 = 6) (ha6 : a 6 = 6)
    (step : ∀ n, 6 < n → (∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (n - j) ∧ a (n - j) < n) →
      a n = a (n - a (n-1)) + a (n - a (n-2)) + a (n - a (n-3))) :
    ∀ n : ℕ, 6 < n → n ≤ 320 → 1 ≤ a n ∧ a n ≤ n := by

  let packed : ℕ :=
    0xe06b35db0db69361a8d469365accd68b45aacb66341a8cc6432da4c464b299ec165b0d90c265b0984bd64b0182bc602f17ec25c2e974bd5cae56cb85d2d96cb65a2d164b3582d95cad582cd52b0552b554ac54aa548b15228954a452a7542ad4c2a924a451295309d4aaa120a44b26d1ea945265209e4a2392a934a22d1a9a47238fa9c46239008d48228fa884a200f29042a1cec8643200f282401f4fc76411f0ee753f9d4f8753b9d4ee733a9c4ec74399a8e673371acda6f351b0d867359a4d26433998ce623298cc66230980c25f2f174ba5c2d968b4592c960ae572b154a85429948a251281409e4e269389c4b2413098482392092472211c8844229088440219047a3f1f0f87c3c1d0f0723b1c0e4683a190e86635180d86231198c05630170c85029168b05229138a84e241389448251188842221007c3c1e0e870361b0d06832180b8602e160a0542a1309044260e080401c0c06834160a048241008038180c040180c0400
  let t : ℕ → ℕ := fun i => (packed >>> (9 * i)) % 512
  have init : t 1 = 2 ∧ t 2 = 3 ∧ t 3 = 3 ∧ t 4 = 4 ∧ t 5 = 6 ∧ t 6 = 6 := by
    unfold t packed
    decide +kernel
  have rows : ∀ i : Fin 314, let m := i.val + 7
      (1 ≤ t (m-1) ∧ t (m-1) < m) ∧ (1 ≤ t (m-2) ∧ t (m-2) < m) ∧
      (1 ≤ t (m-3) ∧ t (m-3) < m) ∧
      t m = t (m - t (m-1)) + t (m - t (m-2)) + t (m - t (m-3)) ∧
      1 ≤ t m ∧ t m ≤ m := by
    unfold t packed
    decide +kernel
  have row (m : ℕ) (hm : 6 < m) (hM : m ≤ 320) :
      (1 ≤ t (m-1) ∧ t (m-1) < m) ∧ (1 ≤ t (m-2) ∧ t (m-2) < m) ∧
      (1 ≤ t (m-3) ∧ t (m-3) < m) ∧
      t m = t (m - t (m-1)) + t (m - t (m-2)) + t (m - t (m-3)) ∧
      1 ≤ t m ∧ t m ≤ m := by
    simpa only [Nat.sub_add_cancel (show 7 ≤ m by omega)] using rows ⟨m-7, by omega⟩
  have agree (m : ℕ) (hm : 1 ≤ m) (hM : m ≤ 320) : a m = t m := by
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
  intro n hn hN
  rw [agree n (by omega) hN]
  exact (row n hn hN).2.2.2.2

private theorem budget (n D x y z : ℤ) (hd : 2*D ≤ n) (hn : 0 ≤ n)
    (hh : 9*(x^2+y^2+z^2)+D^2 < n^2) : x+y+z+D < n := by
  by_contra! h
  have h0 : 0 ≤ n-D := by omega
  have h1 : 0 ≤ n-2*D := by omega
  have h2 : (n-D)^2 ≤ (x+y+z)^2 := by
    exact pow_le_pow_left₀ h0 (by omega) _
  nlinarith only [hh, h2, mul_nonneg h0 h1, sq_nonneg (x-y),
    sq_nonneg (x-z), sq_nonneg (y-z)]

/-- A lower bound on the total of the three lags. -/
def H1 : Prop :=
  ∀ (n : ℕ), 320 < n → ∀ a : ℕ → ℕ,
    a 1 = 2 → a 2 = 3 → a 3 = 3 → a 4 = 4 → a 5 = 6 → a 6 = 6 →
    (∀ i : ℕ, 6 < i → i ≤ n →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (i-j) ∧ a (i-j) < i) ∧
      a i = a (i - a (i-1)) + a (i - a (i-2)) + a (i - a (i-3))) →
    7*n ≤ 4*(a (n-1) + a (n-2) + a (n-3)) + 6

/-- An energy bound for one row. It uses the three individual squares
    and the positive part of the lag deficit. -/
def H2 : Prop :=
  ∀ (n : ℕ), 320 < n → ∀ a : ℕ → ℕ,
    a 1 = 2 → a 2 = 3 → a 3 = 3 → a 4 = 4 → a 5 = 6 → a 6 = 6 →
    (∀ i : ℕ, 6 < i → i ≤ n →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (i-j) ∧ a (i-j) < i) ∧
      a i = a (i - a (i-1)) + a (i - a (i-2)) + a (i - a (i-3))) →
    let e := fun k : ℕ => 3*(a k : ℤ) - 2*(k : ℤ)
    let b := fun j : ℕ => e (n - a (n-j))
    let D := max 0 (4*(n : ℤ) - 2*((a (n-1) : ℤ) + a (n-2) + a (n-3)) - 3)
    9*((b 1)^2 + (b 2)^2 + (b 3)^2) + D^2 < (n : ℤ)^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a296440.main := by
  intro hd hc
  obtain ⟨a, h1, h2, h3, h4, h5, h6, step⟩ := recSeed
  have base := recBase a h1 h2 h3 h4 h5 h6 step
  -- Bounds through n-1 make all inputs to all rows through n safe.
  have guards (n : ℕ)
      (old : ∀ m < n, 1 ≤ m → 1 ≤ a m ∧ (6 < m → a m ≤ m))
      (i : ℕ) (hi : 6 < i) (hin : i ≤ n) :
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (i-j) ∧ a (i-j) < i := by
    intro j hj hj'
    obtain ⟨hl, hu⟩ := old (i-j) (by omega) (by omega)
    refine ⟨hl, ?_⟩
    by_cases h : 6 < i-j
    · have := hu h
      omega
    · have hsmall : i-j = 4 ∨ i-j = 5 ∨ i-j = 6 := by omega
      rcases hsmall with e | e | e <;> rw [e] <;> omega
  have safe (n : ℕ) : 1 ≤ n → 1 ≤ a n ∧ (6 < n → a n ≤ n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hs : n ≤ 6
      · interval_cases n <;> simp [h1, h2, h3, h4, h5, h6]
      by_cases ht : n ≤ 320
      · exact ⟨(base n (by omega) ht).1, fun _ => (base n (by omega) ht).2⟩
      have hn' : 320 < n := by omega
      have row : ∀ i : ℕ, 6 < i → i ≤ n →
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (i-j) ∧ a (i-j) < i) ∧
          a i = a (i - a (i-1)) + a (i - a (i-2)) + a (i - a (i-3)) := by
        intro i hi hin
        exact ⟨guards n ih i hi hin, step i hi (guards n ih i hi hin)⟩
      have hL := hd n hn' a h1 h2 h3 h4 h5 h6 row
      have hF := hc n hn' a h1 h2 h3 h4 h5 h6 row
      let D := max 0 (4*(n : ℤ) - 2*((a (n-1) : ℤ) + a (n-2) + a (n-3)) - 3)
      have bound : 2*D ≤ (n : ℤ) := by unfold D; omega
      let b := fun j : ℕ =>
        3*(a (n - a (n-j)) : ℤ) - 2*((n - a (n-j) : ℕ) : ℤ)
      have h := budget n D (b 1) (b 2) (b 3) bound (by omega) hF
      obtain ⟨g, eq⟩ := row n (by omega) le_rfl
      have h₁ := g 1 (by decide) (by decide)
      have h₂ := g 2 (by decide) (by decide)
      have h₃ := g 3 (by decide) (by decide)
      have pos := (ih (n - a (n-1)) (by omega) (by omega)).1
      dsimp only [D, b] at h
      constructor <;> omega
  refine ⟨a, h1, h2, h3, h4, h5, h6, ?_⟩
  intro n hn
  have ok := guards n (fun m _ => safe m) n hn le_rfl
  exact ⟨ok 1 (by decide) (by decide), ok 2 (by decide) (by decide),
    ok 3 (by decide) (by decide), step n hn ok⟩


end OMA.R_oeis_a296440_R3
