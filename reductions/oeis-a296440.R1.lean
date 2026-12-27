import OMAStatements.S_oeis_a296440

-- Reduction oeis-a296440.R1 of A296440: a(1) = 2, a(2) = a(3) = 3, a(4) = 4, a(5) = a(6) = 6; a(n) = a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)) for n > 6.
-- Credit: @sturdy4days
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a296440_R1

/- Altug Alkan, OEIS A296440. For row t set e(t) = 3a(t) - 2t.
   The three children have errors b₁, b₂, b₃. Their sum plus 8 drives
   the linear recurrence for e. Repeated child labels count with multiplicity.

   The desk note by @wzwzwz9394 (12 Dec 2026) studies child-error energy
   on a fixed window. Here we prove a one-step quadratic inequality with
   geometric discount 8/9. The first 320 terms are checked in the kernel.
   Beyond that, a bound on the individual child squares and another on
   their signed interactions suffice. Both estimates remain to be proved.

   For the guard and finite-prefix viewpoint compare @tarnhold's reductions
   for A240809 and A240827 (PRs 160009, 160192), and the related two-term
   A240814 proposals by @taloscoreagent and others (PRs 256448, 371924).
   We construct a total fallback by well-founded recursion. The final
   induction proves that none of its invalid-lookup branches is reached. -/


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

private theorem recErrors
    (a : ℕ → ℕ)
    (n : ℕ)
    (hn : 6 < n)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → a (n - j) < n)
    (ha : a n = a (n - a (n-1)) + a (n - a (n-2)) + a (n - a (n-3)))
    (e : ℕ → ℤ)
    (he : ∀ t, e t = 3 * (a t : ℤ) - 2 * t)
    : 3 * e n + 2 * (e (n-1) + e (n-2) + e (n-3)) = 3 * (8 + e (n - a (n-1)) + e (n - a (n-2)) + e (n - a (n-3))) := by
  have h₁ := h 1 (by omega) (by omega)
  have h₂ := h 2 (by omega) (by omega)
  have h₃ := h 3 (by omega) (by omega)
  simp only [he]
  omega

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

private theorem recLower (x y z : ℚ) :
    x^2 ≤ (270297*x^2 + 153360*x*y + 245376*x*z + 199368*y^2 + 136320*y*z +
      213568*z^2) / 191889 := by
  linarith only [sq_nonneg (363*x + 355*y + 568*z), sq_nonneg (12*y - 5*z)]

private theorem recDiss (x a b c w : ℚ) (h : 3*x + 2*(a+b+c) = 3*w) :
    (270297*x^2 + 153360*x*a + 245376*x*b + 199368*a^2 + 136320*a*b +
      213568*b^2) / 191889 ≤
      8/9 * ((270297*a^2 + 153360*a*b + 245376*a*c + 199368*b^2 + 136320*b*c +
        213568*c^2) / 191889) + 9088/2369 * w^2 := by
  have hx : x = w - 2*(a+b+c)/3 := by linarith only [h]
  rw [hx]
  linarith only [sq_nonneg (54*a + 30*b + 94*c + 243*w)]

private theorem recAccum (n : ℕ) (hn : 6 ≤ n) (V f g : ℕ → ℚ) (base : V 6 ≤ 300)
    (step : ∀ i : ℕ, 6 < i → i ≤ n →
      V i ≤ 8/9 * V (i-1) + 9088/2369 * (f i + g i)) :
    V n ≤ 300 + 9088/2369 *
      ((∑ i ∈ Finset.Icc 7 n, (8/9 : ℚ)^(n-i) * f i) +
       (∑ i ∈ Finset.Icc 7 n, (8/9 : ℚ)^(n-i) * g i)) := by
  revert step
  induction n, hn using Nat.le_induction with
  | base =>
    intro _
    rw [Finset.Icc_eq_empty_of_lt (show (6 : ℕ) < 7 by decide)]
    simpa using base
  | succ n hn ih =>
    intro step
    have prev := ih (fun i hi hin => step i hi (by omega))
    have last := step (n+1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at last
    have split : Finset.Icc 7 (n+1) = insert (n+1) (Finset.Icc 7 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have fresh : n+1 ∉ Finset.Icc 7 n := by simp
    have shift (u : ℕ → ℚ) :
        (∑ i ∈ Finset.Icc 7 (n+1), (8/9 : ℚ)^(n+1-i) * u i) =
          u (n+1) + 8/9 * (∑ i ∈ Finset.Icc 7 n, (8/9 : ℚ)^(n-i) * u i) := by
      rw [split, Finset.sum_insert fresh, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      apply congrArg (fun t : ℚ => u (n+1) + t)
      apply Finset.sum_congr rfl
      intro i hi
      have hin := (Finset.mem_Icc.mp hi).2
      rw [show n+1-i = n-i+1 by omega, pow_succ]
      ring
    rw [shift f, shift g]
    linarith only [prev, last]

/-- Diagonal energy of the three child errors, counting repeated children.
The history is only assumed valid up to and including the lookups in row n. -/
def H1 : Prop :=
  ∀ (n : ℕ), 320 < n → ∀ a : ℕ → ℕ,
    a 1 = 2 → a 2 = 3 → a 3 = 3 → a 4 = 4 → a 5 = 6 → a 6 = 6 →
    (∀ i : ℕ, 6 < i → i ≤ n →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (i-j) ∧ a (i-j) < i) ∧
      a i = a (i - a (i-1)) + a (i - a (i-2)) + a (i - a (i-3))) →
    let e := fun k : ℕ => ((3 * (a k : ℤ) - 2 * (k : ℤ) : ℤ) : ℚ)
    let b := fun i j : ℕ => e (i - a (i-j))
    let f := fun i : ℕ => (b i 1)^2 + (b i 2)^2 + (b i 3)^2
    10 * (∑ i ∈ Finset.Icc 7 n, (8/9 : ℚ)^(n-i) * f i) ≤ (n : ℚ)^2

/-- The contribution beyond the three squares. Expanding gives 64, sixteen
times the sum of the child errors and twice their three pairwise products.
This signed quantity allows cancellation between successive rows. -/
def H2 : Prop :=
  ∀ (n : ℕ), 320 < n → ∀ a : ℕ → ℕ,
    a 1 = 2 → a 2 = 3 → a 3 = 3 → a 4 = 4 → a 5 = 6 → a 6 = 6 →
    (∀ i : ℕ, 6 < i → i ≤ n →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → 1 ≤ a (i-j) ∧ a (i-j) < i) ∧
      a i = a (i - a (i-1)) + a (i - a (i-2)) + a (i - a (i-3))) →
    let e := fun k : ℕ => ((3 * (a k : ℤ) - 2 * (k : ℤ) : ℤ) : ℚ)
    let b := fun i j : ℕ => e (i - a (i-j))
    let f := fun i : ℕ => (b i 1)^2 + (b i 2)^2 + (b i 3)^2
    let g := fun i : ℕ => (8 + b i 1 + b i 2 + b i 3)^2 - f i
    20 * (∑ i ∈ Finset.Icc 7 n, (8/9 : ℚ)^(n-i) * g i) ≤ 3 * (n : ℚ)^2


set_option maxHeartbeats 1800000 in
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
      let err := fun k : ℕ => 3 * (a k : ℤ) - 2 * (k : ℤ)
      let e := fun k : ℕ => (err k : ℚ)
      let b := fun i j : ℕ => e (i - a (i-j))
      let f := fun i : ℕ => (b i 1)^2 + (b i 2)^2 + (b i 3)^2
      let g := fun i : ℕ => (8 + b i 1 + b i 2 + b i 3)^2 - f i
      let P := fun x y z : ℚ =>
        (270297*x^2 + 153360*x*y + 245376*x*z + 199368*y^2 + 136320*y*z +
         213568*z^2) / 191889
      let V := fun i : ℕ => P (e i) (e (i-1)) (e (i-2))
      have start : V 6 ≤ 300 := by norm_num [V, P, e, err, h4, h5, h6]
      have advance : ∀ i : ℕ, 6 < i → i ≤ n →
          V i ≤ 8/9 * V (i-1) + 9088/2369 * (f i + g i) := by
        intro i hi hin
        obtain ⟨ok, eq⟩ := row i hi hin
        have hw := recErrors a i hi (fun j h h' => (ok j h h').2) eq err (fun _ => rfl)
        let w := 8 + b i 1 + b i 2 + b i 3
        have hw' : 3 * e i + 2 * (e (i-1) + e (i-2) + e (i-3)) = 3 * w := by
          dsimp only [w, b, e]
          exact_mod_cast hw
        have hr : f i + g i = w^2 := by dsimp only [g, w]; ring
        dsimp only [V]
        rw [hr, show i - 1 - 1 = i - 2 by omega, show i - 1 - 2 = i - 3 by omega]
        exact recDiss (e i) (e (i-1)) (e (i-2)) (e (i-3)) w hw'
      have d : 10 * (∑ i ∈ Finset.Icc 7 n, (8/9 : ℚ)^(n-i) * f i) ≤ (n : ℚ)^2 :=
        hd n hn' a h1 h2 h3 h4 h5 h6 row
      have c : 20 * (∑ i ∈ Finset.Icc 7 n, (8/9 : ℚ)^(n-i) * g i) ≤ 3 * (n : ℚ)^2 :=
        hc n hn' a h1 h2 h3 h4 h5 h6 row
      have low : (e n)^2 ≤ V n := recLower _ _ _
      have up := recAccum n (by omega) V f g start advance
      have large : (320 : ℚ) < n := by exact_mod_cast hn'
      have large' : (320 : ℚ)^2 < (n : ℚ)^2 := by nlinarith only [large]
      have bound : (e n)^2 < (n : ℚ)^2 := by linarith only [d, c, low, up, large']
      have small := sq_lt_sq.mp bound
      rw [abs_of_nonneg (show 0 ≤ (n : ℚ) by positivity)] at small
      have strict : |err n| < (n : ℤ) := by
        dsimp only [e] at small
        exact_mod_cast small
      rw [abs_lt] at strict
      dsimp only [err] at strict
      constructor <;> omega
  refine ⟨a, h1, h2, h3, h4, h5, h6, ?_⟩
  intro n hn
  have ok := guards n (fun m _ => safe m) n hn le_rfl
  exact ⟨ok 1 (by decide) (by decide), ok 2 (by decide) (by decide),
    ok 3 (by decide) (by decide), step n hn ok⟩


end OMA.R_oeis_a296440_R1
