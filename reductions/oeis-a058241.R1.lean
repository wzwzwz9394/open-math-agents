import OMAStatements.S_oeis_a058241

/-!
# Circular sums and cyclic perfect difference sets

Normalize the sorted residues to start at zero. Their clockwise differences are precisely the
proper arc sums of the successive gaps; the full sum is the modulus. There are equally many
ordered distinct pairs and nonzero residues, so coverage also gives uniqueness.
-/

namespace OMA.R_oeis_a058241_R1

open OMA.S_oeis_a058241

private def width (n : ℕ) : ℕ := n ^ 2 - n + 1

private def partialSum (n : ℕ) (x : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, x (i % n)

private def delta (v : ℕ) (y : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if i < j then y j - y i else v + y j - y i

private def IsPerfect (n : ℕ) (y : ℕ → ℕ) : Prop :=
  y 0 = 0 ∧ StrictMonoOn y (Set.Iio n) ∧
  (∀ i < n, y i < width n) ∧
  ∀ d, 0 < d → d < width n →
    ∃ i < n, ∃ j < n, i ≠ j ∧ delta (width n) y i j = d

private theorem prefix_run (n : ℕ) (x : ℕ → ℕ) (i l : ℕ) :
    partialSum n x (i + l) = partialSum n x i + runSum n x i l := by
  simp [partialSum, runSum, Finset.sum_range_add]

private theorem prefix_full (n : ℕ) (x : ℕ → ℕ) :
    partialSum n x n = ∑ i ∈ Finset.range n, x i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]

private theorem prefix_period (n : ℕ) (x : ℕ → ℕ) (k : ℕ) :
    partialSum n x (n + k) = partialSum n x n + partialSum n x k := by
  rw [prefix_run]
  congr 1
  simp [partialSum, runSum]

private theorem prefix_strict {n : ℕ} {x : ℕ → ℕ} (hn : 0 < n)
    (hpos : ∀ i < n, 0 < x i) : StrictMono (partialSum n x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [prefix_run]
  simp only [runSum, Finset.sum_range_one, Nat.add_zero]
  exact Nat.lt_add_of_pos_right (hpos _ (Nat.mod_lt _ hn))

private theorem proper_lt_total {n : ℕ} {x : ℕ → ℕ} (hn : 0 < n)
    (hpos : ∀ i < n, 0 < x i) {i l : ℕ} (_hi : i < n) (hl : l < n) :
    runSum n x i l < partialSum n x n := by
  have hmono := prefix_strict hn hpos
  have hr := prefix_run n x i l
  rcases lt_trichotomy (i + l) n with h | h | h
  · have := hmono h
    omega
  · rw [h] at hr
    have hip : 0 < i := by omega
    have hp := hmono hip
    omega
  · have hsplit : i + l = n + (i + l - n) := by omega
    have htail := hmono (show i + l - n < i by omega)
    rw [hsplit, prefix_period] at hr
    omega

private theorem total_eq_width {n : ℕ} {x : ℕ → ℕ} (hn : 0 < n)
    (hx : IsGood n x) : partialSum n x n = width n := by
  rcases hx with ⟨hpos, _, hsets⟩
  have hle : partialSum n x n ≤ width n := by
    have ht : partialSum n x n ∈ Set.Icc 1 (width n) := by
      unfold width
      rw [← hsets, prefix_full]
      exact Or.inr rfl
    exact ht.2
  have htop : width n ∈
      ({s | ∃ i l, i < n ∧ 1 ≤ l ∧ l ≤ n - 1 ∧ s = runSum n x i l} ∪
        {∑ i ∈ Finset.range n, x i} : Set ℕ) := by
    rw [hsets]
    exact ⟨by unfold width; omega, le_rfl⟩
  rcases htop with ⟨i, l, hi, _, hl, he⟩ | he
  · have hlt := proper_lt_total hn hpos hi (show l < n by omega)
    omega
  · rw [prefix_full]
    exact he.symm

private theorem run_eq_delta {n : ℕ} {x : ℕ → ℕ} {i l : ℕ}
    (hi : i < n) (hl : 0 < l) (hlt : l < n) :
    ∃ j < n, i ≠ j ∧
      delta (partialSum n x n) (partialSum n x) i j = runSum n x i l := by
  have he := prefix_run n x i l
  by_cases h : i + l < n
  · refine ⟨i + l, h, by omega, ?_⟩
    rw [delta, if_pos (show i < i + l by omega)]
    omega
  · let j := i + l - n
    have hj : j < i := by dsimp [j]; omega
    have hj' : i + l = n + j := by dsimp [j]; omega
    refine ⟨j, by omega, by omega, ?_⟩
    rw [delta, if_neg (by omega)]
    rw [hj', prefix_period] at he
    omega

private theorem good_to_perfect {n : ℕ} {x : ℕ → ℕ} (hn : 0 < n) (hx : IsGood n x) :
    IsPerfect n (partialSum n x) := by
  have hv := total_eq_width hn hx
  rcases hx with ⟨hpos, _, hsets⟩
  have hmono := prefix_strict hn hpos
  refine ⟨by simp [partialSum], hmono.strictMonoOn _, ?_, ?_⟩
  · intro i hi
    exact hv ▸ hmono hi
  · intro d hd hd'
    have hm : d ∈
        ({s | ∃ i l, i < n ∧ 1 ≤ l ∧ l ≤ n - 1 ∧ s = runSum n x i l} ∪
          {∑ i ∈ Finset.range n, x i} : Set ℕ) := by
      rw [hsets]
      exact ⟨hd, hd'.le⟩
    rcases hm with ⟨i, l, hi, hl, hl', he⟩ | he
    · obtain ⟨j, hj, hne, hj'⟩ := run_eq_delta (x := x) hi (show 0 < l by omega)
        (show l < n by omega)
      exact ⟨i, hi, j, hj, hne, by rw [← hv, hj', ← he]⟩
    · rw [prefix_full] at hv
      change d = ∑ i ∈ Finset.range n, x i at he
      omega

private theorem width_eq (n : ℕ) : width n = n * (n - 1) + 1 := by
  simp [width, pow_two, Nat.mul_sub_left_distrib]

set_option maxHeartbeats 1200000 in
private theorem perfect_to_good {n : ℕ} (hn : 2 < n) {y : ℕ → ℕ} (hy : IsPerfect n y) :
    ∃ x : ℕ → ℕ, IsGood n x := by
  obtain ⟨hy0, hmono, hbound, hcover⟩ := hy
  let pad : ℕ → ℕ := fun i => if i < n then y i else width n
  let x : ℕ → ℕ := fun i => pad (i + 1) - pad i
  have hpad (i : ℕ) (hi : i < n) : pad i < pad (i + 1) := by
    simp only [pad, if_pos hi]
    split_ifs with hj
    · exact hmono hi hj (by omega)
    · exact hbound i hi
  have hpos (i : ℕ) (hi : i < n) : 0 < x i := Nat.sub_pos_of_lt (hpad i hi)
  have hrecon (k : ℕ) (hk : k ≤ n) : partialSum n x k = pad k := by
    induction k with
    | zero => simp [partialSum, pad, hy0, show 0 < n by omega]
    | succ k ih =>
      have hkn : k < n := by omega
      rw [prefix_run, ih (Nat.le_of_lt hkn)]
      simp only [runSum, Finset.sum_range_one, Nat.add_zero, Nat.mod_eq_of_lt hkn]
      exact Nat.add_sub_of_le (hpad k hkn).le
  have hfull : partialSum n x n = width n := by simp [hrecon n le_rfl, pad]
  have hpartial (i : ℕ) (hi : i < n) : partialSum n x i = y i := by
    simp [hrecon i hi.le, pad, hi]
  have hproper (i l : ℕ) (hi : i < n) (hl : 0 < l) (hl' : l < n) :
      0 < runSum n x i l ∧ runSum n x i l < width n := by
    have hlt := prefix_strict (by omega) hpos (show i < i + l by omega)
    have hp := prefix_run n x i l
    refine ⟨by omega, ?_⟩
    exact hfull ▸ proper_lt_total (by omega) hpos hi hl'
  have hrange (d : ℕ) (hd : 0 < d) (hd' : d < width n) :
      ∃ i l, i < n ∧ 0 < l ∧ l < n ∧ d = runSum n x i l := by
    obtain ⟨i, hi, j, hj, hij, hdelta⟩ := hcover d hd hd'
    let l := if i < j then j - i else n + j - i
    have hl : 0 < l ∧ l < n := by dsimp [l]; split <;> omega
    refine ⟨i, l, hi, hl.1, hl.2, ?_⟩
    have hr := prefix_run n x i l
    by_cases h : i < j
    · have he : i + l = j := by dsimp [l]; rw [if_pos h]; omega
      rw [he, hpartial i hi, hpartial j hj] at hr
      rw [delta, if_pos h] at hdelta
      omega
    · have he : i + l = n + j := by dsimp [l]; rw [if_neg h]; omega
      rw [he, prefix_period, hfull, hpartial i hi, hpartial j hj] at hr
      rw [delta, if_neg h] at hdelta
      omega
  let code : Fin n × Fin (n - 1) → Fin (n * (n - 1)) := fun (i, k) =>
    ⟨runSum n x i (k.val + 1) - 1, by
      have ⟨hp, hlt⟩ := hproper i (k.val + 1) i.isLt (by omega)
        (by have := k.isLt; omega)
      rw [width_eq] at hlt
      omega⟩
  have hsurj : Function.Surjective code := by
    intro z
    obtain ⟨i, l, hi, hl, hl', he⟩ := hrange (z.val + 1) (by omega)
      (by rw [width_eq]; have := z.isLt; omega)
    use (⟨i, hi⟩, ⟨l - 1, by omega⟩)
    apply Fin.ext
    change runSum n x i ((l - 1) + 1) - 1 = z.val
    rw [show l - 1 + 1 = l by omega, ← he]
    omega
  let e : Fin n × Fin (n - 1) ≃ Fin (n * (n - 1)) := finProdFinEquiv
  have hsurj' : Function.Surjective (code ∘ e.symm) := hsurj.comp e.symm.surjective
  have hinj' := Finite.injective_iff_surjective.mpr hsurj'
  have hinj : Function.Injective code := by
    intro a b hab
    have h : (code ∘ e.symm) (e a) = (code ∘ e.symm) (e b) := by
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hab
    exact e.injective (hinj' h)
  have hinjX : Set.InjOn x (Set.Iio n) := by
    intro i hi j hj hij
    have hi' : i < n := hi
    have hj' : j < n := hj
    have hzero : 0 < n - 1 := by omega
    have he : code (⟨i, hi'⟩, ⟨0, hzero⟩) = code (⟨j, hj'⟩, ⟨0, hzero⟩) := by
      apply Fin.ext
      change runSum n x i 1 - 1 = runSum n x j 1 - 1
      simpa [runSum, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using
        congrArg (fun a : ℕ => a - 1) hij
    have he' := @hinj (⟨i, hi'⟩, ⟨0, hzero⟩) (⟨j, hj'⟩, ⟨0, hzero⟩) he
    exact congrArg (fun p : Fin n × Fin (n - 1) => p.1.val) he'
  refine ⟨x, hpos, hinjX, ?_⟩
  have hv : ∑ t ∈ Finset.range n, x t = width n := (prefix_full n x).symm.trans hfull
  ext d
  constructor
  · rintro (⟨i, l, hi, hl, hl', rfl⟩ | he)
    · exact ⟨(hproper i l hi hl (by omega)).1, (hproper i l hi hl (by omega)).2.le⟩
    · rw [Set.mem_singleton_iff, hv] at he
      exact ⟨by change 1 ≤ d; unfold width at he; omega, he.le⟩
  · intro hd
    rcases lt_or_eq_of_le hd.2 with h | h
    · obtain ⟨i, l, hi, hl, hl', he⟩ := hrange d hd.1 h
      exact Or.inl ⟨i, l, hi, hl, by omega, he⟩
    · exact Or.inr (h.trans hv.symm)

/-- Singer's construction, in terms of normalized consecutive representatives. -/
def H1 : Prop :=
  ∀ n, 2 < n → IsPrimePow (n - 1) → ∃ y, IsPerfect n y

/-- The prime-power conjecture for cyclic planar difference sets. -/
def H2 : Prop :=
  ∀ n, 2 < n → (∃ y, IsPerfect n y) → IsPrimePow (n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a058241.main := by
  intro hSinger hPrimePower n hn
  constructor
  · rintro ⟨x, hx⟩
    exact hPrimePower n hn ⟨_, good_to_perfect (by omega) hx⟩
  · intro hp
    obtain ⟨y, hy⟩ := hSinger n hn hp
    exact perfect_to_good hn hy

end OMA.R_oeis_a058241_R1
