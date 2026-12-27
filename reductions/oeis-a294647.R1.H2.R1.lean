import OMAReductions.R_oeis_a294647_R1

/-!
# Differential Kolakoski density via the parity of even-indexed letters

The difference runs have lengths a(1), a(2), ... and alternate starting
with zero. On reading two runs at a time, the zero run repeats a sign and
the one run flips it once or twice. With b positive on a one and negative
on a two, put F(n) = ∑ b(i) over 1 ≤ i ≤ n. At the end of the first 2m
runs the exact identity is

  2 F(s(2m)) = 3 U(m) - V(m) + 1 - t(m),

where t(j) is the parity sign of the first j even-indexed letters,
U(m) sums t(j) for j < m, and V(m) sums b(2j+1) times t(j).
This expresses the discrepancy at an expanded prefix in terms of signs
formed from the run lengths. A final incomplete pair costs at most three
letters. The two hypotheses ask for cancellation separately. No independence
of the letters or necessity of these stronger hypotheses is assumed.

Source: Michel Lagneau, OEIS A294647. The statement is by Sudharsan
Rajendiran. The parent integer criterion is due to @dogaozden.
-/

-- Credit: @sturdy4days

namespace OMA.R_oeis_a294647_R1_H2_R1

open OMA.S_oeis_a294647
open Finset


/-- Sublinear parity sum for the even subsequence alone. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsDiffKolakoski a →
    ∀ k : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      ((k : ℤ) + 1) *
        |∑ j ∈ range m, (-1 : ℤ) ^ (∑ r ∈ range j, a (2*r+2))| < (m : ℤ)

/-- Sublinear correlation of the parity with the following odd letter. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsDiffKolakoski a →
    ∀ k : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      ((k : ℤ) + 1) *
        |∑ j ∈ range m, (if a (2*j+1) = 1 then (1 : ℤ) else -1) *
          (-1 : ℤ) ^ (∑ r ∈ range j, a (2*r+2))| < (m : ℤ)

lemma kolCard (a : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, if a (i+1) = 1 then (1 : ℤ) else -1) =
    2 * (((Icc 1 n).filter (fun i => a i = 1)).card : ℤ) - n := by
  rw [natCast_card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    by_cases h : a (n+1) = 1 <;> simp [h] <;> ring

lemma kolTail (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1)
    (m n : ℕ) (hmn : m ≤ n) :
    |(∑ i ∈ range n, f i) - ∑ i ∈ range m, f i| ≤ (n : ℤ) - m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [sum_range_succ]
    have hn := abs_le.mp (hf n)
    have hi := abs_le.mp ih
    rw [abs_le]
    omega

lemma kolSize (a : ℕ → ℕ) (ha : IsDiffKolakoski a) (n : ℕ) :
    n ≤ s a n ∧ s a n ≤ 2*n ∧
    s a n + 2 ≤ s a (n+2) ∧ s a (n+2) ≤ s a n + 4 := by
  have h (u : ℕ) : s a (u+1) = s a u + a (u+1) := by
    unfold s
    exact sum_Icc_succ_top (by omega : 1 ≤ u+1) a
  have h₁ : n ≤ s a n ∧ s a n ≤ 2*n := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have := ha.2.1 (n+1) (by omega)
      rw [h]
      omega
  have h₄ := ha.2.1 (n+1) (by omega)
  have h₅ := ha.2.1 (n+2) (by omega)
  have h₂ : s a (n+2) = s a (n+1) + a (n+2) := h (n+1)
  have h₃ := h n
  omega

lemma kolCut (a : ℕ → ℕ) (ha : IsDiffKolakoski a) (n : ℕ) :
    ∃ m : ℕ, s a (2*m) ≤ n ∧ n < s a (2*m) + 4 ∧ 2*m ≤ n ∧ n < 4*(m+1) := by
  have h : ∃ m : ℕ, s a (2*m) ≤ n ∧ n < s a (2*m+2) := by
    induction n with
    | zero =>
      refine ⟨0, by simp [s], ?_⟩
      exact lt_of_lt_of_le (by decide : 0 < 2*0+2) (kolSize a ha _).1
    | succ n ih =>
      obtain ⟨m, hm, hm'⟩ := ih
      by_cases e : n+1 < s a (2*m+2)
      · exact ⟨m, by omega, e⟩
      · refine ⟨m+1, ?_⟩
        rw [show 2*(m+1) = 2*m+2 by omega]
        have h₁ := kolSize a ha (2*m+2)
        omega
  obtain ⟨m, hm, hm'⟩ := h
  have := kolSize a ha (2*m)
  exact ⟨m, by omega⟩

lemma kolBlock (a : ℕ → ℕ) (ha : IsDiffKolakoski a) (m : ℕ) :
    let b := fun i => if a i = 1 then (1 : ℤ) else -1
    let F := fun n => ∑ i ∈ Finset.range n, b (i+1)
    let u := OMA.S_oeis_a294647.s a (2*m)
    let v := OMA.S_oeis_a294647.s a (2*(m+1))
    b (v+1) = b (u+1) * (-1 : ℤ) ^ a (2*m+2) ∧
    2 * (F v - F u) = 2 * a (2*m+1) * b (u+1) + b (u+1) - b (v+1) := by
  intro b F u v
  let w := s a (2*m+1)
  have hw : w = u + a (2*m+1) :=
    sum_Icc_succ_top (a := 1) (b := 2*m) (by omega) a
  have hv : v = w + a (2*m+2) := by
    change s a (2*(m+1)) = _
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    exact sum_Icc_succ_top (a := 1) (b := 2*m+1) (by omega) a
  have addLetter (i : ℕ) : F (i+1) = F i + b (i+1) :=
    sum_range_succ (fun j => b (j+1)) i
  have nextSign (i : ℕ) (hi : 1 ≤ i) : b (i+1) = b i * (-1 : ℤ) ^ D a i := by
    rcases ha.2.1 i hi with h | h <;>
      rcases ha.2.1 (i+1) (by omega) with h' | h' <;> norm_num [b, D, h, h']
  -- The first run repeats the initial sign.
  have same (j : ℕ) (hj : j < a (2*m+1)) : b (u+j+1+1) = b (u+j+1) := by
    have h : D a (u+j+1) = 0 := (ha.2.2 (2*m) j hj).trans (by omega)
    rw [nextSign (u+j+1) (by omega), h, pow_zero, mul_one]
  have first : b (w+1) = b (u+1) ∧ F w = F u + (a (2*m+1) : ℤ) * b (u+1) := by
    have ha₁ := ha.2.1 (2*m+1) (by omega)
    have h₀ : b (u+1+1) = b (u+1) := same 0 (by omega)
    rcases ha₁ with h | h
    · rw [hw, h, addLetter u, h₀]
      norm_num
    · have h₁ := same 1 (by omega)
      rw [hw, h, show u+2 = u+1+1 by omega, addLetter (u+1), addLetter u, h₁, h₀]
      norm_num
      ring
  -- The second run flips the sign at each edge.
  have flip (j : ℕ) (hj : j < a (2*m+2)) : b (w+j+1+1) = -b (w+j+1) := by
    have h : D a (w+j+1) = 1 := (ha.2.2 (2*m+1) j hj).trans (by omega)
    rw [nextSign (w+j+1) (by omega), h, pow_one, mul_neg_one]
  have ha₂ := ha.2.1 (2*m+2) (by omega)
  have h₀ : b (w+1+1) = -b (w+1) := flip 0 (by omega)
  rcases ha₂ with h | h
  · rw [hv, h, addLetter w, h₀, first.2, first.1]
    norm_num
    ring
  · have h₁ := flip 1 (by omega)
    rw [hv, h, show w+2 = w+1+1 by omega, addLetter (w+1), addLetter w, h₁, h₀,
      first.2, first.1]
    norm_num
    ring

/-- At the boundary of a complete pair of difference runs, the sign
is the parity of the sum of the even-indexed run lengths. -/
lemma kolTransfer (a : ℕ → ℕ) (ha : IsDiffKolakoski a) (m : ℕ) :
    let b := fun i => if a i = 1 then (1 : ℤ) else -1
    let F := fun n => ∑ i ∈ range n, b (i+1)
    let t := fun j => (-1 : ℤ) ^ (∑ r ∈ range j, a (2*r+2))
    b (s a (2*m)+1) = t m ∧
    2 * F (s a (2*m)) =
      3 * (∑ j ∈ range m, t j) - (∑ j ∈ range m, b (2*j+1) * t j) + 1 - t m := by
  intro b F t
  induction m with
  | zero => simp [s, b, F, t, ha.1]
  | succ m ih =>
    obtain ⟨ht, hF⟩ := ih
    have hblock := kolBlock a ha m
    change b (s a (2*(m+1))+1) = b (s a (2*m)+1) * (-1 : ℤ) ^ a (2*m+2) ∧
      2 * (F (s a (2*(m+1))) - F (s a (2*m))) =
      2 * a (2*m+1) * b (s a (2*m)+1) + b (s a (2*m)+1) -
        b (s a (2*(m+1))+1) at hblock
    have hw : t (m+1) = t m * (-1 : ℤ) ^ a (2*m+2) := by
      dsimp only [t]
      rw [sum_range_succ, pow_add]
    have hnext : b (s a (2*(m+1))+1) = t (m+1) := by
      rw [hblock.1, ht, hw]
    have hletter : 2 * (a (2*m+1) : ℤ) = 3 - b (2*m+1) := by
      rcases ha.2.1 (2*m+1) (by omega) with h | h <;> norm_num [b, h]
    have hstep := hblock.2
    rw [ht, hnext, hletter] at hstep
    refine ⟨hnext, ?_⟩
    rw [sum_range_succ t, sum_range_succ (fun j => b (2*j+1) * t j)]
    linarith only [hstep, hF]

lemma kolBudget (K m n A B Z F G : ℤ)
    (hK : 0 < K) (hm : 4*K ≤ m) (hn : 2*m ≤ n)
    (hA : K * |A| < m) (hB : K * |B| < m)
    (hZ : |Z| = 1) (hG : 2 * G = 3 * A - B + 1 - Z)
    (hF : |F - G| ≤ 3) : K * |F| < 2*n := by
  have h₁ := abs_le.mp (le_refl |A|)
  have h₂ := abs_le.mp (le_refl |B|)
  have h₃ := abs_le.mp hZ.le
  have h₄ := abs_le.mp hF
  have htot : 2 * |F| ≤ 3 * |A| + |B| + 8 := by
    rcases le_total 0 F with h | h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_nonpos h]
      omega
  linarith only [mul_le_mul_of_nonneg_left htot hK.le, hA, hB, hm, hn, hK]

theorem main : H1 → H2 → OMA.R_oeis_a294647_R1.H2 := by
  intro h₁ h₂ a ha k
  obtain ⟨M₁, h₁⟩ := h₁ a ha k
  obtain ⟨M₂, h₂⟩ := h₂ a ha k
  refine ⟨4 * (M₁ + M₂ + 4 * (k+1)), ?_⟩
  intro n hn
  obtain ⟨m, hm, hm', low, high⟩ := kolCut a ha n
  have hA := h₁ m (by omega)
  have hB := h₂ m (by omega)
  let b := fun i => if a i = 1 then (1 : ℤ) else -1
  let F := fun n => ∑ i ∈ range n, b (i+1)
  let t := fun j => (-1 : ℤ) ^ (∑ r ∈ range j, a (2*r+2))
  have hb (i : ℕ) : |b i| = 1 := by
    dsimp only [b]
    split <;> norm_num
  have hT := kolTransfer a ha m
  have hZ : |t m| = 1 := by
    exact (congrArg (fun x : ℤ => |x|) hT.1.symm).trans (hb (s a (2*m)+1))
  have htail : |F n - F (s a (2*m))| ≤ 3 :=
    le_trans (kolTail (fun i => b (i+1)) (fun i => (hb _).le) _ _ hm) (by omega)
  rw [one_mul, ← kolCard]
  exact kolBudget ((k : ℤ)+1) m n _ _ (t m) (F n) (F (s a (2*m)))
    (by omega) (by omega) (by omega) hA hB hZ hT.2 htail

end OMA.R_oeis_a294647_R1_H2_R1

