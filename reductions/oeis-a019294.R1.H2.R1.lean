import OMAReductions.R_oeis_a019294_R1

/-!
# Distinct prime incidences on shared divisor-sum tails

Use the single scale q = 3/5. Label a start n by its first image
and a prime p above sqrt(N) dividing n. H1 is a static packing
estimate. Primes between N/2 and N give distinct labels via p = n
and asymptotically outnumber N/log(N)^2. The exponent slack
absorbs the logarithmic loss.

H2 is a conjectural dynamical bound. For each first image y,
collect the eligible labels (y,p) for which p divides some
iterate of y before the horizon. Count a label once, regardless
of how many times p occurs or how many starts have this label.
Every early return exposes its own label.
Neither estimate is claimed proved here.

Credit: @TheBeems
-/

namespace OMA.R_oeis_a019294_R1_H2_R1
open Filter
open scoped Classical

def H1 : Prop :=
  let f : ℕ → ℕ := fun k => ArithmeticFunction.sigma 1 k
  ∀ s : ℚ, (s : ℝ) < 1.6 → ∀ᶠ N : ℕ in atTop,
    ∃ (A : Finset ℕ) (p : ℕ → ℕ),
      (∀ n ∈ A, n ∈ Finset.Icc 1 N ∧ (p n).Prime ∧ N < (p n)^2 ∧ p n ∣ n) ∧
      Set.InjOn (fun n => (f n, p n)) (A : Set ℕ) ∧
      (N : ℝ) ^ (s : ℝ) ≤ (N : ℝ) ^ ((3/5 : ℚ) : ℝ) *
        ((A.card : ℝ) - ((N / (Nat.log 2 N)^2 : ℕ) : ℝ))

def H2 : Prop :=
  let f : ℕ → ℕ := fun k => ArithmeticFunction.sigma 1 k
  ∃ᶠ N : ℕ in atTop,
    ∃ E : Finset (ℕ × ℕ), E.card ≤ N / (Nat.log 2 N)^2 ∧
      ∀ n ∈ Finset.Icc 1 N, ∀ p : ℕ, p.Prime → N < p^2 → p ∣ n →
        ∀ t : ℕ, t+1 < ⌈(N : ℝ) ^ ((3/5 : ℚ) : ℝ)⌉₊ →
          p ∣ f^[t] (f n) → (f n, p) ∈ E

theorem main : H1 → H2 → OMA.R_oeis_a019294_R1.H2 := by
  intro pack expose s hs
  refine ⟨3/5, by constructor <;> norm_num, ?_⟩
  unfold H2 at expose
  try dsimp only at expose
  apply (expose.and_eventually (pack s hs)).mono
  rintro N ⟨⟨E, hE, cover⟩, A, p, good, inj, mass⟩
  let f : ℕ → ℕ := fun k => ArithmeticFunction.sigma 1 k
  let T := (N : ℝ) ^ ((3/5 : ℚ) : ℝ)
  let S := (Finset.Icc 1 N).filter fun n =>
    ∀ m ∈ Finset.Ico 1 ⌈T⌉₊, ¬ n ∣ f^[m] n
  let g := fun n => (f n, p n)
  have sub : (A \ S).image g ⊆ E := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha, hns⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hi, hp, hbig, hd⟩ := good n ha
    by_contra hne
    apply hns
    simp only [S, Finset.mem_filter]
    refine ⟨hi, ?_⟩
    intro m hm ret
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
    apply hne
    apply cover n hi (p n) hp hbig hd (m-1) (by change m < ⌈(N : ℝ) ^ ((3/5 : ℚ) : ℝ)⌉₊ at hhi; omega)
    have eq : f^[m] n = f^[m-1] (f n) := by
      calc
        f^[m] n = f^[m-1+1] n := congrArg (fun i : ℕ => f^[i] n) (by omega)
        _ = _ := by rw [Function.iterate_succ, Function.comp_apply]
    rw [eq] at ret
    exact dvd_trans hd ret
  have hj : Set.InjOn g (↑(A \ S) : Set ℕ) := by
    intro x hx y hy he
    exact inj (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 he
  have bad : (A \ S).card ≤ E.card := by
    rw [← Finset.card_image_of_injOn hj]
    exact Finset.card_le_card sub
  have count : A.card ≤ S.card + N / (Nat.log 2 N)^2 := by
    have inc : A ⊆ S ∪ (A \ S) := by
      intro n hn
      by_cases h : n ∈ S
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hn,h⟩))
    exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans
      (add_le_add le_rfl (bad.trans hE)))
  have lower : (A.card : ℝ) - ((N / (Nat.log 2 N)^2 : ℕ) : ℝ) ≤ (S.card : ℝ) :=
    sub_le_iff_le_add.mpr (by exact_mod_cast count)
  apply mass.trans
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ T by unfold T; positivity)
  apply lower.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  simp only [S, Finset.mem_filter] at hn
  simp only [Finset.mem_filter]
  exact hn

end OMA.R_oeis_a019294_R1_H2_R1
