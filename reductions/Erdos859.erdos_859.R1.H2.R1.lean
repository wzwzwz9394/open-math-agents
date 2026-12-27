import OMAReductions.R_Erdos859_erdos_859_R1

open Filter Topology

namespace OMA.R_Erdos859_erdos_859_R1_H2_R1

/-- A predicate periodic on positive integers has limiting frequency equal to
its proportion in the first complete positive block. -/
def H1 : Prop :=
  ∀ (P : ℕ → Prop) [DecidablePred P] (q : ℕ), 0 < q →
    (∀ n : ℕ, 0 < n → (P (n + q) ↔ P n)) →
    Tendsto (fun N : ℕ => (((Finset.range N).filter P).card : ℝ) / N) atTop
      (𝓝 ((((Finset.Icc 1 q).filter P).card : ℝ) / q))

/-- Asymptotic estimate for a single finite block per target sum. -/
def H2 : Prop :=
  ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
    Tendsto (fun t : ℕ =>
      ((((Finset.Icc 1 t.factorial).filter
        (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) / t.factorial) /
        (a / Real.log t ^ b)) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_Erdos859_erdos_859_R1.H2 := by
  rintro freq ⟨a, ha, b, hb, model⟩
  let P := fun t n : ℕ => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i
  let C := fun t N : ℕ => ((Finset.range N).filter (P t)).card
  let D := fun t : ℕ => (((Finset.Icc 1 t.factorial).filter (P t)).card : ℝ) / t.factorial
  let F := fun t : ℕ => a / Real.log t ^ b
  have lim (t : ℕ) : Tendsto (fun N : ℕ => (C t N : ℝ) / N) atTop (𝓝 (D t)) := by
    apply freq (P t) t.factorial (Nat.factorial_pos t)
    intro n hn
    have shift (s : Finset ℕ) (hs : t = ∑ i ∈ s, i) :
        s ⊆ (n + t.factorial).divisors ↔ s ⊆ n.divisors := by
      have bound (i : ℕ) (hi : i ∈ s) (hp : 0 < i) : i ∣ t.factorial := by
        apply Nat.dvd_factorial hp
        rw [hs]
        exact Finset.single_le_sum (fun j _ => Nat.zero_le j) hi
      constructor <;> intro h i hi
      · have hd := (Nat.mem_divisors.mp (h hi)).1
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_add_left (bound i hi
          (Nat.pos_of_dvd_of_pos hd (by omega)))).mp hd, hn.ne'⟩
      · have hd := (Nat.mem_divisors.mp (h hi)).1
        exact Nat.mem_divisors.mpr ⟨dvd_add hd (bound i hi
          (Nat.pos_of_dvd_of_pos hd hn)), by omega⟩
    constructor <;> rintro ⟨s, h, hs⟩
    · exact ⟨s, (shift s hs).mp h, hs⟩
    · exact ⟨s, (shift s hs).mpr h, hs⟩
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · intro t _ m hm
    have mp : 0 < (m : ℝ) := by exact_mod_cast hm
    obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (lim t)
      (1 / (2 * m)) (by positivity))
    refine ⟨K + 1, ?_⟩
    intro x y hx hy
    have xp : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have yp : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have h := dist_triangle_right ((C t x : ℝ) / x) ((C t y : ℝ) / y) (D t)
    have hxy : |(C t x : ℝ) / x - (C t y : ℝ) / y| ≤ 1 / m := by
      rw [← Real.dist_eq]
      apply h.trans
      have h1 := hK x (by omega)
      have h2 := hK y (by omega)
      linarith [show (1 : ℝ) / m = 1 / (2 * m) + 1 / (2 * m) by ring]
    obtain ⟨hl, hu⟩ := abs_le.mp hxy
    field_simp at hl hu
    change (C t x * (y : ℤ)) * m - (C t y * (x : ℤ)) * m ≤ (x : ℤ) * y ∧
      (C t y * (x : ℤ)) * m - (C t x * (y : ℤ)) * m ≤ (x : ℤ) * y
    constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;> linarith
  · intro m hm
    have mp : 0 < (m : ℝ) := by exact_mod_cast hm
    change Tendsto (fun t => D t / F t) atTop (𝓝 1) at model
    obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 model
      (1 / (2 * m)) (by positivity))
    refine ⟨T + 2, ?_⟩
    intro t ht
    have lg := Real.log_pos (show 1 < (t : ℝ) by exact_mod_cast (show 1 < t by omega))
    have fp : 0 < F t := by unfold F; positivity
    have e := hT t (by omega)
    change dist (D t / F t) 1 < _ at e
    rw [Real.dist_eq, div_sub_one fp.ne', abs_div, abs_of_pos fp, div_lt_iff₀ fp] at e
    obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (lim t)
      (1 / (2 * m) * F t) (by positivity))
    refine ⟨K, ?_⟩
    intro N hN
    change |(C t N : ℝ) / N - F t| ≤ 1 / (m : ℝ) * F t
    rw [← Real.dist_eq]
    apply (dist_triangle _ (D t) _).trans
    rw [← Real.dist_eq] at e
    exact (add_lt_add (hK N hN) e).le.trans_eq (by ring)

end OMA.R_Erdos859_erdos_859_R1_H2_R1
