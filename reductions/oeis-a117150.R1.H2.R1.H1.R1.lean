import OMAReductions.R_oeis_a117150_R1_H2_R1
import Mathlib

/-!
# Two moments in ordinary time suffice for the distinct-prefix test
Credit: @Zihanbubu. Source: https://oeis.org/A117150 and https://oeis.org/A117149
Uses the Beatty partition and strict monotonicity proved in the parent
reduction by @czm111111. No assumption of nonperiodicity is needed.
A collision forces periodicity from time zero by injectivity. Evaluating
at whole multiples of the minimal period then controls the distinct set.
-/

namespace OMA.R_oeis_a117150_R1_H2_R1_H1_R1
open Filter Finset OMA.S_oeis_a117150 Function OMA.R_oeis_a117150_R1_H2_R1
open scoped Topology

/-- One-point signed imbalance in clock time. -/
def H1 : Prop :=
  let f := fun x : ℕ => Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0)
  let s := fun x : ℕ => if x % 2 = 0 then (1 : ℤ) else -1
  ∃ B : ℕ, ∀ n ≥ B, -(3 * (n : ℤ)) ≤ 50 * ∑ i ∈ range n, s (f^[i] 4)

/-- Lag-one autocorrelation in clock time. -/
def H2 : Prop :=
  let f := fun x : ℕ => Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0)
  let s := fun x : ℕ => if x % 2 = 0 then (1 : ℤ) else -1
  ∃ B : ℕ, ∀ n ≥ B, -(n : ℤ) ≤
    25 * ∑ i ∈ range n, s (f^[i] 4) * s (f^[i+1] 4)

lemma distinct_transfer (f : ℕ → ℕ) (hf : Injective f) (g : ℕ → ℤ)
    (B : ℕ) (hb : ∀ n ≥ B, 0 ≤ ∑ i ∈ range n, g (f^[i] 4)) :
    ∀ N : ℕ, ∃ n ≥ N, 0 ≤ ∑ x ∈ (range n).image (fun i => f^[i] 4), g x := by
  intro N
  by_cases inj : Injective (fun i : ℕ => f^[i] 4)
  · refine ⟨N+B, by omega, ?_⟩
    rw [sum_image inj.injOn]
    exact hb _ (by omega)
  obtain ⟨i,j,hij,ne⟩ := not_injective_iff.mp inj
  obtain ⟨i,j,hij,lt⟩ : ∃ i j : ℕ, f^[i] 4 = f^[j] 4 ∧ i < j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,hij,h⟩
    · exact ⟨j,i,hij.symm,h⟩
  let p := minimalPeriod f 4
  have hper : IsPeriodicPt f (j-i) 4 := by
    apply (hf.iterate i)
    rw [← iterate_add_apply, show i+(j-i) = j by omega]
    exact hij.symm
  have hp : 0 < p := hper.minimalPeriod_pos (by omega)
  have cyc : IsPeriodicPt f p 4 := isPeriodicPt_minimalPeriod _ _
  have many (t : ℕ) :
      (∑ i ∈ range (p*t), g (f^[i] 4)) = (t : ℤ) * ∑ i ∈ range p, g (f^[i] 4) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [Nat.add_comm, iterate_add_apply, (cyc.mul_const t).eq]
  have one : 0 ≤ ∑ i ∈ range p, g (f^[i] 4) := by
    have h := hb (p*(B+1)) (by nlinarith)
    rw [many] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  have eq : (range (p+N)).image (fun i => f^[i] 4) = (range p).image (fun i => f^[i] 4) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨i%p, mem_range.mpr (Nat.mod_lt _ hp), cyc.iterate_mod_apply i⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨i, mem_range.mpr ((mem_range.mp hi).trans_le (Nat.le_add_right p N)), rfl⟩
  refine ⟨p+N, by omega, ?_⟩
  rw [eq, sum_image]
  · exact one
  · intro i hi j hj h
    exact iterate_injOn_Iio_minimalPeriod (f := f) (x := 4)
      (mem_range.mp hi) (mem_range.mp hj) h

lemma beatty_injective :
    Injective (fun x : ℕ => Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0)) := by
  let L := fun k : ℕ => Nat.sqrt (2*k^2)
  have inc : StrictMono L := lo_increasing
  have apart (x y : ℕ) (hx : x % 2 = 0) (hy : y % 2 ≠ 0)
      (e : L ((x+1)/2) + x = L ((y+1)/2)) : False := by
    have yp : 0 < L ((y+1)/2) := by
      have h := inc (show 0 < (y+1)/2 by omega)
      simpa [L] using h
    have xp : 0 < (x+1)/2 := by
      by_contra! h
      have xz : x = 0 := by omega
      rw [xz] at e
      have h0 : L ((0+1)/2) + 0 = 0 := by simp [L]
      omega
    rcases beatty_split _ yp with h | h
    · exact h.2 ⟨(x+1)/2, xp, by rw [show 2*((x+1)/2) = x by omega]; exact e⟩
    · exact h.2 ⟨(y+1)/2, by omega, rfl⟩
  intro x y e
  change L ((x+1)/2) + (if x%2 = 0 then x else 0) =
    L ((y+1)/2) + (if y%2 = 0 then y else 0) at e
  by_cases hx : x%2 = 0 <;> by_cases hy : y%2 = 0 <;> simp only [hx,hy, if_true, if_false, add_zero] at e
  · rcases lt_trichotomy x y with lt|eq|lt
    · have := inc (show (x+1)/2 < (y+1)/2 by omega)
      omega
    · exact eq
    · have := inc (show (y+1)/2 < (x+1)/2 by omega)
      omega
  · exact (apart x y hx hy e).elim
  · exact (apart y x hy hx e.symm).elim
  · have := inc.injective e
    omega

lemma signed_total (f : ℕ → ℕ) (n : ℕ) :
    let s := fun x : ℕ => if x % 2 = 0 then (1 : ℤ) else -1
    let g := fun x : ℕ => if x%2 = 0 ∧ f x%2 = 0 then (4 : ℤ) else -1
    4 * (∑ i ∈ range n, g (f^[i] 4)) =
      (n : ℤ) + 10 * (∑ i ∈ range n, s (f^[i] 4)) +
      5 * (∑ i ∈ range n, s (f^[i] 4) * s (f^[i+1] 4)) + 5*(s (f^[n] 4) - s 4) := by
  intro s g
  have point (x : ℕ) : 4*g x = 1 + 5*s x + 5*s (f x) + 5*s x*s (f x) := by
    by_cases h : x % 2 = 0 <;> by_cases q : f x % 2 = 0 <;> norm_num [g,s,h,q]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, Nat.cast_succ,
      mul_add 4, ih, point, iterate_succ_apply']
    ring

theorem main : H1 → H2 → OMA.R_oeis_a117150_R1_H2_R1.H1 := by
  let f := fun x : ℕ => Nat.sqrt (2*((x+1)/2)^2) + (if x%2 = 0 then x else 0)
  let s := fun x : ℕ => if x % 2 = 0 then (1 : ℤ) else -1
  let g := fun x : ℕ => if x%2 = 0 ∧ f x%2 = 0 then (4 : ℤ) else -1
  intro h₁ h₂ N
  obtain ⟨B,a⟩ := h₁
  obtain ⟨D,c⟩ := h₂
  have hb (n : ℕ) (hn : B+D+50 ≤ n) : 0 ≤ ∑ i ∈ range n, g (f^[i] 4) := by
    have endpt : -2 ≤ s (f^[n] 4) - s 4 := by unfold s; split_ifs <;> norm_num
    have ha : -(3 * (n : ℤ)) ≤ 50 * ∑ i ∈ range n, s (f^[i] 4) := a n (by omega)
    have hc : -(n : ℤ) ≤ 25 * ∑ i ∈ range n, s (f^[i] 4) * s (f^[i+1] 4) :=
      c n (by omega)
    have h := signed_total f n
    change 4 * (∑ i ∈ range n, g (f^[i] 4)) =
      (n : ℤ) + 10 * (∑ i ∈ range n, s (f^[i] 4)) +
      5 * (∑ i ∈ range n, s (f^[i] 4) * s (f^[i+1] 4)) + 5*(s (f^[n] 4) - s 4) at h
    linarith only [ha, hc, endpt, h, (show (50 : ℤ) ≤ (n : ℤ) by omega)]
  obtain ⟨n,hn,hg⟩ := distinct_transfer f beatty_injective g _ hb N
  refine ⟨n,hn,?_⟩
  let S := (range n).image (fun i => f^[i] 4)
  let P := fun x : ℕ => x%2 = 0 ∧ f x%2 = 0
  have expr : ∑ x ∈ S, g x = 5 * ((S.filter P).card : ℤ) - (S.card : ℤ) := by
    calc
      _ = ∑ x ∈ S, ((if P x then (5 : ℤ) else 0) - 1) := by
        apply sum_congr rfl
        intro x _
        change (if P x then (4 : ℤ) else -1) = _
        split <;> norm_num
      _ = _ := by rw [sum_sub_distrib, ← sum_filter]; simp; ring
  change 0 ≤ ∑ x ∈ S, g x at hg
  rw [expr] at hg
  change S.card ≤ 5 * (S.filter P).card
  omega

end OMA.R_oeis_a117150_R1_H2_R1_H1_R1
