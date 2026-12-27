import FormalConjectures.ErdosProblems.«709»

/-!
# Distinct multiples in translated intervals. A rational formula

For every ε > 0 we also prove a separate uniform estimate

  f(n) ≤ n^(2/5 + ε) for all sufficiently large n.

For every positive n we determine the exact multiplier by finite integer
arithmetic and rational comparisons. In particular it is rational and the
infimum in the definition is admissible. The complexity is high. This does
not determine a simple elementary growth rate.

Hall's theorem reduces failure to a system of m ≤ n arithmetic progressions
visiting fewer than m distinct sites. At most n hits per progression need
to be retained. Encode the incidence pattern by an arrangement of homogeneous
linear comparisons. Enumerate finite sets of bounded integral generators and
test the signs at their sum. This eliminates the unrestricted moduli and
starting point. The value of a passing set is the largest ratio L/M on its
individual generators, with 0/0 taken as zero. Here L is length and M the
ambient upper bound for the periods.

The arithmetic restrictions on the diagram are essential. Whenever two
period rows are proportional we impose a common hit, possibly outside the
block. We prove termination of this refinement with explicit height bounds.
For the other rows there is a finite test at prime powers. Projection and a
gap argument bound the necessary local precisions. A generic integer pencil
and the Chinese remainder theorem realize all the local data simultaneously,
preserving any one extra strict linear inequality. This last fact allows us
to approach a best generator even if that generator alone does not describe
a valid progression system.

The last sections give the analytic estimate, adapting the midpoint
projection of Chen and Korsky, Improved Bounds for Distinct Multiples
in Intervals, Lemma 2.1 (arXiv:2607.26450). A maximal divisor count
for the diameter would not be uniform in the input here. We instead
bound the multiplicative energy of an arbitrary set D against [1,k].
Gluing two equal-product witnesses at a common period squares the
short factors, so the cost of the fibres depends only on that scale.
This controls both the number of distinct shifts and the second
moments of the residue counts. Passing to large periods costs only a
constant by a two-block induction. In particular the power 2/5 is
smaller than 3/7 from the Star Fleet Math report of July 2026.
A stronger 1/3+o(1) estimate has been mentioned on the Erdős Problems
709 thread, September 2026. No optimality claim is intended.

For related background on decision problems, see Lipshitz, The Diophantine
problem for addition and divisibility (1978). The local criterion, height
bounds and optimization argument are proved here. For the classical context
see Erdős and Surányi (1959), van Doorn (2026) and Chen and Korsky (2026).
-/

/-
## Bounded rays for a cell of a homogeneous arrangement

Intersect the nonnegative orthant with one half-space at a time. When cutting a
cone, the new generators lie on old rays and two-ray sections. We keep integral
coordinates and only require representation up to a positive integer multiplier.
-/

namespace IntervalRays

open Finset
variable {W : Type} [Fintype W] [DecidableEq W]
abbrev Vec (W : Type) := W → ℕ

def box (W : Type) [Fintype W] [DecidableEq W] (B : ℕ) : Finset (Vec W) :=
  Fintype.piFinset fun _ => Iic B

@[simp] lemma mem_box {v : Vec W} {B : ℕ} : v ∈ box W B ↔ ∀ i, v i ≤ B := by
  simp [box]

def lin (a x : Vec W) := ∑ i, a i * x i

omit [DecidableEq W] in
lemma lin_linear (a x y : Vec W) (m n : ℕ) :
    lin a (m • x + n • y) = m * lin a x + n * lin a y := by
  simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq W] in
lemma lin_sum {J : Type} [Fintype J] (a : Vec W) (v : J → Vec W) (w : J → ℕ) :
    lin a (∑ j, w j • v j) = ∑ j, w j * lin a (v j) := by
  simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq W] in
lemma lin_scale (a x : Vec W) (m : ℕ) :
    lin a (m • x) = m * lin a x := by
  simpa using lin_linear a x x m 0

lemma lin_bound {B C : ℕ} {a x : Vec W} (ha : a ∈ box W B) (hx : x ∈ box W C) :
    lin a x ≤ Fintype.card W * (B * C) := by
  simpa [lin] using (sum_le_sum (s := (univ : Finset W)) fun i _ =>
    Nat.mul_le_mul (mem_box.mp ha i) (mem_box.mp hx i))

def Generates (s : Finset (Vec W)) (x : Vec W) : Prop :=
  ∃ t : ℕ, 0 < t ∧ t • x ∈ AddSubmonoid.closure (s : Set (Vec W))

omit [Fintype W] [DecidableEq W] in
lemma Generates.weights {s : Finset (Vec W)} {x : Vec W} (h : Generates s x) :
    ∃ (t : ℕ) (w : s → ℕ), 0 < t ∧ t • x = ∑ j : s, w j • (j : Vec W) := by
  obtain ⟨t, ht, ht'⟩ := h
  obtain ⟨w, e⟩ := AddSubmonoid.mem_closure_finset'.mp ht'
  exact ⟨t, w, ht, e⟩

omit [DecidableEq W] in
lemma cut {J : Type} [Fintype J] (a b : Vec W) (v : J → Vec W) (w : J → ℕ)
    (H : lin a (∑ j, w j • v j) ≤ lin b (∑ j, w j • v j))
    (M : AddSubmonoid (Vec W))
    (keep : ∀ j, lin a (v j) ≤ lin b (v j) → v j ∈ M)
    (mix : ∀ i j, lin b (v i) < lin a (v i) → lin a (v j) ≤ lin b (v j) →
      (lin b (v j) - lin a (v j)) • v i + (lin a (v i) - lin b (v i)) • v j ∈ M) :
    ∃ t : ℕ, 0 < t ∧ t • (∑ j, w j • v j) ∈ M := by
  classical
  let p (i : J) := lin b (v i) - lin a (v i)
  let q (i : J) := lin a (v i) - lin b (v i)
  let A (i : J) := if lin a (v i) ≤ lin b (v i) then 0 else v i
  let B (i : J) := if lin a (v i) ≤ lin b (v i) then v i else 0
  let T := ∑ j, w j * p j
  let U := ∑ j, w j * q j
  have hU : U ≤ T := by
    rw [lin_sum, lin_sum] at H
    have e : U + ∑ j, w j * lin b (v j) = T + ∑ j, w j * lin a (v j) := by
      unfold U T
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_add, ← mul_add]
      unfold p q
      congr 1
      omega
    omega
  by_cases ht : T = 0
  · have hu : U = 0 := by omega
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul]
    refine M.sum_mem fun i hi => ?_
    have hz := (sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hu i hi
    rcases Nat.mul_eq_zero.mp hz with h|h
    · simp [h]
    · exact M.nsmul_mem (keep i (Nat.sub_eq_zero_iff_le.mp h)) _
  have hm : (∑ i, ∑ j, (w i * w j) • (p j • A i + q i • B j)) ∈ M := by
    refine M.sum_mem fun i _ => M.sum_mem fun j _ => M.nsmul_mem ?_ _
    by_cases hi : lin a (v i) ≤ lin b (v i)
    · simp [A, hi, q, Nat.sub_eq_zero_of_le hi]
    by_cases hj : lin a (v j) ≤ lin b (v j)
    · simpa only [A, B, if_neg hi, if_pos hj] using mix i j (lt_of_not_ge hi) hj
    · simp [B, hj, p, Nat.sub_eq_zero_of_le (le_of_not_ge hj)]
  let X := ∑ i, w i • A i
  let Y := ∑ i, w i • B i
  have he : (∑ i, ∑ j, (w i * w j) • (p j • A i + q i • B j)) = T • X + U • Y := by
    simp only [smul_add, sum_add_distrib]
    congr 1
    · unfold T X
      rw [Finset.smul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
      exact sum_congr rfl fun j _ => by rw [← mul_smul, ← mul_smul]; ring_nf
    · unfold U Y
      rw [Finset.sum_smul]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
      exact sum_congr rfl fun j _ => by rw [← mul_smul, ← mul_smul]; ring_nf
  rw [he] at hm
  have hy : Y ∈ M := by
    refine M.sum_mem fun j _ => M.nsmul_mem ?_ _
    unfold B
    split
    · exact keep _ (by assumption)
    · exact M.zero_mem
  refine ⟨T, Nat.pos_of_ne_zero ht, ?_⟩
  have hv : (∑ j, w j • v j) = X + Y := by
    unfold X Y
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold A B; split <;> simp
  rw [hv, smul_add]
  have := M.add_mem hm (M.nsmul_mem hy (T - U))
  rwa [add_assoc, ← add_smul, Nat.add_sub_of_le hU] at this

end IntervalRays

/- ## A uniform integer height for the generators -/

namespace IntervalRays

open Finset
variable {W : Type} [Fintype W] [DecidableEq W]

def heightStep (d B C : ℕ) := C + 2 * (d * (B * C)) * C

def height (d B : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => heightStep d B (height d B n)

lemma height_mono (d B : ℕ) : Monotone (height d B) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

def cells (R : Finset (Vec W × Vec W)) (C : ℕ) :=
  (box W C).filter fun v => ∀ r ∈ R, lin r.1 v ≤ lin r.2 v

lemma generate_cells (x : Vec W) (B : ℕ) (R : Finset (Vec W × Vec W))
    (hr : R ⊆ box W B ×ˢ box W B) (hx : ∀ r ∈ R, lin r.1 x ≤ lin r.2 x) :
    Generates (cells R (height (Fintype.card W) B R.card)) x := by
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, ?_⟩
    let u (i j : W) : ℕ := if i = j then 1 else 0
    have e : (1 : ℕ) • x = ∑ i, x i • u i := by
      ext i
      simp [Finset.sum_apply, u, mul_ite]
    rw [e]
    refine AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ ?_ _
    apply AddSubmonoid.subset_closure
    simp [cells, u, height]
    intro j
    split <;> omega
  | @insert r R hR ih =>
    have hr' := mem_product.mp (hr (mem_insert_self r R))
    obtain ⟨t, w, ht, e⟩ := (ih ((subset_insert _ _).trans hr)
      (fun _ h => hx _ (mem_insert_of_mem h))).weights
    let C := height (Fintype.card W) B R.card
    let s := cells R C
    let M := AddSubmonoid.closure
      (cells (insert r R) (heightStep (Fintype.card W) B C) : Set (Vec W))
    have hs : ∀ v : s, (v : Vec W) ∈ box W C ∧ ∀ u ∈ R, lin u.1 v ≤ lin u.2 v :=
      fun v => mem_filter.mp v.2
    have hcmp : lin r.1 (∑ i : s, w i • (i : Vec W)) ≤ lin r.2 (∑ i : s, w i • (i : Vec W)) := by
      rw [← e, lin_scale, lin_scale]
      exact Nat.mul_le_mul_left _ (hx r (mem_insert_self ..))
    have keep : ∀ i : s, lin r.1 i ≤ lin r.2 i → (i : Vec W) ∈ M := by
      intro i hi
      apply AddSubmonoid.subset_closure
      refine mem_filter.mpr ⟨mem_box.mpr fun j => (mem_box.mp (hs i).1 j).trans
        (Nat.le_add_right _ _), ?_⟩
      simp only [Finset.forall_mem_insert]
      exact ⟨hi, (hs i).2⟩
    have mix : ∀ i j : s, lin r.2 i < lin r.1 i → lin r.1 j ≤ lin r.2 j →
        (lin r.2 j - lin r.1 j) • (i : Vec W) + (lin r.1 i - lin r.2 i) • (j : Vec W) ∈ M := by
      intro i j hi hj
      apply AddSubmonoid.subset_closure
      refine mem_filter.mpr ⟨mem_box.mpr fun l => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 := Nat.mul_le_mul ((Nat.sub_le _ (lin r.1 j)).trans
          (lin_bound hr'.2 (hs j).1)) (mem_box.mp (hs i).1 l)
        have h2 := Nat.mul_le_mul ((Nat.sub_le _ (lin r.2 i)).trans
          (lin_bound hr'.1 (hs i).1)) (mem_box.mp (hs j).1 l)
        unfold heightStep
        rw [mul_assoc 2, two_mul]
        exact (Nat.add_le_add h1 h2).trans (Nat.le_add_left _ _)
      simp only [Finset.forall_mem_insert]
      constructor
      · rw [lin_linear, lin_linear, ← Nat.sub_add_cancel hi.le, ← Nat.sub_add_cancel hj]
        simp only [Nat.add_sub_cancel]
        exact le_of_eq (by ring)
      · intro u hu
        rw [lin_linear, lin_linear]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ ((hs i).2 u hu))
          (Nat.mul_le_mul_left _ ((hs j).2 u hu))
    obtain ⟨m, hm, he⟩ := cut r.1 r.2 (fun i : s => (i : Vec W)) w hcmp M keep mix
    refine ⟨m * t, Nat.mul_pos hm ht, ?_⟩
    rw [card_insert_of_notMem hR, height, mul_smul, e]
    exact he

def capacity (d B : ℕ) := height d B ((B + 1) ^ d * (B + 1) ^ d)

def OrderCell (B : ℕ) (x v : Vec W) : Prop :=
  ∀ a ∈ box W B, ∀ b ∈ box W B, lin a x ≤ lin b x → lin a v ≤ lin b v

lemma bounded_rays (x : Vec W) (B : ℕ) :
    ∃ s ⊆ box W (capacity (Fintype.card W) B), Generates s x ∧
      ∀ v ∈ s, OrderCell B x v := by
  let R := (box W B ×ˢ box W B).filter fun r => lin r.1 x ≤ lin r.2 x
  have h := generate_cells x B R (filter_subset ..) (fun _ hr => (mem_filter.mp hr).2)
  refine ⟨_, ?_, h, fun v hv a ha b hb e => (mem_filter.mp hv).2 (a, b)
    (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, e⟩)⟩
  have hh := card_le_card (show R ⊆ box W B ×ˢ box W B from filter_subset ..)
  simp only [box, card_product, Fintype.card_piFinset, Nat.card_Iic, prod_const,
    card_univ] at hh
  exact fun v hv => mem_box.mpr fun i =>
    (mem_box.mp (mem_filter.mp hv).1 i).trans (height_mono _ _ hh)

end IntervalRays

/- ## Projection to prescribed rows of an integer matrix

If the selected values are all divisible by h, dividing them by h costs at
most a bounded common multiplier to lift back through the same matrix.
The bound depends only on the height and number of rows.
-/

namespace IntervalRays
open Finset

def denom (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (B + 1) * denom (B * B + B * B + B) n

variable {I J : Type} [Fintype J]

def dot (a z : J → ℤ) : ℤ := ∑ j, a j * z j

lemma dot_add (a x y : J → ℤ) : dot a (x + y) = dot a x + dot a y := by
  simp [dot, mul_add, sum_add_distrib]

lemma dot_mul (a z : J → ℤ) (d : ℤ) : dot a (d • z) = d * dot a z := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma project (A : I → J → ℤ) (s : Finset I) (n B : ℕ)
    (hs : s.card ≤ n) (hB : ∀ i ∈ s, ∀ j, (A i j).natAbs ≤ B)
    (z : J → ℤ) (h : ℤ) (hz : ∀ i ∈ s, h ∣ dot (A i) z) :
    ∃ (d : ℤ) (w : J → ℤ), d ≠ 0 ∧ d.natAbs ≤ denom B n ∧
      ∀ i ∈ s, h * dot (A i) w = d * dot (A i) z := by
  classical
  induction n generalizing B s A with
  | zero =>
    have := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst s
    exact ⟨1, z, one_ne_zero, le_rfl, by simp⟩
  | succ n ih =>
    by_cases he : ∃ i ∈ s, ∃ j, A i j ≠ 0
    swap
    · push Not at he
      have hpos : ∀ (k C : ℕ), 0 < denom C k := by
        intro k
        induction k with
        | zero => exact fun _ => one_pos
        | succ k ih => exact fun _ => Nat.mul_pos (by omega) (ih _)
      exact ⟨1, z, one_ne_zero, hpos _ _, fun i hi => by simp [dot, he i hi]⟩
    obtain ⟨r, hr, t, ht⟩ := he
    let p := A r t
    let C := B * B + B * B + B
    let D (i : I) (j : J) := p * A i j - A i t * A r j
    have hD (i : I) (x : J → ℤ) :
        dot (D i) x = p * dot (A i) x - A i t * dot (A r) x := by
      simp only [D, dot, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have hb : ∀ i ∈ s.erase r, ∀ j, (D i j).natAbs ≤ C := by
      intro i hi j
      have hi' := mem_of_mem_erase hi
      refine (Int.natAbs_sub_le (p * A i j) (A i t * A r j)).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
      exact (Nat.add_le_add (Nat.mul_le_mul (hB r hr t) (hB i hi' j))
        (Nat.mul_le_mul (hB i hi' t) (hB r hr j))).trans (Nat.le_add_right _ _)
    have hd : ∀ i ∈ s.erase r, h ∣ dot (D i) z := by
      intro i hi
      rw [hD]
      exact dvd_sub (dvd_mul_of_dvd_right (hz i (mem_of_mem_erase hi)) _)
        (dvd_mul_of_dvd_right (hz r hr) _)
    obtain ⟨c, u, hc, hu, hu'⟩ := ih D (s.erase r) C (by rw [card_erase_of_mem hr]; omega) hb hd
    obtain ⟨q, eq⟩ := hz r hr
    let w (j : J) := p * u j + if t = j then c * q - dot (A r) u else 0
    have hw (i : I) : dot (A i) w = dot (D i) u + A i t * (c * q) := by
      rw [hD]
      simp only [w, dot, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ,
        if_true]
      simp_rw [mul_left_comm (A i _) p]
      rw [← mul_sum]
      ring
    refine ⟨p * c, w, mul_ne_zero ht hc, ?_, ?_⟩
    · rw [denom, Int.natAbs_mul]
      exact Nat.mul_le_mul ((hB r hr t).trans (Nat.le_succ _)) hu
    intro i hi
    have hdi : h * dot (D i) u = c * dot (D i) z := by
      by_cases e : i = r
      · subst i
        simp [D, p, dot]
      exact hu' i (mem_erase.mpr ⟨e, hi⟩)
    rw [hw, mul_add, hdi, hD, eq]
    ring

end IntervalRays

/- ## Removing long gaps in the valuations -/

namespace IntervalRays

open Finset
variable {p : ℕ} [hp : Fact p.Prime] {x y z : ℤ}

def Aligned (p : ℕ) (x y : ℤ) : Prop :=
  x ≠ 0 ∧ (p : ℤ) ^ padicValInt p x ∣ y

lemma aligned_scaled {d : ℤ} (hd : d ≠ 0) :
    Aligned p (d * x) (d * y) ↔ Aligned p x y := by
  by_cases hx : x = 0
  · simp [Aligned, hx]
  by_cases hy : y = 0
  · simp [Aligned, hy, hx, hd]
  simp only [Aligned, mul_ne_zero hd hx, hx, ne_eq, not_false_eq_true, true_and,
    padicValInt_dvd_iff, mul_ne_zero hd hy, hy, false_or, padicValInt.mul hd hx,
    padicValInt.mul hd hy, add_le_add_iff_left]

lemma aligned_congr {u v : ℤ} {k : ℕ} (h : Aligned p x y) (hlo : padicValInt p x < k)
    (hu : x ≡ u [ZMOD (p : ℤ) ^ k]) (hv : y ≡ v [ZMOD (p : ℤ) ^ k]) :
    Aligned p u v ∧ padicValInt p u = padicValInt p x := by
  have lo := (hu.of_dvd (pow_dvd_pow (p : ℤ) hlo.le)).dvd_iff.mp (padicValInt_dvd _)
  have hi : ¬ (p : ℤ) ^ (padicValInt p x + 1) ∣ u := by
    rw [← (hu.of_dvd (pow_dvd_pow (p : ℤ) hlo)).dvd_iff, padicValInt_dvd_iff]
    exact fun e => e.elim h.1 (by omega)
  rw [padicValInt_dvd_iff] at lo hi
  have hn : u ≠ 0 := fun h => hi (.inl h)
  have he : padicValInt p u = padicValInt p x := by omega
  refine ⟨⟨hn, ?_⟩, he⟩
  rw [he]
  exact (hv.of_dvd (pow_dvd_pow _ hlo.le)).dvd_iff.mp h.2

lemma vp_le_height (p : ℕ) [Fact p.Prime] {d : ℤ} (hd : d ≠ 0) :
    padicValInt p d ≤ d.natAbs := by
  have h := Int.natAbs_dvd_natAbs.mpr (padicValInt_dvd (p := p) d)
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h
  exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) h))

lemma vp_pow (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    padicValInt p ((p : ℤ) ^ k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, padicValInt_mul_eq_succ _ (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)), ih]

lemma empty_band {I : Type} [Fintype I] (v : I → ℕ) (w : ℕ)
    (h : ∃ i, Fintype.card I * w < v i) :
    ∃ r, r + w ≤ Fintype.card I * w ∧ ∀ i, v i ≤ r ∨ r + w < v i := by
  classical
  obtain ⟨t, ht⟩ := h
  by_contra! he
  have hf : ∀ j ∈ range (Fintype.card I), ∃ i, j * w < v i ∧ v i ≤ j * w + w := by
    intro j hj
    apply he
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (mem_range.mp hj)
  let : Nonempty I := ⟨t⟩
  choose! f h1 h2 using hf
  have hmem : Set.MapsTo f ↑(range (Fintype.card I)) ↑(univ.erase t) := by
    intro j hj
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    have hlt := Nat.mul_le_mul_right w (mem_range.mp hj)
    rw [Nat.succ_mul] at hlt
    intro e
    have := h2 j hj
    rw [e] at this
    omega
  have hn : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [card_erase_of_mem (mem_univ _), card_range, card_univ]; omega) hmem
  have hsame (i j : ℕ) (hi : i ∈ range (Fintype.card I)) (hj : j ∈ range (Fintype.card I))
      (e : f i = f j) (hl : i < j) : False := by
    have hh := Nat.mul_le_mul_right w hl
    rw [Nat.succ_mul] at hh
    have hi' := h2 i hi
    rw [e] at hi'
    exact (h1 j hj).not_ge (hi'.trans hh)
  rcases hab.lt_or_gt with hlt | hgt
  · exact hsame _ _ ha hb heq hlt
  · exact hsame _ _ hb ha heq.symm hgt

end IntervalRays

/-
## Bounded local certificates

Simultaneous divisibility of the second rows by the first in a given
localization, witnessed by an integral vector of coefficients, can also be
witnessed with bounded valuations on all the first rows.
-/

namespace IntervalRays
open Finset
variable {I J W : Type} [Fintype I] [Fintype J] [Fintype W]

def depth (m d C : ℕ) := m * (2 * denom C d + 2)

lemma shrink (A : W → J → ℤ) (a b : I → W) (p C : ℕ) [hp : Fact p.Prime]
    (hC : ∀ i j, (A i j).natAbs ≤ C) (z₀ : J → ℤ)
    (hz₀ : ∀ i, Aligned p (dot (A (a i)) z₀) (dot (A (b i)) z₀)) :
    ∃ z : J → ℤ, ∀ i, Aligned p (dot (A (a i)) z) (dot (A (b i)) z) ∧
      padicValInt p (dot (A (a i)) z) ≤ depth (Fintype.card I) (Fintype.card W) C := by
  classical
  let P (n : ℕ) := ∃ z : J → ℤ, ∀ i, Aligned p (dot (A (a i)) z) (dot (A (b i)) z) ∧
    padicValInt p (dot (A (a i)) z) ≤ n
  have hP : ∃ n, P n :=
    ⟨univ.sup fun i => padicValInt p (dot (A (a i)) z₀), z₀,
      fun i => ⟨hz₀ i, le_sup (f := fun i => padicValInt p (dot (A (a i)) z₀)) (mem_univ i)⟩⟩
  let m := Nat.find hP
  obtain ⟨z, hz⟩ := Nat.find_spec hP
  let D := denom C (Fintype.card W)
  let v (i : I) := padicValInt p (dot (A (a i)) z)
  have hm (i : I) : v i ≤ m := (hz i).2
  by_cases h : ∀ i, v i ≤ Fintype.card I * (2 * D + 2)
  · exact ⟨z, fun i => ⟨(hz i).1, h i⟩⟩
  push Not at h
  obtain ⟨r, hr, gap⟩ := empty_band v (2 * D + 2) h
  obtain ⟨i₀, hi₀⟩ := h
  have hm₀ := hi₀.trans_le (hm i₀)
  let L := r + (2 * D + 2)
  let K := r + D + 1
  let T := univ.filter fun i => r < v i
  let s := T.image a ∪ T.image b
  have hs : ∀ u ∈ s, (p : ℤ) ^ L ∣ dot (A u) z := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have hv : L < v i := (gap i).resolve_left (not_le_of_gt (mem_filter.mp hi).2)
      exact (pow_dvd_pow _ hv.le).trans (padicValInt_dvd _)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have hv : L < v i := (gap i).resolve_left (not_le_of_gt (mem_filter.mp hi).2)
      exact (pow_dvd_pow _ hv.le).trans (hz i).1.2
  obtain ⟨d, w, hd, hd', hw⟩ := project A s (Fintype.card W) C (card_le_univ _)
    (fun i _ j => hC i j) z ((p : ℤ)^L) hs
  have hdv : padicValInt p d ≤ D := (vp_le_height p hd).trans hd'
  let z' := d • z + ((p : ℤ)^K - (p : ℤ)^L) • w
  have hlo (u : W) : d * dot (A u) z ≡ dot (A u) z' [ZMOD (p : ℤ)^K] := by
    apply Int.modEq_iff_dvd.mpr
    simp only [z', dot_add, dot_mul, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_sub dvd_rfl (pow_dvd_pow _ (show K ≤ L by omega))) _
  have hhi (u : W) (hu : u ∈ s) :
      (p : ℤ)^(D+1) * dot (A u) z' = d * dot (A u) z := by
    simp only [z', dot_add, dot_mul, ← hw u hu]
    have e : (p : ℤ)^L = (p : ℤ)^(D+1) * (p : ℤ)^K := by
      rw [← pow_add, show L = D + 1 + K by omega]
    rw [e]
    ring
  suffices h : P (m-1) by
    have hm' : m ≤ m-1 := Nat.find_min' hP h
    omega
  refine ⟨z', fun i => ?_⟩
  let x := dot (A (a i)) z
  have hx : x ≠ 0 := (hz i).1.1
  have hx' : padicValInt p (d * x) = padicValInt p d + v i := padicValInt.mul hd hx
  have hal := (aligned_scaled hd).mpr (hz i).1
  by_cases hlow : v i ≤ r
  · have hxk : padicValInt p (d * x) < K := by omega
    obtain ⟨al, eq⟩ := aligned_congr hal hxk (hlo (a i)) (hlo (b i))
    exact ⟨al, eq.le.trans ((show padicValInt p (d * x) ≤ m-1 by omega))⟩
  have ht : i ∈ T := mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hlow⟩
  have ea := hhi (a i) (mem_union_left _ (mem_image_of_mem a ht))
  have eb := hhi (b i) (mem_union_right _ (mem_image_of_mem b ht))
  have hp' : (p : ℤ)^(D+1) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
  rw [← ea, ← eb] at hal
  have al := (aligned_scaled hp').mp hal
  refine ⟨al, ?_⟩
  change (p : ℤ)^(D+1) * dot (A (a i)) z' = d * x at ea
  have e := congrArg (padicValInt p) ea
  rw [padicValInt.mul hp' al.1, vp_pow, hx'] at e
  have := hm i
  omega

end IntervalRays

/- ## The residue test is finite -/

namespace IntervalRays
open Finset
variable {I J W : Type} [Fintype I] [Fintype J] [Fintype W]

def primes (P : ℕ) := (Iic P).filter Nat.Prime

@[simp] lemma mem_primes {p P : ℕ} : p ∈ primes P ↔ p ≤ P ∧ p.Prime := by
  simp [primes]

def residueTest [DecidableEq J] (A : W → Vec J) (a b : I → W) (P H : ℕ) : Prop :=
  ∀ p ∈ primes P, ∃ z ∈ box J (p ^ (H+1)), ∀ i, ∃ h ∈ Iic H,
    (¬p ^ (h+1) ∣ lin (A (a i)) z) ∧ p ^ h ∣ lin (A (b i)) z

instance [DecidableEq J] (A : W → Vec J) (a b : I → W) (P H : ℕ) :
    Decidable (residueTest A a b P H) := by
  unfold residueTest
  infer_instance

omit [Fintype W] in
lemma int_lin (A : W → Vec J) (z : Vec J) (u : W) :
    dot (fun j => (A u j : ℤ)) (fun j => (z j : ℤ)) = (lin (A u) z : ℤ) := by
  simp [dot, lin]

lemma residueTest_of_lift [DecidableEq J] (A : W → Vec J) (a b : I → W) (P C : ℕ)
    (hC : ∀ i j, A i j ≤ C) (x : Vec J)
    (hx : ∀ i, 0 < lin (A (a i)) x ∧ lin (A (a i)) x ∣ lin (A (b i)) x) :
    residueTest A a b P (depth (Fintype.card I) (Fintype.card W) C) := by
  let F (u : W) (j : J) := (A u j : ℤ)
  let H := depth (Fintype.card I) (Fintype.card W) C
  intro p hp
  have hpr := (mem_primes.mp hp).2
  have : Fact p.Prime := ⟨hpr⟩
  have hF : ∀ i, Aligned p (dot (F (a i)) (fun j => (x j : ℤ)))
      (dot (F (b i)) (fun j => (x j : ℤ))) := by
    intro i
    unfold F
    rw [int_lin, int_lin]
    exact ⟨Int.natCast_ne_zero.mpr (hx i).1.ne',
      (padicValInt_dvd _).trans (Int.natCast_dvd_natCast.mpr (hx i).2)⟩
  obtain ⟨z, hz⟩ := shrink F a b p C (fun i j => by simpa [F] using hC i j) _ hF
  let Q : ℤ := (p : ℤ) ^ (H+1)
  have hQ : 0 < Q := pow_pos (by exact_mod_cast hpr.pos) _
  let y (j : J) := (z j % Q).toNat
  have hy (u : W) : dot (F u) z ≡ (lin (A u) y : ℤ) [ZMOD Q] := by
    rw [← int_lin]
    refine Int.ModEq.sum fun j _ => Int.ModEq.mul_left _ ?_
    dsimp [y]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hQ.ne')]
    exact (show z j % Q ≡ z j [ZMOD Q] by simp [Int.ModEq]).symm
  refine ⟨y, mem_box.mpr (fun j => ?_), fun i => ?_⟩
  · have h := (Int.emod_lt_of_pos (z j) hQ).le
    apply Int.toNat_le.mpr
    rw [Int.natCast_pow]
    exact h
  have h := (hz i).2
  let e := padicValInt p (dot (F (a i)) z)
  refine ⟨e, mem_Iic.mpr h, ?_, ?_⟩
  · intro hd
    have hd' : (p : ℤ) ^ (e+1) ∣ (lin (A (a i)) y : ℤ) := by exact_mod_cast hd
    have hh := ((hy (a i)).of_dvd (pow_dvd_pow _ (Nat.succ_le_succ h))).dvd_iff.mpr hd'
    rw [padicValInt_dvd_iff] at hh
    exact hh.elim (hz i).1.1 (Nat.not_succ_le_self _)
  · have hh := ((hy (b i)).of_dvd (pow_dvd_pow _ (show e ≤ H+1 from
      h.trans (Nat.le_succ _)))).dvd_iff.mp (hz i).1.2
    exact_mod_cast hh

lemma prime_crt (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (r e : ℕ → ℕ) :
    ∃ z : ℕ, ∀ p ∈ P, z ≡ r p [MOD p ^ e p] := by
  let z := Nat.chineseRemainderOfFinset r (fun p => p ^ e p) P
    (fun p hp => pow_ne_zero _ (hP p hp).ne_zero) fun _ hp _ hq h =>
      Nat.coprime_pow_primes _ _ (hP _ hp) (hP _ hq) h
  exact ⟨z.val, z.property⟩

omit [Fintype W] [Fintype I] in
lemma combine [DecidableEq J] (A : W → Vec J) (a b : I → W) (P H : ℕ)
    (ht : residueTest A a b P H) :
    ∃ (x : Vec J) (Q : ℕ), 0 < Q ∧ (∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P) ∧
      ∀ z : Vec J, (∀ j, z j ≡ x j [MOD Q]) → ∀ p ∈ primes P, ∀ i k,
        p ^ k ∣ lin (A (a i)) z → p ^ k ∣ lin (A (b i)) z := by
  classical
  unfold residueTest at ht
  choose! y _ hy using ht
  let Q := ∏ p ∈ primes P, p^(H+1)
  have hQ (p : ℕ) (hp : p ∈ primes P) : p^(H+1) ∣ Q := dvd_prod_of_mem _ hp
  have he (j : J) := prime_crt (primes P) (fun _ h => (mem_primes.mp h).2)
    (fun p => y p j) (fun _ => H+1)
  choose x hx using he
  refine ⟨x, Q, prod_pos fun _ h => pow_pos (mem_primes.mp h).2.pos _,
    ?_, ?_⟩
  · intro p hp hd
    obtain ⟨q, hq, hdq⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hd
    obtain ⟨hle, hpr⟩ := mem_primes.mp hq
    exact (Nat.le_of_dvd hpr.pos (hp.dvd_of_dvd_pow hdq)).trans hle
  intro z hz p hp i k hk
  obtain ⟨e, he', hn, hd⟩ := hy p hp i
  have he := mem_Iic.mp he'
  have hh (u : W) : lin (A u) z ≡ lin (A u) (y p) [MOD p ^ (H+1)] :=
    Nat.ModEq.sum fun j _ => (((hz j).of_dvd (hQ p hp)).trans (hx j p hp)).mul_left _
  have hke : k ≤ e := by
    by_contra! hlt
    apply hn
    exact ((hh (a i)).dvd_iff (pow_dvd_pow _ (Nat.succ_le_succ he))).mp
      ((pow_dvd_pow _ hlt).trans hk)
  exact (pow_dvd_pow _ hke).trans (((hh (b i)).dvd_iff
    (pow_dvd_pow _ (he.trans (Nat.le_succ _)))).mpr hd)

end IntervalRays

/-
## Avoiding unintended divisors by an integer pencil

Arrange that every independent pair has a nonzero two-by-two determinant
against the all-ones direction. Any common prime divides that determinant.
The finitely many remaining large primes can be avoided simultaneously.
-/

namespace IntervalRays
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

lemma affine_avoid (a b c d : Vec I) :
    ∃ k : ℕ, ∀ i, a i ≠ b i → c i + a i * k ≠ d i + b i * k := by
  by_contra! h
  choose f hf he using h
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card I + 1) => f k.val) (by simp)
  have hx := he i.val
  rw [heq] at hx
  have e : ((a (f j.val) : ℤ) - b (f j.val)) * ((i.val : ℤ) - j.val) = 0 := by
    have h1 := congrArg (fun x : ℕ => (x : ℤ)) hx
    have h2 := congrArg (fun x : ℕ => (x : ℤ)) (he j.val)
    push_cast at h1 h2
    linear_combination h1 - h2
  rcases mul_eq_zero.mp e with h1|h2
  · exact hf j.val (by exact_mod_cast sub_eq_zero.mp h1)
  exact hij (Fin.ext (by exact_mod_cast sub_eq_zero.mp h2))

lemma generic (a b : I → Vec J) (x : Vec J) {Q : ℕ} (hQ : 0 < Q) (s : Finset J) :
    ∃ z : Vec J, (∀ j, z j ≡ x j [MOD Q]) ∧
      ∀ i, lin (a i) z = lin (b i) z → ∀ j ∈ s, a i j = b i j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x, fun _ => .refl _, by simp⟩
  | @insert t s _ ih =>
    obtain ⟨z, hz, he⟩ := ih
    obtain ⟨k, hk⟩ := affine_avoid (fun i => a i t * Q) (fun i => b i t * Q)
      (fun i => lin (a i) z) (fun i => lin (b i) z)
    let w (j : J) := z j + if t = j then Q * k else 0
    have hw (v : Vec J) : lin v w = lin v z + v t * Q * k := by
      simp [lin, w, mul_add, sum_add_distrib, mul_ite, mul_assoc]
    refine ⟨w, ?_, ?_⟩
    · intro j
      apply Nat.ModEq.trans _ (hz j)
      dsimp [w]
      split
      · exact Nat.add_mul_mod_self_left _ _ _
      · rw [add_zero]
    intro i hi j hj
    rw [hw, hw] at hi
    have ht : a i t = b i t := by
      by_contra h
      exact hk i (fun e => h (Nat.eq_of_mul_eq_mul_right hQ e)) hi
    rcases mem_insert.mp hj with rfl|hj
    · exact ht
    rw [ht] at hi
    exact he i (Nat.add_right_cancel hi) j hj

lemma dodge (p : ℕ) (hp : p.Prime) (hp' : Fintype.card I < p) (x r : Vec I)
    (hr : ∀ i, ¬ p ∣ r i) :
    ∃ t : ℕ, ∀ i, ¬ p ∣ x i + r i * t := by
  by_contra! h
  choose f hf using h
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin p => f k.val)
    (by simpa using hp')
  have hi := hf i.val
  rw [e] at hi
  have hh := (Nat.modEq_zero_iff_dvd.mpr hi).trans (Nat.modEq_zero_iff_dvd.mpr (hf j.val)).symm
  have ha := Nat.ModEq.add_left_cancel (.refl _) hh
  have hb := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr (hr _)) ha
  exact hij (Fin.ext (hb.eq_of_lt_of_lt i.isLt j.isLt))

lemma pencil (P Q N : ℕ) (hp' : Fintype.card I ≤ P)
    (hq : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (x r : Vec I) (hr : ∀ i, 0 < r i ∧ r i ≤ P) :
    ∃ t : ℕ, N < t ∧ ∀ p : ℕ, p.Prime → P < p → ∀ i j,
      p ∣ x i + r i * Q * t → p ∣ x j + r j * Q * t →
        x i * r j = x j * r i := by
  classical
  let B := (univ : Finset (I × I)).sup fun ij => x ij.1 * r ij.2
  let T := (primes B).filter fun p => P < p
  have hp : ∀ p ∈ T, Nat.Prime p := fun _ h => (mem_primes.mp (mem_filter.mp h).1).2
  have h (p : ℕ) (hpt : p ∈ T) : ∃ u : ℕ, ∀ i, ¬ p ∣ x i + r i * Q * u := by
    have hlt := (mem_filter.mp hpt).2
    refine dodge p (hp p hpt) (hp'.trans_lt hlt) x (fun i => r i * Q) ?_
    intro i hi
    rcases (hp p hpt).dvd_mul.mp hi with h|h
    · exact hlt.not_ge ((Nat.le_of_dvd (hr i).1 h).trans (hr i).2)
    exact hlt.not_ge (hq p (hp p hpt) h)
  choose! u hu using h
  obtain ⟨t, ht⟩ := prime_crt T hp u (fun _ => 1)
  let m := ∏ p ∈ T, p
  have hm : 0 < m := prod_pos fun _ hp' => (hp _ hp').pos
  let L := m * (N+1)
  have hL : N < L := Nat.le_mul_of_pos_left _ hm
  refine ⟨t + L, by omega, ?_⟩
  intro p hpr hlt i j hi hj
  have hb : B < p := by
    by_contra! hle
    have hpt : p ∈ T := mem_filter.mpr ⟨mem_primes.mpr ⟨hle,hpr⟩,hlt⟩
    have e : t + L ≡ u p [MOD p] := by
      have h1 := ht p hpt
      rw [pow_one] at h1
      simpa using h1.add (Nat.modEq_zero_iff_dvd.mpr
        (show p ∣ L from dvd_mul_of_dvd_left (show p ∣ m from dvd_prod_of_mem (fun n => n) hpt) _))
    exact hu p hpt i (((e.mul_left (r i * Q)).add_left (x i)).dvd_iff dvd_rfl |>.mp hi)
  have hbound (u v : I) : x u * r v < p :=
    (le_sup (s := univ) (f := fun ij : I × I => x ij.1 * r ij.2) (mem_univ (u,v))).trans_lt hb
  have h1 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hi (r j))
  have h2 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hj (r i))
  have h3 := h1.trans h2.symm
  rw [add_mul, add_mul, show r i * Q * (t + L) * r j = r j * Q * (t + L) * r i by ring] at h3
  exact (Nat.ModEq.add_right_cancel (.refl _) h3).eq_of_lt_of_lt (hbound i j) (hbound j i)

end IntervalRays

/- ## A concurrent lift for all the periods -/

namespace IntervalRays
open Finset
variable {I J W : Type} [Fintype I] [Fintype J]

lemma translate (x y : Vec I) (hx : ∀ i, 0 < x i)
    (hc : ∀ p : ℕ, p.Prime → ∀ i j k, p^k ∣ x i → p^k ∣ x j → y i ≡ y j [MOD p^k]) :
    ∃ t : ℕ, ∀ i, x i ∣ t + y i := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨0, isEmptyElim⟩
  | inr h =>
    let R := primes (univ.sup x)
    have he (p : ℕ) : ∃ i : I, ∀ j : I, padicValNat p (x j) ≤ padicValNat p (x i) := by
      obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset I) (fun j => padicValNat p (x j))
        univ_nonempty
      exact ⟨i, fun j => hi j (mem_univ _)⟩
    choose m hm using he
    let e (p : ℕ) := padicValNat p (x (m p))
    let r (p : ℕ) := p ^ e p * y (m p) - y (m p)
    obtain ⟨t, ht⟩ := prime_crt R (fun p hp => (mem_primes.mp hp).2) r e
    refine ⟨t, fun i => (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_⟩
    intro p k hp hd
    by_cases hk : k = 0
    · simp [hk]
    have : Fact p.Prime := ⟨hp⟩
    have hpr : p ∈ R := mem_primes.mpr
      ⟨(Nat.le_of_dvd (hx i) ((dvd_pow_self _ hk).trans hd)).trans (le_sup (f := x) (mem_univ i)), hp⟩
    have hke : k ≤ e p := ((padicValNat_dvd_iff k _ |>.mp hd).resolve_left (hx i).ne').trans (hm p i)
    have hv := hc p hp i (m p) k hd ((pow_dvd_pow _ hke).trans pow_padicValNat_dvd)
    have hb : y (m p) ≤ p ^ e p * y (m p) := Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    have hs := ((ht p hpr).of_dvd (pow_dvd_pow _ hke)).add hv
    unfold r at hs
    rw [Nat.sub_add_cancel hb] at hs
    exact (hs.dvd_iff dvd_rfl).mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hke) _)

def rowSum (A : W → Vec J) (u : W) := ∑ j, A u j

def linked (A : W → Vec J) (a b : I → W) (C : ℕ) : Prop :=
  ∀ i j, (∀ l, rowSum A (a j) * A (a i) l = rowSum A (a i) * A (a j) l) →
  ∃ u ∈ Iic C, ∃ v ∈ Iic C, ∀ l, A (b i) l + u * A (a i) l = A (b j) l + v * A (a j) l

instance (A : W → Vec J) (a b : I → W) (C : ℕ) : Decidable (linked A a b C) := by
  unfold linked
  infer_instance

omit [Fintype I] in
lemma linked_specialize {A : W → Vec J} {a b : I → W} {C : ℕ} (h : linked A a b C)
    (i j : I) (he : ∀ l, rowSum A (a j) * A (a i) l = rowSum A (a i) * A (a j) l)
    (w : Vec J) (n : ℕ) (hi : n ∣ lin (A (a i)) w) (hj : n ∣ lin (A (a j)) w) :
    lin (A (b i)) w ≡ lin (A (b j)) w [MOD n] := by
  obtain ⟨u, _, v, _, hu⟩ := h i j he
  have hs : lin (A (b i)) w + u * lin (A (a i)) w = lin (A (b j)) w + v * lin (A (a j)) w := by
    simp only [lin, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul, hu]
  have hz := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hi u)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hj v)).symm
  exact hz.add_right_cancel (by rw [hs])

def threshold (A : W → Vec J) (a : I → W) :=
  Fintype.card I + univ.sup fun i => rowSum A (a i)

omit [Fintype I] in
lemma common_ratio (A : W → Vec J) (a : I → W) (r : Vec I)
    (i j : I) (hri : 0 < r i)
    (he : ∀ l, r j * A (a i) l = r i * A (a j) l) (l : J) :
    rowSum A (a j) * A (a i) l = rowSum A (a i) * A (a j) l := by
  apply Nat.eq_of_mul_eq_mul_left hri
  have hs : r j * rowSum A (a i) = r i * rowSum A (a j) := by
    simp only [rowSum, mul_sum, he]
  rw [← mul_assoc, ← hs, mul_assoc, mul_left_comm (r j), he, mul_left_comm]

lemma longer_test [DecidableEq J] (A : W → Vec J) (a b : I → W) (H P : ℕ)
    (ha : ∀ i, 0 < rowSum A (a i))
    (ht : residueTest A a b (threshold A a) H) : residueTest A a b P H := by
  intro p hp
  by_cases hle : p ≤ threshold A a
  · exact ht p (mem_primes.mpr ⟨hle, (mem_primes.mp hp).2⟩)
  let z : Vec J := fun _ => 1
  refine ⟨z, mem_box.mpr fun j => Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ (mem_primes.mp hp).2.ne_zero), fun i => ⟨0, mem_Iic.mpr (Nat.zero_le _), ?_, by simp⟩⟩
  simp only [lin, z, mul_one, zero_add, pow_one]
  exact fun h => hle ((Nat.le_of_dvd (ha i) h).trans
    ((le_sup (f := fun i => rowSum A (a i)) (mem_univ i)).trans (Nat.le_add_left _ _)))

omit [Fintype I] [Fintype J] in
lemma large_positive (F : Vec J → ℝ)
    (hf : ∀ x y : Vec J, ∀ k : ℕ, F (x + k • y) = F x + k * F y)
    (x y : Vec J) (hy : 0 < F y) :
    ∃ N : ℕ, ∀ k : ℕ, N < k → 0 < F (x + k • y) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (-F x / F y)
  refine ⟨N, fun k hk => ?_⟩
  rw [hf]
  have := (div_lt_iff₀ hy).mp (hN.trans (by exact_mod_cast hk : (N:ℝ) < (k:ℝ)))
  linarith

lemma lift [DecidableEq J] (A : W → Vec J) (a b : I → W) (C H : ℕ)
    (ha : ∀ i, 0 < rowSum A (a i))
    (hl : linked A a b C) (ht : residueTest A a b (threshold A a) H) :
    ∀ F : Vec J → ℝ, (∀ x y : Vec J, ∀ k : ℕ, F (x + k • y) = F x + k * F y) →
    (∃ v : Vec J, 0 < F v) →
    ∃ (w : Vec J) (t : ℕ), (∀ j, 0 < w j) ∧ 0 < F w ∧
      ∀ i, lin (A (a i)) w ∣ t + lin (A (b i)) w := by
  classical
  rintro F hF ⟨v,hv⟩
  obtain ⟨M,hM⟩ := large_positive F hF (fun _ => 1) v hv
  let g : Vec J := (fun _ => 1) + (M+1) • v
  have hg : 0 < F g := hM _ (Nat.lt_succ_self _)
  have hg' (j : J) : 0 < g j := by simp [g]
  let r (i : I) := lin (A (a i)) g
  let P := Fintype.card I + univ.sup r
  obtain ⟨x, Q, hQ, hq, hx⟩ := combine A a b P H (longer_test A a b H P ha ht)
  let U (ij : I × I) (j : J) := r ij.2 * A (a ij.1) j
  let V (ij : I × I) (j : J) := r ij.1 * A (a ij.2) j
  obtain ⟨z, hz, hsep⟩ := generic U V x hQ univ
  let f (i : I) := lin (A (a i)) z
  have hr (i : I) : 0 < r i ∧ r i ≤ P :=
    ⟨(ha i).trans_le (sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (hg' j)),
      (le_sup (f := r) (mem_univ i)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨N,hN⟩ := large_positive F hF z g hg
  obtain ⟨s, hs, he⟩ := pencil P Q N (Nat.le_add_right _ _) hq f r hr
  let w := z + (Q*s) • g
  have hwpos : 0 < F w := hN _ (hs.trans_le (Nat.le_mul_of_pos_left s hQ))
  have hs' : 0 < s := Nat.zero_lt_of_lt hs
  have hw (i : I) : lin (A (a i)) w = f i + r i * Q * s := by
    have h := lin_linear (A (a i)) z g 1 (Q*s)
    rw [one_smul, one_mul, mul_comm (Q * s), ← mul_assoc] at h
    exact h
  have hw' (j : J) : w j ≡ x j [MOD Q] :=
    Nat.ModEq.trans (by
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact Nat.add_mul_mod_self_left _ _ _) (hz j)
  have hpos (i : I) : 0 < lin (A (a i)) w := by
    rw [hw]
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos (hr i).1 hQ) hs')
  have aux (p : ℕ) (hp : p.Prime) (i j : I) (k : ℕ)
      (hi : p ^ k ∣ lin (A (a i)) w) (hj : p ^ k ∣ lin (A (a j)) w) :
      lin (A (b i)) w ≡ lin (A (b j)) w [MOD p ^ k] := by
    by_cases hk : k = 0
    · simp [hk, Nat.ModEq, Nat.mod_one]
    rcases le_or_gt p P with h|h
    · have hg := hx w hw' p (mem_primes.mpr ⟨h, hp⟩)
      exact (Nat.modEq_zero_iff_dvd.mpr (hg i k hi)).trans
        (Nat.modEq_zero_iff_dvd.mpr (hg j k hj)).symm
    have ei := (dvd_pow_self p hk).trans hi
    have ej := (dvd_pow_self p hk).trans hj
    rw [hw] at ei ej
    have eq := he p hp h i j ei ej
    have huv : lin (U (i,j)) z = lin (V (i,j)) z := by
      simp only [U, V, lin, mul_assoc, ← mul_sum]
      exact (Nat.mul_comm _ _).trans (eq.trans (Nat.mul_comm _ _))
    have hu := common_ratio A a r i j (hr i).1 fun l => hsep (i,j) huv l (mem_univ l)
    exact linked_specialize hl i j hu w _ hi hj
  obtain ⟨t, ht⟩ := translate (fun i => lin (A (a i)) w) (fun i => lin (A (b i)) w) hpos aux
  exact ⟨w, t, fun j => Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos hQ hs') (hg' j)),
    hwpos, ht⟩

end IntervalRays

/- ## Detecting equality and order on a positive span -/

namespace IntervalRays
open Finset

variable {W : Type} [Fintype W] [DecidableEq W]

instance (B : ℕ) (x v : Vec W) : Decidable (OrderCell B x v) := by
  unfold OrderCell
  infer_instance

def Same (B : ℕ) (x y : Vec W) := OrderCell B x y ∧ OrderCell B y x

def cols (s : Finset (Vec W)) (u : W) (v : s) := (v : Vec W) u

def blend (s : Finset (Vec W)) (w : Vec s) : Vec W := fun u => lin (cols s u) w

def centre (s : Finset (Vec W)) : Vec W := fun u => rowSum (cols s) u

omit [DecidableEq W] [Fintype W] in
lemma blend_eq (s : Finset (Vec W)) (w : Vec s) :
    blend s w = ∑ j : s, w j • (j : Vec W) := by
  ext u
  simp [blend, lin, cols, Finset.sum_apply, mul_comm]

omit [DecidableEq W] [Fintype W] in
lemma centre_eq (s : Finset (Vec W)) :
    centre s = blend s (fun _ => 1) := by
  ext u
  simp [centre, blend, lin, rowSum]

omit [DecidableEq W] [Fintype W] in
lemma Generates.blend {s : Finset (Vec W)} {x : Vec W} (h : Generates s x) :
    ∃ (t : ℕ) (w : Vec s), 0 < t ∧ t • x = blend s w := by
  obtain ⟨t,w,ht,e⟩ := h.weights
  exact ⟨t,w,ht,by rw [_root_.IntervalRays.blend_eq, e]⟩

omit [DecidableEq W] in
lemma blend_le {s : Finset (Vec W)} {a b : Vec W} {w : Vec s}
    (h : ∀ v ∈ s, lin a v ≤ lin b v) : lin a (blend s w) ≤ lin b (blend s w) := by
  rw [blend_eq, lin_sum, lin_sum]
  exact sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h _ v.2)

omit [DecidableEq W] in
lemma Generates.le {s : Finset (Vec W)} {x a b : Vec W}
    (h : Generates s x) (hle : ∀ v ∈ s, lin a v ≤ lin b v) : lin a x ≤ lin b x := by
  obtain ⟨t,w,ht,e⟩ := h.blend
  have hh := blend_le (w := w) hle
  rw [← e, lin_scale, lin_scale] at hh
  exact Nat.le_of_mul_le_mul_left hh ht

lemma same_blend {s : Finset (Vec W)} {B : ℕ} {x : Vec W}
    (hg : Generates s x) (hs : ∀ v ∈ s, OrderCell B x v)
    {w : Vec s} (hw : ∀ j, 0 < w j) : Same B x (blend s w) := by
  refine ⟨fun a ha b hb h => blend_le fun v hv => hs v hv a ha b hb h, ?_⟩
  intro a ha b hb h
  by_contra! hn
  have hle (v : Vec W) (hv : v ∈ s) := hs v hv b hb a ha hn.le
  have hx : ∃ v ∈ s, lin b v < lin a v := by
    by_contra! hno
    exact hn.not_ge (hg.le hno)
  obtain ⟨v,hv,e⟩ := hx
  rw [blend_eq, lin_sum, lin_sum] at h
  exact h.not_gt (sum_lt_sum (fun u _ => Nat.mul_le_mul_left _ (hle _ u.2))
    ⟨⟨v,hv⟩, mem_univ _, Nat.mul_lt_mul_of_pos_left e (hw _)⟩)

lemma same_centre {s : Finset (Vec W)} {B : ℕ} {x : Vec W}
    (hg : Generates s x) (hs : ∀ v ∈ s, OrderCell B x v) :
    Same B x (centre s) ∧ ∀ v ∈ s, OrderCell B (centre s) v := by
  have h : Same B x (centre s) := by
    rw [centre_eq]
    exact same_blend hg hs fun _ => one_pos
  exact ⟨h, fun v hv a ha b hb e => hs v hv a ha b hb (h.2 a ha b hb e)⟩

omit [Fintype W] [DecidableEq W] in
lemma centre_generates (s : Finset (Vec W)) : Generates s (centre s) := by
  refine ⟨1, one_pos, ?_⟩
  rw [one_smul, centre_eq, blend_eq]
  exact AddSubmonoid.sum_mem _ fun v _ => AddSubmonoid.nsmul_mem _
    (AddSubmonoid.subset_closure v.2) _

def pairRow (u : W) (c : ℕ) (v : W) (d : ℕ) : Vec W :=
  fun i => (if i = u then c else 0) + (if i = v then d else 0)

lemma pair_mem {u v : W} {c d B : ℕ} (h : c + d ≤ B) :
    pairRow u c v d ∈ box W B := by
  refine mem_box.mpr fun i => ?_
  unfold pairRow
  split_ifs <;> omega

lemma eval_pair (u v : W) (c d : ℕ) (x : Vec W) :
    lin (pairRow u c v d) x = c * x u + d * x v := by
  simp [lin, pairRow, add_mul, sum_add_distrib, ite_mul]

variable {B : ℕ} {x y : Vec W}

lemma OrderCell.pairs (h : OrderCell B x y)
    (u v w t : W) {c d e f : ℕ} (h₁ : c+d ≤ B) (h₂ : e+f ≤ B)
    (hl : c * x u + d * x v ≤ e * x w + f * x t) :
    c * y u + d * y v ≤ e * y w + f * y t := by
  simpa only [eval_pair] using h (pairRow u c v d) (pair_mem h₁)
    (pairRow w e t f) (pair_mem h₂) (by simpa only [eval_pair] using hl)

lemma OrderCell.link (h : OrderCell B x y)
    {u v w t : W} {d f : ℕ} (h₁ : 1+d ≤ B) (h₂ : 1+f ≤ B)
    (hl : x u + d * x v = x w + f * x t) :
    y u + d * y v = y w + f * y t := by
  have he : 1 * x u + d * x v = 1 * x w + f * x t := by simpa using hl
  simpa using le_antisymm (h.pairs u v w t h₁ h₂ he.le) (h.pairs w t u v h₂ h₁ he.ge)

lemma OrderCell.raw (h : OrderCell B x y) {u v : W} {c d : ℕ}
    (h₁ : c ≤ B) (h₂ : d ≤ B) (hl : c * x u ≤ d * x v) : c * y u ≤ d * y v := by
  simpa using h.pairs u u v v (show c+0 ≤ B by omega) (show d+0 ≤ B by omega) (by simpa using hl)

lemma OrderCell.steps (h : OrderCell B x y) (hB : 1 ≤ B) {u v : W}
    (hl : x u ≤ x v) : y u ≤ y v := by
  simpa using h.raw (u := u) (v := v) hB hB (by simpa using hl)

lemma OrderCell.lt (h : OrderCell B x y) (hB : 1 ≤ B) {u v : W}
    (hl : y u < y v) : x u < x v := by
  exact lt_of_not_ge fun he => hl.not_ge (h.steps hB he)

lemma OrderCell.pos (h : OrderCell B x y) (hB : 1 ≤ B) {u : W}
    (hl : 0 < y u) : 0 < x u := by
  apply Nat.pos_of_ne_zero
  intro e
  have := h.raw (u := u) (v := u) hB (Nat.zero_le B) (by simp [e])
  simp at this
  omega

end IntervalRays

/-
## A diagram for a Hall obstruction

The coordinates are the periods, their first hits, a common upper bound,
the starting point and the length, in that order. A symbolic diagram uses
the comparisons of its coordinates, not divisibility or matchings.
-/

namespace IntervalRays

open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Slot (I : Type) := I ⊕ I ⊕ Fin 3
def period (i : I) : Slot I := .inl i
def hit (i : I) : Slot I := .inr (.inl i)
def limit : Slot I := .inr (.inr 0)
def base : Slot I := .inr (.inr 1)
def len : Slot I := .inr (.inr 2)

abbrev Diagram (I : Type) := Vec (Slot I)

def site (x : Diagram I) (ij : I × ℕ) : ℕ := x (hit ij.1) + ij.2 * x (period ij.1)

def visits (n : ℕ) (x : Diagram I) :=
  (univ ×ˢ range n).filter fun ij => site x ij ≤ x base + x len

def crowd (n : ℕ) (x : Diagram I) := (visits n x).image (site x)

def Shape (n : ℕ) (x : Diagram I) : Prop :=
  (∀ i, 0 < x (period i) ∧ x (period i) ≤ x limit ∧ x base < x (hit i) ∧
    x (hit i) ≤ x base + x (period i) ∧ x len ≤ n * x (period i)) ∧
  (∀ i j, x (period i) = x (period j) → i = j) ∧ (crowd n x).card < Fintype.card I

instance (n : ℕ) (x : Diagram I) : Decidable (Shape n x) := by
  unfold Shape
  infer_instance

def radius (n : ℕ) := n + 2

omit [DecidableEq I] in
lemma Shape_nonempty {n : ℕ} {x : Diagram I} (hx : Shape n x) : Nonempty I :=
  Fintype.card_pos_iff.mp ((Nat.zero_le _).trans_lt hx.2.2)

lemma crowd_le {x y : Diagram I} {n : ℕ} (h : Same (radius n) x y) :
    (crowd n y).card ≤ (crowd n x).card := by
  classical
  have hv : visits n y ⊆ visits n x := by
    intro ij hij
    obtain ⟨hu,he⟩ := mem_filter.mp hij
    have hj := mem_range.mp (mem_product.mp hu).2
    refine mem_filter.mpr ⟨hu, ?_⟩
    simpa [site] using h.2.pairs (hit ij.1) (period ij.1) base len
      (show 1 + ij.2 ≤ radius n by unfold radius; omega)
      (show 1 + 1 ≤ radius n by unfold radius; omega) (by simpa [site] using he)
  have he (i j : I × ℕ) (hi : i ∈ visits n y) (hj : j ∈ visits n y)
      (e : site x i = site x j) : site y i = site y j := by
    have hi' := mem_range.mp (mem_product.mp (mem_filter.mp hi).1).2
    have hj' := mem_range.mp (mem_product.mp (mem_filter.mp hj).1).2
    exact h.1.link (u := hit i.1) (w := hit j.1) (v := period i.1) (t := period j.1)
      (d := i.2) (f := j.2) (by unfold radius; omega) (by unfold radius; omega) e
  have rep (t : ℕ) (ht : t ∈ (visits n y).image (site x)) :
      ∃ i ∈ visits n y, site x i = t := mem_image.mp ht
  have hx' := card_le_card (image_mono (f := site x) hv)
  cases isEmpty_or_nonempty I with
  | inl h =>
    have h0 : (visits n y) = ∅ := eq_empty_of_forall_notMem fun ij _ => isEmptyElim ij.1
    simp [crowd, h0]
  | inr hne =>
    choose! f hf hfe using rep
    apply le_trans _ hx'
    apply card_le_card_of_surjOn (fun t => site y (f t))
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hi' := mem_image_of_mem (site x) hi
    exact ⟨site x i, hi', he _ _ (hf _ hi') hi (hfe _ hi')⟩

lemma Shape.transfer {n : ℕ} {x y : Diagram I} (hx : Shape n x)
    (h : Same (radius n) x y) : Shape n y := by
  have hB : 1 ≤ radius n := by unfold radius; omega
  refine ⟨fun i => ?_, fun i j e => hx.2.1 i j (le_antisymm
    (h.2.steps hB e.le) (h.2.steps hB e.ge)), (crowd_le h).trans_lt hx.2.2⟩
  obtain ⟨hi, hb, hf, hs, hn⟩ := hx.1 i
  refine ⟨h.2.pos hB hi, h.1.steps hB hb, h.2.lt hB hf, ?_, ?_⟩
  · simpa using h.1.pairs (hit i) base base (period i)
      (show 1+0 ≤ radius n by omega) (show 1+1 ≤ radius n by unfold radius; omega)
      (by simpa using hs)
  · simpa using h.1.raw (u := len) (v := period i) hB
      (show n ≤ radius n by unfold radius; omega) (by simpa using hn)

lemma visit_index {a b s m : ℕ} (_ha : 0 < a) (_h₁ : s < b) (h₂ : b ≤ s + a)
    (hb : a ∣ b) (hm : s < m) (hd : a ∣ m) :
    ∃ k : ℕ, b + k * a = m := by
  have hle : b ≤ m := by
    by_contra! h
    have := Nat.le_of_dvd (show 0 < b - m by omega) (Nat.dvd_sub hb hd)
    omega
  obtain ⟨k,e⟩ := Nat.dvd_sub hd hb
  exact ⟨k, by rw [mul_comm]; omega⟩

lemma meet {a b c d s u v : ℕ} (ha : 0 < a) (hc : 0 < c)
    (h₁ : s < b) (h₂ : b ≤ s+a) (hb : a ∣ b)
    (h₃ : s < d) (h₄ : d ≤ s+c) (hd : c ∣ d)
    (hp : 0 < u) (he : u*a = v*c) :
    ∃ i < u, ∃ j < v, b + i*a = d + j*c := by
  obtain ⟨m,hm,hmm⟩ := Erdos709.exists_multiple_in_window (u*a) (u*a) s (Nat.mul_pos hp ha) le_rfl
  simp only [Erdos709.window, mem_Icc] at hm
  obtain ⟨i, hi⟩ := visit_index ha h₁ h₂ hb hm.1 ((Nat.dvd_mul_left _ _).trans hmm)
  have hm' := hmm
  rw [he] at hm'
  obtain ⟨j, hj⟩ := visit_index hc h₃ h₄ hd hm.1 ((Nat.dvd_mul_left _ _).trans hm')
  refine ⟨i, ?_, j, ?_, hi.trans hj.symm⟩
  · by_contra! h
    have := Nat.mul_le_mul_right a h
    omega
  · by_contra! h
    have := Nat.mul_le_mul_right c h
    omega

end IntervalRays

/-
## Closing the diagram under intersections of proportional periods

Independent periods need no extra equation. Whenever two proportional
periods appear, keep an intersection of their two progressions as a new
linear equation. A common period bounds its indices. The resulting refinement
can be charged to a previously untreated pair of periods.
-/

namespace IntervalRays
open Finset

def enlarge (d B : ℕ) := B + capacity d B + (capacity d B + 1)^d * capacity d B

def ceiling (d B : ℕ) : ℕ → ℕ
  | 0 => enlarge d B
  | n+1 => ceiling d (enlarge d B) n

lemma ceiling_ge (d B n : ℕ) : enlarge d B ≤ ceiling d B n := by
  induction n generalizing B with
  | zero => exact le_rfl
  | succ n ih =>
    rw [ceiling]
    apply le_trans _ (ih _)
    unfold enlarge
    omega

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

lemma OrderCell.weaken {B D : ℕ} {x y : Vec W} (h : OrderCell B x y)
    (hle : D ≤ B) : OrderCell D x y := fun a ha b hb =>
  h a (mem_box.mpr fun i => (mem_box.mp ha i).trans hle)
    b (mem_box.mpr fun i => (mem_box.mp hb i).trans hle)

lemma centre_bound {s : Finset (Vec W)} {C : ℕ} (h : s ⊆ box W C) (i : W) :
    centre s i ≤ (C+1) ^ Fintype.card W * C := by
  have hcard := card_le_card h
  simp only [box, Fintype.card_piFinset, Nat.card_Iic, prod_const, card_univ] at hcard
  unfold centre rowSum
  apply le_trans (sum_le_sum (fun j _ => mem_box.mp (h (j : s).2) i))
  simpa using Nat.mul_le_mul_right C hcard

omit [Fintype W] [DecidableEq W] in
lemma Generates.ratio {s : Finset (Vec W)} {x : Vec W} (h : Generates s x)
    (u v : W) (a b : ℕ) (he : ∀ j : s, a * cols s u j = b * cols s v j) :
    a * x u = b * x v := by
  obtain ⟨t,w,ht,e⟩ := h.blend
  have hsum : a * IntervalRays.blend s w u = b * IntervalRays.blend s w v := by
    simp only [IntervalRays.blend, lin, mul_sum, ← mul_assoc, he]
  rw [← e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm a,
    mul_left_comm b] at hsum
  exact Nat.eq_of_mul_eq_mul_left ht hsum

def relation (x : Diagram I) (i j : I) (B : ℕ) : Prop :=
  ∃ u < B, ∃ v < B, x (hit i) + u * x (period i) = x (hit j) + v * x (period j)

lemma close_pairs (n : ℕ) (x : Diagram I) (hx : Shape n x)
    (hd : ∀ i, x (period i) ∣ x (hit i))
    (T : Finset (I × I)) (B : ℕ) (hb : radius n ≤ B)
    (hT : ∀ i j, (i,j) ∉ T → relation x i j B) :
    let C := ceiling (Fintype.card (Slot I)) B T.card
    ∃ s ⊆ box (Slot I) C, Generates s x ∧ (∀ v ∈ s, OrderCell (radius n) x v) ∧
      linked (cols s) period hit C := by
  classical
  induction T using Finset.strongInductionOn generalizing B with
  | _ T ih =>
    let d := Fintype.card (Slot I)
    let C := ceiling d B T.card
    have hC : enlarge d B ≤ C := ceiling_ge d B T.card
    have hB : B ≤ enlarge d B := by unfold enlarge; omega
    obtain ⟨s,hs,hg,ho⟩ := bounded_rays x B
    have ho' : ∀ v ∈ s, OrderCell (radius n) x v := fun _ hv => (ho _ hv).weaken hb
    by_cases hl : linked (cols s) period hit C
    · refine ⟨s, fun v hv => mem_box.mpr (fun i => ?_), hg, ho', hl⟩
      have hc : capacity d B ≤ enlarge d B := by unfold enlarge; omega
      exact (mem_box.mp (hs hv) i).trans (hc.trans hC)
    unfold linked at hl
    push Not at hl
    obtain ⟨i,j,heq,hno⟩ := hl
    have hnew : (i,j) ∈ T := by
      by_contra hnot
      obtain ⟨u,hu,v,hv,e⟩ := hT i j hnot
      obtain ⟨l,hne⟩ := hno u (mem_Iic.mpr (hu.le.trans (hB.trans hC))) v
        (mem_Iic.mpr (hv.le.trans (hB.trans hC)))
      exact hne ((ho _ l.2).link (by omega) (by omega) e)
    have hx' := hx.transfer (same_centre hg ho').1
    let p := centre s (period j)
    let q := centre s (period i)
    have hp : 0 < p := (hx'.1 j).1
    have he := hg.ratio (period i) (period j) p q heq
    obtain ⟨ha,_,h₁,h₂,_⟩ := hx.1 i
    obtain ⟨hc,_,h₃,h₄,_⟩ := hx.1 j
    obtain ⟨u,hu,v,hv,e⟩ := meet ha hc h₁ h₂ (hd i) h₃ h₄ (hd j) hp he
    have hr : relation x i j (enlarge d B) := by
      have hp' : p ≤ enlarge d B := (centre_bound hs _).trans (Nat.le_add_left _ _)
      have hq' : q ≤ enlarge d B := (centre_bound hs _).trans (Nat.le_add_left _ _)
      exact ⟨u,hu.trans_le hp',v,hv.trans_le hq',e⟩
    have ht : ∀ i' j', (i',j') ∉ T.erase (i,j) → relation x i' j' (enlarge d B) := by
      intro i' j' hh
      by_cases he' : (i',j') = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
        exact hr
      obtain ⟨u,hu,v,hv,e⟩ := hT i' j' (fun h => hh (mem_erase.mpr ⟨he', h⟩))
      exact ⟨u,hu.trans_le hB,v,hv.trans_le hB,e⟩
    have eT : T.card = (T.erase (i,j)).card + 1 :=
      (card_erase_add_one hnew).symm
    dsimp only
    rw [eT, ceiling]
    exact ih (T.erase (i,j)) (erase_ssubset hnew) (enlarge d B) (hb.trans hB) ht

end IntervalRays

/-
## Rational evaluation by the ends of the rays

For each admissible diagram take the largest ratio of length to ambient
period bound on its generators. The convention 0/0 = 0 is harmless since
any generator with zero upper bound has zero length as well.
-/

namespace IntervalRays

open Finset
open scoped NNRat

variable {I : Type} [Fintype I] [DecidableEq I]

def cap (n m : ℕ) := ceiling (Fintype.card (Slot (Fin m))) (radius n) (m * m)

def passes (n C : ℕ) (s : Finset (Diagram I)) : Prop :=
  Shape n (centre s) ∧ (∀ v ∈ s, OrderCell (radius n) (centre s) v) ∧
  linked (cols s) period hit C ∧
  residueTest (cols s) period hit (threshold (cols s) period)
    (depth (Fintype.card I) (Fintype.card (Slot I)) C)

instance (n C : ℕ) (s : Finset (Diagram I)) : Decidable (passes n C s) := by
  unfold passes
  infer_instance

def pool (n m : ℕ) := (box (Slot (Fin m)) (cap n m)).powerset.filter (passes n (cap n m))

def ratio (v : Diagram I) : ℚ≥0 := v len / (v limit : ℚ≥0)

def best (n : ℕ) : ℚ≥0 :=
  (Iic n).sup fun m => (pool n m).sup fun s => s.sup ratio

lemma attain {m n : ℕ} {x : Diagram (Fin m)} (hx : Shape n x)
    (hd : ∀ i, x (period i) ∣ x (hit i)) :
    ∃ s ∈ pool n m, Generates s x ∧ (∀ v ∈ s, OrderCell (radius n) x v) := by
  obtain ⟨s,hs,hg,ho,hl⟩ := close_pairs n x hx hd univ (radius n) le_rfl (by simp)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at hs hl
  have hc : s ⊆ box (Slot (Fin m)) (cap n m) := hs
  obtain ⟨he,ho'⟩ := same_centre hg ho
  refine ⟨s, mem_filter.mpr ⟨mem_powerset.mpr hc, hx.transfer he, ho', hl, ?_⟩, hg, ho⟩
  obtain ⟨t,w,ht,e⟩ := hg.blend
  apply residueTest_of_lift _ _ _ _ _ (fun i j => mem_box.mp (hc j.2) i) w
  intro i
  change 0 < blend s w (period i) ∧ blend s w (period i) ∣ blend s w (hit i)
  rw [← e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact ⟨Nat.mul_pos ht (hx.1 i).1, Nat.mul_dvd_mul_left _ (hd i)⟩

omit [Fintype I] [DecidableEq I] in
lemma cast_ratio (v : Diagram I) :
    (ratio v : ℝ) = (v len : ℝ) / v limit := by
  rw [ratio, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]

lemma ray_le {n : ℕ} {x v : Diagram I} {c : ℝ}
    (hx : Shape n x) (ho : OrderCell (radius n) x v)
    (h : (ratio v : ℝ) ≤ c) : (v len : ℝ) ≤ c * v limit := by
  by_cases h0 : v limit = 0
  · obtain ⟨i⟩ := Shape_nonempty hx
    have hB : 1 ≤ radius n := by unfold radius; omega
    have hi := ho.steps hB (hx.1 i).2.1
    have hv : v len ≤ n * v (period i) := by
      simpa using ho.raw (u := len) (v := period i) hB
        (show n ≤ radius n by unfold radius; omega) (by simpa using (hx.1 i).2.2.2.2)
    have hz : v (period i) = 0 := by omega
    rw [hz, mul_zero] at hv
    simp [h0, Nat.eq_zero_of_le_zero hv]
  rw [cast_ratio] at h
  exact (div_le_iff₀ (by positivity : 0 < (v limit : ℝ))).mp h

omit [Fintype I] [DecidableEq I] in
lemma blend_le_real {s : Finset (Diagram I)} {c : ℝ}
    (h : ∀ v ∈ s, (v len : ℝ) ≤ c * v limit) (w : Vec s) :
    (blend s w len : ℝ) ≤ c * blend s w limit := by
  simp only [blend, lin, cols, Nat.cast_sum, Nat.cast_mul, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ j.2) (Nat.cast_nonneg _)

lemma upper {n m : ℕ} (hm : m ≤ n) (x : Diagram (Fin m)) (hx : Shape n x)
    (hd : ∀ i, x (period i) ∣ x (hit i)) :
    (x len : ℝ) ≤ (best n : ℝ) * x limit := by
  obtain ⟨s,hs,hg,ho⟩ := attain hx hd
  obtain ⟨t,w,ht,e⟩ := hg.blend
  have h (v : Diagram (Fin m)) (hv : v ∈ s) : (ratio v : ℝ) ≤ (best n : ℝ) :=
    NNRat.cast_mono (le_sup_of_le (mem_Iic.mpr hm) (le_sup_of_le hs (le_sup hv)))
  have h' := blend_le_real (s := s) (fun v hv => ray_le hx (ho v hv) (h v hv)) w
  rw [← e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_mul,
    mul_left_comm (best n : ℝ)] at h'
  exact le_of_mul_le_mul_left h' (by exact_mod_cast ht : (0:ℝ) < t)

lemma sup_cast_le {α : Type} {s : Finset α} {a : α → ℚ≥0} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u ∈ s, (a u : ℝ) ≤ c) : ((s.sup a : ℚ≥0) : ℝ) ≤ c := by
  rcases s.eq_empty_or_nonempty with e|hne
  · subst s
    simpa using hc
  obtain ⟨u,hu,e⟩ := exists_mem_eq_sup s hne a
  rw [e]
  exact h u hu

lemma realize {n C : ℕ} {s : Finset (Diagram I)} (hs : passes n C s)
    {v : Diagram I} (hv : v ∈ s) {c : ℝ} (hc : 0 ≤ c) (hl : c < (ratio v : ℝ)) :
    ∃ (x : Diagram I) (t : ℕ), Shape n x ∧ c * x limit < (x len : ℝ) ∧
    ∀ i, x (period i) ∣ t + x (hit i) := by
  obtain ⟨hx, ho, hlk, ht⟩ := hs
  let F (w : Vec s) := (blend s w len : ℝ) - c * blend s w limit
  have hF (x y : Vec s) (k : ℕ) : F (x + k • y) = F x + k * F y := by
    have e (u : Slot I) :
        blend s (x + k • y) u = blend s x u + k * blend s y u := by
      simp only [blend, lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    simp only [F,e, Nat.cast_add, Nat.cast_mul]
    ring
  have he : ∃ w : Vec s, 0 < F w := by
    let j : s := ⟨v,hv⟩
    let w (i : s) := if j = i then 1 else 0
    have ew : blend s w = v := by
      rw [blend_eq]
      simp [w, j, ite_smul]
    have hn : (0:ℝ) < (v limit : ℝ) := by
      by_contra! h
      have hzero : (v limit : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
      rw [cast_ratio, hzero, div_zero] at hl
      exact hl.not_ge hc
    rw [cast_ratio, lt_div_iff₀ hn] at hl
    exact ⟨w, by unfold F; rw [ew]; exact sub_pos.mpr hl⟩
  obtain ⟨w,t,hw,hf,he'⟩ := lift (cols s) period hit C _
    (fun i => (hx.1 i).1) hlk ht F hF he
  exact ⟨blend s w, t, hx.transfer (same_blend (centre_generates s) ho hw),
    sub_pos.mp hf, he'⟩

end IntervalRays

/-
## Hall obstructions and the closed endpoint

Double the periods, the first hits and the starting point and append one
extra integer to the doubled interval. All relevant multiples are even.
Thus a failed matching forces a strictly larger ratio in the formula.
-/

namespace IntervalRays
open Finset

lemma obstruct {A : Finset ℕ} {start L : ℕ} (ha : ∀ a ∈ A, 2 ≤ a)
    (h : ¬ Erdos709.HasDistinctMultiples A start L) :
    ∃ (m : ℕ) (_ : m ≤ A.card) (U : Finset ℕ) (a b : Fin m → ℕ), U.card < m ∧
      Function.Injective a ∧ (∀ i, 0 < a i ∧ a i ≤ A.sup id ∧
        start < b i ∧ b i ≤ start + a i ∧ a i ∣ b i) ∧
      ∀ i y, start < y → y ≤ start + L → a i ∣ y → y ∈ U := by
  classical
  let F (i : A) := (Erdos709.window start L).filter (fun y => i.val ∣ y)
  have hno : ¬ ∀ s : Finset A, s.card ≤ (s.biUnion F).card := by
    intro hall
    obtain ⟨f, hf, he⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
    apply h
    refine ⟨fun i => if hi : i ∈ A then f ⟨i,hi⟩ else 0, ?_, ?_⟩
    · intro i hi j hj e
      simp only [mem_coe] at hi hj
      simp only [dif_pos hi,dif_pos hj] at e
      exact congrArg Subtype.val (hf e)
    intro i hi
    simp only [dif_pos hi]
    exact mem_filter.mp (he ⟨i,hi⟩)
  push Not at hno
  obtain ⟨s, hs⟩ := hno
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let a (i : Fin s.card) := (e i).val.val
  have ha' (i : Fin s.card) : 0 < a i := lt_of_lt_of_le (by decide : 0 < 2) (ha _ (e i).val.2)
  have hex (i : Fin s.card) := Erdos709.exists_multiple_in_window (a i) (a i) start (ha' i) le_rfl
  choose b hb hd using hex
  refine ⟨s.card, (card_le_univ s).trans_eq (Fintype.card_coe A), s.biUnion F, a, b,
    hs, ?_, ?_, ?_⟩
  · exact fun i j h => e.injective (Subtype.ext (Subtype.ext h))
  · intro i
    have h₁ := mem_Icc.mp (hb i)
    exact ⟨ha' i, le_sup (f := id) (e i).val.2, h₁.1, h₁.2, hd i⟩
  intro i y hy hy' hdiv
  exact mem_biUnion.mpr ⟨(e i).val, (e i).2, mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,hy'⟩, hdiv⟩⟩

def doubled {I : Type} (a b : I → ℕ) (M s L : ℕ) : Diagram I :=
  Sum.elim (fun i => 2 * a i)
    (Sum.elim (fun i => 2 * b i) ![2*M,2*s,2*L+1])

lemma doubled_shape {n m M s L : ℕ} {U : Finset ℕ} (hm : m ≤ n)
    {a b : Fin m → ℕ} (hu : U.card < m) (hi : Function.Injective a)
    (hf : ∀ i, 0 < a i ∧ a i ≤ M ∧ s < b i ∧ b i ≤ s + a i ∧ a i ∣ b i)
    (hU : ∀ i y, s < y → y ≤ s + L → a i ∣ y → y ∈ U) :
    Shape n (doubled a b M s L) := by
  let x := doubled a b M s L
  refine ⟨fun i => ?_, fun i j e => hi (Nat.mul_left_cancel (by decide : 0 < 2) e), ?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf i
    have hlen : L < n * a i := by
      by_contra! h
      let f (t : ℕ) := b i + t * a i
      have hmap : Set.MapsTo f ↑(range n) ↑U := by
        intro t ht
        have ht' := Nat.mul_le_mul_right (a i) (mem_range.mp ht)
        rw [Nat.succ_mul] at ht'
        exact hU i _ (by unfold f; omega) (by unfold f; omega)
          (dvd_add h₅ (Nat.dvd_mul_left _ _))
      have hinj : Set.InjOn f ↑(range n) :=
        fun _ _ _ _ e => Nat.mul_right_cancel h₁ (Nat.add_left_cancel e)
      have := card_le_card_of_injOn _ hmap hinj
      rw [card_range] at this
      omega
    change 0 < 2*a i ∧ 2*a i ≤ 2*M ∧ 2*s < 2*b i ∧ 2*b i ≤ 2*s + 2*a i ∧
      2*L+1 ≤ n*(2*a i)
    rw [mul_left_comm n]
    omega
  have hsub : crowd n x ⊆ U.image (2 * ·) := by
    intro y hy
    obtain ⟨⟨i,j⟩, h, rfl⟩ := mem_image.mp hy
    have hle := (mem_filter.mp h).2
    change 2*b i + j*(2*a i) ≤ 2*s + (2*L+1) at hle
    rw [mul_left_comm j] at hle
    obtain ⟨_,_,h₁,_,h₂⟩ := hf i
    refine mem_image.mpr ⟨b i+j*a i, hU i _ (by omega) (by omega)
      (dvd_add h₂ (Nat.dvd_mul_left _ _)), ?_⟩
    change 2*(b i+j*a i) = 2*b i + j*(2*a i)
    ring
  rw [Fintype.card_fin]
  exact ((card_le_card hsub).trans card_image_le).trans_lt hu

theorem best_works (n : ℕ) : Erdos709.IsAdmissible n (best n : ℝ) := by
  intro A hA ha start L hL
  by_contra h
  obtain ⟨m,hm,U,a,b,hu,hi,hf,hU⟩ := obstruct ha h
  rw [hA] at hm
  have hx := doubled_shape hm hu hi hf hU
  have h := upper hm _ hx (fun i => Nat.mul_dvd_mul_left 2 (hf i).2.2.2.2)
  change ((2*L+1 : ℕ) : ℝ) ≤ (best n : ℝ) * ((2*A.sup id : ℕ) : ℝ) at h
  push_cast at h
  linarith

end IntervalRays

/-
## A lift cannot admit a matching

To reach the prescribed cardinality, dilate all periods by n+2 and use
the missing number of smaller periods as padding.
-/

namespace IntervalRays
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
lemma Shape.limit_pos {n : ℕ} {x : Diagram I} (hx : Shape n x) : 0 < x limit := by
  obtain ⟨i⟩ := Shape_nonempty hx
  exact (hx.1 i).1.trans_le (hx.1 i).2.1

omit [DecidableEq I] in
lemma mapped {n : ℕ} {x : Diagram I} (hx : Shape n x)
    {t : ℕ} (hd : ∀ i, x (period i) ∣ t + x (hit i)) (i : I) (m : ℕ)
    (hm : t + x base < m) (hm' : m ≤ t + x base + x len)
    (hdiv : x (period i) ∣ m) : m ∈ (crowd n x).image (t + ·) := by
  obtain ⟨ha,_,h₁,h₂,h₃⟩ := hx.1 i
  obtain ⟨k,hk⟩ := visit_index ha (s := t + x base) (by omega) (by omega) (hd i) hm hdiv
  have hkn : k < n := by
    by_contra! h
    have := Nat.mul_le_mul_right (x (period i)) h
    omega
  refine mem_image.mpr ⟨site x (i,k), mem_image.mpr ⟨(i,k),
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr hkn⟩, ?_⟩, rfl⟩, ?_⟩
  · change x (hit i) + k * x (period i) ≤ x base + x len
    omega
  · change t + (x (hit i) + k * x (period i)) = m
    omega

omit [DecidableEq I] in
lemma no_matching {n : ℕ} {x : Diagram I} (hx : Shape n x)
    {t : ℕ} (hd : ∀ i, x (period i) ∣ t + x (hit i)) (q : ℕ) (hq : 0 < q)
    (A : Finset ℕ) (ha : ∀ i, q * x (period i) ∈ A) :
    ¬ Erdos709.HasDistinctMultiples A (q * (t + x base)) (q * x len) := by
  rintro ⟨f,hinj,hf⟩
  let a (i : I) := q * x (period i)
  let g (i : I) := f (a i) / q
  have hg (i : I) : q * g i = f (a i) :=
    Nat.mul_div_cancel' ((Nat.dvd_mul_right q (x (period i))).trans (hf _ (ha i)).2)
  have hin : Function.Injective g := by
    intro i j he
    have hf' := hinj (ha i) (ha j) ((hg i).symm.trans ((congrArg (q * ·) he).trans (hg j)))
    exact hx.2.1 i j (Nat.mul_left_cancel hq hf')
  have hsub : univ.image g ⊆ (crowd n x).image (t + ·) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨hmem,hdiv⟩ := hf (a i) (ha i)
    rw [← hg] at hmem hdiv
    obtain ⟨hl,hu⟩ := mem_Icc.mp hmem
    refine mapped hx hd i (g i) (Nat.lt_of_mul_lt_mul_left hl) ?_
      (Nat.dvd_of_mul_dvd_mul_left hq hdiv)
    exact Nat.le_of_mul_le_mul_left (by rw [mul_add]; exact hu) hq
  have h := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ hin, card_univ] at h
  exact hx.2.2.not_ge h

omit [DecidableEq I] in
lemma padding {n : ℕ} (hm : Fintype.card I ≤ n) {x : Diagram I}
    (hx : Shape n x) {t : ℕ} (hd : ∀ i, x (period i) ∣ t + x (hit i))
    {c : ℝ} (hc : 0 ≤ c) (hl : c * x limit ≤ (x len : ℝ)) :
    ¬ Erdos709.IsAdmissible n c := by
  let q := n+2
  have hq : 0 < q := by omega
  let a (i : I) := q * x (period i)
  have hq' (i : I) : q ≤ a i := Nat.le_mul_of_pos_right _ (hx.1 i).1
  have hin : Function.Injective a :=
    fun i j he => hx.2.1 i j (Nat.mul_left_cancel hq he)
  let B := Icc 2 (n - Fintype.card I + 1)
  have hB (z : ℕ) (hz : z ∈ B) : 2 ≤ z ∧ z < q := by
    have := mem_Icc.mp hz
    omega
  let A := univ.image a ∪ B
  have hA : A.card = n := by
    have hdj : Disjoint (univ.image a) B := by
      refine disjoint_left.mpr fun y hy hy' => ?_
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact (hB _ hy').2.not_ge (hq' i)
    unfold A
    rw [card_union_of_disjoint hdj, card_image_of_injective _ hin,
      card_univ]
    unfold B
    rw [Nat.card_Icc]
    omega
  have bounds (z : ℕ) (hz : z ∈ A) : 2 ≤ z ∧ z ≤ q * x limit := by
    rcases mem_union.mp hz with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨le_trans (by omega : 2 ≤ q) (hq' i), Nat.mul_le_mul_left _ (hx.1 i).2.1⟩
    exact ⟨(hB _ h).1, (hB _ h).2.le.trans (Nat.le_mul_of_pos_right _ hx.limit_pos)⟩
  have hub : A.sup id ≤ q * x limit := Finset.sup_le fun z hz => (bounds z hz).2
  intro h
  refine no_matching hx hd q hq A (fun i => mem_union_left _ (mem_image_of_mem a (mem_univ i)))
    (h A hA (fun z hz => (bounds z hz).1) _ _ ?_)
  calc
    _ ≤ c * ((q * x limit : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hub) hc
    _ = q * (c * x limit) := by push_cast; ring
    _ ≤ _ := by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)

lemma admissible_nonneg {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : Erdos709.IsAdmissible n c) :
    0 ≤ c := by
  by_contra! h
  let A := Icc 2 (n + 1)
  have hA : A.card = n := by unfold A; rw [Nat.card_Icc]; omega
  obtain ⟨f,_,hf⟩ := hc A hA (fun _ ha => (mem_Icc.mp ha).1) 0 0
    (by simp only [Nat.cast_zero]; exact mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg _))
  have := mem_Icc.mp (hf 2 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).1
  omega

lemma necessary {n : ℕ} (hn : 0 < n) {c : ℝ} (h : Erdos709.IsAdmissible n c) :
    (best n : ℝ) ≤ c := by
  have hc := admissible_nonneg hn h
  refine sup_cast_le hc fun m hm => sup_cast_le hc fun s hs => sup_cast_le hc fun v hv => ?_
  by_contra! e
  obtain ⟨x,t,hx,hl,hd⟩ := realize (mem_filter.mp hs).2 hv hc e
  exact padding (by simpa using mem_Iic.mp hm) hx hd hc hl.le h

theorem exact_multiplier {n : ℕ} (hn : 0 < n) :
    Erdos709.f n = (best n : ℝ) := by
  unfold Erdos709.f
  exact IsLeast.csInf_eq ⟨best_works n, fun _ h => necessary hn h⟩

theorem endpoint {n : ℕ} (hn : 0 < n) (c : ℝ) :
    Erdos709.IsAdmissible n c ↔ Erdos709.f n ≤ c := by
  rw [exact_multiplier hn]
  refine ⟨necessary hn, fun hc A ha hA s L hL => best_works n A ha hA s L ?_⟩
  exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans hL

end IntervalRays

/-
## Uniform multiplicative energy with one short factor

No bound on the sizes of the elements of D will be needed. Glue two
equalities at one common period and telescope it out. The new factors
are at most squared, and divisor counts at the new scale control the
fibres. Iteration makes the loss in the exponent of the cardinality
as small as desired.
-/

namespace IntervalEnergy
open Finset
variable {α β : Type} {D : Finset ℕ} {k : ℕ}

lemma cs (s : Finset α) (f : α → ℕ) : (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℕ)) f

def pairs [DecidableEq β] (s : Finset α) (f : α → β) :=
  (s ×ˢ s).filter fun z => f z.1 = f z.2

lemma second [DecidableEq β] (s : Finset α) (f : α → β) (t : Finset β)
    (ht : Set.MapsTo f ↑s ↑t) :
    ∑ i ∈ t, (s.filter fun x => f x = i).card ^ 2 = (pairs s f).card := by
  have h : Set.MapsTo (fun z : α × α => f z.1) ↑(pairs s f) ↑t :=
    fun _ he => ht (mem_product.mp (mem_filter.mp he).1).1
  rw [card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun i _ => ?_
  rw [sq, ← card_product]
  congr 1
  ext z
  simp only [pairs, mem_filter, mem_product]
  grind

lemma collisions [DecidableEq β] (s : Finset α) (f : α → β) (t : Finset β)
    (ht : Set.MapsTo f ↑s ↑t) : s.card^2 ≤ t.card * (pairs s f).card := by
  rw [card_eq_sum_card_fiberwise ht, ← second s f t ht]
  exact cs _ _

abbrev Step := ℕ × ℕ
abbrev Event := Step × Step
def steps (D : Finset ℕ) (k : ℕ) := D ×ˢ Icc 1 k
def value (e : Step) := e.1 * e.2
def events (D : Finset ℕ) (k : ℕ) := pairs (steps D k) value
def energy (D : Finset ℕ) (k : ℕ) := (events D k).card
def good (D : Finset ℕ) := ∀ d ∈ D, 0 < d

lemma mem_steps {e : Step} : e ∈ steps D k ↔ e.1 ∈ D ∧ 0 < e.2 ∧ e.2 ≤ k := by
  simp only [steps, mem_product, mem_Icc]
  rfl

lemma mem_event {p : Event} :
    p ∈ events D k ↔ p.1 ∈ steps D k ∧ p.2 ∈ steps D k ∧ value p.1 = value p.2 := by
  simp only [events, pairs, mem_filter, mem_product, and_assoc]

lemma crude (hd : good D) (k : ℕ) : energy D k ≤ D.card^2 * k := by
  let F (e : Event) := ((e.1.1,e.2.1),e.1.2)
  have hm : Set.MapsTo F ↑(events D k) ↑((D ×ˢ D) ×ˢ Icc 1 k) := by
    intro e he
    obtain ⟨ha,hb,_⟩ := mem_event.mp he
    exact mem_product.mpr ⟨mem_product.mpr ⟨(mem_steps.mp ha).1,(mem_steps.mp hb).1⟩,
      (mem_product.mp ha).2⟩
  have hi : Set.InjOn F ↑(events D k) := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ he ⟨⟨a',b'⟩,⟨c',d'⟩⟩ he' h
    change ((a,c),b) = ((a',c'),b') at h
    obtain ⟨hac,rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hac
    have hp : 0 < c := hd _ (mem_steps.mp (mem_event.mp he).2.1).1
    have hh : c * d = c * d' := (mem_event.mp he).2.2.symm.trans (mem_event.mp he').2.2
    rw [Nat.mul_left_cancel hp hh]
  simpa [energy, card_product, sq, Nat.card_Icc] using card_le_card_of_injOn F hm hi

def root (e : Event) := e.1.1
abbrev Walk := Event × Event
def stitch (p : Walk) : Event :=
  ((p.1.2.1, p.1.2.2 * p.2.1.2), (p.2.2.1, p.2.2.2 * p.1.1.2))

lemma stitch_ok {p : Walk} (h : p ∈ pairs (events D k) root) :
    stitch p ∈ events D (k^2) := by
  obtain ⟨h,e⟩ := mem_filter.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp h
  obtain ⟨h₁,h₂,e₁⟩ := mem_event.mp hu
  obtain ⟨h₃,h₄,e₂⟩ := mem_event.mp hv
  have aux (a b : Step) (ha : a ∈ steps D k) (hb : b ∈ steps D k) :
      (a.1, a.2*b.2) ∈ steps D (k^2) := by
    obtain ⟨h1,h2,h3⟩ := mem_steps.mp ha
    obtain ⟨_,h4,h5⟩ := mem_steps.mp hb
    exact mem_steps.mpr ⟨h1,Nat.mul_pos h2 h4,(Nat.mul_le_mul h3 h5).trans_eq (sq _).symm⟩
  refine mem_event.mpr ⟨aux _ _ h₂ h₃, aux _ _ h₄ h₁, ?_⟩
  unfold root at e
  simp only [value, stitch, ← mul_assoc] at e₁ e₂ ⊢
  rw [← e₁, ← e₂, e]
  ring

def tags (p : Walk) := (p.1.2.2, p.2.2.2)

lemma recover {p q : Walk} (hp : p ∈ pairs (events D k) root)
    (hq : q ∈ pairs (events D k) root) (he : stitch p = stitch q) (ht : tags p = tags q) :
    p = q := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  obtain ⟨a,b⟩ := Prod.mk.inj h₁
  obtain ⟨c,d⟩ := Prod.mk.inj h₂
  obtain ⟨e,f⟩ := Prod.mk.inj ht
  have hp₁ := mem_event.mp (mem_product.mp (mem_filter.mp hp).1).1
  have hp₂ := mem_event.mp (mem_product.mp (mem_filter.mp hp).1).2
  have hq₁ := mem_event.mp (mem_product.mp (mem_filter.mp hq).1).1
  have hq₂ := mem_event.mp (mem_product.mp (mem_filter.mp hq).1).2
  have hu : p.2.1.2 = q.2.1.2 := by
    rw [← e] at b
    exact Nat.mul_left_cancel (mem_steps.mp hp₁.2.1).2.1 b
  have hv : p.1.1.2 = q.1.1.2 := by
    rw [← f] at d
    exact Nat.mul_left_cancel (mem_steps.mp hp₂.2.1).2.1 d
  have hsec : p.1.2 = q.1.2 := Prod.ext a e
  have hsec' : p.2.2 = q.2.2 := Prod.ext c f
  have hfirst (x y : Event) (hx : x ∈ events D k) (hy : y ∈ events D k)
      (hz : x.1.2 = y.1.2) (hr : x.2 = y.2) : x = y := by
    have h : value x.1 = value y.1 := by rw [(mem_event.mp hx).2.2, (mem_event.mp hy).2.2, hr]
    unfold value at h
    rw [← hz] at h
    exact Prod.ext (Prod.ext (Nat.mul_right_cancel (mem_steps.mp (mem_event.mp hx).1).2.1 h) hz) hr
  exact Prod.ext (hfirst _ _ (mem_event.mpr hp₁) (mem_event.mpr hq₁) hv hsec)
    (hfirst _ _ (mem_event.mpr hp₂) (mem_event.mpr hq₂) hu hsec')

lemma square_step (D : Finset ℕ) (k : ℕ) {T : ℕ}
    (hT : ∀ n, 0 < n → n ≤ k^2 → n.divisors.card ≤ T) :
    energy D k ^ 2 ≤ D.card * (energy D (k^2) * T^2) := by
  have hm : Set.MapsTo root ↑(events D k) ↑D :=
    fun _ h => (mem_steps.mp (mem_event.mp h).1).1
  refine (collisions _ _ _ hm).trans (Nat.mul_le_mul_left _ ?_)
  let S := pairs (events D k) root
  have hs : Set.MapsTo stitch ↑S ↑(events D (k^2)) := fun _ h => stitch_ok h
  rw [card_eq_sum_card_fiberwise hs]
  apply le_trans _ (sum_const_nat (s := events D (k^2)) (f := fun _ => T^2) (fun _ _ => rfl)).le
  refine sum_le_sum fun e he => ?_
  let R := S.filter fun p => stitch p = e
  have h₁ := (mem_steps.mp (mem_event.mp he).1).2
  have h₂ := (mem_steps.mp (mem_event.mp he).2.1).2
  have ht : Set.MapsTo tags ↑R ↑(e.1.2.divisors ×ˢ e.2.2.divisors) := by
    intro p hp
    have h := (mem_filter.mp hp).2
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,h₁.1.ne'⟩,Nat.mem_divisors.mpr ⟨?_,h₂.1.ne'⟩⟩
    · rw [← h]; exact Nat.dvd_mul_right _ _
    · rw [← h]; exact Nat.dvd_mul_right _ _
  have hi : Set.InjOn tags ↑R := by
    intro p hp q hq e
    exact recover (mem_filter.mp hp).1 (mem_filter.mp hq).1
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
  apply (card_le_card_of_injOn _ ht hi).trans
  rw [card_product, sq]
  exact Nat.mul_le_mul (hT _ h₁.1 h₁.2) (hT _ h₂.1 h₂.2)

end IntervalEnergy

/- ## Subpolynomial energy loss -/

namespace IntervalEnergy

open Filter Finset Real
open scoped Topology

-- Pointwise divisor estimate by @Genbox from the solution of a leaf of problem 711.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos711.erdos_711.parts.i.R2.H2.R1.H1.lean#L10-L77 (via LTS Wiki)
private theorem pointwise (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 0 < y →
      (y.divisors.card : ℝ) ≤ C*(y:ℝ)^ε := by
  have grow : Tendsto (fun p : ℕ => (p:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp (grow.eventually_ge_atTop (2:ℝ))
  let b := (2:ℝ)^ε-1
  have bp : 0 < b := by
    dsimp [b]
    have h := rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) he
    simpa using h
  let C := 1+b⁻¹
  have C1 : 1 ≤ C := le_add_of_nonneg_right (inv_nonneg.mpr bp.le)
  have Cb : 1 ≤ C*b := by
    dsimp [C]
    rw [add_mul,one_mul,inv_mul_cancel₀ bp.ne']
    linarith
  refine ⟨C^K,pow_pos (zero_lt_one.trans_le C1) _,?_⟩
  intro y hy
  let P := y.primeFactors
  let W (p : ℕ) := (p:ℝ)^ε
  let u (p : ℕ) : ℝ := if p<K then C else 1
  have hb (p : ℕ) (hp : p ∈ P) : (2:ℝ)^ε ≤ W p :=
    rpow_le_rpow (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) he.le
  have term (p : ℕ) (hp : p ∈ P) :
      (y.factorization p : ℝ)+1 ≤ u p*(W p)^y.factorization p := by
    have Wp : 0 ≤ W p := by dsimp [W]; positivity
    have hbig := hb p hp
    have bern := one_add_mul_sub_le_pow (show -1 ≤ W p by linarith) (y.factorization p)
    have ep : (0:ℝ) ≤ y.factorization p := by positivity
    by_cases small : p<K
    · rw [show u p = C by simp [u,small]]
      have hh : 1 ≤ C*(W p-1) := Cb.trans (mul_le_mul_of_nonneg_left
        (show b ≤ W p-1 by dsimp [b]; linarith) (zero_le_one.trans C1))
      have eHH := mul_le_mul_of_nonneg_left hh ep
      have eBern := mul_le_mul_of_nonneg_left bern (zero_le_one.trans C1)
      nlinarith only [C1,eHH,eBern]
    · simp only [u, if_neg small, one_mul]
      have ht : 2 ≤ W p := hK p (le_of_not_gt small)
      nlinarith only [bern,mul_nonneg ep (show 0 ≤ W p-2 by linarith)]
  have uj : ∏ p ∈ P, u p ≤ C^K := by
    let small := P.filter (fun p => p<K)
    have hh : small ⊆ range K := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    have hc : small.card ≤ K := by simpa using card_le_card hh
    calc
      _ = ∏ _p ∈ small, C := by
        symm
        exact prod_filter (s := P) (fun p => p<K) (fun _ => C)
      _ = C^small.card := prod_const _
      _ ≤ C^K := pow_le_pow_right₀ C1 hc
  have wprod : (∏ p ∈ P, (W p)^y.factorization p) = (y:ℝ)^ε := by
    trans ∏ p ∈ P, ((p:ℝ)^y.factorization p)^ε
    · apply prod_congr rfl
      intro p _
      exact rpow_pow_comm (show (0:ℝ) ≤ p by positivity) _ _
    rw [finsetProd_rpow _ _ (fun _ _ => by positivity)]
    have eq : (∏ p ∈ P, (p:ℝ)^y.factorization p) = (y:ℝ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hy.ne').symm
    rw [eq]
  calc
    (y.divisors.card:ℝ) = ∏ p ∈ P, ((y.factorization p:ℝ)+1) := by
      rw [Nat.card_divisors hy.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ P, u p*(W p)^y.factorization p :=
      prod_le_prod (fun _ _ => by positivity) term
    _ = (∏ p ∈ P,u p)*(y:ℝ)^ε := by rw [prod_mul_distrib,wprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right uj (rpow_nonneg (by positivity) _)

lemma uniform (r : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℕ, 0 < v → v ≤ n^r →
      (v.divisors.card : ℝ) ≤ (n : ℝ)^δ := by
  let ε := δ / (2 * (r+1 : ℝ))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨C, hC, hc⟩ := pointwise ε he
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C, eventually_gt_atTop 0] with n hn hpos v hv hvr
  have hpow : (v:ℝ) ≤ (n:ℝ)^(r+1) := by
    exact_mod_cast hvr.trans (Nat.pow_le_pow_right hpos (Nat.le_succ _))
  have hp : ((n:ℝ)^(r+1))^ε = (n:ℝ)^(δ/2) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1
    unfold ε
    push_cast
    field_simp
  calc
    _ ≤ C * (v:ℝ)^ε := hc v hv
    _ ≤ C * ((n:ℝ)^(r+1))^ε := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hpow he.le) hC.le
    _ = C * (n:ℝ)^(δ/2) := by rw [hp]
    _ ≤ (n:ℝ)^(δ/2) * (n:ℝ)^(δ/2) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [← rpow_add (by positivity), add_halves]

lemma energy_iter (j r : ℕ) (δ : ℝ) (hδ : (1/2:ℝ)^j < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Finset ℕ, good D → D.card ≤ n →
      ∀ k : ℕ, k ≤ n^r → (energy D k : ℝ) ≤ D.card * (k:ℝ) * (n:ℝ)^δ := by
  induction j generalizing r δ with
  | zero =>
    rw [pow_zero] at hδ
    filter_upwards [eventually_gt_atTop 0] with n hn D hd hD k _
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (D.card:ℝ) ≤ (n:ℝ)^δ := (Nat.cast_le.mpr hD).trans
      (by simpa using rpow_le_rpow_of_exponent_le h1 hδ.le)
    calc
      _ ≤ (D.card:ℝ)^2 * k := by exact_mod_cast crude hd k
      _ = (D.card:ℝ) * k * D.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  | succ j ih =>
    have he : (1/2:ℝ)^j < 2*δ := by rw [pow_succ] at hδ; linarith
    obtain ⟨δ', h₁, h₂⟩ := exists_between he
    let η := (2*δ - δ')/2
    have hη : 0 < η := by unfold η; linarith
    filter_upwards [ih (r*2) δ' h₁, uniform (r*2) η hη, eventually_gt_atTop 0] with
      n hi hu hn D hd hD k hk
    let T := (Iic (k^2)).sup fun v => v.divisors.card
    have hk' : k^2 ≤ n^(r*2) := by rw [pow_mul]; exact Nat.pow_le_pow_left hk _
    have hT : (T:ℝ) ≤ (n:ℝ)^η := by
      obtain ⟨v,hv,e⟩ := exists_mem_eq_sup (Iic (k^2)) ⟨0, mem_Iic.mpr (Nat.zero_le _)⟩
        (fun v => v.divisors.card)
      unfold T
      rw [e]
      rcases Nat.eq_zero_or_pos v with rfl|h
      · simp
        positivity
      exact hu v h ((mem_Iic.mp hv).trans hk')
    have hc := square_step D k (T := T)
      (fun v _ h => le_sup (f := fun v => v.divisors.card) (mem_Iic.mpr h))
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      (energy D k : ℝ)^2 ≤ D.card * ((energy D (k^2) : ℝ) * (T:ℝ)^2) := by exact_mod_cast hc
      _ ≤ D.card * (D.card * (((k^2 : ℕ):ℝ)) * (n:ℝ)^δ' * ((n:ℝ)^η)^2) := by
        gcongr
        exact hi D hd hD _ hk'
      _ = ((D.card : ℝ) * k * (n:ℝ)^δ)^2 := by
        rw [Nat.cast_pow, ← rpow_mul_natCast (by positivity : (0:ℝ) ≤ n), mul_assoc
          ((D.card:ℝ) * (k:ℝ)^2), ← rpow_add (by positivity : (0:ℝ) < n)]
        rw [show δ' + η * ((2:ℕ):ℝ) = δ * ((2:ℕ):ℝ) by unfold η; push_cast; ring,
          rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
        ring

lemma energy_bound (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Finset ℕ, good D → D.card ≤ n →
      ∀ k : ℕ, k ≤ n^r → (energy D k : ℝ) ≤ D.card * (k:ℝ) * (n:ℝ)^δ := by
  obtain ⟨j,hj⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).eventually (gt_mem_nhds hδ) |>.exists
  exact energy_iter j r δ hj

end IntervalEnergy

/- ## Upper estimate for the midpoint projection -/

namespace IntervalEnergy

open Finset
variable {U D : Finset ℕ} {k M s : ℕ}

def cross (U : Finset ℕ) (f g : ℕ → ℕ) :=
  (U ×ˢ U).filter fun z => f z.1 = g z.2

lemma sum_cross (U : Finset ℕ) (f g : ℕ → ℕ) (T : Finset ℕ) (hf : Set.MapsTo f ↑U ↑T) :
    (cross U f g).card =
      ∑ i ∈ T, (U.filter fun x => f x = i).card * (U.filter fun x => g x = i).card := by
  have h : Set.MapsTo (fun z : ℕ × ℕ => f z.1) ↑(cross U f g) ↑T :=
    fun _ he => hf (mem_product.mp (mem_filter.mp he).1).1
  rw [card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_product]
  congr 1
  ext z
  simp only [cross, mem_filter, mem_product]
  grind

lemma cross_le (U : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ a b, g a = g b → f a = f b) :
    (cross U f g).card ≤ (pairs U f).card := by
  let T := U.image f ∪ U.image g
  have hf : Set.MapsTo f ↑U ↑T := fun _ ha => mem_union_left _ (mem_image_of_mem f ha)
  have hg : Set.MapsTo g ↑U ↑T := fun _ ha => mem_union_right _ (mem_image_of_mem g ha)
  have hsub : pairs U g ⊆ pairs U f :=
    fun _ h' => mem_filter.mpr ⟨(mem_filter.mp h').1,h _ _ (mem_filter.mp h').2⟩
  have hb : 2*(cross U f g).card ≤ (pairs U f).card + (pairs U g).card := by
    rw [sum_cross U f g T hf, ← second U f T hf, ← second U g T hg,
      mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact two_mul_le_add_sq _ _
  have := card_le_card hsub
  omega

def upperPairs (U D : Finset ℕ) (x : ℕ) :=
  (U ×ˢ D).filter fun z => x < z.1 ∧ dmod z.2 x = dmod z.2 z.1
where
  dmod (d x : ℕ) := (2*x) % d

def shortSteps (D : Finset ℕ) (k : ℕ) (X : Finset ℕ) :=
  (steps D k).filter fun z => value z ∈ X

lemma shortSteps_le (D X : Finset ℕ) (k : ℕ) :
    (shortSteps D k X).card^2 ≤ X.card * energy D k := by
  have hm : Set.MapsTo value ↑(shortSteps D k X) ↑X := fun _ h => (mem_filter.mp h).2
  apply (collisions _ _ _ hm).trans
  apply Nat.mul_le_mul_left
  exact card_le_card (filter_subset_filter _ (product_subset_product (filter_subset _ _) (filter_subset _ _)))

def Block (D U : Finset ℕ) (s M k : ℕ) : Prop :=
  (∀ d ∈ D, 0 < d ∧ M ≤ 2*d ∧ d ≤ M) ∧
    (∀ x ∈ U, s < x ∧ x ≤ s+4*k*M)

lemma upperPairs_le (h : Block D U s M k) {x : ℕ} (hx : x ∈ U) :
    (upperPairs U D x).card^2 ≤ U.card * energy D (16*k) := by
  let X := U.image (fun y => 2*y-2*x)
  let F (z : ℕ × ℕ) := (z.2, (2*z.1-2*x)/z.2)
  have he (z : ℕ × ℕ) (hz : z ∈ upperPairs U D x) :
      z.2 ∈ D ∧ 0 < z.2 ∧ 0 < 2*z.1-2*x ∧ 2*z.1-2*x ≤ 16*k*z.2 ∧
      z.2*((2*z.1-2*x)/z.2) = 2*z.1-2*x := by
    obtain ⟨hu, hlt, hd⟩ := mem_filter.mp hz
    obtain ⟨hy,hz'⟩ := mem_product.mp hu
    obtain ⟨h1,h2,_⟩ := h.1 _ hz'
    have hd' : z.2 ∣ 2*z.1-2*x := (Nat.modEq_iff_dvd' (by omega : 2*x ≤ 2*z.1)).mp hd
    refine ⟨hz',h1,by omega,?_,Nat.mul_div_cancel' hd'⟩
    have hu' := (h.2 _ hy).2
    have hl := (h.2 _ hx).1
    have hh := Nat.mul_le_mul_left (4*k) h2
    rw [show 4*k*(2*z.2) = 8*k*z.2 by ring] at hh
    rw [show 16*k*z.2 = 2*(8*k*z.2) by ring]
    omega
  have hmap : Set.MapsTo F ↑(upperPairs U D x) ↑(shortSteps D (16*k) X) := by
    intro z hz
    obtain ⟨hd,hp,hl,hu,e⟩ := he z hz
    refine mem_filter.mpr ⟨mem_steps.mpr ⟨hd, ?_, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hl (by rw [← e]; exact Nat.dvd_mul_right _ _)) hp
    · apply Nat.le_of_mul_le_mul_left _ hp
      change z.2 * ((2*z.1-2*x)/z.2) ≤ z.2 * (16*k)
      rw [e, mul_comm z.2]
      exact hu
    · exact mem_image.mpr ⟨z.1,(mem_product.mp (mem_filter.mp hz).1).1,e.symm⟩
  have hinj : Set.InjOn F ↑(upperPairs U D x) := by
    intro u hu v hv e
    have hval := congrArg value e
    change u.2 * ((2*u.1-2*x)/u.2) = v.2 * ((2*v.1-2*x)/v.2) at hval
    rw [(he _ hu).2.2.2.2, (he _ hv).2.2.2.2] at hval
    have h1 := (mem_filter.mp hu).2.1
    have h2 := (mem_filter.mp hv).2.1
    exact Prod.ext (by omega) (congrArg Prod.fst e)
  exact (Nat.pow_le_pow_left (card_le_card_of_injOn _ hmap hinj) 2).trans
    ((shortSteps_le D X (16*k)).trans (Nat.mul_le_mul_right _ card_image_le))

end IntervalEnergy

/-
## Count distinct shifts through each middle point

Each incidence u on the d-th progression, and each distinct short shift t
on some progression through u, supplies two further points u+t and u+2t.
The triple (d,u+t,u+2t) determines the data.
-/

namespace IntervalEnergy

open Finset
variable {U V D : Finset ℕ} {k M s : ℕ}

lemma pair_count (U : Finset ℕ) (f : ℕ → ℕ) :
    (pairs U f).card = U.card +
      2 * ∑ x ∈ U, ∑ y ∈ U, if x < y ∧ f x = f y then (1:ℕ) else 0 := by
  let a (x y : ℕ) : ℕ := if x < y ∧ f x = f y then 1 else 0
  have e (x y : ℕ) :
      (if f x = f y then (1:ℕ) else 0) = (if x = y then 1 else 0) + (a x y + a y x) := by
    by_cases h : x = y
    · subst y
      simp [a]
    by_cases hf : f x = f y
    · rcases Ne.lt_or_gt h with hl|hl
      · simp [a,h,hf,hl,hl.not_gt]
      · simp [a,h,hf,hl,hl.not_gt]
    simp [a,h,hf,Ne.symm hf]
  have hd : ∑ x ∈ U, ∑ y ∈ U, (if x = y then (1:ℕ) else 0) = U.card := by
    rw [← mul_one U.card]
    exact sum_const_nat fun x hx => by simp [hx]
  rw [pairs, card_filter, sum_product]
  simp only [e, sum_add_distrib]
  rw [hd, sum_comm (f := fun x y => a y x), two_mul]

def members (D : Finset ℕ) (u : ℕ) := D.filter fun d => d ∣ u

def shifts (D : Finset ℕ) (k : ℕ) := (steps D k).image value

def paths (V D : Finset ℕ) (k : ℕ) :=
  V.sigma fun u => members D u ×ˢ shifts (members D u) k

def records (U D : Finset ℕ) :=
  D.sigma fun d => cross U (fun x => (2*x) % d) (fun y => y % d)

lemma projected (U D : Finset ℕ) :
    (records U D).card ≤ D.card * U.card + 2 * ∑ x ∈ U, (upperPairs U D x).card := by
  rw [records, card_sigma]
  let f (d : ℕ) (x : ℕ) := (2*x) % d
  apply le_trans (b := ∑ d ∈ D, (pairs U (f d)).card)
  · apply sum_le_sum
    intro d _
    apply cross_le
    intro x y e
    exact (Nat.ModEq.mul_left 2 (show x ≡ y [MOD d] from e))
  simp_rw [pair_count]
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_comm (s := D)]
  apply le_of_eq
  congr 2
  exact sum_congr rfl fun x _ => by
    rw [upperPairs, card_filter, sum_product, sum_comm]
    rfl

def Inside (D U : Finset ℕ) (s M k : ℕ) : Prop :=
  ∀ d ∈ D, ∀ x, s < x → x ≤ s + 4*k*M → d ∣ x → x ∈ U

def front (U : Finset ℕ) (s M k : ℕ) := U.filter fun x => x ≤ s + 2*k*M

lemma paths_le (h : Block D U s M k) (hi : Inside D U s M k) :
    (paths (front U s M k) D k).card ≤ (records U D).card := by
  let F (p : (u : ℕ) × (ℕ × ℕ)) : (d : ℕ) × (ℕ × ℕ) :=
    ⟨p.2.1,p.1+p.2.2,p.1+2*p.2.2⟩
  refine card_le_card_of_injOn F ?_ ?_
  · rintro ⟨u,d,t⟩ hp
    obtain ⟨hu,hdt⟩ := mem_sigma.mp hp
    obtain ⟨hud,ht⟩ := mem_product.mp hdt
    obtain ⟨hd,hdu⟩ := mem_filter.mp hud
    obtain ⟨⟨e,j⟩,hej,rfl⟩ := mem_image.mp ht
    obtain ⟨he,hj,hjk⟩ := mem_steps.mp hej
    obtain ⟨he',heu⟩ := mem_filter.mp he
    have h₁ : s < u := (h.2 _ (mem_filter.mp hu).1).1
    have h₂ : u ≤ s + 2*k*M := (mem_filter.mp hu).2
    have h₃ : e*j ≤ k*M := (mul_comm e j).le.trans (Nat.mul_le_mul hjk (h.1 e he').2.2)
    have h₄ : 4*k*M = 2*(2*k*M) := by ring
    have h₅ : 2*k*M = 2*(k*M) := by ring
    refine mem_sigma.mpr ⟨hd,mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩, ?_⟩⟩
    · exact hi e he' (u+e*j) (by omega) (by omega) (dvd_add heu (Nat.dvd_mul_right _ _))
    · exact hi e he' (u+2*(e*j)) (by omega) (by omega)
        (dvd_add heu (dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _))
    · change 2*(u+e*j) % d = (u+2*(e*j)) % d
      rw [show 2*(u+e*j) = u+(u+2*(e*j)) by ring]
      exact (Nat.modEq_zero_iff_dvd.mpr hdu).add_right _ |>.trans (by rw [zero_add])
  · rintro ⟨u,d,t⟩ _ ⟨v,e,r⟩ _ he
    simp only [F, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at he ⊢
    omega

lemma members_lower (h : Block D U s M k) (hi : Inside D U s M k) :
    D.card * k ≤ ∑ u ∈ front U s M k, (members D u).card := by
  simp only [members, card_filter]
  rw [sum_comm, ← sum_const_nat (s := D) (f := fun _ => k) (fun _ _ => rfl)]
  refine sum_le_sum fun d hd => ?_
  rw [← card_filter]
  obtain ⟨hp,_,hm⟩ := h.1 d hd
  obtain ⟨b,hb,hb'⟩ := Erdos709.exists_multiple_in_window d d s hp le_rfl
  have hm' := mem_Icc.mp hb
  let f (j : ℕ) := b + j * d
  nth_rw 1 [← card_range k]
  refine card_le_card_of_injOn f ?_ (fun _ _ _ _ e =>
    Nat.mul_right_cancel hp (Nat.add_left_cancel e))
  intro j hj
  have hl := (Nat.mul_le_mul_right _ (mem_range.mp hj)).trans (Nat.mul_le_mul_left _ hm)
  rw [Nat.succ_mul] at hl
  have he : d ∣ f j := dvd_add hb' (Nat.dvd_mul_left _ _)
  have h₁ : 4*k*M = 4*(k*M) := by ring
  have h₂ : 2*k*M = 2*(k*M) := by ring
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi d hd _ (by unfold f; omega)
    (by unfold f; omega) he, by unfold f; omega⟩,he⟩

end IntervalEnergy

/- ## The two estimates on the path count -/

namespace IntervalEnergy

open Finset Real
variable {U D : Finset ℕ} {k M s : ℕ} {R : ℝ}

def Control (D : Finset ℕ) (k : ℕ) (R : ℝ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ D → ∀ j : ℕ, j ≤ 16*k →
    (energy A j : ℝ) ≤ A.card * (j:ℝ) * R

lemma expand (hc : Control D k R) (hk : 0 < k) {A : Finset ℕ} (ha : A ⊆ D) :
    (A.card : ℝ) * k ≤ (shifts A k).card * R := by
  have hm : Set.MapsTo value ↑(steps A k) ↑(shifts A k) :=
    fun _ h => mem_image_of_mem _ h
  have he : (A.card * k)^2 ≤ (shifts A k).card * energy A k := by
    have hh : (steps A k).card = A.card * k := by simp [steps, Nat.card_Icc]
    rw [← hh]
    exact collisions _ _ _ hm
  rcases A.eq_empty_or_nonempty with h|h
  · subst A
    simp [shifts, steps]
  have hp : (0:ℝ) < A.card * (k:ℝ) := by
    have := card_pos.mpr h
    positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ((A.card : ℝ)*k)^2 := (sq _).symm
    _ ≤ (shifts A k).card * (energy A k : ℝ) := by exact_mod_cast he
    _ ≤ (shifts A k).card * ((A.card : ℝ) * k * R) :=
      mul_le_mul_of_nonneg_left (hc _ ha k (by omega)) (by positivity)
    _ = _ := by ring

lemma lower_paths (h : Block D U s M k) (hi : Inside D U s M k)
    (hc : Control D k R) (hk : 0 < k) (hu : U.card ≤ 2*D.card) :
    (D.card : ℝ)^2 * (k:ℝ)^3 ≤ 2 * (D.card:ℝ) * ((paths (front U s M k) D k).card * R) := by
  let V := front U s M k
  let f (u : ℕ) := (members D u).card
  have hV : V.card ≤ 2*D.card := (card_le_card (filter_subset ..)).trans hu
  have hl : ((D.card * k)^2 : ℕ) ≤ (2*D.card) * ∑ u ∈ V, f u^2 :=
    (Nat.pow_le_pow_left (members_lower h hi) 2).trans
      ((cs V f).trans (Nat.mul_le_mul_right _ hV))
  have he : (D.card : ℝ)^2 * (k:ℝ)^2 ≤ 2 * (D.card:ℝ) * ∑ u ∈ V, (f u:ℝ)^2 := by
    rw [← mul_pow]
    exact_mod_cast hl
  have hb : (∑ u ∈ V, (f u:ℝ)^2) * k ≤ (paths V D k).card * R := by
    rw [paths, card_sigma]
    simp only [card_product, Nat.cast_sum, Nat.cast_mul, sum_mul]
    refine sum_le_sum fun u _ => ?_
    rw [sq, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (expand hc hk (filter_subset _ _)) (Nat.cast_nonneg _)
  rw [pow_succ (k:ℝ) 2, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg k)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (by positivity))

lemma upper_paths (h : Block D U s M k) (hi : Inside D U s M k)
    (hc : Control D k R) (hr : 1 ≤ R) (hk : 0 < k) (hu : U.card ≤ 2*D.card) :
    ((paths (front U s M k) D k).card : ℝ) ≤ 26 * (D.card:ℝ)^2 * Real.sqrt k * R := by
  have hR : 0 ≤ R := zero_le_one.trans hr
  have hU : (U.card : ℝ) ≤ 2*(D.card:ℝ) := by exact_mod_cast hu
  have hp : (1:ℝ) ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk : (1:ℝ) ≤ k)
  have he (x : ℕ) (hx : x ∈ U) :
      ((upperPairs U D x).card : ℝ) ≤ 6 * D.card * Real.sqrt k * R := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      _ ≤ U.card * (energy D (16*k) : ℝ) := by exact_mod_cast upperPairs_le h hx
      _ ≤ 2*(D.card:ℝ) * (D.card * ((16*k:ℕ):ℝ) * R) :=
        mul_le_mul hU (hc _ Subset.rfl _ le_rfl) (by positivity) (by positivity)
      _ = 32 * (D.card:ℝ)^2 * k * R := by push_cast; ring
      _ ≤ 36 * (D.card:ℝ)^2 * k * R^2 := by
        have h1 : R ≤ R^2 := by nlinarith
        gcongr
        norm_num
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
  have hs : (∑ x ∈ U, ((upperPairs U D x).card : ℝ)) ≤
      (2 * (D.card:ℝ)) * (6 * D.card * Real.sqrt k * R) := by
    apply (sum_le_sum he).trans
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hU (by positivity)
  have hd : (D.card:ℝ) * U.card ≤ 2 * (D.card:ℝ)^2 * Real.sqrt k * R := by
    calc
      _ ≤ (D.card:ℝ) * (2 * D.card) := mul_le_mul_of_nonneg_left hU (by positivity)
      _ = 2 * (D.card:ℝ)^2 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ (D.card:ℝ) * U.card + 2 * ∑ x ∈ U, ((upperPairs U D x).card:ℝ) := by
      exact_mod_cast (paths_le h hi).trans (projected U D)
    _ ≤ 2*(D.card:ℝ)^2*Real.sqrt k*R + 2*(2*(D.card:ℝ)*(6*D.card*Real.sqrt k*R)) :=
      add_le_add hd (mul_le_mul_of_nonneg_left hs (by norm_num))
    _ = _ := by ring

theorem ceiling (h : Block D U s M k) (hi : Inside D U s M k)
    (hc : Control D k R) (hr : 1 ≤ R) (hk : 0 < k)
    (hd : 0 < D.card) (hu : U.card ≤ 2*D.card) :
    (k:ℝ)^5 ≤ 2704 * (D.card:ℝ)^2 * R^4 := by
  have hR : 0 ≤ R := zero_le_one.trans hr
  have h1 := lower_paths h hi hc hk hu
  have h2 := upper_paths h hi hc hr hk hu
  have h3 : (k:ℝ)^3 ≤ 52 * (D.card:ℝ) * Real.sqrt k * R^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (D.card:ℝ)^2)
    apply h1.trans
    calc
      _ ≤ 2 * (D.card:ℝ) * (26 * (D.card:ℝ)^2 * Real.sqrt k * R * R) := by gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
  calc
    _ = ((k:ℝ)^3)^2 := by ring
    _ ≤ (52 * (D.card:ℝ) * Real.sqrt k * R^2)^2 := pow_le_pow_left₀ (by positivity) h3 _
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring

end IntervalEnergy

/-
## Removing the size restriction on the periods

If at least half the periods are small, apply induction in two disjoint
subintervals. In the remaining case the midpoint count applies to the
upper half of the scale. Hall's theorem then supplies the matching.
-/

namespace IntervalEnergy

open Finset Real
variable {k n : ℕ} {R : ℝ}

theorem many (hk : 0 < k) (hr : 1 ≤ R)
    (hc : ∀ D : Finset ℕ, good D → D.card ≤ n → Control D k R)
    (hb : 2704 * (n:ℝ)^2 * R^4 < (k:ℝ)^5) (M : ℕ) (A U : Finset ℕ) (s : ℕ)
    (ha : ∀ d ∈ A, 0 < d ∧ d ≤ M) (hn : A.card ≤ n) (hi : Inside A U s M k) :
    A.card ≤ U.card := by
  induction M using Nat.strong_induction_on generalizing A U s with
  | _ M ih =>
    by_contra! h
    have hM : 0 < M := by
      obtain ⟨i, hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h)
      exact (ha i hi).1.trans_le (ha i hi).2
    let S := A.filter fun d => d ≤ M / 2
    let D := A.filter fun d => ¬ d ≤ M / 2
    have hsd : S.card + D.card = A.card := card_filter_add_card_filter_not ..
    by_cases hs : A.card ≤ 2*S.card
    · have h₁ (d : ℕ) (hd : d ∈ S) : 0 < d ∧ d ≤ M/2 :=
        ⟨(ha d (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
      have h₂ : S.card ≤ n := by omega
      let t := s + 4*k*(M/2)
      have ht : t + 4*k*(M/2) ≤ s + 4*k*M := by
        unfold t
        rw [add_assoc, ← Nat.left_distrib]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      have hsub : M/2 < M := by omega
      have hl := ih (M/2) hsub S (U.filter fun x => x ≤ t) s h₁ h₂
        (fun d hd x hx he he' => mem_filter.mpr
          ⟨hi d (mem_filter.mp hd).1 x hx (he.trans (by dsimp [t] at ht; omega)) he', he⟩)
      have hu := ih (M/2) hsub S (U.filter fun x => ¬x ≤ t) t h₁ h₂
        (fun d hd x hx he he' => mem_filter.mpr
          ⟨hi d (mem_filter.mp hd).1 x (by dsimp [t] at hx; omega) (he.trans ht) he',hx.not_ge⟩)
      have hh := Nat.add_le_add hl hu
      rw [card_filter_add_card_filter_not] at hh
      omega
    let V := U.filter fun x => s < x ∧ x ≤ s+4*k*M
    have hg (d : ℕ) (hd : d ∈ D) : 0 < d ∧ M ≤ 2*d ∧ d ≤ M := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
      exact ⟨(ha _ h₁).1, by omega, (ha _ h₁).2⟩
    have hB : Block D V s M k := ⟨hg,fun _ hv => (mem_filter.mp hv).2⟩
    have hi' : Inside D V s M k := fun d hd x hx he hd' =>
      mem_filter.mpr ⟨hi d (mem_filter.mp hd).1 x hx he hd',hx,he⟩
    have hn' : D.card ≤ n := by omega
    have hv : V.card ≤ 2*D.card := (card_le_card (show V ⊆ U from filter_subset ..)).trans (by omega)
    have e := ceiling hB hi' (hc D (fun _ hd => (hg _ hd).1) hn') hr hk (by omega) hv
    exact hb.not_ge (e.trans (by gcongr))

theorem analytic (hk : 0 < k) (hr : 1 ≤ R)
    (hc : ∀ D : Finset ℕ, good D → D.card ≤ n → Control D k R)
    (hb : 2704 * (n:ℝ)^2 * R^4 < (k:ℝ)^5) :
    Erdos709.IsAdmissible n (4*(k:ℝ)) := by
  intro A hA ha start L hL
  by_contra h
  obtain ⟨m,hm,U,a,b,hu,hin,hf,hU⟩ := IntervalRays.obstruct ha h
  let B := univ.image a
  have hcard : B.card = m := by
    unfold B
    rw [card_image_of_injective _ hin, card_univ, Fintype.card_fin]
  have hba (d : ℕ) (hd : d ∈ B) : 0 < d ∧ d ≤ A.sup id := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact ⟨(hf i).1,(hf i).2.1⟩
  have hi : Inside B U start (A.sup id) k := by
    intro d hd x hx hx' hd'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    have hl : 4*k*A.sup id ≤ L := by exact_mod_cast hL
    exact hU i x hx (by omega) hd'
  have := many hk hr hc hb (A.sup id) B U start hba (by omega) hi
  omega

end IntervalEnergy

/- ## The analytic bound for the multiplier -/

namespace IntervalEnergy

open Filter Real

theorem rate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Erdos709.f n ≤ (n:ℝ)^(2/5+ε) := by
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ ≤ ε/2 := min_le_left _ _
  have hd' : δ ≤ 1/2 := min_le_right _ _
  let α := 2/5 + δ
  have ha : 0 < α := by unfold α; positivity
  have ha' : α ≤ 1 := by unfold α; linarith
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  filter_upwards [energy_bound 2 hd, ht.eventually_gt_atTop 2704, eventually_ge_atTop 32]
    with n hc hlarge hn
  change (2704:ℝ) < (n:ℝ)^δ at hlarge
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp : (0:ℝ) < n := zero_lt_one.trans_le hn'
  let k := ⌊(n:ℝ)^α⌋₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  have hlow : (n:ℝ)^α < (k:ℝ) := by
    simpa [k] using Nat.lt_floor_add_one ((n:ℝ)^α)
  have hu : (k:ℝ) ≤ 2*(n:ℝ)^α := by
    unfold k
    push_cast
    linarith [Nat.floor_le (rpow_nonneg hp.le α), one_le_rpow hn' ha.le]
  have hun : k ≤ 2*n := by
    have h := rpow_le_rpow_of_exponent_le hn' ha'
    rw [rpow_one] at h
    exact_mod_cast hu.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have h16 : 16*k ≤ n^2 := by
    rw [sq]
    exact (show 16*k ≤ 32*n by omega).trans (Nat.mul_le_mul_right n hn)
  have hcontrol : ∀ D : Finset ℕ, good D → D.card ≤ n → Control D k ((n:ℝ)^δ) :=
    fun D hg hc' A hA j hj => hc A (fun _ hv => hg _ (hA hv))
      ((Finset.card_le_card hA).trans hc') j (hj.trans h16)
  have hbound : 2704 * (n:ℝ)^2 * ((n:ℝ)^δ)^4 < (k:ℝ)^5 := by
    calc
      _ < (n:ℝ)^δ * (n:ℝ)^2 * ((n:ℝ)^δ)^4 := by gcongr
      _ = ((n:ℝ)^α)^5 := by
        rw [← rpow_mul_natCast hp.le, ← rpow_mul_natCast hp.le,
          ← rpow_natCast (n:ℝ) 2, ← rpow_add hp, ← rpow_add hp]
        congr 1
        unfold α
        push_cast
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlow.le _
  have had := analytic hk (by linarith : 1 ≤ (n:ℝ)^δ) hcontrol hbound
  calc
    _ ≤ 4 * (k:ℝ) := (IntervalRays.endpoint (by omega : 0 < n) _).mp had
    _ ≤ 8 * (n:ℝ)^α := by linarith
    _ ≤ (n:ℝ)^δ * (n:ℝ)^α :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add hp]
      apply rpow_le_rpow_of_exponent_le hn'
      unfold α
      linarith

end IntervalEnergy


noncomputable def OMA.answer : ℕ → ℝ := fun n => (IntervalRays.best n : ℝ)

open Filter Asymptotics in
theorem OMA.solution : Erdos709.erdos_709.answer = OMA.answer →
    type_of% @Erdos709.erdos_709 := by
  intro h
  rw [h]
  exact EventuallyEq.isTheta ((eventually_gt_atTop 0).mono fun _ hn =>
    IntervalRays.exact_multiplier hn)
