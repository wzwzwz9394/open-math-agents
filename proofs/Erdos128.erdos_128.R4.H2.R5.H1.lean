-- Credit: @longvvy
import OMAReductions.R_Erdos128_erdos_128_R4_H2_R5
/-!
# A sparse half from small bipartite components

Take every larger wing, then fill from the smaller wings in increasing order
of component size. Let d be the last size used. For a component of size s
with wings a ≥ b, taking k vertices of the smaller wing costs at most ak edges.
For any t ≥ 0 we have

    4ak + d min(s,t) ≤ d (2(a+k) - s) + ts.

If all sizes are at most u, take t = 2n/3 - 2u. The sum of the clipped sizes
min(s,t) is at least 3t, since either three components reach t or at most two
lose mass under clipping. For d ≥ t this gives the bound
4e ≤ u(n/3 - 3t) + 2nt/3, which equals 2n²/25 at u = (45 + √57)n/180.
For smaller d the same estimate with clipping level zero suffices.
-/

open Finset OMA.R_Erdos128_erdos_128_R4

namespace OMA.Reservoir

variable {I V : Type}

private lemma clipped [Fintype I] (s : I → ℝ) {u t : ℝ}
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ u) (ht : 0 ≤ t) (htu : t ≤ u)
    (hm : 2 * u + t ≤ ∑ i, s i) : 3 * t ≤ ∑ i, min (s i) t := by
  let J := univ.filter fun i => t < s i
  by_cases h : #J ≤ 2
  · have hle (i : I) : s i ≤ min (s i) t + if t < s i then u - t else 0 := by
      split
      · next hi => rw [min_eq_right hi.le]; linarith only [hu i]
      · next hi => rw [min_eq_left (le_of_not_gt hi), add_zero]
    have H := sum_le_sum (s := univ) fun i _ => hle i
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at H
    have hJ : (#J : ℝ) ≤ 2 := by exact_mod_cast h
    linarith only [hm, H, mul_le_mul_of_nonneg_right hJ (sub_nonneg.mpr htu)]
  have hJ : (3 : ℝ) ≤ #J := by exact_mod_cast (show 3 ≤ #J by omega)
  calc
    _ ≤ (#J : ℝ) * t := mul_le_mul_of_nonneg_right hJ ht
    _ = ∑ i ∈ J, min (s i) t := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => (min_eq_right (mem_filter.mp hi).2.le).symm
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun i => le_min (hs i) ht

-- A component below the cutoff is full, one above it contributes no edges.
private lemma wing_cost {a b k d t : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hk : k ≤ b)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (full : a + b < d → k = b) (empty : d < a + b → k = 0) :
    4 * (k * a) + d * min (a + b) t ≤ d * (2 * (a + k) - (a + b)) + t * (a + b) := by
  have hs := add_nonneg (hb.trans hba) hb
  have hmin := mul_le_mul_of_nonneg_right (min_le_right (a + b) t) hs
  rcases lt_trichotomy (a + b) d with h | h | h
  · rw [full h]
    linarith only [hmin, sq_nonneg (a - b),
      mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (min_le_left (a + b) t))]
  · rw [← h]
    linarith only [hmin, mul_nonneg (sub_nonneg.mpr hba)
      (show 0 ≤ a + b - 2 * k by linarith only [hk, hba])]
  · rw [empty h]
    linarith only [mul_nonneg hd (sub_nonneg.mpr hba),
      mul_le_mul_of_nonneg_left (min_le_right (a + b) t) hd,
      mul_le_mul_of_nonneg_left h.le ht]

private noncomputable def cap (n : ℝ) := (45 + Real.sqrt 57) * n / 180

-- Sum the local bounds, using the reservoir mass and the half-size budget.
private lemma estimate [Fintype I] (s x e : I → ℝ) {n d : ℝ} (hn : 0 ≤ n)
    (hd : 0 ≤ d) (hdu : d ≤ cap n) (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ cap n)
    (hm : 2 * n ≤ 3 * ∑ i, s i) (hx : 2 * ∑ i, x i ≤ n)
    (cost : ∀ t : ℝ, 0 ≤ t → ∀ i,
      4 * e i + d * min (s i) t ≤ d * (2 * x i - s i) + t * s i) :
    50 * ∑ i, e i ≤ n ^ 2 := by
  let t := 2 * n / 3 - 2 * cap n
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 57 by norm_num)
  have h5 : 5 ≤ Real.sqrt 57 := by nlinarith only [hsq, Real.sqrt_nonneg 57]
  have h15 : Real.sqrt 57 ≤ 15 := by nlinarith only [hsq]
  have ht : 0 ≤ t := by
    unfold t cap
    linarith only [mul_le_mul_of_nonneg_right h15 hn]
  have h9 : 9 * t ≤ n := by
    unfold t cap
    linarith only [mul_le_mul_of_nonneg_right h5 hn]
  have budget (z : ℝ) (hz : 0 ≤ z) (hzt : z ≤ t) :
      4 * ∑ i, e i + 3 * d * z ≤ d * (n - ∑ i, s i) + z * ∑ i, s i := by
    have hc := clipped s hs hu hz (by unfold t at h9 hzt; linarith only [h9, hzt, hn])
      (by unfold t at hzt; linarith only [hm, hzt])
    have H := sum_le_sum (s := univ) fun i _ => cost z hz i
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at H
    linarith only [H, mul_le_mul_of_nonneg_left hc hd, mul_le_mul_of_nonneg_left hx hd]
  rcases le_total d t with h | h
  · linarith only [budget 0 le_rfl ht, mul_le_mul_of_nonneg_left hm hd,
      mul_le_mul_of_nonneg_right h hn, mul_le_mul_of_nonneg_right h9 hn, sq_nonneg n]
  have hroot : 50 * (cap n * (n / 3 - 3 * t) + t * (2 * n / 3)) = 4 * n ^ 2 := by
    unfold t cap
    linarith only [congrArg (fun z : ℝ => z * n ^ 2) hsq]
  linarith only [hroot, budget t ht le_rfl, mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right hdu (show 0 ≤ n / 3 - 3 * t by linarith only [h9])]

-- The first cutoff accommodating r vertices lets us break ties arbitrarily.
private lemma cheapest (B : Finset V) (w : V → ℕ) {r : ℕ} (hr : r ≤ #B)
    {u : ℝ} (hu : 0 ≤ u) (hw : ∀ v ∈ B, (w v : ℝ) ≤ u) :
    ∃ (d : ℕ) (X : Finset V), (d : ℝ) ≤ u ∧ #X = r ∧ X ⊆ B ∧
      (∀ v ∈ B, w v < d → v ∈ X) ∧ ∀ v ∈ X, w v ≤ d := by
  let P (d : ℕ) := r ≤ #(B.filter fun v => w v ≤ d)
  have top : P ⌊u⌋₊ := by
    unfold P
    rwa [filter_eq_self.mpr (fun v hv => Nat.le_floor (hw v hv))]
  have ex : ∃ d, P d := ⟨_, top⟩
  let d := Nat.find ex
  have hd : (d : ℝ) ≤ u := (Nat.cast_le.mpr (Nat.find_min' ex top)).trans (Nat.floor_le hu)
  have hlo : #(B.filter fun v => w v < d) ≤ r := by
    by_cases hz : d = 0
    · simp [hz]
    have h : ¬ P (d - 1) := Nat.find_min ex (show d - 1 < d by omega)
    unfold P at h
    rw [filter_congr (q := fun v => w v ≤ d - 1) (by intro v _; omega)]
    exact le_of_not_ge h
  have hsub : (B.filter fun v => w v < d) ⊆ B.filter fun v => w v ≤ d := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.le⟩
  obtain ⟨X, h₁, h₂, hcard⟩ := exists_subsuperset_card_eq hsub hlo (Nat.find_spec ex)
  exact ⟨d, X, hd, hcard, h₂.trans (filter_subset _ _),
    fun _ hv h => h₁ (mem_filter.mpr ⟨hv, h⟩), fun _ hv => (mem_filter.mp (h₂ hv)).2⟩

variable [Fintype V] [Fintype I] [DecidableEq I]

private def wing (f : V → Option (I × Bool)) (i : I) (b : Bool) : Finset V :=
  univ.filter fun v => f v = some (i, b)

private lemma separate (f : V → Option (I × Bool)) (p : I → Bool) :
    (↑(univ : Finset I) : Set I).PairwiseDisjoint fun i => wing f i (p i) := by
  intro i _ j _ hij
  refine disjoint_left.mpr fun v hv hw => hij ?_
  exact (Prod.mk.inj (Option.some.inj ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2))).1

variable [DecidableEq V]

private def side (f : V → Option (I × Bool)) (p : I → Bool) : Finset V :=
  univ.biUnion fun i => wing f i (p i)

private lemma mem_side {f : V → Option (I × Bool)} {p : I → Bool} {v : V} :
    v ∈ side f p ↔ ∃ i, f v = some (i, p i) := by
  simp [side, wing]

end OMA.Reservoir

open OMA.Reservoir

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R5.H1 := by
  intro V _ _ G bad I _ _ f c hm adj
  classical
  by_contra! small
  have larger (i : I) : ∃ b : Bool, c i (!b) ≤ c i b := by
    rcases le_total (c i false) (c i true) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  choose p hp using larger
  let q (i : I) := !(p i)
  let A := side f p
  let B := side f q
  let a (i : I) := c i (p i)
  let b (i : I) := c i (q i)
  let s (i : I) := a i + b i
  have hs (i : I) : s i = c i false + c i true := by
    unfold s a b q
    cases p i <;> simp [add_comm]
  have hu (i : I) : (s i : ℝ) ≤ cap (Fintype.card V) := by
    rw [hs, cap]
    linarith only [small i]
  have hA : #A = ∑ i, a i := card_biUnion (separate f p)
  have hB : #B = ∑ i, b i := card_biUnion (separate f q)
  have hM : 2 * Fintype.card V ≤ 3 * ∑ i, s i := by simpa only [hs] using hm
  have free (z : I → Bool) : ∀ u ∈ side f z, ∀ v ∈ side f z, ¬ G.Adj u v := by
    intro u hu v hv huv
    obtain ⟨i, hi⟩ := mem_side.mp hu
    obtain ⟨j, hj⟩ := mem_side.mp hv
    obtain ⟨rfl, h⟩ := adj u v huv i j _ _ hi hj
    exact h rfl
  have dis : Disjoint A B := by
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨i, hi⟩ := mem_side.mp hv
    obtain ⟨j, hj⟩ := mem_side.mp hw
    obtain ⟨rfl, h⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans hj))
    simp [q] at h
  have short : 2 * #A + 1 < Fintype.card V := by
    by_contra! h
    have he := bad (A : Set V) (by rwa [Set.ncard_coe_finset])
    have hz := two_mul_induce_edgeSet_ncard G A
    rw [sum_eq_zero (fun v hv => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free p v hv)))] at hz
    omega
  let w (v : V) := ((f v).map fun z => s z.1).getD 0
  have hw (v : V) (hv : v ∈ B) : (w v : ℝ) ≤ cap (Fintype.card V) := by
    obtain ⟨i, hi⟩ := mem_side.mp hv
    simpa [w, hi] using hu i
  have enough : Fintype.card V / 2 - #A ≤ #B := by
    have h : (∑ i, s i) = #A + #B := by rw [hA, hB, ← sum_add_distrib]
    omega
  obtain ⟨d, X, hd, hcard, hX, full, cheap⟩ := cheapest B w enough (by unfold cap; positivity) hw
  let T (i : I) := wing f i (q i) ∩ X
  let k (i : I) := #(T i)
  have hT : univ.biUnion T = X := by
    unfold T
    rw [← biUnion_inter]
    exact inter_eq_right.mpr hX
  have hdis : (↑(univ : Finset I) : Set I).PairwiseDisjoint T := by
    intro i hi j hj h
    exact (separate f q hi hj h).mono inter_subset_left inter_subset_left
  have hsum : #X = ∑ i, k i := (congrArg card hT.symm).trans (card_biUnion hdis)
  have cost : 50 * ∑ i, k i * a i ≤ Fintype.card V ^ 2 := by
    have hx : 2 * ∑ i, (a i + k i) ≤ Fintype.card V := by
      rw [sum_add_distrib, ← hA, ← hsum]
      omega
    suffices H : 50 * ∑ i, ((k i * a i : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 by
      exact_mod_cast H
    refine estimate (fun i => (s i : ℝ)) (fun i => ((a i + k i : ℕ) : ℝ)) _
      (by positivity) (by positivity) hd (fun _ => by positivity) hu
      (by exact_mod_cast hM) (by exact_mod_cast hx) ?_
    intro t ht i
    have hw' (v : V) (hv : v ∈ wing f i (q i)) : w v = s i := by
      simp [w, (mem_filter.mp hv).2]
    have hk : k i ≤ b i := card_le_card inter_subset_left
    have lo (h : s i < d) : k i = b i := by
      have sub : wing f i (q i) ⊆ X := by
        intro v hv
        exact full v (mem_side.mpr ⟨i, (mem_filter.mp hv).2⟩) (by rwa [hw' v hv])
      exact congrArg card (inter_eq_left.mpr sub)
    have hi (h : d < s i) : k i = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hv, hx⟩ := mem_inter.mp hv
      exact h.not_ge ((hw' v hv) ▸ cheap v hx)
    unfold s
    push_cast
    exact wing_cost (by positivity) (by exact_mod_cast hp i) (by exact_mod_cast hk)
      (by positivity) ht (fun h => by exact_mod_cast lo (by exact_mod_cast h))
      (fun h => by exact_mod_cast hi (by exact_mod_cast h))
  have hdX := dis.mono_right hX
  have he := bad ((A ∪ X : Finset V) : Set V) (by
    rw [Set.ncard_coe_finset, card_union_of_disjoint hdX]
    omega)
  have count := two_mul_induce_edgeSet_ncard G (A ∪ X)
  have hz : ∑ v ∈ X, #(X.filter (G.Adj v)) = 0 := by
    refine sum_eq_zero fun v hv => card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
    exact fun u hu => free q v (hX hv) u (hX hu)
  rw [sum_adj_union_indep G hdX (free p), hz, add_zero] at count
  have bound : ∑ v ∈ X, #(A.filter (G.Adj v)) ≤ ∑ i, k i * a i := by
    rw [← hT, sum_biUnion hdis]
    refine sum_le_sum fun i _ => ?_
    rw [show k i * a i = ∑ _ ∈ T i, a i by simp only [k, sum_const, smul_eq_mul]]
    refine sum_le_sum fun v hv => card_le_card (t := wing f i (p i)) ?_
    intro u hu
    obtain ⟨hu, huv⟩ := mem_filter.mp hu
    obtain ⟨j, hj⟩ := mem_side.mp hu
    have hi := (mem_filter.mp (mem_inter.mp hv).1).2
    obtain ⟨rfl, _⟩ := adj v u huv i j _ _ hi hj
    exact mem_filter.mpr ⟨mem_univ _, hj⟩
  omega
