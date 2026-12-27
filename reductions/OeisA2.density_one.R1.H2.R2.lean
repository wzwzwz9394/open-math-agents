import OMAReductions.R_OeisA2_density_one_R1

-- Reduction OeisA2.density_one.R1.H2.R2 of step OeisA2.density_one.R1.H2
-- Credit: @kumagi
-- Source: https://oeis.org/A000002

/-!
# Kolakoski via products of neighbouring block averages

Each successive pair of runs after 122 contributes a(2i+3)-a(2i+4) to
the excess of ones. Average these differences in aligned blocks of length
2^k. Only correlations between consecutive disjoint halves are tested.
H1 asks for stabilization at fixed scale. H2 needs just a subsequence of
sample sizes at each sufficiently large scale, with no prescribed rate.
Averaging two halves contracts the second moment unless their product
is large. The argument gives the upper density bound as well.
-/

namespace OMA.R_OeisA2_density_one_R1_H2_R2

open OeisA2 Finset Filter Topology

def H1 : Prop :=
  ∀ k : ℕ,
    let d (i : ℕ) : ℝ := (a (2*i+3) : ℝ) - a (2*i+4)
    let B (i : ℕ) := (∑ j ∈ range (2^k), d (2^k*i+j)) / (2:ℝ)^k
    ∃ c : ℝ, Tendsto (fun n : ℕ =>
      (∑ i ∈ range n, B (2*i) * B (2*i+1)) / (n:ℝ)) atTop (𝓝 c)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
    let d (i : ℕ) : ℝ := (a (2*i+3) : ℝ) - a (2*i+4)
    let B (i : ℕ) := (∑ j ∈ range (2^k), d (2^k*i+j)) / (2:ℝ)^k
    ∃ᶠ n : ℕ in atTop, (∑ i ∈ range n, B (2*i) * B (2*i+1)) ≤ δ * n

lemma prefixes {m n : ℕ} (h : m ≤ n) : wordPrefix m <+: wordPrefix n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

lemma read_word (n i : ℕ) (hi : i < (wordPrefix n).length) :
    a (i+1) = (wordPrefix n)[i] := by
  have h : i < (wordPrefix i).length := by have := prefix_length i; omega
  rw [a, List.getD_eq_getElem _ _ h]
  rcases le_total i n with e | e
  · exact (prefixes e).getElem h
  · exact ((prefixes e).getElem hi).symm

lemma emit (n : ℕ) :
    wordPrefix (n+1) = wordPrefix n ++
      List.replicate (a (n+3)) (if n % 2 = 0 then 1 else 2) := by
  have ht := cursor_lt_prefix_length n
  have e : (wordPrefix n).getD (n+2) 1 = a (n+3) :=
    (List.getD_eq_getElem _ _ ht).trans (read_word n _ ht).symm
  rw [wordPrefix, e]
  rcases a_one_or_two (n := n+3) (by omega) with h | h <;> simp [h]

lemma excess (n : ℕ) :
    2 * (((wordPrefix (2*n)).count 1) : ℝ) - (wordPrefix (2*n)).length =
      (∑ i ∈ range n, ((a (2*i+3) : ℝ) - a (2*i+4))) - 1 := by
  induction n with
  | zero => norm_num [wordPrefix, List.count_cons]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, emit (2*n+1), emit (2*n), sum_range_succ]
    have h : (2*n+1)%2 ≠ 0 := by omega
    simp only [h, if_false, show 2*n%2=0 by omega, if_true, List.count_append,
      List.count_replicate, List.length_append, List.length_replicate]
    norm_num
    rw [sum_sub_distrib] at ih
    linarith

lemma grows (n k : ℕ) :
    (wordPrefix (n+k)).length ≤ (wordPrefix n).length + 2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, emit, List.length_append, List.length_replicate]
    rcases a_one_or_two (n := n+k+3) (by omega) with e | e <;> omega

lemma count_get (xs : List ℕ) :
    (∑ i ∈ range xs.length, if xs.getD i 0 = 1 then 1 else 0 : ℕ) = xs.count 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, sum_range_succ', List.count_cons]
    simp [List.getD, List.getElem?_cons_succ]
    exact ih

lemma count_endpoint (n : ℕ) :
    ({i : ℕ | a i = 1} ∩ Set.Iio ((wordPrefix n).length+1)).ncard =
      (wordPrefix n).count 1 := by
  have e : {i : ℕ | a i = 1} ∩ Set.Iio ((wordPrefix n).length+1) =
      (↑((range ((wordPrefix n).length+1)).filter fun i => a i = 1) : Set ℕ) := by
    ext i
    simp [and_comm]
  rw [e, Set.ncard_coe_finset, card_filter, sum_range_succ', a_0]
  simp only [zero_ne_one, if_false, add_zero]
  rw [← count_get]
  refine sum_congr rfl fun i hi => ?_
  rw [read_word n i (mem_range.mp hi), List.getD_eq_getElem _ _ (mem_range.mp hi)]

lemma pair_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (2*n), f j = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ, add_assoc]

lemma contraction (B : ℕ → ℕ → ℝ)
    (bound : ∀ k i, |B k i| ≤ 1)
    (step : ∀ k i, B (k+1) i = (B k (2*i) + B k (2*i+1))/2)
    (stable : ∀ k, ∃ c : ℝ, Tendsto (fun n : ℕ =>
      (∑ i ∈ range n, B k (2*i) * B k (2*i+1)) / (n:ℝ)) atTop (𝓝 c))
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∃ᶠ n : ℕ in atTop,
      (∑ i ∈ range n, B k (2*i) * B k (2*i+1)) ≤ δ * n)
    (ε : ℝ) (he : 0 < ε) :
    ∃ k, ∀ᶠ n : ℕ in atTop, |∑ i ∈ range n, B k i| ≤ ε * n := by
  let E (k n : ℕ) := ∑ i ∈ range n, (B k i)^2
  let C (k n : ℕ) := ∑ i ∈ range n, B k (2*i) * B k (2*i+1)
  have identity (k n : ℕ) : 4 * E (k+1) n = E k (2*n) + 2*C k n := by
    unfold E C
    rw [pair_sum (fun i => (B k i)^2), mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [step]
    ring
  let δ := ε^2 / 4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1 (small δ hd)
  have tail (k : ℕ) (hk : K ≤ k) : ∀ᶠ n : ℕ in atTop, C k n ≤ 2*δ*n := by
    obtain ⟨c,hc⟩ := stable k
    change Tendsto (fun n : ℕ => C k n / n) atTop (𝓝 c) at hc
    have h : c ≤ δ := by
      by_contra! h
      obtain ⟨n,h₁,h₂,h₃⟩ :=
        ((hK k hk).and_eventually ((hc.eventually (lt_mem_nhds h)).and
          (eventually_gt_atTop 0))).exists
      exact (not_lt.mpr h₁) ((lt_div_iff₀ (by exact_mod_cast h₃ : 0 < (n:ℝ))).mp h₂)
    filter_upwards [hc.eventually (gt_mem_nhds (show c < 2*δ by linarith)),
      eventually_gt_atTop 0] with n hn hp
    exact ((div_lt_iff₀ (by exact_mod_cast hp : 0 < (n:ℝ))).mp hn).le
  suffices ∃ k, ∀ᶠ n : ℕ in atTop, E k n ≤ ε^2*n by
    obtain ⟨k,hk⟩ := this
    refine ⟨k, ?_⟩
    filter_upwards [hk] with n hn
    have m := sq_sum_le_card_mul_sum_sq (s := range n) (f := B k)
    rw [card_range] at m
    have h : |∑ i ∈ range n, B k i|^2 ≤ (ε * n)^2 := by
      rw [sq_abs]
      exact m.trans ((mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)).trans_eq (by ring))
    exact le_of_sq_le_sq h (by positivity)
  by_contra never
  have descent (j : ℕ) : ∀ᶠ n : ℕ in atTop, E (K+j) n ≤ (1-j*δ)*n := by
    induction j with
    | zero =>
      apply Eventually.of_forall
      intro n
      simp only [Nat.add_zero, Nat.cast_zero, zero_mul, sub_zero, one_mul]
      calc
        _ ≤ ∑ _i ∈ range n, (1:ℝ) := by
          refine sum_le_sum fun i _ => ?_
          have h := abs_le.mp (bound K i)
          nlinarith [h.1,h.2]
        _ = _ := by simp
    | succ j ih =>
      have big : ε^2 < 1-j*δ := by
        by_contra! le
        exact never ⟨K+j, ih.mono fun n h =>
          h.trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg n))⟩
      have dbl : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
        tendsto_atTop_mono (fun n => by show n ≤ 2*n; omega) tendsto_id
      filter_upwards [dbl.eventually ih, tail (K+j) (by omega)] with n h h'
      change E (K+j) (2*n) ≤ _ at h
      push_cast at h ⊢
      have m : 4*δ < 1-j*δ := by unfold δ at *; linarith
      rw [← Nat.add_assoc]
      linarith only [identity (K+j) n,h,h',mul_le_mul_of_nonneg_right m.le (Nat.cast_nonneg n)]
  obtain ⟨j,hj⟩ := exists_nat_gt (1/δ)
  have gt := (div_lt_iff₀ hd).mp hj
  obtain ⟨n,h,hp⟩ := ((descent j).and (eventually_gt_atTop 0)).exists
  have nn : 0 ≤ E (K+j) n := by unfold E; positivity
  exact (not_lt.mpr (nn.trans h)) (mul_neg_of_neg_of_pos (by linarith) (by exact_mod_cast hp))

lemma block_bound (s : H1) (t : H2) (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
    |2 * (((wordPrefix (2*(L*n))).count 1) : ℝ) - (wordPrefix (2*(L*n))).length + 1|
      ≤ ε * (L*n : ℕ) := by
  let d (i : ℕ) : ℝ := (a (2*i+3) : ℝ) - a (2*i+4)
  let B (k i : ℕ) := (∑ j ∈ range (2^k), d (2^k*i+j)) / (2:ℝ)^k
  have bd (k i : ℕ) : |B k i| ≤ 1 := by
    unfold B
    rw [abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^k), div_le_iff₀ (by positivity)]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ range (2^k), (1:ℝ) := by
        refine sum_le_sum fun j _ => ?_
        generalize 2^k*i+j = u
        unfold d
        rcases a_one_or_two (n:=2*u+3) (by omega) with h|h <;>
          rcases a_one_or_two (n:=2*u+4) (by omega) with g|g <;> norm_num [h,g]
      _ = _ := by simp
  have step (k i : ℕ) : B (k+1) i = (B k (2*i) + B k (2*i+1))/2 := by
    unfold B
    rw [show (2:ℕ)^(k+1) = 2^k + 2^k by rw [pow_succ]; omega,
      sum_range_add, show (2^k+2^k)*i = 2^k*(2*i) by ring]
    simp_rw [← Nat.add_assoc, show 2^k*(2*i)+2^k = 2^k*(2*i+1) by ring]
    rw [pow_succ]
    ring
  obtain ⟨k,hk⟩ := contraction B bd step s t ε he
  refine ⟨2^k, by positivity, ?_⟩
  have join (n : ℕ) :
      (∑ j ∈ range (2^k*n), d j) = (∑ i ∈ range n, B k i) * (2:ℝ)^k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, add_mul]
      unfold B
      rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)]
  filter_upwards [hk] with n hn
  rw [excess, sub_add_cancel]
  change |∑ j ∈ range (2^k*n), d j| ≤ _
  rw [join, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
  push_cast
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq (by ring)

/-- The distance between consecutive block endpoints is at most 4L.
This controls both sides, even when the cutoff lies inside a run. -/
theorem both_bounds (s : H1) (t : H2) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop,
      |({i : ℕ | a i = 1} : Set ℕ).partialDensity Set.univ b - 1/2| ≤ ε := by
  obtain ⟨L,hL,h⟩ := block_bound s t ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let R (j : ℕ) := (wordPrefix (2*(L*j))).length + 1
  let S := {i : ℕ | a i = 1}
  have lo (j : ℕ) : 2*(L*j)+4 ≤ R j := by
    have := prefix_length (2*(L*j))
    unfold R
    omega
  have mono : Monotone R := by
    intro i j hij
    exact Nat.succ_le_succ (prefixes (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L hij))).length_le
  have gap (j : ℕ) : R (j+1) ≤ R j + 4*L := by
    have hh := grows (2*(L*j)) (2*L)
    unfold R
    rw [show 2*(L*(j+1)) = 2*(L*j)+2*L by ring]
    omega
  have sizes (j : ℕ) (hj : N ≤ j) :
      |2 * ((S ∩ Set.Iio (R j)).ncard : ℝ) - (R j:ℝ) + 2| ≤ ε * (L*j : ℕ) := by
    unfold R S
    rw [count_endpoint, Nat.cast_add, Nat.cast_one]
    convert hN j hj using 2
    ring
  obtain ⟨B,hB⟩ := exists_nat_gt ((4*(L:ℝ)+2)/ε)
  filter_upwards [eventually_ge_atTop (R N), eventually_ge_atTop B,
    eventually_gt_atTop (2*L)] with b hb hb' hbig
  have ex : ∃ j, b < R j := by
    refine ⟨b, ?_⟩
    have hbl := Nat.le_mul_of_pos_left b hL
    have := lo b
    omega
  let n := Nat.find ex - 1
  have hn : N < Nat.find ex := by
    by_contra! le
    exact (Nat.find_spec ex).not_ge ((mono le).trans hb)
  have ns : n+1 = Nat.find ex := by unfold n; omega
  have low : R n ≤ b := le_of_not_gt (Nat.find_min ex (by omega : n < Nat.find ex))
  have high : b < R (n+1) := by rw [ns]; exact Nat.find_spec ex
  have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have budget : 4*(L:ℝ)+2 ≤ ε*b := by
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp (hB.le.trans (by exact_mod_cast hb'))
  have close₁ : (b:ℝ) ≤ (R n:ℝ) + 4*L := by exact_mod_cast high.le.trans (gap n)
  have close₂ : (R (n+1):ℝ) ≤ (b:ℝ) + 4*L := by
    exact_mod_cast (gap n).trans (Nat.add_le_add_right low (4*L))
  have len := lo n
  have hn' : L*(n+1) ≤ b := by rw [Nat.mul_succ]; omega
  have left := (abs_le.mp (sizes n (by omega))).1
  have right := (abs_le.mp (sizes (n+1) (by omega))).2
  have m₁ : ε * (L*n : ℕ) ≤ ε*b := mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show L*n ≤ b by omega)) he.le
  have m₂ : ε * (L*(n+1) : ℕ) ≤ ε*b := mul_le_mul_of_nonneg_left
    (by exact_mod_cast hn') he.le
  have cardMono : Monotone (fun j : ℕ => ((S ∩ Set.Iio j).ncard : ℝ)) := by
    intro i j hij
    exact Nat.cast_le.mpr (Set.ncard_le_ncard
      (Set.inter_subset_inter_right S (Set.Iio_subset_Iio hij))
      ((Set.finite_Iio j).subset Set.inter_subset_right))
  have c₁ := cardMono low
  have c₂ := cardMono high.le
  dsimp only at c₁ c₂
  change |S.partialDensity Set.univ b - 1/2| ≤ ε
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ bp]
    linarith only [budget,close₁,left,m₁,c₁]
  · rw [sub_le_iff_le_add, div_le_iff₀ bp]
    linarith only [budget,close₂,right,m₂,c₂]

theorem upper (s : H1) (t : H2) : OMA.R_OeisA2_density_one_R1.H1 := by
  intro ε he
  filter_upwards [both_bounds s t ε he] with b hb
  linarith [(abs_le.mp hb).2]

theorem main : H1 → H2 → OMA.R_OeisA2_density_one_R1.H2 := by
  intro s t ε he
  filter_upwards [both_bounds s t ε he] with b hb
  linarith [(abs_le.mp hb).1]

end OMA.R_OeisA2_density_one_R1_H2_R2
