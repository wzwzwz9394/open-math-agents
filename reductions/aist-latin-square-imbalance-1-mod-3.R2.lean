import OMAStatements.S_aist_latin_square_imbalance_1_mod_3

-- Reduction aist-latin-square-imbalance-1-mod-3.R2 of Minimum imbalance of Latin squares of order n ≡ 1 (mod 3)
-- Credit: @Cameron-Lyons
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R2

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

/-!
# A packing criterion for the minimum imbalance problem

For each r take a nested family F(r,k) of k symbols, 0 ≤ k < n. For an
ordered pair of distinct indices put B(r,s) = ∑ k, |F(r,k) ∩ F(s,k)|.
Assume 3B(r,s) ≤ (n-1)², with strict inequality for at least n(n-1)/3
ordered pairs. No condition links the symbol counts in different families.

At level k let c(k,x) count the families containing x. The total overlap,
including the diagonal, exceeds n²(n-1)(2n-1)/6 by ∑ k,x (c(k,x)-k)².
The stated inequalities give the reverse bound because every strict pair
saves at least one unit of overlap. Hence c(k,x) = k, so the successive
entrance ranks are permutations both by family and by symbol. All overlaps
are tight up to that one unit. This gives the two required distances.
The reverse implication in flags_iff uses the equality case of the distance
lower bound and shows this reformulation loses no generality.

The 32 exact finite results are unconditional. The final implication leaves
only the first gap, the other even orders and the other odd orders. None
of those three hypotheses imposes cyclic symmetry.
-/

/-- The cumulative counts below each threshold characterize permutations. -/
lemma perm_of_counts {n : ℕ} (p : Fin n → Fin n)
    (h : ∀ k : Fin n, (univ.filter (fun s => p s < k)).card = k.val) :
    Function.Bijective p := by
  rw [← Finite.surjective_iff_bijective]
  intro k
  by_contra! hmiss
  by_cases hk : k.val + 1 < n
  · let l : Fin n := ⟨k.val+1, hk⟩
    have e : univ.filter (fun s => p s < k) = univ.filter (fun s => p s < l) := by
      ext s
      simp only [mem_filter, mem_univ, true_and]
      have := hmiss s
      have : l.val = k.val+1 := rfl
      omega
    have he := congrArg Finset.card e
    rw [h k, h l] at he
    have : l.val = k.val+1 := rfl
    omega
  · have e : univ.filter (fun s => p s < k) = univ := by
      ext s
      simp only [mem_filter, mem_univ, true_and, iff_true]
      have := hmiss s
      omega
    have he := h k
    rw [e, card_univ, Fintype.card_fin] at he
    omega

/-- Recover the position of each symbol by counting the layers omitting it. -/
lemma rank_flag {n : ℕ} (U : Fin n → Finset (Fin n))
    (hU : Monotone U) (hc : ∀ k : Fin n, (U k).card = k.val) :
    ∃ p : Fin n → Fin n, Function.Bijective p ∧
      ∀ k x, x ∈ U k ↔ p x < k := by
  let S := fun x => univ.filter (fun k => x ∉ U k)
  have incl (x k : Fin n) (h : x ∉ U k) : Iic k ⊆ S x := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, fun hx => h (hU (mem_Iic.mp hj) hx)⟩
  have pos (x : Fin n) : 1 ≤ (S x).card := by
    let z : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩
    have hz : U z = ∅ := card_eq_zero.mp (hc z)
    have hi := card_le_card (incl x z (by simp [hz]))
    simpa [z] using hi
  have bound (x : Fin n) : (S x).card - 1 < n := by
    have := card_le_univ (S x)
    rw [Fintype.card_fin] at this
    have hx := x.isLt
    omega
  let p : Fin n → Fin n := fun x => ⟨(S x).card - 1, bound x⟩
  have rep (k x : Fin n) : x ∈ U k ↔ p x < k := by
    change _ ↔ (S x).card - 1 < k.val
    constructor
    · intro hx
      have hs : S x ⊆ Iio k := by
        intro j hj
        exact mem_Iio.mpr (lt_of_not_ge (fun h => (mem_filter.mp hj).2 (hU h hx)))
      have hv := card_le_card hs
      rw [Fin.card_Iio] at hv
      have := pos x
      omega
    · intro hk
      by_contra hx
      have hv := card_le_card (incl x k hx)
      rw [Fin.card_Iic] at hv
      omega
  refine ⟨p, perm_of_counts p ?_, rep⟩
  intro k
  have : univ.filter (fun s => p s < k) = U k := by
    ext x
    simp [rep]
  rw [this, hc]

/-- Incidence counts as integer sums. -/
lemma card_where {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℤ) = ∑ i : Fin n, if p i then (1 : ℤ) else 0 := by
  rw [← sum_filter]
  simp

lemma card_dot {n : ℕ} (U V : Finset (Fin n)) :
    ((U ∩ V).card : ℤ) = ∑ s, (if s ∈ U then (1 : ℤ) else 0) *
                                      (if s ∈ V then (1 : ℤ) else 0) := by
  have hf : U ∩ V = univ.filter (fun x => x ∈ U ∧ x ∈ V) := by ext; simp
  rw [hf, card_where]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp_all

lemma layer_identity {n : ℕ} (U : Fin n → Finset (Fin n)) (k : ℕ)
    (hc : ∀ r, (U r).card = k) :
    (∑ r, ∑ t, ((U r ∩ U t).card : ℤ)) =
      (n : ℤ) * k^2 + ∑ x, (((univ.filter fun r => x ∈ U r).card : ℤ) - k)^2 := by
  let v : Fin n → Fin n → ℤ := fun r x => if x ∈ U r then 1 else 0
  let c : Fin n → ℤ := fun x => ∑ r, v r x
  have h1 (r : Fin n) : ∑ x, v r x = (k : ℤ) := by
    simp only [v, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : univ.filter (fun x => x ∈ U r) = U r := by ext; simp
    rw [this, hc]
  have hc1 : ∑ x, c x = (n : ℤ) * k := by
    dsimp [c]
    rw [sum_comm]
    simp [h1]
  have hs : ∑ r, ∑ t, ((U r ∩ U t).card : ℤ) = ∑ x, (c x)^2 := by
    simp_rw [card_dot]
    change ∑ r, ∑ t, ∑ x, v r x * v t x = _
    rw [sum_congr rfl (fun r _ => sum_comm (f := fun t x => v r x * v t x)), sum_comm]
    apply sum_congr rfl
    intro x _
    simp only [c, sq, sum_mul, mul_sum]
    exact sum_comm
  have ht (x : Fin n) : (((univ.filter fun r => x ∈ U r).card : ℤ) - k)^2 =
      (c x)^2 - 2 * k * c x + (k : ℤ)^2 := by
    rw [card_where]
    change (c x - k)^2 = _
    ring
  rw [hs, sum_congr rfl (fun x _ => ht x), sum_add_distrib, sum_sub_distrib,
    ← mul_sum, hc1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma squares_below (n : ℕ) :
    6 * ∑ k : Fin n, (k.val : ℤ)^2 = (n : ℤ) * (n - 1) * (2 * n - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ)^2)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Equality in an entrywise upper bound when its total is attained. -/
lemma tight {n : ℕ} (X Y : Fin n → Fin n → ℤ)
    (h : ∀ r s, X r s ≤ Y r s)
    (ht : ∑ r, ∑ s, X r s = ∑ r, ∑ s, Y r s) :
    ∀ r s, X r s = Y r s := by
  have hb (r : Fin n) (hr : r ∈ univ) : ∑ s, X r s ≤ ∑ s, Y r s :=
    sum_le_sum (fun s _ => h r s)
  intro r s
  have hs := (sum_eq_sum_iff_of_le hb).mp ht r (mem_univ r)
  exact (sum_eq_sum_iff_of_le (fun i _ => h r i)).mp hs s (mem_univ s)

/-- Counting strict ordered pairs forces both the minimum total overlap
and the two exact off-diagonal values. -/
lemma saturation {n : ℕ} (B : Fin n → Fin n → ℤ) (hn : n % 3 = 1)
    (hd : ∀ r, 2 * B r r = (n : ℤ) * (n-1))
    (ht : (n : ℤ)^2 * (n-1) * (2*n-1) ≤ 6 * ∑ r, ∑ s, B r s)
    (hb : ∀ r s, r ≠ s → 3 * B r s ≤ ((n : ℤ)-1)^2)
    (hs : (n : ℤ)*(n-1) ≤ 3 * ∑ r, ∑ s,
      if r ≠ s ∧ 3 * B r s < ((n : ℤ)-1)^2 then (1 : ℤ) else 0) :
    6 * (∑ r, ∑ s, B r s) = (n : ℤ)^2 * (n-1) * (2*n-1) ∧
    ∀ r s, r ≠ s → 3 * B r s = ((n : ℤ)-1)^2 ∨
      3 * B r s = ((n : ℤ)-1)^2 - 3 := by
  let M := ((n : ℤ)-1)^2
  let E := fun r s => if r ≠ s ∧ 3 * B r s < M then (1 : ℤ) else 0
  let X := fun r s => 6 * B r s + 6 * E r s
  let Y := fun r s : Fin n => 2 * M + if r = s then 3 * (n : ℤ)*(n-1) - 2 * M else 0
  have hm : M % 3 = 0 := by
    have h : ((n : ℤ)-1) % 3 = 0 := by omega
    unfold M
    rw [sq, Int.mul_emod, h]
    norm_num
  have hxy (r s : Fin n) : X r s ≤ Y r s := by
    dsimp [X, Y, E]
    by_cases he : r = s
    · subst s
      simp
      linarith [hd r]
    · rw [if_neg he]
      have hle : 3 * B r s ≤ M := hb r s he
      split_ifs <;> omega
  have sx : (∑ r, ∑ s, X r s) =
      6 * (∑ r, ∑ s, B r s) + 6 * (∑ r, ∑ s, E r s) := by
    simp only [X, sum_add_distrib, mul_sum]
  have sy : (∑ r, ∑ s, Y r s) =
      (n : ℤ)^2 * (n-1) * (2*n-1) + 2 * n * (n-1) := by
    simp only [Y, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_ite_eq, mem_univ, if_true]
    unfold M
    ring
  change (n : ℤ)*(n-1) ≤ 3 * ∑ r, ∑ s, E r s at hs
  have hsum : ∑ r, ∑ s, X r s ≤ ∑ r, ∑ s, Y r s :=
    sum_le_sum (fun r _ => sum_le_sum (fun s _ => hxy r s))
  have he : ∑ r, ∑ s, X r s = ∑ r, ∑ s, Y r s := by
    rw [sx, sy] at hsum ⊢
    linarith
  constructor
  · rw [sx, sy] at he
    linarith
  · intro r s hrs
    have hp := tight X Y hxy he r s
    dsimp [X, Y, E] at hp
    rw [if_neg hrs] at hp
    change 3 * B r s = M ∨ 3 * B r s = M - 3
    split_ifs at hp <;> omega

lemma sum_indices (n : ℕ) :
    2 * (∑ k : Fin n, (k.val : ℤ)) = (n : ℤ) * (n-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ))]
  have h : ((∑ i ∈ range n, i : ℕ) : ℤ) * 2 = ((n * (n-1) : ℕ) : ℤ) := by
    exact_mod_cast sum_range_id_mul_two n
  rcases Nat.eq_zero_or_pos n with he|hp
  · subst n
    simp
  · push_cast [Nat.cast_sub hp] at h
    linarith

/-- The total score is a constant plus the sum of squared deviations of
all the occupancies. In particular balance is an equality condition. -/
lemma flags_variance {n : ℕ} (F : Fin n → Fin n → Finset (Fin n))
    (hc : ∀ r k, (F r k).card = k.val) :
    let B := fun r s => ∑ k, ((F r k ∩ F s k).card : ℤ)
    let c := fun (k x : Fin n) => ((univ.filter fun r => x ∈ F r k).card : ℤ)
    6 * (∑ r, ∑ s, B r s) = (n : ℤ)^2 * (n-1) * (2*n-1) +
      6 * (∑ k, ∑ x, (c k x - k.val)^2) := by
  intro B c
  have hv : (∑ r, ∑ s, B r s) =
      ∑ k, ((n : ℤ) * k.val^2 + ∑ x, (c k x - k.val)^2) := by
    dsimp only [B]
    rw [sum_congr rfl (fun r _ => sum_comm (f := fun s k =>
      ((F r k ∩ F s k).card : ℤ))), sum_comm]
    apply sum_congr rfl
    intro k _
    exact layer_identity (fun r => F r k) k.val (fun r => hc r k)
  rw [hv, sum_add_distrib, ← mul_sum, mul_add, mul_left_comm (6 : ℤ) (n : ℤ), squares_below]
  ring

lemma flags_balance {n : ℕ} (F : Fin n → Fin n → Finset (Fin n))
    (hc : ∀ r k, (F r k).card = k.val) (hn : n % 3 = 1) :
    let B := fun r s => ∑ k, ((F r k ∩ F s k).card : ℤ)
    (∀ r s, r ≠ s → 3 * B r s ≤ ((n : ℤ)-1)^2) →
    ((n : ℤ)*(n-1) ≤ 3 * ∑ r, ∑ s,
      if r ≠ s ∧ 3 * B r s < ((n : ℤ)-1)^2 then (1 : ℤ) else 0) →
    (∀ k x, (univ.filter fun r => x ∈ F r k).card = k.val) ∧
    ∀ r s, r ≠ s → 3 * B r s = ((n : ℤ)-1)^2 ∨ 3 * B r s = ((n : ℤ)-1)^2 - 3 := by
  intro B hb hs
  let c := fun (k x : Fin n) => ((univ.filter fun r => x ∈ F r k).card : ℤ)
  have hv : 6 * (∑ r, ∑ s, B r s) = (n : ℤ)^2 * (n-1) * (2*n-1) +
      6 * (∑ k, ∑ x, (c k x - k.val)^2) := flags_variance F hc
  have hd (r : Fin n) : 2 * B r r = (n : ℤ) * (n-1) := by
    simp only [B, inter_self, hc]
    exact sum_indices n
  have pos (k : Fin n) (_ : k ∈ univ) : 0 ≤ ∑ x, (c k x - k.val)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have htot : (n : ℤ)^2 * (n-1) * (2*n-1) ≤ 6 * ∑ r, ∑ s, B r s := by
    linarith [sum_nonneg pos]
  obtain ⟨he,hr⟩ := saturation B hn hd htot hb hs
  refine ⟨?_,hr⟩
  intro k x
  have hzero : ∑ i, ∑ y, (c i y - i.val)^2 = 0 := by linarith
  have hk := (sum_eq_zero_iff_of_nonneg pos).mp hzero k (mem_univ k)
  have hx : (c k x - k.val)^2 = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (c k y - k.val))).mp hk x (mem_univ x)
  have hc' : c k x - k.val = 0 := sq_eq_zero_iff.mp hx
  dsimp [c] at hc'
  omega

/-- The total overlap of two flags can be read off from the two ranks
of each symbol, by counting how many layers contain both. -/
lemma rank_overlap {n : ℕ} (U V : Fin n → Finset (Fin n))
    (p q : Fin n → Fin n)
    (hp : ∀ k x, x ∈ U k ↔ p x < k) (hq : ∀ k x, x ∈ V k ↔ q x < k) :
    (∑ k, ((U k ∩ V k).card : ℤ)) =
      ∑ x, ((n : ℤ) - 1 - max ((p x).val : ℤ) ((q x).val : ℤ)) := by
  have h (k : Fin n) : ((U k ∩ V k).card : ℤ) =
      ∑ x, if max (p x) (q x) < k then (1 : ℤ) else 0 := by
    rw [← card_where]
    have e : U k ∩ V k = univ.filter (fun x => max (p x) (q x) < k) := by
      ext x
      simp [hp, hq]
    rw [e]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← card_where]
  have e : univ.filter (fun k => max (p x) (q x) < k) = Ioi (max (p x) (q x)) := by
    ext k
    simp
  rw [e, Fin.card_Ioi]
  rcases le_total (p x) (q x) with hle|hle
  · rw [max_eq_right hle, max_eq_right (by omega : ((p x).val : ℤ) ≤ (q x).val)]
    have := (q x).isLt
    omega
  · rw [max_eq_left hle, max_eq_left (by omega : ((q x).val : ℤ) ≤ (p x).val)]
    have := (p x).isLt
    omega

lemma flag_distance {n : ℕ} (U V : Fin n → Finset (Fin n)) (p q : Fin n → Fin n)
    (hp : ∀ k x, x ∈ U k ↔ p x < k) (hq : ∀ k x, x ∈ V k ↔ q x < k)
    (bp : Function.Bijective p) (bq : Function.Bijective q) :
    (∑ x, |((p x).val : ℤ) - (q x).val|) =
      (n : ℤ) * (n-1) - 2 * ∑ k, ((U k ∩ V k).card : ℤ) := by
  rw [rank_overlap U V p q hp hq]
  have h (x : Fin n) :
      |((p x).val : ℤ) - (q x).val| =
        2 * max ((p x).val : ℤ) ((q x).val : ℤ) - (p x).val - (q x).val := by
    rw [abs_eq_max_neg]
    omega
  have h1 : ∑ x, ((p x).val : ℤ) = ∑ x : Fin n, (x.val : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective p bp) (fun z => (z.val : ℤ))
  have h2 : ∑ x, ((q x).val : ℤ) = ∑ x : Fin n, (x.val : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective q bq) (fun z => (z.val : ℤ))
  rw [sum_congr rfl (fun x _ => h x)]
  simp only [sum_sub_distrib, ← mul_sum, h1, h2, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin]
  linarith [sum_indices n]

/-- The permutation sending each symbol to its position has inverse the
row of the desired square. -/
lemma position_square {n : ℕ} (p : Fin n → Fin n → Fin n)
    (hr : ∀ r, Function.Bijective (p r))
    (hc : ∀ x, Function.Bijective (fun r => p r x)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ ∀ r s,
      rowDist L r s = ∑ x, |((p r x).val : ℤ) - (p s x).val| := by
  let e r := Equiv.ofBijective (p r) (hr r)
  let L := fun r => (e r).symm
  refine ⟨fun r => L r, ⟨fun r => (L r).bijective, ?_⟩, ?_⟩
  · intro j
    rw [← Finite.injective_iff_bijective]
    intro r s hrs
    apply (hc (L r j)).1
    change e r (L r j) = e s (L r j)
    change (e r).symm j = (e s).symm j at hrs
    unfold L
    rw [Equiv.apply_symm_apply, hrs, Equiv.apply_symm_apply]
  · intro r s
    unfold rowDist
    rw [← Equiv.sum_comp (e r)]
    apply sum_congr rfl
    intro x _
    rw [← Equiv.sum_comp (e s)]
    simp [L, e]

/-- The overlaps force the column condition as well as the two adjacent distances. -/
lemma from_flags {n : ℕ} (hn : n % 3 = 1)
    (F : Fin n → Fin n → Finset (Fin n)) (hm : ∀ r, Monotone (F r))
    (hc : ∀ r k, (F r k).card = k.val) :
    let B := fun r s => ∑ k, ((F r k ∩ F s k).card : ℤ)
    (∀ r s, r ≠ s → 3 * B r s ≤ ((n : ℤ)-1)^2) →
    ((n : ℤ)*(n-1) ≤ 3 * ∑ r, ∑ s,
      if r ≠ s ∧ 3 * B r s < ((n : ℤ)-1)^2 then (1 : ℤ) else 0) →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ ∀ r s, r < s →
      3 * rowDist L r s - (n : ℤ)*(n+1) = -2 ∨
      3 * rowDist L r s - (n : ℤ)*(n+1) = 4 := by
  intro B hb hs
  obtain ⟨bal, values⟩ := flags_balance F hc hn hb hs
  choose p bp rep using fun r => rank_flag (F r) (hm r) (hc r)
  have cols (x : Fin n) : Function.Bijective (fun r => p r x) := by
    apply perm_of_counts
    intro k
    have hf : univ.filter (fun r => p r x < k) = univ.filter (fun r => x ∈ F r k) := by
      ext r
      simp only [mem_filter, rep]
    rw [hf, bal]
  obtain ⟨L, hL, d⟩ := position_square p bp cols
  refine ⟨L, hL, ?_⟩
  intro r s hrs
  rw [d, flag_distance (F r) (F s) (p r) (p s) (rep r) (rep s) (bp r) (bp s)]
  rcases values r s hrs.ne with h|h
  · left
    linarith
  · right
    linarith

/- The position and total-distance arguments below adapt @amp2600's proof of R1.H1
at 00fe0df50663a03c29c797425789b8f30d19c718. We retain the slack to recover equality. -/
section Lower

theorem row_sum (k : ℕ) : 2 * ∑ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) * (k + 1) := by
  have h1 : ∀ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) - i := by
    intro i hi
    have : (i : ℤ) < k := by exact_mod_cast mem_range.mp hi
    rw [abs_of_neg (by linarith)]; ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_const, card_range]
  have h2 := sum_range_id_mul_two k
  have h3 : (∑ i ∈ range k, (i : ℤ)) * 2 = (k : ℤ) * (k - 1) := by
    have : ((∑ i ∈ range k, i : ℕ) : ℤ) * 2 = ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast h2
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · push_cast [Nat.cast_sub hk] at this; linarith
  simp only [nsmul_eq_mul]
  nlinarith [h3]

/-- `3 ∑_{i,j<n} |i - j| = n^3 - n`. -/
theorem double_sum (n : ℕ) :
    3 * ∑ i ∈ range n, ∑ j ∈ range n, |(i : ℤ) - j| = (n : ℤ) ^ 3 - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)]
    rw [sum_add_distrib]
    have hr := row_sum k
    have hr' : 2 * ∑ j ∈ range k, |(k : ℤ) - j| = (k : ℤ) * (k + 1) := by
      rw [← hr]; congr 1; apply sum_congr rfl; intro j _; rw [abs_sub_comm]
    push_cast
    simp only [sub_self, abs_zero, add_zero]
    nlinarith [ih, hr, hr']

theorem symm_split {n : ℕ} (f : Fin n → Fin n → ℤ) (hf : ∀ a b, f a b = f b a) :
    ∑ a, ∑ b, f a b = 2 * (∑ a, ∑ b, if a < b then f a b else 0) + ∑ a, f a a := by
  have hpt : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f b a else 0) +
      (if a = b then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le, hf a b]
  have hsw : (∑ a, ∑ b, if b < a then f b a else 0) = ∑ a, ∑ b, if a < b then f a b else 0 :=
    Finset.sum_comm
  have hd : (∑ a : Fin n, ∑ b : Fin n, if a = b then f a b else 0) = ∑ a, f a a := by
    apply sum_congr rfl; intro a _; simp
  calc ∑ a, ∑ b, f a b
      = ∑ a, ∑ b, ((if a < b then f a b else 0) + (if b < a then f b a else 0) +
          (if a = b then f a b else 0)) := by
        apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; exact hpt a b
    _ = _ := by simp only [sum_add_distrib]; rw [hsw, hd]; ring

variable {n : ℕ} {L : Fin n → Fin n → Fin n}

theorem L_pos (h : IsLatin L) (r s : Fin n) : L r ((Equiv.ofBijective _ (h.1 r)).symm s) = s :=
  Equiv.ofBijective_apply_symm_apply _ (h.1 r) s

theorem rowDist_eq (h : IsLatin L) (r₁ r₂ : Fin n) :
    rowDist L r₁ r₂ = ∑ s, |(((Equiv.ofBijective _ (h.1 r₁)).symm s : ℕ) : ℤ) - ((Equiv.ofBijective _ (h.1 r₂)).symm s : ℕ)| := by
  unfold rowDist
  have hin : ∀ c₁ : Fin n, (∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0)
      = |(c₁ : ℤ) - ((Equiv.ofBijective _ (h.1 r₂)).symm (L r₁ c₁) : ℕ)| := by
    intro c₁
    have hc : ∀ c₂ : Fin n, (L r₁ c₁ = L r₂ c₂) ↔ ((Equiv.ofBijective _ (h.1 r₂)).symm (L r₁ c₁) = c₂) := by
      intro c₂
      rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
    simp_rw [hc]
    simp
  simp_rw [hin]
  exact (Equiv.sum_comp (Equiv.ofBijective _ (h.1 r₁)).symm
    (fun c₁ => |(c₁ : ℤ) - ((Equiv.ofBijective _ (h.1 r₂)).symm (L r₁ c₁) : ℕ)|)).symm.trans (by
      apply sum_congr rfl; intro s _
      have : L r₁ ((Equiv.ofBijective _ (h.1 r₁)).symm s) = s := L_pos h r₁ s
      simp only [this])

theorem pos_bij (h : IsLatin L) (s : Fin n) : Function.Bijective (fun r => (Equiv.ofBijective _ (h.1 r)).symm s) := by
  rw [← Finite.injective_iff_bijective]
  intro r r' hr
  have h1 := L_pos h r s
  have h2 := L_pos h r' s
  simp only at hr
  rw [hr] at h1
  exact (h.2 ((Equiv.ofBijective _ (h.1 r')).symm s)).1 (h1.trans h2.symm)

theorem rowDist_even (h : IsLatin L) (r₁ r₂ : Fin n) : 2 ∣ rowDist L r₁ r₂ := by
  rw [rowDist_eq h]
  have hab : ∀ a b : ℤ, |a - b| = a + b - 2 * min a b := by
    intro a b
    rcases le_total a b with hh | hh
    · rw [abs_of_nonpos (by linarith), min_eq_left hh]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right hh]; ring
  simp_rw [hab, sum_sub_distrib, sum_add_distrib]
  have e1 : ∑ s, (((Equiv.ofBijective _ (h.1 r₁)).symm s : ℕ) : ℤ) = ∑ c : Fin n, ((c : ℕ) : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective _ (h.1 r₁)).symm (fun c : Fin n => ((c : ℕ) : ℤ))
  have e2 : ∑ s, (((Equiv.ofBijective _ (h.1 r₂)).symm s : ℕ) : ℤ) = ∑ c : Fin n, ((c : ℕ) : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective _ (h.1 r₂)).symm (fun c : Fin n => ((c : ℕ) : ℤ))
  rw [e1, e2, ← mul_sum]
  exact ⟨(∑ c : Fin n, ((c : ℕ) : ℤ)) - ∑ s, min (((Equiv.ofBijective _ (h.1 r₁)).symm s : ℕ) : ℤ) ((Equiv.ofBijective _ (h.1 r₂)).symm s : ℕ),
    by ring⟩

theorem total (h : IsLatin L) :
    3 * ∑ r₁, ∑ r₂, rowDist L r₁ r₂ = n * ((n : ℤ) ^ 3 - n) := by
  simp_rw [rowDist_eq h]
  have hs : ∀ s : Fin n, ∑ r₁, ∑ r₂, |(((Equiv.ofBijective _ (h.1 r₁)).symm s : ℕ) : ℤ) - ((Equiv.ofBijective _ (h.1 r₂)).symm s : ℕ)| =
      ∑ i : Fin n, ∑ j : Fin n, |((i : ℕ) : ℤ) - (j : ℕ)| := by
    intro s
    let e := Equiv.ofBijective _ (pos_bij h s)
    rw [← Equiv.sum_comp e (fun i => ∑ j : Fin n, |((i : ℕ) : ℤ) - (j : ℕ)|)]
    apply sum_congr rfl; intro r₁ _
    exact (Equiv.sum_comp e (fun j => |((e r₁ : ℕ) : ℤ) - (j : ℕ)|)).symm.trans rfl |>.symm
  have hre : ∑ r₁ : Fin n, ∑ r₂ : Fin n, ∑ s : Fin n,
      |(((Equiv.ofBijective _ (h.1 r₁)).symm s : ℕ) : ℤ) - ((Equiv.ofBijective _ (h.1 r₂)).symm s : ℕ)| =
      ∑ s : Fin n, ∑ r₁ : Fin n, ∑ r₂ : Fin n, |(((Equiv.ofBijective _ (h.1 r₁)).symm s : ℕ) : ℤ) - ((Equiv.ofBijective _ (h.1 r₂)).symm s : ℕ)| := by
    rw [sum_congr rfl (fun r₁ _ => Finset.sum_comm)]
    exact Finset.sum_comm
  rw [hre, sum_congr rfl (fun s _ => hs s), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hd := double_sum n
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i : ℤ) - j|)] at hd
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)] at hd
  rw [← hd]; ring

theorem lower_with_equality (h : IsLatin L) (hn : n % 3 = 1) :
    (4 * n * (n - 1) / 9 : ℚ) ≤ imbalance L ∧
    (imbalance L = (4 * n * (n - 1) / 9 : ℚ) → ∀ a b, a ≠ b →
      3 * rowDist L a b - (n : ℤ) * (n + 1) = -2 ∨
      3 * rowDist L a b - (n : ℤ) * (n + 1) = 4) := by
  set x : Fin n → Fin n → ℤ := fun r₁ r₂ => 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) with hx
  have hN : ((n : ℤ) * (n + 1)) % 6 = 2 := by
    have hn6 : (n : ℤ) % 6 = 1 ∨ (n : ℤ) % 6 = 4 := by omega
    rcases hn6 with h1 | h1 <;> rw [Int.mul_emod, Int.add_emod, h1] <;> norm_num
  have hpt : ∀ r₁ r₂, 8 + x r₁ r₂ ≤ 3 * |x r₁ r₂| := by
    intro r₁ r₂
    obtain ⟨t, ht⟩ := rowDist_even h r₁ r₂
    have hx6 : x r₁ r₂ = 6 * t - (n : ℤ) * (n + 1) := by simp only [hx, ht]; ring
    rcases abs_cases (x r₁ r₂) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
  -- sums over r₁ < r₂
  set P : (Fin n → Fin n → ℤ) → ℤ := fun f => ∑ a, ∑ b, if a < b then f a b else 0 with hP
  have hsymD : ∀ a b, rowDist L a b = rowDist L b a := by
    intro a b; rw [rowDist_eq h, rowDist_eq h]; apply sum_congr rfl; intro s _; rw [abs_sub_comm]
  have hdiag : ∀ a, rowDist L a a = 0 := by intro a; rw [rowDist_eq h]; simp
  have hD := symm_split (fun a b => rowDist L a b) hsymD
  simp only [hdiag, sum_const_zero, add_zero] at hD
  have hT := total h
  have hM := symm_split (n := n) (fun (_ : Fin n) (_ : Fin n) => (1 : ℤ)) (fun _ _ => rfl)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hM
  -- hM : n * n = 2 * P 1 + n
  have hsumx : P x = 3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1) := by
    simp only [hP, hx, mul_sum]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _
    split_ifs <;> ring
  have hx0 : P x = 0 := by
    rw [hsumx]
    have e1 : (2 : ℤ) * P (fun a b => rowDist L a b) = ∑ a, ∑ b, rowDist L a b := hD.symm
    have e2 : (2 : ℤ) * P (fun _ _ => 1) = n * n - n := by simp only [hP]; linarith
    have : (2 : ℤ) * (3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1)) = 0 := by
      have := hT
      nlinarith [e1, e2, hT]
    linarith
  have hineq : 8 * P (fun _ _ => 1) + P x ≤ 3 * P (fun a b => |x a b|) := by
    simp only [hP, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro a _; apply sum_le_sum; intro b _
    split_ifs
    · linarith [hpt a b]
    · simp
  have hM2 : (2 : ℤ) * P (fun _ _ => 1) = n * n - n := by simp only [hP]; linarith
  have hfin : (8 : ℤ) * (n * n - n) ≤ 6 * P (fun a b => |x a b|) := by nlinarith [hineq, hx0, hM2]
  have himb : imbalance L = (1 / 3 : ℚ) * (P (fun a b => |x a b|) : ℚ) := by
    simp only [imbalance, hP, hx]
    push_cast
    rfl
  rw [himb]
  constructor
  · have hq : (8 : ℚ) * (n * n - n) ≤ 6 * (P (fun a b => |x a b|) : ℚ) := by
      exact_mod_cast hfin
    nlinarith [hq]
  intro heq
  have hq : (8 : ℚ) * (n * n - n) = 6 * (P (fun a b => |x a b|) : ℚ) := by
    linarith
  have hi : (8 : ℤ) * (n * n - n) = 6 * P (fun a b => |x a b|) := by
    exact_mod_cast hq
  have ht : 8 * P (fun _ _ => 1) + P x = 3 * P (fun a b => |x a b|) := by
    linarith only [hi, hx0, hM2]
  simp only [hP, mul_sum, ← sum_add_distrib] at ht
  have e := tight (n := n) _ _ (by
    intro a b
    split_ifs
    · linarith [hpt a b]
    · simp) ht
  have hl (a b : Fin n) (hab : a < b) : x a b = -2 ∨ x a b = 4 := by
    have eq := e a b
    simp only [if_pos hab, mul_one] at eq
    rcases abs_cases (x a b) with ⟨hh, _⟩|⟨hh, _⟩ <;> rw [hh] at eq <;> omega
  intro a b hab
  rcases lt_or_gt_of_ne hab with hlt|hlt
  · exact hl a b hlt
  · rw [hsymD]
    exact hl b a hlt

end Lower

/- Adapted from @jan23456789's proof of R1.H2.R1, same commit as above. -/
theorem rowDist_symm {n : ℕ} (L : Fin n → Fin n → Fin n) (a b : Fin n) :
    rowDist L a b = rowDist L b a := by
  unfold rowDist
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  by_cases h : L a v = L b u
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-- A row of a Latin square is at distance `0` from itself. -/
theorem rowDist_self {n : ℕ} {L : Fin n → Fin n → Fin n} (h : IsLatin L) (a : Fin n) :
    rowDist L a a = 0 := by
  unfold rowDist
  apply sum_eq_zero; intro c₁ _; apply sum_eq_zero; intro c₂ _
  split_ifs with hc
  · have : c₁ = c₂ := (h.1 a).1 hc
    subst this; simp
  · rfl

/-- If every pair of rows has `3 d - n(n+1) ∈ {-2, 4}` and the distances have the right total,
the imbalance is exactly `4n(n-1)/9`. -/
theorem imbalance_eq_of_two_values {n : ℕ} {L : Fin n → Fin n → Fin n} (h : IsLatin L)
    (hT : 3 * ∑ r₁, ∑ r₂, rowDist L r₁ r₂ = n * ((n : ℤ) ^ 3 - n))
    (hx : ∀ r₁ r₂ : Fin n, r₁ < r₂ →
      3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) = -2 ∨ 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) = 4) :
    imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  set x : Fin n → Fin n → ℤ := fun r₁ r₂ => 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) with hxdef
  set P : (Fin n → Fin n → ℤ) → ℤ := fun f => ∑ a, ∑ b, if a < b then f a b else 0 with hP
  have hD := symm_split (fun a b => rowDist L a b) (rowDist_symm L)
  simp only [rowDist_self h, sum_const_zero, add_zero] at hD
  have hM := symm_split (n := n) (fun (_ : Fin n) (_ : Fin n) => (1 : ℤ)) (fun _ _ => rfl)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hM
  have hsumx : P x = 3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1) := by
    simp only [hP, hxdef, mul_sum]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _
    split_ifs <;> ring
  have hM2 : (2 : ℤ) * P (fun _ _ => 1) = n * n - n := by
    simp only [hP]; linarith
  have hx0 : P x = 0 := by
    rw [hsumx]
    have e1 : (2 : ℤ) * P (fun a b => rowDist L a b) = ∑ a, ∑ b, rowDist L a b := hD.symm
    have : (2 : ℤ) * (3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1)) = 0 := by
      nlinarith [e1, hM2, hT]
    linarith
  have heq : 3 * P (fun a b => |x a b|) = 8 * P (fun _ _ => 1) + P x := by
    simp only [hP, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
    split_ifs with hab
    · rcases hx a b hab with h1 | h1
      · have h2 : x a b = -2 := h1
        rw [h2]; norm_num
      · have h2 : x a b = 4 := h1
        rw [h2]; norm_num
    · simp
  have himb : imbalance L = (1 / 3 : ℚ) * (P (fun a b => |x a b|) : ℚ) := by
    simp only [imbalance, hP, hxdef]
    push_cast
    rfl
  rw [himb]
  have hfin : (3 : ℤ) * P (fun a b => |x a b|) = 4 * (n * n - n) := by rw [heq, hx0]; linarith
  have hq : (3 : ℚ) * (P (fun a b => |x a b|) : ℚ) = 4 * (n * n - n) := by exact_mod_cast hfin
  linarith

/-- Row distances of the cyclic square `L r c = e⁻¹(c) - r`. -/
theorem rowDist_cyclic {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n) (r₁ r₂ : Fin n) :
    rowDist (fun r c => e.symm c - r) r₁ r₂ =
      ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)| := by
  unfold rowDist
  have hin : ∀ c₁ : Fin n,
      (∑ c₂ : Fin n, if e.symm c₁ - r₁ = e.symm c₂ - r₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0)
        = |(c₁ : ℤ) - ((e (e.symm c₁ + (r₂ - r₁)) : ℕ) : ℤ)| := by
    intro c₁
    have hc : ∀ c₂ : Fin n,
        (e.symm c₁ - r₁ = e.symm c₂ - r₂) ↔ (e (e.symm c₁ + (r₂ - r₁)) = c₂) := by
      intro c₂
      constructor
      · intro hh
        have h2 : e.symm c₂ = e.symm c₁ + (r₂ - r₁) := by
          have h3 : e.symm c₂ = (e.symm c₂ - r₂) + r₂ := by abel
          rw [h3, ← hh]; abel
        rw [← h2]; simp
      · intro hh
        rw [← hh, Equiv.symm_apply_apply]; abel
    simp_rw [hc]
    simp
  simp_rw [hin]
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl; intro x _
  simp

/-- The distances of the cyclic square add up as for every Latin square. -/
theorem total_cyclic {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n) :
    3 * ∑ r₁ : Fin n, ∑ r₂ : Fin n,
        ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)|
      = n * ((n : ℤ) ^ 3 - n) := by
  have h1 : ∀ r₁ : Fin n,
      ∑ r₂ : Fin n, ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)|
        = ∑ i : Fin n, ∑ j : Fin n, |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := by
    intro r₁
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp e (fun i => ∑ j : Fin n, |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)|)]
    apply sum_congr rfl; intro x _
    exact Equiv.sum_comp (((Equiv.subRight r₁).trans (Equiv.addLeft x)).trans e)
      (fun j => |((e x : ℕ) : ℤ) - ((j : ℕ) : ℤ)|)
  simp_rw [h1]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := double_sum n
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i : ℤ) - j|)] at hd
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)] at hd
  rw [← hd]; ring

/-- A near-perfect permutation gives a Latin square of minimum imbalance. -/
theorem cyclic {n : ℕ} (hn : n % 3 = 1) (σ : Fin n → Fin n) (hσ : Function.Bijective σ)
    (hD : ∀ t : Fin n, (t : ℕ) ≠ 0 →
      (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
        ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ Fin n, ∀ x, e x = σ x := ⟨Equiv.ofBijective σ hσ, fun _ => rfl⟩
  have hL : IsLatin (fun r c : Fin n => e.symm c - r) := by
    refine ⟨fun r => ?_, fun c => ?_⟩
    · exact (Equiv.subRight r).bijective.comp e.symm.bijective
    · exact (Equiv.subLeft (e.symm c)).bijective
  refine ⟨fun r c => e.symm c - r, hL, ?_⟩
  apply imbalance_eq_of_two_values hL
  · simp_rw [rowDist_cyclic e]
    exact total_cyclic e
  · intro r₁ r₂ hlt
    rw [rowDist_cyclic e]
    have ht : ((r₂ - r₁ : Fin n) : ℕ) ≠ 0 := by
      intro h0
      have h1 : r₂ - r₁ = 0 := Fin.ext (by simpa using h0)
      exact (ne_of_gt hlt) (sub_eq_zero.mp h1)
    have hdvd : (3 : ℤ) ∣ ((n : ℤ) - 1) * (n + 2) := Dvd.dvd.mul_right (by omega) _
    have h3 : ((n : ℤ) - 1) * (n + 2) / 3 * 3 = ((n : ℤ) - 1) * (n + 2) := Int.ediv_mul_cancel hdvd
    have hk : ((n : ℤ) - 1) * (n + 2) = (n : ℤ) * (n + 1) - 2 := by ring
    simp_rw [he]
    rcases hD (r₂ - r₁) ht with h | h
    · left; rw [h]; linarith
    · right; rw [h]; linarith

/-- The shift sums for `t` and `-t` agree. -/
theorem shift_symm {n : ℕ} [NeZero n] (σ : Fin n → Fin n) (t : Fin n) :
    ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| =
      ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + (-t)) : ℕ) : ℤ)| := by
  rw [← Equiv.sum_comp (Equiv.addRight t)
    (fun x => |((σ x : ℕ) : ℤ) - ((σ (x + (-t)) : ℕ) : ℤ)|)]
  apply sum_congr rfl; intro x _
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  rw [abs_sub_comm]

/-- Variant of `cyclic`: by symmetry it suffices to check the shifts `t` with `2t ≤ n`. -/
theorem cyclic_half {n : ℕ} (hn : n % 3 = 1) (σ : Fin n → Fin n) (hσ : Function.Bijective σ)
    (hD : ∀ t : Fin n, (t : ℕ) ≠ 0 → 2 * (t : ℕ) ≤ n →
      (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
        ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  apply cyclic hn σ hσ
  intro t ht
  by_cases h2 : 2 * (t : ℕ) ≤ n
  · exact hD t ht h2
  · have hlt : (t : ℕ) < n := t.isLt
    have hneg : ((-t : Fin n) : ℕ) = n - (t : ℕ) := by
      rw [Fin.val_neg']
      exact Nat.mod_eq_of_lt (by omega)
    have h3 := hD (-t) (by rw [hneg]; omega) (by rw [hneg]; omega)
    rw [shift_symm σ t]
    exact h3

lemma perm_count {n : ℕ} (p : Fin n → Fin n) (hp : Function.Bijective p) (k : Fin n) :
    (univ.filter fun i => p i < k).card = k.val := by
  have he : univ.filter (fun i => i < k) = Iio k := by ext; simp
  have hs := Equiv.sum_comp (Equiv.ofBijective p hp) (fun i => if i < k then (1 : ℤ) else 0)
  change (∑ i, if p i < k then (1 : ℤ) else 0) = _ at hs
  rw [← card_where (fun i => p i < k), ← card_where (fun i => i < k), he, Fin.card_Iio] at hs
  exact_mod_cast hs

/-- Every attaining square has exactly one third of the ordered pairs strict. -/
lemma strict_count {n : ℕ} (L : Fin n → Fin n → Fin n) (hL : IsLatin L)
    (B : Fin n → Fin n → ℤ)
    (d : ∀ r s, rowDist L r s = (n : ℤ) * (n-1) - 2 * B r s)
    (values : ∀ r s, r ≠ s → 3 * B r s = ((n : ℤ)-1)^2 ∨
      3 * B r s = ((n : ℤ)-1)^2 - 3) :
    (n : ℤ)*(n-1) = 3 * ∑ r, ∑ s,
      if r ≠ s ∧ 3 * B r s < ((n : ℤ)-1)^2 then (1 : ℤ) else 0 := by
  let E := fun r s => if r ≠ s ∧ 3 * B r s < ((n : ℤ)-1)^2 then (1 : ℤ) else 0
  let A := (n : ℤ)*(n+1)-2
  have he (r s : Fin n) :
      3 * rowDist L r s = A + 6 * E r s - if r = s then A else 0 := by
    by_cases hrs : r = s
    · subst s
      simp [rowDist_self hL, E]
    · rw [if_neg hrs, d]
      dsimp [A, E]
      rcases values r s hrs with h|h
      · rw [if_neg (by omega)]
        linarith
      · rw [if_pos (by exact ⟨hrs, by omega⟩)]
        linarith
  have ht := total hL
  simp only [mul_sum, he, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, if_true] at ht
  change (n : ℤ)*(n-1) = 3 * ∑ r, ∑ s, E r s
  simp only [← mul_sum] at ht
  unfold A at ht
  linarith only [ht]

/-- In every admissible order the original minimum is equivalent to this
intersection packing condition on independent flags. -/
theorem flags_iff {n : ℕ} (hn : n % 3 = 1) :
    IsLeast {I : ℚ | ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = I}
      (4 * n * (n - 1) / 9 : ℚ) ↔
    ∃ F : Fin n → Fin n → Finset (Fin n), (∀ r, Monotone (F r)) ∧
      (∀ r k, (F r k).card = k.val) ∧
      (let B := fun r s => ∑ k, ((F r k ∩ F s k).card : ℤ)
       (∀ r s, r ≠ s → 3 * B r s ≤ ((n : ℤ)-1)^2) ∧
       ((n : ℤ)*(n-1) ≤ 3 * ∑ r, ∑ s,
         if r ≠ s ∧ 3 * B r s < ((n : ℤ)-1)^2 then (1 : ℤ) else 0)) := by
  constructor
  · rintro ⟨⟨L, hL, hopt⟩, _⟩
    let p := fun r => (Equiv.ofBijective _ (hL.1 r)).symm
    let F := fun r k => univ.filter (fun x => p r x < k)
    have rep (r k x : Fin n) : x ∈ F r k ↔ p r x < k := by simp [F]
    refine ⟨F, ?_, fun r k => perm_count (p r) (p r).bijective k, ?_⟩
    · intro r a b hab x hx
      exact (rep r b x).mpr (lt_of_lt_of_le ((rep r a x).mp hx) hab)
    let B := fun r s => ∑ k, ((F r k ∩ F s k).card : ℤ)
    have d (r s : Fin n) : rowDist L r s = (n : ℤ) * (n-1) - 2 * B r s := by
      rw [rowDist_eq hL]
      exact flag_distance (F r) (F s) (p r) (p s) (rep r) (rep s)
        (p r).bijective (p s).bijective
    have vals (r s : Fin n) (hrs : r ≠ s) :
        3 * B r s = ((n : ℤ)-1)^2 ∨ 3 * B r s = ((n : ℤ)-1)^2 - 3 := by
      have h := (lower_with_equality hL hn).2 hopt r s hrs
      rw [d] at h
      rcases h with h|h
      · left
        linarith
      · right
        linarith
    refine ⟨?_, (strict_count L hL B d vals).le⟩
    intro r s hrs
    exact (vals r s hrs).elim (fun h => h.le) (fun h => h.trans_le (by omega))
  · rintro ⟨F, hm, hc, hb, hs⟩
    obtain ⟨L, hL, hv⟩ := from_flags hn F hm hc hb hs
    refine ⟨⟨L, hL, imbalance_eq_of_two_values hL (total hL) hv⟩, ?_⟩
    rintro b ⟨M, hM, rfl⟩
    exact (lower_with_equality hM hn).1

/- The certificate is a pair of naturals, one byte per rank and one per inverse
entry, least significant byte first. All tests are reduced in the kernel. -/
lemma all_ok (p : ℕ → Bool) (k : ℕ)
    (h : Nat.rec (motive := fun _ => Bool) true (fun i b => b && p i) k = true) :
    ∀ i < k, p i = true := by
  induction k with
  | zero => exact fun i hi => False.elim ((Nat.not_lt_zero i) hi)
  | succ k ih =>
    change (Nat.rec (motive := fun _ => Bool) true (fun i b => b && p i) k && p k) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · exact ih ha i hlt
    · exact hb

lemma acc_sum (f : ℕ → ℕ) (k : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i b => b + f i) k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih]

theorem check_code (n code inv a : ℕ) (hn : n % 3 = 1)
    (ha : (a : ℤ) = ((n : ℤ) - 1) * (n + 2) / 3) :
    let dig := fun (c i : ℕ) => c / 256 ^ i % 256 % n
    let allB := fun (p : ℕ → Bool) =>
      Nat.rec (motive := fun _ => Bool) true (fun i b => b && p i)
    let gap := fun (x y : ℕ) => x - y + (y - x)
    let cell := fun (t i : ℕ) => gap (dig code i) (dig code ((i + t) % n))
    let dist := fun t => Nat.rec (motive := fun _ => ℕ) 0 (fun i b => b + cell t i) n
    allB (fun i => dig inv (dig code i) == i) n = true →
    allB (fun j => (dist (j+1) == a) || (dist (j+1) == a+2)) (n/2) = true →
    IsLeast {I : ℚ | ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = I}
      (4 * n * (n - 1) / 9 : ℚ) := by
  intro dig allB gap cell dist hi hd
  have hpos : 0 < n := by omega
  let rank := fun (c : ℕ) (i : Fin n) => (⟨dig c i.val, Nat.mod_lt _ hpos⟩ : Fin n)
  have hinv : Function.LeftInverse (rank inv) (rank code) := by
    intro i
    apply Fin.ext
    exact eq_of_beq (all_ok (fun j => dig inv (dig code j) == j) n hi i.val i.isLt)
  have hbij := hinv.injective.bijective_of_finite
  have hD (t : Fin n) :
      (∑ x : Fin n, |((rank code x : ℕ) : ℤ) - ((rank code (x + t) : ℕ) : ℤ)|) =
        (dist t.val : ℤ) := by
    unfold dist
    rw [acc_sum (cell t.val) n, ← Fin.sum_univ_eq_sum_range (cell t.val), Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    change |(dig code x.val : ℤ) - dig code ((x.val + t.val) % n)| =
      (gap (dig code x.val) (dig code ((x.val + t.val) % n)) : ℤ)
    unfold gap
    rw [abs_eq_max_neg]
    omega
  refine ⟨cyclic_half hn (rank code) hbij ?_, ?_⟩
  · intro t ht hhalf
    have he := all_ok (fun j => (dist (j+1) == a) ||
      (dist (j+1) == a+2)) (n/2) hd (t.val-1) (by omega)
    rw [hD, ← ha]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t.val)] at he
    rcases Bool.or_eq_true_iff.mp he with hl|hr
    · left
      rw [eq_of_beq hl]
    · right
      rw [eq_of_beq hr]
      push_cast
      rfl
  · rintro b ⟨L, hL, rfl⟩
    exact (lower_with_equality hL hn).1

/- Certificate sources. Xia, Gomes, Selman and Szeider, arXiv:2603.08322v2,
gave the lower bound and the initial examples. The numerical rank inputs
through 79 come from Trlstanc's collection (feb33ce1, including earlier
contributors), 85 from retiredrats (5d3c2d4f), and 82 and 97 from Nazeeh
Abdul-Hadi. All 30 were read from
https://github.com/nazeeh111/open-mathematics/blob/main/problems/30-latin-square-imbalance/lean/Witnesses.lean
and are checked here with independently computed inverses.

The last two rank inputs, 106 and 109, are new in this work. For 106 the
search used x ↦ 23x+53 modulo 106 and a final interchange of ranks 1,2.
For 109 it used the nonzero squares and multiplication by 33 modulo 109.
The searches and their symmetry assumptions are unnecessary for checking.
See LeftToSolve Wiki records 1129fbe9784b1a25b2fc and a40cc63be522519c08d1. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_1 :
    IsLeast {I : ℚ | ∃ L : Fin 1 → Fin 1 → Fin 1, IsLatin L ∧ imbalance L = I}
      (4 * 1 * (1 - 1) / 9 : ℚ) := by
  exact check_code 1
    0x0
    0x0
    0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_4 :
    IsLeast {I : ℚ | ∃ L : Fin 4 → Fin 4 → Fin 4, IsLatin L ∧ imbalance L = I}
      (4 * 4 * (4 - 1) / 9 : ℚ) := by
  exact check_code 4
    0x30201
    0x2010003
    6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_7 :
    IsLeast {I : ℚ | ∃ L : Fin 7 → Fin 7 → Fin 7, IsLatin L ∧ imbalance L = I}
      (4 * 7 * (7 - 1) / 9 : ℚ) := by
  exact check_code 7
    0x6040205000103
    0x6030500040102
    18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_10 :
    IsLeast {I : ℚ | ∃ L : Fin 10 → Fin 10 → Fin 10, IsLatin L ∧ imbalance L = I}
      (4 * 10 * (10 - 1) / 9 : ℚ) := by
  exact check_code 10
    0x1030805020906070004
    0x4070203060008050901
    36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_13 :
    IsLeast {I : ℚ | ∃ L : Fin 13 → Fin 13 → Fin 13, IsLatin L ∧ imbalance L = I}
      (4 * 13 * (13 - 1) / 9 : ℚ) := by
  exact check_code 13
    0xc08070309040b02000605010a
    0xc0600080b0a03020709050104
    60 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_16 :
    IsLeast {I : ℚ | ∃ L : Fin 16 → Fin 16 → Fin 16, IsLatin L ∧ imbalance L = I}
      (4 * 16 * (16 - 1) / 9 : ℚ) := by
  exact check_code 16
    0x50e0c020f0407030a09080001060b0d
    0xb0e000d0107060509020f0a080c0304
    90 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_19 :
    IsLeast {I : ℚ | ∃ L : Fin 19 → Fin 19 → Fin 19, IsLatin L ∧ imbalance L = I}
      (4 * 19 * (19 - 1) / 9 : ℚ) := by
  exact check_code 19
    0x120f030e070506010c041008090a110b0d02
    0x110307100e0109020405060d0b0c080f000a12
    126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_22 :
    IsLeast {I : ℚ | ∃ L : Fin 22 → Fin 22 → Fin 22, IsLatin L ∧ imbalance L = I}
      (4 * 22 * (22 - 1) / 9 : ℚ) := by
  exact check_code 22
    0x3111301050b0a060d070015020f090e10120c140804
    0xa021304140508060d03100f07010c0e11001509120b
    168 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_25 :
    IsLeast {I : ℚ | ∃ L : Fin 25 → Fin 25 → Fin 25, IsLatin L ∧ imbalance L = I}
      (4 * 25 * (25 - 1) / 9 : ℚ) := by
  exact check_code 25
    0xe0a110110160f091206171402050c15130d180407000b0803
    0x60e13090d081016141218070a02171101040f0b05000c1503
    216 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_28 :
    IsLeast {I : ℚ | ∃ L : Fin 28 → Fin 28 → Fin 28, IsLatin L ∧ imbalance L = I}
      (4 * 28 * (28 - 1) / 9 : ℚ) := by
  exact check_code 28
    0x11b181012071a0a02111300030905190b0804170f15140e0c0d0616
    0x1a150c190800060511171218070402030b140e0a16010d090f131b10
    270 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_31 :
    IsLeast {I : ℚ | ∃ L : Fin 31 → Fin 31 → Fin 31, IsLatin L ∧ imbalance L = I}
      (4 * 31 * (31 - 1) / 9 : ℚ) := by
  exact check_code 31
    0x181a17100f0003090d04120c1d08150b0a02161c1306071b05141e0119110e
    0x4120b071d021e1c0c10050a14011b1a0016130f0e171108090615180d0319
    330 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_34 :
    IsLeast {I : ℚ | ∃ L : Fin 34 → Fin 34 → Fin 34, IsLatin L ∧ imbalance L = I}
      (4 * 34 * (34 - 1) / 9 : ℚ) := by
  exact check_code 34
    0x618171f02160904150e0f1a0c210103080d1b00071019051d20121e1113141c0a0b
    0x14081e0609020f160b201f1c19030407050c1718101500011b110d210a1a121d130e
    396 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_37 :
    IsLeast {I : ℚ | ∃ L : Fin 37 → Fin 37 → Fin 37, IsLatin L ∧ imbalance L = I}
      (4 * 37 * (37 - 1) / 9 : ℚ) := by
  exact check_code 37
    0x18170d162311201d040b130f0512241a1522210903101f1e0e010a001c0614021b080c1907
    0x162013121e0e0d1d0804150124232114061a171f0f190c22021b0a11030007181c10050b09
    468 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_40 :
    IsLeast {I : ℚ | ∃ L : Fin 40 → Fin 40 → Fin 40, IsLatin L ∧ imbalance L = I}
      (4 * 40 * (40 - 1) / 9 : ℚ) := by
  exact check_code 40
    0x16271e2406070a250c0e2201261511100418170b031a090d081905201c132321021f1d1b0f001412
    0x261b2024091d080c0625050b04120e1615271a010a001918031e101f1421110f22230d1713071c02
    546 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_43 :
    IsLeast {I : ℚ | ∃ L : Fin 43 → Fin 43 → Fin 43, IsLatin L ∧ imbalance L = I}
      (4 * 43 * (43 - 1) / 9 : ℚ) := by
  exact check_code 43
    0x131b211f0d2817272420080e25030b00260510062319071e14092a0c1c1d1211010a1a0f18162229150204
    0x100325231a1e221604282127130d0e29081506240502122a0c0b18071f260f1c091120141719001d010a1b
    630 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_46 :
    IsLeast {I : ℚ | ∃ L : Fin 46 → Fin 46 → Fin 46, IsLatin L ∧ imbalance L = I}
      (4 * 46 * (46 - 1) / 9 : ℚ) := by
  exact check_code 46
    0x1e012608121a241f092d2a18190c0b2b02041b0a051d1522100f0d07032011212928060e25231427131c162c1700
    0x24021e230d0c062b092708160e10262d18041b2821220103170705290f15140a13201f1a252a120b191c111d2c00
    720 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_49 :
    IsLeast {I : ℚ | ∃ L : Fin 49 → Fin 49 → Fin 49, IsLatin L ∧ imbalance L = I}
      (4 * 49 * (49 - 1) / 9 : ℚ) := by
  exact check_code 49
    0x1c232c221a16132403281f20041200061b0a0c1d271e29180b210d01300525170807112d260f2f0e09102a1502192b2e14
    0x140a010d2e02061a271c0c12292f2d1725261b1d30202c0319112b05002a230e070b09161e181f08100f21132428041522
    816 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_52 :
    IsLeast {I : ℚ | ∃ L : Fin 52 → Fin 52 → Fin 52, IsLatin L ∧ imbalance L = I}
      (4 * 52 * (52 - 1) / 9 : ℚ) := by
  exact check_code 52
    0x2b072a100224161b032127202f05282c1412330906082e1323111a293125220a32300c1f18171c0f041e0e2d19150b0d0001261d
    0x21131712271d0824333118252901162e1b152a28100a000d2c19070f0e2d06231c221a300c0904110514201e321f260b2b2f0203
    918 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_55 :
    IsLeast {I : ℚ | ∃ L : Fin 55 → Fin 55 → Fin 55, IsLatin L ∧ imbalance L = I}
      (4 * 55 * (55 - 1) / 9 : ℚ) := by
  exact check_code 55
    0x290b251f0c241b14161e2010220e34261828172d0732331c0a2f2312211a03010d0f3506192a02131d30312e08050436091115272c2b00
    0x7142820210c0d1d0b230201113625032734311c2a1a2c332d0e1f30191226242e042f0f1b052b15291632351e060a2213090818101700
    1026 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_58 :
    IsLeast {I : ℚ | ∃ L : Fin 58 → Fin 58 → Fin 58, IsLatin L ∧ imbalance L = I}
      (4 * 58 * (58 - 1) / 9 : ℚ) := by
  exact check_code 58
    0xd391e151f00292f34253005220f01331737322d160e2810272418022a1d200726192c0b351a033138121304090a080c212b06111c2e361b1423
    0x3811280315312a27122f32042617081d332321193020002d091b35371c050214181f292536010f1006222c24390a160c0d0b1a072e0e131e2b34
    1140 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_61 :
    IsLeast {I : ℚ | ∃ L : Fin 61 → Fin 61 → Fin 61, IsLatin L ∧ imbalance L = I}
      (4 * 61 * (61 - 1) / 9 : ℚ) := by
  exact check_code 61
    0x36071d06050d0b112c1231023518011f0f261c20323c150a21081b38330c28240903392e2a0e1e23303b10142f1a3417192227042529132b2d3a371600
    0x2713031a21023c300e20283214101904340518071e0a2b081d150b24292d163a2a220f0c2f0d012611063335122c17371f36251c233b3938091b312e00
    1260 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_64 :
    IsLeast {I : ℚ | ∃ L : Fin 64 → Fin 64 → Fin 64, IsLatin L ∧ imbalance L = I}
      (4 * 64 * (64 - 1) / 9 : ℚ) := by
  exact check_code 64
    0x17353d19101c0c3b2f093e07152a2c0d0a02260e1a080f21231b2724330032313405141f37162e30033620010b3a392d293f223c0413111d1e1838062b122825
    0xe353d0c381211051b163e1f232120183719103103320f01252d0024270d28151c07083a262b3c063f1a331d0a02093b292c3039132f362a34041e0b172e1422
    1386 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_67 :
    IsLeast {I : ℚ | ∃ L : Fin 67 → Fin 67 → Fin 67, IsLatin L ∧ imbalance L = I}
      (4 * 67 * (67 - 1) / 9 : ℚ) := by
  exact check_code 67
    0x31192528301e1b393d0c2e06052a360e410235271c0a164208401437322c3820343c0b24332b231d120410262115183b29112f3a0309070f1f1a223f130d01173e2d00
    0x2b322907023a21130f3b24273430221e26423e103801251d35123f2f17401f1c0816230a3d1b2e3c094114032c1528061a11180b330539202d0d2a0c3736190e310400
    1518 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_70 :
    IsLeast {I : ℚ | ∃ L : Fin 70 → Fin 70 → Fin 70, IsLatin L ∧ imbalance L = I}
      (4 * 70 * (70 - 1) / 9 : ℚ) := by
  exact check_code 70
    0x32071f1413302b3b082a2218313406333e214410361523111a28393825433a1b292c420f121c092d20410c19260e032e053735270b00013c0a1e403d4524042f3f17021d160d
    0x93328231c0b05350a0e3e272b2a143113383645394006161e243f3c252c121929082f3b341d430c0220262d1a3a0401304241212e322218001b110d1f3d4437150717030f10
    1656 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_73 :
    IsLeast {I : ℚ | ∃ L : Fin 73 → Fin 73 → Fin 73, IsLatin L ∧ imbalance L = I}
      (4 * 73 * (73 - 1) / 9 : ℚ) := by
  exact check_code 73
    0x2544342f0324142705152d0c173b2c432128233a1a190a35480f1001181b162e1c093341300b3c0240383f391d362b2211313d3e08474513290e0737320d2026041f461e42122a0600
    0x3013061247390425201e1516223b351d1f0d1b3146260c172445293e3a1a021037410948433619380a07051c282b34332c3c2a3f421103182e2f0f0b3d233227140e01400844212d00
    1800 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_76 :
    IsLeast {I : ℚ | ∃ L : Fin 76 → Fin 76 → Fin 76, IsLatin L ∧ imbalance L = I}
      (4 * 76 * (76 - 1) / 9 : ℚ) := by
  exact check_code 76
    0x2135182d1a292f43442202340f240a283e1b2b491e1c33162a090137150725473b4a30233c201146261419402742001f2c4b48063f083141362e3d12030d39450c32100e04130b173a38051d
    0x1a2a38192c240c43441e1420173b11272b030d0230134a40350a15294512481b3933463c1f232d3e28424b261c3700363a47214904342f22061025093f080e0b053d32162e1801070f41311d
    1950 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_79 :
    IsLeast {I : ℚ | ∃ L : Fin 79 → Fin 79 → Fin 79, IsLatin L ∧ imbalance L = I}
      (4 * 79 * (79 - 1) / 9 : ℚ) := by
  exact check_code 79
    0x3a491b4e2740193e050b112c4c411e1031242307060e3b020d3d302b1d144a0f45171c251f262d47342236293f4b3743042a481218383c0139154221204d2e280833462f1a13160c0935320a440300
    0x4b114221304d1c270c2e021f14414922473518384e1619202405260d043e340b102843331d230f4a292b3d3c2513122a40322c4c0a481a2d081531091b443f2f3936074503060e3b3a461e01371700
    2106 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_82 :
    IsLeast {I : ℚ | ∃ L : Fin 82 → Fin 82 → Fin 82, IsLatin L ∧ imbalance L = I}
      (4 * 82 * (82 - 1) / 9 : ℚ) := by
  exact check_code 82
    0x2c031c20513239300a0d150607402b331427372d1217492f243e160c193d1025291a364f003b2a474d342e460150450544092142131b0b380e3c4e181e434c230f3f4b351f2622281d413a4a310211084804
    0x4d242e1729130f063b012a262321141e0844103834182c074b1a3f2f0e28424c054a3a273e51432b310a400c3239120b1f4e0d15094f1c3035163c3747411d3d0333111948361b492002454622005004252d
    2268 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_85 :
    IsLeast {I : ℚ | ∃ L : Fin 85 → Fin 85 → Fin 85, IsLatin L ∧ imbalance L = I}
      (4 * 85 * (85 - 1) / 9 : ℚ) := by
  exact check_code 85
    0x40b45093242512e48531834162f104d332c171a151439242d3112110d4c13233f21052636501e022b3d384301004a541f08194e1d204f0f290e37441b302506221c4b3b3e27400741035249353c463a28470c0a2a
    0x254b0a4e2f1e2145371226094c03065219294f0c0e34102b0711053e2a1a30084944503b17474d3c432c001c040f31163d3514331f242e20131841224a4248403f363a39461d1b3802530151230d1532540b2d2827
    2436 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_97 :
    IsLeast {I : ℚ | ∃ L : Fin 97 → Fin 97 → Fin 97, IsLatin L ∧ imbalance L = I}
      (4 * 97 * (97 - 1) / 9 : ℚ) := by
  exact check_code 97
    0x3d1f5b35155f1d0c2b1302334b3e5a0d0b3c172f2a265003444d2d2e5949051c283218390a562c3b07125d414c47385e574a4e31525819294306402053015c161e2151370411454208362310140f5422273455604f091b1a24254800463f0e3a30
    0xd5b3136225e52442b303b0e12242c1e4a0c2e4734542f430633041a48281935260353604f39013d321d175d0f553f2d004d45463a584c2940104b070816111f255f205a410a092a3e4e215c1457371b1513025159503c0b183827421c49562305
    3168 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_106 :
    IsLeast {I : ℚ | ∃ L : Fin 106 → Fin 106 → Fin 106, IsLatin L ∧ imbalance L = I}
      (4 * 106 * (106 - 1) / 9 : ℚ) := by
  exact check_code 106
    0x280e184c3a49421c0d6200500f3255514a5e612b20675d454d142a4329532456385a0731633f2d086833152f2621175c66064834590c6022374b1309301a0b02362e1d6547120544575223410139040a3d463540111f3b543e4e5f03256919641e2c5b584f3c1b271610
    0xc415439260a456057330f58533a07483506214a5b124c205a5e0510516630596437251852224e631e164411190413651c4931291736405c462d3e284308564f4d69023d0d4b1f323c5514092762032c0b673b013f502f2415005d6861342b1a2e424738231b0e2a1d5f
    3780 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exact_109 :
    IsLeast {I : ℚ | ∃ L : Fin 109 → Fin 109 → Fin 109, IsLatin L ∧ imbalance L = I}
      (4 * 109 * (109 - 1) / 9 : ℚ) := by
  exact check_code 109
    0x173f090701602a5e2b3b5d194259250d4869440c1f05654c3021282e0046294f551d142f57044d5239432d611e326434165a5b3e6240686b54384703113c0e33581b5c4e534a2c670f0b1c4550104120180213086c371522236a565f24124b661a3d63263a06490a3531512736
    0x1835135b36250d563e0a3841671165622a3a3b5f2c48124c34284502204d2946550e27065c324f215a43601e376b390b2f630844331700043d2d3f03544951422664664e5201095e101415531d58404b222b0c611c6c3c164a1a0f301f242e5d5923056a1969075747311b6850
    3996 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem known_cases {n : ℕ} (hn : n % 3 = 1)
    (hc : n ≤ 85 ∨ n = 97 ∨ n = 106 ∨ n = 109) :
    IsLeast {I : ℚ | ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = I}
      (4 * n * (n - 1) / 9 : ℚ) := by
  by_cases h1 : n = 1
  · subst n
    exact exact_1
  by_cases h4 : n = 4
  · subst n
    exact exact_4
  by_cases h7 : n = 7
  · subst n
    exact exact_7
  by_cases h10 : n = 10
  · subst n
    exact exact_10
  by_cases h13 : n = 13
  · subst n
    exact exact_13
  by_cases h16 : n = 16
  · subst n
    exact exact_16
  by_cases h19 : n = 19
  · subst n
    exact exact_19
  by_cases h22 : n = 22
  · subst n
    exact exact_22
  by_cases h25 : n = 25
  · subst n
    exact exact_25
  by_cases h28 : n = 28
  · subst n
    exact exact_28
  by_cases h31 : n = 31
  · subst n
    exact exact_31
  by_cases h34 : n = 34
  · subst n
    exact exact_34
  by_cases h37 : n = 37
  · subst n
    exact exact_37
  by_cases h40 : n = 40
  · subst n
    exact exact_40
  by_cases h43 : n = 43
  · subst n
    exact exact_43
  by_cases h46 : n = 46
  · subst n
    exact exact_46
  by_cases h49 : n = 49
  · subst n
    exact exact_49
  by_cases h52 : n = 52
  · subst n
    exact exact_52
  by_cases h55 : n = 55
  · subst n
    exact exact_55
  by_cases h58 : n = 58
  · subst n
    exact exact_58
  by_cases h61 : n = 61
  · subst n
    exact exact_61
  by_cases h64 : n = 64
  · subst n
    exact exact_64
  by_cases h67 : n = 67
  · subst n
    exact exact_67
  by_cases h70 : n = 70
  · subst n
    exact exact_70
  by_cases h73 : n = 73
  · subst n
    exact exact_73
  by_cases h76 : n = 76
  · subst n
    exact exact_76
  by_cases h79 : n = 79
  · subst n
    exact exact_79
  by_cases h82 : n = 82
  · subst n
    exact exact_82
  by_cases h85 : n = 85
  · subst n
    exact exact_85
  by_cases h97 : n = 97
  · subst n
    exact exact_97
  by_cases h106 : n = 106
  · subst n
    exact exact_106
  by_cases h109 : n = 109
  · subst n
    exact exact_109
  omega

/-- The first gap is one finite intersection problem. -/
def H1 : Prop :=
  let n : ℕ := 88
  ∃ F : Fin n → Fin n → Finset (Fin n), (∀ r, Monotone (F r)) ∧
      (∀ r k, (F r k).card = k.val) ∧
      (let B := fun r s => ∑ k, ((F r k ∩ F s k).card : ℤ)
       (∀ r s, r ≠ s → 3 * B r s ≤ ((n : ℤ)-1)^2) ∧
       ((n : ℤ)*(n-1) ≤ 3 * ∑ r, ∑ s,
         if r ≠ s ∧ 3 * B r s < ((n : ℤ)-1)^2 then (1 : ℤ) else 0))

/-- Remaining even orders. -/
def H2 : Prop := ∀ n : ℕ, n % 6 = 4 → 94 ≤ n → n ≠ 106 →
    ∃ F : Fin n → Fin n → Finset (Fin n), (∀ r, Monotone (F r)) ∧
      (∀ r k, (F r k).card = k.val) ∧
      (let B := fun r s => ∑ k, ((F r k ∩ F s k).card : ℤ)
       (∀ r s, r ≠ s → 3 * B r s ≤ ((n : ℤ)-1)^2) ∧
       ((n : ℤ)*(n-1) ≤ 3 * ∑ r, ∑ s,
         if r ≠ s ∧ 3 * B r s < ((n : ℤ)-1)^2 then (1 : ℤ) else 0))

/-- Remaining odd orders. -/
def H3 : Prop := ∀ n : ℕ, n % 6 = 1 → 91 ≤ n → n ≠ 97 → n ≠ 109 →
    ∃ F : Fin n → Fin n → Finset (Fin n), (∀ r, Monotone (F r)) ∧
      (∀ r k, (F r k).card = k.val) ∧
      (let B := fun r s => ∑ k, ((F r k ∩ F s k).card : ℤ)
       (∀ r s, r ≠ s → 3 * B r s ≤ ((n : ℤ)-1)^2) ∧
       ((n : ℤ)*(n-1) ≤ 3 * ∑ r, ∑ s,
         if r ≠ s ∧ 3 * B r s < ((n : ℤ)-1)^2 then (1 : ℤ) else 0))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_aist_latin_square_imbalance_1_mod_3.main := by
  intro gap evens odds n hn
  by_cases hc : n ≤ 85 ∨ n = 97 ∨ n = 106 ∨ n = 109
  · exact known_cases hn hc
  apply (flags_iff hn).mpr
  by_cases h : n = 88
  · subst n
    exact gap
  by_cases he : n % 6 = 4
  · exact evens n he (by omega) (by omega)
  · exact odds n (by omega) (by omega) (by omega) (by omega)

end OMA.R_aist_latin_square_imbalance_1_mod_3_R2
