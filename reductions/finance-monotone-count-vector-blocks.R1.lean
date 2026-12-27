import OMAStatements.S_finance_monotone_count_vector_blocks

/-!
# Finite primitive profiles for the monotone block conjecture

Source: https://zenodo.org/records/24852671, Conjecture 2.27.
Credit: @Zac0dev

For each support maximum K the two remaining questions are finite. They
only require the entries through K of a histogram of total size n*m.
Empty top levels are discarded. The two cases are distinguished by whether
the largest value occupies the entire sum of a block.

To bound the number of blocks, write a monotone histogram as a sum of
complete prefixes. Let P and Q be the size and sum of such a prefix. Its
signed imbalance nQ - cP has absolute value at most n(K+1)^2. A sufficiently
large profile has a prefix with multiplicity greater than n(K+1)^3. If its
imbalance vanishes, take n copies. Otherwise the zero total imbalance
forces a prefix of opposite sign with at least the first imbalance's
absolute value in copies. Use the two absolute imbalances as crosswise
multiplicities. The extracted row count is the positive determinant
Q₁P₂ - P₁Q₂. Thus there is no denominator or rounding step. Induction on
the row count leaves only profiles with m ≤ (K+1)^5 admitting no split.

Independently a large jump of multiplicity can supply a constant column
when the residual row sum still covers K. Such a jump exists whenever
n > (K+2)^2. Width two forces a uniform profile, handled by reflection.
Two rows admit an improving adjacent exchange until their sums agree.
The idea of removing a constant column appears in the problem discussion
by @brownjasonlee and @billylubanski. The proofs below are self-contained.
-/

open OMA.S_finance_monotone_count_vector_blocks
open Finset
namespace OMA.R_finance_monotone_count_vector_blocks_R1

/-- Choose a prefix on the other side of the required mean. -/
lemma opposing (L B : ℕ) (d a b : ℕ → ℕ) (hb : ∀ j < L, b j ≤ B)
    (hs : ∑ j ∈ range L, d j * a j = ∑ j ∈ range L, d j * b j)
    (i : ℕ) (hi : i < L) (hd : L * B < d i) (ha : 0 < a i) :
    ∃ j < L, 0 < b j ∧ a i ≤ d j := by
  by_contra! h
  have hg : d i * a i ≤ L * B * a i := calc
    _ ≤ ∑ j ∈ range L, d j * a j :=
      single_le_sum (f := fun j => d j * a j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    _ = ∑ j ∈ range L, d j * b j := hs
    _ ≤ ∑ _j ∈ range L, a i * B := by
      refine sum_le_sum fun j hj => ?_
      by_cases hz : 0 < b j
      · exact Nat.mul_le_mul (h j (mem_range.mp hj) hz).le (hb j (mem_range.mp hj))
      · simp [Nat.eq_zero_of_not_pos hz]
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring
  exact (Nat.mul_lt_mul_of_pos_right hd ha).not_ge hg

/-- One or two lengths suffice to remove a smaller whole number of rows.
The coefficients a and b count copies of the two prefixes. -/
lemma twoLengths (n c m L : ℕ) (hn : 0 < n) (hl : 0 < L) (hm : L^5 < m)
    (P Q d : ℕ → ℕ) (pp : ∀ i < L, 0 < P i) (pb : ∀ i < L, P i ≤ L)
    (qb : ∀ i < L, Q i ≤ L^2) (hc : c ≤ n * L)
    (hp : ∑ i ∈ range L, d i * P i = n*m)
    (hq : ∑ i ∈ range L, d i * Q i = c*m) :
    ∃ i j a b r : ℕ, i < L ∧ j < L ∧ a ≤ d i ∧ b ≤ d j ∧ (i = j → b = 0) ∧
      0 < r ∧ r < m ∧ a * P i + b * P j = n * r ∧ a * Q i + b * Q j = c * r := by
  let B := n * L^2
  let U := fun j => n * Q j - c * P j
  let V := fun j => c * P j - n * Q j
  have hu (j : ℕ) (hj : j < L) : U j ≤ B :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left n (qb j hj))
  have hv (j : ℕ) (hj : j < L) : V j ≤ B := by
    apply (Nat.sub_le _ _).trans
    calc
      _ ≤ n * L * L := Nat.mul_le_mul hc (pb j hj)
      _ = B := by unfold B; ring
  have hs : ∑ j ∈ range L, d j * U j = ∑ j ∈ range L, d j * V j := by
    have h : ∑ j ∈ range L, (d j * U j + c * (d j * P j)) =
        ∑ j ∈ range L, (d j * V j + n * (d j * Q j)) := by
      refine sum_congr rfl fun j _ => ?_
      have eq : U j + c * P j = V j + n * Q j := by unfold U V; omega
      linear_combination (norm := ring) d j * eq
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hp, hq,
      show c * (n * m) = n * (c * m) by ring] at h
    exact Nat.add_right_cancel h
  have hjump : ∃ i < L, L * B < d i := by
    by_contra! h
    have hle : n*m ≤ n*L^5 := calc
      _ = ∑ j ∈ range L, d j * P j := hp.symm
      _ ≤ ∑ _j ∈ range L, (L * B) * L :=
        sum_le_sum fun j hj => Nat.mul_le_mul (h j (mem_range.mp hj)) (pb j (mem_range.mp hj))
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]; unfold B; ring
    exact (Nat.mul_lt_mul_of_pos_left hm hn).not_ge hle
  obtain ⟨i, hi, hd⟩ := hjump
  have hB : B ≤ d i := le_trans (Nat.le_mul_of_pos_left B hl) hd.le
  have hpow : L^3 < m := lt_of_le_of_lt (Nat.pow_le_pow_right hl (by decide : 3 ≤ 5)) hm
  by_cases he : n * Q i = c * P i
  · have hnB : n ≤ B := Nat.le_mul_of_pos_right n (pow_pos hl _)
    refine ⟨i,i,n,0,P i,hi,hi,hnB.trans hB,by simp,fun _ => rfl,pp i hi,?_,by simp,by simpa⟩
    exact lt_of_le_of_lt ((pb i hi).trans (Nat.le_self_pow (by decide : 3 ≠ 0) L)) hpow
  have hpair : ∃ x y, x < L ∧ y < L ∧ 0 < U x ∧ 0 < V y ∧ V y ≤ d x ∧ U x ≤ d y := by
    rcases lt_or_gt_of_ne he with h|h
    · have hp' : 0 < V i := Nat.sub_pos_of_lt h
      obtain ⟨j,hj,hj',hj''⟩ := opposing L B d V U hu hs.symm i hi hd hp'
      exact ⟨j,i,hj,hi,hj',hp',hj'',(hu j hj).trans hB⟩
    · have hp' : 0 < U i := Nat.sub_pos_of_lt h
      obtain ⟨j,hj,hj',hj''⟩ := opposing L B d U V hv hs i hi hd hp'
      exact ⟨i,j,hi,hj,hp',hj',(hv j hj).trans hB,hj''⟩
  obtain ⟨x,y,hx,hy,ux,vy,vx,uy⟩ := hpair
  have hx' : c * P x < n * Q x := by unfold U at ux; omega
  have hy' : n * Q y < c * P y := by unfold V at vy; omega
  have hd' : P x * Q y < Q x * P y := by
    apply Nat.lt_of_mul_lt_mul_left (a := n)
    calc
      _ = n * Q y * P x := by ring
      _ < c * P y * P x := Nat.mul_lt_mul_of_pos_right hy' (pp x hx)
      _ = c * P x * P y := by ring
      _ < n * Q x * P y := Nat.mul_lt_mul_of_pos_right hx' (pp y hy)
      _ = _ := by ring
  refine ⟨x,y,V y,U x,Q x * P y - P x * Q y,hx,hy,vx,uy,?_,Nat.sub_pos_of_lt hd',?_,?_,?_⟩
  · intro e; subst y; omega
  · apply lt_of_le_of_lt _ hpow
    exact (Nat.sub_le _ _).trans (by simpa [pow_succ] using Nat.mul_le_mul (qb x hx) (pb y hy))
  · have ex : U x + c * P x = n * Q x := Nat.sub_add_cancel hx'.le
    have ey : V y + n * Q y = c * P y := Nat.sub_add_cancel hy'.le
    rw [Nat.mul_sub]
    apply Nat.eq_sub_of_add_eq
    linear_combination (norm := ring) P y * ex + P x * ey
  · have ex : U x + c * P x = n * Q x := Nat.sub_add_cancel hx'.le
    have ey : V y + n * Q y = c * P y := Nat.sub_add_cancel hy'.le
    rw [Nat.mul_sub]
    apply Nat.eq_sub_of_add_eq
    linear_combination (norm := ring) Q y * ex + Q x * ey
/-- Summation by parts. A drop at j counts the complete prefixes ending at j. -/
lemma layerWeight (K : ℕ) (y d w : ℕ → ℕ)
    (h : ∀ v < K, y (v+1) ≤ y v)
    (hd : ∀ v < K, d v = y v - y (v+1)) (hK : d K = y K) :
    ∑ j ∈ range (K+1), d j * (∑ v ∈ range (j+1), w v) =
      ∑ v ∈ range (K+1), w v * y v := by
  have aux (r : ℕ) (hr : r ≤ K) :
      (∑ j ∈ range r, d j * (∑ v ∈ range (j+1), w v)) +
        y r * (∑ v ∈ range r, w v) = ∑ v ∈ range r, w v * y v := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hb : d r + y (r+1) = y r := by rw [hd r hr, Nat.sub_add_cancel (h r hr)]
      rw [sum_range_succ, sum_range_succ (fun v => w v * y v), ← ih (by omega),
        add_assoc _ (d r * _), ← Nat.add_mul, hb, sum_range_succ]
      ring
  rw [sum_range_succ, hK, sum_range_succ (fun v => w v * y v), ← aux K le_rfl,
    sum_range_succ]
  ring

lemma prefixWeight (K i j a b : ℕ) (hi : i ≤ K) (hj : j ≤ K) (w : ℕ → ℕ) :
    ∑ v ∈ range (K+1), w v * ((if v ≤ i then a else 0) + (if v ≤ j then b else 0)) =
      a * (∑ v ∈ range (i+1), w v) + b * (∑ v ∈ range (j+1), w v) := by
  have p (r z : ℕ) (hr : r ≤ K) :
      ∑ v ∈ range (K+1), w v * (if v ≤ r then z else 0) =
        z * (∑ v ∈ range (r+1), w v) := by
    have e : (range (K+1)).filter (fun v => v ≤ r) = range (r+1) := by
      ext v; simp; omega
    rw [← e, mul_sum, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split <;> simp [Nat.mul_comm]
  simp only [Nat.mul_add, sum_add_distrib, p i a hi, p j b hj]

lemma peel (K i j a b : ℕ) (y d : ℕ → ℕ)
    (h : ∀ v < K, y (v+1) ≤ y v)
    (hd : ∀ v < K, d v = y v - y (v+1)) (hK : d K = y K)
    (ha : a ≤ d i) (hb : b ≤ d j) (he : i = j → b = 0) (hi : i ≤ K) (hj : j ≤ K) :
    ∃ x z : ℕ → ℕ, (∀ v, x v = (if v ≤ i then a else 0) + (if v ≤ j then b else 0)) ∧
      (∀ v < K, x (v+1) ≤ x v) ∧ (∀ v < K, z (v+1) ≤ z v) ∧
      (∀ v ≤ K, y v = x v + z v) := by
  let x := fun v => (if v ≤ i then a else 0) + (if v ≤ j then b else 0)
  have diff (v : ℕ) (hv : v < K) : x (v+1) ≤ x v ∧ x v + y (v+1) ≤ x (v+1) + y v := by
    have hi' : v = i → a + y (v+1) ≤ y v := by
      rintro rfl; rw [hd v hv] at ha; have := h v hv; omega
    have hj' : v = j → b + y (v+1) ≤ y v := by
      rintro rfl; rw [hd v hv] at hb; have := h v hv; omega
    have := h v hv
    unfold x
    split_ifs <;> omega
  have hx (v : ℕ) (hv : v ≤ K) : x v ≤ y v := by
    induction hv using Nat.decreasingInduction with
    | self =>
      have hi' : K = i → a ≤ y K := by rintro rfl; rwa [← hK]
      have hj' : K = j → b ≤ y K := by rintro rfl; rwa [← hK]
      unfold x
      split_ifs <;> omega
    | of_succ v hv ih => have := (diff v hv).2; omega
  refine ⟨x, fun v => y v - x v, fun _ => rfl, fun v hv => (diff v hv).1, ?_, ?_⟩
  · intro v hv
    change y (v+1) - x (v+1) ≤ y v - x v
    have := (diff v hv).2
    omega
  · intro v hv; exact (Nat.add_sub_of_le (hx v hv)).symm

lemma joinRows (n K a b c : ℕ) (y x z : ℕ → ℕ)
    (h : ∀ v ≤ K, y v = x v + z v)
    (u : Fin a → Multiset ℕ) (v : Fin b → Multiset ℕ)
    (hu : ∀ i, IsBlock n K c (u i)) (hv : ∀ i, IsBlock n K c (v i))
    (su : ∑ i, u i = countMultiset K x) (sv : ∑ i, v i = countMultiset K z) :
    ∃ blocks : Fin (a+b) → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y := by
  refine ⟨Fin.append u v, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; rw [Fin.append_left]; exact hu j
    · intro j; rw [Fin.append_right]; exact hv j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, su, sv]
    unfold countMultiset
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [h k (Nat.le_of_lt_succ (mem_range.mp hk)), Multiset.replicate_add]
/-- A long row admits a removable column. When the target is small the
zero column suffices. Otherwise any drop of size at least m works. -/
lemma nw_drop (n K m c : ℕ) (large : (K + 2)^2 < n)
    (hK : 1 ≤ K) (hm : 1 ≤ m) (hc : K ≤ c)
    (y : ℕ → ℕ) (mono : ∀ v, v < K → y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (K + 1), y v = n * m)
    (wt : ∑ v ∈ range (K + 1), v * y v = c * m) :
    ∃ v : ℕ, v ≤ K ∧ K + v ≤ c ∧ m ≤ y v ∧
      (v < K → y (v + 1) + m ≤ y v) := by
  by_cases small : c < 2 * K
  · have htail : ∑ i ∈ range K, y (i + 1) ≤ c * m := by
      rw [← wt, sum_range_succ']
      simp only [Nat.zero_mul, add_zero]
      exact sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos i)
    have h1 : y 1 ≤ c * m := by
      exact le_trans (single_le_sum (f := fun i => y (i + 1))
        (fun i _ => Nat.zero_le _) (show 0 ∈ range K from mem_range.mpr hK)) htail
    have size : 2 * c + 1 ≤ n := by nlinarith
    have hmul := Nat.mul_le_mul_right m size
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hmul
    rw [sum_range_succ'] at mass
    exact ⟨0, Nat.zero_le _, hc, by omega, fun _ => by change y 1 + m ≤ y 0; omega⟩
  · by_contra none
    have hlast : y K < m := by
      by_contra! h
      exact none ⟨K, le_rfl, by omega, h, by omega⟩
    have hfirst : y 0 ≤ y K + K * m := by
      suffices hs : ∀ t ≤ K, y 0 ≤ y t + t * m from hs K le_rfl
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hs : y t < y (t + 1) + m := by
          by_contra! h
          exact none ⟨t, by omega, by omega, by omega, fun _ => h⟩
        rw [Nat.succ_mul]
        exact by have := ih (by omega); omega
    have ub : ∀ i ≤ K, y i ≤ (K + 1) * m := by
      intro i hi
      induction i with
      | zero => rw [Nat.succ_mul]; omega
      | succ i ih => exact le_trans (mono i hi) (ih (by omega))
    have tot : n * m ≤ (K + 1) * ((K + 1) * m) := by
      rw [← mass]
      calc
        _ ≤ ∑ _i ∈ range (K + 1), (K + 1) * m :=
          sum_le_sum fun i hi => ub i (Nat.lt_succ_iff.mp (mem_range.mp hi))
        _ = _ := by simp
    have hs : (K + 1) * (K + 1) < n := by nlinarith
    rw [← Nat.mul_assoc] at tot
    exact (Nat.not_lt_of_le tot) (Nat.mul_lt_mul_of_pos_right hs hm)

/-- Reinstating a column in a weighted sum. -/
lemma nw_lift {A : Type} [AddCommMonoid A]
    (K m v : ℕ) (hv : v ≤ K) (y z : ℕ → ℕ)
    (h : ∀ i, y i = (if i = v then m else 0) + z i) (f : ℕ → A) :
    ∑ i ∈ range (K + 1), y i • f i =
      m • f v + ∑ i ∈ range (K + 1), z i • f i := by
  calc
    _ = ∑ i ∈ range (K + 1), ((if i = v then m • f i else 0) + z i • f i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [h i, add_nsmul]
      by_cases e : i = v <;> simp [e]
    _ = _ := by rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr (Nat.lt_succ_of_le hv))]

lemma removeColumn (n K m c : ℕ) (n3 : 3 ≤ n)
    (y : ℕ → ℕ) (can : ∃ v : ℕ, v ≤ K ∧ K + v ≤ c ∧ m ≤ y v ∧
      (v < K → y (v + 1) + m ≤ y v))
    (ih : ∀ a b r t : ℕ, a < n → 2 ≤ a → 1 ≤ b → 1 ≤ r → b ≤ t →
    ∀ y : ℕ → ℕ, (∀ v, v < b → y (v + 1) ≤ y v) →
      ∑ v ∈ range (b + 1), y v = a * r →
      ∑ v ∈ range (b + 1), v * y v = t * r →
      ∃ blocks : Fin r → Multiset ℕ, (∀ i, IsBlock a b t (blocks i)) ∧
        ∑ i, blocks i = countMultiset b y) :
    2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c →
    (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * m →
      ∑ v ∈ range (K + 1), v * y v = c * m →
      ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y := by
  intro _ hK hm _ mono mass wt
  obtain ⟨v, hv, hcv, hy, gap⟩ := can
  let z (i : ℕ) := if i = v then y i - m else y i
  have decomp : ∀ i, y i = (if i = v then m else 0) + z i := by
    intro i
    by_cases hi : i = v
    · subst i
      simp [z, hy]
    · simp [z, hi]
  have zm : ∀ i, i < K → z (i + 1) ≤ z i := by
    intro i hi
    by_cases e : i = v
    · subst i
      have := gap hi
      simp [z]
      omega
    · have h := mono i hi
      simp only [z, if_neg e]
      split <;> omega
  have zmass : ∑ i ∈ range (K + 1), z i = (n - 1) * m := by
    have h := nw_lift K m v hv y z decomp (fun _ => (1 : ℕ))
    simp only [Nat.nsmul_eq_mul, mul_one, mass] at h
    rw [Nat.sub_mul, one_mul]
    omega
  have zwt : ∑ i ∈ range (K + 1), i * z i = (c - v) * m := by
    have h := nw_lift K m v hv y z decomp (fun i => i)
    simp only [Nat.nsmul_eq_mul, mul_comm (y _) _, mul_comm (z _) _, mul_comm m v, wt] at h
    rw [Nat.sub_mul]
    omega
  obtain ⟨blocks, good, cover⟩ :=
    ih (n - 1) K m (c - v) (by omega) (by omega) hK hm (by omega) z zm zmass zwt
  refine ⟨fun i => ({v} : Multiset ℕ) + blocks i, ?_, ?_⟩
  · intro i
    obtain ⟨hcard, hmem, hsum⟩ := good i
    change IsBlock n K c (({v} : Multiset ℕ) + blocks i)
    rw [Multiset.singleton_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [Multiset.card_cons, hcard]
      omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact hmem x hx
    · rw [Multiset.sum_cons, hsum]
      omega
  · rw [sum_add_distrib, cover, sum_const, card_univ, Fintype.card_fin]
    have h := nw_lift K m v hv y z decomp (fun i => ({i} : Multiset ℕ))
    simpa only [countMultiset, Multiset.nsmul_singleton] using h.symm
/-- Two piles with a gap-free union and distinct sums admit a one-unit
exchange. Otherwise every entry of the heavier pile is at most every
entry of the lighter one. -/
lemma dr_adjacent (A B : Multiset ℕ) (card : A.card = B.card) (lt : A.sum < B.sum)
    (closed : ∀ i : ℕ, i + 1 ∈ A + B → i ∈ A + B) :
    ∃ i : ℕ, i ∈ A ∧ i + 1 ∈ B := by
  by_contra! none
  have cmp (i : ℕ) (hi : i ∈ B) : ∀ j ∈ A, i ≤ j := by
    induction i with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ i ih =>
      have hnot : i ∉ A := fun h => none i h hi
      have hprev := (Multiset.mem_add.mp (closed i (Multiset.mem_add.mpr (.inr hi)))).resolve_left hnot
      intro j hj
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (ih hprev j hj) (fun h => hnot (h.symm ▸ hj)))
  have ne : B ≠ 0 := by
    intro e
    simp [e] at lt
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero ne
  have hne : B.toFinset.Nonempty := ⟨b, Multiset.mem_toFinset.mpr hb⟩
  let M := B.toFinset.max' hne
  have hM : M ∈ B := Multiset.mem_toFinset.mp (max'_mem _ _)
  exact lt.not_ge (calc
    B.sum ≤ B.card • M := B.sum_le_card_nsmul M
      (fun i hi => le_max' _ i (Multiset.mem_toFinset.mpr hi))
    _ = A.card • M := by rw [card]
    _ ≤ A.sum := Multiset.card_nsmul_le_sum (cmp M hM))

/-- Among all splits into two equally large piles, the largest attainable
sum at most the average is the average itself. -/
lemma dr_split (X : Multiset ℕ) (n c : ℕ) (card : X.card = n * 2) (total : X.sum = c * 2)
    (closed : ∀ i : ℕ, i + 1 ∈ X → i ∈ X) :
    ∃ A B : Multiset ℕ, A + B = X ∧ A.card = n ∧ B.card = n ∧ A.sum = c ∧ B.sum = c := by
  classical
  let P (s : ℕ) := ∃ A B : Multiset ℕ, A + B = X ∧ A.card = n ∧ A.sum = s
  have seed : ∃ s ≤ c, P s := by
    let A : Multiset ℕ := X.toList.take n
    let B : Multiset ℕ := X.toList.drop n
    have e : A + B = X := by
      rw [show A + B = (↑(X.toList.take n ++ X.toList.drop n) : Multiset ℕ) from
        Multiset.coe_add _ _, List.take_append_drop, Multiset.coe_toList]
    have ca : A.card = n := by
      simp only [A, Multiset.coe_card, List.length_take, Multiset.length_toList, card]
      omega
    rw [← e, Multiset.card_add] at card
    rw [← e, Multiset.sum_add] at total
    by_cases h : A.sum ≤ c
    · exact ⟨_, h, A, B, e, ca, rfl⟩
    · exact ⟨B.sum, by omega, B, A, (add_comm _ _).trans e, by omega, rfl⟩
  obtain ⟨s, hs, hP⟩ := seed
  obtain ⟨A, B, e, ca, sa⟩ := Nat.findGreatest_spec hs hP
  rw [← e, Multiset.card_add] at card
  rw [← e, Multiset.sum_add] at total
  have cb : B.card = n := by omega
  have smax := Nat.findGreatest_le (P := P) c
  suffices h : A.sum = c from ⟨A, B, e, ca, cb, h, by omega⟩
  by_contra bad
  rw [← e] at closed
  obtain ⟨i, hi, hi'⟩ := dr_adjacent A B (ca.trans cb.symm) (by omega) closed
  obtain ⟨a, ha⟩ := Multiset.exists_cons_of_mem hi
  obtain ⟨b, hb⟩ := Multiset.exists_cons_of_mem hi'
  apply Nat.findGreatest_is_greatest (P := P) (k := A.sum + 1) (n := c) (by omega) (by omega)
  refine ⟨(i + 1) ::ₘ a, i ::ₘ b, ?_, ?_, ?_⟩
  · rw [← e, ha, hb, Multiset.cons_add, Multiset.add_cons, Multiset.cons_add,
      Multiset.add_cons, Multiset.cons_swap]
  · rw [ha, Multiset.card_cons] at ca
    rwa [Multiset.card_cons]
  · rw [ha, Multiset.sum_cons, Multiset.sum_cons]
    omega

lemma twoRows (n K c : ℕ) :
    2 ≤ n → 1 ≤ K → 1 ≤ 2 → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * 2 →
      ∑ v ∈ range (K + 1), v * y v = c * 2 →
      ∃ blocks : Fin 2 → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y := by
  intro _ _ _ _ y mono mass wt
  have card : (countMultiset K y).card = n * 2 := by
    simpa only [countMultiset, Multiset.card_sum, Multiset.card_replicate] using mass
  have total : (countMultiset K y).sum = c * 2 := by
    simpa only [countMultiset, Multiset.sum_sum, Multiset.sum_replicate,
      Nat.nsmul_eq_mul, mul_comm (y _) _] using wt
  have mem (i : ℕ) : i ∈ countMultiset K y ↔ i ≤ K ∧ y i ≠ 0 := by
    simp [countMultiset, Multiset.mem_sum, Multiset.mem_replicate]
  have closed : ∀ i : ℕ, i + 1 ∈ countMultiset K y → i ∈ countMultiset K y := by
    intro i hi
    obtain ⟨hK, hp⟩ := (mem _).mp hi
    have := mono i hK
    exact (mem _).mpr ⟨by omega, by omega⟩
  obtain ⟨A, B, e, ca, cb, sa, sb⟩ := dr_split _ n c card total closed
  have bound (i : ℕ) (hi : i ∈ A ∨ i ∈ B) : i ≤ K := by
    have h := Multiset.mem_add.mpr hi
    rw [e] at h
    exact ((mem i).mp h).1
  refine ⟨fun i => if i = 0 then A else B, ?_, ?_⟩
  · intro i
    dsimp
    split
    · exact ⟨ca, fun x hx => bound x (.inl hx), sa⟩
    · exact ⟨cb, fun x hx => bound x (.inr hx), sb⟩
  · simpa [Fin.sum_univ_two] using e
/-- Forget unoccupied labels above the last positive multiplicity. -/
lemma dr_trim (n K m c : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ c) (y : ℕ → ℕ)
    (mass : ∑ i ∈ range (K + 1), y i = n * m)
    (wt : ∑ i ∈ range (K + 1), i * y i = c * m) :
    ∃ k, 1 ≤ k ∧ k ≤ K ∧ 0 < y k ∧
      ∑ i ∈ range (k + 1), y i = n * m ∧
      ∑ i ∈ range (k + 1), i * y i = c * m ∧
      countMultiset k y = countMultiset K y := by
  induction K with
  | zero =>
    have : 0 < c * m := Nat.mul_pos hc hm
    simp at wt
    omega
  | succ K ih =>
    by_cases h : y (K + 1) = 0
    · rw [sum_range_succ, h, Nat.add_zero] at mass
      rw [sum_range_succ, h, Nat.mul_zero, Nat.add_zero] at wt
      obtain ⟨k, hk, hk', hy, p, q, e⟩ := ih mass wt
      refine ⟨k, hk, by omega, hy, p, q, e.trans ?_⟩
      unfold countMultiset
      rw [sum_range_succ _ (K + 1), h, Multiset.replicate_zero, add_zero]
    · exact ⟨K + 1, by omega, le_rfl, Nat.pos_of_ne_zero h, mass, wt, rfl⟩

lemma shortCut (n K m c : ℕ) (large : (K+1)^5 < m) (hn : 2 ≤ n)
    (hm : 1 ≤ m) (y : ℕ → ℕ) (h : ∀ v < K, y (v+1) ≤ y v)
    (hp : ∑ v ∈ range (K+1), y v = n*m)
    (hq : ∑ v ∈ range (K+1), v*y v = c*m) :
    ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ r < m ∧
      (∀ v ≤ K, y v = x v + z v) ∧ (∀ v < K, x (v+1) ≤ x v) ∧
      (∀ v < K, z (v+1) ≤ z v) ∧
      ∑ v ∈ range (K+1), x v = n*r ∧ ∑ v ∈ range (K+1), v*x v = c*r := by
  let d := fun v => if v < K then y v - y (v+1) else y v
  have hd : ∀ v < K, d v = y v - y (v+1) := fun v hv => if_pos hv
  have hK : d K = y K := if_neg (lt_irrefl K)
  let Q := fun j => ∑ v ∈ range (j+1), v
  have pp : ∑ j ∈ range (K+1), d j * (j+1) = n*m := by
    simpa [hp] using layerWeight K y d (fun _ => 1) h hd hK
  have qq : ∑ j ∈ range (K+1), d j * Q j = c*m :=
    (layerWeight K y d id h hd hK).trans hq
  have hb (j : ℕ) (hj : j < K+1) : Q j ≤ (K+1)^2 := calc
    _ ≤ ∑ _v ∈ range (j+1), (K+1) :=
      sum_le_sum fun v hv => by have := mem_range.mp hv; omega
    _ = (j+1)*(K+1) := by simp
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ hj
  have hc : c ≤ n*(K+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
    calc
      _ = ∑ v ∈ range (K+1), v*y v := hq.symm
      _ ≤ ∑ v ∈ range (K+1), (K+1)*y v :=
        sum_le_sum fun v hv => Nat.mul_le_mul_right _ (mem_range.mp hv).le
      _ = n*(K+1)*m := by rw [← mul_sum, hp]; ring
  obtain ⟨i,j,a,b,r,hi,hj,ha,hb',he,hr,hrm,hl,hw⟩ :=
    twoLengths n c m (K+1) (by omega) (by omega) large (fun t => t+1) Q d
      (fun t _ => Nat.succ_pos t) (fun _ ht => ht) hb hc pp qq
  obtain ⟨x,z,hx,px,pz,join⟩ :=
    peel K i j a b y d h hd hK ha hb' he (by omega) (by omega)
  refine ⟨r,x,z,hr,hrm,join,px,pz,?_,?_⟩
  · simp only [hx]
    simpa [hl] using prefixWeight K i j a b (by omega) (by omega) (fun _ => 1)
  · simp only [hx]
    exact (prefixWeight K i j a b (by omega) (by omega) id).trans hw
/-- Reflection in the repeated interval gives complementary pairs. -/
lemma pairCover (K m t : ℕ) (ht : (K+1)*t = 2*m) :
    ∑ i ∈ range m, (({i%(K+1)} : Multiset ℕ) + {K - i%(K+1)}) =
    ∑ v ∈ range (K+1), Multiset.replicate t v := by
  let u := fun i : ℕ => ({i % (K+1)} : Multiset ℕ)
  have cyc (a : ℕ) : ∑ i ∈ range ((K+1)*a), u i =
      ∑ v ∈ range (K+1), Multiset.replicate a v := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have hh : ((K+1)*a+v)%(K+1) = v := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hv)]
      unfold u
      rw [hh, Multiset.replicate_add, Multiset.replicate_one]
  rw [← cyc t, ht, two_mul, sum_range_add, sum_add_distrib]
  apply congrArg ((∑ i ∈ range m, u i) + ·)
  rw [← sum_range_reflect (fun i => u (m+i)) m]
  refine sum_congr rfl fun i hi => ?_
  have hv := mem_range.mp hi
  have hq : i % (K+1) < K+1 := Nat.mod_lt i (by omega)
  have he : m + (m - 1 - i) = (K+1)*(t-1-i/(K+1)) + (K-i%(K+1)) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, ht]
    have hleft : m + (m - 1 - i) + i + 1 = 2*m := by omega
    have hu : i%(K+1) + (K-i%(K+1)) = K := Nat.add_sub_of_le (Nat.le_of_lt_succ hq)
    have hdiv := Nat.mod_add_div i (K+1)
    have hfull : (K+1)*1 + (K+1)*(i/(K+1)) ≤ 2*m := by
      rw [← Nat.mul_add, ← ht]
      apply Nat.mul_le_mul_left
      rw [Nat.add_comm 1]
      exact Nat.div_lt_of_lt_mul (by rw [ht]; omega)
    omega
  unfold u
  rw [he, Nat.add_comm ((K+1)*_), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show K-i%(K+1) < K+1 from Nat.lt_succ_of_le (Nat.sub_le K _))]

lemma pairs (K m c : ℕ) (hm : 1 ≤ m) (hc : K ≤ c) (y : ℕ → ℕ)
    (h : ∀ v < K, y (v+1) ≤ y v) (hp : ∑ v ∈ range (K+1), y v = 2*m)
    (hq : ∑ v ∈ range (K+1), v*y v = c*m) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock 2 K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y := by
  let d := fun v => if v < K then y v - y (v+1) else y v
  have hd : ∀ v < K, d v = y v - y (v+1) := fun v hv => if_pos hv
  have hK : d K = y K := if_neg (lt_irrefl K)
  have p : ∑ j ∈ range (K+1), d j * (j+1) = 2*m := by
    simpa [hp] using layerWeight K y d (fun _ => 1) h hd hK
  have q : ∑ j ∈ range (K+1), d j * (j+1) * j = c*m*2 := by
    rw [← hq, ← layerWeight K y d (fun v => v) h hd hK, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.mul_assoc, Nat.mul_assoc _ _ 2, sum_range_id_mul_two, Nat.add_sub_cancel]
  have b (j : ℕ) (hj : j ∈ range (K+1)) :
      d j * (j+1) * j ≤ d j * (j+1) * K :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hj))
  have hc' : c = K := by
    have hh := sum_le_sum b
    rw [q, ← sum_mul, p] at hh
    apply Nat.le_antisymm _ hc
    exact Nat.le_of_mul_le_mul_right (by nlinarith : c*m ≤ K*m) hm
  have flat (j : ℕ) (hj : j ≤ K) : y j = y K := by
    induction hj using Nat.decreasingInduction with
    | self => rfl
    | of_succ j hj ih =>
      have dz : d j = 0 := by
        by_contra! hz
        have less := sum_lt_sum b ⟨j,mem_range.mpr (by omega),Nat.mul_lt_mul_of_pos_left hj
          (Nat.mul_pos (Nat.pos_of_ne_zero hz) (Nat.succ_pos j))⟩
        rw [q, ← sum_mul, p, hc'] at less
        nlinarith
      rw [hd j hj] at dz
      have := h j hj
      omega
  have ht : (K+1)*y K = 2*m := by
    rw [← hp]
    simpa using (sum_congr (s₁ := range (K+1)) (s₂ := range (K+1))
      (f := fun _ => y K) (g := y) rfl fun j hj =>
        (flat j (Nat.le_of_lt_succ (mem_range.mp hj))).symm)
  let f := fun i : ℕ => ({i%(K+1)} : Multiset ℕ) + {K-i%(K+1)}
  refine ⟨fun i => f i, ?_, ?_⟩
  · intro i
    have hi : i.val % (K+1) < K+1 := Nat.mod_lt i.val (by omega)
    refine ⟨by simp [f],?_,?_⟩
    · intro v hv; simp [f] at hv; omega
    · simp [f, hc', Nat.add_sub_of_le (Nat.le_of_lt_succ hi)]
  · rw [Fin.sum_univ_eq_sum_range f, show ∑ i ∈ range m, f i = _ from pairCover K m (y K) ht]
    exact sum_congr rfl fun v hv => by rw [flat v (Nat.le_of_lt_succ (mem_range.mp hv))]

lemma justOne (n K c : ℕ) (y : ℕ → ℕ)
    (hp : ∑ v ∈ range (K+1), y v = n*1)
    (hq : ∑ v ∈ range (K+1), v*y v = c*1) :
    ∃ blocks : Fin 1 → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y := by
  refine ⟨fun _ => countMultiset K y, fun _ => ⟨?_,?_,?_⟩, by simp⟩
  · simpa [countMultiset, Multiset.card_sum] using hp
  · intro a ha
    obtain ⟨i, hi, he⟩ := Multiset.mem_sum.mp ha
    have := (Multiset.mem_replicate.mp he).2
    have := mem_range.mp hi
    omega
  · unfold countMultiset
    rw [Multiset.sum_sum]
    simpa only [Multiset.sum_replicate, smul_eq_mul, mul_comm (y _) _, mul_one] using hq

/-- Irreducible profiles whose largest entry fills one whole row sum. -/
def H1 : Prop :=
    ∀ n K m c : ℕ, 3 ≤ n → n ≤ (K+2)^2 → 1 ≤ K → 3 ≤ m → m ≤ (K+1)^5 →
    K = c →
    ∀ y : ℕ → ℕ, 0 < y K → (∀ v, v < K → y (v+1) ≤ y v) →
      ∑ v ∈ range (K+1), y v = n*m →
      ∑ v ∈ range (K+1), v*y v = c*m →
      (∀ v ≤ K, K+v ≤ c → m ≤ y v → v < K ∧ y v < y (v+1)+m) →
      (¬ ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ r < m ∧
        (∀ v ≤ K, y v = x v + z v) ∧ (∀ v < K, x (v+1) ≤ x v) ∧
        (∀ v < K, z (v+1) ≤ z v) ∧
        ∑ v ∈ range (K+1), x v = n*r ∧ ∑ v ∈ range (K+1), v*x v = c*r) →
      ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y

/-- Irreducible profiles in which the largest entry is strictly below the row sum. -/
def H2 : Prop :=
    ∀ n K m c : ℕ, 3 ≤ n → n ≤ (K+2)^2 → 1 ≤ K → 3 ≤ m → m ≤ (K+1)^5 →
    K < c →
    ∀ y : ℕ → ℕ, 0 < y K → (∀ v, v < K → y (v+1) ≤ y v) →
      ∑ v ∈ range (K+1), y v = n*m →
      ∑ v ∈ range (K+1), v*y v = c*m →
      (∀ v ≤ K, K+v ≤ c → m ≤ y v → v < K ∧ y v < y (v+1)+m) →
      (¬ ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ r < m ∧
        (∀ v ≤ K, y v = x v + z v) ∧ (∀ v < K, x (v+1) ≤ x v) ∧
        (∀ v < K, z (v+1) ≤ z v) ∧
        ∑ v ∈ range (K+1), x v = n*r ∧ ∑ v ∈ range (K+1), v*x v = c*r) →
      ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y

theorem main : H1 → H2 → type_of% @OMA.S_finance_monotone_count_vector_blocks.main := by
  intro saturated slack n
  induction n using Nat.strong_induction_on with
  | h n byWidth =>
    intro cap m
    induction m using Nat.strong_induction_on generalizing cap with
    | h m byRows =>
      intro c hn hcap hm hcc y hmono hp hq
      obtain ⟨K,hK,hkc,hy,mass,wt,eq⟩ := dr_trim n cap m c hm (hcap.trans hcc) y hp hq
      have hc := hkc.trans hcc
      have h (v : ℕ) (hv : v < K) := hmono v (hv.trans_le hkc)
      suffices ∃ b : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (b i)) ∧
          ∑ i, b i = countMultiset K y by
        obtain ⟨b,hb,sb⟩ := this
        exact ⟨b,fun i => ⟨(hb i).1,fun v hv => ((hb i).2.1 v hv).trans hkc,
          (hb i).2.2⟩,sb.trans eq⟩
      by_cases n2 : n = 2
      · subst n; exact pairs K m c hm hc y h mass wt
      have n3 : 3 ≤ n := by omega
      by_cases m1 : m = 1
      · subst m; exact justOne n K c y mass wt
      by_cases m2 : m = 2
      · subst m; exact twoRows n K c hn hK (by decide) hc y h mass wt
      have m3 : 3 ≤ m := by omega
      by_cases can : ∃ v : ℕ, v ≤ K ∧ K + v ≤ c ∧ m ≤ y v ∧
          (v < K → y (v + 1) + m ≤ y v)
      · exact removeColumn n K m c n3 y can
          (fun a b r t lt => byWidth a lt b r t) hn hK hm hc h mass wt
      have nw : n ≤ (K+2)^2 := Nat.le_of_not_lt fun l =>
        can (nw_drop n K m c l hK hm hc y h mass wt)
      have small (v : ℕ) (hv : v ≤ K) (hv' : K+v ≤ c) (hv'' : m ≤ y v) :
          v < K ∧ y v < y (v+1)+m := by
        by_contra bad
        exact can ⟨v,hv,hv',hv'',fun l => by omega⟩
      by_cases cut : ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ r < m ∧
          (∀ v ≤ K, y v = x v + z v) ∧ (∀ v < K, x (v+1) ≤ x v) ∧
          (∀ v < K, z (v+1) ≤ z v) ∧
          ∑ v ∈ range (K+1), x v = n*r ∧ ∑ v ∈ range (K+1), v*x v = c*r
      · obtain ⟨r,x,z,hr,hrm,join,hx,hz,xp,xq⟩ := cut
        have both (w : ℕ → ℕ) :
            ∑ v ∈ range (K+1), w v*y v =
            (∑ v ∈ range (K+1), w v*x v) + ∑ v ∈ range (K+1), w v*z v := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun v hv => ?_
          rw [join v (Nat.le_of_lt_succ (mem_range.mp hv)), Nat.mul_add]
        have zp : ∑ v ∈ range (K+1), z v = n*(m-r) := by
          have h' := both (fun _ => 1)
          simp only [one_mul,mass,xp] at h'
          rw [Nat.mul_sub]; omega
        have zq : ∑ v ∈ range (K+1), v*z v = c*(m-r) := by
          have h' := both (fun v => v)
          rw [wt,xq] at h'
          rw [Nat.mul_sub]; omega
        obtain ⟨u,hu,su⟩ := byRows r hrm K c hn hK hr hc x hx xp xq
        obtain ⟨v,hv,sv⟩ := byRows (m-r) (by omega) K c hn hK (by omega) hc z hz zp zq
        have result := joinRows n K r (m-r) c y x z join u v hu hv su sv
        rwa [Nat.add_sub_of_le hrm.le] at result
      · have mw : m ≤ (K+1)^5 := Nat.le_of_not_lt fun l =>
          cut (shortCut n K m c l hn hm y h mass wt)
        rcases hc.eq_or_lt with e|l
        · exact saturated n K m c n3 nw hK m3 mw e y hy h mass wt small cut
        · exact slack n K m c n3 nw hK m3 mw l y hy h mass wt small cut

end OMA.R_finance_monotone_count_vector_blocks_R1
