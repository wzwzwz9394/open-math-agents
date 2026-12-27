import OMAReductions.R_oeis_a324296_R1_H2_R1

-- Reduction oeis-a324296.R1.H2.R1.H4.R1 of step oeis-a324296.R1.H2.R1.H4
-- Credit: @MonMothma1ABY

/-!
# A324296: a second block of digits from the first carry

Let q be odd and let B = 10^(q+1). A base under consideration has
the form r + B*a with r < B and 0 ≤ a ≤ 9. If no power has a repeated
pair, all the low q+1 digits of the first sixteen powers of r must
pass a test independent of a, including any zeros in the block.

Keep the last digit of that block as an overlap. The next q+1 digits
of the kth power, together with that overlap, are given modulo 10^(q+2)
by the affine expression

    r^k / 10^q + 10 * k * r^(k-1) * a.

In particular the next whole block can be checked for all nine nonzero
lifts using only a carry and a slope for each k. For a = 0 there is
no slope to consider, but the square may be one digit too short for
the final pair. We prove the transfer including these length conditions,
and discharge seventeen small exceptions by explicit witnesses.

The two covering statements below are open sufficient conditions.
They concern only two consecutive blocks, even for the sixteenth power.
A repeated pair further to the left need not be detected by either test.

Source for the two-digit lift in the parent: @pankajarm, after
@wzwzwz9394's note 2414773. We use its block transfer lemmas.
-- Source: https://lefttosolve.com/r/101884
-/

namespace OMA.R_oeis_a324296_R1_H2_R1_H4_R1

open OMA.S_oeis_a324296
open OMA.R_oeis_a324296_R1_H2_R1 (repeat_of_block transfer_hit)

/-- For an even number of digits, a clean first block forces a hit in
the next block or across the join. Do not pad the square on the left. -/
def H1 : Prop :=
  ∀ (q r : ℕ), Odd q → 10^q ≤ r → r < 10^(q+1) → 200 < r → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 16 → ∀ i : ℕ, i < q →
      (r^k / 10^i % 100) % 11 ≠ 0) →
    ∃ k t : ℕ, 2 ≤ k ∧ k ≤ 16 ∧ t ≤ q ∧ (t < q ∨ 3 ≤ k) ∧
      (r^k / 10^q / 10^t % 100) % 11 = 0

/-- Affine covering of the possible nonzero next digits. Only the carry,
the slope and the first block are used to find a hit. -/
def H2 : Prop :=
  ∀ (q r : ℕ), Odd q → r < 10^(q+1) → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 16 → ∀ i : ℕ, i < q →
      (r^k / 10^i % 100) % 11 ≠ 0) →
    ∀ a : ℕ, 1 ≤ a → a < 10 → a ≠ r / 10^q →
      200 < r + 10^(q+1)*a →
      r + 10^(q+1)*a ∉ [203, 246, 323, 389, 487, 581, 624, 626, 696, 746, 861, 923, 927, 946, 947, 46923, 61946] →
      ∃ k t : ℕ, 2 ≤ k ∧ k ≤ 16 ∧ t ≤ q ∧
        ((r^k / 10^q + 10 * k * r^(k-1)*a) / 10^t % 100) % 11 = 0

lemma exceptions (n : ℕ)
    (h : n ∈ [203, 246, 323, 389, 487, 581, 624, 626, 696, 746, 861, 923, 927, 946, 947, 46923, 61946]) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 16 ∧ HasRepeat (n^k) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, by decide, by decide, repeat_of_block (i := 4) (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, repeat_of_block (i := 4) (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, repeat_of_block (i := 6) (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, repeat_of_block (i := 5) (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, repeat_of_block (i := 5) (by decide) (by decide)⟩
  · exact ⟨2, by decide, by decide, repeat_of_block (i := 4) (by decide) (by decide)⟩
  · exact ⟨4, by decide, by decide, repeat_of_block (i := 4) (by decide) (by decide)⟩
  · exact ⟨4, by decide, by decide, repeat_of_block (i := 3) (by decide) (by decide)⟩
  · exact ⟨2, by decide, by decide, repeat_of_block (i := 2) (by decide) (by decide)⟩
  · exact ⟨2, by decide, by decide, repeat_of_block (i := 4) (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, repeat_of_block (i := 3) (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, repeat_of_block (i := 4) (by decide) (by decide)⟩
  · exact ⟨4, by decide, by decide, repeat_of_block (i := 4) (by decide) (by decide)⟩
  · exact ⟨4, by decide, by decide, repeat_of_block (i := 9) (by decide) (by decide)⟩
  · exact ⟨4, by decide, by decide, repeat_of_block (i := 6) (by decide) (by decide)⟩
  · exact ⟨2, by decide, by decide, repeat_of_block (i := 8) (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, repeat_of_block (i := 11) (by decide) (by decide)⟩

lemma second_order (r v k : ℕ) :
    ∃ z : ℕ, (r+v)^k = r^k + k*r^(k-1)*v + v^2*z := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨k*r^(k-1) + z*(r+v), ?_⟩
    rw [pow_succ (r+v), hz]
    cases k <;> simp only [Nat.succ_sub_one, Nat.zero_sub, pow_succ] <;> ring

lemma carry_block (q r a k t : ℕ) (ht : t ≤ q) :
    (r + 10^(q+1)*a)^k / 10^(q+t) % 100 =
      (r^k / 10^q + 10*k*r^(k-1)*a) / 10^t % 100 := by
  obtain ⟨z,hz⟩ := second_order r (10^(q+1)*a) k
  have e : (r + 10^(q+1)*a)^k =
      r^k + 10^q * (10*k*r^(k-1)*a + 10^(q+2)*(a^2*z)) := by
    rw [hz, pow_succ 10 q, pow_add 10 q 2]
    ring
  rw [e, pow_add 10 q t, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity), ← add_assoc]
  have f : 10^(q+2) * (a^2*z) = 10^t * (100 * (10^(q-t) * (a^2*z))) := by
    conv => lhs; rw [show q+2 = t+(q-t)+2 by omega, pow_add 10 _ 2, pow_add 10 t]
    ring
  rw [f, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

lemma clean_end (q r a : ℕ) (lo : 10^q ≤ r + 10^(q+1)*a)
    (miss : ∀ k : ℕ, 1 ≤ k → k ≤ 16 → ¬ HasRepeat ((r+10^(q+1)*a)^k)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 16 → ∀ i : ℕ, i < q →
      (r^k / 10^i % 100) % 11 ≠ 0 := by
  intro k hk hk' i hi hit
  apply miss k hk hk'
  have modr : r + 10^(q+1)*a ≡ r [MOD 10^(q+1)] := by
    show (r + 10^(q+1)*a) % 10^(q+1) = r % 10^(q+1)
    rw [Nat.add_mul_mod_self_left]
  have hd : 10^i * 100 ∣ (10:ℕ)^(q+1) := by
    rw [show (10:ℕ)^i * 100 = 10^(i+2) by rw [pow_add]; rfl]
    exact pow_dvd_pow 10 (by omega)
  refine transfer_hit (i := i) ?_ ((modr.pow k).of_dvd hd) hit
  calc
    10^(i+1) ≤ (10:ℕ)^q := Nat.pow_le_pow_right (by decide) hi
    _ ≤ r + 10^(q+1)*a := lo
    _ ≤ _ := Nat.le_self_pow (by omega) _

lemma leading_digit (q r a : ℕ) (hr : r < 10^(q+1)) (ha : 1 ≤ a)
    (hn : ¬ HasRepeat (r + 10^(q+1)*a)) : a ≠ r / 10^q := by
  intro he
  apply hn
  have small : r / 10^q < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa only [pow_succ, mul_comm] using hr
  apply repeat_of_block (i := q)
  · exact le_trans (Nat.le_mul_of_pos_right _ ha) (Nat.le_add_left _ _)
  rw [pow_succ 10 q, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), ← he,
    show a + 10 * a = 11 * a by omega, Nat.mod_eq_of_lt (by omega : 11 * a < 100)]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_right 11 a)

lemma window (evenCover : H1) (oddCover : H2) (q r a : ℕ) (hq : Odd q)
    (hr : r < 10^(q+1)) (h5 : ¬ 5 ∣ r) (ha : a < 10)
    (hn : 200 < r + 10^(q+1)*a) (lo : 10^q ≤ r + 10^(q+1)*a)
    (clean : ¬ HasRepeat (r + 10^(q+1)*a)) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 16 ∧ HasRepeat ((r+10^(q+1)*a)^k) := by
  by_contra! miss
  have low := clean_end q r a lo (by
    intro k hk hk'
    by_cases h : k = 1
    · simpa only [h, pow_one] using clean
    exact miss k (by omega) hk')
  by_cases az : a = 0
  · subst a
    simp only [mul_zero, add_zero] at lo hn low miss
    obtain ⟨k,t,hk,hk',ht,valid,hit⟩ := evenCover q r hq lo hr hn h5 low
    apply miss k hk hk'
    apply repeat_of_block (i := q+t)
    · have hq1 : 1 ≤ q := by obtain ⟨b,hb⟩ := hq; omega
      have size : q+t+1 ≤ q*k := by
        rcases valid with h | h
        · exact le_trans (by omega : q+t+1 ≤ q*2) (Nat.mul_le_mul_left q hk)
        exact le_trans (by omega : q+t+1 ≤ q*3) (Nat.mul_le_mul_left q h)
      calc
        10^(q+t+1) ≤ (10:ℕ)^(q*k) := Nat.pow_le_pow_right (by decide) size
        _ ≤ r^k := by rw [pow_mul]; exact Nat.pow_le_pow_left lo k
    rwa [pow_add 10 q t, ← Nat.div_div_eq_div_mul]
  have aa : 1 ≤ a := by omega
  have ex : r + 10^(q+1)*a ∉ [203, 246, 323, 389, 487, 581, 624, 626, 696, 746, 861, 923, 927, 946, 947, 46923, 61946] := by
    intro h
    obtain ⟨k,hk,hk',rep⟩ := exceptions _ h
    exact miss k hk hk' rep
  obtain ⟨k,t,hk,hk',ht,hit⟩ :=
    oddCover q r hq hr h5 low a aa ha (leading_digit q r a hr aa clean) hn ex
  apply miss k hk hk'
  apply repeat_of_block (i := q+t)
  · have h : 10^(q+1) ≤ r + 10^(q+1)*a :=
      le_trans (Nat.le_mul_of_pos_right _ aa) (Nat.le_add_left _ _)
    have size : q+t+1 ≤ (q+1)*k :=
      le_trans (by omega : q+t+1 ≤ (q+1)*2) (Nat.mul_le_mul_left _ hk)
    calc
      10^(q+t+1) ≤ (10:ℕ)^((q+1)*k) := Nat.pow_le_pow_right (by decide) size
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left h k
  rw [carry_block q r a k t ht]
  exact hit

theorem main : H1 → H2 → OMA.R_oeis_a324296_R1_H2_R1.H4 := by
  intro h1 h2
  unfold OMA.R_oeis_a324296_R1_H2_R1.H4
  intro F j S r hrs a ha n hn lo clean _
  have mem : r ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hrs)
  obtain ⟨hr, h5, _⟩ := Finset.mem_filter.mp mem
  have bound := Finset.mem_range.mp hr
  have e : 10^(2*j+1+1) = (100:ℕ)^(j+1) := by
    rw [show 2*j+1+1 = 2*(j+1) by omega, pow_mul]
    rfl
  have g : 10^(2*j+1) = (10:ℕ)*100^j := by
    rw [pow_succ, pow_mul, mul_comm]
    rfl
  have y := window h1 h2 (2*j+1) r a ⟨j,rfl⟩
    (by rwa [e]) h5 ha (by rwa [e]) (by rwa [e,g]) (by rwa [e])
  rw [e] at y
  exact y

end OMA.R_oeis_a324296_R1_H2_R1_H4_R1
