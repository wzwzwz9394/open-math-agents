import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1

open Finset

private def referenceSign (b : Bool) : ℤ := if b then 1 else -1

private def binomialConvolution {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), (1 + (-1 : R) ^ k) * (n.choose k : R) * f (n - k)

/-- Integer coefficients of the binomial recurrence for the alternating half-sum. -/
private def coefficient (b : Bool) : ℕ → ℤ
  | 0 => referenceSign b - 1
  | n + 1 =>
    -1 - ∑ i : Fin (n + 1),
      (if Even (i.val + 1) then (((n + 1).choose (i.val + 1) : ℕ) : ℤ) else 0) *
        coefficient b (n - i.val)
termination_by n => n
decreasing_by omega

private theorem coefficient_convolution (b : Bool) (n : ℕ) :
    binomialConvolution (coefficient b) n = if n = 0 then 2 * (referenceSign b - 1) else -2 := by
  cases n with
  | zero => simp [binomialConvolution, coefficient, two_mul]
  | succ n =>
    rw [binomialConvolution, sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, mul_one,
      one_add_one_eq_two, Nat.succ_ne_zero, if_false]
    nth_rw 1 [coefficient]
    rw [← Fin.sum_univ_eq_sum_range]
    have h (i : Fin (n + 1)) :
        (1 + (-1 : ℤ) ^ (i.val + 1)) * ((n + 1).choose (i.val + 1) : ℤ) *
          coefficient b (n + 1 - (i.val + 1)) =
        2 * ((if Even (i.val + 1) then ((n + 1).choose (i.val + 1) : ℤ) else 0) *
          coefficient b (n - i.val)) := by
      rw [show n + 1 - (i.val + 1) = n - i.val by omega]
      rcases Nat.even_or_odd (i.val + 1) with he | ho
      · simp only [he, if_true, he.neg_one_pow, one_add_one_eq_two, mul_assoc]
      · simp [ho.neg_one_pow, Nat.not_even_iff_odd.mpr ho]
    simp_rw [h]
    rw [← mul_sum]
    ring

private theorem convolution_prefix_unique {R : Type*} [CommRing R]
    (cancel : Function.Injective (fun x : R => 2 * x)) {f g : ℕ → R} {N : ℕ}
    (heq : ∀ n ≤ N, binomialConvolution f n = binomialConvolution g n) :
    ∀ n ≤ N, f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have same := heq n hn
    simp only [binomialConvolution, sum_range_succ', pow_zero, Nat.choose_zero_right,
      Nat.cast_one, Nat.sub_zero, mul_one, one_add_one_eq_two] at same
    have tail :
        (∑ k ∈ range n, (1 + (-1) ^ (k + 1)) * (n.choose (k + 1) : R) *
          f (n - (k + 1))) =
        ∑ k ∈ range n, (1 + (-1) ^ (k + 1)) * (n.choose (k + 1) : R) *
          g (n - (k + 1)) := by
      apply sum_congr rfl
      intro k hk
      have hk := mem_range.mp hk
      rw [ih _ (by omega) (by omega)]
    rw [tail] at same
    exact cancel (add_left_cancel same)
private def initial {R : Type*} [CommRing R] (s : R) (n : ℕ) : R :=
  if n = 0 then 2 * (s - 1) else -2

private def reference (b : Bool) (n : ℕ) : ℤ :=
  if b then -((-1 : ℤ) ^ n * coefficient false n) - (if n = 0 then 2 else 0)
  else coefficient false n

private theorem reference_true (n : ℕ) :
    reference true n = -((-1 : ℤ) ^ n * reference false n) - (if n = 0 then 2 else 0) := by
  rfl

private theorem true_convolution (n : ℕ)
    (hf : binomialConvolution (reference false) n = initial (referenceSign false) n) :
    binomialConvolution (reference true) n = initial (referenceSign true) n := by
  have term (k : ℕ) (hk : k ∈ range (n + 1)) :
      (1 + (-1 : ℤ) ^ k) * (n.choose k : ℤ) * reference true (n - k) =
      -((-1 : ℤ) ^ n) * ((1 + (-1 : ℤ) ^ k) * (n.choose k : ℤ) * reference false (n - k)) -
        (if k = n then 2 * (1 + (-1 : ℤ) ^ n) else 0) := by
    rw [reference_true]
    by_cases hkn : k = n
    · subst k
      rcases Nat.even_or_odd n with he | ho
      · simp [he.neg_one_pow]
        ring
      · simp [ho.neg_one_pow]
    · have hsub : n - k ≠ 0 := by have := mem_range.mp hk; omega
      rw [if_neg hkn, if_neg hsub, sub_zero, sub_zero]
      rcases Nat.even_or_odd k with he | ho
      · have heq : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - k) := by
          calc
            _ = (-1 : ℤ) ^ (n - k + k) := by
              have := mem_range.mp hk
              congr 1
              omega
            _ = _ := by rw [pow_add, he.neg_one_pow, mul_one]
        rw [heq]
        ring
      · simp [ho.neg_one_pow]
  unfold binomialConvolution at hf ⊢
  rw [sum_congr rfl term, sum_sub_distrib, ← mul_sum, hf]
  simp only [sum_ite_eq', mem_range, lt_add_iff_pos_right, Nat.one_pos, if_true]
  by_cases hz : n = 0
  · simp [hz, initial, referenceSign]
  · simp [hz, initial]
    ring

theorem coefficient_abs (b : Bool) {n : ℕ} (hn : n ≠ 0) :
    (coefficient b n).natAbs = (coefficient false n).natAbs := by
  cases b
  · rfl
  have eq : reference true n = coefficient true n := by
    apply convolution_prefix_unique (R := ℤ) (fun _ _ h => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)
      (N := n) _ n le_rfl
    intro k _
    have hf : binomialConvolution (reference false) k = initial (referenceSign false) k :=
      coefficient_convolution false k
    exact (true_convolution k hf).trans (coefficient_convolution true k).symm
  rw [← eq, reference_true, if_neg hn, sub_zero, Int.natAbs_neg, Int.natAbs_mul]
  simp [reference]

private def base (p n : ℕ) : ℤ :=
  ((List.range (p / 2)).map fun i => (-1 : ℤ) ^ (i + 1) * ((i + 1 : ℕ) : ℤ) ^ n).sum

private def intercept (p n : ℕ) : ZMod p := ((base p n / (p : ℤ) : ℤ) : ZMod p)

private def slope (p n : ℕ) : ZMod p :=
  (((base p (n + (p - 1)) - base p n) / (p : ℤ) : ℤ) : ZMod p)

private def coefficientGcd (a : ℕ) : ℕ :=
  Nat.gcd (coefficient false a).natAbs (coefficient false (a + 1)).natAbs

private def coefficientQuotient (a : ℕ) : ℕ :=
  coefficientGcd a / (coefficientGcd a).gcd (a.factorial)

private theorem dvd_quotient {p a : ℕ} (hp : p.Prime) (hlt : a < p)
    (hd : p ∣ coefficientGcd a) : p ∣ coefficientQuotient a := by
  let g := coefficientGcd a
  let d := g.gcd (a.factorial)
  have factorization : d * (g / d) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  change p ∣ g / d
  change p ∣ g at hd
  rw [← factorization] at hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · have hfac := hd.trans (Nat.gcd_dvd_right g (a.factorial))
    exact (not_lt_of_ge (hp.dvd_factorial.mp hfac) hlt).elim
  · exact hd

private def weighted (n : ℕ) : List ℤ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | z :: zs, k, c =>
      (if k % 2 = 0 then (c : ℤ) * z else 0) +
        weighted n zs (k + 1) (c * (n - k) / (k + 1))

private def weightedPairs (n : ℕ) : List ℤ → ℕ → ℕ → ℤ
  | _ :: z :: zs, k, c =>
      (c : ℤ) * z +
        weightedPairs n zs (k + 2)
          (c * (n - (k + 2)) * (n - (k + 2) - 1) / ((k + 3) * (k + 4)))
  | _, _, _ => 0

private theorem choose_step (n k : ℕ) :
    n.choose k * (n - k) / (k + 1) = n.choose (k + 1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega : 0 < k + 1)]

private theorem choose_step_two (n k : ℕ) :
    n.choose k * (n - k) * (n - k - 1) / ((k + 1) * (k + 2)) =
      n.choose (k + 2) := by
  rw [← Nat.choose_succ_right_eq, show n - k - 1 = n - (k + 1) by omega]
  rw [show n.choose (k + 1) * (k + 1) * (n - (k + 1)) =
      n.choose (k + 1) * (n - (k + 1)) * (k + 1) by ac_rfl,
    ← Nat.choose_succ_right_eq]
  rw [show n.choose (k + 1 + 1) * (k + 1 + 1) * (k + 1) =
      n.choose (k + 2) * ((k + 1) * (k + 2)) by ac_rfl]
  exact Nat.mul_div_cancel _ (by positivity)

private theorem weighted_cons (n k : ℕ) (z : ℤ) (zs : List ℤ) :
    weighted n (z :: zs) k (n.choose k) =
      (if k % 2 = 0 then (n.choose k : ℤ) * z else 0) +
        weighted n zs (k + 1) (n.choose (k + 1)) := by
  rw [weighted, choose_step]

private theorem weightedPairs_eq (n k : ℕ) (hk : Even k) (zs : List ℤ) :
    weightedPairs n zs k (n.choose (k + 2)) = weighted n zs (k + 1) (n.choose (k + 1)) := by
  induction zs using List.twoStepInduction generalizing k with
  | nil => rfl
  | singleton z =>
    have hm : (k + 1) % 2 ≠ 0 := by
      have := Nat.even_iff.mp hk
      omega
    simp only [weightedPairs, hm, if_false, weighted, add_zero]
  | cons_cons x z zs ih =>
    have hm : (k + 1) % 2 ≠ 0 := by
      have := Nat.even_iff.mp hk
      omega
    have h2 : (k + 1 + 1) % 2 = 0 := by
      have := Nat.even_iff.mp hk
      omega
    simp only [weightedPairs, weighted_cons, hm, h2, if_false, if_true, zero_add]
    rw [show k + 3 = (k + 2) + 1 by rfl, show k + 4 = (k + 2) + 2 by rfl, choose_step_two]
    exact congrArg (fun t => (n.choose (k + 2) : ℤ) * z + t)
      (ih (k + 2) (hk.add (by decide : Even 2)))

private def evenWeighted (n : ℕ) (zs : List ℤ) : ℤ :=
  weightedPairs n zs 0 (n * (n - 1) / 2)

private theorem evenWeighted_eq (n : ℕ) (zs : List ℤ) :
    evenWeighted n zs = weighted n zs 1 n := by
  have h : n * (n - 1) / 2 = n.choose 2 := by
    simpa only [Nat.choose_one_right] using choose_step n 1
  rw [evenWeighted, h]
  simpa only [Nat.zero_add, Nat.choose_one_right] using weightedPairs_eq n 0 (by decide : Even 0) zs

private def prepend (n : ℕ) (zs : List ℤ) : List ℤ :=
  (-1 - evenWeighted n zs) :: zs

private def history (b : Bool) : ℕ → List ℤ
  | 0 => [if b then 0 else -2]
  | n + 1 => prepend (n + 1) (history b n)

private theorem weighted_ofFn (f : ℕ → ℤ) (n k len : ℕ) :
    weighted n (List.ofFn (fun i : Fin len => f (n - (k + i.val)))) k (n.choose k) =
      ∑ i : Fin len, (if (k + i.val) % 2 = 0 then ((n.choose (k + i.val) : ℕ) : ℤ)
        else 0) * f (n - (k + i.val)) := by
  induction len generalizing k with
  | zero => simp [weighted]
  | succ len ih =>
    rw [List.ofFn_succ, weighted, Fin.sum_univ_succ, ← Nat.choose_succ_right_eq,
      Nat.mul_div_cancel _ (by omega : 0 < k + 1)]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have tail (i : Fin len) : k + (i.val + 1) = k + 1 + i.val := by omega
    simp_rw [tail, ih]
    split <;> simp_all

private def cap : ℕ := 2001

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
-- The row checks verify the proposed values against the recurrence.
private def table : List ℤ := eval% history false 2001

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem table_size : table.length = cap + 1 := by
  decide +kernel

private def tableValue (n : ℕ) : ℤ :=
  table.getD (cap - n) 0

private theorem tail_eq {n : ℕ} (hn : n ≤ cap) :
    table.drop (cap - n + 1) =
      List.ofFn (fun i : Fin n => tableValue (n - (i.val + 1))) := by
  apply List.ext_getElem
  · rw [List.length_drop, table_size, List.length_ofFn]
    omega
  intro i hl hr
  have hi : i < n := by simpa using hr
  have heq : cap - (n - (i + 1)) = cap - n + 1 + i := by omega
  have hlt : cap - (n - (i + 1)) < table.length := by rw [table_size]; omega
  rw [List.getElem_drop, List.getElem_ofFn]
  change table[cap - n + 1 + i] = table.getD (cap - (n - (i + 1))) 0
  rw [List.getD_eq_getElem table 0 hlt]
  congr 1
  exact heq.symm

private def checkRow (n : ℕ) : Prop :=
  tableValue n = -1 - evenWeighted n (table.drop (cap - n + 1))

private instance (n : ℕ) : Decidable (checkRow n) :=
  inferInstanceAs (Decidable (_ = _))


set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem base_case : tableValue 0 = referenceSign false - 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem reference_eq (checked : ∀ n : ℕ, n ≤ cap → 0 < n → checkRow n)
    (n : ℕ) (hn : n ≤ cap) : tableValue n = coefficient false n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [coefficient, base_case]
    | succ m =>
      have hc := checked (m + 1) hn (by omega)
      unfold checkRow at hc
      rw [evenWeighted_eq, tail_eq hn] at hc
      have hw := weighted_ofFn tableValue (m + 1) 1 (m + 1)
      simp only [Nat.choose_one_right, Nat.add_comm 1] at hw
      rw [hw] at hc
      rw [hc, coefficient]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show m + 1 - (i.val + 1) = m - i.val by omega, ih _ (by omega) (by omega)]
      split_ifs <;> simp_all [Nat.even_iff]


private def gcdCheck (a : ℕ) : Prop :=
  Nat.gcd (tableValue a).natAbs (tableValue (a + 1)).natAbs ∣ a.factorial

private instance (a : ℕ) : Decidable (gcdCheck a) :=
  inferInstanceAs (Decidable (_ ∣ _))



def H1 : Prop :=
  ∀ (block : Fin 46) (i : Fin 24),
    let n := 1 + 24 * block.val + i.val
    n ≤ 1100 → decide (checkRow n) = true

def H2 : Prop :=
  ∀ (block : Fin 21) (i : Fin 24),
    let n := 1101 + 24 * block.val + i.val
    n ≤ 1600 → decide (checkRow n) = true

def H3 : Prop :=
  (∀ (block : Fin 17) (i : Fin 24),
    let n := 1601 + 24 * block.val + i.val
    n ≤ 2001 → decide (checkRow n) = true) ∧
  (∀ (block : Fin 20) (i : Fin 32),
    let a := 742 + 2 * (32 * block.val + i.val)
    a ≤ 2000 → decide (gcdCheck a) = true)

theorem row_of_block {lo hi n : ℕ}
    (h : ∀ (block : Fin ((hi - lo) / 24 + 1)) (i : Fin 24),
      let m := lo + 24 * block.val + i.val
      m ≤ hi → decide (checkRow m) = true)
    (hl : lo ≤ n) (hu : n ≤ hi) : checkRow n := by
  let q := (n - lo) / 24
  let r := (n - lo) % 24
  have hq : q < (hi - lo) / 24 + 1 := by dsimp [q]; omega
  have hr : r < 24 := Nat.mod_lt _ (by decide)
  have eq : lo + 24 * q + r = n := by dsimp [q, r]; omega
  apply of_decide_eq_true
  simpa only [Fin.val_mk, eq] using
    h ⟨q, hq⟩ ⟨r, hr⟩ (by simpa only [Fin.val_mk, eq] using hu)

private theorem gcd_of_block (h : H3) {a : ℕ} (ha : 742 ≤ a) (hb : a ≤ 2000)
    (he : Even a) : gcdCheck a := by
  obtain ⟨k, hk⟩ := he
  let d := (a - 742) / 2
  let q := d / 32
  let r := d % 32
  have hq : q < 20 := by dsimp [q, d]; omega
  have hr : r < 32 := Nat.mod_lt _ (by decide)
  have eq : 742 + 2 * (32 * q + r) = a := by dsimp [q, r, d]; omega
  apply of_decide_eq_true
  simpa only [Fin.val_mk, eq] using
    h.2 ⟨q, hq⟩ ⟨r, hr⟩ (by simpa only [Fin.val_mk, eq] using hb)

private theorem finite_sieve (low : H1) (middle : H2) (high : H3) (a : ℕ)
    (ha : 742 ≤ a) (hb : a ≤ 2000) (he : Even a) : coefficientGcd a ∣ a.factorial := by
  have checked (n : ℕ) (hn : n ≤ cap) (hnz : 0 < n) : checkRow n := by
    unfold cap at hn
    by_cases hl : n ≤ 1100
    · exact row_of_block (lo := 1) (hi := 1100) low (by omega) hl
    by_cases hm : n ≤ 1600
    · exact row_of_block (lo := 1101) (hi := 1600) middle (by omega) hm
    exact row_of_block (lo := 1601) (hi := 2001) high.1 (by omega) hn
  have hc := gcd_of_block high ha hb he
  unfold gcdCheck at hc
  rw [reference_eq checked a (by unfold cap; omega),
    reference_eq checked (a + 1) (by unfold cap; omega)] at hc
  exact hc

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 199 ≤ p → ∀ a : ℕ, 2002 ≤ a → a < p - 1 → Even a →
    (p, a) ∉ ([(433, 214), (5107, 4870)] : List (ℕ × ℕ)) →
    p ∣ coefficientQuotient a → (slope p a ≠ 0 ∨ slope p (a + 1) ≠ 0) →
    intercept p a * slope p (a + 1) ≠ intercept p (a + 1) * slope p a

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1.H2 := by
  intro low middle high tail p hp hp199 a ha hpa he hpair
  dsimp only
  intro hd hs
  let b := decide (Even (p / 2))
  have hd' : p ∣ Nat.gcd (coefficient b a).natAbs (coefficient b (a + 1)).natAbs := by
    with_unfolding_all exact hd
  have hdg : p ∣ coefficientGcd a := by
    rw [coefficient_abs b (by omega : a ≠ 0),
      coefficient_abs b (by omega : a + 1 ≠ 0)] at hd'
    exact hd'
  by_cases hf : a ≤ 2000
  · have hfac := hp.dvd_factorial.mp (hdg.trans (finite_sieve low middle high a ha hf he))
    omega
  · have ha' : 2002 ≤ a := by
      obtain ⟨k, hk⟩ := he
      omega
    have htail := tail p hp hp199 a ha' hpa he hpair (dvd_quotient hp (by omega) hdg)
    with_unfolding_all exact htail hs

end OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1
