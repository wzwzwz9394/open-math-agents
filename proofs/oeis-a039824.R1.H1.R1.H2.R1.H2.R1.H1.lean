import OMAReductions.R_oeis_a039824_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a039824.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a039824.R1.H1.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n k : ℕ, n ≤ 300 → 65 ≤ n → (n^2+n+9)/3 < k → k+1 < n^2-(n^2-n+4)/2 →     (P n).coeff k = (P n).coeff (k+1) →     ∃ t : ℕ, t ≤ n^2-5 ∧ (P n).coeff k < (P n).coeff t

-- Source: https://oeis.org/A039824, conjecture of Ralf Stephan
-- Credit: @Dugongue for the statement, @frido22 for the first reduction,
-- @HBreitkreutz and @csjune for the subsequent range reductions.
-- The latter use positional evaluation for n through 64.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/119371
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/126096
-- Credit: @walterreade for the finite split. The separate numerical
-- cross-check used the two parity windows discussed by @mjkang-estrella.
-- The four finite implications share this proof of strict unimodality.

/-!
For a product with nonnegative coefficients, evaluation at a sufficiently
large power of two packs its coefficients into disjoint fields. The high
bit of every field is reserved for comparison. One subtraction can thus
certify all adjacent comparisons, including the change of direction at m.

Everything below, including the finite evaluations, is checked by the kernel.
-/

namespace Profile39824
open Polynomial Finset OMA.S_oeis_a039824 OMA.R_oeis_a039824_R1

/-- Base 2^s repunit with t digits. -/
def ones (s t : ℕ) : ℕ := ((1 <<< (s*t)) - 1) / ((1 <<< s) - 1)

theorem ones_eq {s : ℕ} (hs : 0 < s) (t : ℕ) :
    ones s t = ∑ i ∈ range t, (2^s)^i := by
  have h : 1 < 2^s := Nat.one_lt_two_pow hs.ne'
  unfold ones
  simp only [Nat.shiftLeft_eq, one_mul, pow_mul]
  rw [← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega)]

/-- The factor at field-width s evaluated without constructing any polynomials. -/
def term (s i : ℕ) : ℕ := 1 + (ones (2*s) i <<< s)

/-- Divide a product into halves so large factors only appear near the root.
For 0 ≤ len ≤ 2^d this evaluates factors start+1 through start+len. -/
def tree (s : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, l => if l = 0 then 1 else term s (a+1)
  | d+1, a, l =>
    if l = 0 then 1 else if l = 1 then term s (a+1) else
    tree s d a (l/2) * tree s d (a+l/2) (l-l/2)

lemma tree_eq (s d a l : ℕ) (hl : l ≤ 2^d) :
    tree s d a l = ∏ i ∈ range l, term s (a+i+1) := by
  induction d generalizing a l with
  | zero =>
    have h : l = 0 ∨ l = 1 := by simp only [pow_zero] at hl; omega
    rcases h with rfl | rfl <;> simp [tree]
  | succ d ih =>
    by_cases h : l = 0
    · subst l; simp [tree]
    by_cases h' : l = 1
    · subst l; simp [tree]
    rw [pow_succ] at hl
    rw [tree, if_neg h, if_neg h', ih _ _ (by omega), ih _ _ (by omega)]
    have e := prod_range_add (fun i => term s (a+i+1)) (l/2) (l-l/2)
    rw [show l/2+(l-l/2)=l by omega] at e
    simpa only [← add_assoc] using e.symm

lemma eval_step (n x : ℕ) :
    (P (n+1)).eval x = (P n).eval x * (1 + ∑ j ∈ range (n+1), x^(2*j+1)) := by
  rw [product_step (factor := fun i => 1 + ∑ j ∈ range i, (X : ℕ[X]) ^ (2*j+1))
    (fun _ => rfl)]
  simp only [eval_mul, eval_add, eval_one, eval_finsetSum, eval_pow, eval_X]

lemma tree_eval {s : ℕ} (hs : 0 < s) (n d : ℕ) (hn : n ≤ 2^d) :
    tree s d 0 n = (P n).eval (2^s) := by
  rw [tree_eq s d 0 n hn]
  clear hn
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [prod_range_succ, ih, eval_step, zero_add]
    congr 1
    unfold term
    rw [Nat.shiftLeft_eq, ones_eq (by omega), Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show 2*s=s*2 by omega, pow_mul, ← pow_mul, pow_succ]

lemma eval_one_eq (n : ℕ) : (P n).eval 1 = (n+1).factorial := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [eval_step, ih, Nat.factorial_succ (n+1)]
    simp [add_comm, mul_comm]

lemma deg_eq (n : ℕ) : (P n).natDegree = n^2 :=
  (product_data (factor := fun i => 1 + ∑ j ∈ range i, (X : ℕ[X]) ^ (2*j+1))
    (fun _ => rfl) n).2

lemma coeff_le (n i : ℕ) : (P n).coeff i ≤ (n+1).factorial := by
  rw [← eval_one_eq, eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hi : i < (P n).natDegree + 1
  · exact Finset.single_le_sum (f := (P n).coeff) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _

/-- Packed fields, indexed from the least significant one. -/
def pack (s l : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range l, f i * (2^s)^i

lemma pack_step (s l : ℕ) (f : ℕ → ℕ) :
    pack s (l+1) f = 2^s * pack s l (fun j => f (j+1)) + f 0 := by
  unfold pack
  rw [sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

lemma pack_add (s l : ℕ) (f g : ℕ → ℕ) :
    pack s l (fun j => f j + g j) = pack s l f + pack s l g := by
  simp only [pack, add_mul, sum_add_distrib]

lemma pack_head {s : ℕ} (hs : 0 < s) (l m b : ℕ) (hm : m ≤ l) :
    pack s l (fun i => if i < m then b else 0) = b * ones s m := by
  rw [ones_eq hs, Finset.mul_sum, pack]
  symm
  calc
    _ = ∑ i ∈ range m, (if i < m then b else 0) * (2^s)^i :=
      sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)]
    _ = _ := by
      refine sum_subset (range_mono hm) ?_
      intro i _ hi
      simp only [mem_range] at hi
      rw [if_neg hi, zero_mul]

lemma pack_const {s : ℕ} (hs : 0 < s) (l b : ℕ) :
    pack s l (fun _ => b) = b * ones s l := by
  rw [ones_eq hs, Finset.mul_sum, pack]

lemma pack_shift (n s : ℕ) (h : (P n).coeff 0 < 2^s) :
    ((P n).eval (2^s)) >>> s = pack s (n^2+1) (fun i => (P n).coeff (i+1)) := by
  have he : (P n).eval (2^s) = pack s (n^2+1+1) (P n).coeff :=
    eval_eq_sum_range' (by rw [deg_eq]; omega) _
  rw [Nat.shiftRight_eq_div_pow, he, pack_step, add_comm,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h, zero_add]

lemma high_bit (w x : ℕ) (hx : x < 2^(w+1)) :
    x.testBit w = decide (2^w ≤ x) := by
  by_cases h : x < 2^w
  · rw [Nat.testBit_lt_two_pow h, decide_eq_false (by omega)]
  rw [pow_succ] at hx
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega),
    decide_eq_true (by omega)]
  rfl

lemma pack_test (w l : ℕ) (f : ℕ → ℕ) (hf : ∀ j < l, f j < 2^(w+1))
    (i : ℕ) (hi : i < l) :
    (pack (w+1) l f).testBit (i*(w+1)+w) = decide (2^w ≤ f i) := by
  induction l generalizing f i with
  | zero => omega
  | succ l ih =>
    rw [pack_step, Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    cases i with
    | zero =>
      rw [zero_mul, zero_add, if_pos (by omega)]
      exact high_bit w _ (hf _ (by omega))
    | succ i =>
      rw [Nat.succ_mul, if_neg (by omega),
        show i*(w+1)+(w+1)+w-(w+1) = i*(w+1)+w by omega]
      exact ih (fun j => f (j+1)) (fun j hj => hf _ (by omega)) i (by omega)

end Profile39824

namespace Profile39824
open Polynomial Finset OMA.S_oeis_a039824

/-- Mask that selects the comparison bit of each of the first l fields. -/
def mask (w l : ℕ) : ℕ := ones (w+1) l <<< w

lemma mask_test {w l i : ℕ} :
    (mask w l).testBit (i*(w+1)+w) = decide (i < l) := by
  let f (j : ℕ) := if j < l then 2^w else 0
  have hf : ∀ j < l+i+1, f j < 2^(w+1) := by
    intro j _
    have ht := Nat.two_pow_pos w
    unfold f
    rw [pow_succ]
    split <;> omega
  have e : mask w l = pack (w+1) (l+i+1) f := by
    unfold mask f
    rw [Nat.shiftLeft_eq, mul_comm, pack_head (by omega) _ _ _ (by omega)]
  rw [e, pack_test w _ f hf _ (by omega)]
  by_cases h : i < l
  · simp [f, h]
  · simp [f, h]

/-- The m initial fields are tested for strict increase by subtracting an
extra one. The rest are tested for strict decrease. -/
def compareWord (w n m v : ℕ) : ℕ :=
  mask w (n^2+1) + (v >>> (w+1)) - (v + ones (w+1) m)

def gap (w m : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  2^w + c (i+1) - (c i + if i < m then 1 else 0)

lemma gap_fits (w m : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < 2^w) (i : ℕ) :
    gap w m c i < 2^(w+1) := by
  have h := hc (i+1)
  unfold gap
  rw [pow_succ]
  omega

lemma compare_eq (w n m : ℕ) (hm : m ≤ n^2-5) (hc : ∀ i, (P n).coeff i < 2^w) :
    compareWord w n m ((P n).eval (2^(w+1))) =
      pack (w+1) (n^2+1) (gap w m (P n).coeff) := by
  let c := (P n).coeff
  let l := n^2+1
  have hV : (P n).eval (2^(w+1)) = pack (w+1) l c :=
    eval_eq_sum_range' (by unfold l; rw [deg_eq]; omega) _
  have hH : mask w (n^2+1) = pack (w+1) l (fun _ => 2^w) := by
    rw [mask, Nat.shiftLeft_eq, mul_comm, pack_const (by omega)]
  have hM : ones (w+1) m = pack (w+1) l (fun i => if i < m then 1 else 0) := by
    rw [pack_head (by omega) _ _ _ (by unfold l; omega), one_mul]
  have h0 : (P n).coeff 0 < 2^(w+1) := by have := hc 0; rw [pow_succ]; omega
  have eqn : (fun i => 2^w + c (i+1)) =
      (fun i => gap w m c i + (c i + if i < m then 1 else 0)) := by
    funext i
    have h : c i < 2^w := hc i
    unfold gap
    split <;> omega
  unfold compareWord
  rw [pack_shift n _ h0, hV, hH, hM]
  change pack (w+1) l (fun _ => 2^w) + pack (w+1) l (fun j => c (j+1)) -
      (pack (w+1) l c + pack (w+1) l (fun i => if i < m then 1 else 0)) = _
  rw [← pack_add, eqn, pack_add, pack_add, Nat.add_sub_cancel]

/-- Strict rise followed by strict fall along the full interval whose
injectivity is at issue in the first reduction. -/
def Shape (n m : ℕ) : Prop :=
  m ≤ n^2-5 ∧ ∀ i < n^2-5,
    (i < m → (P n).coeff i < (P n).coeff (i+1)) ∧
    (m ≤ i → (P n).coeff (i+1) < (P n).coeff i)

def passes (w n m : ℕ) : Bool :=
  (compareWord w n m (tree (w+1) 9 0 n) &&& mask w (n^2-5)) == mask w m

theorem read_check (w n m : ℕ) (hb : (n+1).factorial < 1 <<< w)
    (hn : n ≤ 2^9) (hm : m ≤ n^2-5) (hq : passes w n m = true) : Shape n m := by
  rw [Nat.shiftLeft_eq, one_mul] at hb
  have hc (i : ℕ) := lt_of_le_of_lt (coeff_le n i) hb
  unfold passes at hq
  rw [beq_iff_eq, tree_eval (by omega) n 9 hn, compare_eq w n m hm hc] at hq
  refine ⟨hm, fun i hi => ?_⟩
  have h := congrArg (fun a : ℕ => a.testBit (i*(w+1)+w)) hq
  rw [Nat.testBit_and, mask_test, mask_test, decide_eq_true hi, Bool.and_true,
    pack_test _ _ _ (fun j _ => gap_fits _ _ _ hc j) _ (by omega)] at h
  have ht := Nat.two_pow_pos w
  unfold gap at h
  constructor
  · intro hlt
    rw [if_pos hlt, decide_eq_true hlt] at h
    have := of_decide_eq_true h
    omega
  · intro hge
    rw [if_neg (not_lt.mpr hge), decide_eq_false (not_lt.mpr hge)] at h
    have := of_decide_eq_false h
    omega

end Profile39824

namespace Profile39824
open OMA.S_oeis_a039824

def Segment (Q : ℕ → Prop) (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i ≤ hi → Q i

lemma singletonRow {Q : ℕ → Prop} {n : ℕ} (h : Q n) : Segment Q n n := by
  intro j h₁ h₂
  rwa [le_antisymm h₂ h₁]

lemma joinRows {Q : ℕ → Prop} {lo mid hi : ℕ} (hl : Segment Q lo mid)
    (hr : Segment Q (mid+1) hi) : Segment Q lo hi := by
  intro i h₁ h₂
  by_cases h : i ≤ mid
  · exact hl i h₁ h
  · exact hr i (by omega) h₂

def HasPeak (n : ℕ) := ∃ m, Shape n m

lemma row {n m : ℕ} (h : Shape n m) : Segment HasPeak n n :=
  singletonRow (Q := HasPeak) (n := n) ⟨m,h⟩

end Profile39824

namespace Profile39824

set_option maxRecDepth 5000 in
theorem shape65 : Shape 65 2084 :=
  read_check 309 65 2084 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape66 : Shape 66 2149 :=
  read_check 315 66 2149 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape67 : Shape 67 2215 :=
  read_check 321 67 2215 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape68 : Shape 68 2282 :=
  read_check 327 68 2282 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape69 : Shape 69 2350 :=
  read_check 333 69 2350 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape70 : Shape 70 2419 :=
  read_check 339 70 2419 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape71 : Shape 71 2489 :=
  read_check 345 71 2489 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape72 : Shape 72 2560 :=
  read_check 351 72 2560 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape73 : Shape 73 2632 :=
  read_check 358 73 2632 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape74 : Shape 74 2705 :=
  read_check 364 74 2705 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape75 : Shape 75 2779 :=
  read_check 370 75 2779 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape76 : Shape 76 2854 :=
  read_check 376 76 2854 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape77 : Shape 77 2930 :=
  read_check 383 77 2930 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape78 : Shape 78 3007 :=
  read_check 389 78 3007 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape79 : Shape 79 3085 :=
  read_check 395 79 3085 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape80 : Shape 80 3164 :=
  read_check 402 80 3164 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape81 : Shape 81 3244 :=
  read_check 408 81 3244 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape82 : Shape 82 3325 :=
  read_check 414 82 3325 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape83 : Shape 83 3407 :=
  read_check 421 83 3407 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape84 : Shape 84 3490 :=
  read_check 427 84 3490 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape85 : Shape 85 3574 :=
  read_check 434 85 3574 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape86 : Shape 86 3659 :=
  read_check 440 86 3659 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape87 : Shape 87 3745 :=
  read_check 447 87 3745 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape88 : Shape 88 3832 :=
  read_check 453 88 3832 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape89 : Shape 89 3920 :=
  read_check 459 89 3920 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape90 : Shape 90 4009 :=
  read_check 466 90 4009 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape91 : Shape 91 4099 :=
  read_check 473 91 4099 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape92 : Shape 92 4190 :=
  read_check 479 92 4190 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape93 : Shape 93 4282 :=
  read_check 486 93 4282 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape94 : Shape 94 4375 :=
  read_check 492 94 4375 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape95 : Shape 95 4469 :=
  read_check 499 95 4469 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape96 : Shape 96 4564 :=
  read_check 505 96 4564 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape97 : Shape 97 4660 :=
  read_check 512 97 4660 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape98 : Shape 98 4757 :=
  read_check 519 98 4757 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape99 : Shape 99 4855 :=
  read_check 525 99 4855 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape100 : Shape 100 4954 :=
  read_check 532 100 4954 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape101 : Shape 101 5054 :=
  read_check 539 101 5054 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape102 : Shape 102 5155 :=
  read_check 545 102 5155 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape103 : Shape 103 5257 :=
  read_check 552 103 5257 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape104 : Shape 104 5360 :=
  read_check 559 104 5360 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape105 : Shape 105 5464 :=
  read_check 565 105 5464 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape106 : Shape 106 5569 :=
  read_check 572 106 5569 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape107 : Shape 107 5675 :=
  read_check 579 107 5675 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape108 : Shape 108 5782 :=
  read_check 586 108 5782 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape109 : Shape 109 5890 :=
  read_check 592 109 5890 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape110 : Shape 110 5999 :=
  read_check 599 110 5999 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape111 : Shape 111 6109 :=
  read_check 606 111 6109 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape112 : Shape 112 6220 :=
  read_check 613 112 6220 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape113 : Shape 113 6332 :=
  read_check 620 113 6332 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape114 : Shape 114 6445 :=
  read_check 627 114 6445 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape115 : Shape 115 6559 :=
  read_check 633 115 6559 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape116 : Shape 116 6674 :=
  read_check 640 116 6674 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape117 : Shape 117 6790 :=
  read_check 647 117 6790 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape118 : Shape 118 6907 :=
  read_check 654 118 6907 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape119 : Shape 119 7025 :=
  read_check 661 119 7025 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape120 : Shape 120 7144 :=
  read_check 668 120 7144 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape121 : Shape 121 7264 :=
  read_check 675 121 7264 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape122 : Shape 122 7385 :=
  read_check 682 122 7385 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape123 : Shape 123 7507 :=
  read_check 689 123 7507 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape124 : Shape 124 7630 :=
  read_check 696 124 7630 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape125 : Shape 125 7754 :=
  read_check 703 125 7754 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape126 : Shape 126 7879 :=
  read_check 710 126 7879 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape127 : Shape 127 8005 :=
  read_check 717 127 8005 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape128 : Shape 128 8132 :=
  read_check 724 128 8132 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape129 : Shape 129 8260 :=
  read_check 731 129 8260 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape130 : Shape 130 8389 :=
  read_check 738 130 8389 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape131 : Shape 131 8519 :=
  read_check 745 131 8519 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape132 : Shape 132 8650 :=
  read_check 752 132 8650 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape133 : Shape 133 8782 :=
  read_check 759 133 8782 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape134 : Shape 134 8915 :=
  read_check 766 134 8915 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape135 : Shape 135 9049 :=
  read_check 773 135 9049 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape136 : Shape 136 9184 :=
  read_check 780 136 9184 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape137 : Shape 137 9320 :=
  read_check 787 137 9320 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape138 : Shape 138 9457 :=
  read_check 794 138 9457 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape139 : Shape 139 9596 :=
  read_check 802 139 9596 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape140 : Shape 140 9735 :=
  read_check 809 140 9735 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape141 : Shape 141 9874 :=
  read_check 816 141 9874 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape142 : Shape 142 10015 :=
  read_check 823 142 10015 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape143 : Shape 143 10158 :=
  read_check 830 143 10158 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape144 : Shape 144 10301 :=
  read_check 837 144 10301 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape145 : Shape 145 10445 :=
  read_check 845 145 10445 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape146 : Shape 146 10590 :=
  read_check 852 146 10590 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape147 : Shape 147 10736 :=
  read_check 859 147 10736 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape148 : Shape 148 10883 :=
  read_check 866 148 10883 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape149 : Shape 149 11031 :=
  read_check 873 149 11031 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape150 : Shape 150 11180 :=
  read_check 881 150 11180 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape151 : Shape 151 11330 :=
  read_check 888 151 11330 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape152 : Shape 152 11481 :=
  read_check 895 152 11481 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape153 : Shape 153 11633 :=
  read_check 902 153 11633 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape154 : Shape 154 11786 :=
  read_check 910 154 11786 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape155 : Shape 155 11940 :=
  read_check 917 155 11940 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape156 : Shape 156 12095 :=
  read_check 924 156 12095 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape157 : Shape 157 12251 :=
  read_check 932 157 12251 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape158 : Shape 158 12408 :=
  read_check 939 158 12408 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape159 : Shape 159 12566 :=
  read_check 946 159 12566 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape160 : Shape 160 12725 :=
  read_check 953 160 12725 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape161 : Shape 161 12885 :=
  read_check 961 161 12885 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape162 : Shape 162 13046 :=
  read_check 968 162 13046 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape163 : Shape 163 13208 :=
  read_check 976 163 13208 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape164 : Shape 164 13371 :=
  read_check 983 164 13371 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape165 : Shape 165 13535 :=
  read_check 990 165 13535 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape166 : Shape 166 13700 :=
  read_check 998 166 13700 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape167 : Shape 167 13866 :=
  read_check 1005 167 13866 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape168 : Shape 168 14033 :=
  read_check 1012 168 14033 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape169 : Shape 169 14201 :=
  read_check 1020 169 14201 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape170 : Shape 170 14370 :=
  read_check 1027 170 14370 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape171 : Shape 171 14540 :=
  read_check 1035 171 14540 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape172 : Shape 172 14711 :=
  read_check 1042 172 14711 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape173 : Shape 173 14883 :=
  read_check 1050 173 14883 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape174 : Shape 174 15056 :=
  read_check 1057 174 15056 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape175 : Shape 175 15230 :=
  read_check 1065 175 15230 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape176 : Shape 176 15405 :=
  read_check 1072 176 15405 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape177 : Shape 177 15581 :=
  read_check 1079 177 15581 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape178 : Shape 178 15758 :=
  read_check 1087 178 15758 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape179 : Shape 179 15936 :=
  read_check 1094 179 15936 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape180 : Shape 180 16115 :=
  read_check 1102 180 16115 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape181 : Shape 181 16295 :=
  read_check 1109 181 16295 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape182 : Shape 182 16476 :=
  read_check 1117 182 16476 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape183 : Shape 183 16658 :=
  read_check 1124 183 16658 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape184 : Shape 184 16841 :=
  read_check 1132 184 16841 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape185 : Shape 185 17025 :=
  read_check 1140 185 17025 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape186 : Shape 186 17210 :=
  read_check 1147 186 17210 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape187 : Shape 187 17396 :=
  read_check 1155 187 17396 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape188 : Shape 188 17583 :=
  read_check 1162 188 17583 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape189 : Shape 189 17771 :=
  read_check 1170 189 17771 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape190 : Shape 190 17960 :=
  read_check 1177 190 17960 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape191 : Shape 191 18150 :=
  read_check 1185 191 18150 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape192 : Shape 192 18341 :=
  read_check 1193 192 18341 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape193 : Shape 193 18533 :=
  read_check 1200 193 18533 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape194 : Shape 194 18726 :=
  read_check 1208 194 18726 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape195 : Shape 195 18920 :=
  read_check 1215 195 18920 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape196 : Shape 196 19115 :=
  read_check 1223 196 19115 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape197 : Shape 197 19311 :=
  read_check 1231 197 19311 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape198 : Shape 198 19508 :=
  read_check 1238 198 19508 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape199 : Shape 199 19706 :=
  read_check 1246 199 19706 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape200 : Shape 200 19905 :=
  read_check 1254 200 19905 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape201 : Shape 201 20105 :=
  read_check 1261 201 20105 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape202 : Shape 202 20306 :=
  read_check 1269 202 20306 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape203 : Shape 203 20508 :=
  read_check 1277 203 20508 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape204 : Shape 204 20711 :=
  read_check 1284 204 20711 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape205 : Shape 205 20915 :=
  read_check 1292 205 20915 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape206 : Shape 206 21120 :=
  read_check 1300 206 21120 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape207 : Shape 207 21326 :=
  read_check 1307 207 21326 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape208 : Shape 208 21533 :=
  read_check 1315 208 21533 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape209 : Shape 209 21741 :=
  read_check 1323 209 21741 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape210 : Shape 210 21950 :=
  read_check 1330 210 21950 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape211 : Shape 211 22160 :=
  read_check 1338 211 22160 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape212 : Shape 212 22371 :=
  read_check 1346 212 22371 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape213 : Shape 213 22583 :=
  read_check 1354 213 22583 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape214 : Shape 214 22796 :=
  read_check 1361 214 22796 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape215 : Shape 215 23010 :=
  read_check 1369 215 23010 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape216 : Shape 216 23225 :=
  read_check 1377 216 23225 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape217 : Shape 217 23441 :=
  read_check 1385 217 23441 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape218 : Shape 218 23658 :=
  read_check 1392 218 23658 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape219 : Shape 219 23876 :=
  read_check 1400 219 23876 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape220 : Shape 220 24095 :=
  read_check 1408 220 24095 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape221 : Shape 221 24315 :=
  read_check 1416 221 24315 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape222 : Shape 222 24536 :=
  read_check 1424 222 24536 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape223 : Shape 223 24758 :=
  read_check 1431 223 24758 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape224 : Shape 224 24981 :=
  read_check 1439 224 24981 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape225 : Shape 225 25205 :=
  read_check 1447 225 25205 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape226 : Shape 226 25430 :=
  read_check 1455 226 25430 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape227 : Shape 227 25656 :=
  read_check 1463 227 25656 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape228 : Shape 228 25883 :=
  read_check 1471 228 25883 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape229 : Shape 229 26111 :=
  read_check 1478 229 26111 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape230 : Shape 230 26340 :=
  read_check 1486 230 26340 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape231 : Shape 231 26570 :=
  read_check 1494 231 26570 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape232 : Shape 232 26801 :=
  read_check 1502 232 26801 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape233 : Shape 233 27033 :=
  read_check 1510 233 27033 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape234 : Shape 234 27266 :=
  read_check 1518 234 27266 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape235 : Shape 235 27500 :=
  read_check 1526 235 27500 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape236 : Shape 236 27735 :=
  read_check 1533 236 27735 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape237 : Shape 237 27971 :=
  read_check 1541 237 27971 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape238 : Shape 238 28208 :=
  read_check 1549 238 28208 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape239 : Shape 239 28446 :=
  read_check 1557 239 28446 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape240 : Shape 240 28685 :=
  read_check 1565 240 28685 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape241 : Shape 241 28925 :=
  read_check 1573 241 28925 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape242 : Shape 242 29166 :=
  read_check 1581 242 29166 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape243 : Shape 243 29408 :=
  read_check 1589 243 29408 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape244 : Shape 244 29651 :=
  read_check 1597 244 29651 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape245 : Shape 245 29895 :=
  read_check 1605 245 29895 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape246 : Shape 246 30140 :=
  read_check 1613 246 30140 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape247 : Shape 247 30386 :=
  read_check 1621 247 30386 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape248 : Shape 248 30633 :=
  read_check 1629 248 30633 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape249 : Shape 249 30881 :=
  read_check 1637 249 30881 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape250 : Shape 250 31130 :=
  read_check 1645 250 31130 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape251 : Shape 251 31380 :=
  read_check 1653 251 31380 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape252 : Shape 252 31631 :=
  read_check 1661 252 31631 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape253 : Shape 253 31883 :=
  read_check 1669 253 31883 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape254 : Shape 254 32136 :=
  read_check 1676 254 32136 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape255 : Shape 255 32390 :=
  read_check 1684 255 32390 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape256 : Shape 256 32645 :=
  read_check 1693 256 32645 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape257 : Shape 257 32901 :=
  read_check 1701 257 32901 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape258 : Shape 258 33158 :=
  read_check 1709 258 33158 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape259 : Shape 259 33416 :=
  read_check 1717 259 33416 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape260 : Shape 260 33675 :=
  read_check 1725 260 33675 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape261 : Shape 261 33935 :=
  read_check 1733 261 33935 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape262 : Shape 262 34196 :=
  read_check 1741 262 34196 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape263 : Shape 263 34458 :=
  read_check 1749 263 34458 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape264 : Shape 264 34721 :=
  read_check 1757 264 34721 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape265 : Shape 265 34985 :=
  read_check 1765 265 34985 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape266 : Shape 266 35250 :=
  read_check 1773 266 35250 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape267 : Shape 267 35516 :=
  read_check 1781 267 35516 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape268 : Shape 268 35783 :=
  read_check 1789 268 35783 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape269 : Shape 269 36051 :=
  read_check 1797 269 36051 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape270 : Shape 270 36320 :=
  read_check 1805 270 36320 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape271 : Shape 271 36590 :=
  read_check 1813 271 36590 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape272 : Shape 272 36861 :=
  read_check 1821 272 36861 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape273 : Shape 273 37133 :=
  read_check 1829 273 37133 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape274 : Shape 274 37406 :=
  read_check 1838 274 37406 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape275 : Shape 275 37680 :=
  read_check 1846 275 37680 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape276 : Shape 276 37955 :=
  read_check 1854 276 37955 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape277 : Shape 277 38231 :=
  read_check 1862 277 38231 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape278 : Shape 278 38508 :=
  read_check 1870 278 38508 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape279 : Shape 279 38786 :=
  read_check 1878 279 38786 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape280 : Shape 280 39065 :=
  read_check 1886 280 39065 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape281 : Shape 281 39345 :=
  read_check 1894 281 39345 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape282 : Shape 282 39626 :=
  read_check 1903 282 39626 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape283 : Shape 283 39908 :=
  read_check 1911 283 39908 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape284 : Shape 284 40191 :=
  read_check 1919 284 40191 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape285 : Shape 285 40475 :=
  read_check 1927 285 40475 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape286 : Shape 286 40760 :=
  read_check 1935 286 40760 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape287 : Shape 287 41046 :=
  read_check 1943 287 41046 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape288 : Shape 288 41333 :=
  read_check 1952 288 41333 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape289 : Shape 289 41621 :=
  read_check 1960 289 41621 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape290 : Shape 290 41910 :=
  read_check 1968 290 41910 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape291 : Shape 291 42200 :=
  read_check 1976 291 42200 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape292 : Shape 292 42491 :=
  read_check 1984 292 42491 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape293 : Shape 293 42783 :=
  read_check 1992 293 42783 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape294 : Shape 294 43076 :=
  read_check 2001 294 43076 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape295 : Shape 295 43370 :=
  read_check 2009 295 43370 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape296 : Shape 296 43665 :=
  read_check 2017 296 43665 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape297 : Shape 297 43961 :=
  read_check 2025 297 43961 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape298 : Shape 298 44258 :=
  read_check 2034 298 44258 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape299 : Shape 299 44556 :=
  read_check 2042 299 44556 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 5000 in
theorem shape300 : Shape 300 44855 :=
  read_check 2050 300 44855 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem profiles65 : Segment HasPeak 65 300 :=
  joinRows (mid := 182)
    (joinRows (mid := 123)
      (joinRows (mid := 94)
        (joinRows (mid := 79)
          (joinRows (mid := 72)
            (joinRows (mid := 68)
              (joinRows (mid := 66)
                (joinRows (mid := 65) (row shape65) (row shape66))
                (joinRows (mid := 67) (row shape67) (row shape68)))
              (joinRows (mid := 70)
                (joinRows (mid := 69) (row shape69) (row shape70))
                (joinRows (mid := 71) (row shape71) (row shape72))))
            (joinRows (mid := 76)
              (joinRows (mid := 74)
                (joinRows (mid := 73) (row shape73) (row shape74))
                (joinRows (mid := 75) (row shape75) (row shape76)))
              (joinRows (mid := 78) (joinRows (mid := 77) (row shape77) (row shape78)) (row shape79))))
          (joinRows (mid := 87)
            (joinRows (mid := 83)
              (joinRows (mid := 81)
                (joinRows (mid := 80) (row shape80) (row shape81))
                (joinRows (mid := 82) (row shape82) (row shape83)))
              (joinRows (mid := 85)
                (joinRows (mid := 84) (row shape84) (row shape85))
                (joinRows (mid := 86) (row shape86) (row shape87))))
            (joinRows (mid := 91)
              (joinRows (mid := 89)
                (joinRows (mid := 88) (row shape88) (row shape89))
                (joinRows (mid := 90) (row shape90) (row shape91)))
              (joinRows (mid := 93) (joinRows (mid := 92) (row shape92) (row shape93)) (row shape94)))))
        (joinRows (mid := 109)
          (joinRows (mid := 102)
            (joinRows (mid := 98)
              (joinRows (mid := 96)
                (joinRows (mid := 95) (row shape95) (row shape96))
                (joinRows (mid := 97) (row shape97) (row shape98)))
              (joinRows (mid := 100)
                (joinRows (mid := 99) (row shape99) (row shape100))
                (joinRows (mid := 101) (row shape101) (row shape102))))
            (joinRows (mid := 106)
              (joinRows (mid := 104)
                (joinRows (mid := 103) (row shape103) (row shape104))
                (joinRows (mid := 105) (row shape105) (row shape106)))
              (joinRows (mid := 108) (joinRows (mid := 107) (row shape107) (row shape108)) (row shape109))))
          (joinRows (mid := 116)
            (joinRows (mid := 113)
              (joinRows (mid := 111)
                (joinRows (mid := 110) (row shape110) (row shape111))
                (joinRows (mid := 112) (row shape112) (row shape113)))
              (joinRows (mid := 115) (joinRows (mid := 114) (row shape114) (row shape115)) (row shape116)))
            (joinRows (mid := 120)
              (joinRows (mid := 118)
                (joinRows (mid := 117) (row shape117) (row shape118))
                (joinRows (mid := 119) (row shape119) (row shape120)))
              (joinRows (mid := 122) (joinRows (mid := 121) (row shape121) (row shape122)) (row shape123))))))
      (joinRows (mid := 153)
        (joinRows (mid := 138)
          (joinRows (mid := 131)
            (joinRows (mid := 127)
              (joinRows (mid := 125)
                (joinRows (mid := 124) (row shape124) (row shape125))
                (joinRows (mid := 126) (row shape126) (row shape127)))
              (joinRows (mid := 129)
                (joinRows (mid := 128) (row shape128) (row shape129))
                (joinRows (mid := 130) (row shape130) (row shape131))))
            (joinRows (mid := 135)
              (joinRows (mid := 133)
                (joinRows (mid := 132) (row shape132) (row shape133))
                (joinRows (mid := 134) (row shape134) (row shape135)))
              (joinRows (mid := 137) (joinRows (mid := 136) (row shape136) (row shape137)) (row shape138))))
          (joinRows (mid := 146)
            (joinRows (mid := 142)
              (joinRows (mid := 140)
                (joinRows (mid := 139) (row shape139) (row shape140))
                (joinRows (mid := 141) (row shape141) (row shape142)))
              (joinRows (mid := 144)
                (joinRows (mid := 143) (row shape143) (row shape144))
                (joinRows (mid := 145) (row shape145) (row shape146))))
            (joinRows (mid := 150)
              (joinRows (mid := 148)
                (joinRows (mid := 147) (row shape147) (row shape148))
                (joinRows (mid := 149) (row shape149) (row shape150)))
              (joinRows (mid := 152) (joinRows (mid := 151) (row shape151) (row shape152)) (row shape153)))))
        (joinRows (mid := 168)
          (joinRows (mid := 161)
            (joinRows (mid := 157)
              (joinRows (mid := 155)
                (joinRows (mid := 154) (row shape154) (row shape155))
                (joinRows (mid := 156) (row shape156) (row shape157)))
              (joinRows (mid := 159)
                (joinRows (mid := 158) (row shape158) (row shape159))
                (joinRows (mid := 160) (row shape160) (row shape161))))
            (joinRows (mid := 165)
              (joinRows (mid := 163)
                (joinRows (mid := 162) (row shape162) (row shape163))
                (joinRows (mid := 164) (row shape164) (row shape165)))
              (joinRows (mid := 167) (joinRows (mid := 166) (row shape166) (row shape167)) (row shape168))))
          (joinRows (mid := 175)
            (joinRows (mid := 172)
              (joinRows (mid := 170)
                (joinRows (mid := 169) (row shape169) (row shape170))
                (joinRows (mid := 171) (row shape171) (row shape172)))
              (joinRows (mid := 174) (joinRows (mid := 173) (row shape173) (row shape174)) (row shape175)))
            (joinRows (mid := 179)
              (joinRows (mid := 177)
                (joinRows (mid := 176) (row shape176) (row shape177))
                (joinRows (mid := 178) (row shape178) (row shape179)))
              (joinRows (mid := 181) (joinRows (mid := 180) (row shape180) (row shape181)) (row shape182)))))))
    (joinRows (mid := 241)
      (joinRows (mid := 212)
        (joinRows (mid := 197)
          (joinRows (mid := 190)
            (joinRows (mid := 186)
              (joinRows (mid := 184)
                (joinRows (mid := 183) (row shape183) (row shape184))
                (joinRows (mid := 185) (row shape185) (row shape186)))
              (joinRows (mid := 188)
                (joinRows (mid := 187) (row shape187) (row shape188))
                (joinRows (mid := 189) (row shape189) (row shape190))))
            (joinRows (mid := 194)
              (joinRows (mid := 192)
                (joinRows (mid := 191) (row shape191) (row shape192))
                (joinRows (mid := 193) (row shape193) (row shape194)))
              (joinRows (mid := 196) (joinRows (mid := 195) (row shape195) (row shape196)) (row shape197))))
          (joinRows (mid := 205)
            (joinRows (mid := 201)
              (joinRows (mid := 199)
                (joinRows (mid := 198) (row shape198) (row shape199))
                (joinRows (mid := 200) (row shape200) (row shape201)))
              (joinRows (mid := 203)
                (joinRows (mid := 202) (row shape202) (row shape203))
                (joinRows (mid := 204) (row shape204) (row shape205))))
            (joinRows (mid := 209)
              (joinRows (mid := 207)
                (joinRows (mid := 206) (row shape206) (row shape207))
                (joinRows (mid := 208) (row shape208) (row shape209)))
              (joinRows (mid := 211) (joinRows (mid := 210) (row shape210) (row shape211)) (row shape212)))))
        (joinRows (mid := 227)
          (joinRows (mid := 220)
            (joinRows (mid := 216)
              (joinRows (mid := 214)
                (joinRows (mid := 213) (row shape213) (row shape214))
                (joinRows (mid := 215) (row shape215) (row shape216)))
              (joinRows (mid := 218)
                (joinRows (mid := 217) (row shape217) (row shape218))
                (joinRows (mid := 219) (row shape219) (row shape220))))
            (joinRows (mid := 224)
              (joinRows (mid := 222)
                (joinRows (mid := 221) (row shape221) (row shape222))
                (joinRows (mid := 223) (row shape223) (row shape224)))
              (joinRows (mid := 226) (joinRows (mid := 225) (row shape225) (row shape226)) (row shape227))))
          (joinRows (mid := 234)
            (joinRows (mid := 231)
              (joinRows (mid := 229)
                (joinRows (mid := 228) (row shape228) (row shape229))
                (joinRows (mid := 230) (row shape230) (row shape231)))
              (joinRows (mid := 233) (joinRows (mid := 232) (row shape232) (row shape233)) (row shape234)))
            (joinRows (mid := 238)
              (joinRows (mid := 236)
                (joinRows (mid := 235) (row shape235) (row shape236))
                (joinRows (mid := 237) (row shape237) (row shape238)))
              (joinRows (mid := 240) (joinRows (mid := 239) (row shape239) (row shape240)) (row shape241))))))
      (joinRows (mid := 271)
        (joinRows (mid := 256)
          (joinRows (mid := 249)
            (joinRows (mid := 245)
              (joinRows (mid := 243)
                (joinRows (mid := 242) (row shape242) (row shape243))
                (joinRows (mid := 244) (row shape244) (row shape245)))
              (joinRows (mid := 247)
                (joinRows (mid := 246) (row shape246) (row shape247))
                (joinRows (mid := 248) (row shape248) (row shape249))))
            (joinRows (mid := 253)
              (joinRows (mid := 251)
                (joinRows (mid := 250) (row shape250) (row shape251))
                (joinRows (mid := 252) (row shape252) (row shape253)))
              (joinRows (mid := 255) (joinRows (mid := 254) (row shape254) (row shape255)) (row shape256))))
          (joinRows (mid := 264)
            (joinRows (mid := 260)
              (joinRows (mid := 258)
                (joinRows (mid := 257) (row shape257) (row shape258))
                (joinRows (mid := 259) (row shape259) (row shape260)))
              (joinRows (mid := 262)
                (joinRows (mid := 261) (row shape261) (row shape262))
                (joinRows (mid := 263) (row shape263) (row shape264))))
            (joinRows (mid := 268)
              (joinRows (mid := 266)
                (joinRows (mid := 265) (row shape265) (row shape266))
                (joinRows (mid := 267) (row shape267) (row shape268)))
              (joinRows (mid := 270) (joinRows (mid := 269) (row shape269) (row shape270)) (row shape271)))))
        (joinRows (mid := 286)
          (joinRows (mid := 279)
            (joinRows (mid := 275)
              (joinRows (mid := 273)
                (joinRows (mid := 272) (row shape272) (row shape273))
                (joinRows (mid := 274) (row shape274) (row shape275)))
              (joinRows (mid := 277)
                (joinRows (mid := 276) (row shape276) (row shape277))
                (joinRows (mid := 278) (row shape278) (row shape279))))
            (joinRows (mid := 283)
              (joinRows (mid := 281)
                (joinRows (mid := 280) (row shape280) (row shape281))
                (joinRows (mid := 282) (row shape282) (row shape283)))
              (joinRows (mid := 285) (joinRows (mid := 284) (row shape284) (row shape285)) (row shape286))))
          (joinRows (mid := 293)
            (joinRows (mid := 290)
              (joinRows (mid := 288)
                (joinRows (mid := 287) (row shape287) (row shape288))
                (joinRows (mid := 289) (row shape289) (row shape290)))
              (joinRows (mid := 292) (joinRows (mid := 291) (row shape291) (row shape292)) (row shape293)))
            (joinRows (mid := 297)
              (joinRows (mid := 295)
                (joinRows (mid := 294) (row shape294) (row shape295))
                (joinRows (mid := 296) (row shape296) (row shape297)))
              (joinRows (mid := 299) (joinRows (mid := 298) (row shape298) (row shape299)) (row shape300)))))))


end Profile39824

namespace Profile39824
open OMA.S_oeis_a039824

theorem no_tie {n k : ℕ} (hu : n ≤ 300) (hl : 65 ≤ n)
    (hk : k+1 < n^2-(n^2-n+4)/2) : (P n).coeff k ≠ (P n).coeff (k+1) := by
  obtain ⟨m, h⟩ := profiles65 n hl hu
  have big : n+6 ≤ n^2 := by nlinarith
  have hx := h.2 k (by omega)
  rcases lt_or_ge k m with he|he
  · exact (hx.1 he).ne
  · exact (hx.2 he).ne'

theorem propagate {n k : ℕ} (hu : n ≤ 300) (hl : 65 ≤ n)
    (hk : k+2 < n^2-(n^2-n+4)/2)
    (hd : (P n).coeff (k+1) ≤ (P n).coeff k) :
    (P n).coeff (k+2) < (P n).coeff (k+1) := by
  obtain ⟨m, h⟩ := profiles65 n hl hu
  have big : n+6 ≤ n^2 := by nlinarith
  have hge : m ≤ k := le_of_not_gt fun hh => (not_lt.mpr hd) ((h.2 k (by omega)).1 hh)
  exact (h.2 (k+1) (by omega)).2 (by omega)

end Profile39824

theorem OMA.solution : OMA.R_oeis_a039824_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k hu hl _ hk h
  exact (Profile39824.no_tie hu hl hk h).elim
