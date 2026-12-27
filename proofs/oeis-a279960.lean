import OMAStatements.S_oeis_a279960

namespace OMA.S_oeis_a279960

/-! ## A finite certificate: stages `0..5` on the window `[-5, 5]²` -/

/-- The background (the state of every cell far from the origin). -/
def bg : ℕ → Bool
  | 0 => false
  | t + 1 => rule (bg t) (cond (bg t) 4 0)

lemma countP_const (p : ℤ × ℤ) (f : ℤ × ℤ → Bool) (b : Bool) (h : ∀ q ∈ nbrs p, f q = b) :
    (nbrs p).countP f = cond b 4 0 := by
  have h1 := h (p.1 + 1, p.2) (by simp [nbrs])
  have h2 := h (p.1 - 1, p.2) (by simp [nbrs])
  have h3 := h (p.1, p.2 + 1) (by simp [nbrs])
  have h4 := h (p.1, p.2 - 1) (by simp [nbrs])
  cases b <;> simp [nbrs, h1, h2, h3, h4]

/-- `p` lies outside the light cone of the origin at time `t`: `t < |x| + |y|`. -/
def far (t : ℕ) (p : ℤ × ℤ) : Prop :=
  (t : ℤ) < p.1 + p.2 ∨ (t : ℤ) < p.1 - p.2 ∨ (t : ℤ) < -p.1 + p.2 ∨ (t : ℤ) < -p.1 - p.2

lemma light_cone (t : ℕ) : ∀ p, far t p → state t p = bg t := by
  induction t with
  | zero =>
    intro p hp
    simp only [state, bg, decide_eq_false_iff_not]
    rintro rfl
    simp [far] at hp
  | succ t ih =>
    intro p hp
    have hp' : far t p := by unfold far at *; push_cast at hp; omega
    show rule (state t p) _ = rule (bg t) _
    rw [ih p hp', countP_const p _ (bg t) (fun q hq => ih q ?_)]
    simp only [nbrs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    unfold far at *
    push_cast at hp
    rcases hq with rfl | rfl | rfl | rfl <;> simp only <;> omega

def W : ℕ := 5

/-- A stage: the background bit and the rows `y = -W..W` as bitsets (bit `x + W` of row
`y + W` is the cell `(x, y)`). -/
def decode (s : Bool × List ℕ) (p : ℤ × ℤ) : Bool :=
  if -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W then
    (s.2.getD (p.2 + W).toNat 0).testBit (p.1 + W).toNat
  else s.1

def cell (i j : ℕ) : ℤ × ℤ := ((i : ℤ) - W, (j : ℤ) - W)

/-- One step, checked on every window cell, and the background update. -/
def stepOK (s s' : Bool × List ℕ) : Bool :=
  (s'.1 == rule s.1 (cond s.1 4 0)) &&
  (List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode s' (cell i j) == rule (decode s (cell i j)) ((nbrs (cell i j)).countP (decode s))

def initOK (s : Bool × List ℕ) : Bool :=
  (s.1 == false) && (List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode s (cell i j) == decide (cell i j = (0, 0))

lemma in_window (p : ℤ × ℤ) (h : -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W) :
    ∃ i < 2 * W + 1, ∃ j < 2 * W + 1, p = cell i j := by
  obtain ⟨x, y⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(x + W).toNat, by omega, (y + W).toNat, by omega, ?_⟩
  simp only [cell, Prod.mk.injEq]
  constructor <;> omega

lemma init_ok (s : Bool × List ℕ) (h : initOK s = true) : ∀ p, state 0 p = decode s p := by
  simp only [initOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hbg, hcells⟩ := h
  intro p
  by_cases hw : -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W
  · obtain ⟨i, hi, j, hj, rfl⟩ := in_window p hw
    rw [hcells i hi j hj]
    rfl
  · unfold decode
    rw [if_neg hw, hbg]
    show decide (p = (0, 0)) = false
    simp only [decide_eq_false_iff_not]
    rintro rfl
    exact hw ⟨by simp, by simp, by simp, by simp⟩

lemma step_ok (t : ℕ) (s s' : Bool × List ℕ) (ht : t + 1 ≤ W) (hs : ∀ p, state t p = decode s p)
    (hb : s.1 = bg t) (hok : stepOK s s' = true) : ∀ p, state (t + 1) p = decode s' p := by
  simp only [stepOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨hbg, hcells⟩ := hok
  intro p
  by_cases hw : -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W
  · obtain ⟨i, hi, j, hj, rfl⟩ := in_window p hw
    rw [hcells i hi j hj]
    show rule (state t (cell i j)) ((nbrs (cell i j)).countP (fun q => state t q)) = _
    rw [hs, show (fun q => state t q) = decode s from funext hs]
  · have hfar : far (t + 1) p := by unfold far; push_cast; omega
    rw [light_cone (t + 1) p hfar]
    unfold decode
    rw [if_neg hw, hbg, hb]
    rfl

/-- The stages `0..5`, computed outside Lean and checked cell by cell below. -/
def stages : List (Bool × List ℕ) :=
  [(false, [0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0]),
    (true, [2047, 2047, 2047, 2047, 2047, 2015, 2047, 2047, 2047, 2047, 2047]),
    (false, [0, 0, 0, 0, 32, 80, 32, 0, 0, 0, 0]),
    (true, [2047, 2047, 2047, 2047, 2015, 1935, 2015, 2047, 2047, 2047, 2047]),
    (false, [0, 0, 0, 32, 32, 248, 32, 32, 0, 0, 0]),
    (true, [2047, 2047, 2047, 2047, 2015, 1935, 2015, 2047, 2047, 2047, 2047])]

/-! ## The periodic regime: the window border shows the background -/

def borderOK (s : Bool × List ℕ) : Bool :=
  (List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    !(i == 0 || i == 2 * W || j == 0 || j == 2 * W) || (decode s (cell i j) == s.1)

lemma border_nbr (p q : ℤ × ℤ) (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W))
    (hq : q ∈ nbrs p) (hw : -(W : ℤ) ≤ q.1 ∧ q.1 ≤ W ∧ -(W : ℤ) ≤ q.2 ∧ q.2 ≤ W) :
    ∃ i < 2 * W + 1, ∃ j < 2 * W + 1, q = cell i j ∧ (i = 0 ∨ i = 2 * W ∨ j = 0 ∨ j = 2 * W) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := in_window q hw
  refine ⟨i, hi, j, hj, rfl, ?_⟩
  obtain ⟨x, y⟩ := p
  simp only [nbrs, cell, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hq hp
  omega

lemma step_border (t : ℕ) (s s' : Bool × List ℕ) (hs : ∀ p, state t p = decode s p)
    (hbd : borderOK s = true) (hok : stepOK s s' = true) : ∀ p, state (t + 1) p = decode s' p := by
  simp only [stepOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨hbg, hcells⟩ := hok
  intro p
  by_cases hw : -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W
  · obtain ⟨i, hi, j, hj, rfl⟩ := in_window p hw
    rw [hcells i hi j hj]
    show rule (state t (cell i j)) ((nbrs (cell i j)).countP (fun q => state t q)) = _
    rw [hs, show (fun q => state t q) = decode s from funext hs]
  · have hp : decode s p = s.1 := by unfold decode; rw [if_neg hw]
    have hn : ∀ q ∈ nbrs p, decode s q = s.1 := by
      intro q hq
      by_cases hqw : -(W : ℤ) ≤ q.1 ∧ q.1 ≤ W ∧ -(W : ℤ) ≤ q.2 ∧ q.2 ≤ W
      · obtain ⟨i, hi, j, hj, rfl, hb⟩ := border_nbr p q hw hq hqw
        have := (List.all_eq_true.mp ((List.all_eq_true.mp hbd) i (List.mem_range.mpr hi)))
          j (List.mem_range.mpr hj)
        rcases hb with rfl | rfl | rfl | rfl <;> simpa using this
      · unfold decode; rw [if_neg hqw]
    show rule (state t p) ((nbrs p).countP (fun q => state t q)) = decode s' p
    rw [hs, show (fun q => state t q) = decode s from funext hs, hp, countP_const p _ s.1 hn]
    unfold decode
    rw [if_neg hw, hbg]

lemma stages_ok : initOK (stages.getD 0 default) = true ∧
    (∀ t < 5, stepOK (stages.getD t default) (stages.getD (t + 1) default) = true) ∧
    (∀ r < 2, borderOK (stages.getD (3 + r) default) = true) ∧
    stages.getD 5 default = stages.getD 3 default := by
  decide +kernel

lemma certified (t : ℕ) (ht : t ≤ 5) :
    (stages.getD t default).1 = bg t ∧ ∀ p, state t p = decode (stages.getD t default) p := by
  induction t with
  | zero =>
    have h := stages_ok.1
    refine ⟨?_, init_ok _ h⟩
    simp only [initOK, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  | succ t ih =>
    obtain ⟨hb, hs⟩ := ih (by omega)
    have hok := stages_ok.2.1 t (by omega)
    refine ⟨?_, step_ok t _ _ (by unfold W; omega) hs hb hok⟩
    simp only [stepOK, Bool.and_eq_true, beq_iff_eq] at hok
    rw [hok.1, hb]
    rfl

lemma periodic_all (m : ℕ) :
    ∀ p, state (3 + m) p = decode (stages.getD (3 + m % 2) default) p := by
  induction m with
  | zero => simpa using (certified 3 (by norm_num)).2
  | succ m ih =>
    have hr : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hb := stages_ok.2.2.1 (m % 2) hr
    have hok := stages_ok.2.1 (3 + m % 2) (by omega)
    rcases (by omega : m % 2 + 1 < 2 ∨ m % 2 + 1 = 2) with h | h
    · rw [show (m + 1) % 2 = m % 2 + 1 by omega]
      exact step_border (3 + m) _ _ ih hb hok
    · rw [show (m + 1) % 2 = 0 by omega, Nat.add_zero, ← stages_ok.2.2.2]
      rw [show 5 = 3 + m % 2 + 1 by omega]
      exact step_border (3 + m) _ _ ih hb hok

/-- The stage shown at time `t`. -/
def stageOf (t : ℕ) : Bool × List ℕ :=
  if t < 3 then stages.getD t default else stages.getD (3 + (t - 3) % 2) default

def sim (t : ℕ) : ℤ × ℤ → Bool := decode (stageOf t)

lemma state_eq (t : ℕ) : state t = sim t := by
  funext p
  unfold sim stageOf
  split_ifs with h
  · exact (certified t (by omega)).2 p
  · obtain ⟨m, rfl⟩ : ∃ m, t = 3 + m := ⟨t - 3, by omega⟩
    rw [periodic_all m p, Nat.add_sub_cancel_left]

lemma period (t : ℕ) (ht : 3 ≤ t) : state (t + 2) = state t := by
  rw [state_eq, state_eq]
  unfold sim stageOf
  rw [if_neg (by omega), if_neg (by omega), show (t + 2 - 3) % 2 = (t - 3) % 2 by omega]

/-- The background bit shown at time `t ≥ 3`. -/
def bgOf (t : ℕ) : Bool := (stages.getD (3 + (t - 3) % 2) default).1

lemma outside (t : ℕ) (ht : 3 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [state_eq]
  unfold sim stageOf decode bgOf
  rw [if_neg hp, if_neg (show ¬ (t < 3) by omega)]

def aSim (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if sim n ((k : ℤ), 0) then 10 ^ (n - k) else 0

lemma a_eq (n : ℕ) : a n = aSim n := by
  unfold a aSim
  rw [state_eq n]

lemma vals : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 10 ∧ a 3 = 11 ∧ a 4 = 11100 ∧ a 5 = 1111 ∧ a 6 = 1110000 ∧ a 7 = 111111 ∧ a 8 = 111000000 := by
  simp only [a_eq]
  decide +kernel


lemma rel (n : ℕ) (hn : 5 ≤ n) :
    a (n + 2) = 10 ^ 2 * a n + (if bgOf n then ∑ j ∈ Finset.range 2, 10 ^ (2 - 1 - j) else 0) := by
  unfold a
  rw [show n + 2 + 1 = (n + 1) + 2 by ring, Finset.sum_range_add, period n (by omega),
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < n + 1 := Finset.mem_range.mp hd
    split_ifs
    · rw [← pow_add]; congr 1; omega
    · simp
  · have h : ∀ j ∈ Finset.range 2,
        (if state n (((n + 1 + j : ℕ) : ℤ), 0) then 10 ^ (n + 2 - (n + 1 + j)) else 0) =
        if bgOf n then 10 ^ (2 - 1 - j) else 0 := by
      intro j _
      rw [outside n (by omega) _ (by unfold W; push_cast; omega),
        show n + 2 - (n + 1 + j) = 2 - 1 - j by omega]
    rw [Finset.sum_congr rfl h]
    cases bgOf n <;> simp

lemma cf0 (m : ℕ) : ((10 : ℚ) - 1) * (a (6 + 2 * m) : ℚ) + 0 = (9990000 : ℚ) * (10 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (6 + 2 * m) = false := by
    intro m
    unfold bgOf
    rw [show (6 + 2 * m - 3) % 2 = 1 by omega]
    rfl
  induction m with
  | zero =>
    norm_num [vals]
  | succ m ih =>
    rw [show 6 + 2 * (m + 1) = (6 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_neg (by decide)]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination (10 : ℚ) ^ 2 * ih

lemma cfn0 (n : ℕ) (h1 : 5 ≤ n) (h2 : n % 2 = 0) : (10 : ℚ) ^ 6 * (((10 : ℚ) - 1) * (a n : ℚ) + 0) = (9990000 : ℚ) * (10 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 6 + 2 * m := ⟨(n - 6) / 2, by omega⟩
  have h := cf0 m
  rw [pow_add]
  linear_combination (10 : ℚ) ^ 6 * h

lemma cf1 (m : ℕ) : ((10 : ℚ) - 1) * (a (5 + 2 * m) : ℚ) + 1 = (10000 : ℚ) * (10 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (5 + 2 * m) = true := by
    intro m
    unfold bgOf
    rw [show (5 + 2 * m - 3) % 2 = 0 by omega]
    rfl
  induction m with
  | zero =>
    norm_num [vals]
  | succ m ih =>
    rw [show 5 + 2 * (m + 1) = (5 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub]
    linear_combination (10 : ℚ) ^ 2 * ih

lemma cfn1 (n : ℕ) (h1 : 5 ≤ n) (h2 : n % 2 = 1) : (10 : ℚ) ^ 5 * (((10 : ℚ) - 1) * (a n : ℚ) + 1) = (10000 : ℚ) * (10 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 2 * m := ⟨(n - 5) / 2, by omega⟩
  have h := cf1 m
  rw [pow_add]
  linear_combination (10 : ℚ) ^ 5 * h

/-- a(n) = (989*(-10)^n + 1009*10^n)/1800 for n>2 and even -/
theorem closed0 (n : ℕ) (hn : 3 ≤ n) (hp : n % 2 = 0) : (a n : ℚ) = ((((989 : ℚ) * ((-(10 : ℚ)) ^ n)) + ((1009 : ℚ) * ((10 : ℚ) ^ n))) / (1800 : ℚ)) := by
  rcases Nat.lt_or_ge n 5 with hlt | hge
  · interval_cases n <;> norm_num [vals] at *
  · rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · obtain ⟨q, rfl⟩ : ∃ q, n = 6 + 2 * q := ⟨(n - 6) / 2, by omega⟩
      have c0 := cfn0 (6 + 2 * q) (by omega) (by omega)
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, neg_pow (10 : ℚ)] at c0 ⊢
      linear_combination (1 / ((10 : ℚ) ^ 6 * ((10 : ℚ) - 1))) * c0
    · omega

/-- a(n) = (989*(-10)^n + 1009*10^n - 200)/1800 for n>2 and odd -/
theorem closed1 (n : ℕ) (hn : 3 ≤ n) (hp : n % 2 = 1) : (a n : ℚ) = (((((989 : ℚ) * ((-(10 : ℚ)) ^ n)) + ((1009 : ℚ) * ((10 : ℚ) ^ n))) - (200 : ℚ)) / (1800 : ℚ)) := by
  rcases Nat.lt_or_ge n 5 with hlt | hge
  · interval_cases n <;> norm_num [vals] at *
  · rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · omega
    · obtain ⟨q, rfl⟩ : ∃ q, n = 5 + 2 * q := ⟨(n - 5) / 2, by omega⟩
      have c0 := cfn1 (5 + 2 * q) (by omega) (by omega)
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, neg_pow (10 : ℚ)] at c0 ⊢
      linear_combination (1 / ((10 : ℚ) ^ 5 * ((10 : ℚ) - 1))) * c0

/-- a(n) = 101*a(n-2) - 100*a(n-4) for n>6 -/
theorem recurrence2 (n : ℕ) (hn : 7 ≤ n) : (a n : ℤ) = (((101 : ℤ) * (a (n - 2) : ℤ)) - ((100 : ℤ) * (a (n - 4) : ℤ))) := by
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> norm_num [vals]
  · obtain ⟨m,rfl⟩ : ∃ m, n = m + 4 := ⟨n-4,by omega⟩
    qify
    simp only [Nat.add_sub_cancel,Nat.reduceSubDiff]
    rcases Nat.mod_two_eq_zero_or_one m with hpar | hpar
    · have h0 := cfn0 m (by omega) (by omega)
      have h2 := cfn0 (m+2) (by omega) (by omega)
      have h4 := cfn0 (m+4) (by omega) (by omega)
      simp only [pow_add] at h0 h2 h4
      linarith only [h0,h2,h4]
    · have h0 := cfn1 m (by omega) (by omega)
      have h2 := cfn1 (m+2) (by omega) (by omega)
      have h4 := cfn1 (m+4) (by omega) (by omega)
      simp only [pow_add] at h0 h2 h4
      linarith only [h0,h2,h4]

open PowerSeries in
/-- G.f.: (1 + x - 91*x^2 - 90*x^3 + 10190*x^4 + 100*x^5 - 10100*x^6) / ((1 - x)*(1 + x)*(1 - 10*x)*(1 + 10*x)) -/
theorem gf3 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1 + X - 91*X ^ 2 - 90*X ^ 3 + 10190*X ^ 4 + 100*X ^ 5 - 10100*X ^ 6)) * (((1 - X)*(1 + X)*(1 - 10*X)*(1 + 10*X)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show ((((1 - X)*(1 + X)*(1 - 10*X)*(1 + 10*X))) : ℚ⟦X⟧) = 1-101*X^2+100*X^4 by ring]
  ext (_|_|_|_|_|_|_|m) <;>
    simp [vals,mul_add,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_one,coeff_X,← map_ofNat C] <;> norm_num
  have hr := recurrence2 (m+7) (by omega)
  qify at hr
  simp [Nat.add_assoc] at hr ⊢
  linarith only [hr]


end OMA.S_oeis_a279960

open OMA.S_oeis_a279960 in
theorem OMA.solution : type_of% @OMA.S_oeis_a279960.main := by
  exact ⟨fun n hn hp => (closed0 n (by omega) (Nat.even_iff.mp hp)).trans (by ring),
    fun n hn hp => (closed1 n (by omega) (Nat.odd_iff.mp hp)).trans (by ring),
    fun n hn => (recurrence2 n (by omega)).trans (by ring),
    gf3⟩
