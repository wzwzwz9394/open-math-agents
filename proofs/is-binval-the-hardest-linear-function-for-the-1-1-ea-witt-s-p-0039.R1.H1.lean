-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/mo-161481.lean#L432-L474 (via LTS Wiki)
import OMAReductions.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1

-- Credit: @longvvy

namespace OMA.SmallCube

open OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039 (mutProb law tail linear binVal)

/- Work backwards from the indicator of survival. This lets us compare the
   two walks pointwise, before averaging over the uniform starting point. -/
noncomputable section

abbrev Cube (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def step (f : Cube n → ℝ) (p : ℝ) (v : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ y, mutProb p x y * (if f x ≤ f y then v y else v x)

def surv (f : Cube n → ℝ) (p : ℝ) : ℕ → Cube n → ℝ
  | 0 => fun x => if x = (fun _ => true) then 0 else 1
  | t + 1 => step f p (surv f p t)

lemma dual (f : Cube n → ℝ) (p : ℝ) (s : ℕ) (v : Cube n → ℝ) :
    ∑ z, law f p (s + 1) z * v z = ∑ x, law f p s x * step f p v x := by
  simp only [law, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [step, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : f x ≤ f y <;> simp [h, mul_ite, ite_mul, mul_assoc]

lemma tail_eq (f : Cube n → ℝ) (p : ℝ) (t : ℕ) :
    tail f p t = ∑ x, (1 / 2 ^ n) * surv f p t x := by
  suffices ∀ s, tail f p (s + t) = ∑ x, law f p s x * surv f p t x by
    simpa only [zero_add, law] using this 0
  induction t with
  | zero =>
    intro s
    simp [tail, Finset.sum_filter, surv, mul_ite]
  | succ t ih =>
    intro s
    rw [show s + (t + 1) = s + 1 + t by omega, ih, dual, surv]

lemma tail_le {f g : Cube n → ℝ} {p : ℝ} {t : ℕ}
    (h : ∀ x, surv f p t x ≤ surv g p t x) : tail f p t ≤ tail g p t := by
  rw [tail_eq, tail_eq]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (by positivity)

lemma tail_perm (w : Fin n → ℝ) (p : ℝ) (t : ℕ) (e : Equiv.Perm (Fin n)) :
    tail (linear (w ∘ e)) p t = tail (linear w) p t := by
  let E : Equiv.Perm (Cube n) := e.arrowCongr (Equiv.refl Bool)
  have score (x : Cube n) : linear w (E x) = linear (w ∘ e) x := by
    unfold linear
    rw [← Equiv.sum_comp e]
    simp [E]
  have prob (x y : Cube n) : mutProb p (E x) (E y) = mutProb p x y := by
    unfold mutProb
    rw [← Equiv.prod_comp e]
    simp [E]
  have aux (k : ℕ) (x : Cube n) :
      surv (linear (w ∘ e)) p k x = surv (linear w) p k (E x) := by
    induction k generalizing x with
    | zero =>
      have h : E x = (fun _ => true) ↔ x = (fun _ => true) :=
        E.injective.eq_iff (a := x) (b := fun _ => true)
      simp only [surv, h]
    | succ k ih =>
      simp only [surv, step]
      refine Fintype.sum_equiv E _ _ fun y => ?_
      rw [prob, score, score, ih, ih]
  rw [tail_eq, tail_eq]
  exact Fintype.sum_equiv E _ _ fun x => by rw [aux]

lemma step_mono (f : Cube n → ℝ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {u v : Cube n → ℝ} (h : ∀ x, u x ≤ v x) (x : Cube n) :
    step f p u x ≤ step f p v x := by
  apply Finset.sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left
  · split <;> apply h
  · exact Finset.prod_nonneg fun i _ => by split <;> first | exact hp | exact sub_nonneg.mpr hp'

/-- Positive weights make the all-true point the unique maximizer. -/
lemma below {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {x : Cube n}
    (hx : x ≠ fun _ => true) : linear w x < linear w (fun _ => true) := by
  simp only [linear, if_true]
  apply Finset.sum_lt_sum
  · intro i _
    split
    · exact le_rfl
    · exact (hw i).le
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, Finset.mem_univ _, by simpa [hi] using hw i⟩

/-- In dimensions one and two, the probability of missing the optimum
    is constant over all nonoptimal parents. -/
lemma constant_miss {p c : ℝ}
    (miss : ∀ x : Cube n, x ≠ (fun _ => true) →
      ∑ y, mutProb p x y * (if y = (fun _ => true) then 0 else 1) = c)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (t : ℕ) (x : Cube n) :
    surv (linear w) p t x = (if x = (fun _ => true) then 0 else 1) * c ^ t := by
  induction t generalizing x with
  | zero => simp [surv]
  | succ t ih =>
    rw [surv, step]
    by_cases hx : x = (fun _ => true)
    · rw [if_pos hx, zero_mul]
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y = (fun _ => true)
      · simp [ih, hx, hy]
      · simp [hx, not_le.mpr (below hw hy), ih]
    · rw [if_neg hx, one_mul, pow_succ']
      nth_rw 1 [← miss x hx]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y = (fun _ => true)
      · simp [hy, (below hw hx).le, ih]
      · simp [ih, hx, hy]

lemma tiny (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (t : ℕ) (h : n = 1 ∨ n = 2) :
    tail (linear w) (1 / n) t ≤ tail (binVal (n := n)) (1 / n) t := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x : Cube n, x ≠ (fun _ => true) →
      ∑ y, mutProb (1 / n) x y * (if y = (fun _ => true) then 0 else 1) = c := by
    rcases h with rfl | rfl
    · refine ⟨0, fun x hx => Finset.sum_eq_zero fun y _ => ?_⟩
      by_cases hy : y = (fun _ => true)
      · simp [hy]
      · have eq : ∀ u v : Cube 1, u ≠ (fun _ => true) → v ≠ (fun _ => true) → u = v := by
          decide
        simp [eq x y hx hy, mutProb]
    · refine ⟨∑ y : Cube 2, (1 / 4 : ℝ) * (if y = (fun _ => true) then 0 else 1),
        fun x _ => Finset.sum_congr rfl fun y _ => ?_⟩
      have hm : mutProb (1 / (↑(2 : ℕ) : ℝ)) x y = 1 / 4 := by
        norm_num [mutProb, Fin.prod_univ_two, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      rw [hm]
  apply tail_le
  intro x
  unfold binVal
  rw [constant_miss hc w hw, constant_miss hc _ (fun i => by positivity)]

/- The three coordinates are listed in order of increasing weight.
   The two low bits play symmetric roles in the survival probabilities. -/

abbrev pt (i j k : Bool) : Cube 3 := ![i, j, k]

lemma points (x : Cube 3) : ∃ i j k, x = pt i j k := by
  exact ⟨x 0, x 1, x 2, by funext l; fin_cases l <;> rfl⟩

lemma sum_cube (g : Cube 3 → ℝ) :
    ∑ x, g x =
      ((g (pt true true true) + g (pt true true false)) +
       (g (pt true false true) + g (pt true false false))) +
      ((g (pt false true true) + g (pt false true false)) +
       (g (pt false false true) + g (pt false false false))) := by
  let e : Bool × Bool × Bool ≃ Cube 3 :=
    { toFun := fun x => pt x.1 x.2.1 x.2.2
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := fun _ => rfl
      right_inv := fun _ => by funext l; fin_cases l <;> rfl }
  rw [← Equiv.sum_comp e g]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- In mask order 0 through 7 the entries are [a, s, s, d, h, q, q, 0].
    The least significant bit is coordinate 0. -/
def profile (a s d h q : ℝ) (x : Cube 3) : ℝ :=
  if x 2 then
    if x 0 then (if x 1 then 0 else q) else (if x 1 then q else h)
  else
    if x 0 then (if x 1 then d else s) else (if x 1 then s else a)

lemma start (f : Cube 3 → ℝ) : surv f (1/3) 0 = profile 1 1 1 1 1 := by
  funext x
  obtain ⟨i, j, k, rfl⟩ := points x
  rw [surv]
  have eq : pt i j k = (fun _ => true) ↔ i = true ∧ j = true ∧ k = true := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨rfl, rfl, rfl⟩
      funext l
      fin_cases l <;> rfl
  simp only [eq]
  cases i <;> cases j <;> cases k <;> simp [profile, pt]

lemma coord0 (i j k : Bool) : pt i j k 0 = i := rfl
lemma coord1 (i j k : Bool) : pt i j k 1 = j := rfl
lemma coord2 (i j k : Bool) : pt i j k 2 = k := rfl

/- The eight rows of the backward transition, with common denominator 27.
    If the upper weights tie we use this formula only on profiles which
    depend just on the number of ones. -/
set_option maxHeartbeats 3000000 in
lemma update {w : Fin 3 → ℝ} (ha : 0 < w 0) (hab : w 0 ≤ w 1) (hbc : w 1 ≤ w 2)
    (a s d h q : ℝ) (tie : w 1 = w 2 → s = h ∧ d = q) :
    step (linear w) (1 / 3) (profile a s d h q) =
      profile ((8*a + 8*s + 2*d + 4*h + 4*q) / 27)
        ((14*s + 4*d + 2*h + 5*q) / 27)
        ((18*d + (if w 0 + w 1 ≤ w 2 then h else d) + 4*q) / 27)
        ((16*h + (if w 2 ≤ w 0 + w 1 then d else h) + 8*q) / 27)
        (23*q / 27) := by
  funext x
  obtain ⟨i, j, k, rfl⟩ := points x
  cases i <;> cases j <;> cases k <;>
    simp only [step, sum_cube, mutProb, Fin.prod_univ_three, linear, Fin.sum_univ_three,
      profile, coord0, coord1, coord2, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      zero_add, add_zero, ite_self] <;>
    grind

/-- The entries d, h, q correspond to masks 3, 4 and 5 (or 6).
    When the largest weight is below the sum of the others, the profile
    depends only on Hamming weight. The bounds hold also at equality. -/
lemma shape {w : Fin 3 → ℝ} (ha : 0 < w 0) (hab : w 0 ≤ w 1) (hbc : w 1 ≤ w 2)
    (t : ℕ) :
    ∃ a s d h q, surv (linear w) (1/3) t = profile a s d h q ∧
      d ≤ h ∧ h ≤ 2*q ∧ 0 ≤ q ∧ (w 2 < w 0 + w 1 → s = h ∧ d = q) := by
  induction t with
  | zero =>
    exact ⟨1, 1, 1, 1, 1, start _, le_rfl, by norm_num, zero_le_one, fun _ => ⟨rfl, rfl⟩⟩
  | succ t ih =>
    obtain ⟨a, s, d, h, q, hv, dh, hq, hq0, flat⟩ := ih
    rw [surv, hv, update ha hab hbc a s d h q (fun he => flat (by linarith))]
    refine ⟨_, _, _, _, _, rfl, ?_⟩
    split_ifs <;> grind

lemma profile_mono {a s d h q d' h' : ℝ} (hd : d ≤ d') (hh : h ≤ h') (x : Cube 3) :
    profile a s d h q x ≤ profile a s d' h' q x := by
  unfold profile
  split_ifs <;> first | exact le_rfl | exact hd | exact hh

/-- On a survival profile, BinVal takes the larger of d and h in both
    exceptional transitions between complementary masks 3 and 4. -/
lemma compare_step {w : Fin 3 → ℝ} (ha : 0 < w 0) (hab : w 0 ≤ w 1) (hbc : w 1 ≤ w 2)
    (t : ℕ) (x : Cube 3) :
    step (linear w) (1/3) (surv (linear w) (1/3) t) x ≤
      step binVal (1/3) (surv (linear w) (1/3) t) x := by
  obtain ⟨a, s, d, h, q, hv, dh, _, _, flat⟩ := shape ha hab hbc t
  let b : Fin 3 → ℝ := fun i => (2 : ℝ) ^ (i : ℕ)
  have hb : b 0 + b 1 < b 2 := by norm_num [b]
  have hb' : b 1 < b 2 := by norm_num [b]
  unfold binVal
  rw [hv, update ha hab hbc a s d h q (fun he => flat (by linarith)),
    update (w := b) (by norm_num [b]) (by norm_num [b]) hb'.le a s d h q
      (fun he => (hb'.ne he).elim), if_pos hb.le, if_neg hb.not_ge]
  apply profile_mono <;> split <;> linarith

lemma sorted {w : Fin 3 → ℝ} (ha : 0 < w 0) (hab : w 0 ≤ w 1) (hbc : w 1 ≤ w 2)
    (t : ℕ) : tail (linear w) (1/3) t ≤ tail (binVal (n := 3)) (1/3) t := by
  apply tail_le
  induction t with
  | zero => intro x; exact le_rfl
  | succ t ih =>
    intro x
    rw [surv, surv]
    exact (compare_step ha hab hbc t x).trans (step_mono binVal (by norm_num) (by norm_num) ih x)

end

end OMA.SmallCube

open OMA.SmallCube in
theorem OMA.solution : OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1.H1 := by
  intro n w t hn hn' hw
  by_cases h : n = 3
  · subst n
    rw [← tail_perm w _ _ (Tuple.sort w), Nat.cast_ofNat]
    have hm := Tuple.monotone_sort w
    exact sorted (w := w ∘ Tuple.sort w) (hw _) (hm (by decide : (0 : Fin 3) ≤ 1))
      (hm (by decide : (1 : Fin 3) ≤ 2)) t
  · exact tiny w hw t (by omega)
