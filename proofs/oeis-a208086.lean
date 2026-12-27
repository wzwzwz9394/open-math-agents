import OMAStatements.S_oeis_a208086

namespace OMA.S_oeis_a208086

open PowerSeries Finset


-- Each adjacent pair of columns has a profile of three edge counts. It must
-- stay constant along the strip, and adjacent entries of the profile differ.
abbrev R := Fin 4 → Fin 2

def profile (r s : R) (i : Fin 3) : ℕ :=
  (if r i.castSucc = s i.castSucc then 1 else 0) +
  (if r i.succ = s i.succ then 1 else 0) +
  (if r i.castSucc = r i.succ then 1 else 0) +
  (if s i.castSucc = s i.succ then 1 else 0)

abbrev ok (r s : R) := ∀ i : Fin 2, profile r s i.castSucc ≠ profile r s i.succ

abbrev Walk {n : ℕ} (x : Fin (n+2) → R) :=
  x 0 0 = 0 ∧ (∀ j : Fin (n+1), ok (x j.castSucc) (x j.succ)) ∧
  ∀ j : Fin n, profile (x j.castSucc.castSucc) (x j.castSucc.succ) =
      profile (x j.succ.castSucc) (x j.succ.succ)

lemma first {n : ℕ} (x : Fin 4 → Fin (n+2) → Fin 2) : RowMajorNew x ↔ x 0 0 = 0 := by
  constructor
  · intro h
    by_contra h0
    obtain ⟨i,j,hij,-⟩ := h 0 0 0 (by omega)
    simp at hij
  · intro h i j u hu
    refine ⟨0,0,?_,by omega⟩
    by_cases b : i = 0
    · subst i
      by_cases c : j = 0
      · subst j; omega
      · exact Or.inr ⟨rfl,Fin.pos_of_ne_zero c⟩
    · exact Or.inl (Fin.pos_of_ne_zero b)

lemma valid {n : ℕ} (x : Fin (n+2) → R) :
    (Cond (fun i j => x j i) ∧ RowMajorNew (fun i j => x j i)) ↔ Walk x := by
  rw [first]
  constructor
  · rintro ⟨⟨h,v⟩,p⟩
    refine ⟨p,fun j i => v i.castSucc.castSucc i.castSucc.succ i.succ.succ
      j.castSucc j.succ rfl rfl rfl,fun j => ?_⟩
    funext i
    exact h i.castSucc i.succ j.castSucc.castSucc j.castSucc.succ j.succ.succ rfl rfl rfl
  · rintro ⟨p,v,h⟩
    refine ⟨⟨?_,?_⟩,p⟩
    · intro i k j l m hi hj hl
      let u : Fin 3 := ⟨i.val,by omega⟩
      let w : Fin n := ⟨j.val,by omega⟩
      rw [show i=u.castSucc from rfl,show k=u.succ from Fin.ext hi,
        show j=w.castSucc.castSucc from rfl,show l=w.castSucc.succ from Fin.ext hj,
        show m=w.succ.succ from Fin.ext (by simp [w];omega)]
      exact congrFun (h w) u
    · intro i k l j m hi hk hj
      let u : Fin 2 := ⟨i.val,by omega⟩
      let w : Fin (n+1) := ⟨j.val,by omega⟩
      rw [show i=u.castSucc.castSucc from rfl,show k=u.castSucc.succ from Fin.ext hi,
        show l=u.succ.succ from Fin.ext (by simp [u];omega),
        show j=w.castSucc from rfl,show m=w.succ from Fin.ext hj]
      exact v w u

-- Keep the final pair as the state when extending a strip.
def count (n : ℕ) (f : R → R → ℕ) :=
  ∑ x : Fin (n+2) → R, if Walk x then f (x (Fin.last n).castSucc) (x (Fin.last (n+1))) else 0

def push (f : R → R → ℕ) (r s : R) :=
  ∑ u, if ok s u ∧ profile r s = profile s u then f s u else 0

theorem start (n : ℕ) : a (n+1) = count n (fun _ _ => 1) := by
  rw [a,card_filter,← (Equiv.piComm (fun _ : Fin (n+2) => fun _ : Fin 4 => Fin 2)).sum_comp]
  refine sum_congr rfl (fun x _ => ?_)
  change (if Cond (fun i j => x j i) ∧ RowMajorNew (fun i j => x j i) then 1 else 0) = _
  simp only [valid]

lemma count_succ (n : ℕ) (f : R → R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.snocEquiv (fun _ : Fin (n+3) => R)).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc]
  have e (u : R) : Walk (Fin.snocEquiv (fun _ : Fin (n+3) => R) (u,x)) ↔
      Walk x ∧ ok (x (Fin.last (n+1))) u ∧
      profile (x (Fin.last n).castSucc) (x (Fin.last (n+1))) = profile (x (Fin.last (n+1))) u := by
    simp only [Walk, Fin.snocEquiv_apply, Fin.forall_fin_succ' (n := n+1),
      Fin.forall_fin_succ' (n := n), Fin.snoc_apply_zero, Fin.snoc_castSucc,
      Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last]
    tauto
  by_cases h : Walk x
  · simp [e,iff_true_intro h,push]
  · simp [e,h]

def tab : ℕ → R → R → ℕ
  | 0 => fun _ _ => 1
  | k+1 => push (tab k)

lemma tally (i n : ℕ) : a (n+i+1) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih => rw [show n+i.succ = n+1+i by omega,ih,count_succ,tab]

set_option maxHeartbeats 3000000 in
lemma rel : ∀ r s, ok r s → tab 4 r s + 3*tab 1 r s = 3*tab 3 r s + tab 0 r s := by
  decide +kernel

lemma a_rec (n : ℕ) : a (n+5) + 3*a (n+2) = 3*a (n+4) + a (n+1) := by
  rw [tally 4,tally 1,tally 3,tally 0]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs with h
  · exact rel _ _ (h.2.1 (Fin.last n))
  · simp

lemma small (i : ℕ) : a (i+1) = count 0 (tab i) := by simpa only [Nat.zero_add] using tally i 0

lemma a_one : a 1 = 24 := (small 0).trans (by decide +kernel)
lemma a_two : a 2 = 56 := (small 1).trans (by decide +kernel)
lemma a_three : a 3 = 134 := (small 2).trans (by decide +kernel)
lemma a_four : a 4 = 344 := (small 3).trans (by decide +kernel)

theorem cf (b : ℕ → ℕ) (h1 : b 1 = 24) (h2 : b 2 = 56) (h3 : b 3 = 134) (h4 : b 4 = 344)
    (hr : ∀ n, b (n + 5) + 3 * b (n + 2) = 3 * b (n + 4) + b (n + 1)) :
    ∀ n : ℕ, 1 ≤ n → (b n : ℝ) =
      2 ^ (1 - (n : ℤ)) * (2 ^ n * (15 + 2 * (-1) ^ n) +
        (9 - 4 * Real.sqrt 5) * (3 - Real.sqrt 5) ^ n +
        (3 + Real.sqrt 5) ^ n * (9 + 4 * Real.sqrt 5)) / 5 := by
  have s2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt 5 with hsdef
  set U : ℕ → ℝ := fun n => (9 - 4 * s) * (3 - s) ^ n + (3 + s) ^ n * (9 + 4 * s) with hU
  have Urec : ∀ n, U (n + 2) = 6 * U (n + 1) - 4 * U n := by
    intro n
    simp only [hU]
    have e1 : (3 - s) ^ 2 = 6 * (3 - s) - 4 := by linear_combination s2
    have e2 : (3 + s) ^ 2 = 6 * (3 + s) - 4 := by linear_combination s2
    rw [show (3 - s) ^ (n + 2) = (3 - s) ^ n * (3 - s) ^ 2 by ring,
      show (3 + s) ^ (n + 2) = (3 + s) ^ n * (3 + s) ^ 2 by ring, e1, e2]
    ring
  have U0 : U 0 = 18 := by simp only [hU]; ring
  have U1 : U 1 = 94 := by simp only [hU]; linear_combination 8 * s2
  have U2 : U 2 = 492 := by
    rw [show U 2 = U (0 + 2) from rfl, Urec, show U (0 + 1) = U 1 from rfl, U1, U0]; norm_num
  have U3 : U 3 = 2576 := by
    rw [show U 3 = U (1 + 2) from rfl, Urec, show U (1 + 1) = U 2 from rfl, U2, U1]; norm_num
  have U4 : U 4 = 13488 := by
    rw [show U 4 = U (2 + 2) from rfl, Urec, show U (2 + 1) = U 3 from rfl, U3, U2]; norm_num
  set G : ℕ → ℝ := fun n => 2 ^ n * (15 + 2 * (-1) ^ n) + U n with hG
  have Grec : ∀ n, G (n + 4) = 6 * G (n + 3) - 24 * G (n + 1) + 16 * G n := by
    intro n
    simp only [hG]
    have r0 := Urec n
    have r2 := Urec (n + 2)
    rw [show n + 2 + 2 = n + 4 from rfl, show n + 2 + 1 = n + 3 from rfl] at r2
    have r1 := Urec (n + 1)
    rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at r1
    linear_combination r2 + 6 * r1 - 4 * r0 - 6 * r1
  have key : ∀ k, (b (k + 1) : ℝ) * 5 * 2 ^ (k + 1) = 2 * G (k + 1) ∧
      (b (k + 2) : ℝ) * 5 * 2 ^ (k + 2) = 2 * G (k + 2) ∧
      (b (k + 3) : ℝ) * 5 * 2 ^ (k + 3) = 2 * G (k + 3) ∧
      (b (k + 4) : ℝ) * 5 * 2 ^ (k + 4) = 2 * G (k + 4) := by
    intro k
    induction k with
    | zero =>
      simp only [hG, Nat.zero_add]
      rw [h1, h2, h3, h4, U1, U2, U3, U4]
      norm_num
    | succ k ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      refine ⟨i2, i3, i4, ?_⟩
      have h := hr k
      have hq : ((b (k + 5) : ℕ) : ℝ) + 3 * b (k + 2) = 3 * b (k + 4) + b (k + 1) := by
        exact_mod_cast h
      have hg := Grec (k + 1)
      rw [show k + 1 + 4 = k + 5 from rfl, show k + 1 + 3 = k + 4 from rfl,
        show k + 1 + 1 = k + 2 from rfl] at hg
      rw [show k + 1 + 4 = k + 5 from rfl]
      linear_combination (5 * 2 ^ (k + 5)) * hq + 6 * i4 - 24 * i2 + 16 * i1 - 2 * hg
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk := (key k).1
  have hz : (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ)) = 2 / 2 ^ (k + 1) := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
  have e : (2 : ℝ) ^ (k + 1) * (15 + 2 * (-1) ^ (k + 1)) + (9 - 4 * s) * (3 - s) ^ (k + 1) +
      (3 + s) ^ (k + 1) * (9 + 4 * s) = G (k + 1) := by simp only [hG, hU]; ring
  rw [hz, e]
  have hG' : G (k + 1) = (b (k + 1) : ℝ) * 5 * 2 ^ (k + 1) / 2 := by linear_combination (-1 / 2 : ℝ) * hk
  rw [hG']
  field_simp

end OMA.S_oeis_a208086

open PowerSeries OMA.S_oeis_a208086 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208086.main := by
  refine ⟨?_, cf a a_one a_two a_three a_four a_rec⟩
  ring_nf
  ext (_|_|_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_one,a_two,a_three,a_four] <;> try norm_num
  have h := a_rec m
  qify at h
  linear_combination h
