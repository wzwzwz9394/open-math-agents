import OMAStatements.S_oeis_a288137

namespace OMA.S_oeis_a288137

open PowerSeries



/-- The pattern three or more cells inside the edge of the diamond, by t mod 3 and d mod 12. -/
def T (r s : ℕ) : Bool :=
  (r == 0 && (s == 2 || s == 3 || s == 4 || s == 5 || s == 6 || s == 8 || s == 10)) ||
  (r == 1 && (s == 0 || s == 2 || s == 6 || s == 7 || s == 8 || s == 9 || s == 10)) ||
  (r == 2 && (s == 0 || s == 1 || s == 2 || s == 4 || s == 6 || s == 10 || s == 11))

/-- The state at stage t of a cell at distance d = |x| + |y| from the origin. -/
def g (t d : ℕ) : Bool :=
  if t < d then t % 2 == 1 else if d + 3 ≤ t then T (t % 3) (d % 12)
  else if d + 1 = t then true else t % 2 == 0

-- The rule only sees three consecutive shells. Move away from the front
-- by complete periods, retaining the cases d=0 and d=1 at the origin.
lemma transfer (t d u v : ℕ) (a : t%2=u%2) (b : t%3=u%3) (c : d%12=v%12)
    (h : t+v=u+d ∨ (d+3≤t ∧ v+3≤u) ∨ (t<d ∧ u<v)) : g t d = g u v := by
  unfold g
  rw [a,b,c]
  split_ifs <;> first | rfl | omega

lemma localRule : ∀ (t : Fin 36) (d : Fin 24) (n : Fin 3), (d.val=0 ↔ n.val=0) →
    Nat.testBit 427 ((g t d).toNat + 2 * (n.val*(g t (d.val-1)).toNat +
      (4-n.val)*(g t (d.val+1)).toNat)) = g (t.val+1) d := by decide +kernel

set_option maxHeartbeats 700000 in
theorem st (t d n p : ℕ) (h : (n = 1 ∧ p = 3 ∨ n = 2 ∧ p = 2) ∧ 1 ≤ d ∨ n = 0 ∧ p = 4 ∧ d = 0) :
    Nat.testBit 427 ((g t d).toNat + 2 * (n * (g t (d - 1)).toNat + p * (g t (d + 1)).toNat)) =
      g (t + 1) d := by
  let v := if d<12 then d else 12+d%12
  let u := if d+4≤t then 30+t%6 else if t+2≤d then t%6 else t-(d-v)
  have hv : v<24 ∧ v%12=d%12 ∧ (v=0 ↔ d=0) ∧ (d=v ∨ 12≤v ∧ v≤d) := by
    unfold v; split <;> omega
  have hu : u<36 ∧ t%2=u%2 ∧ t%3=u%3 ∧
      (t+v=u+d ∨ (d+4≤t ∧ v+4≤u) ∨ (t+2≤d ∧ u+2≤v)) := by
    unfold u; split_ifs <;> omega
  rw [transfer t d u v (by omega) (by omega) (by omega) (by omega),
    transfer t (d-1) u (v-1) (by omega) (by omega) (by omega) (by omega),
    transfer t (d+1) u (v+1) (by omega) (by omega) (by omega) (by omega),
    transfer (t+1) d (u+1) v (by omega) (by omega) (by omega) (by omega),
    show p = 4-n by omega]
  exact localRule ⟨u,by omega⟩ ⟨v,by omega⟩ ⟨n,by omega⟩ (by simp only; omega)

theorem key (t d a b c e : ℕ) (ha : a = d - 1 ∨ a = d + 1) (hb : b = d - 1 ∨ b = d + 1)
    (hc : c = d - 1 ∨ c = d + 1) (he : e = d - 1 ∨ e = d + 1)
    (h : 1 ≤ d ∧ 4 * d ≤ a + b + c + e ∧ a + b + c + e < 4 * d + 4 ∨ d = 0 ∧ a + b + c + e = 4) :
    Nat.testBit 427 ((g t d).toNat + 2 * ((g t a).toNat + (g t b).toNat + (g t c).toNat +
      (g t e).toNat)) = g (t + 1) d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases he with rfl | rfl <;> first | (exfalso; omega) |
      (rw [← st t d 1 3 (by omega)]; congr 1; ring1) |
      (rw [← st t d 2 2 (by omega)]; congr 1; ring1) |
      (rw [← st t d 0 4 (by omega)]; congr 1; ring1)

/-- Stage t is the pattern `g` of the distance |x| + |y|. -/
theorem state_pattern (t : ℕ) : ∀ x y, state t x y = g t (x.natAbs + y.natAbs) := by
  induction t with
  | zero => simp [state, g]
  | succ t ih =>
    intro x y
    simp only [state, ih]
    exact key t _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

theorem a_eq (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), if g n (2 * k) then 2 ^ k else 0 := by
  unfold a
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [state_pattern, show ((k : ℤ)).natAbs + ((k : ℤ)).natAbs = 2 * k by simp; ring]

def c1 (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (2 : ℤ) ^ k

/-- The OFF cells outside the diamond (at even stages). -/
def c2 (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), if n < 2 * k ∧ n % 2 = 0 then (2 : ℤ) ^ k else 0

/-- The OFF cells three or more cells inside the edge. -/
def c3 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if 2 * k + 3 ≤ n ∧ k % 6 = 2 * n % 6 then (2 : ℤ) ^ k else 0

theorem a_split (n : ℕ) : (a n : ℤ) = c1 n - c2 n - c3 n := by
  unfold c1 c2 c3
  rw [a_eq, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold g T; split_ifs <;> simp_all <;> omega

theorem geom (n : ℕ) : ∑ k ∈ Finset.range n, (2 : ℤ) ^ k = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem c1_eq (n : ℕ) : c1 n = 2 ^ (n + 1) - 1 := geom (n + 1)

/-- The diagonal cells beyond k = m, summed up to m + j. -/
theorem upper (m j : ℕ) : ∑ k ∈ Finset.range (m + 1 + j), (if m < k then (2 : ℤ) ^ k else 0) =
    2 ^ (m + 1 + j) - 2 ^ (m + 1) := by
  induction j with
  | zero =>
    rw [add_zero, sub_self]
    exact Finset.sum_eq_zero (fun k hk => by simp only [Finset.mem_range] at hk; simp; omega)
  | succ j ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih, if_pos (by omega), pow_succ]
    ring

theorem c2_eq (n : ℕ) : c2 n = if n % 2 = 0 then 2 ^ (n + 1) - 2 ^ (n / 2 + 1) else 0 := by
  unfold c2
  rcases Nat.mod_two_eq_zero_or_one n with p | p
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [if_pos p, show 2 * m / 2 = m by omega, show 2 * m + 1 = m + 1 + m by ring, ← upper m m]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h : m < k
    · rw [if_pos ⟨by omega, p⟩, if_pos h]
    · rw [if_neg (by omega), if_neg h]
  · rw [if_neg (by omega)]
    exact Finset.sum_eq_zero (fun k _ => if_neg (by omega))

theorem c3_rec (n : ℕ) : c3 (n + 3) = c3 n + (if n % 4 = 0 then (2 : ℤ) ^ (n / 2) else 0) := by
  have hpt : ∀ k, (if 2 * k + 3 ≤ n + 3 ∧ k % 6 = 2 * (n + 3) % 6 then (2 : ℤ) ^ k else 0) =
      (if 2 * k + 3 ≤ n ∧ k % 6 = 2 * n % 6 then (2 : ℤ) ^ k else 0) +
        (if k = n / 2 ∧ n % 4 = 0 then (2 : ℤ) ^ k else 0) := by
    intro k
    split_ifs <;> first | (exfalso; omega) | ring
  have hext : c3 n = ∑ k ∈ Finset.range (n + 3 + 1),
      (if 2 * k + 3 ≤ n ∧ k % 6 = 2 * n % 6 then (2 : ℤ) ^ k else 0) := by
    have z : ∑ j ∈ Finset.range 3, (if 2 * (n + 1 + j) + 3 ≤ n ∧ (n + 1 + j) % 6 = 2 * n % 6
        then (2 : ℤ) ^ (n + 1 + j) else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => if_neg (by omega))
    rw [show n + 3 + 1 = n + 1 + 3 by ring, Finset.sum_range_add _ (n + 1) 3, z, add_zero]
    rfl
  have hone : ∑ k ∈ Finset.range (n + 3 + 1), (if k = n / 2 ∧ n % 4 = 0 then (2 : ℤ) ^ k else 0) =
      if n % 4 = 0 then (2 : ℤ) ^ (n / 2) else 0 := by
    rw [Finset.sum_eq_single (n / 2)]
    · by_cases h : n % 4 = 0
      · rw [if_pos ⟨rfl, h⟩, if_pos h]
      · rw [if_neg (fun hh => h hh.2), if_neg h]
    · intro k _ hk; rw [if_neg (fun hh => hk hh.1)]
    · intro h; simp only [Finset.mem_range] at h; omega
  rw [hext, ← hone, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => hpt k)

/-! ### The three generating functions and their combination -/

theorem G1 : mk c1 * ((1 - X) * (1 - 2 * X)) = 1 := by
  ext (_|_|m) <;>
    simp [mul_sub,sub_mul,← mul_assoc,coeff_succ_mul_X,
      coeff_mul_C,-eq_intCast,← map_ofNat (C : ℤ →+* _)]
  all_goals try (norm_num [c1,Finset.sum_range_succ]; done)
  simp only [c1_eq]
  ring

theorem G2 : mk c2 * ((1 - 4 * X ^ 2) * (1 - 2 * X ^ 2)) = 4 * X ^ 2 := by
  ext (_|_|_|_|m) <;>
    simp [pow_succ,mul_sub,sub_mul,← mul_assoc,coeff_succ_mul_X,
      coeff_X,coeff_mul_C,-eq_intCast,← map_ofNat (C : ℤ →+* _)]
  all_goals try decide
  simp only [Nat.add_assoc,Nat.reduceAdd]
  have h := c2_eq (m+4)
  have j := c2_eq (m+2)
  have k := c2_eq m
  rw [show (m+4)/2=m/2+2 by omega] at h
  rw [show (m+2)/2=m/2+1 by omega] at j
  by_cases e : m%2=0 <;>
    simp (disch := omega) only [if_pos,if_neg,pow_succ] at h j k <;> omega

theorem G3 : mk c3 * ((1 - X ^ 3) * (1 - 4 * X ^ 4)) = X ^ 3 := by
  ext (_|_|_|_|_|_|_|m) <;>
    simp [pow_succ,mul_sub,sub_mul,← mul_assoc,coeff_succ_mul_X,
      coeff_X,coeff_mul_C,-eq_intCast,← map_ofNat (C : ℤ →+* _)]
  all_goals try (norm_num [c3,Finset.sum_range_succ]; done)
  have r1 := c3_rec (m + 4)
  have r2 := c3_rec m
  rw [show m + 4 + 3 = m + 7 by ring, show (m + 4) % 4 = m % 4 by omega,
    show (m + 4) / 2 = m / 2 + 2 by omega] at r1
  rw [r1, r2]
  split_ifs <;> ring

/-- Barker's g.f. with the denominator cleared. -/
theorem gf : mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 + X + X ^ 2) *
    (1 - 2 * X ^ 2) * (1 + 2 * X ^ 2)) =
      1 + 3 * X - X ^ 2 + X ^ 3 - 12 * X ^ 4 - 4 * X ^ 5 - 12 * X ^ 6 := by
  have hA : mk (fun n => (a n : ℤ)) = mk c1 - mk c2 - mk c3 := by
    ext n; simp [a_split]
  rw [hA]
  linear_combination ((1+2*X)*(1+X+X^2)*(1-2*X^2)*(1+2*X^2)) * G1 -
    ((1-X)*(1+X+X^2)*(1+2*X^2)) * G2 - ((1-2*X)*(1+2*X)) * G3

end OMA.S_oeis_a288137

theorem OMA.solution : type_of% @OMA.S_oeis_a288137.main :=
  OMA.S_oeis_a288137.gf
