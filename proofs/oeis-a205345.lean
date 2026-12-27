import OMAStatements.S_oeis_a205345

/-!
Barker's two formulas for A205345. Count the walks with a transfer
operator, keeping only the cumulative counts in each block of n sites.
-/

namespace OMA.Helpers

open OMA.S_oeis_a205345 Finset

/-- One step of an array: from `u` to `v`, unequal and differing by at most `n`. -/
def Stp (n u v : ℕ) : Prop := u ≠ v ∧ u ≤ v + n ∧ v ≤ u + n

instance decStp (n u v : ℕ) : Decidable (Stp n u v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The transfer operator on the box `0..3n`: the sum of `g y` over the `y ≤ 3n` that step to `h`. -/
def T (n : ℕ) (g : ℕ → ℚ) (h : ℕ) : ℚ :=
  ∑ y ∈ range (3 * n + 1), if Stp n y h then g y else 0

/-- The window lemma: the entries `y ≤ 3n` that step to `h` form an interval with `h` removed. -/
theorem window (n : ℕ) (g : ℕ → ℚ) (h : ℕ) (hh : h ≤ 3 * n) :
    T n g h = ∑ y ∈ range (min (3 * n) (h + n) + 1), g y - ∑ y ∈ range (h - n), g y - g h := by
  unfold T
  rw [← sum_filter]
  have hf : (range (3 * n + 1)).filter (fun y => Stp n y h) =
      (Ico (h - n) (min (3 * n) (h + n) + 1)).erase h := by
    ext y
    rw [mem_filter, mem_range, mem_erase, mem_Ico]
    unfold Stp
    omega
  rw [hf, sum_erase_eq_sub (by simp only [mem_Ico]; omega), sum_Ico_eq_sub _ (by omega)]

def w (n : ℕ) : ℕ → ℕ → ℚ
  | 0, h => if Stp n 0 h then 1 else 0
  | k + 1, h => T n (w n k) h

theorem a_eq_w (n : ℕ) : (a n : ℚ) = w n 6 0 := by
  classical
  let P6 := (range (3 * n + 1) ×ˢ range (3 * n + 1) ×ˢ range (3 * n + 1) ×ˢ range (3 * n + 1) ×ˢ
      range (3 * n + 1) ×ˢ range (3 * n + 1)).filter
    (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => Stp n p.1 0 ∧ Stp n p.2.1 p.1 ∧ Stp n p.2.2.1 p.2.1 ∧
      Stp n p.2.2.2.1 p.2.2.1 ∧ Stp n p.2.2.2.2.1 p.2.2.2.1 ∧ Stp n p.2.2.2.2.2 p.2.2.2.2.1 ∧
      Stp n 0 p.2.2.2.2.2)
  let v (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 8 → ℕ :=
    ![0,p.2.2.2.2.2,p.2.2.2.2.1,p.2.2.2.1,p.2.2.1,p.2.1,p.1,0]
  have toV (p) (hp : p ∈ P6) : IsValid n (v p) := by
    obtain ⟨_,d6,d5,d4,d3,d2,d1,d0⟩ := mem_filter.mp hp
    refine ⟨rfl,rfl,fun i => ?_⟩
    fin_cases i
    · exact d0
    · exact d1
    · exact d2
    · exact d3
    · exact d4
    · exact d5
    · exact d6
  let e : ↥P6 → {x // IsValid n x} := fun p => ⟨v p, toV p p.property⟩
  have bij : Function.Bijective e := by
    constructor
    · intro p q h
      have l (z : ↥P6) : ((e z).1 6,(e z).1 5,(e z).1 4,(e z).1 3,(e z).1 2,(e z).1 1) = z.val := rfl
      exact Subtype.ext (by rw [← l p,← l q,h])
    · rintro ⟨x,h0,h7,h⟩
      have c0 : Stp n (x 0) (x 1) := h 0
      have c1 : Stp n (x 1) (x 2) := h 1
      have c2 : Stp n (x 2) (x 3) := h 2
      have c3 : Stp n (x 3) (x 4) := h 3
      have c4 : Stp n (x 4) (x 5) := h 4
      have c5 : Stp n (x 5) (x 6) := h 5
      have c6 : Stp n (x 6) (x 7) := h 6
      rw [h0] at c0
      rw [h7] at c6
      refine ⟨⟨(x 6,x 5,x 4,x 3,x 2,x 1),mem_filter.mpr ⟨?_,c6,c5,c4,c3,c2,c1,c0⟩⟩,?_⟩
      · simp only [mem_product,mem_range]
        unfold Stp at *
        omega
      · apply Subtype.ext
        funext i
        fin_cases i
        · exact h0.symm
        all_goals first | rfl | exact h7.symm
  rw [a,← Nat.card_congr (Equiv.ofBijective e bij),Nat.card_eq_fintype_card,Fintype.card_coe]
  dsimp only [P6]
  rw [natCast_card_filter]
  simp only [sum_product, ite_and, sum_ite_irrel, sum_const_zero]
  rfl

/-- A block of n entries, specified by its partial sums. -/
def Block (n : ℕ) (g : ℕ → ℚ) (i : ℕ) (B : ℚ → ℚ) : Prop :=
  B 0 = 0 ∧ ∀ t < n, g (i+1+t) = B (t+1) - B t

variable {n : ℕ} {g : ℕ → ℚ} {i : ℕ} {A : ℚ} {B C D : ℚ → ℚ}

theorem partialSum (h : Block n g i B) (s : ℕ) (hs : s ≤ n) :
    ∑ y ∈ range (i+1+s), g y = ∑ y ∈ range (i+1), g y + B s := by
  induction s with
  | zero => simp [h.1]
  | succ t ih =>
    rw [← add_assoc,sum_range_succ,ih (by omega),h.2 _ hs,Nat.cast_succ]
    ring

theorem back (h : Block n g 0 B) : T n g 0 = B n := by
  rw [window n g 0 (by omega),show min (3*n) (0+n)+1=0+1+n by omega,partialSum h n le_rfl]
  simp

def Pieces (n : ℕ) (g : ℕ → ℚ) (A : ℚ) (B C D : ℚ → ℚ) : Prop :=
  g 0 = A ∧ Block n g 0 B ∧ Block n g n C ∧ Block n g (2*n) D

theorem first (h : Pieces n g A B C D) (U : ℚ → ℚ) (hu : U 0 = 0)
    (b : ∀ t : ℚ, U (t+1)-U t = A+B n+C (t+1)-B (t+1)+B t) :
    Block n (T n g) 0 U := by
  refine ⟨hu,fun t ht => ?_⟩
  rw [window n g _ (by omega),show min (3*n) (0+1+t+n)+1=n+1+(t+1) by omega,
    partialSum h.2.2.1 _ ht,show n+1=0+1+n by omega,partialSum h.2.1 n le_rfl,
    show 0+1+t-n=0 by omega,sum_range_zero,h.2.1.2 t ht,Nat.cast_succ,b]
  simp only [sum_range_succ,sum_range_zero,zero_add,h.1]
  ring

theorem advance (h : Pieces n g A B C D) (U V W : ℚ → ℚ)
    (z : U 0 = 0 ∧ V 0 = 0 ∧ W 0 = 0)
    (b : ∀ t : ℚ, U (t+1)-U t = A+B n+C (t+1)-B (t+1)+B t)
    (c : ∀ t : ℚ, V (t+1)-V t = B n+C n+D (t+1)-B t-C (t+1)+C t)
    (d : ∀ t : ℚ, W (t+1)-W t = C n+D n-C t-D (t+1)+D t) :
    Pieces n (T n g) (B n) U V W := by
  refine ⟨back h.2.1,first h U z.1 b,⟨z.2.1,fun t ht => ?_⟩,z.2.2,fun t ht => ?_⟩
  · rw [window n g _ (by omega),show min (3*n) (n+1+t+n)+1=2*n+1+(t+1) by omega,
      partialSum h.2.2.2 _ ht,show 2*n+1=n+1+n by omega,partialSum h.2.2.1 n le_rfl,
      show n+1+t-n=0+1+t by omega,partialSum h.2.1 t ht.le,h.2.2.1.2 t ht,Nat.cast_succ,c]
    rw [show n+1=0+1+n by omega,partialSum h.2.1 n le_rfl]
    ring
  · rw [window n g _ (by omega),show min (3*n) (2*n+1+t+n)+1=2*n+1+n by omega,
      partialSum h.2.2.2 n le_rfl,show 2*n+1+t-n=n+1+t by omega,partialSum h.2.2.1 t ht.le,
      h.2.2.2.2 t ht,d,show 2*n+1=n+1+n by omega,partialSum h.2.2.1 n le_rfl]
    ring

def QB1 (_N S : ℚ) : ℚ :=
  S

def QB2 (N S : ℚ) : ℚ :=
  N * S - S

def QC2 (N S : ℚ) : ℚ :=
  N * S - S ^ 2 / 2 + S / 2

def QB3 (N S : ℚ) : ℚ :=
  N ^ 2 * S + N * S ^ 2 / 2 - S ^ 3 / 6 - N * S / 2 + 7 * S / 6

def QC3 (N S : ℚ) : ℚ :=
  3 * N ^ 2 * S / 2 - N * S ^ 2 / 2 - N * S + S ^ 2 - S

def QD3 (N S : ℚ) : ℚ :=
  N ^ 2 * S / 2 - N * S ^ 2 / 2 + S ^ 3 / 6 + N * S - S ^ 2 / 2 + S / 3

def QB4 (N S : ℚ) : ℚ :=
  4 * N ^ 3 * S / 3 + 3 * N ^ 2 * S ^ 2 / 4 - N * S ^ 3 / 6 + N ^ 2 * S / 4 - 5 * N * S ^ 2 / 4
    + S ^ 3 / 2 + N * S / 12 - 3 * S / 2

def QC4 (N S : ℚ) : ℚ :=
  7 * N ^ 3 * S / 3 - N ^ 2 * S ^ 2 / 4 - N * S ^ 3 / 3 + S ^ 4 / 12 - 5 * N ^ 2 * S / 4
    + 5 * N * S ^ 2 / 4 - S ^ 3 / 6 + 5 * N * S / 4 - 19 * S ^ 2 / 12 + 5 * S / 3

def QD4 (N S : ℚ) : ℚ :=
  7 * N ^ 3 * S / 6 - 3 * N ^ 2 * S ^ 2 / 4 + N * S ^ 3 / 6 + 3 * N ^ 2 * S / 4 + 3 * N * S ^ 2 / 4
    - S ^ 3 / 2 - 25 * N * S / 12 + 3 * S ^ 2 / 2 - S

def QB5 (N S : ℚ) : ℚ :=
  23 * N ^ 4 * S / 12 + 7 * N ^ 3 * S ^ 2 / 6 - N ^ 2 * S ^ 3 / 12 - N * S ^ 4 / 12 + S ^ 5 / 60
    + 2 * N ^ 3 * S / 3 - 3 * N ^ 2 * S ^ 2 / 2 + 5 * N * S ^ 3 / 12 - 4 * N ^ 2 * S / 3
    + 29 * N * S ^ 2 / 12 - 13 * S ^ 3 / 12 + 5 * N * S / 12 + 31 * S / 15

def QC5 (N S : ℚ) : ℚ :=
  15 * N ^ 4 * S / 4 - N ^ 3 * S ^ 2 / 12 - N ^ 2 * S ^ 3 / 2 + N * S ^ 4 / 12 - 7 * N ^ 3 * S / 4
    + N ^ 2 * S ^ 2 / 2 + N * S ^ 3 - S ^ 4 / 3 + 5 * N ^ 2 * S / 4 - 5 * N * S ^ 2 / 2
    + 2 * S ^ 3 / 3 - 7 * N * S / 4 + 7 * S ^ 2 / 3 - 8 * S / 3

def QD5 (N S : ℚ) : ℚ :=
  29 * N ^ 4 * S / 12 - 7 * N ^ 3 * S ^ 2 / 6 + N ^ 2 * S ^ 3 / 12 + N * S ^ 4 / 12 - S ^ 5 / 60
    + 5 * N ^ 3 * S / 6 + 5 * N ^ 2 * S ^ 2 / 4 - 3 * N * S ^ 3 / 4 + S ^ 4 / 12 - 9 * N ^ 2 * S / 4
    - 2 * N * S ^ 2 / 3 + 11 * S ^ 3 / 12 + 19 * N * S / 6 - 37 * S ^ 2 / 12 + 21 * S / 10

def QB6 (N S : ℚ) : ℚ :=
  44 * N ^ 5 * S / 15 + 15 * N ^ 4 * S ^ 2 / 8 - N ^ 3 * S ^ 3 / 36 - N ^ 2 * S ^ 4 / 8
    + N * S ^ 5 / 60 + 35 * N ^ 4 * S / 24 - 25 * N ^ 3 * S ^ 2 / 12 + 3 * N * S ^ 4 / 8
    - S ^ 5 / 12 - 37 * N ^ 3 * S / 18 + 9 * N ^ 2 * S ^ 2 / 4 - 13 * N * S ^ 3 / 18
    + 61 * N ^ 2 * S / 24 - 103 * N * S ^ 2 / 24 + 25 * S ^ 3 / 12 - 103 * N * S / 90 - 3 * S

theorem a_formula (n : ℕ) : (a n : ℚ) =
    841 / 180 * (n : ℚ) ^ 6 - 1 / 3 * (n : ℚ) ^ 5 - 19 / 36 * (n : ℚ) ^ 4 + 1 / 3 * (n : ℚ) ^ 3 -
      103 / 90 * (n : ℚ) ^ 2 - 3 * n := by
  have h1 : Pieces n (w n 0) 0 (QB1 n) (fun _ => 0) (fun _ => 0) := by
    refine ⟨by simp [w,Stp],⟨rfl,fun t ht => ?_⟩,⟨rfl,fun t ht => ?_⟩,rfl,fun t ht => ?_⟩
    all_goals simp [w,Stp,QB1]
    all_goals omega
  have h2 := advance h1 (QB2 n) (QC2 n) (fun _ => 0)
    (by norm_num [QB2,QC2]) (by
      intro t; simp only [QB1,QB2]; ring) (by
      intro t; simp only [QB1,QC2]; ring) (by
      intro t; ring)
  have h3 := advance h2 (QB3 n) (QC3 n) (QD3 n)
    (by norm_num [QB3,QC3,QD3]) (by
      intro t; simp only [QB1,QB2,QC2,QB3]; ring) (by
      intro t; simp only [QB2,QC2,QC3]; ring) (by
      intro t; simp only [QC2,QD3]; ring)
  have h4 := advance h3 (QB4 n) (QC4 n) (QD4 n)
    (by norm_num [QB4,QC4,QD4]) (by
      intro t; simp only [QB2,QB3,QC3,QB4]; ring) (by
      intro t; simp only [QB3,QC3,QD3,QC4]; ring) (by
      intro t; simp only [QC3,QD3,QD4]; ring)
  have h5 := advance h4 (QB5 n) (QC5 n) (QD5 n)
    (by norm_num [QB5,QC5,QD5]) (by
      intro t; simp only [QB3,QB4,QC4,QB5]; ring) (by
      intro t; simp only [QB4,QC4,QD4,QC5]; ring) (by
      intro t; simp only [QC4,QD4,QD5]; ring)
  have h6 := first h5 (QB6 n) (by norm_num [QB6]) (by
    intro t; simp only [QB4,QB5,QC5,QB6]; ring)
  rw [a_eq_w]
  exact (back h6).trans (by simp only [QB6]; ring)

theorem recurrence (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
      21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp (disch := omega) [a_formula,Nat.cast_sub]
  ring

open PowerSeries in
set_option maxHeartbeats 1800000 in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
      2 * X ^ 2 * (136 + 684 * X + 730 * X ^ 2 + 129 * X ^ 3 + 3 * X ^ 4) := by
  have ha : a 1 = 0 := by
    have h := a_formula 1
    norm_num at h
    exact h
  ext (_|_|_|_|_|_|_|_|m) <;>
    simp [ha,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,coeff_succ_mul_X,
      coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)]
  all_goals norm_num [a_formula] <;> ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a205345.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
